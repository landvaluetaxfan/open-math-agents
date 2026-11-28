import OMAReductions.R_oeis_a395008_R1
open OMA.S_oeis_a395008

private def recordStep (state : ℕ × Array ℕ) (k : ℕ) : ℕ × Array ℕ :=
  match spread k with
  | none => state
  | some s => if state.1 < s then (s, state.2.push k) else state

private def scan (n : ℕ) : ℕ × Array ℕ :=
  (List.range' 1 n).foldl recordStep (0, #[])

private theorem scan_records (n : ℕ) : recordsThrough n = (scan n).2 := by
  simp only [recordsThrough, Std.Legacy.Range.forIn_eq_forIn_range',
    Std.Legacy.Range.size, Nat.add_sub_cancel, Nat.div_one, scan]
  let step : ℕ → (ℕ × Array ℕ) → Id (ForInStep (ℕ × Array ℕ)) := fun k state =>
    match spread k with
    | some s => if state.1 < s then pure (.yield (s, state.2.push k))
        else pure (.yield (state.1, state.2))
    | _ => pure (.yield (state.1, state.2))
  change ((forIn (List.range' 1 n) (0, #[]) step).run).2 = _
  have step_eq : step = fun k state => pure (.yield (recordStep state k)) := by
    funext k state
    unfold step recordStep
    cases spread k with
    | none => rfl
    | some s =>
      by_cases hs : state.1 < s
      · simp only [if_pos hs]
      · simp only [if_neg hs]
  rw [step_eq, List.forIn_pure_yield_eq_foldl] <;> rfl

private theorem scan_succ (n : ℕ) : scan (n+1) = recordStep (scan n) (n+1) := by
  rw [scan, List.range'_1_concat, List.foldl_append]
  simp [scan, Nat.add_comm]

private theorem scan_mem_prefix {k n : ℕ} (h : k ≤ n) : k ∈ (scan n).2 ↔ k ∈ (scan k).2 := by
  induction n with
  | zero =>
    have : k = 0 := by omega
    subst k
    rfl
  | succ n ih =>
    by_cases hk : k = n+1
    · subst k; rfl
    rw [scan_succ]
    have hkn : k ≤ n := by omega
    rw [← ih hkn]
    unfold recordStep
    split
    · rfl
    · split
      · simp [Array.mem_push, hk]
      · rfl

private def firstRecords : Array ℕ :=
  #[1, 4, 10, 16, 37, 58, 64, 130, 148, 232, 256, 445]

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private theorem record_array_445 : recordsThrough 445 = firstRecords := by
  decide +kernel

private theorem record_mem_445 {k : ℕ} (hk : k ≤ 445) :
    k ∈ recordsThrough k ↔ k ∈ firstRecords := by
  rw [← record_array_445, scan_records k, scan_records 445]
  exact (scan_mem_prefix hk).symm

private theorem record_count_445 {k : ℕ} (hk : k ≤ 445) :
    Nat.count (fun j => j ∈ recordsThrough j) k = Nat.count (fun j => j ∈ firstRecords) k := by
  rw [Nat.count_eq_card_filter_range, Nat.count_eq_card_filter_range]
  congr 1
  ext j
  simp only [Finset.mem_filter, Finset.mem_range]
  exact and_congr_right fun hj => record_mem_445 (by omega)

private theorem entry_at {i k : ℕ} (hk : k ≤ 445) (hm : k ∈ firstRecords)
    (hc : Nat.count (fun j => j ∈ firstRecords) k = i) :
    a (i + 1) = k := by
  simpa [a, record_count_445 hk, hc] using
    Nat.nth_count (p := fun j => j ∈ recordsThrough j) ((record_mem_445 hk).mpr hm)

theorem OMA.solution : OMA.R_oeis_a395008_R1.H1 := by
  change [a (0 + 1), a (1 + 1), a (2 + 1), a (3 + 1), a (4 + 1), a (5 + 1),
    a (6 + 1), a (7 + 1), a (8 + 1), a (9 + 1), a (10 + 1), a (11 + 1)] = _
  simp only [List.cons.injEq, and_true]
  repeat' apply And.intro
  all_goals apply entry_at <;> decide +kernel

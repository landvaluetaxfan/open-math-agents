import OMAStatements.S_oeis_a049608
import Mathlib

open Finset

namespace OMA.ZC

noncomputable def Hh (k d : ℕ) : ℚ :=
  ((2 * k + d + 3).factorial : ℚ) / ((k.factorial : ℚ) * ((k + d + 3).factorial : ℚ)) *
    (((k + d).factorial : ℚ) / ((k.factorial : ℚ) * (d.factorial : ℚ)))

theorem Hh_pos (k d : ℕ) : 0 < Hh k d := by
  unfold Hh; positivity

noncomputable def R0 (k d : ℚ) : ℚ :=
  -2 * k ^ 2 * (d + k + 3) * (d + k + 5) * (2 * d + 2 * k + 5) * (2 * d + 2 * k + 7)
    / ((d + k + 2) * (d + 2 * k + 4) * (d + 2 * k + 5))
noncomputable def R1 (k d : ℚ) : ℚ :=
  -2 * (k + 1) ^ 2 * (d + k + 3) * (d + k + 5) * (2 * d + 2 * k + 5) * (2 * d + 2 * k + 7)
    / ((d + k + 2) * (d + 2 * k + 5) * (d + 2 * k + 6))

noncomputable def c2 (x : ℚ) : ℚ := (x + 2) * (2 * x + 5) * (x + 5)
noncomputable def c1 (x : ℚ) : ℚ := -12 * (x + 3) * (x + 2) * (x + 4)
noncomputable def c0 (x : ℚ) : ℚ := (x + 1) * (2 * x + 7) * (x + 4)

noncomputable def rho_d (k d : ℚ) : ℚ := ((2 * k + d + 4) * (k + d + 1)) / ((k + d + 4) * (d + 1))
noncomputable def rho_k (k d : ℚ) : ℚ :=
  ((2 * k + d + 5) * (2 * k + d + 4) * (k + d + 1)) / ((k + 1) ^ 2 * (k + d + 4))

theorem step_d (k d : ℕ) : Hh k (d + 1) = rho_d (k : ℚ) (d : ℚ) * Hh k d := by
  have a1 : ((2 * k + (d + 1) + 3).factorial : ℚ) = (2 * k + d + 4) * ((2 * k + d + 3).factorial : ℚ) := by
    rw [show 2 * k + (d + 1) + 3 = (2 * k + d + 3) + 1 by ring, Nat.factorial_succ (2 * k + d + 3)]
    push_cast; ring
  have a2 : ((k + (d + 1) + 3).factorial : ℚ) = (k + d + 4) * ((k + d + 3).factorial : ℚ) := by
    rw [show k + (d + 1) + 3 = (k + d + 3) + 1 by ring, Nat.factorial_succ (k + d + 3)]
    push_cast; ring
  have a3 : ((k + (d + 1)).factorial : ℚ) = (k + d + 1) * ((k + d).factorial : ℚ) := by
    rw [show k + (d + 1) = (k + d) + 1 by ring, Nat.factorial_succ (k + d)]
    push_cast; ring
  have a4 : (((d + 1).factorial : ℕ) : ℚ) = (d + 1) * (d.factorial : ℚ) := by
    rw [Nat.factorial_succ d]; push_cast; ring
  unfold Hh rho_d
  rw [a1, a2, a3, a4]
  have hA : ((2 * k + d + 3).factorial : ℚ) ≠ 0 := by positivity
  have hB : (k.factorial : ℚ) ≠ 0 := by positivity
  have hC : (d.factorial : ℚ) ≠ 0 := by positivity
  have hD : ((k + d + 3).factorial : ℚ) ≠ 0 := by positivity
  have hE : ((k + d).factorial : ℚ) ≠ 0 := by positivity
  have q1 : ((k : ℚ) + d + 4) ≠ 0 := by positivity
  have q2 : ((d : ℚ) + 1) ≠ 0 := by positivity
  field_simp

theorem step_k (k d : ℕ) : Hh (k + 1) d = rho_k (k : ℚ) (d : ℚ) * Hh k d := by
  have a1 : ((2 * (k + 1) + d + 3).factorial : ℚ)
      = (2 * k + d + 5) * ((2 * k + d + 4) * ((2 * k + d + 3).factorial : ℚ)) := by
    rw [show 2 * (k + 1) + d + 3 = (2 * k + d + 3) + 1 + 1 by ring,
      Nat.factorial_succ (2 * k + d + 3 + 1), Nat.factorial_succ (2 * k + d + 3)]
    push_cast; ring
  have a2 : ((k + 1 + d + 3).factorial : ℚ) = (k + d + 4) * ((k + d + 3).factorial : ℚ) := by
    rw [show k + 1 + d + 3 = (k + d + 3) + 1 by ring, Nat.factorial_succ (k + d + 3)]
    push_cast; ring
  have a3 : (((k + 1).factorial : ℕ) : ℚ) = (k + 1) * (k.factorial : ℚ) := by
    rw [Nat.factorial_succ k]; push_cast; ring
  have a4 : ((k + 1 + d).factorial : ℚ) = (k + d + 1) * ((k + d).factorial : ℚ) := by
    rw [show k + 1 + d = (k + d) + 1 by ring, Nat.factorial_succ (k + d)]
    push_cast; ring
  unfold Hh rho_k
  rw [a1, a2, a3, a4]
  have hA : ((2 * k + d + 3).factorial : ℚ) ≠ 0 := by positivity
  have hB : (k.factorial : ℚ) ≠ 0 := by positivity
  have hC : (d.factorial : ℚ) ≠ 0 := by positivity
  have hD : ((k + d + 3).factorial : ℚ) ≠ 0 := by positivity
  have hE : ((k + d).factorial : ℚ) ≠ 0 := by positivity
  have q1 : ((k : ℚ) + d + 4) ≠ 0 := by positivity
  have q2 : ((k : ℚ) + 1) ≠ 0 := by positivity
  field_simp

theorem ptwise_rat (k d H : ℚ) (hk : 0 ≤ k) (hd : 0 ≤ d) :
    c2 (k + d) * (rho_d k (d + 1) * (rho_d k d * H)) + c1 (k + d) * (rho_d k d * H) + c0 (k + d) * H
      = R1 k d * (rho_k k (d + 1) * (rho_d k d * H)) - R0 k d * (rho_d k (d + 1) * (rho_d k d * H)) := by
  unfold c2 c1 c0 rho_d rho_k R0 R1
  have p1 : k + d + 4 ≠ 0 := by positivity
  have p2 : d + 1 ≠ 0 := by positivity
  have p3 : k + (d + 1) + 4 ≠ 0 := by positivity
  have p4 : d + 1 + 1 ≠ 0 := by positivity
  have p5 : (k + 1) ≠ 0 := by positivity
  have p6 : d + k + 2 ≠ 0 := by positivity
  have p7 : d + 2 * k + 4 ≠ 0 := by positivity
  have p8 : d + 2 * k + 5 ≠ 0 := by positivity
  have p9 : d + 2 * k + 6 ≠ 0 := by positivity
  have p10 : k + (d + 1) + 4 ≠ 0 := by positivity
  have p11 : (k + 1) ^ 2 ≠ 0 := by positivity
  field_simp
  ring

theorem R_shift (k d : ℚ) (hk : 0 ≤ k) (hd : 0 ≤ d) : R0 (k + 1) d = R1 k (d + 1) := by
  unfold R0 R1
  have p6 : d + (k + 1) + 2 ≠ 0 := by positivity
  have p7 : d + 2 * (k + 1) + 4 ≠ 0 := by positivity
  have p8 : d + 2 * (k + 1) + 5 ≠ 0 := by positivity
  have p9 : d + 1 + k + 2 ≠ 0 := by positivity
  have p10 : d + 1 + 2 * k + 5 ≠ 0 := by positivity
  have p11 : d + 1 + 2 * k + 6 ≠ 0 := by positivity
  field_simp
  ring

theorem bd_rat (N H : ℚ) (hN : 0 ≤ N) :
    R1 N 0 * (rho_d (N + 1) 0 * H) + c2 N * (rho_d (N + 1) 0 * H + rho_k (N + 1) 0 * H)
      + c1 N * H = 0 := by
  unfold R1 c2 c1 rho_d rho_k
  have p1 : N + 1 + 0 + 4 ≠ 0 := by positivity
  have p2 : (0 : ℚ) + 1 ≠ 0 := by norm_num
  have p3 : (N + 1 + 1) ≠ 0 := by positivity
  have p4 : (0 : ℚ) + N + 2 ≠ 0 := by positivity
  have p5 : (0 : ℚ) + 2 * N + 5 ≠ 0 := by positivity
  have p6 : (0 : ℚ) + 2 * N + 6 ≠ 0 := by positivity
  have p7 : N + 1 + 0 + 4 ≠ 0 := by positivity
  have p8 : N + 5 ≠ 0 := by positivity
  have p9 : N + 2 ≠ 0 := by positivity
  have p10 : N + 3 ≠ 0 := by positivity
  have p11 : N + 4 ≠ 0 := by positivity
  have p12 : 2 * N + 5 ≠ 0 := by positivity
  have p13 : 2 * N + 6 ≠ 0 := by positivity
  have p14 : (N + 1 + 1) ^ 2 ≠ 0 := by positivity
  have p15 : N + 1 + 4 ≠ 0 := by positivity
  have p16 : N + 6 ≠ 0 := by positivity
  field_simp
  ring

noncomputable def Fq (m k : ℕ) : ℚ :=
  if k ≤ m then ((m + 3 + k).choose k : ℚ) * (m.choose k : ℚ) else 0

theorem Fq_eq (k d : ℕ) : Fq (k + d) k = Hh k d := by
  unfold Fq Hh
  rw [if_pos (by omega), show k + d + 3 + k = 2 * k + d + 3 by ring,
    Nat.cast_choose ℚ (show k ≤ 2 * k + d + 3 by omega), Nat.cast_choose ℚ (show k ≤ k + d by omega),
    show 2 * k + d + 3 - k = k + d + 3 by omega, show k + d - k = d by omega]

noncomputable def S (m : ℕ) : ℚ := ∑ k ∈ range (m + 1), Fq m k

noncomputable def Gk (N k : ℕ) : ℚ :=
  if k ≤ N then R0 (k : ℚ) ((N - k : ℕ) : ℚ) * Fq (N + 2) k else R1 (N : ℚ) 0 * Fq (N + 2) k

theorem ptwise (k d : ℕ) :
    c2 ((k : ℚ) + d) * Hh k (d + 2) + c1 ((k : ℚ) + d) * Hh k (d + 1) + c0 ((k : ℚ) + d) * Hh k d
      = R1 k d * Hh (k + 1) (d + 1) - R0 k d * Hh k (d + 2) := by
  have h1 := step_d k d
  have h2 : Hh k (d + 2) = rho_d (k : ℚ) ((d : ℚ) + 1) * Hh k (d + 1) := by
    have := step_d k (d + 1)
    push_cast at this
    exact this
  have h3 : Hh (k + 1) (d + 1) = rho_k (k : ℚ) ((d : ℚ) + 1) * Hh k (d + 1) := by
    have := step_k k (d + 1)
    push_cast at this
    exact this
  rw [h3, h2, h1]
  exact ptwise_rat k d (Hh k d) (by positivity) (by positivity)

theorem ptwise_sum (N k : ℕ) (hk : k ≤ N) :
    c2 (N : ℚ) * Fq (N + 2) k + c1 (N : ℚ) * Fq (N + 1) k + c0 (N : ℚ) * Fq N k
      = Gk N (k + 1) - Gk N k := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hk
  have f2 : Fq (k + d + 2) k = Hh k (d + 2) := by
    rw [show k + d + 2 = k + (d + 2) by ring]; exact Fq_eq k (d + 2)
  have f1 : Fq (k + d + 1) k = Hh k (d + 1) := by
    rw [show k + d + 1 = k + (d + 1) by ring]; exact Fq_eq k (d + 1)
  have f0 : Fq (k + d) k = Hh k d := Fq_eq k d
  have g0 : Gk (k + d) k = R0 (k : ℚ) (d : ℚ) * Hh k (d + 2) := by
    unfold Gk
    rw [if_pos (by omega), show k + d - k = d by omega, f2]
  have g1 : Gk (k + d) (k + 1) = R1 (k : ℚ) (d : ℚ) * Hh (k + 1) (d + 1) := by
    unfold Gk
    rcases d with _ | d
    · rw [if_neg (by omega)]
      have h : Fq (k + 0 + 2) (k + 1) = Hh (k + 1) 1 := by
        rw [show k + 0 + 2 = (k + 1) + 1 by ring]; exact Fq_eq (k + 1) 1
      rw [h]
      simp
    · rw [if_pos (by omega), show k + (d + 1) - (k + 1) = d by omega]
      have h : Fq (k + (d + 1) + 2) (k + 1) = Hh (k + 1) (d + 2) := by
        rw [show k + (d + 1) + 2 = (k + 1) + (d + 2) by ring]; exact Fq_eq (k + 1) (d + 2)
      rw [h]
      have hs := R_shift (k : ℚ) (d : ℚ) (by positivity) (by positivity)
      push_cast at hs ⊢
      rw [hs]
  rw [f2, f1, f0, g0, g1]
  push_cast
  exact ptwise k d

theorem rec_q (N : ℕ) :
    c2 (N : ℚ) * S (N + 2) + c1 (N : ℚ) * S (N + 1) + c0 (N : ℚ) * S N = 0 := by
  have hS2 : S (N + 2) = ∑ k ∈ range (N + 1), Fq (N + 2) k + Fq (N + 2) (N + 1) + Fq (N + 2) (N + 2) := by
    unfold S
    rw [Finset.sum_range_succ, Finset.sum_range_succ]
  have hS1 : S (N + 1) = ∑ k ∈ range (N + 1), Fq (N + 1) k + Fq (N + 1) (N + 1) := by
    unfold S
    exact Finset.sum_range_succ _ _
  have hS0 : S N = ∑ k ∈ range (N + 1), Fq N k := rfl
  have htel : ∑ k ∈ range (N + 1),
      (c2 (N : ℚ) * Fq (N + 2) k + c1 (N : ℚ) * Fq (N + 1) k + c0 (N : ℚ) * Fq N k)
      = Gk N (N + 1) - Gk N 0 := by
    rw [← Finset.sum_range_sub (fun k => Gk N k) (N + 1)]
    refine Finset.sum_congr rfl (fun k hk => ?_)
    rw [Finset.mem_range] at hk
    exact ptwise_sum N k (by omega)
  have hsplit : ∑ k ∈ range (N + 1),
      (c2 (N : ℚ) * Fq (N + 2) k + c1 (N : ℚ) * Fq (N + 1) k + c0 (N : ℚ) * Fq N k)
      = c2 (N : ℚ) * ∑ k ∈ range (N + 1), Fq (N + 2) k
        + c1 (N : ℚ) * ∑ k ∈ range (N + 1), Fq (N + 1) k
        + c0 (N : ℚ) * ∑ k ∈ range (N + 1), Fq N k := by
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
      ← Finset.mul_sum]
  have hG0 : Gk N 0 = 0 := by
    unfold Gk R0
    simp
  have hGN : Gk N (N + 1) = R1 (N : ℚ) 0 * Hh (N + 1) 1 := by
    unfold Gk
    rw [if_neg (by omega)]
    have h : Fq (N + 2) (N + 1) = Hh (N + 1) 1 := by
      rw [show N + 2 = (N + 1) + 1 by ring]; exact Fq_eq (N + 1) 1
    rw [h]
  have hF1 : Fq (N + 2) (N + 2) = Hh (N + 2) 0 := by
    have := Fq_eq (N + 2) 0
    simpa using this
  have hF2 : Fq (N + 1) (N + 1) = Hh (N + 1) 0 := by
    have := Fq_eq (N + 1) 0
    simpa using this
  have hF3 : Fq (N + 2) (N + 1) = Hh (N + 1) 1 := by
    rw [show N + 2 = (N + 1) + 1 by ring]; exact Fq_eq (N + 1) 1
  have s1 : Hh (N + 1) 1 = rho_d ((N : ℚ) + 1) 0 * Hh (N + 1) 0 := by
    have := step_d (N + 1) 0
    push_cast at this
    simpa using this
  have s2 : Hh (N + 2) 0 = rho_k ((N : ℚ) + 1) 0 * Hh (N + 1) 0 := by
    have := step_k (N + 1) 0
    push_cast at this
    exact this
  have hb := bd_rat (N : ℚ) (Hh (N + 1) 0) (by positivity)
  rw [hG0, hGN, hsplit] at htel
  rw [hS2, hS1, hS0, hF1, hF2, hF3]
  rw [s1] at htel
  rw [s1, s2]
  linarith [htel, hb]

theorem link (m : ℕ) : (((OMA.S_oeis_a049608.a (m + 1) : ℤ)) : ℚ) = S m := by
  unfold OMA.S_oeis_a049608.a OMA.S_oeis_a049608.T S
  push_cast
  refine Finset.sum_congr rfl (fun j hj => ?_)
  rw [Finset.mem_range] at hj
  unfold Fq
  rw [if_pos (by omega), show m + 1 + 2 + j = m + 3 + j by ring]

end OMA.ZC

open OMA.S_oeis_a049608 OMA.ZC in
theorem OMA.solution : type_of% @OMA.S_oeis_a049608.main := by
  intro n hn
  rcases (by omega : n = 2 ∨ 3 ≤ n) with rfl | h3
  · have a2 : a 2 = 6 := by decide
    have a1 : a 1 = 1 := by decide
    have a0 : a 0 = 0 := by decide
    norm_num [a2, a1, a0]
  · obtain ⟨N, rfl⟩ : ∃ N, n = N + 3 := ⟨n - 3, by omega⟩
    have rq := rec_q N
    have l2 : (((a (N + 3) : ℤ)) : ℚ) = S (N + 2) := link (N + 2)
    have l1 : (((a (N + 2) : ℤ)) : ℚ) = S (N + 1) := link (N + 1)
    have l0 : (((a (N + 1) : ℤ)) : ℚ) = S N := link N
    rw [show N + 3 - 1 = N + 2 by omega, show N + 3 - 2 = N + 1 by omega]
    apply Int.cast_injective (α := ℚ)
    push_cast
    rw [← l2, ← l1, ← l0] at rq
    unfold c2 c1 c0 at rq
    linear_combination rq

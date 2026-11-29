import OMAReductions.R_Erdos142_erdos_142_variants_lower_R4

-- Step Erdos142.erdos_142.variants.lower.R4.H2: hypothesis H2 of reduction Erdos142.erdos_142.variants.lower.R4
-- Credit: @landvaluetaxfan
-- A set free of 2-term arithmetic progressions has at most one element: any two distinct
-- naturals a < b form the 2-term progression {a, b}. Hence the supremum defining `r 2 N`
-- is a supremum of cardinals that are all at most one.

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R4.H2 := by
  intro N
  unfold Erdos142.r Set.IsAPOfLengthFree.maxCard
  apply csSup_le
  · refine ⟨0, ∅, Finset.empty_subset _, ?_, rfl⟩
    intro t ht hAP
    have hte : t = ∅ := by
      ext x
      simp only [Set.mem_empty_iff_false, iff_false]
      exact fun hx => by simpa using ht hx
    rw [hte] at hAP
    exact absurd hAP (Set.not_isAPOfLength_empty (by norm_num : (0 : ℕ∞) < 2))
  · rintro n ⟨S, hS, hfree, rfl⟩
    rw [Finset.card_le_one]
    intro a ha b hb
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hlt
    · have hAP : Set.IsAPOfLength ({a, b} : Set ℕ) 2 := Nat.isAPOfLength_pair hlt
      have hsub : ({a, b} : Set ℕ) ⊆ (S : Set ℕ) := by
        intro x hx
        rcases (by simpa using hx : x = a ∨ x = b) with rfl | rfl
        · simpa using ha
        · simpa using hb
      have hcontra := hfree _ hsub hAP
      norm_num at hcontra
    · have hAP : Set.IsAPOfLength ({b, a} : Set ℕ) 2 := Nat.isAPOfLength_pair hlt
      have hsub : ({b, a} : Set ℕ) ⊆ (S : Set ℕ) := by
        intro x hx
        rcases (by simpa using hx : x = b ∨ x = a) with rfl | rfl
        · simpa using hb
        · simpa using ha
      have hcontra := hfree _ hsub hAP
      norm_num at hcontra

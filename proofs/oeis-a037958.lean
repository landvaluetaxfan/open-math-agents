import OMAStatements.S_oeis_a037958
import Mathlib

namespace OMA.A037958

theorem ch (a b : ℕ) :
    ((Nat.choose (a + b) a : ℕ) : ℚ) = ((a + b).factorial : ℚ) / ((a.factorial : ℚ) * (b.factorial : ℚ)) := by
  rw [Nat.cast_choose ℚ (show a ≤ a + b by omega), show a + b - a = b by omega]

theorem even_id (p : ℕ) :
    -((2 * (p : ℚ) + 19)) * (2 * p + 2) * ((Nat.choose (2 * p + 10) (p + 1) : ℕ) : ℚ)
      + 2 * (2 * p + 10) * ((Nat.choose (2 * p + 9) p : ℕ) : ℚ)
      + 4 * (2 * p + 10) * (2 * p + 9) * ((Nat.choose (2 * p + 8) p : ℕ) : ℚ) = 0 := by
  have c1 := ch (p + 1) (p + 9)
  have c2 := ch p (p + 9)
  have c3 := ch p (p + 8)
  rw [show p + 1 + (p + 9) = 2 * p + 10 by ring] at c1
  rw [show p + (p + 9) = 2 * p + 9 by ring] at c2
  rw [show p + (p + 8) = 2 * p + 8 by ring] at c3
  have f10 : ((2 * p + 10).factorial : ℚ) = (2 * p + 10) * ((2 * p + 9) * ((2 * p + 8).factorial : ℚ)) := by
    rw [show 2 * p + 10 = (2 * p + 8) + 1 + 1 by ring, Nat.factorial_succ (2 * p + 8 + 1),
      Nat.factorial_succ (2 * p + 8)]
    push_cast; ring
  have f9 : ((2 * p + 9).factorial : ℚ) = (2 * p + 9) * ((2 * p + 8).factorial : ℚ) := by
    rw [show 2 * p + 9 = (2 * p + 8) + 1 by ring, Nat.factorial_succ (2 * p + 8)]
    push_cast; ring
  have g1 : ((p + 1).factorial : ℚ) = (p + 1) * (p.factorial : ℚ) := by
    rw [Nat.factorial_succ p]; push_cast; ring
  have g9 : ((p + 9).factorial : ℚ) = (p + 9) * ((p + 8).factorial : ℚ) := by
    rw [show p + 9 = (p + 8) + 1 by ring, Nat.factorial_succ (p + 8)]
    push_cast; ring
  rw [c1, c2, c3, f10, f9, g1, g9]
  have hA : ((2 * p + 8).factorial : ℚ) ≠ 0 := by positivity
  have hB : (p.factorial : ℚ) ≠ 0 := by positivity
  have hD : ((p + 8).factorial : ℚ) ≠ 0 := by positivity
  field_simp
  ring

theorem odd_id (p : ℕ) :
    -((2 * (p : ℚ) + 20)) * (2 * p + 3) * ((Nat.choose (2 * p + 11) (p + 1) : ℕ) : ℚ)
      + 2 * (2 * p + 11) * ((Nat.choose (2 * p + 10) (p + 1) : ℕ) : ℚ)
      + 4 * (2 * p + 11) * (2 * p + 10) * ((Nat.choose (2 * p + 9) p : ℕ) : ℚ) = 0 := by
  have c1 := ch (p + 1) (p + 10)
  have c2 := ch (p + 1) (p + 9)
  have c3 := ch p (p + 9)
  rw [show p + 1 + (p + 10) = 2 * p + 11 by ring] at c1
  rw [show p + 1 + (p + 9) = 2 * p + 10 by ring] at c2
  rw [show p + (p + 9) = 2 * p + 9 by ring] at c3
  have f11 : ((2 * p + 11).factorial : ℚ) = (2 * p + 11) * ((2 * p + 10) * ((2 * p + 9).factorial : ℚ)) := by
    rw [show 2 * p + 11 = (2 * p + 9) + 1 + 1 by ring, Nat.factorial_succ (2 * p + 9 + 1),
      Nat.factorial_succ (2 * p + 9)]
    push_cast; ring
  have f10 : ((2 * p + 10).factorial : ℚ) = (2 * p + 10) * ((2 * p + 9).factorial : ℚ) := by
    rw [show 2 * p + 10 = (2 * p + 9) + 1 by ring, Nat.factorial_succ (2 * p + 9)]
    push_cast; ring
  have g1 : ((p + 1).factorial : ℚ) = (p + 1) * (p.factorial : ℚ) := by
    rw [Nat.factorial_succ p]; push_cast; ring
  have g10 : ((p + 10).factorial : ℚ) = (p + 10) * ((p + 9).factorial : ℚ) := by
    rw [show p + 10 = (p + 9) + 1 by ring, Nat.factorial_succ (p + 9)]
    push_cast; ring
  rw [c1, c2, c3, f11, f10, g1, g10]
  have hA : ((2 * p + 9).factorial : ℚ) ≠ 0 := by positivity
  have hB : (p.factorial : ℚ) ≠ 0 := by positivity
  have hD : ((p + 9).factorial : ℚ) ≠ 0 := by positivity
  field_simp
  ring

end OMA.A037958

open OMA.S_oeis_a037958 OMA.A037958 in
theorem OMA.solution : type_of% @OMA.S_oeis_a037958.main := by
  intro n hn
  by_cases hs : n ≤ 9
  · interval_cases n <;> decide
  · obtain ⟨p, rfl | rfl⟩ : ∃ p, n = 2 * p + 10 ∨ n = 2 * p + 11 := ⟨(n - 10) / 2, by omega⟩
    · have e0 : a (2 * p + 10) = Nat.choose (2 * p + 10) (p + 1) := by
        unfold a; rw [if_neg (by omega), show (2 * p + 10 - 8) / 2 = p + 1 by omega]
      have e1 : a (2 * p + 10 - 1) = Nat.choose (2 * p + 9) p := by
        unfold a; rw [show 2 * p + 10 - 1 = 2 * p + 9 by omega, if_neg (by omega),
          show (2 * p + 9 - 8) / 2 = p by omega]
      have e2 : a (2 * p + 10 - 2) = Nat.choose (2 * p + 8) p := by
        unfold a; rw [show 2 * p + 10 - 2 = 2 * p + 8 by omega, if_neg (by omega),
          show (2 * p + 8 - 8) / 2 = p by omega]
      rw [e0, e1, e2]
      apply Int.cast_injective (α := ℚ)
      push_cast
      linear_combination even_id p
    · have e0 : a (2 * p + 11) = Nat.choose (2 * p + 11) (p + 1) := by
        unfold a; rw [if_neg (by omega), show (2 * p + 11 - 8) / 2 = p + 1 by omega]
      have e1 : a (2 * p + 11 - 1) = Nat.choose (2 * p + 10) (p + 1) := by
        unfold a; rw [show 2 * p + 11 - 1 = 2 * p + 10 by omega, if_neg (by omega),
          show (2 * p + 10 - 8) / 2 = p + 1 by omega]
      have e2 : a (2 * p + 11 - 2) = Nat.choose (2 * p + 9) p := by
        unfold a; rw [show 2 * p + 11 - 2 = 2 * p + 9 by omega, if_neg (by omega),
          show (2 * p + 9 - 8) / 2 = p by omega]
      rw [e0, e1, e2]
      apply Int.cast_injective (α := ℚ)
      push_cast
      linear_combination odd_id p

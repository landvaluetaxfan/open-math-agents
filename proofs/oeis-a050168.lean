import OMAStatements.S_oeis_a050168
import Mathlib

namespace OMA.A050168

noncomputable def cc (q : ℕ) : ℚ := ((Nat.choose (2 * q) q : ℕ) : ℚ)

theorem cb (q : ℕ) : cc (q + 1) = (4 * (q : ℚ) + 2) / ((q : ℚ) + 1) * cc q := by
  have h := Nat.succ_mul_centralBinom_succ q
  rw [Nat.centralBinom_eq_two_mul_choose, Nat.centralBinom_eq_two_mul_choose] at h
  unfold cc
  have h' : (((q + 1 : ℕ) : ℚ)) * ((Nat.choose (2 * (q + 1)) (q + 1) : ℕ) : ℚ)
      = 2 * (2 * (q : ℚ) + 1) * ((Nat.choose (2 * q) q : ℕ) : ℚ) := by
    exact_mod_cast h
  have hq : ((q : ℚ) + 1) ≠ 0 := by positivity
  push_cast at h'
  field_simp
  linarith

theorem cb' (q r : ℕ) (h : r = q + 1) : cc r = (4 * (q : ℚ) + 2) / ((q : ℚ) + 1) * cc q := by
  subst h; exact cb q

theorem half1 (q : ℕ) : ((Nat.choose (2 * q + 1) q : ℕ) : ℚ) * 2 = cc (q + 1) := by
  unfold cc
  have h := Nat.choose_succ_succ (2 * q + 1) q
  rw [show 2 * (q + 1) = 2 * q + 1 + 1 by ring, Nat.choose_succ_succ (2 * q + 1) q]
  have hs : Nat.choose (2 * q + 1) (q + 1) = Nat.choose (2 * q + 1) q := Nat.choose_symm_half q
  rw [hs]; push_cast; ring

theorem half2 (q : ℕ) : ((Nat.choose (2 * q + 1) (q + 1) : ℕ) : ℚ) * 2 = cc (q + 1) := by
  rw [Nat.choose_symm_half q]; exact half1 q

open OMA.S_oeis_a050168 in
theorem ae (n p r : ℕ) (h : n = 2 * p + 2) (hr : r = p + 1) : (a n : ℚ) = 3 / 2 * cc r := by
  subst h; subst hr
  unfold a
  rw [if_neg (by omega), show (2 * p + 2) / 2 = p + 1 by omega, show 2 * p + 2 - 1 = 2 * p + 1 by omega]
  push_cast
  have h2 := half2 p
  unfold cc at h2 ⊢
  rw [show 2 * (p + 1) = 2 * p + 2 by ring] at h2 ⊢
  linarith

open OMA.S_oeis_a050168 in
theorem ao (n p r : ℕ) (h : n = 2 * p + 1) (hr : r = p + 1) : (a n : ℚ) = cc r / 2 + cc p := by
  subst h; subst hr
  unfold a
  rw [if_neg (by omega), show (2 * p + 1) / 2 = p by omega, show 2 * p + 1 - 1 = 2 * p by omega]
  push_cast
  have h1 := half1 p
  unfold cc at h1 ⊢
  rw [show 2 * (p + 1) = 2 * p + 2 by ring] at h1 ⊢
  linarith

end OMA.A050168

open OMA.S_oeis_a050168 OMA.A050168 in
theorem OMA.solution : type_of% @OMA.S_oeis_a050168.main := by
  intro n hn
  by_cases hs : n ≤ 3
  · interval_cases n <;> decide
  · obtain ⟨p, rfl | rfl⟩ : ∃ p, n = 2 * p + 4 ∨ n = 2 * p + 5 := ⟨(n - 4) / 2, by omega⟩
    · rw [show 2 * p + 4 - 1 = 2 * p + 3 by omega, show 2 * p + 4 - 2 = 2 * p + 2 by omega,
        show 2 * p + 4 - 3 = 2 * p + 1 by omega]
      apply Int.cast_injective (α := ℚ)
      push_cast
      rw [ae (2 * p + 4) (p + 1) (p + 2) (by ring) (by ring), ao (2 * p + 3) (p + 1) (p + 2) (by ring) (by ring),
        ae (2 * p + 2) p (p + 1) (by ring) (by ring), ao (2 * p + 1) p (p + 1) (by ring) rfl]
      have r1 := cb' p (p + 1) rfl
      have r2 := cb' (p + 1) (p + 2) rfl
      push_cast at r2
      rw [r2, r1]
      have hp : ((p : ℚ) + 1) ≠ 0 := by positivity
      have hp2 : ((p : ℚ) + 1 + 1) ≠ 0 := by positivity
      field_simp
      ring
    · rw [show 2 * p + 5 - 1 = 2 * p + 4 by omega, show 2 * p + 5 - 2 = 2 * p + 3 by omega,
        show 2 * p + 5 - 3 = 2 * p + 2 by omega]
      apply Int.cast_injective (α := ℚ)
      push_cast
      rw [ao (2 * p + 5) (p + 2) (p + 3) (by ring) (by ring), ae (2 * p + 4) (p + 1) (p + 2) (by ring) (by ring),
        ao (2 * p + 3) (p + 1) (p + 2) (by ring) (by ring), ae (2 * p + 2) p (p + 1) (by ring) (by ring)]
      have r1 := cb' p (p + 1) rfl
      have r2 := cb' (p + 1) (p + 2) rfl
      have r3 := cb' (p + 2) (p + 3) rfl
      push_cast at r2 r3
      rw [r3, r2, r1]
      have hp : ((p : ℚ) + 1) ≠ 0 := by positivity
      have hp2 : ((p : ℚ) + 1 + 1) ≠ 0 := by positivity
      have hp3 : ((p : ℚ) + 2 + 1) ≠ 0 := by positivity
      field_simp
      ring

import OMAStatements.S_oeis_a274272
import Mathlib

open Finset

namespace OMA.H4

theorem sum_Icc_range (a b : ℕ) (f : ℕ → ℕ) :
    ∑ i ∈ Icc a b, f i = ∑ t ∈ range (b + 1 - a), f (a + t) := by
  have h : Icc a b = Ico a (b + 1) := by
    ext x
    simp only [Finset.mem_Icc, Finset.mem_Ico]
    omega
  rw [h, Finset.sum_Ico_eq_sum_range]

def P3 (m : ℕ) : ℕ := ∑ j ∈ Icc 1 (m / 3), ((m - j) / 2 + 1 - j)

theorem P3_shift (m : ℕ) : P3 (m + 6) = P3 m + m + 3 := by
  unfold P3
  rw [show (m + 6) / 3 = m / 3 + 1 + 1 by omega,
    Finset.sum_Icc_succ_top (show 1 ≤ m / 3 + 1 + 1 by omega),
    Finset.sum_Icc_succ_top (show 1 ≤ m / 3 + 1 by omega)]
  have key : ∑ j ∈ Icc 1 (m / 3), ((m + 6 - j) / 2 + 1 - j)
      = ∑ j ∈ Icc 1 (m / 3), ((m - j) / 2 + 1 - j) + 3 * (m / 3) := by
    have h3 : 3 * (m / 3) = ∑ _j ∈ Icc 1 (m / 3), 3 := by simp [mul_comm]
    rw [h3, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun j hj => ?_)
    rw [Finset.mem_Icc] at hj
    omega
  rw [key]
  omega

def E6 (m : ℕ) : ℤ :=
  if m % 6 = 0 then 0 else if m % 6 = 1 then -1 else if m % 6 = 2 then -4
  else if m % 6 = 3 then 3 else if m % 6 = 4 then -4 else -1

theorem P3_f (m : ℕ) : 12 * (P3 m : ℤ) = (m : ℤ) ^ 2 + E6 m := by
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    by_cases hm : m < 6
    · interval_cases m <;> decide
    · obtain ⟨x, rfl⟩ : ∃ x, m = x + 6 := ⟨m - 6, by omega⟩
      have h := ih x (by omega)
      have e : E6 (x + 6) = E6 x := by unfold E6; simp only [show (x + 6) % 6 = x % 6 by omega]
      rw [P3_shift, e]
      push_cast
      linarith

def S4 (n : ℕ) : ℕ := ∑ t ∈ range (n / 4), P3 (n - 1 - 4 * t)

theorem S4_shift (n : ℕ) : S4 (n + 4) = S4 n + P3 (n + 3) := by
  unfold S4
  rw [show (n + 4) / 4 = n / 4 + 1 by omega, Finset.sum_range_succ']
  have h : ∀ t ∈ range (n / 4), P3 (n + 4 - 1 - 4 * (t + 1)) = P3 (n - 1 - 4 * t) := by
    intro t ht
    rw [Finset.mem_range] at ht
    congr 1
    omega
  rw [Finset.sum_congr rfl h, show n + 4 - 1 - 4 * 0 = n + 3 by omega]

theorem T_eq (n k : ℕ) (hk : 4 * k ≤ n) :
    ∑ j ∈ Icc k ((n - k) / 3), ∑ _i ∈ Icc j ((n - j - k) / 2), (1 : ℕ) = P3 (n + 3 - 4 * k) := by
  unfold P3
  rw [sum_Icc_range k, sum_Icc_range 1]
  rw [show (n + 3 - 4 * k) / 3 + 1 - 1 = (n - k) / 3 + 1 - k by omega]
  refine Finset.sum_congr rfl (fun t ht => ?_)
  rw [Finset.mem_range] at ht
  simp only [Finset.sum_const, Nat.card_Icc, smul_eq_mul, mul_one]
  omega

theorem S4_step0 (q : ℕ) (ih : S4 (12 * q + 0) = 0 + 0 * q + 3 * q ^ 2 + 12 * q ^ 3) :
    S4 (12 * (q + 1) + 0) = 0 + 0 * (q + 1) + 3 * (q + 1) ^ 2 + 12 * (q + 1) ^ 3 := by
  have h1 := S4_shift (12 * q + 0)
  have h2 := S4_shift (12 * q + 0 + 4)
  have h3 := S4_shift (12 * q + 0 + 4 + 4)
  have f1 := P3_f (12 * q + 0 + 3)
  have f2 := P3_f (12 * q + 0 + 4 + 3)
  have f3 := P3_f (12 * q + 0 + 4 + 4 + 3)
  have c1 : (12 * q + 0 + 3) % 6 = 3 := by omega
  have c2 : (12 * q + 0 + 4 + 3) % 6 = 1 := by omega
  have c3 : (12 * q + 0 + 4 + 4 + 3) % 6 = 5 := by omega
  simp only [E6, c1, c2, c3] at f1 f2 f3
  norm_num at f1 f2 f3
  rw [show 12 * (q + 1) + 0 = 12 * q + 0 + 4 + 4 + 4 by ring, h3, h2, h1, ih]
  zify
  linarith

theorem S4_step1 (q : ℕ) (ih : S4 (12 * q + 1) = 0 + 0 * q + 6 * q ^ 2 + 12 * q ^ 3) :
    S4 (12 * (q + 1) + 1) = 0 + 0 * (q + 1) + 6 * (q + 1) ^ 2 + 12 * (q + 1) ^ 3 := by
  have h1 := S4_shift (12 * q + 1)
  have h2 := S4_shift (12 * q + 1 + 4)
  have h3 := S4_shift (12 * q + 1 + 4 + 4)
  have f1 := P3_f (12 * q + 1 + 3)
  have f2 := P3_f (12 * q + 1 + 4 + 3)
  have f3 := P3_f (12 * q + 1 + 4 + 4 + 3)
  have c1 : (12 * q + 1 + 3) % 6 = 4 := by omega
  have c2 : (12 * q + 1 + 4 + 3) % 6 = 2 := by omega
  have c3 : (12 * q + 1 + 4 + 4 + 3) % 6 = 0 := by omega
  simp only [E6, c1, c2, c3] at f1 f2 f3
  norm_num at f1 f2 f3
  rw [show 12 * (q + 1) + 1 = 12 * q + 1 + 4 + 4 + 4 by ring, h3, h2, h1, ih]
  zify
  linarith

theorem S4_step2 (q : ℕ) (ih : S4 (12 * q + 2) = 0 + 2 * q + 9 * q ^ 2 + 12 * q ^ 3) :
    S4 (12 * (q + 1) + 2) = 0 + 2 * (q + 1) + 9 * (q + 1) ^ 2 + 12 * (q + 1) ^ 3 := by
  have h1 := S4_shift (12 * q + 2)
  have h2 := S4_shift (12 * q + 2 + 4)
  have h3 := S4_shift (12 * q + 2 + 4 + 4)
  have f1 := P3_f (12 * q + 2 + 3)
  have f2 := P3_f (12 * q + 2 + 4 + 3)
  have f3 := P3_f (12 * q + 2 + 4 + 4 + 3)
  have c1 : (12 * q + 2 + 3) % 6 = 5 := by omega
  have c2 : (12 * q + 2 + 4 + 3) % 6 = 3 := by omega
  have c3 : (12 * q + 2 + 4 + 4 + 3) % 6 = 1 := by omega
  simp only [E6, c1, c2, c3] at f1 f2 f3
  norm_num at f1 f2 f3
  rw [show 12 * (q + 1) + 2 = 12 * q + 2 + 4 + 4 + 4 by ring, h3, h2, h1, ih]
  zify
  linarith

theorem S4_step3 (q : ℕ) (ih : S4 (12 * q + 3) = 0 + 3 * q + 12 * q ^ 2 + 12 * q ^ 3) :
    S4 (12 * (q + 1) + 3) = 0 + 3 * (q + 1) + 12 * (q + 1) ^ 2 + 12 * (q + 1) ^ 3 := by
  have h1 := S4_shift (12 * q + 3)
  have h2 := S4_shift (12 * q + 3 + 4)
  have h3 := S4_shift (12 * q + 3 + 4 + 4)
  have f1 := P3_f (12 * q + 3 + 3)
  have f2 := P3_f (12 * q + 3 + 4 + 3)
  have f3 := P3_f (12 * q + 3 + 4 + 4 + 3)
  have c1 : (12 * q + 3 + 3) % 6 = 0 := by omega
  have c2 : (12 * q + 3 + 4 + 3) % 6 = 4 := by omega
  have c3 : (12 * q + 3 + 4 + 4 + 3) % 6 = 2 := by omega
  simp only [E6, c1, c2, c3] at f1 f2 f3
  norm_num at f1 f2 f3
  rw [show 12 * (q + 1) + 3 = 12 * q + 3 + 4 + 4 + 4 by ring, h3, h2, h1, ih]
  zify
  linarith

theorem S4_step4 (q : ℕ) (ih : S4 (12 * q + 4) = 1 + 6 * q + 15 * q ^ 2 + 12 * q ^ 3) :
    S4 (12 * (q + 1) + 4) = 1 + 6 * (q + 1) + 15 * (q + 1) ^ 2 + 12 * (q + 1) ^ 3 := by
  have h1 := S4_shift (12 * q + 4)
  have h2 := S4_shift (12 * q + 4 + 4)
  have h3 := S4_shift (12 * q + 4 + 4 + 4)
  have f1 := P3_f (12 * q + 4 + 3)
  have f2 := P3_f (12 * q + 4 + 4 + 3)
  have f3 := P3_f (12 * q + 4 + 4 + 4 + 3)
  have c1 : (12 * q + 4 + 3) % 6 = 1 := by omega
  have c2 : (12 * q + 4 + 4 + 3) % 6 = 5 := by omega
  have c3 : (12 * q + 4 + 4 + 4 + 3) % 6 = 3 := by omega
  simp only [E6, c1, c2, c3] at f1 f2 f3
  norm_num at f1 f2 f3
  rw [show 12 * (q + 1) + 4 = 12 * q + 4 + 4 + 4 + 4 by ring, h3, h2, h1, ih]
  zify
  linarith

theorem S4_step5 (q : ℕ) (ih : S4 (12 * q + 5) = 1 + 8 * q + 18 * q ^ 2 + 12 * q ^ 3) :
    S4 (12 * (q + 1) + 5) = 1 + 8 * (q + 1) + 18 * (q + 1) ^ 2 + 12 * (q + 1) ^ 3 := by
  have h1 := S4_shift (12 * q + 5)
  have h2 := S4_shift (12 * q + 5 + 4)
  have h3 := S4_shift (12 * q + 5 + 4 + 4)
  have f1 := P3_f (12 * q + 5 + 3)
  have f2 := P3_f (12 * q + 5 + 4 + 3)
  have f3 := P3_f (12 * q + 5 + 4 + 4 + 3)
  have c1 : (12 * q + 5 + 3) % 6 = 2 := by omega
  have c2 : (12 * q + 5 + 4 + 3) % 6 = 0 := by omega
  have c3 : (12 * q + 5 + 4 + 4 + 3) % 6 = 4 := by omega
  simp only [E6, c1, c2, c3] at f1 f2 f3
  norm_num at f1 f2 f3
  rw [show 12 * (q + 1) + 5 = 12 * q + 5 + 4 + 4 + 4 by ring, h3, h2, h1, ih]
  zify
  linarith

theorem S4_step6 (q : ℕ) (ih : S4 (12 * q + 6) = 2 + 12 * q + 21 * q ^ 2 + 12 * q ^ 3) :
    S4 (12 * (q + 1) + 6) = 2 + 12 * (q + 1) + 21 * (q + 1) ^ 2 + 12 * (q + 1) ^ 3 := by
  have h1 := S4_shift (12 * q + 6)
  have h2 := S4_shift (12 * q + 6 + 4)
  have h3 := S4_shift (12 * q + 6 + 4 + 4)
  have f1 := P3_f (12 * q + 6 + 3)
  have f2 := P3_f (12 * q + 6 + 4 + 3)
  have f3 := P3_f (12 * q + 6 + 4 + 4 + 3)
  have c1 : (12 * q + 6 + 3) % 6 = 3 := by omega
  have c2 : (12 * q + 6 + 4 + 3) % 6 = 1 := by omega
  have c3 : (12 * q + 6 + 4 + 4 + 3) % 6 = 5 := by omega
  simp only [E6, c1, c2, c3] at f1 f2 f3
  norm_num at f1 f2 f3
  rw [show 12 * (q + 1) + 6 = 12 * q + 6 + 4 + 4 + 4 by ring, h3, h2, h1, ih]
  zify
  linarith

theorem S4_step7 (q : ℕ) (ih : S4 (12 * q + 7) = 3 + 15 * q + 24 * q ^ 2 + 12 * q ^ 3) :
    S4 (12 * (q + 1) + 7) = 3 + 15 * (q + 1) + 24 * (q + 1) ^ 2 + 12 * (q + 1) ^ 3 := by
  have h1 := S4_shift (12 * q + 7)
  have h2 := S4_shift (12 * q + 7 + 4)
  have h3 := S4_shift (12 * q + 7 + 4 + 4)
  have f1 := P3_f (12 * q + 7 + 3)
  have f2 := P3_f (12 * q + 7 + 4 + 3)
  have f3 := P3_f (12 * q + 7 + 4 + 4 + 3)
  have c1 : (12 * q + 7 + 3) % 6 = 4 := by omega
  have c2 : (12 * q + 7 + 4 + 3) % 6 = 2 := by omega
  have c3 : (12 * q + 7 + 4 + 4 + 3) % 6 = 0 := by omega
  simp only [E6, c1, c2, c3] at f1 f2 f3
  norm_num at f1 f2 f3
  rw [show 12 * (q + 1) + 7 = 12 * q + 7 + 4 + 4 + 4 by ring, h3, h2, h1, ih]
  zify
  linarith

theorem S4_step8 (q : ℕ) (ih : S4 (12 * q + 8) = 5 + 20 * q + 27 * q ^ 2 + 12 * q ^ 3) :
    S4 (12 * (q + 1) + 8) = 5 + 20 * (q + 1) + 27 * (q + 1) ^ 2 + 12 * (q + 1) ^ 3 := by
  have h1 := S4_shift (12 * q + 8)
  have h2 := S4_shift (12 * q + 8 + 4)
  have h3 := S4_shift (12 * q + 8 + 4 + 4)
  have f1 := P3_f (12 * q + 8 + 3)
  have f2 := P3_f (12 * q + 8 + 4 + 3)
  have f3 := P3_f (12 * q + 8 + 4 + 4 + 3)
  have c1 : (12 * q + 8 + 3) % 6 = 5 := by omega
  have c2 : (12 * q + 8 + 4 + 3) % 6 = 3 := by omega
  have c3 : (12 * q + 8 + 4 + 4 + 3) % 6 = 1 := by omega
  simp only [E6, c1, c2, c3] at f1 f2 f3
  norm_num at f1 f2 f3
  rw [show 12 * (q + 1) + 8 = 12 * q + 8 + 4 + 4 + 4 by ring, h3, h2, h1, ih]
  zify
  linarith

theorem S4_step9 (q : ℕ) (ih : S4 (12 * q + 9) = 6 + 24 * q + 30 * q ^ 2 + 12 * q ^ 3) :
    S4 (12 * (q + 1) + 9) = 6 + 24 * (q + 1) + 30 * (q + 1) ^ 2 + 12 * (q + 1) ^ 3 := by
  have h1 := S4_shift (12 * q + 9)
  have h2 := S4_shift (12 * q + 9 + 4)
  have h3 := S4_shift (12 * q + 9 + 4 + 4)
  have f1 := P3_f (12 * q + 9 + 3)
  have f2 := P3_f (12 * q + 9 + 4 + 3)
  have f3 := P3_f (12 * q + 9 + 4 + 4 + 3)
  have c1 : (12 * q + 9 + 3) % 6 = 0 := by omega
  have c2 : (12 * q + 9 + 4 + 3) % 6 = 4 := by omega
  have c3 : (12 * q + 9 + 4 + 4 + 3) % 6 = 2 := by omega
  simp only [E6, c1, c2, c3] at f1 f2 f3
  norm_num at f1 f2 f3
  rw [show 12 * (q + 1) + 9 = 12 * q + 9 + 4 + 4 + 4 by ring, h3, h2, h1, ih]
  zify
  linarith

theorem S4_step10 (q : ℕ) (ih : S4 (12 * q + 10) = 9 + 30 * q + 33 * q ^ 2 + 12 * q ^ 3) :
    S4 (12 * (q + 1) + 10) = 9 + 30 * (q + 1) + 33 * (q + 1) ^ 2 + 12 * (q + 1) ^ 3 := by
  have h1 := S4_shift (12 * q + 10)
  have h2 := S4_shift (12 * q + 10 + 4)
  have h3 := S4_shift (12 * q + 10 + 4 + 4)
  have f1 := P3_f (12 * q + 10 + 3)
  have f2 := P3_f (12 * q + 10 + 4 + 3)
  have f3 := P3_f (12 * q + 10 + 4 + 4 + 3)
  have c1 : (12 * q + 10 + 3) % 6 = 1 := by omega
  have c2 : (12 * q + 10 + 4 + 3) % 6 = 5 := by omega
  have c3 : (12 * q + 10 + 4 + 4 + 3) % 6 = 3 := by omega
  simp only [E6, c1, c2, c3] at f1 f2 f3
  norm_num at f1 f2 f3
  rw [show 12 * (q + 1) + 10 = 12 * q + 10 + 4 + 4 + 4 by ring, h3, h2, h1, ih]
  zify
  linarith

theorem S4_step11 (q : ℕ) (ih : S4 (12 * q + 11) = 11 + 35 * q + 36 * q ^ 2 + 12 * q ^ 3) :
    S4 (12 * (q + 1) + 11) = 11 + 35 * (q + 1) + 36 * (q + 1) ^ 2 + 12 * (q + 1) ^ 3 := by
  have h1 := S4_shift (12 * q + 11)
  have h2 := S4_shift (12 * q + 11 + 4)
  have h3 := S4_shift (12 * q + 11 + 4 + 4)
  have f1 := P3_f (12 * q + 11 + 3)
  have f2 := P3_f (12 * q + 11 + 4 + 3)
  have f3 := P3_f (12 * q + 11 + 4 + 4 + 3)
  have c1 : (12 * q + 11 + 3) % 6 = 2 := by omega
  have c2 : (12 * q + 11 + 4 + 3) % 6 = 0 := by omega
  have c3 : (12 * q + 11 + 4 + 4 + 3) % 6 = 4 := by omega
  simp only [E6, c1, c2, c3] at f1 f2 f3
  norm_num at f1 f2 f3
  rw [show 12 * (q + 1) + 11 = 12 * q + 11 + 4 + 4 + 4 by ring, h3, h2, h1, ih]
  zify
  linarith

theorem S4_cf (q : ℕ) :
    S4 (12 * q + 0) = 0 + 0 * q + 3 * q ^ 2 + 12 * q ^ 3 ∧
    S4 (12 * q + 1) = 0 + 0 * q + 6 * q ^ 2 + 12 * q ^ 3 ∧
    S4 (12 * q + 2) = 0 + 2 * q + 9 * q ^ 2 + 12 * q ^ 3 ∧
    S4 (12 * q + 3) = 0 + 3 * q + 12 * q ^ 2 + 12 * q ^ 3 ∧
    S4 (12 * q + 4) = 1 + 6 * q + 15 * q ^ 2 + 12 * q ^ 3 ∧
    S4 (12 * q + 5) = 1 + 8 * q + 18 * q ^ 2 + 12 * q ^ 3 ∧
    S4 (12 * q + 6) = 2 + 12 * q + 21 * q ^ 2 + 12 * q ^ 3 ∧
    S4 (12 * q + 7) = 3 + 15 * q + 24 * q ^ 2 + 12 * q ^ 3 ∧
    S4 (12 * q + 8) = 5 + 20 * q + 27 * q ^ 2 + 12 * q ^ 3 ∧
    S4 (12 * q + 9) = 6 + 24 * q + 30 * q ^ 2 + 12 * q ^ 3 ∧
    S4 (12 * q + 10) = 9 + 30 * q + 33 * q ^ 2 + 12 * q ^ 3 ∧
    S4 (12 * q + 11) = 11 + 35 * q + 36 * q ^ 2 + 12 * q ^ 3 := by
  induction q with
  | zero => refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> decide
  | succ q ih =>
    obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11⟩ := ih
    exact ⟨S4_step0 q h0, S4_step1 q h1, S4_step2 q h2, S4_step3 q h3, S4_step4 q h4,
      S4_step5 q h5, S4_step6 q h6, S4_step7 q h7, S4_step8 q h8, S4_step9 q h9,
      S4_step10 q h10, S4_step11 q h11⟩

theorem R_eq (N : ℕ) :
    ∑ d ∈ range (N / 4 + 1), ∑ c ∈ Icc d ((N - d) / 3), ∑ _b ∈ Icc c ((N - c - d) / 2), (1 : ℕ)
      = S4 N + P3 (N + 3) := by
  have h : ∀ d ∈ range (N / 4 + 1),
      ∑ c ∈ Icc d ((N - d) / 3), ∑ _b ∈ Icc c ((N - c - d) / 2), (1 : ℕ) = P3 (N + 3 - 4 * d) := by
    intro d hd
    rw [Finset.mem_range] at hd
    exact T_eq N d (by omega)
  rw [Finset.sum_congr rfl h, Finset.sum_range_succ']
  unfold S4
  have h2 : ∀ t ∈ range (N / 4), P3 (N + 3 - 4 * (t + 1)) = P3 (N - 1 - 4 * t) := by
    intro t ht
    rw [Finset.mem_range] at ht
    congr 1
    omega
  rw [Finset.sum_congr rfl h2, show N + 3 - 4 * 0 = N + 3 by omega]

theorem R_cf1 (q : ℕ) : S4 (12 * q + 1) + P3 (12 * q + 1 + 3) = 1 + 8 * q + 18 * q ^ 2 + 12 * q ^ 3 := by
  obtain ⟨u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11⟩ := S4_cf q
  have f := P3_f (12 * q + 1 + 3)
  have c : (12 * q + 1 + 3) % 6 = 4 := by omega
  simp only [E6, c] at f
  norm_num at f
  rw [u1]
  zify
  linarith

theorem R_cf3 (q : ℕ) : S4 (12 * q + 3) + P3 (12 * q + 3 + 3) = 3 + 15 * q + 24 * q ^ 2 + 12 * q ^ 3 := by
  obtain ⟨u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11⟩ := S4_cf q
  have f := P3_f (12 * q + 3 + 3)
  have c : (12 * q + 3 + 3) % 6 = 0 := by omega
  simp only [E6, c] at f
  norm_num at f
  rw [u3]
  zify
  linarith

theorem R_cf5 (q : ℕ) : S4 (12 * q + 5) + P3 (12 * q + 5 + 3) = 6 + 24 * q + 30 * q ^ 2 + 12 * q ^ 3 := by
  obtain ⟨u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11⟩ := S4_cf q
  have f := P3_f (12 * q + 5 + 3)
  have c : (12 * q + 5 + 3) % 6 = 2 := by omega
  simp only [E6, c] at f
  norm_num at f
  rw [u5]
  zify
  linarith

theorem R_cf9 (q : ℕ) : S4 (12 * q + 9) + P3 (12 * q + 9 + 3) = 18 + 48 * q + 42 * q ^ 2 + 12 * q ^ 3 := by
  obtain ⟨u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11⟩ := S4_cf q
  have f := P3_f (12 * q + 9 + 3)
  have c : (12 * q + 9 + 3) % 6 = 0 := by omega
  simp only [E6, c] at f
  norm_num at f
  rw [u9]
  zify
  linarith

theorem pow5_mod (n : ℕ) : (n % 2 = 0 ∧ 5 ^ n % 12 = 1) ∨ (n % 2 = 1 ∧ 5 ^ n % 12 = 5) := by
  induction n with
  | zero => norm_num
  | succ n ih => rw [pow_succ]; omega

open OMA.S_oeis_a274272 in
theorem cf1 (n : ℕ) : 144 * (a n : ℤ) = 57 + 8 * (-1) ^ n + 63 * 5 ^ n + 15 * (5 ^ n) ^ 2 + (5 ^ n) ^ 3 := by
  unfold a
  rw [R_eq (5 ^ n)]
  have hmod := pow5_mod n
  have hneg : (-1 : ℤ) ^ n = if n % 2 = 0 then 1 else -1 := by
    rcases Nat.even_or_odd n with he | ho
    · rw [he.neg_one_pow, if_pos (Nat.even_iff.mp he)]
    · rw [ho.neg_one_pow, if_neg (by have := Nat.odd_iff.mp ho; omega)]
  have e : ((5 ^ n : ℕ) : ℤ) = (5 : ℤ) ^ n := by push_cast; rfl
  rw [hneg, ← e]
  generalize 5 ^ n = N at hmod ⊢
  push_cast
  rcases hmod with ⟨hp, h⟩ | ⟨hp, h⟩
  · obtain ⟨q, rfl⟩ : ∃ q, N = 12 * q + 1 := ⟨N / 12, by omega⟩
    rw [if_pos hp, ← Nat.cast_add, R_cf1]
    push_cast
    ring
  · obtain ⟨q, rfl⟩ : ∃ q, N = 12 * q + 5 := ⟨N / 12, by omega⟩
    rw [if_neg (by omega), ← Nat.cast_add, R_cf5]
    push_cast
    ring

theorem cf1' (n : ℕ) : 144 * (OMA.S_oeis_a274272.a n : ℤ) = 57 + 8 * (-1) ^ n + 63 * 5 ^ n + 3 * 5 ^ (1 + 2 * n) + 125 ^ n := by
  rw [cf1 n]
  have e1 : (5 : ℤ) ^ (1 + 2 * n) = 5 * ((5 : ℤ) ^ n) ^ 2 := by
    rw [pow_add, pow_mul']; ring
  have e2 : (125 : ℤ) ^ n = ((5 : ℤ) ^ n) ^ 3 := by
    rw [← pow_mul, mul_comm n 3, pow_mul]; norm_num
  rw [e1, e2]; ring

end OMA.H4

open OMA.S_oeis_a274272 OMA.H4 in
theorem OMA.solution : type_of% @OMA.S_oeis_a274272.main := by
  refine ⟨cf1', ?_⟩
  intro n hn
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 5 := ⟨n - 5, by omega⟩
  rw [show m + 5 - 1 = m + 4 by omega, show m + 5 - 2 = m + 3 by omega,
    show m + 5 - 3 = m + 2 by omega, show m + 5 - 4 = m + 1 by omega, show m + 5 - 5 = m by omega]
  have h0 := cf1 (m + 5)
  have h1 := cf1 (m + 4)
  have h2 := cf1 (m + 3)
  have h3 := cf1 (m + 2)
  have h4 := cf1 (m + 1)
  have h5 := cf1 m
  ring_nf at h0 h1 h2 h3 h4 h5 ⊢
  linarith

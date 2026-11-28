import OMAStatements.S_oeis_a308775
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

open OMA.S_oeis_a308775 in
theorem a_eq (n : ℕ) : a n = n * S4 n := by
  unfold a
  have h1 : ∀ k ∈ Icc 1 (n / 4),
      ∑ j ∈ Icc k ((n - k) / 3), ∑ i ∈ Icc j ((n - j - k) / 2), (k + j + i + (n - i - j - k))
        = n * P3 (n + 3 - 4 * k) := by
    intro k hk
    rw [Finset.mem_Icc] at hk
    rw [← T_eq n k (by omega), Finset.mul_sum]
    refine Finset.sum_congr rfl (fun j hj => ?_)
    rw [Finset.mem_Icc] at hj
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun i hi => ?_)
    rw [Finset.mem_Icc] at hi
    omega
  rw [Finset.sum_congr rfl h1, ← Finset.mul_sum]
  congr 1
  rw [sum_Icc_range]
  unfold S4
  rw [show n / 4 + 1 - 1 = n / 4 by omega]
  refine Finset.sum_congr rfl (fun t ht => ?_)
  rw [Finset.mem_range] at ht
  congr 1
  omega

end OMA.H4

open OMA.S_oeis_a308775 OMA.H4 in
theorem OMA.solution : type_of% @OMA.S_oeis_a308775.main := by
  intro n hn
  obtain ⟨q, r, hr, rfl⟩ : ∃ q r, r < 12 ∧ n = 12 * q + r := ⟨n / 12, n % 12, by omega, by omega⟩
  interval_cases r
  · obtain ⟨p, rfl⟩ : ∃ p, q = p + 2 := ⟨q - 2, by omega⟩
    have k2 : 12 * (p + 2) + 0 - 2 = 12 * (p + 1) + 10 := by omega
    have k3 : 12 * (p + 2) + 0 - 3 = 12 * (p + 1) + 9 := by omega
    have k4 : 12 * (p + 2) + 0 - 4 = 12 * (p + 1) + 8 := by omega
    have k5 : 12 * (p + 2) + 0 - 5 = 12 * (p + 1) + 7 := by omega
    have k6 : 12 * (p + 2) + 0 - 6 = 12 * (p + 1) + 6 := by omega
    have k7 : 12 * (p + 2) + 0 - 7 = 12 * (p + 1) + 5 := by omega
    have k9 : 12 * (p + 2) + 0 - 9 = 12 * (p + 1) + 3 := by omega
    have k10 : 12 * (p + 2) + 0 - 10 = 12 * (p + 1) + 2 := by omega
    have k11 : 12 * (p + 2) + 0 - 11 = 12 * (p + 1) + 1 := by omega
    have k12 : 12 * (p + 2) + 0 - 12 = 12 * (p + 1) + 0 := by omega
    have k13 : 12 * (p + 2) + 0 - 13 = 12 * (p + 0) + 11 := by omega
    have k14 : 12 * (p + 2) + 0 - 14 = 12 * (p + 0) + 10 := by omega
    have k16 : 12 * (p + 2) + 0 - 16 = 12 * (p + 0) + 8 := by omega
    rw [k2, k3, k4, k5, k6, k7, k9, k10, k11, k12, k13, k14, k16]
    obtain ⟨u0_0, u0_1, u0_2, u0_3, u0_4, u0_5, u0_6, u0_7, u0_8, u0_9, u0_10, u0_11⟩ := S4_cf (p + 0)
    obtain ⟨u1_0, u1_1, u1_2, u1_3, u1_4, u1_5, u1_6, u1_7, u1_8, u1_9, u1_10, u1_11⟩ := S4_cf (p + 1)
    obtain ⟨u2_0, u2_1, u2_2, u2_3, u2_4, u2_5, u2_6, u2_7, u2_8, u2_9, u2_10, u2_11⟩ := S4_cf (p + 2)
    simp only [a_eq]
    rw [u2_0, u1_10, u1_9, u1_8, u1_7, u1_6, u1_5, u1_3, u1_2, u1_1, u1_0, u0_11, u0_10, u0_8]
    push_cast
    ring
  · obtain ⟨p, rfl⟩ : ∃ p, q = p + 2 := ⟨q - 2, by omega⟩
    have k2 : 12 * (p + 2) + 1 - 2 = 12 * (p + 1) + 11 := by omega
    have k3 : 12 * (p + 2) + 1 - 3 = 12 * (p + 1) + 10 := by omega
    have k4 : 12 * (p + 2) + 1 - 4 = 12 * (p + 1) + 9 := by omega
    have k5 : 12 * (p + 2) + 1 - 5 = 12 * (p + 1) + 8 := by omega
    have k6 : 12 * (p + 2) + 1 - 6 = 12 * (p + 1) + 7 := by omega
    have k7 : 12 * (p + 2) + 1 - 7 = 12 * (p + 1) + 6 := by omega
    have k9 : 12 * (p + 2) + 1 - 9 = 12 * (p + 1) + 4 := by omega
    have k10 : 12 * (p + 2) + 1 - 10 = 12 * (p + 1) + 3 := by omega
    have k11 : 12 * (p + 2) + 1 - 11 = 12 * (p + 1) + 2 := by omega
    have k12 : 12 * (p + 2) + 1 - 12 = 12 * (p + 1) + 1 := by omega
    have k13 : 12 * (p + 2) + 1 - 13 = 12 * (p + 1) + 0 := by omega
    have k14 : 12 * (p + 2) + 1 - 14 = 12 * (p + 0) + 11 := by omega
    have k16 : 12 * (p + 2) + 1 - 16 = 12 * (p + 0) + 9 := by omega
    rw [k2, k3, k4, k5, k6, k7, k9, k10, k11, k12, k13, k14, k16]
    obtain ⟨u0_0, u0_1, u0_2, u0_3, u0_4, u0_5, u0_6, u0_7, u0_8, u0_9, u0_10, u0_11⟩ := S4_cf (p + 0)
    obtain ⟨u1_0, u1_1, u1_2, u1_3, u1_4, u1_5, u1_6, u1_7, u1_8, u1_9, u1_10, u1_11⟩ := S4_cf (p + 1)
    obtain ⟨u2_0, u2_1, u2_2, u2_3, u2_4, u2_5, u2_6, u2_7, u2_8, u2_9, u2_10, u2_11⟩ := S4_cf (p + 2)
    simp only [a_eq]
    rw [u2_1, u1_11, u1_10, u1_9, u1_8, u1_7, u1_6, u1_4, u1_3, u1_2, u1_1, u1_0, u0_11, u0_9]
    push_cast
    ring
  · obtain ⟨p, rfl⟩ : ∃ p, q = p + 2 := ⟨q - 2, by omega⟩
    have k2 : 12 * (p + 2) + 2 - 2 = 12 * (p + 2) + 0 := by omega
    have k3 : 12 * (p + 2) + 2 - 3 = 12 * (p + 1) + 11 := by omega
    have k4 : 12 * (p + 2) + 2 - 4 = 12 * (p + 1) + 10 := by omega
    have k5 : 12 * (p + 2) + 2 - 5 = 12 * (p + 1) + 9 := by omega
    have k6 : 12 * (p + 2) + 2 - 6 = 12 * (p + 1) + 8 := by omega
    have k7 : 12 * (p + 2) + 2 - 7 = 12 * (p + 1) + 7 := by omega
    have k9 : 12 * (p + 2) + 2 - 9 = 12 * (p + 1) + 5 := by omega
    have k10 : 12 * (p + 2) + 2 - 10 = 12 * (p + 1) + 4 := by omega
    have k11 : 12 * (p + 2) + 2 - 11 = 12 * (p + 1) + 3 := by omega
    have k12 : 12 * (p + 2) + 2 - 12 = 12 * (p + 1) + 2 := by omega
    have k13 : 12 * (p + 2) + 2 - 13 = 12 * (p + 1) + 1 := by omega
    have k14 : 12 * (p + 2) + 2 - 14 = 12 * (p + 1) + 0 := by omega
    have k16 : 12 * (p + 2) + 2 - 16 = 12 * (p + 0) + 10 := by omega
    rw [k2, k3, k4, k5, k6, k7, k9, k10, k11, k12, k13, k14, k16]
    obtain ⟨u0_0, u0_1, u0_2, u0_3, u0_4, u0_5, u0_6, u0_7, u0_8, u0_9, u0_10, u0_11⟩ := S4_cf (p + 0)
    obtain ⟨u1_0, u1_1, u1_2, u1_3, u1_4, u1_5, u1_6, u1_7, u1_8, u1_9, u1_10, u1_11⟩ := S4_cf (p + 1)
    obtain ⟨u2_0, u2_1, u2_2, u2_3, u2_4, u2_5, u2_6, u2_7, u2_8, u2_9, u2_10, u2_11⟩ := S4_cf (p + 2)
    simp only [a_eq]
    rw [u2_2, u2_0, u1_11, u1_10, u1_9, u1_8, u1_7, u1_5, u1_4, u1_3, u1_2, u1_1, u1_0, u0_10]
    push_cast
    ring
  · obtain ⟨p, rfl⟩ : ∃ p, q = p + 2 := ⟨q - 2, by omega⟩
    have k2 : 12 * (p + 2) + 3 - 2 = 12 * (p + 2) + 1 := by omega
    have k3 : 12 * (p + 2) + 3 - 3 = 12 * (p + 2) + 0 := by omega
    have k4 : 12 * (p + 2) + 3 - 4 = 12 * (p + 1) + 11 := by omega
    have k5 : 12 * (p + 2) + 3 - 5 = 12 * (p + 1) + 10 := by omega
    have k6 : 12 * (p + 2) + 3 - 6 = 12 * (p + 1) + 9 := by omega
    have k7 : 12 * (p + 2) + 3 - 7 = 12 * (p + 1) + 8 := by omega
    have k9 : 12 * (p + 2) + 3 - 9 = 12 * (p + 1) + 6 := by omega
    have k10 : 12 * (p + 2) + 3 - 10 = 12 * (p + 1) + 5 := by omega
    have k11 : 12 * (p + 2) + 3 - 11 = 12 * (p + 1) + 4 := by omega
    have k12 : 12 * (p + 2) + 3 - 12 = 12 * (p + 1) + 3 := by omega
    have k13 : 12 * (p + 2) + 3 - 13 = 12 * (p + 1) + 2 := by omega
    have k14 : 12 * (p + 2) + 3 - 14 = 12 * (p + 1) + 1 := by omega
    have k16 : 12 * (p + 2) + 3 - 16 = 12 * (p + 0) + 11 := by omega
    rw [k2, k3, k4, k5, k6, k7, k9, k10, k11, k12, k13, k14, k16]
    obtain ⟨u0_0, u0_1, u0_2, u0_3, u0_4, u0_5, u0_6, u0_7, u0_8, u0_9, u0_10, u0_11⟩ := S4_cf (p + 0)
    obtain ⟨u1_0, u1_1, u1_2, u1_3, u1_4, u1_5, u1_6, u1_7, u1_8, u1_9, u1_10, u1_11⟩ := S4_cf (p + 1)
    obtain ⟨u2_0, u2_1, u2_2, u2_3, u2_4, u2_5, u2_6, u2_7, u2_8, u2_9, u2_10, u2_11⟩ := S4_cf (p + 2)
    simp only [a_eq]
    rw [u2_3, u2_1, u2_0, u1_11, u1_10, u1_9, u1_8, u1_6, u1_5, u1_4, u1_3, u1_2, u1_1, u0_11]
    push_cast
    ring
  · obtain ⟨p, rfl⟩ : ∃ p, q = p + 1 := ⟨q - 1, by omega⟩
    have k2 : 12 * (p + 1) + 4 - 2 = 12 * (p + 1) + 2 := by omega
    have k3 : 12 * (p + 1) + 4 - 3 = 12 * (p + 1) + 1 := by omega
    have k4 : 12 * (p + 1) + 4 - 4 = 12 * (p + 1) + 0 := by omega
    have k5 : 12 * (p + 1) + 4 - 5 = 12 * (p + 0) + 11 := by omega
    have k6 : 12 * (p + 1) + 4 - 6 = 12 * (p + 0) + 10 := by omega
    have k7 : 12 * (p + 1) + 4 - 7 = 12 * (p + 0) + 9 := by omega
    have k9 : 12 * (p + 1) + 4 - 9 = 12 * (p + 0) + 7 := by omega
    have k10 : 12 * (p + 1) + 4 - 10 = 12 * (p + 0) + 6 := by omega
    have k11 : 12 * (p + 1) + 4 - 11 = 12 * (p + 0) + 5 := by omega
    have k12 : 12 * (p + 1) + 4 - 12 = 12 * (p + 0) + 4 := by omega
    have k13 : 12 * (p + 1) + 4 - 13 = 12 * (p + 0) + 3 := by omega
    have k14 : 12 * (p + 1) + 4 - 14 = 12 * (p + 0) + 2 := by omega
    have k16 : 12 * (p + 1) + 4 - 16 = 12 * (p + 0) + 0 := by omega
    rw [k2, k3, k4, k5, k6, k7, k9, k10, k11, k12, k13, k14, k16]
    obtain ⟨u0_0, u0_1, u0_2, u0_3, u0_4, u0_5, u0_6, u0_7, u0_8, u0_9, u0_10, u0_11⟩ := S4_cf (p + 0)
    obtain ⟨u1_0, u1_1, u1_2, u1_3, u1_4, u1_5, u1_6, u1_7, u1_8, u1_9, u1_10, u1_11⟩ := S4_cf (p + 1)
    simp only [a_eq]
    rw [u1_4, u1_2, u1_1, u1_0, u0_11, u0_10, u0_9, u0_7, u0_6, u0_5, u0_4, u0_3, u0_2, u0_0]
    push_cast
    ring
  · obtain ⟨p, rfl⟩ : ∃ p, q = p + 1 := ⟨q - 1, by omega⟩
    have k2 : 12 * (p + 1) + 5 - 2 = 12 * (p + 1) + 3 := by omega
    have k3 : 12 * (p + 1) + 5 - 3 = 12 * (p + 1) + 2 := by omega
    have k4 : 12 * (p + 1) + 5 - 4 = 12 * (p + 1) + 1 := by omega
    have k5 : 12 * (p + 1) + 5 - 5 = 12 * (p + 1) + 0 := by omega
    have k6 : 12 * (p + 1) + 5 - 6 = 12 * (p + 0) + 11 := by omega
    have k7 : 12 * (p + 1) + 5 - 7 = 12 * (p + 0) + 10 := by omega
    have k9 : 12 * (p + 1) + 5 - 9 = 12 * (p + 0) + 8 := by omega
    have k10 : 12 * (p + 1) + 5 - 10 = 12 * (p + 0) + 7 := by omega
    have k11 : 12 * (p + 1) + 5 - 11 = 12 * (p + 0) + 6 := by omega
    have k12 : 12 * (p + 1) + 5 - 12 = 12 * (p + 0) + 5 := by omega
    have k13 : 12 * (p + 1) + 5 - 13 = 12 * (p + 0) + 4 := by omega
    have k14 : 12 * (p + 1) + 5 - 14 = 12 * (p + 0) + 3 := by omega
    have k16 : 12 * (p + 1) + 5 - 16 = 12 * (p + 0) + 1 := by omega
    rw [k2, k3, k4, k5, k6, k7, k9, k10, k11, k12, k13, k14, k16]
    obtain ⟨u0_0, u0_1, u0_2, u0_3, u0_4, u0_5, u0_6, u0_7, u0_8, u0_9, u0_10, u0_11⟩ := S4_cf (p + 0)
    obtain ⟨u1_0, u1_1, u1_2, u1_3, u1_4, u1_5, u1_6, u1_7, u1_8, u1_9, u1_10, u1_11⟩ := S4_cf (p + 1)
    simp only [a_eq]
    rw [u1_5, u1_3, u1_2, u1_1, u1_0, u0_11, u0_10, u0_8, u0_7, u0_6, u0_5, u0_4, u0_3, u0_1]
    push_cast
    ring
  · obtain ⟨p, rfl⟩ : ∃ p, q = p + 1 := ⟨q - 1, by omega⟩
    have k2 : 12 * (p + 1) + 6 - 2 = 12 * (p + 1) + 4 := by omega
    have k3 : 12 * (p + 1) + 6 - 3 = 12 * (p + 1) + 3 := by omega
    have k4 : 12 * (p + 1) + 6 - 4 = 12 * (p + 1) + 2 := by omega
    have k5 : 12 * (p + 1) + 6 - 5 = 12 * (p + 1) + 1 := by omega
    have k6 : 12 * (p + 1) + 6 - 6 = 12 * (p + 1) + 0 := by omega
    have k7 : 12 * (p + 1) + 6 - 7 = 12 * (p + 0) + 11 := by omega
    have k9 : 12 * (p + 1) + 6 - 9 = 12 * (p + 0) + 9 := by omega
    have k10 : 12 * (p + 1) + 6 - 10 = 12 * (p + 0) + 8 := by omega
    have k11 : 12 * (p + 1) + 6 - 11 = 12 * (p + 0) + 7 := by omega
    have k12 : 12 * (p + 1) + 6 - 12 = 12 * (p + 0) + 6 := by omega
    have k13 : 12 * (p + 1) + 6 - 13 = 12 * (p + 0) + 5 := by omega
    have k14 : 12 * (p + 1) + 6 - 14 = 12 * (p + 0) + 4 := by omega
    have k16 : 12 * (p + 1) + 6 - 16 = 12 * (p + 0) + 2 := by omega
    rw [k2, k3, k4, k5, k6, k7, k9, k10, k11, k12, k13, k14, k16]
    obtain ⟨u0_0, u0_1, u0_2, u0_3, u0_4, u0_5, u0_6, u0_7, u0_8, u0_9, u0_10, u0_11⟩ := S4_cf (p + 0)
    obtain ⟨u1_0, u1_1, u1_2, u1_3, u1_4, u1_5, u1_6, u1_7, u1_8, u1_9, u1_10, u1_11⟩ := S4_cf (p + 1)
    simp only [a_eq]
    rw [u1_6, u1_4, u1_3, u1_2, u1_1, u1_0, u0_11, u0_9, u0_8, u0_7, u0_6, u0_5, u0_4, u0_2]
    push_cast
    ring
  · obtain ⟨p, rfl⟩ : ∃ p, q = p + 1 := ⟨q - 1, by omega⟩
    have k2 : 12 * (p + 1) + 7 - 2 = 12 * (p + 1) + 5 := by omega
    have k3 : 12 * (p + 1) + 7 - 3 = 12 * (p + 1) + 4 := by omega
    have k4 : 12 * (p + 1) + 7 - 4 = 12 * (p + 1) + 3 := by omega
    have k5 : 12 * (p + 1) + 7 - 5 = 12 * (p + 1) + 2 := by omega
    have k6 : 12 * (p + 1) + 7 - 6 = 12 * (p + 1) + 1 := by omega
    have k7 : 12 * (p + 1) + 7 - 7 = 12 * (p + 1) + 0 := by omega
    have k9 : 12 * (p + 1) + 7 - 9 = 12 * (p + 0) + 10 := by omega
    have k10 : 12 * (p + 1) + 7 - 10 = 12 * (p + 0) + 9 := by omega
    have k11 : 12 * (p + 1) + 7 - 11 = 12 * (p + 0) + 8 := by omega
    have k12 : 12 * (p + 1) + 7 - 12 = 12 * (p + 0) + 7 := by omega
    have k13 : 12 * (p + 1) + 7 - 13 = 12 * (p + 0) + 6 := by omega
    have k14 : 12 * (p + 1) + 7 - 14 = 12 * (p + 0) + 5 := by omega
    have k16 : 12 * (p + 1) + 7 - 16 = 12 * (p + 0) + 3 := by omega
    rw [k2, k3, k4, k5, k6, k7, k9, k10, k11, k12, k13, k14, k16]
    obtain ⟨u0_0, u0_1, u0_2, u0_3, u0_4, u0_5, u0_6, u0_7, u0_8, u0_9, u0_10, u0_11⟩ := S4_cf (p + 0)
    obtain ⟨u1_0, u1_1, u1_2, u1_3, u1_4, u1_5, u1_6, u1_7, u1_8, u1_9, u1_10, u1_11⟩ := S4_cf (p + 1)
    simp only [a_eq]
    rw [u1_7, u1_5, u1_4, u1_3, u1_2, u1_1, u1_0, u0_10, u0_9, u0_8, u0_7, u0_6, u0_5, u0_3]
    push_cast
    ring
  · obtain ⟨p, rfl⟩ : ∃ p, q = p + 1 := ⟨q - 1, by omega⟩
    have k2 : 12 * (p + 1) + 8 - 2 = 12 * (p + 1) + 6 := by omega
    have k3 : 12 * (p + 1) + 8 - 3 = 12 * (p + 1) + 5 := by omega
    have k4 : 12 * (p + 1) + 8 - 4 = 12 * (p + 1) + 4 := by omega
    have k5 : 12 * (p + 1) + 8 - 5 = 12 * (p + 1) + 3 := by omega
    have k6 : 12 * (p + 1) + 8 - 6 = 12 * (p + 1) + 2 := by omega
    have k7 : 12 * (p + 1) + 8 - 7 = 12 * (p + 1) + 1 := by omega
    have k9 : 12 * (p + 1) + 8 - 9 = 12 * (p + 0) + 11 := by omega
    have k10 : 12 * (p + 1) + 8 - 10 = 12 * (p + 0) + 10 := by omega
    have k11 : 12 * (p + 1) + 8 - 11 = 12 * (p + 0) + 9 := by omega
    have k12 : 12 * (p + 1) + 8 - 12 = 12 * (p + 0) + 8 := by omega
    have k13 : 12 * (p + 1) + 8 - 13 = 12 * (p + 0) + 7 := by omega
    have k14 : 12 * (p + 1) + 8 - 14 = 12 * (p + 0) + 6 := by omega
    have k16 : 12 * (p + 1) + 8 - 16 = 12 * (p + 0) + 4 := by omega
    rw [k2, k3, k4, k5, k6, k7, k9, k10, k11, k12, k13, k14, k16]
    obtain ⟨u0_0, u0_1, u0_2, u0_3, u0_4, u0_5, u0_6, u0_7, u0_8, u0_9, u0_10, u0_11⟩ := S4_cf (p + 0)
    obtain ⟨u1_0, u1_1, u1_2, u1_3, u1_4, u1_5, u1_6, u1_7, u1_8, u1_9, u1_10, u1_11⟩ := S4_cf (p + 1)
    simp only [a_eq]
    rw [u1_8, u1_6, u1_5, u1_4, u1_3, u1_2, u1_1, u0_11, u0_10, u0_9, u0_8, u0_7, u0_6, u0_4]
    push_cast
    ring
  · obtain ⟨p, rfl⟩ : ∃ p, q = p + 1 := ⟨q - 1, by omega⟩
    have k2 : 12 * (p + 1) + 9 - 2 = 12 * (p + 1) + 7 := by omega
    have k3 : 12 * (p + 1) + 9 - 3 = 12 * (p + 1) + 6 := by omega
    have k4 : 12 * (p + 1) + 9 - 4 = 12 * (p + 1) + 5 := by omega
    have k5 : 12 * (p + 1) + 9 - 5 = 12 * (p + 1) + 4 := by omega
    have k6 : 12 * (p + 1) + 9 - 6 = 12 * (p + 1) + 3 := by omega
    have k7 : 12 * (p + 1) + 9 - 7 = 12 * (p + 1) + 2 := by omega
    have k9 : 12 * (p + 1) + 9 - 9 = 12 * (p + 1) + 0 := by omega
    have k10 : 12 * (p + 1) + 9 - 10 = 12 * (p + 0) + 11 := by omega
    have k11 : 12 * (p + 1) + 9 - 11 = 12 * (p + 0) + 10 := by omega
    have k12 : 12 * (p + 1) + 9 - 12 = 12 * (p + 0) + 9 := by omega
    have k13 : 12 * (p + 1) + 9 - 13 = 12 * (p + 0) + 8 := by omega
    have k14 : 12 * (p + 1) + 9 - 14 = 12 * (p + 0) + 7 := by omega
    have k16 : 12 * (p + 1) + 9 - 16 = 12 * (p + 0) + 5 := by omega
    rw [k2, k3, k4, k5, k6, k7, k9, k10, k11, k12, k13, k14, k16]
    obtain ⟨u0_0, u0_1, u0_2, u0_3, u0_4, u0_5, u0_6, u0_7, u0_8, u0_9, u0_10, u0_11⟩ := S4_cf (p + 0)
    obtain ⟨u1_0, u1_1, u1_2, u1_3, u1_4, u1_5, u1_6, u1_7, u1_8, u1_9, u1_10, u1_11⟩ := S4_cf (p + 1)
    simp only [a_eq]
    rw [u1_9, u1_7, u1_6, u1_5, u1_4, u1_3, u1_2, u1_0, u0_11, u0_10, u0_9, u0_8, u0_7, u0_5]
    push_cast
    ring
  · obtain ⟨p, rfl⟩ : ∃ p, q = p + 1 := ⟨q - 1, by omega⟩
    have k2 : 12 * (p + 1) + 10 - 2 = 12 * (p + 1) + 8 := by omega
    have k3 : 12 * (p + 1) + 10 - 3 = 12 * (p + 1) + 7 := by omega
    have k4 : 12 * (p + 1) + 10 - 4 = 12 * (p + 1) + 6 := by omega
    have k5 : 12 * (p + 1) + 10 - 5 = 12 * (p + 1) + 5 := by omega
    have k6 : 12 * (p + 1) + 10 - 6 = 12 * (p + 1) + 4 := by omega
    have k7 : 12 * (p + 1) + 10 - 7 = 12 * (p + 1) + 3 := by omega
    have k9 : 12 * (p + 1) + 10 - 9 = 12 * (p + 1) + 1 := by omega
    have k10 : 12 * (p + 1) + 10 - 10 = 12 * (p + 1) + 0 := by omega
    have k11 : 12 * (p + 1) + 10 - 11 = 12 * (p + 0) + 11 := by omega
    have k12 : 12 * (p + 1) + 10 - 12 = 12 * (p + 0) + 10 := by omega
    have k13 : 12 * (p + 1) + 10 - 13 = 12 * (p + 0) + 9 := by omega
    have k14 : 12 * (p + 1) + 10 - 14 = 12 * (p + 0) + 8 := by omega
    have k16 : 12 * (p + 1) + 10 - 16 = 12 * (p + 0) + 6 := by omega
    rw [k2, k3, k4, k5, k6, k7, k9, k10, k11, k12, k13, k14, k16]
    obtain ⟨u0_0, u0_1, u0_2, u0_3, u0_4, u0_5, u0_6, u0_7, u0_8, u0_9, u0_10, u0_11⟩ := S4_cf (p + 0)
    obtain ⟨u1_0, u1_1, u1_2, u1_3, u1_4, u1_5, u1_6, u1_7, u1_8, u1_9, u1_10, u1_11⟩ := S4_cf (p + 1)
    simp only [a_eq]
    rw [u1_10, u1_8, u1_7, u1_6, u1_5, u1_4, u1_3, u1_1, u1_0, u0_11, u0_10, u0_9, u0_8, u0_6]
    push_cast
    ring
  · obtain ⟨p, rfl⟩ : ∃ p, q = p + 1 := ⟨q - 1, by omega⟩
    have k2 : 12 * (p + 1) + 11 - 2 = 12 * (p + 1) + 9 := by omega
    have k3 : 12 * (p + 1) + 11 - 3 = 12 * (p + 1) + 8 := by omega
    have k4 : 12 * (p + 1) + 11 - 4 = 12 * (p + 1) + 7 := by omega
    have k5 : 12 * (p + 1) + 11 - 5 = 12 * (p + 1) + 6 := by omega
    have k6 : 12 * (p + 1) + 11 - 6 = 12 * (p + 1) + 5 := by omega
    have k7 : 12 * (p + 1) + 11 - 7 = 12 * (p + 1) + 4 := by omega
    have k9 : 12 * (p + 1) + 11 - 9 = 12 * (p + 1) + 2 := by omega
    have k10 : 12 * (p + 1) + 11 - 10 = 12 * (p + 1) + 1 := by omega
    have k11 : 12 * (p + 1) + 11 - 11 = 12 * (p + 1) + 0 := by omega
    have k12 : 12 * (p + 1) + 11 - 12 = 12 * (p + 0) + 11 := by omega
    have k13 : 12 * (p + 1) + 11 - 13 = 12 * (p + 0) + 10 := by omega
    have k14 : 12 * (p + 1) + 11 - 14 = 12 * (p + 0) + 9 := by omega
    have k16 : 12 * (p + 1) + 11 - 16 = 12 * (p + 0) + 7 := by omega
    rw [k2, k3, k4, k5, k6, k7, k9, k10, k11, k12, k13, k14, k16]
    obtain ⟨u0_0, u0_1, u0_2, u0_3, u0_4, u0_5, u0_6, u0_7, u0_8, u0_9, u0_10, u0_11⟩ := S4_cf (p + 0)
    obtain ⟨u1_0, u1_1, u1_2, u1_3, u1_4, u1_5, u1_6, u1_7, u1_8, u1_9, u1_10, u1_11⟩ := S4_cf (p + 1)
    simp only [a_eq]
    rw [u1_11, u1_9, u1_8, u1_7, u1_6, u1_5, u1_4, u1_2, u1_1, u1_0, u0_11, u0_10, u0_9, u0_7]
    push_cast
    ring

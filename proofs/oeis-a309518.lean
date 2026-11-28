import OMAStatements.S_oeis_a309518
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

def O2 (m : ℕ) : ℕ := ∑ v ∈ Icc 1 (m / 2), (v % 2 + (m - v) % 2)

theorem O2_shift (m : ℕ) :
    O2 (m + 4) = O2 m + ((m / 2 + 1) % 2 + (m + 4 - (m / 2 + 1)) % 2)
      + ((m / 2 + 1 + 1) % 2 + (m + 4 - (m / 2 + 1 + 1)) % 2) := by
  unfold O2
  rw [show (m + 4) / 2 = m / 2 + 1 + 1 by omega,
    Finset.sum_Icc_succ_top (show 1 ≤ m / 2 + 1 + 1 by omega),
    Finset.sum_Icc_succ_top (show 1 ≤ m / 2 + 1 by omega)]
  have key : ∑ v ∈ Icc 1 (m / 2), (v % 2 + (m + 4 - v) % 2) = ∑ v ∈ Icc 1 (m / 2), (v % 2 + (m - v) % 2) :=
    Finset.sum_congr rfl (fun v hv => by rw [Finset.mem_Icc] at hv; omega)
  rw [key]

theorem O2_le (m : ℕ) : O2 m ≤ 2 * (m / 2) := by
  unfold O2
  calc ∑ v ∈ Icc 1 (m / 2), (v % 2 + (m - v) % 2) ≤ ∑ _v ∈ Icc 1 (m / 2), 2 :=
        Finset.sum_le_sum (fun v _ => by omega)
    _ = 2 * (m / 2) := by simp [mul_comm]

def g3 (u m : ℕ) : ℕ :=
  if u % 2 = 1 then (m + 2 - 3 * u) / 2 + O2 (m + 2 - 3 * u)
  else 2 * ((m + 2 - 3 * u) / 2) - O2 (m + 2 - 3 * u)

def O3 (m : ℕ) : ℕ := ∑ u ∈ Icc 1 (m / 3), ∑ v ∈ Icc u ((m - u) / 2), (u % 2 + v % 2 + (m - u - v) % 2)

theorem inner3 (m u : ℕ) (h1 : 1 ≤ u) (h2 : u ≤ m / 3) :
    ∑ v ∈ Icc u ((m - u) / 2), (u % 2 + v % 2 + (m - u - v) % 2) = g3 u m := by
  have hc : (m - u) / 2 + 1 - u = (m + 2 - 3 * u) / 2 := by omega
  rw [sum_Icc_range, hc]
  have hO : O2 (m + 2 - 3 * u) = ∑ t ∈ range ((m + 2 - 3 * u) / 2), ((1 + t) % 2 + (m + 2 - 3 * u - (1 + t)) % 2) := by
    unfold O2
    rw [sum_Icc_range, show (m + 2 - 3 * u) / 2 + 1 - 1 = (m + 2 - 3 * u) / 2 by omega]
  have hle := O2_le (m + 2 - 3 * u)
  unfold g3
  by_cases hu : u % 2 = 1
  · rw [if_pos hu]
    have e : ∑ t ∈ range ((m + 2 - 3 * u) / 2), (u % 2 + (u + t) % 2 + (m - u - (u + t)) % 2)
        = ∑ t ∈ range ((m + 2 - 3 * u) / 2), (1 + ((1 + t) % 2 + (m + 2 - 3 * u - (1 + t)) % 2)) := by
      refine Finset.sum_congr rfl (fun t ht => ?_)
      rw [Finset.mem_range] at ht
      omega
    rw [e, Finset.sum_add_distrib, ← hO]
    simp
  · rw [if_neg hu]
    have e : ∑ t ∈ range ((m + 2 - 3 * u) / 2), (u % 2 + (u + t) % 2 + (m - u - (u + t)) % 2)
        + ∑ t ∈ range ((m + 2 - 3 * u) / 2), ((1 + t) % 2 + (m + 2 - 3 * u - (1 + t)) % 2)
        = ∑ _t ∈ range ((m + 2 - 3 * u) / 2), 2 := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl (fun t ht => ?_)
      rw [Finset.mem_range] at ht
      omega
    rw [← hO] at e
    simp only [Finset.sum_const, Finset.card_range, smul_eq_mul] at e
    omega

theorem O3_red (m : ℕ) : O3 m = ∑ u ∈ Icc 1 (m / 3), g3 u m := by
  unfold O3
  refine Finset.sum_congr rfl (fun u hu => ?_)
  rw [Finset.mem_Icc] at hu
  exact inner3 m u hu.1 hu.2

theorem g3_shift (t m : ℕ) : g3 (1 + (t + 2)) (m + 6) = g3 (1 + t) m := by
  unfold g3
  have h1 : m + 6 + 2 - 3 * (1 + (t + 2)) = m + 2 - 3 * (1 + t) := by omega
  have h2 : (1 + (t + 2)) % 2 = (1 + t) % 2 := by omega
  rw [h1, h2]

theorem O3_shift (m : ℕ) :
    O3 (m + 6) = O3 m + g3 1 (m + 6) + g3 2 (m + 6) := by
  rw [O3_red, O3_red, sum_Icc_range, sum_Icc_range,
    show (m + 6) / 3 + 1 - 1 = (m / 3 + 1) + 1 by omega, show m / 3 + 1 - 1 = m / 3 by omega]
  rw [Finset.sum_range_succ' _ (m / 3 + 1), Finset.sum_range_succ' _ (m / 3)]
  have h : ∀ t ∈ range (m / 3), g3 (1 + (t + 1 + 1)) (m + 6) = g3 (1 + t) m := by
    intro t _
    exact g3_shift t m
  rw [Finset.sum_congr rfl h]
  simp only [add_zero, zero_add]
  ring

theorem O2_f (q : ℕ) : O2 (4 * q) = 0 + 2 * q ∧ O2 (4 * q + 1) = 0 + 2 * q
    ∧ O2 (4 * q + 2) = 2 + 2 * q ∧ O2 (4 * q + 3) = 1 + 2 * q := by
  induction q with
  | zero => refine ⟨?_, ?_, ?_, ?_⟩ <;> decide
  | succ q ih =>
    obtain ⟨h0, h1, h2, h3⟩ := ih
    refine ⟨?_, ?_, ?_, ?_⟩
    · have h := O2_shift (4 * q)
      have t : (4 * q / 2 + 1) % 2 + (4 * q + 4 - (4 * q / 2 + 1)) % 2
          + ((4 * q / 2 + 1 + 1) % 2 + (4 * q + 4 - (4 * q / 2 + 1 + 1)) % 2) = 2 := by omega
      rw [show 4 * (q + 1) = 4 * q + 4 by ring, h]; omega
    · have h := O2_shift (4 * q + 1)
      have t : ((4 * q + 1) / 2 + 1) % 2 + (4 * q + 1 + 4 - ((4 * q + 1) / 2 + 1)) % 2
          + (((4 * q + 1) / 2 + 1 + 1) % 2 + (4 * q + 1 + 4 - ((4 * q + 1) / 2 + 1 + 1)) % 2) = 2 := by omega
      rw [show 4 * (q + 1) + 1 = 4 * q + 1 + 4 by ring, h]; omega
    · have h := O2_shift (4 * q + 2)
      have t : ((4 * q + 2) / 2 + 1) % 2 + (4 * q + 2 + 4 - ((4 * q + 2) / 2 + 1)) % 2
          + (((4 * q + 2) / 2 + 1 + 1) % 2 + (4 * q + 2 + 4 - ((4 * q + 2) / 2 + 1 + 1)) % 2) = 2 := by omega
      rw [show 4 * (q + 1) + 2 = 4 * q + 2 + 4 by ring, h]; omega
    · have h := O2_shift (4 * q + 3)
      have t : ((4 * q + 3) / 2 + 1) % 2 + (4 * q + 3 + 4 - ((4 * q + 3) / 2 + 1)) % 2
          + (((4 * q + 3) / 2 + 1 + 1) % 2 + (4 * q + 3 + 4 - ((4 * q + 3) / 2 + 1 + 1)) % 2) = 2 := by omega
      rw [show 4 * (q + 1) + 3 = 4 * q + 3 + 4 by ring, h]; omega

theorem O2_val (m : ℕ) : (m % 4 = 0 → O2 m = 2 * (m / 4)) ∧ (m % 4 = 1 → O2 m = 2 * (m / 4)) ∧
    (m % 4 = 2 → O2 m = 2 * (m / 4) + 2) ∧ (m % 4 = 3 → O2 m = 2 * (m / 4) + 1) := by
  obtain ⟨f0, f1, f2, f3⟩ := O2_f (m / 4)
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_⟩
  · rw [show 4 * (m / 4) = m by omega] at f0; omega
  · rw [show 4 * (m / 4) + 1 = m by omega] at f1; omega
  · rw [show 4 * (m / 4) + 2 = m by omega] at f2; omega
  · rw [show 4 * (m / 4) + 3 = m by omega] at f3; omega

def D3 (m : ℕ) : ℕ := (m + 5) / 2 + O2 (m + 5) + (2 * ((m + 2) / 2) - O2 (m + 2))

theorem O3_shift' (m : ℕ) : O3 (m + 6) = O3 m + D3 m := by
  have i1 : g3 1 (m + 6) = (m + 5) / 2 + O2 (m + 5) := by
    have a : m + 6 + 2 - 3 * 1 = m + 5 := by omega
    unfold g3; rw [if_pos (by norm_num : (1 : ℕ) % 2 = 1), a]
  have i2 : g3 2 (m + 6) = 2 * ((m + 2) / 2) - O2 (m + 2) := by
    have b : m + 6 + 2 - 3 * 2 = m + 2 := by omega
    unfold g3; rw [if_neg (by norm_num : ¬ ((2 : ℕ) % 2 = 1)), b]
  rw [O3_shift, i1, i2]; unfold D3; omega

theorem O3_step0 (q : ℕ) (ih : O3 (12 * q + 0) = 0 + 0 * q + 18 * q ^ 2) :
    O3 (12 * (q + 1) + 0) = 0 + 0 * (q + 1) + 18 * (q + 1) ^ 2 := by
  rw [show 12 * (q + 1) + 0 = 12 * q + 0 + 6 + 6 by ring, O3_shift' (12 * q + 0 + 6),
    O3_shift' (12 * q + 0), ih]
  unfold D3
  obtain ⟨a0, a1, a2, a3⟩ := O2_val (12 * q + 0 + 6 + 5)
  obtain ⟨b0, b1, b2, b3⟩ := O2_val (12 * q + 0 + 6 + 2)
  obtain ⟨c0, c1, c2, c3⟩ := O2_val (12 * q + 0 + 5)
  obtain ⟨d0, d1, d2, d3⟩ := O2_val (12 * q + 0 + 2)
  have o5 := O2_le (12 * q + 0 + 6 + 2)
  have o6 := O2_le (12 * q + 0 + 2)
  have hs : (q + 1) ^ 2 = q ^ 2 + 2 * q + 1 := by ring
  omega

theorem O3_step1 (q : ℕ) (ih : O3 (12 * q + 1) = 0 + 6 * q + 18 * q ^ 2) :
    O3 (12 * (q + 1) + 1) = 0 + 6 * (q + 1) + 18 * (q + 1) ^ 2 := by
  rw [show 12 * (q + 1) + 1 = 12 * q + 1 + 6 + 6 by ring, O3_shift' (12 * q + 1 + 6),
    O3_shift' (12 * q + 1), ih]
  unfold D3
  obtain ⟨a0, a1, a2, a3⟩ := O2_val (12 * q + 1 + 6 + 5)
  obtain ⟨b0, b1, b2, b3⟩ := O2_val (12 * q + 1 + 6 + 2)
  obtain ⟨c0, c1, c2, c3⟩ := O2_val (12 * q + 1 + 5)
  obtain ⟨d0, d1, d2, d3⟩ := O2_val (12 * q + 1 + 2)
  have o5 := O2_le (12 * q + 1 + 6 + 2)
  have o6 := O2_le (12 * q + 1 + 2)
  have hs : (q + 1) ^ 2 = q ^ 2 + 2 * q + 1 := by ring
  omega

theorem O3_step2 (q : ℕ) (ih : O3 (12 * q + 2) = 0 + 6 * q + 18 * q ^ 2) :
    O3 (12 * (q + 1) + 2) = 0 + 6 * (q + 1) + 18 * (q + 1) ^ 2 := by
  rw [show 12 * (q + 1) + 2 = 12 * q + 2 + 6 + 6 by ring, O3_shift' (12 * q + 2 + 6),
    O3_shift' (12 * q + 2), ih]
  unfold D3
  obtain ⟨a0, a1, a2, a3⟩ := O2_val (12 * q + 2 + 6 + 5)
  obtain ⟨b0, b1, b2, b3⟩ := O2_val (12 * q + 2 + 6 + 2)
  obtain ⟨c0, c1, c2, c3⟩ := O2_val (12 * q + 2 + 5)
  obtain ⟨d0, d1, d2, d3⟩ := O2_val (12 * q + 2 + 2)
  have o5 := O2_le (12 * q + 2 + 6 + 2)
  have o6 := O2_le (12 * q + 2 + 2)
  have hs : (q + 1) ^ 2 = q ^ 2 + 2 * q + 1 := by ring
  omega

theorem O3_step3 (q : ℕ) (ih : O3 (12 * q + 3) = 3 + 12 * q + 18 * q ^ 2) :
    O3 (12 * (q + 1) + 3) = 3 + 12 * (q + 1) + 18 * (q + 1) ^ 2 := by
  rw [show 12 * (q + 1) + 3 = 12 * q + 3 + 6 + 6 by ring, O3_shift' (12 * q + 3 + 6),
    O3_shift' (12 * q + 3), ih]
  unfold D3
  obtain ⟨a0, a1, a2, a3⟩ := O2_val (12 * q + 3 + 6 + 5)
  obtain ⟨b0, b1, b2, b3⟩ := O2_val (12 * q + 3 + 6 + 2)
  obtain ⟨c0, c1, c2, c3⟩ := O2_val (12 * q + 3 + 5)
  obtain ⟨d0, d1, d2, d3⟩ := O2_val (12 * q + 3 + 2)
  have o5 := O2_le (12 * q + 3 + 6 + 2)
  have o6 := O2_le (12 * q + 3 + 2)
  have hs : (q + 1) ^ 2 = q ^ 2 + 2 * q + 1 := by ring
  omega

theorem O3_step4 (q : ℕ) (ih : O3 (12 * q + 4) = 2 + 12 * q + 18 * q ^ 2) :
    O3 (12 * (q + 1) + 4) = 2 + 12 * (q + 1) + 18 * (q + 1) ^ 2 := by
  rw [show 12 * (q + 1) + 4 = 12 * q + 4 + 6 + 6 by ring, O3_shift' (12 * q + 4 + 6),
    O3_shift' (12 * q + 4), ih]
  unfold D3
  obtain ⟨a0, a1, a2, a3⟩ := O2_val (12 * q + 4 + 6 + 5)
  obtain ⟨b0, b1, b2, b3⟩ := O2_val (12 * q + 4 + 6 + 2)
  obtain ⟨c0, c1, c2, c3⟩ := O2_val (12 * q + 4 + 5)
  obtain ⟨d0, d1, d2, d3⟩ := O2_val (12 * q + 4 + 2)
  have o5 := O2_le (12 * q + 4 + 6 + 2)
  have o6 := O2_le (12 * q + 4 + 2)
  have hs : (q + 1) ^ 2 = q ^ 2 + 2 * q + 1 := by ring
  omega

theorem O3_step5 (q : ℕ) (ih : O3 (12 * q + 5) = 4 + 18 * q + 18 * q ^ 2) :
    O3 (12 * (q + 1) + 5) = 4 + 18 * (q + 1) + 18 * (q + 1) ^ 2 := by
  rw [show 12 * (q + 1) + 5 = 12 * q + 5 + 6 + 6 by ring, O3_shift' (12 * q + 5 + 6),
    O3_shift' (12 * q + 5), ih]
  unfold D3
  obtain ⟨a0, a1, a2, a3⟩ := O2_val (12 * q + 5 + 6 + 5)
  obtain ⟨b0, b1, b2, b3⟩ := O2_val (12 * q + 5 + 6 + 2)
  obtain ⟨c0, c1, c2, c3⟩ := O2_val (12 * q + 5 + 5)
  obtain ⟨d0, d1, d2, d3⟩ := O2_val (12 * q + 5 + 2)
  have o5 := O2_le (12 * q + 5 + 6 + 2)
  have o6 := O2_le (12 * q + 5 + 2)
  have hs : (q + 1) ^ 2 = q ^ 2 + 2 * q + 1 := by ring
  omega

theorem O3_step6 (q : ℕ) (ih : O3 (12 * q + 6) = 4 + 18 * q + 18 * q ^ 2) :
    O3 (12 * (q + 1) + 6) = 4 + 18 * (q + 1) + 18 * (q + 1) ^ 2 := by
  rw [show 12 * (q + 1) + 6 = 12 * q + 6 + 6 + 6 by ring, O3_shift' (12 * q + 6 + 6),
    O3_shift' (12 * q + 6), ih]
  unfold D3
  obtain ⟨a0, a1, a2, a3⟩ := O2_val (12 * q + 6 + 6 + 5)
  obtain ⟨b0, b1, b2, b3⟩ := O2_val (12 * q + 6 + 6 + 2)
  obtain ⟨c0, c1, c2, c3⟩ := O2_val (12 * q + 6 + 5)
  obtain ⟨d0, d1, d2, d3⟩ := O2_val (12 * q + 6 + 2)
  have o5 := O2_le (12 * q + 6 + 6 + 2)
  have o6 := O2_le (12 * q + 6 + 2)
  have hs : (q + 1) ^ 2 = q ^ 2 + 2 * q + 1 := by ring
  omega

theorem O3_step7 (q : ℕ) (ih : O3 (12 * q + 7) = 8 + 24 * q + 18 * q ^ 2) :
    O3 (12 * (q + 1) + 7) = 8 + 24 * (q + 1) + 18 * (q + 1) ^ 2 := by
  rw [show 12 * (q + 1) + 7 = 12 * q + 7 + 6 + 6 by ring, O3_shift' (12 * q + 7 + 6),
    O3_shift' (12 * q + 7), ih]
  unfold D3
  obtain ⟨a0, a1, a2, a3⟩ := O2_val (12 * q + 7 + 6 + 5)
  obtain ⟨b0, b1, b2, b3⟩ := O2_val (12 * q + 7 + 6 + 2)
  obtain ⟨c0, c1, c2, c3⟩ := O2_val (12 * q + 7 + 5)
  obtain ⟨d0, d1, d2, d3⟩ := O2_val (12 * q + 7 + 2)
  have o5 := O2_le (12 * q + 7 + 6 + 2)
  have o6 := O2_le (12 * q + 7 + 2)
  have hs : (q + 1) ^ 2 = q ^ 2 + 2 * q + 1 := by ring
  omega

theorem O3_step8 (q : ℕ) (ih : O3 (12 * q + 8) = 8 + 24 * q + 18 * q ^ 2) :
    O3 (12 * (q + 1) + 8) = 8 + 24 * (q + 1) + 18 * (q + 1) ^ 2 := by
  rw [show 12 * (q + 1) + 8 = 12 * q + 8 + 6 + 6 by ring, O3_shift' (12 * q + 8 + 6),
    O3_shift' (12 * q + 8), ih]
  unfold D3
  obtain ⟨a0, a1, a2, a3⟩ := O2_val (12 * q + 8 + 6 + 5)
  obtain ⟨b0, b1, b2, b3⟩ := O2_val (12 * q + 8 + 6 + 2)
  obtain ⟨c0, c1, c2, c3⟩ := O2_val (12 * q + 8 + 5)
  obtain ⟨d0, d1, d2, d3⟩ := O2_val (12 * q + 8 + 2)
  have o5 := O2_le (12 * q + 8 + 6 + 2)
  have o6 := O2_le (12 * q + 8 + 2)
  have hs : (q + 1) ^ 2 = q ^ 2 + 2 * q + 1 := by ring
  omega

theorem O3_step9 (q : ℕ) (ih : O3 (12 * q + 9) = 13 + 30 * q + 18 * q ^ 2) :
    O3 (12 * (q + 1) + 9) = 13 + 30 * (q + 1) + 18 * (q + 1) ^ 2 := by
  rw [show 12 * (q + 1) + 9 = 12 * q + 9 + 6 + 6 by ring, O3_shift' (12 * q + 9 + 6),
    O3_shift' (12 * q + 9), ih]
  unfold D3
  obtain ⟨a0, a1, a2, a3⟩ := O2_val (12 * q + 9 + 6 + 5)
  obtain ⟨b0, b1, b2, b3⟩ := O2_val (12 * q + 9 + 6 + 2)
  obtain ⟨c0, c1, c2, c3⟩ := O2_val (12 * q + 9 + 5)
  obtain ⟨d0, d1, d2, d3⟩ := O2_val (12 * q + 9 + 2)
  have o5 := O2_le (12 * q + 9 + 6 + 2)
  have o6 := O2_le (12 * q + 9 + 2)
  have hs : (q + 1) ^ 2 = q ^ 2 + 2 * q + 1 := by ring
  omega

theorem O3_step10 (q : ℕ) (ih : O3 (12 * q + 10) = 12 + 30 * q + 18 * q ^ 2) :
    O3 (12 * (q + 1) + 10) = 12 + 30 * (q + 1) + 18 * (q + 1) ^ 2 := by
  rw [show 12 * (q + 1) + 10 = 12 * q + 10 + 6 + 6 by ring, O3_shift' (12 * q + 10 + 6),
    O3_shift' (12 * q + 10), ih]
  unfold D3
  obtain ⟨a0, a1, a2, a3⟩ := O2_val (12 * q + 10 + 6 + 5)
  obtain ⟨b0, b1, b2, b3⟩ := O2_val (12 * q + 10 + 6 + 2)
  obtain ⟨c0, c1, c2, c3⟩ := O2_val (12 * q + 10 + 5)
  obtain ⟨d0, d1, d2, d3⟩ := O2_val (12 * q + 10 + 2)
  have o5 := O2_le (12 * q + 10 + 6 + 2)
  have o6 := O2_le (12 * q + 10 + 2)
  have hs : (q + 1) ^ 2 = q ^ 2 + 2 * q + 1 := by ring
  omega

theorem O3_step11 (q : ℕ) (ih : O3 (12 * q + 11) = 18 + 36 * q + 18 * q ^ 2) :
    O3 (12 * (q + 1) + 11) = 18 + 36 * (q + 1) + 18 * (q + 1) ^ 2 := by
  rw [show 12 * (q + 1) + 11 = 12 * q + 11 + 6 + 6 by ring, O3_shift' (12 * q + 11 + 6),
    O3_shift' (12 * q + 11), ih]
  unfold D3
  obtain ⟨a0, a1, a2, a3⟩ := O2_val (12 * q + 11 + 6 + 5)
  obtain ⟨b0, b1, b2, b3⟩ := O2_val (12 * q + 11 + 6 + 2)
  obtain ⟨c0, c1, c2, c3⟩ := O2_val (12 * q + 11 + 5)
  obtain ⟨d0, d1, d2, d3⟩ := O2_val (12 * q + 11 + 2)
  have o5 := O2_le (12 * q + 11 + 6 + 2)
  have o6 := O2_le (12 * q + 11 + 2)
  have hs : (q + 1) ^ 2 = q ^ 2 + 2 * q + 1 := by ring
  omega

theorem O3_cf (q : ℕ) :
    O3 (12 * q + 0) = 0 + 0 * q + 18 * q ^ 2 ∧
    O3 (12 * q + 1) = 0 + 6 * q + 18 * q ^ 2 ∧
    O3 (12 * q + 2) = 0 + 6 * q + 18 * q ^ 2 ∧
    O3 (12 * q + 3) = 3 + 12 * q + 18 * q ^ 2 ∧
    O3 (12 * q + 4) = 2 + 12 * q + 18 * q ^ 2 ∧
    O3 (12 * q + 5) = 4 + 18 * q + 18 * q ^ 2 ∧
    O3 (12 * q + 6) = 4 + 18 * q + 18 * q ^ 2 ∧
    O3 (12 * q + 7) = 8 + 24 * q + 18 * q ^ 2 ∧
    O3 (12 * q + 8) = 8 + 24 * q + 18 * q ^ 2 ∧
    O3 (12 * q + 9) = 13 + 30 * q + 18 * q ^ 2 ∧
    O3 (12 * q + 10) = 12 + 30 * q + 18 * q ^ 2 ∧
    O3 (12 * q + 11) = 18 + 36 * q + 18 * q ^ 2 := by
  induction q with
  | zero => refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> decide +kernel
  | succ q ih =>
    obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11⟩ := ih
    exact ⟨O3_step0 q h0, O3_step1 q h1, O3_step2 q h2, O3_step3 q h3, O3_step4 q h4, O3_step5 q h5, O3_step6 q h6, O3_step7 q h7, O3_step8 q h8, O3_step9 q h9, O3_step10 q h10, O3_step11 q h11⟩

theorem O3_24 (q : ℕ) :
    O3 (24 * q + 0) = 0 + 0 * q + 72 * q ^ 2 ∧
    O3 (24 * q + 1) = 0 + 12 * q + 72 * q ^ 2 ∧
    O3 (24 * q + 2) = 0 + 12 * q + 72 * q ^ 2 ∧
    O3 (24 * q + 3) = 3 + 24 * q + 72 * q ^ 2 ∧
    O3 (24 * q + 4) = 2 + 24 * q + 72 * q ^ 2 ∧
    O3 (24 * q + 5) = 4 + 36 * q + 72 * q ^ 2 ∧
    O3 (24 * q + 6) = 4 + 36 * q + 72 * q ^ 2 ∧
    O3 (24 * q + 7) = 8 + 48 * q + 72 * q ^ 2 ∧
    O3 (24 * q + 8) = 8 + 48 * q + 72 * q ^ 2 ∧
    O3 (24 * q + 9) = 13 + 60 * q + 72 * q ^ 2 ∧
    O3 (24 * q + 10) = 12 + 60 * q + 72 * q ^ 2 ∧
    O3 (24 * q + 11) = 18 + 72 * q + 72 * q ^ 2 ∧
    O3 (24 * q + 12) = 18 + 72 * q + 72 * q ^ 2 ∧
    O3 (24 * q + 13) = 24 + 84 * q + 72 * q ^ 2 ∧
    O3 (24 * q + 14) = 24 + 84 * q + 72 * q ^ 2 ∧
    O3 (24 * q + 15) = 33 + 96 * q + 72 * q ^ 2 ∧
    O3 (24 * q + 16) = 32 + 96 * q + 72 * q ^ 2 ∧
    O3 (24 * q + 17) = 40 + 108 * q + 72 * q ^ 2 ∧
    O3 (24 * q + 18) = 40 + 108 * q + 72 * q ^ 2 ∧
    O3 (24 * q + 19) = 50 + 120 * q + 72 * q ^ 2 ∧
    O3 (24 * q + 20) = 50 + 120 * q + 72 * q ^ 2 ∧
    O3 (24 * q + 21) = 61 + 132 * q + 72 * q ^ 2 ∧
    O3 (24 * q + 22) = 60 + 132 * q + 72 * q ^ 2 ∧
    O3 (24 * q + 23) = 72 + 144 * q + 72 * q ^ 2 := by
  obtain ⟨a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11⟩ := O3_cf (2 * q)
  obtain ⟨b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11⟩ := O3_cf (2 * q + 1)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [show 24 * q + 0 = 12 * (2 * q) + 0 by ring, a0]; ring
  · rw [show 24 * q + 1 = 12 * (2 * q) + 1 by ring, a1]; ring
  · rw [show 24 * q + 2 = 12 * (2 * q) + 2 by ring, a2]; ring
  · rw [show 24 * q + 3 = 12 * (2 * q) + 3 by ring, a3]; ring
  · rw [show 24 * q + 4 = 12 * (2 * q) + 4 by ring, a4]; ring
  · rw [show 24 * q + 5 = 12 * (2 * q) + 5 by ring, a5]; ring
  · rw [show 24 * q + 6 = 12 * (2 * q) + 6 by ring, a6]; ring
  · rw [show 24 * q + 7 = 12 * (2 * q) + 7 by ring, a7]; ring
  · rw [show 24 * q + 8 = 12 * (2 * q) + 8 by ring, a8]; ring
  · rw [show 24 * q + 9 = 12 * (2 * q) + 9 by ring, a9]; ring
  · rw [show 24 * q + 10 = 12 * (2 * q) + 10 by ring, a10]; ring
  · rw [show 24 * q + 11 = 12 * (2 * q) + 11 by ring, a11]; ring
  · rw [show 24 * q + 12 = 12 * (2 * q + 1) + 0 by ring, b0]; ring
  · rw [show 24 * q + 13 = 12 * (2 * q + 1) + 1 by ring, b1]; ring
  · rw [show 24 * q + 14 = 12 * (2 * q + 1) + 2 by ring, b2]; ring
  · rw [show 24 * q + 15 = 12 * (2 * q + 1) + 3 by ring, b3]; ring
  · rw [show 24 * q + 16 = 12 * (2 * q + 1) + 4 by ring, b4]; ring
  · rw [show 24 * q + 17 = 12 * (2 * q + 1) + 5 by ring, b5]; ring
  · rw [show 24 * q + 18 = 12 * (2 * q + 1) + 6 by ring, b6]; ring
  · rw [show 24 * q + 19 = 12 * (2 * q + 1) + 7 by ring, b7]; ring
  · rw [show 24 * q + 20 = 12 * (2 * q + 1) + 8 by ring, b8]; ring
  · rw [show 24 * q + 21 = 12 * (2 * q + 1) + 9 by ring, b9]; ring
  · rw [show 24 * q + 22 = 12 * (2 * q + 1) + 10 by ring, b10]; ring
  · rw [show 24 * q + 23 = 12 * (2 * q + 1) + 11 by ring, b11]; ring

theorem O3_le (m : ℕ) : O3 m ≤ 3 * P3 m := by
  unfold O3 P3
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum (fun u _ => ?_)
  calc ∑ v ∈ Icc u ((m - u) / 2), (u % 2 + v % 2 + (m - u - v) % 2) ≤ ∑ _v ∈ Icc u ((m - u) / 2), 3 :=
        Finset.sum_le_sum (fun v _ => by omega)
    _ = 3 * ((m - u) / 2 + 1 - u) := by simp [mul_comm]

theorem cnt3 (m c : ℕ) :
    ∑ u ∈ Icc 1 (m / 3), ∑ _v ∈ Icc u ((m - u) / 2), c = c * P3 m := by
  unfold P3
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl (fun u _ => ?_)
  simp only [Finset.sum_const, Nat.card_Icc, smul_eq_mul]
  exact mul_comm _ _

theorem reidx (n k : ℕ) (hk1 : 1 ≤ k) (hk : 4 * k ≤ n) (G : ℕ → ℕ → ℕ) :
    ∑ j ∈ Icc k ((n - k) / 3), ∑ i ∈ Icc j ((n - j - k) / 2), G i j
      = ∑ u ∈ Icc 1 ((n + 3 - 4 * k) / 3), ∑ v ∈ Icc u ((n + 3 - 4 * k - u) / 2),
          G (k - 1 + v) (k - 1 + u) := by
  rw [sum_Icc_range k, sum_Icc_range 1]
  rw [show (n + 3 - 4 * k) / 3 + 1 - 1 = (n - k) / 3 + 1 - k by omega]
  refine Finset.sum_congr rfl (fun t ht => ?_)
  rw [Finset.mem_range] at ht
  rw [sum_Icc_range (k + t), sum_Icc_range (1 + t)]
  rw [show (n + 3 - 4 * k - (1 + t)) / 2 + 1 - (1 + t) = (n - (k + t) - k) / 2 + 1 - (k + t) by omega]
  refine Finset.sum_congr rfl (fun s hs => ?_)
  rw [Finset.mem_range] at hs
  rw [show k + t + s = k - 1 + (1 + t + s) by omega, show k + t = k - 1 + (1 + t) by omega]

def W (n k : ℕ) : ℕ :=
  ∑ j ∈ Icc k ((n - k) / 3), ∑ i ∈ Icc j ((n - j - k) / 2), (i % 2 + j % 2 + k % 2 + (n - i - j - k) % 2)

theorem W_odd (n k : ℕ) (hk1 : 1 ≤ k) (hk : 4 * k ≤ n) (ho : k % 2 = 1) :
    W n k = P3 (n + 3 - 4 * k) + O3 (n + 3 - 4 * k) := by
  unfold W
  rw [reidx n k hk1 hk (fun i j => i % 2 + j % 2 + k % 2 + (n - i - j - k) % 2)]
  have e : ∀ u ∈ Icc 1 ((n + 3 - 4 * k) / 3), ∀ v ∈ Icc u ((n + 3 - 4 * k - u) / 2),
      ((k - 1 + v) % 2 + (k - 1 + u) % 2 + k % 2 + (n - (k - 1 + v) - (k - 1 + u) - k) % 2)
        = 1 + (u % 2 + v % 2 + (n + 3 - 4 * k - u - v) % 2) := by
    intro u hu v hv
    rw [Finset.mem_Icc] at hu hv
    omega
  rw [Finset.sum_congr rfl (fun u hu => Finset.sum_congr rfl (e u hu))]
  rw [Finset.sum_congr rfl (fun u _ => Finset.sum_add_distrib), Finset.sum_add_distrib, cnt3, one_mul]
  rfl

theorem W_even (n k : ℕ) (hk1 : 1 ≤ k) (hk : 4 * k ≤ n) (ho : k % 2 = 0) :
    W n k + O3 (n + 3 - 4 * k) = 3 * P3 (n + 3 - 4 * k) := by
  unfold W
  rw [reidx n k hk1 hk (fun i j => i % 2 + j % 2 + k % 2 + (n - i - j - k) % 2)]
  unfold O3
  rw [← Finset.sum_add_distrib]
  have h2 : ∀ u ∈ Icc 1 ((n + 3 - 4 * k) / 3),
      (∑ v ∈ Icc u ((n + 3 - 4 * k - u) / 2),
        ((k - 1 + v) % 2 + (k - 1 + u) % 2 + k % 2 + (n - (k - 1 + v) - (k - 1 + u) - k) % 2))
      + (∑ v ∈ Icc u ((n + 3 - 4 * k - u) / 2), (u % 2 + v % 2 + (n + 3 - 4 * k - u - v) % 2))
      = ∑ _v ∈ Icc u ((n + 3 - 4 * k - u) / 2), 3 := by
    intro u hu
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun v hv => ?_)
    rw [Finset.mem_Icc] at hu hv
    omega
  rw [Finset.sum_congr rfl h2]
  exact cnt3 _ 3

def O4 (n : ℕ) : ℕ := ∑ k ∈ Icc 1 (n / 4), W n k

theorem O4_shift (n : ℕ) :
    O4 (n + 8) + O3 (n + 3) = O4 n + P3 (n + 7) + O3 (n + 7) + 3 * P3 (n + 3) := by
  have hW : ∀ k, 1 ≤ k → 4 * k ≤ n → W (n + 8) (k + 2) = W n k := by
    intro k hk1 hk
    have e : n + 8 + 3 - 4 * (k + 2) = n + 3 - 4 * k := by omega
    by_cases ho : k % 2 = 1
    · have h1 := W_odd (n + 8) (k + 2) (by omega) (by omega) (by omega)
      have h2 := W_odd n k hk1 hk ho
      rw [e] at h1; omega
    · have h1 := W_even (n + 8) (k + 2) (by omega) (by omega) (by omega)
      have h2 := W_even n k hk1 hk (by omega)
      rw [e] at h1; omega
  have w1 : W (n + 8) 1 = P3 (n + 7) + O3 (n + 7) := by
    have h := W_odd (n + 8) 1 (by omega) (by omega) (by omega)
    rw [show n + 8 + 3 - 4 * 1 = n + 7 by omega] at h; exact h
  have w2 : W (n + 8) 2 + O3 (n + 3) = 3 * P3 (n + 3) := by
    have h := W_even (n + 8) 2 (by omega) (by omega) (by omega)
    rw [show n + 8 + 3 - 4 * 2 = n + 3 by omega] at h; exact h
  have w2' : W (n + 8) (1 + 1) + O3 (n + 3) = 3 * P3 (n + 3) := w2
  unfold O4
  rw [sum_Icc_range, sum_Icc_range, show (n + 8) / 4 + 1 - 1 = n / 4 + 1 + 1 by omega,
    show n / 4 + 1 - 1 = n / 4 by omega, Finset.sum_range_succ' _ (n / 4 + 1),
    Finset.sum_range_succ' _ (n / 4)]
  have h : ∀ t ∈ range (n / 4), W (n + 8) (1 + (t + 1 + 1)) = W n (1 + t) := by
    intro t ht
    rw [Finset.mem_range] at ht
    rw [show 1 + (t + 1 + 1) = (1 + t) + 2 by omega]
    exact hW (1 + t) (by omega) (by omega)
  rw [Finset.sum_congr rfl h]
  simp only [Nat.add_zero, Nat.zero_add] at w1 w2' ⊢
  omega

theorem O4_shift' (n a b c : ℕ) (ha : a = n + 8) (hb : b = n + 3) (hc : c = n + 7) :
    O4 a + O3 b = O4 n + P3 c + O3 c + 3 * P3 b := by
  subst ha hb hc; exact O4_shift n

theorem O4_step0 (q : ℕ) (ih : O4 (24 * q) = 0 + 4 * q + 36 * q ^ 2 + 192 * q ^ 3) :
    O4 (24 * (q + 1)) = 0 + 4 * (q + 1) + 36 * (q + 1) ^ 2 + 192 * (q + 1) ^ 3 := by
  obtain ⟨t0, t1, t2, t3, t4, t5, t6, t7, t8, t9, t10, t11, t12, t13, t14, t15, t16, t17, t18, t19, t20, t21, t22, t23⟩ := O3_24 q
  obtain ⟨v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18, v19, v20, v21, v22, v23⟩ := O3_24 (q + 1)
  have h0 := O4_shift' (24 * q) (24 * q + 8) (24 * q + 3) (24 * q + 7) (by omega) (by omega) (by omega)
  have h8 := O4_shift' (24 * q + 8) (24 * q + 16) (24 * q + 11) (24 * q + 15) (by omega) (by omega) (by omega)
  have h16 := O4_shift' (24 * q + 16) (24 * (q + 1)) (24 * q + 19) (24 * q + 23) (by omega) (by omega) (by omega)
  have o3 := t3
  have o7 := t7
  have o11 := t11
  have o15 := t15
  have o19 := t19
  have o23 := t23
  have f3 := P3_f (24 * q + 3)
  have c3 : (24 * q + 3) % 6 = 3 := by omega
  have f7 := P3_f (24 * q + 7)
  have c7 : (24 * q + 7) % 6 = 1 := by omega
  have f11 := P3_f (24 * q + 11)
  have c11 : (24 * q + 11) % 6 = 5 := by omega
  have f15 := P3_f (24 * q + 15)
  have c15 : (24 * q + 15) % 6 = 3 := by omega
  have f19 := P3_f (24 * q + 19)
  have c19 : (24 * q + 19) % 6 = 1 := by omega
  have f23 := P3_f (24 * q + 23)
  have c23 : (24 * q + 23) % 6 = 5 := by omega
  simp only [E6, c3, c7, c11, c15, c19, c23] at f3 f7 f11 f15 f19 f23
  norm_num at f3 f7 f11 f15 f19 f23
  zify at ih h0 h8 h16 o3 o7 o11 o15 o19 o23 ⊢
  push_cast at ih h0 h8 h16 o3 o7 o11 o15 o19 o23 ⊢
  linarith

theorem O4_step1 (q : ℕ) (ih : O4 (24 * q + 1) = 0 + 2 * q + 60 * q ^ 2 + 192 * q ^ 3) :
    O4 (24 * (q + 1) + 1) = 0 + 2 * (q + 1) + 60 * (q + 1) ^ 2 + 192 * (q + 1) ^ 3 := by
  obtain ⟨t0, t1, t2, t3, t4, t5, t6, t7, t8, t9, t10, t11, t12, t13, t14, t15, t16, t17, t18, t19, t20, t21, t22, t23⟩ := O3_24 q
  obtain ⟨v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18, v19, v20, v21, v22, v23⟩ := O3_24 (q + 1)
  have h0 := O4_shift' (24 * q + 1) (24 * q + 9) (24 * q + 4) (24 * q + 8) (by omega) (by omega) (by omega)
  have h8 := O4_shift' (24 * q + 9) (24 * q + 17) (24 * q + 12) (24 * q + 16) (by omega) (by omega) (by omega)
  have h16 := O4_shift' (24 * q + 17) (24 * (q + 1) + 1) (24 * q + 20) (24 * (q + 1)) (by omega) (by omega) (by omega)
  have o4 := t4
  have o8 := t8
  have o12 := t12
  have o16 := t16
  have o20 := t20
  have o24 := v0
  simp only [Nat.add_zero] at o24
  have f4 := P3_f (24 * q + 4)
  have c4 : (24 * q + 4) % 6 = 4 := by omega
  have f8 := P3_f (24 * q + 8)
  have c8 : (24 * q + 8) % 6 = 2 := by omega
  have f12 := P3_f (24 * q + 12)
  have c12 : (24 * q + 12) % 6 = 0 := by omega
  have f16 := P3_f (24 * q + 16)
  have c16 : (24 * q + 16) % 6 = 4 := by omega
  have f20 := P3_f (24 * q + 20)
  have c20 : (24 * q + 20) % 6 = 2 := by omega
  have f24 := P3_f (24 * (q + 1))
  have c24 : (24 * (q + 1)) % 6 = 0 := by omega
  simp only [E6, c4, c8, c12, c16, c20, c24] at f4 f8 f12 f16 f20 f24
  norm_num at f4 f8 f12 f16 f20 f24
  zify at ih h0 h8 h16 o4 o8 o12 o16 o20 o24 ⊢
  push_cast at ih h0 h8 h16 o4 o8 o12 o16 o20 o24 ⊢
  linarith

theorem O4_step2 (q : ℕ) (ih : O4 (24 * q + 2) = 0 + 14 * q + 84 * q ^ 2 + 192 * q ^ 3) :
    O4 (24 * (q + 1) + 2) = 0 + 14 * (q + 1) + 84 * (q + 1) ^ 2 + 192 * (q + 1) ^ 3 := by
  obtain ⟨t0, t1, t2, t3, t4, t5, t6, t7, t8, t9, t10, t11, t12, t13, t14, t15, t16, t17, t18, t19, t20, t21, t22, t23⟩ := O3_24 q
  obtain ⟨v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18, v19, v20, v21, v22, v23⟩ := O3_24 (q + 1)
  have h0 := O4_shift' (24 * q + 2) (24 * q + 10) (24 * q + 5) (24 * q + 9) (by omega) (by omega) (by omega)
  have h8 := O4_shift' (24 * q + 10) (24 * q + 18) (24 * q + 13) (24 * q + 17) (by omega) (by omega) (by omega)
  have h16 := O4_shift' (24 * q + 18) (24 * (q + 1) + 2) (24 * q + 21) (24 * (q + 1) + 1) (by omega) (by omega) (by omega)
  have o5 := t5
  have o9 := t9
  have o13 := t13
  have o17 := t17
  have o21 := t21
  have o25 := v1
  have f5 := P3_f (24 * q + 5)
  have c5 : (24 * q + 5) % 6 = 5 := by omega
  have f9 := P3_f (24 * q + 9)
  have c9 : (24 * q + 9) % 6 = 3 := by omega
  have f13 := P3_f (24 * q + 13)
  have c13 : (24 * q + 13) % 6 = 1 := by omega
  have f17 := P3_f (24 * q + 17)
  have c17 : (24 * q + 17) % 6 = 5 := by omega
  have f21 := P3_f (24 * q + 21)
  have c21 : (24 * q + 21) % 6 = 3 := by omega
  have f25 := P3_f (24 * (q + 1) + 1)
  have c25 : (24 * (q + 1) + 1) % 6 = 1 := by omega
  simp only [E6, c5, c9, c13, c17, c21, c25] at f5 f9 f13 f17 f21 f25
  norm_num at f5 f9 f13 f17 f21 f25
  zify at ih h0 h8 h16 o5 o9 o13 o17 o21 o25 ⊢
  push_cast at ih h0 h8 h16 o5 o9 o13 o17 o21 o25 ⊢
  linarith

theorem O4_step3 (q : ℕ) (ih : O4 (24 * q + 3) = 0 + 16 * q + 108 * q ^ 2 + 192 * q ^ 3) :
    O4 (24 * (q + 1) + 3) = 0 + 16 * (q + 1) + 108 * (q + 1) ^ 2 + 192 * (q + 1) ^ 3 := by
  obtain ⟨t0, t1, t2, t3, t4, t5, t6, t7, t8, t9, t10, t11, t12, t13, t14, t15, t16, t17, t18, t19, t20, t21, t22, t23⟩ := O3_24 q
  obtain ⟨v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18, v19, v20, v21, v22, v23⟩ := O3_24 (q + 1)
  have h0 := O4_shift' (24 * q + 3) (24 * q + 11) (24 * q + 6) (24 * q + 10) (by omega) (by omega) (by omega)
  have h8 := O4_shift' (24 * q + 11) (24 * q + 19) (24 * q + 14) (24 * q + 18) (by omega) (by omega) (by omega)
  have h16 := O4_shift' (24 * q + 19) (24 * (q + 1) + 3) (24 * q + 22) (24 * (q + 1) + 2) (by omega) (by omega) (by omega)
  have o6 := t6
  have o10 := t10
  have o14 := t14
  have o18 := t18
  have o22 := t22
  have o26 := v2
  have f6 := P3_f (24 * q + 6)
  have c6 : (24 * q + 6) % 6 = 0 := by omega
  have f10 := P3_f (24 * q + 10)
  have c10 : (24 * q + 10) % 6 = 4 := by omega
  have f14 := P3_f (24 * q + 14)
  have c14 : (24 * q + 14) % 6 = 2 := by omega
  have f18 := P3_f (24 * q + 18)
  have c18 : (24 * q + 18) % 6 = 0 := by omega
  have f22 := P3_f (24 * q + 22)
  have c22 : (24 * q + 22) % 6 = 4 := by omega
  have f26 := P3_f (24 * (q + 1) + 2)
  have c26 : (24 * (q + 1) + 2) % 6 = 2 := by omega
  simp only [E6, c6, c10, c14, c18, c22, c26] at f6 f10 f14 f18 f22 f26
  norm_num at f6 f10 f14 f18 f22 f26
  zify at ih h0 h8 h16 o6 o10 o14 o18 o22 o26 ⊢
  push_cast at ih h0 h8 h16 o6 o10 o14 o18 o22 o26 ⊢
  linarith

theorem O4_step4 (q : ℕ) (ih : O4 (24 * q + 4) = 4 + 32 * q + 132 * q ^ 2 + 192 * q ^ 3) :
    O4 (24 * (q + 1) + 4) = 4 + 32 * (q + 1) + 132 * (q + 1) ^ 2 + 192 * (q + 1) ^ 3 := by
  obtain ⟨t0, t1, t2, t3, t4, t5, t6, t7, t8, t9, t10, t11, t12, t13, t14, t15, t16, t17, t18, t19, t20, t21, t22, t23⟩ := O3_24 q
  obtain ⟨v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18, v19, v20, v21, v22, v23⟩ := O3_24 (q + 1)
  have h0 := O4_shift' (24 * q + 4) (24 * q + 12) (24 * q + 7) (24 * q + 11) (by omega) (by omega) (by omega)
  have h8 := O4_shift' (24 * q + 12) (24 * q + 20) (24 * q + 15) (24 * q + 19) (by omega) (by omega) (by omega)
  have h16 := O4_shift' (24 * q + 20) (24 * (q + 1) + 4) (24 * q + 23) (24 * (q + 1) + 3) (by omega) (by omega) (by omega)
  have o7 := t7
  have o11 := t11
  have o15 := t15
  have o19 := t19
  have o23 := t23
  have o27 := v3
  have f7 := P3_f (24 * q + 7)
  have c7 : (24 * q + 7) % 6 = 1 := by omega
  have f11 := P3_f (24 * q + 11)
  have c11 : (24 * q + 11) % 6 = 5 := by omega
  have f15 := P3_f (24 * q + 15)
  have c15 : (24 * q + 15) % 6 = 3 := by omega
  have f19 := P3_f (24 * q + 19)
  have c19 : (24 * q + 19) % 6 = 1 := by omega
  have f23 := P3_f (24 * q + 23)
  have c23 : (24 * q + 23) % 6 = 5 := by omega
  have f27 := P3_f (24 * (q + 1) + 3)
  have c27 : (24 * (q + 1) + 3) % 6 = 3 := by omega
  simp only [E6, c7, c11, c15, c19, c23, c27] at f7 f11 f15 f19 f23 f27
  norm_num at f7 f11 f15 f19 f23 f27
  zify at ih h0 h8 h16 o7 o11 o15 o19 o23 o27 ⊢
  push_cast at ih h0 h8 h16 o7 o11 o15 o19 o23 o27 ⊢
  linarith

theorem O4_step5 (q : ℕ) (ih : O4 (24 * q + 5) = 3 + 38 * q + 156 * q ^ 2 + 192 * q ^ 3) :
    O4 (24 * (q + 1) + 5) = 3 + 38 * (q + 1) + 156 * (q + 1) ^ 2 + 192 * (q + 1) ^ 3 := by
  obtain ⟨t0, t1, t2, t3, t4, t5, t6, t7, t8, t9, t10, t11, t12, t13, t14, t15, t16, t17, t18, t19, t20, t21, t22, t23⟩ := O3_24 q
  obtain ⟨v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18, v19, v20, v21, v22, v23⟩ := O3_24 (q + 1)
  have h0 := O4_shift' (24 * q + 5) (24 * q + 13) (24 * q + 8) (24 * q + 12) (by omega) (by omega) (by omega)
  have h8 := O4_shift' (24 * q + 13) (24 * q + 21) (24 * q + 16) (24 * q + 20) (by omega) (by omega) (by omega)
  have h16 := O4_shift' (24 * q + 21) (24 * (q + 1) + 5) (24 * (q + 1)) (24 * (q + 1) + 4) (by omega) (by omega) (by omega)
  have o8 := t8
  have o12 := t12
  have o16 := t16
  have o20 := t20
  have o24 := v0
  simp only [Nat.add_zero] at o24
  have o28 := v4
  have f8 := P3_f (24 * q + 8)
  have c8 : (24 * q + 8) % 6 = 2 := by omega
  have f12 := P3_f (24 * q + 12)
  have c12 : (24 * q + 12) % 6 = 0 := by omega
  have f16 := P3_f (24 * q + 16)
  have c16 : (24 * q + 16) % 6 = 4 := by omega
  have f20 := P3_f (24 * q + 20)
  have c20 : (24 * q + 20) % 6 = 2 := by omega
  have f24 := P3_f (24 * (q + 1))
  have c24 : (24 * (q + 1)) % 6 = 0 := by omega
  have f28 := P3_f (24 * (q + 1) + 4)
  have c28 : (24 * (q + 1) + 4) % 6 = 4 := by omega
  simp only [E6, c8, c12, c16, c20, c24, c28] at f8 f12 f16 f20 f24 f28
  norm_num at f8 f12 f16 f20 f24 f28
  zify at ih h0 h8 h16 o8 o12 o16 o20 o24 o28 ⊢
  push_cast at ih h0 h8 h16 o8 o12 o16 o20 o24 o28 ⊢
  linarith

theorem O4_step6 (q : ℕ) (ih : O4 (24 * q + 6) = 6 + 58 * q + 180 * q ^ 2 + 192 * q ^ 3) :
    O4 (24 * (q + 1) + 6) = 6 + 58 * (q + 1) + 180 * (q + 1) ^ 2 + 192 * (q + 1) ^ 3 := by
  obtain ⟨t0, t1, t2, t3, t4, t5, t6, t7, t8, t9, t10, t11, t12, t13, t14, t15, t16, t17, t18, t19, t20, t21, t22, t23⟩ := O3_24 q
  obtain ⟨v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18, v19, v20, v21, v22, v23⟩ := O3_24 (q + 1)
  have h0 := O4_shift' (24 * q + 6) (24 * q + 14) (24 * q + 9) (24 * q + 13) (by omega) (by omega) (by omega)
  have h8 := O4_shift' (24 * q + 14) (24 * q + 22) (24 * q + 17) (24 * q + 21) (by omega) (by omega) (by omega)
  have h16 := O4_shift' (24 * q + 22) (24 * (q + 1) + 6) (24 * (q + 1) + 1) (24 * (q + 1) + 5) (by omega) (by omega) (by omega)
  have o9 := t9
  have o13 := t13
  have o17 := t17
  have o21 := t21
  have o25 := v1
  have o29 := v5
  have f9 := P3_f (24 * q + 9)
  have c9 : (24 * q + 9) % 6 = 3 := by omega
  have f13 := P3_f (24 * q + 13)
  have c13 : (24 * q + 13) % 6 = 1 := by omega
  have f17 := P3_f (24 * q + 17)
  have c17 : (24 * q + 17) % 6 = 5 := by omega
  have f21 := P3_f (24 * q + 21)
  have c21 : (24 * q + 21) % 6 = 3 := by omega
  have f25 := P3_f (24 * (q + 1) + 1)
  have c25 : (24 * (q + 1) + 1) % 6 = 1 := by omega
  have f29 := P3_f (24 * (q + 1) + 5)
  have c29 : (24 * (q + 1) + 5) % 6 = 5 := by omega
  simp only [E6, c9, c13, c17, c21, c25, c29] at f9 f13 f17 f21 f25 f29
  norm_num at f9 f13 f17 f21 f25 f29
  zify at ih h0 h8 h16 o9 o13 o17 o21 o25 o29 ⊢
  push_cast at ih h0 h8 h16 o9 o13 o17 o21 o25 o29 ⊢
  linarith

theorem O4_step7 (q : ℕ) (ih : O4 (24 * q + 7) = 7 + 68 * q + 204 * q ^ 2 + 192 * q ^ 3) :
    O4 (24 * (q + 1) + 7) = 7 + 68 * (q + 1) + 204 * (q + 1) ^ 2 + 192 * (q + 1) ^ 3 := by
  obtain ⟨t0, t1, t2, t3, t4, t5, t6, t7, t8, t9, t10, t11, t12, t13, t14, t15, t16, t17, t18, t19, t20, t21, t22, t23⟩ := O3_24 q
  obtain ⟨v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18, v19, v20, v21, v22, v23⟩ := O3_24 (q + 1)
  have h0 := O4_shift' (24 * q + 7) (24 * q + 15) (24 * q + 10) (24 * q + 14) (by omega) (by omega) (by omega)
  have h8 := O4_shift' (24 * q + 15) (24 * q + 23) (24 * q + 18) (24 * q + 22) (by omega) (by omega) (by omega)
  have h16 := O4_shift' (24 * q + 23) (24 * (q + 1) + 7) (24 * (q + 1) + 2) (24 * (q + 1) + 6) (by omega) (by omega) (by omega)
  have o10 := t10
  have o14 := t14
  have o18 := t18
  have o22 := t22
  have o26 := v2
  have o30 := v6
  have f10 := P3_f (24 * q + 10)
  have c10 : (24 * q + 10) % 6 = 4 := by omega
  have f14 := P3_f (24 * q + 14)
  have c14 : (24 * q + 14) % 6 = 2 := by omega
  have f18 := P3_f (24 * q + 18)
  have c18 : (24 * q + 18) % 6 = 0 := by omega
  have f22 := P3_f (24 * q + 22)
  have c22 : (24 * q + 22) % 6 = 4 := by omega
  have f26 := P3_f (24 * (q + 1) + 2)
  have c26 : (24 * (q + 1) + 2) % 6 = 2 := by omega
  have f30 := P3_f (24 * (q + 1) + 6)
  have c30 : (24 * (q + 1) + 6) % 6 = 0 := by omega
  simp only [E6, c10, c14, c18, c22, c26, c30] at f10 f14 f18 f22 f26 f30
  norm_num at f10 f14 f18 f22 f26 f30
  zify at ih h0 h8 h16 o10 o14 o18 o22 o26 o30 ⊢
  push_cast at ih h0 h8 h16 o10 o14 o18 o22 o26 o30 ⊢
  linarith

theorem O4_step8 (q : ℕ) (ih : O4 (24 * q + 8) = 12 + 92 * q + 228 * q ^ 2 + 192 * q ^ 3) :
    O4 (24 * (q + 1) + 8) = 12 + 92 * (q + 1) + 228 * (q + 1) ^ 2 + 192 * (q + 1) ^ 3 := by
  obtain ⟨t0, t1, t2, t3, t4, t5, t6, t7, t8, t9, t10, t11, t12, t13, t14, t15, t16, t17, t18, t19, t20, t21, t22, t23⟩ := O3_24 q
  obtain ⟨v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18, v19, v20, v21, v22, v23⟩ := O3_24 (q + 1)
  have h0 := O4_shift' (24 * q + 8) (24 * q + 16) (24 * q + 11) (24 * q + 15) (by omega) (by omega) (by omega)
  have h8 := O4_shift' (24 * q + 16) (24 * (q + 1)) (24 * q + 19) (24 * q + 23) (by omega) (by omega) (by omega)
  have h16 := O4_shift' (24 * (q + 1)) (24 * (q + 1) + 8) (24 * (q + 1) + 3) (24 * (q + 1) + 7) (by omega) (by omega) (by omega)
  have o11 := t11
  have o15 := t15
  have o19 := t19
  have o23 := t23
  have o27 := v3
  have o31 := v7
  have f11 := P3_f (24 * q + 11)
  have c11 : (24 * q + 11) % 6 = 5 := by omega
  have f15 := P3_f (24 * q + 15)
  have c15 : (24 * q + 15) % 6 = 3 := by omega
  have f19 := P3_f (24 * q + 19)
  have c19 : (24 * q + 19) % 6 = 1 := by omega
  have f23 := P3_f (24 * q + 23)
  have c23 : (24 * q + 23) % 6 = 5 := by omega
  have f27 := P3_f (24 * (q + 1) + 3)
  have c27 : (24 * (q + 1) + 3) % 6 = 3 := by omega
  have f31 := P3_f (24 * (q + 1) + 7)
  have c31 : (24 * (q + 1) + 7) % 6 = 1 := by omega
  simp only [E6, c11, c15, c19, c23, c27, c31] at f11 f15 f19 f23 f27 f31
  norm_num at f11 f15 f19 f23 f27 f31
  zify at ih h0 h8 h16 o11 o15 o19 o23 o27 o31 ⊢
  push_cast at ih h0 h8 h16 o11 o15 o19 o23 o27 o31 ⊢
  linarith

theorem O4_step9 (q : ℕ) (ih : O4 (24 * q + 9) = 14 + 106 * q + 252 * q ^ 2 + 192 * q ^ 3) :
    O4 (24 * (q + 1) + 9) = 14 + 106 * (q + 1) + 252 * (q + 1) ^ 2 + 192 * (q + 1) ^ 3 := by
  obtain ⟨t0, t1, t2, t3, t4, t5, t6, t7, t8, t9, t10, t11, t12, t13, t14, t15, t16, t17, t18, t19, t20, t21, t22, t23⟩ := O3_24 q
  obtain ⟨v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18, v19, v20, v21, v22, v23⟩ := O3_24 (q + 1)
  have h0 := O4_shift' (24 * q + 9) (24 * q + 17) (24 * q + 12) (24 * q + 16) (by omega) (by omega) (by omega)
  have h8 := O4_shift' (24 * q + 17) (24 * (q + 1) + 1) (24 * q + 20) (24 * (q + 1)) (by omega) (by omega) (by omega)
  have h16 := O4_shift' (24 * (q + 1) + 1) (24 * (q + 1) + 9) (24 * (q + 1) + 4) (24 * (q + 1) + 8) (by omega) (by omega) (by omega)
  have o12 := t12
  have o16 := t16
  have o20 := t20
  have o24 := v0
  simp only [Nat.add_zero] at o24
  have o28 := v4
  have o32 := v8
  have f12 := P3_f (24 * q + 12)
  have c12 : (24 * q + 12) % 6 = 0 := by omega
  have f16 := P3_f (24 * q + 16)
  have c16 : (24 * q + 16) % 6 = 4 := by omega
  have f20 := P3_f (24 * q + 20)
  have c20 : (24 * q + 20) % 6 = 2 := by omega
  have f24 := P3_f (24 * (q + 1))
  have c24 : (24 * (q + 1)) % 6 = 0 := by omega
  have f28 := P3_f (24 * (q + 1) + 4)
  have c28 : (24 * (q + 1) + 4) % 6 = 4 := by omega
  have f32 := P3_f (24 * (q + 1) + 8)
  have c32 : (24 * (q + 1) + 8) % 6 = 2 := by omega
  simp only [E6, c12, c16, c20, c24, c28, c32] at f12 f16 f20 f24 f28 f32
  norm_num at f12 f16 f20 f24 f28 f32
  zify at ih h0 h8 h16 o12 o16 o20 o24 o28 o32 ⊢
  push_cast at ih h0 h8 h16 o12 o16 o20 o24 o28 o32 ⊢
  linarith

theorem O4_step10 (q : ℕ) (ih : O4 (24 * q + 10) = 22 + 134 * q + 276 * q ^ 2 + 192 * q ^ 3) :
    O4 (24 * (q + 1) + 10) = 22 + 134 * (q + 1) + 276 * (q + 1) ^ 2 + 192 * (q + 1) ^ 3 := by
  obtain ⟨t0, t1, t2, t3, t4, t5, t6, t7, t8, t9, t10, t11, t12, t13, t14, t15, t16, t17, t18, t19, t20, t21, t22, t23⟩ := O3_24 q
  obtain ⟨v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18, v19, v20, v21, v22, v23⟩ := O3_24 (q + 1)
  have h0 := O4_shift' (24 * q + 10) (24 * q + 18) (24 * q + 13) (24 * q + 17) (by omega) (by omega) (by omega)
  have h8 := O4_shift' (24 * q + 18) (24 * (q + 1) + 2) (24 * q + 21) (24 * (q + 1) + 1) (by omega) (by omega) (by omega)
  have h16 := O4_shift' (24 * (q + 1) + 2) (24 * (q + 1) + 10) (24 * (q + 1) + 5) (24 * (q + 1) + 9) (by omega) (by omega) (by omega)
  have o13 := t13
  have o17 := t17
  have o21 := t21
  have o25 := v1
  have o29 := v5
  have o33 := v9
  have f13 := P3_f (24 * q + 13)
  have c13 : (24 * q + 13) % 6 = 1 := by omega
  have f17 := P3_f (24 * q + 17)
  have c17 : (24 * q + 17) % 6 = 5 := by omega
  have f21 := P3_f (24 * q + 21)
  have c21 : (24 * q + 21) % 6 = 3 := by omega
  have f25 := P3_f (24 * (q + 1) + 1)
  have c25 : (24 * (q + 1) + 1) % 6 = 1 := by omega
  have f29 := P3_f (24 * (q + 1) + 5)
  have c29 : (24 * (q + 1) + 5) % 6 = 5 := by omega
  have f33 := P3_f (24 * (q + 1) + 9)
  have c33 : (24 * (q + 1) + 9) % 6 = 3 := by omega
  simp only [E6, c13, c17, c21, c25, c29, c33] at f13 f17 f21 f25 f29 f33
  norm_num at f13 f17 f21 f25 f29 f33
  zify at ih h0 h8 h16 o13 o17 o21 o25 o29 o33 ⊢
  push_cast at ih h0 h8 h16 o13 o17 o21 o25 o29 o33 ⊢
  linarith

theorem O4_step11 (q : ℕ) (ih : O4 (24 * q + 11) = 25 + 152 * q + 300 * q ^ 2 + 192 * q ^ 3) :
    O4 (24 * (q + 1) + 11) = 25 + 152 * (q + 1) + 300 * (q + 1) ^ 2 + 192 * (q + 1) ^ 3 := by
  obtain ⟨t0, t1, t2, t3, t4, t5, t6, t7, t8, t9, t10, t11, t12, t13, t14, t15, t16, t17, t18, t19, t20, t21, t22, t23⟩ := O3_24 q
  obtain ⟨v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18, v19, v20, v21, v22, v23⟩ := O3_24 (q + 1)
  have h0 := O4_shift' (24 * q + 11) (24 * q + 19) (24 * q + 14) (24 * q + 18) (by omega) (by omega) (by omega)
  have h8 := O4_shift' (24 * q + 19) (24 * (q + 1) + 3) (24 * q + 22) (24 * (q + 1) + 2) (by omega) (by omega) (by omega)
  have h16 := O4_shift' (24 * (q + 1) + 3) (24 * (q + 1) + 11) (24 * (q + 1) + 6) (24 * (q + 1) + 10) (by omega) (by omega) (by omega)
  have o14 := t14
  have o18 := t18
  have o22 := t22
  have o26 := v2
  have o30 := v6
  have o34 := v10
  have f14 := P3_f (24 * q + 14)
  have c14 : (24 * q + 14) % 6 = 2 := by omega
  have f18 := P3_f (24 * q + 18)
  have c18 : (24 * q + 18) % 6 = 0 := by omega
  have f22 := P3_f (24 * q + 22)
  have c22 : (24 * q + 22) % 6 = 4 := by omega
  have f26 := P3_f (24 * (q + 1) + 2)
  have c26 : (24 * (q + 1) + 2) % 6 = 2 := by omega
  have f30 := P3_f (24 * (q + 1) + 6)
  have c30 : (24 * (q + 1) + 6) % 6 = 0 := by omega
  have f34 := P3_f (24 * (q + 1) + 10)
  have c34 : (24 * (q + 1) + 10) % 6 = 4 := by omega
  simp only [E6, c14, c18, c22, c26, c30, c34] at f14 f18 f22 f26 f30 f34
  norm_num at f14 f18 f22 f26 f30 f34
  zify at ih h0 h8 h16 o14 o18 o22 o26 o30 o34 ⊢
  push_cast at ih h0 h8 h16 o14 o18 o22 o26 o30 o34 ⊢
  linarith

theorem O4_step12 (q : ℕ) (ih : O4 (24 * q + 12) = 36 + 184 * q + 324 * q ^ 2 + 192 * q ^ 3) :
    O4 (24 * (q + 1) + 12) = 36 + 184 * (q + 1) + 324 * (q + 1) ^ 2 + 192 * (q + 1) ^ 3 := by
  obtain ⟨t0, t1, t2, t3, t4, t5, t6, t7, t8, t9, t10, t11, t12, t13, t14, t15, t16, t17, t18, t19, t20, t21, t22, t23⟩ := O3_24 q
  obtain ⟨v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18, v19, v20, v21, v22, v23⟩ := O3_24 (q + 1)
  have h0 := O4_shift' (24 * q + 12) (24 * q + 20) (24 * q + 15) (24 * q + 19) (by omega) (by omega) (by omega)
  have h8 := O4_shift' (24 * q + 20) (24 * (q + 1) + 4) (24 * q + 23) (24 * (q + 1) + 3) (by omega) (by omega) (by omega)
  have h16 := O4_shift' (24 * (q + 1) + 4) (24 * (q + 1) + 12) (24 * (q + 1) + 7) (24 * (q + 1) + 11) (by omega) (by omega) (by omega)
  have o15 := t15
  have o19 := t19
  have o23 := t23
  have o27 := v3
  have o31 := v7
  have o35 := v11
  have f15 := P3_f (24 * q + 15)
  have c15 : (24 * q + 15) % 6 = 3 := by omega
  have f19 := P3_f (24 * q + 19)
  have c19 : (24 * q + 19) % 6 = 1 := by omega
  have f23 := P3_f (24 * q + 23)
  have c23 : (24 * q + 23) % 6 = 5 := by omega
  have f27 := P3_f (24 * (q + 1) + 3)
  have c27 : (24 * (q + 1) + 3) % 6 = 3 := by omega
  have f31 := P3_f (24 * (q + 1) + 7)
  have c31 : (24 * (q + 1) + 7) % 6 = 1 := by omega
  have f35 := P3_f (24 * (q + 1) + 11)
  have c35 : (24 * (q + 1) + 11) % 6 = 5 := by omega
  simp only [E6, c15, c19, c23, c27, c31, c35] at f15 f19 f23 f27 f31 f35
  norm_num at f15 f19 f23 f27 f31 f35
  zify at ih h0 h8 h16 o15 o19 o23 o27 o31 o35 ⊢
  push_cast at ih h0 h8 h16 o15 o19 o23 o27 o31 o35 ⊢
  linarith

theorem O4_step13 (q : ℕ) (ih : O4 (24 * q + 13) = 40 + 206 * q + 348 * q ^ 2 + 192 * q ^ 3) :
    O4 (24 * (q + 1) + 13) = 40 + 206 * (q + 1) + 348 * (q + 1) ^ 2 + 192 * (q + 1) ^ 3 := by
  obtain ⟨t0, t1, t2, t3, t4, t5, t6, t7, t8, t9, t10, t11, t12, t13, t14, t15, t16, t17, t18, t19, t20, t21, t22, t23⟩ := O3_24 q
  obtain ⟨v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18, v19, v20, v21, v22, v23⟩ := O3_24 (q + 1)
  have h0 := O4_shift' (24 * q + 13) (24 * q + 21) (24 * q + 16) (24 * q + 20) (by omega) (by omega) (by omega)
  have h8 := O4_shift' (24 * q + 21) (24 * (q + 1) + 5) (24 * (q + 1)) (24 * (q + 1) + 4) (by omega) (by omega) (by omega)
  have h16 := O4_shift' (24 * (q + 1) + 5) (24 * (q + 1) + 13) (24 * (q + 1) + 8) (24 * (q + 1) + 12) (by omega) (by omega) (by omega)
  have o16 := t16
  have o20 := t20
  have o24 := v0
  simp only [Nat.add_zero] at o24
  have o28 := v4
  have o32 := v8
  have o36 := v12
  have f16 := P3_f (24 * q + 16)
  have c16 : (24 * q + 16) % 6 = 4 := by omega
  have f20 := P3_f (24 * q + 20)
  have c20 : (24 * q + 20) % 6 = 2 := by omega
  have f24 := P3_f (24 * (q + 1))
  have c24 : (24 * (q + 1)) % 6 = 0 := by omega
  have f28 := P3_f (24 * (q + 1) + 4)
  have c28 : (24 * (q + 1) + 4) % 6 = 4 := by omega
  have f32 := P3_f (24 * (q + 1) + 8)
  have c32 : (24 * (q + 1) + 8) % 6 = 2 := by omega
  have f36 := P3_f (24 * (q + 1) + 12)
  have c36 : (24 * (q + 1) + 12) % 6 = 0 := by omega
  simp only [E6, c16, c20, c24, c28, c32, c36] at f16 f20 f24 f28 f32 f36
  norm_num at f16 f20 f24 f28 f32 f36
  zify at ih h0 h8 h16 o16 o20 o24 o28 o32 o36 ⊢
  push_cast at ih h0 h8 h16 o16 o20 o24 o28 o32 o36 ⊢
  linarith

theorem O4_step14 (q : ℕ) (ih : O4 (24 * q + 14) = 52 + 242 * q + 372 * q ^ 2 + 192 * q ^ 3) :
    O4 (24 * (q + 1) + 14) = 52 + 242 * (q + 1) + 372 * (q + 1) ^ 2 + 192 * (q + 1) ^ 3 := by
  obtain ⟨t0, t1, t2, t3, t4, t5, t6, t7, t8, t9, t10, t11, t12, t13, t14, t15, t16, t17, t18, t19, t20, t21, t22, t23⟩ := O3_24 q
  obtain ⟨v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18, v19, v20, v21, v22, v23⟩ := O3_24 (q + 1)
  have h0 := O4_shift' (24 * q + 14) (24 * q + 22) (24 * q + 17) (24 * q + 21) (by omega) (by omega) (by omega)
  have h8 := O4_shift' (24 * q + 22) (24 * (q + 1) + 6) (24 * (q + 1) + 1) (24 * (q + 1) + 5) (by omega) (by omega) (by omega)
  have h16 := O4_shift' (24 * (q + 1) + 6) (24 * (q + 1) + 14) (24 * (q + 1) + 9) (24 * (q + 1) + 13) (by omega) (by omega) (by omega)
  have o17 := t17
  have o21 := t21
  have o25 := v1
  have o29 := v5
  have o33 := v9
  have o37 := v13
  have f17 := P3_f (24 * q + 17)
  have c17 : (24 * q + 17) % 6 = 5 := by omega
  have f21 := P3_f (24 * q + 21)
  have c21 : (24 * q + 21) % 6 = 3 := by omega
  have f25 := P3_f (24 * (q + 1) + 1)
  have c25 : (24 * (q + 1) + 1) % 6 = 1 := by omega
  have f29 := P3_f (24 * (q + 1) + 5)
  have c29 : (24 * (q + 1) + 5) % 6 = 5 := by omega
  have f33 := P3_f (24 * (q + 1) + 9)
  have c33 : (24 * (q + 1) + 9) % 6 = 3 := by omega
  have f37 := P3_f (24 * (q + 1) + 13)
  have c37 : (24 * (q + 1) + 13) % 6 = 1 := by omega
  simp only [E6, c17, c21, c25, c29, c33, c37] at f17 f21 f25 f29 f33 f37
  norm_num at f17 f21 f25 f29 f33 f37
  zify at ih h0 h8 h16 o17 o21 o25 o29 o33 o37 ⊢
  push_cast at ih h0 h8 h16 o17 o21 o25 o29 o33 o37 ⊢
  linarith

theorem O4_step15 (q : ℕ) (ih : O4 (24 * q + 15) = 59 + 268 * q + 396 * q ^ 2 + 192 * q ^ 3) :
    O4 (24 * (q + 1) + 15) = 59 + 268 * (q + 1) + 396 * (q + 1) ^ 2 + 192 * (q + 1) ^ 3 := by
  obtain ⟨t0, t1, t2, t3, t4, t5, t6, t7, t8, t9, t10, t11, t12, t13, t14, t15, t16, t17, t18, t19, t20, t21, t22, t23⟩ := O3_24 q
  obtain ⟨v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18, v19, v20, v21, v22, v23⟩ := O3_24 (q + 1)
  have h0 := O4_shift' (24 * q + 15) (24 * q + 23) (24 * q + 18) (24 * q + 22) (by omega) (by omega) (by omega)
  have h8 := O4_shift' (24 * q + 23) (24 * (q + 1) + 7) (24 * (q + 1) + 2) (24 * (q + 1) + 6) (by omega) (by omega) (by omega)
  have h16 := O4_shift' (24 * (q + 1) + 7) (24 * (q + 1) + 15) (24 * (q + 1) + 10) (24 * (q + 1) + 14) (by omega) (by omega) (by omega)
  have o18 := t18
  have o22 := t22
  have o26 := v2
  have o30 := v6
  have o34 := v10
  have o38 := v14
  have f18 := P3_f (24 * q + 18)
  have c18 : (24 * q + 18) % 6 = 0 := by omega
  have f22 := P3_f (24 * q + 22)
  have c22 : (24 * q + 22) % 6 = 4 := by omega
  have f26 := P3_f (24 * (q + 1) + 2)
  have c26 : (24 * (q + 1) + 2) % 6 = 2 := by omega
  have f30 := P3_f (24 * (q + 1) + 6)
  have c30 : (24 * (q + 1) + 6) % 6 = 0 := by omega
  have f34 := P3_f (24 * (q + 1) + 10)
  have c34 : (24 * (q + 1) + 10) % 6 = 4 := by omega
  have f38 := P3_f (24 * (q + 1) + 14)
  have c38 : (24 * (q + 1) + 14) % 6 = 2 := by omega
  simp only [E6, c18, c22, c26, c30, c34, c38] at f18 f22 f26 f30 f34 f38
  norm_num at f18 f22 f26 f30 f34 f38
  zify at ih h0 h8 h16 o18 o22 o26 o30 o34 o38 ⊢
  push_cast at ih h0 h8 h16 o18 o22 o26 o30 o34 o38 ⊢
  linarith

theorem O4_step16 (q : ℕ) (ih : O4 (24 * q + 16) = 76 + 308 * q + 420 * q ^ 2 + 192 * q ^ 3) :
    O4 (24 * (q + 1) + 16) = 76 + 308 * (q + 1) + 420 * (q + 1) ^ 2 + 192 * (q + 1) ^ 3 := by
  obtain ⟨t0, t1, t2, t3, t4, t5, t6, t7, t8, t9, t10, t11, t12, t13, t14, t15, t16, t17, t18, t19, t20, t21, t22, t23⟩ := O3_24 q
  obtain ⟨v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18, v19, v20, v21, v22, v23⟩ := O3_24 (q + 1)
  have h0 := O4_shift' (24 * q + 16) (24 * (q + 1)) (24 * q + 19) (24 * q + 23) (by omega) (by omega) (by omega)
  have h8 := O4_shift' (24 * (q + 1)) (24 * (q + 1) + 8) (24 * (q + 1) + 3) (24 * (q + 1) + 7) (by omega) (by omega) (by omega)
  have h16 := O4_shift' (24 * (q + 1) + 8) (24 * (q + 1) + 16) (24 * (q + 1) + 11) (24 * (q + 1) + 15) (by omega) (by omega) (by omega)
  have o19 := t19
  have o23 := t23
  have o27 := v3
  have o31 := v7
  have o35 := v11
  have o39 := v15
  have f19 := P3_f (24 * q + 19)
  have c19 : (24 * q + 19) % 6 = 1 := by omega
  have f23 := P3_f (24 * q + 23)
  have c23 : (24 * q + 23) % 6 = 5 := by omega
  have f27 := P3_f (24 * (q + 1) + 3)
  have c27 : (24 * (q + 1) + 3) % 6 = 3 := by omega
  have f31 := P3_f (24 * (q + 1) + 7)
  have c31 : (24 * (q + 1) + 7) % 6 = 1 := by omega
  have f35 := P3_f (24 * (q + 1) + 11)
  have c35 : (24 * (q + 1) + 11) % 6 = 5 := by omega
  have f39 := P3_f (24 * (q + 1) + 15)
  have c39 : (24 * (q + 1) + 15) % 6 = 3 := by omega
  simp only [E6, c19, c23, c27, c31, c35, c39] at f19 f23 f27 f31 f35 f39
  norm_num at f19 f23 f27 f31 f35 f39
  zify at ih h0 h8 h16 o19 o23 o27 o31 o35 o39 ⊢
  push_cast at ih h0 h8 h16 o19 o23 o27 o31 o35 o39 ⊢
  linarith

theorem O4_step17 (q : ℕ) (ih : O4 (24 * q + 17) = 85 + 338 * q + 444 * q ^ 2 + 192 * q ^ 3) :
    O4 (24 * (q + 1) + 17) = 85 + 338 * (q + 1) + 444 * (q + 1) ^ 2 + 192 * (q + 1) ^ 3 := by
  obtain ⟨t0, t1, t2, t3, t4, t5, t6, t7, t8, t9, t10, t11, t12, t13, t14, t15, t16, t17, t18, t19, t20, t21, t22, t23⟩ := O3_24 q
  obtain ⟨v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18, v19, v20, v21, v22, v23⟩ := O3_24 (q + 1)
  have h0 := O4_shift' (24 * q + 17) (24 * (q + 1) + 1) (24 * q + 20) (24 * (q + 1)) (by omega) (by omega) (by omega)
  have h8 := O4_shift' (24 * (q + 1) + 1) (24 * (q + 1) + 9) (24 * (q + 1) + 4) (24 * (q + 1) + 8) (by omega) (by omega) (by omega)
  have h16 := O4_shift' (24 * (q + 1) + 9) (24 * (q + 1) + 17) (24 * (q + 1) + 12) (24 * (q + 1) + 16) (by omega) (by omega) (by omega)
  have o20 := t20
  have o24 := v0
  simp only [Nat.add_zero] at o24
  have o28 := v4
  have o32 := v8
  have o36 := v12
  have o40 := v16
  have f20 := P3_f (24 * q + 20)
  have c20 : (24 * q + 20) % 6 = 2 := by omega
  have f24 := P3_f (24 * (q + 1))
  have c24 : (24 * (q + 1)) % 6 = 0 := by omega
  have f28 := P3_f (24 * (q + 1) + 4)
  have c28 : (24 * (q + 1) + 4) % 6 = 4 := by omega
  have f32 := P3_f (24 * (q + 1) + 8)
  have c32 : (24 * (q + 1) + 8) % 6 = 2 := by omega
  have f36 := P3_f (24 * (q + 1) + 12)
  have c36 : (24 * (q + 1) + 12) % 6 = 0 := by omega
  have f40 := P3_f (24 * (q + 1) + 16)
  have c40 : (24 * (q + 1) + 16) % 6 = 4 := by omega
  simp only [E6, c20, c24, c28, c32, c36, c40] at f20 f24 f28 f32 f36 f40
  norm_num at f20 f24 f28 f32 f36 f40
  zify at ih h0 h8 h16 o20 o24 o28 o32 o36 o40 ⊢
  push_cast at ih h0 h8 h16 o20 o24 o28 o32 o36 o40 ⊢
  linarith

theorem O4_step18 (q : ℕ) (ih : O4 (24 * q + 18) = 104 + 382 * q + 468 * q ^ 2 + 192 * q ^ 3) :
    O4 (24 * (q + 1) + 18) = 104 + 382 * (q + 1) + 468 * (q + 1) ^ 2 + 192 * (q + 1) ^ 3 := by
  obtain ⟨t0, t1, t2, t3, t4, t5, t6, t7, t8, t9, t10, t11, t12, t13, t14, t15, t16, t17, t18, t19, t20, t21, t22, t23⟩ := O3_24 q
  obtain ⟨v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18, v19, v20, v21, v22, v23⟩ := O3_24 (q + 1)
  have h0 := O4_shift' (24 * q + 18) (24 * (q + 1) + 2) (24 * q + 21) (24 * (q + 1) + 1) (by omega) (by omega) (by omega)
  have h8 := O4_shift' (24 * (q + 1) + 2) (24 * (q + 1) + 10) (24 * (q + 1) + 5) (24 * (q + 1) + 9) (by omega) (by omega) (by omega)
  have h16 := O4_shift' (24 * (q + 1) + 10) (24 * (q + 1) + 18) (24 * (q + 1) + 13) (24 * (q + 1) + 17) (by omega) (by omega) (by omega)
  have o21 := t21
  have o25 := v1
  have o29 := v5
  have o33 := v9
  have o37 := v13
  have o41 := v17
  have f21 := P3_f (24 * q + 21)
  have c21 : (24 * q + 21) % 6 = 3 := by omega
  have f25 := P3_f (24 * (q + 1) + 1)
  have c25 : (24 * (q + 1) + 1) % 6 = 1 := by omega
  have f29 := P3_f (24 * (q + 1) + 5)
  have c29 : (24 * (q + 1) + 5) % 6 = 5 := by omega
  have f33 := P3_f (24 * (q + 1) + 9)
  have c33 : (24 * (q + 1) + 9) % 6 = 3 := by omega
  have f37 := P3_f (24 * (q + 1) + 13)
  have c37 : (24 * (q + 1) + 13) % 6 = 1 := by omega
  have f41 := P3_f (24 * (q + 1) + 17)
  have c41 : (24 * (q + 1) + 17) % 6 = 5 := by omega
  simp only [E6, c21, c25, c29, c33, c37, c41] at f21 f25 f29 f33 f37 f41
  norm_num at f21 f25 f29 f33 f37 f41
  zify at ih h0 h8 h16 o21 o25 o29 o33 o37 o41 ⊢
  push_cast at ih h0 h8 h16 o21 o25 o29 o33 o37 o41 ⊢
  linarith

theorem O4_step19 (q : ℕ) (ih : O4 (24 * q + 19) = 116 + 416 * q + 492 * q ^ 2 + 192 * q ^ 3) :
    O4 (24 * (q + 1) + 19) = 116 + 416 * (q + 1) + 492 * (q + 1) ^ 2 + 192 * (q + 1) ^ 3 := by
  obtain ⟨t0, t1, t2, t3, t4, t5, t6, t7, t8, t9, t10, t11, t12, t13, t14, t15, t16, t17, t18, t19, t20, t21, t22, t23⟩ := O3_24 q
  obtain ⟨v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18, v19, v20, v21, v22, v23⟩ := O3_24 (q + 1)
  have h0 := O4_shift' (24 * q + 19) (24 * (q + 1) + 3) (24 * q + 22) (24 * (q + 1) + 2) (by omega) (by omega) (by omega)
  have h8 := O4_shift' (24 * (q + 1) + 3) (24 * (q + 1) + 11) (24 * (q + 1) + 6) (24 * (q + 1) + 10) (by omega) (by omega) (by omega)
  have h16 := O4_shift' (24 * (q + 1) + 11) (24 * (q + 1) + 19) (24 * (q + 1) + 14) (24 * (q + 1) + 18) (by omega) (by omega) (by omega)
  have o22 := t22
  have o26 := v2
  have o30 := v6
  have o34 := v10
  have o38 := v14
  have o42 := v18
  have f22 := P3_f (24 * q + 22)
  have c22 : (24 * q + 22) % 6 = 4 := by omega
  have f26 := P3_f (24 * (q + 1) + 2)
  have c26 : (24 * (q + 1) + 2) % 6 = 2 := by omega
  have f30 := P3_f (24 * (q + 1) + 6)
  have c30 : (24 * (q + 1) + 6) % 6 = 0 := by omega
  have f34 := P3_f (24 * (q + 1) + 10)
  have c34 : (24 * (q + 1) + 10) % 6 = 4 := by omega
  have f38 := P3_f (24 * (q + 1) + 14)
  have c38 : (24 * (q + 1) + 14) % 6 = 2 := by omega
  have f42 := P3_f (24 * (q + 1) + 18)
  have c42 : (24 * (q + 1) + 18) % 6 = 0 := by omega
  simp only [E6, c22, c26, c30, c34, c38, c42] at f22 f26 f30 f34 f38 f42
  norm_num at f22 f26 f30 f34 f38 f42
  zify at ih h0 h8 h16 o22 o26 o30 o34 o38 o42 ⊢
  push_cast at ih h0 h8 h16 o22 o26 o30 o34 o38 o42 ⊢
  linarith

theorem O4_step20 (q : ℕ) (ih : O4 (24 * q + 20) = 140 + 464 * q + 516 * q ^ 2 + 192 * q ^ 3) :
    O4 (24 * (q + 1) + 20) = 140 + 464 * (q + 1) + 516 * (q + 1) ^ 2 + 192 * (q + 1) ^ 3 := by
  obtain ⟨t0, t1, t2, t3, t4, t5, t6, t7, t8, t9, t10, t11, t12, t13, t14, t15, t16, t17, t18, t19, t20, t21, t22, t23⟩ := O3_24 q
  obtain ⟨v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18, v19, v20, v21, v22, v23⟩ := O3_24 (q + 1)
  have h0 := O4_shift' (24 * q + 20) (24 * (q + 1) + 4) (24 * q + 23) (24 * (q + 1) + 3) (by omega) (by omega) (by omega)
  have h8 := O4_shift' (24 * (q + 1) + 4) (24 * (q + 1) + 12) (24 * (q + 1) + 7) (24 * (q + 1) + 11) (by omega) (by omega) (by omega)
  have h16 := O4_shift' (24 * (q + 1) + 12) (24 * (q + 1) + 20) (24 * (q + 1) + 15) (24 * (q + 1) + 19) (by omega) (by omega) (by omega)
  have o23 := t23
  have o27 := v3
  have o31 := v7
  have o35 := v11
  have o39 := v15
  have o43 := v19
  have f23 := P3_f (24 * q + 23)
  have c23 : (24 * q + 23) % 6 = 5 := by omega
  have f27 := P3_f (24 * (q + 1) + 3)
  have c27 : (24 * (q + 1) + 3) % 6 = 3 := by omega
  have f31 := P3_f (24 * (q + 1) + 7)
  have c31 : (24 * (q + 1) + 7) % 6 = 1 := by omega
  have f35 := P3_f (24 * (q + 1) + 11)
  have c35 : (24 * (q + 1) + 11) % 6 = 5 := by omega
  have f39 := P3_f (24 * (q + 1) + 15)
  have c39 : (24 * (q + 1) + 15) % 6 = 3 := by omega
  have f43 := P3_f (24 * (q + 1) + 19)
  have c43 : (24 * (q + 1) + 19) % 6 = 1 := by omega
  simp only [E6, c23, c27, c31, c35, c39, c43] at f23 f27 f31 f35 f39 f43
  norm_num at f23 f27 f31 f35 f39 f43
  zify at ih h0 h8 h16 o23 o27 o31 o35 o39 o43 ⊢
  push_cast at ih h0 h8 h16 o23 o27 o31 o35 o39 o43 ⊢
  linarith

theorem O4_step21 (q : ℕ) (ih : O4 (24 * q + 21) = 154 + 502 * q + 540 * q ^ 2 + 192 * q ^ 3) :
    O4 (24 * (q + 1) + 21) = 154 + 502 * (q + 1) + 540 * (q + 1) ^ 2 + 192 * (q + 1) ^ 3 := by
  obtain ⟨t0, t1, t2, t3, t4, t5, t6, t7, t8, t9, t10, t11, t12, t13, t14, t15, t16, t17, t18, t19, t20, t21, t22, t23⟩ := O3_24 q
  obtain ⟨v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18, v19, v20, v21, v22, v23⟩ := O3_24 (q + 1)
  have h0 := O4_shift' (24 * q + 21) (24 * (q + 1) + 5) (24 * (q + 1)) (24 * (q + 1) + 4) (by omega) (by omega) (by omega)
  have h8 := O4_shift' (24 * (q + 1) + 5) (24 * (q + 1) + 13) (24 * (q + 1) + 8) (24 * (q + 1) + 12) (by omega) (by omega) (by omega)
  have h16 := O4_shift' (24 * (q + 1) + 13) (24 * (q + 1) + 21) (24 * (q + 1) + 16) (24 * (q + 1) + 20) (by omega) (by omega) (by omega)
  have o24 := v0
  simp only [Nat.add_zero] at o24
  have o28 := v4
  have o32 := v8
  have o36 := v12
  have o40 := v16
  have o44 := v20
  have f24 := P3_f (24 * (q + 1))
  have c24 : (24 * (q + 1)) % 6 = 0 := by omega
  have f28 := P3_f (24 * (q + 1) + 4)
  have c28 : (24 * (q + 1) + 4) % 6 = 4 := by omega
  have f32 := P3_f (24 * (q + 1) + 8)
  have c32 : (24 * (q + 1) + 8) % 6 = 2 := by omega
  have f36 := P3_f (24 * (q + 1) + 12)
  have c36 : (24 * (q + 1) + 12) % 6 = 0 := by omega
  have f40 := P3_f (24 * (q + 1) + 16)
  have c40 : (24 * (q + 1) + 16) % 6 = 4 := by omega
  have f44 := P3_f (24 * (q + 1) + 20)
  have c44 : (24 * (q + 1) + 20) % 6 = 2 := by omega
  simp only [E6, c24, c28, c32, c36, c40, c44] at f24 f28 f32 f36 f40 f44
  norm_num at f24 f28 f32 f36 f40 f44
  zify at ih h0 h8 h16 o24 o28 o32 o36 o40 o44 ⊢
  push_cast at ih h0 h8 h16 o24 o28 o32 o36 o40 o44 ⊢
  linarith

theorem O4_step22 (q : ℕ) (ih : O4 (24 * q + 22) = 182 + 554 * q + 564 * q ^ 2 + 192 * q ^ 3) :
    O4 (24 * (q + 1) + 22) = 182 + 554 * (q + 1) + 564 * (q + 1) ^ 2 + 192 * (q + 1) ^ 3 := by
  obtain ⟨t0, t1, t2, t3, t4, t5, t6, t7, t8, t9, t10, t11, t12, t13, t14, t15, t16, t17, t18, t19, t20, t21, t22, t23⟩ := O3_24 q
  obtain ⟨v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18, v19, v20, v21, v22, v23⟩ := O3_24 (q + 1)
  have h0 := O4_shift' (24 * q + 22) (24 * (q + 1) + 6) (24 * (q + 1) + 1) (24 * (q + 1) + 5) (by omega) (by omega) (by omega)
  have h8 := O4_shift' (24 * (q + 1) + 6) (24 * (q + 1) + 14) (24 * (q + 1) + 9) (24 * (q + 1) + 13) (by omega) (by omega) (by omega)
  have h16 := O4_shift' (24 * (q + 1) + 14) (24 * (q + 1) + 22) (24 * (q + 1) + 17) (24 * (q + 1) + 21) (by omega) (by omega) (by omega)
  have o25 := v1
  have o29 := v5
  have o33 := v9
  have o37 := v13
  have o41 := v17
  have o45 := v21
  have f25 := P3_f (24 * (q + 1) + 1)
  have c25 : (24 * (q + 1) + 1) % 6 = 1 := by omega
  have f29 := P3_f (24 * (q + 1) + 5)
  have c29 : (24 * (q + 1) + 5) % 6 = 5 := by omega
  have f33 := P3_f (24 * (q + 1) + 9)
  have c33 : (24 * (q + 1) + 9) % 6 = 3 := by omega
  have f37 := P3_f (24 * (q + 1) + 13)
  have c37 : (24 * (q + 1) + 13) % 6 = 1 := by omega
  have f41 := P3_f (24 * (q + 1) + 17)
  have c41 : (24 * (q + 1) + 17) % 6 = 5 := by omega
  have f45 := P3_f (24 * (q + 1) + 21)
  have c45 : (24 * (q + 1) + 21) % 6 = 3 := by omega
  simp only [E6, c25, c29, c33, c37, c41, c45] at f25 f29 f33 f37 f41 f45
  norm_num at f25 f29 f33 f37 f41 f45
  zify at ih h0 h8 h16 o25 o29 o33 o37 o41 o45 ⊢
  push_cast at ih h0 h8 h16 o25 o29 o33 o37 o41 o45 ⊢
  linarith

theorem O4_step23 (q : ℕ) (ih : O4 (24 * q + 23) = 200 + 596 * q + 588 * q ^ 2 + 192 * q ^ 3) :
    O4 (24 * (q + 1) + 23) = 200 + 596 * (q + 1) + 588 * (q + 1) ^ 2 + 192 * (q + 1) ^ 3 := by
  obtain ⟨t0, t1, t2, t3, t4, t5, t6, t7, t8, t9, t10, t11, t12, t13, t14, t15, t16, t17, t18, t19, t20, t21, t22, t23⟩ := O3_24 q
  obtain ⟨v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18, v19, v20, v21, v22, v23⟩ := O3_24 (q + 1)
  have h0 := O4_shift' (24 * q + 23) (24 * (q + 1) + 7) (24 * (q + 1) + 2) (24 * (q + 1) + 6) (by omega) (by omega) (by omega)
  have h8 := O4_shift' (24 * (q + 1) + 7) (24 * (q + 1) + 15) (24 * (q + 1) + 10) (24 * (q + 1) + 14) (by omega) (by omega) (by omega)
  have h16 := O4_shift' (24 * (q + 1) + 15) (24 * (q + 1) + 23) (24 * (q + 1) + 18) (24 * (q + 1) + 22) (by omega) (by omega) (by omega)
  have o26 := v2
  have o30 := v6
  have o34 := v10
  have o38 := v14
  have o42 := v18
  have o46 := v22
  have f26 := P3_f (24 * (q + 1) + 2)
  have c26 : (24 * (q + 1) + 2) % 6 = 2 := by omega
  have f30 := P3_f (24 * (q + 1) + 6)
  have c30 : (24 * (q + 1) + 6) % 6 = 0 := by omega
  have f34 := P3_f (24 * (q + 1) + 10)
  have c34 : (24 * (q + 1) + 10) % 6 = 4 := by omega
  have f38 := P3_f (24 * (q + 1) + 14)
  have c38 : (24 * (q + 1) + 14) % 6 = 2 := by omega
  have f42 := P3_f (24 * (q + 1) + 18)
  have c42 : (24 * (q + 1) + 18) % 6 = 0 := by omega
  have f46 := P3_f (24 * (q + 1) + 22)
  have c46 : (24 * (q + 1) + 22) % 6 = 4 := by omega
  simp only [E6, c26, c30, c34, c38, c42, c46] at f26 f30 f34 f38 f42 f46
  norm_num at f26 f30 f34 f38 f42 f46
  zify at ih h0 h8 h16 o26 o30 o34 o38 o42 o46 ⊢
  push_cast at ih h0 h8 h16 o26 o30 o34 o38 o42 o46 ⊢
  linarith

theorem O4_cf (q : ℕ) :
    O4 (24 * q + 0) = 0 + 4 * q + 36 * q ^ 2 + 192 * q ^ 3 ∧
    O4 (24 * q + 1) = 0 + 2 * q + 60 * q ^ 2 + 192 * q ^ 3 ∧
    O4 (24 * q + 2) = 0 + 14 * q + 84 * q ^ 2 + 192 * q ^ 3 ∧
    O4 (24 * q + 3) = 0 + 16 * q + 108 * q ^ 2 + 192 * q ^ 3 ∧
    O4 (24 * q + 4) = 4 + 32 * q + 132 * q ^ 2 + 192 * q ^ 3 ∧
    O4 (24 * q + 5) = 3 + 38 * q + 156 * q ^ 2 + 192 * q ^ 3 ∧
    O4 (24 * q + 6) = 6 + 58 * q + 180 * q ^ 2 + 192 * q ^ 3 ∧
    O4 (24 * q + 7) = 7 + 68 * q + 204 * q ^ 2 + 192 * q ^ 3 ∧
    O4 (24 * q + 8) = 12 + 92 * q + 228 * q ^ 2 + 192 * q ^ 3 ∧
    O4 (24 * q + 9) = 14 + 106 * q + 252 * q ^ 2 + 192 * q ^ 3 ∧
    O4 (24 * q + 10) = 22 + 134 * q + 276 * q ^ 2 + 192 * q ^ 3 ∧
    O4 (24 * q + 11) = 25 + 152 * q + 300 * q ^ 2 + 192 * q ^ 3 ∧
    O4 (24 * q + 12) = 36 + 184 * q + 324 * q ^ 2 + 192 * q ^ 3 ∧
    O4 (24 * q + 13) = 40 + 206 * q + 348 * q ^ 2 + 192 * q ^ 3 ∧
    O4 (24 * q + 14) = 52 + 242 * q + 372 * q ^ 2 + 192 * q ^ 3 ∧
    O4 (24 * q + 15) = 59 + 268 * q + 396 * q ^ 2 + 192 * q ^ 3 ∧
    O4 (24 * q + 16) = 76 + 308 * q + 420 * q ^ 2 + 192 * q ^ 3 ∧
    O4 (24 * q + 17) = 85 + 338 * q + 444 * q ^ 2 + 192 * q ^ 3 ∧
    O4 (24 * q + 18) = 104 + 382 * q + 468 * q ^ 2 + 192 * q ^ 3 ∧
    O4 (24 * q + 19) = 116 + 416 * q + 492 * q ^ 2 + 192 * q ^ 3 ∧
    O4 (24 * q + 20) = 140 + 464 * q + 516 * q ^ 2 + 192 * q ^ 3 ∧
    O4 (24 * q + 21) = 154 + 502 * q + 540 * q ^ 2 + 192 * q ^ 3 ∧
    O4 (24 * q + 22) = 182 + 554 * q + 564 * q ^ 2 + 192 * q ^ 3 ∧
    O4 (24 * q + 23) = 200 + 596 * q + 588 * q ^ 2 + 192 * q ^ 3 := by
  induction q with
  | zero => refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> decide +kernel
  | succ q ih =>
    obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19, h20, h21, h22, h23⟩ := ih
    exact ⟨O4_step0 q h0, O4_step1 q h1, O4_step2 q h2, O4_step3 q h3, O4_step4 q h4, O4_step5 q h5, O4_step6 q h6, O4_step7 q h7, O4_step8 q h8, O4_step9 q h9, O4_step10 q h10, O4_step11 q h11, O4_step12 q h12, O4_step13 q h13, O4_step14 q h14, O4_step15 q h15, O4_step16 q h16, O4_step17 q h17, O4_step18 q h18, O4_step19 q h19, O4_step20 q h20, O4_step21 q h21, O4_step22 q h22, O4_step23 q h23⟩

open OMA.S_oeis_a309518 in
theorem a518_eq (n : ℕ) : a n + O4 n = 4 * S4 n := by
  unfold a O4 W
  rw [← Finset.sum_add_distrib]
  have h1 : ∀ k ∈ Icc 1 (n / 4),
      (∑ j ∈ Icc k ((n - k) / 3), ∑ i ∈ Icc j ((n - j - k) / 2),
        ((i - 1) % 2 + (j - 1) % 2 + (k - 1) % 2 + (n - i - j - k - 1) % 2))
      + (∑ j ∈ Icc k ((n - k) / 3), ∑ i ∈ Icc j ((n - j - k) / 2),
        (i % 2 + j % 2 + k % 2 + (n - i - j - k) % 2)) = 4 * P3 (n + 3 - 4 * k) := by
    intro k hk
    rw [Finset.mem_Icc] at hk
    rw [← T_eq n k (by omega), Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun j hj => ?_)
    rw [Finset.mem_Icc] at hj
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun i hi => ?_)
    rw [Finset.mem_Icc] at hi
    have t : ∀ x : ℕ, 1 ≤ x → (x - 1) % 2 + x % 2 = 1 := fun x hx => by omega
    have hl : 1 ≤ n - i - j - k := by omega
    have t1 := t i (by omega)
    have t2 := t j (by omega)
    have t3 := t k (by omega)
    have t4 := t (n - i - j - k) hl
    linarith
  rw [Finset.sum_congr rfl h1, ← Finset.mul_sum]
  congr 1
  rw [sum_Icc_range]
  unfold S4
  rw [show n / 4 + 1 - 1 = n / 4 by omega]
  refine Finset.sum_congr rfl (fun t ht => ?_)
  rw [Finset.mem_range] at ht
  congr 1
  omega

open OMA.S_oeis_a309518 in
theorem A_f0 (q : ℕ) : (a (24 * q + 0) : ℤ) = (0 : ℤ) + (-4 : ℤ) * ((q : ℕ) : ℤ) ^ 1 + (12 : ℤ) * ((q : ℕ) : ℤ) ^ 2 + (192 : ℤ) * ((q : ℕ) : ℤ) ^ 3 := by
  have e := a518_eq (24 * q + 0)
  obtain ⟨o0, o1, o2, o3, o4, o5, o6, o7, o8, o9, o10, o11, o12, o13, o14, o15, o16, o17, o18, o19, o20, o21, o22, o23⟩ := O4_cf q
  obtain ⟨a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11⟩ := S4_cf (2 * q + 0)
  have s : S4 (24 * q + 0) = 0 + 0 * q + 12 * q ^ 2 + 96 * q ^ 3 := by
    rw [show 24 * q + 0 = 12 * (2 * q + 0) + 0 by ring, a0]; ring
  zify at e o0 s
  push_cast at e o0 s
  linarith

open OMA.S_oeis_a309518 in
theorem A_f1 (q : ℕ) : (a (24 * q + 1) : ℤ) = (0 : ℤ) + (-2 : ℤ) * ((q : ℕ) : ℤ) ^ 1 + (36 : ℤ) * ((q : ℕ) : ℤ) ^ 2 + (192 : ℤ) * ((q : ℕ) : ℤ) ^ 3 := by
  have e := a518_eq (24 * q + 1)
  obtain ⟨o0, o1, o2, o3, o4, o5, o6, o7, o8, o9, o10, o11, o12, o13, o14, o15, o16, o17, o18, o19, o20, o21, o22, o23⟩ := O4_cf q
  obtain ⟨a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11⟩ := S4_cf (2 * q + 0)
  have s : S4 (24 * q + 1) = 0 + 0 * q + 24 * q ^ 2 + 96 * q ^ 3 := by
    rw [show 24 * q + 1 = 12 * (2 * q + 0) + 1 by ring, a1]; ring
  zify at e o1 s
  push_cast at e o1 s
  linarith

open OMA.S_oeis_a309518 in
theorem A_f2 (q : ℕ) : (a (24 * q + 2) : ℤ) = (0 : ℤ) + (2 : ℤ) * ((q : ℕ) : ℤ) ^ 1 + (60 : ℤ) * ((q : ℕ) : ℤ) ^ 2 + (192 : ℤ) * ((q : ℕ) : ℤ) ^ 3 := by
  have e := a518_eq (24 * q + 2)
  obtain ⟨o0, o1, o2, o3, o4, o5, o6, o7, o8, o9, o10, o11, o12, o13, o14, o15, o16, o17, o18, o19, o20, o21, o22, o23⟩ := O4_cf q
  obtain ⟨a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11⟩ := S4_cf (2 * q + 0)
  have s : S4 (24 * q + 2) = 0 + 4 * q + 36 * q ^ 2 + 96 * q ^ 3 := by
    rw [show 24 * q + 2 = 12 * (2 * q + 0) + 2 by ring, a2]; ring
  zify at e o2 s
  push_cast at e o2 s
  linarith

open OMA.S_oeis_a309518 in
theorem A_f3 (q : ℕ) : (a (24 * q + 3) : ℤ) = (0 : ℤ) + (8 : ℤ) * ((q : ℕ) : ℤ) ^ 1 + (84 : ℤ) * ((q : ℕ) : ℤ) ^ 2 + (192 : ℤ) * ((q : ℕ) : ℤ) ^ 3 := by
  have e := a518_eq (24 * q + 3)
  obtain ⟨o0, o1, o2, o3, o4, o5, o6, o7, o8, o9, o10, o11, o12, o13, o14, o15, o16, o17, o18, o19, o20, o21, o22, o23⟩ := O4_cf q
  obtain ⟨a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11⟩ := S4_cf (2 * q + 0)
  have s : S4 (24 * q + 3) = 0 + 6 * q + 48 * q ^ 2 + 96 * q ^ 3 := by
    rw [show 24 * q + 3 = 12 * (2 * q + 0) + 3 by ring, a3]; ring
  zify at e o3 s
  push_cast at e o3 s
  linarith

open OMA.S_oeis_a309518 in
theorem A_f4 (q : ℕ) : (a (24 * q + 4) : ℤ) = (0 : ℤ) + (16 : ℤ) * ((q : ℕ) : ℤ) ^ 1 + (108 : ℤ) * ((q : ℕ) : ℤ) ^ 2 + (192 : ℤ) * ((q : ℕ) : ℤ) ^ 3 := by
  have e := a518_eq (24 * q + 4)
  obtain ⟨o0, o1, o2, o3, o4, o5, o6, o7, o8, o9, o10, o11, o12, o13, o14, o15, o16, o17, o18, o19, o20, o21, o22, o23⟩ := O4_cf q
  obtain ⟨a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11⟩ := S4_cf (2 * q + 0)
  have s : S4 (24 * q + 4) = 1 + 12 * q + 60 * q ^ 2 + 96 * q ^ 3 := by
    rw [show 24 * q + 4 = 12 * (2 * q + 0) + 4 by ring, a4]; ring
  zify at e o4 s
  push_cast at e o4 s
  linarith

open OMA.S_oeis_a309518 in
theorem A_f5 (q : ℕ) : (a (24 * q + 5) : ℤ) = (1 : ℤ) + (26 : ℤ) * ((q : ℕ) : ℤ) ^ 1 + (132 : ℤ) * ((q : ℕ) : ℤ) ^ 2 + (192 : ℤ) * ((q : ℕ) : ℤ) ^ 3 := by
  have e := a518_eq (24 * q + 5)
  obtain ⟨o0, o1, o2, o3, o4, o5, o6, o7, o8, o9, o10, o11, o12, o13, o14, o15, o16, o17, o18, o19, o20, o21, o22, o23⟩ := O4_cf q
  obtain ⟨a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11⟩ := S4_cf (2 * q + 0)
  have s : S4 (24 * q + 5) = 1 + 16 * q + 72 * q ^ 2 + 96 * q ^ 3 := by
    rw [show 24 * q + 5 = 12 * (2 * q + 0) + 5 by ring, a5]; ring
  zify at e o5 s
  push_cast at e o5 s
  linarith

open OMA.S_oeis_a309518 in
theorem A_f6 (q : ℕ) : (a (24 * q + 6) : ℤ) = (2 : ℤ) + (38 : ℤ) * ((q : ℕ) : ℤ) ^ 1 + (156 : ℤ) * ((q : ℕ) : ℤ) ^ 2 + (192 : ℤ) * ((q : ℕ) : ℤ) ^ 3 := by
  have e := a518_eq (24 * q + 6)
  obtain ⟨o0, o1, o2, o3, o4, o5, o6, o7, o8, o9, o10, o11, o12, o13, o14, o15, o16, o17, o18, o19, o20, o21, o22, o23⟩ := O4_cf q
  obtain ⟨a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11⟩ := S4_cf (2 * q + 0)
  have s : S4 (24 * q + 6) = 2 + 24 * q + 84 * q ^ 2 + 96 * q ^ 3 := by
    rw [show 24 * q + 6 = 12 * (2 * q + 0) + 6 by ring, a6]; ring
  zify at e o6 s
  push_cast at e o6 s
  linarith

open OMA.S_oeis_a309518 in
theorem A_f7 (q : ℕ) : (a (24 * q + 7) : ℤ) = (5 : ℤ) + (52 : ℤ) * ((q : ℕ) : ℤ) ^ 1 + (180 : ℤ) * ((q : ℕ) : ℤ) ^ 2 + (192 : ℤ) * ((q : ℕ) : ℤ) ^ 3 := by
  have e := a518_eq (24 * q + 7)
  obtain ⟨o0, o1, o2, o3, o4, o5, o6, o7, o8, o9, o10, o11, o12, o13, o14, o15, o16, o17, o18, o19, o20, o21, o22, o23⟩ := O4_cf q
  obtain ⟨a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11⟩ := S4_cf (2 * q + 0)
  have s : S4 (24 * q + 7) = 3 + 30 * q + 96 * q ^ 2 + 96 * q ^ 3 := by
    rw [show 24 * q + 7 = 12 * (2 * q + 0) + 7 by ring, a7]; ring
  zify at e o7 s
  push_cast at e o7 s
  linarith

open OMA.S_oeis_a309518 in
theorem A_f8 (q : ℕ) : (a (24 * q + 8) : ℤ) = (8 : ℤ) + (68 : ℤ) * ((q : ℕ) : ℤ) ^ 1 + (204 : ℤ) * ((q : ℕ) : ℤ) ^ 2 + (192 : ℤ) * ((q : ℕ) : ℤ) ^ 3 := by
  have e := a518_eq (24 * q + 8)
  obtain ⟨o0, o1, o2, o3, o4, o5, o6, o7, o8, o9, o10, o11, o12, o13, o14, o15, o16, o17, o18, o19, o20, o21, o22, o23⟩ := O4_cf q
  obtain ⟨a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11⟩ := S4_cf (2 * q + 0)
  have s : S4 (24 * q + 8) = 5 + 40 * q + 108 * q ^ 2 + 96 * q ^ 3 := by
    rw [show 24 * q + 8 = 12 * (2 * q + 0) + 8 by ring, a8]; ring
  zify at e o8 s
  push_cast at e o8 s
  linarith

open OMA.S_oeis_a309518 in
theorem A_f9 (q : ℕ) : (a (24 * q + 9) : ℤ) = (10 : ℤ) + (86 : ℤ) * ((q : ℕ) : ℤ) ^ 1 + (228 : ℤ) * ((q : ℕ) : ℤ) ^ 2 + (192 : ℤ) * ((q : ℕ) : ℤ) ^ 3 := by
  have e := a518_eq (24 * q + 9)
  obtain ⟨o0, o1, o2, o3, o4, o5, o6, o7, o8, o9, o10, o11, o12, o13, o14, o15, o16, o17, o18, o19, o20, o21, o22, o23⟩ := O4_cf q
  obtain ⟨a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11⟩ := S4_cf (2 * q + 0)
  have s : S4 (24 * q + 9) = 6 + 48 * q + 120 * q ^ 2 + 96 * q ^ 3 := by
    rw [show 24 * q + 9 = 12 * (2 * q + 0) + 9 by ring, a9]; ring
  zify at e o9 s
  push_cast at e o9 s
  linarith

open OMA.S_oeis_a309518 in
theorem A_f10 (q : ℕ) : (a (24 * q + 10) : ℤ) = (14 : ℤ) + (106 : ℤ) * ((q : ℕ) : ℤ) ^ 1 + (252 : ℤ) * ((q : ℕ) : ℤ) ^ 2 + (192 : ℤ) * ((q : ℕ) : ℤ) ^ 3 := by
  have e := a518_eq (24 * q + 10)
  obtain ⟨o0, o1, o2, o3, o4, o5, o6, o7, o8, o9, o10, o11, o12, o13, o14, o15, o16, o17, o18, o19, o20, o21, o22, o23⟩ := O4_cf q
  obtain ⟨a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11⟩ := S4_cf (2 * q + 0)
  have s : S4 (24 * q + 10) = 9 + 60 * q + 132 * q ^ 2 + 96 * q ^ 3 := by
    rw [show 24 * q + 10 = 12 * (2 * q + 0) + 10 by ring, a10]; ring
  zify at e o10 s
  push_cast at e o10 s
  linarith

open OMA.S_oeis_a309518 in
theorem A_f11 (q : ℕ) : (a (24 * q + 11) : ℤ) = (19 : ℤ) + (128 : ℤ) * ((q : ℕ) : ℤ) ^ 1 + (276 : ℤ) * ((q : ℕ) : ℤ) ^ 2 + (192 : ℤ) * ((q : ℕ) : ℤ) ^ 3 := by
  have e := a518_eq (24 * q + 11)
  obtain ⟨o0, o1, o2, o3, o4, o5, o6, o7, o8, o9, o10, o11, o12, o13, o14, o15, o16, o17, o18, o19, o20, o21, o22, o23⟩ := O4_cf q
  obtain ⟨a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11⟩ := S4_cf (2 * q + 0)
  have s : S4 (24 * q + 11) = 11 + 70 * q + 144 * q ^ 2 + 96 * q ^ 3 := by
    rw [show 24 * q + 11 = 12 * (2 * q + 0) + 11 by ring, a11]; ring
  zify at e o11 s
  push_cast at e o11 s
  linarith

open OMA.S_oeis_a309518 in
theorem A_f12 (q : ℕ) : (a (24 * q + 12) : ℤ) = (24 : ℤ) + (152 : ℤ) * ((q : ℕ) : ℤ) ^ 1 + (300 : ℤ) * ((q : ℕ) : ℤ) ^ 2 + (192 : ℤ) * ((q : ℕ) : ℤ) ^ 3 := by
  have e := a518_eq (24 * q + 12)
  obtain ⟨o0, o1, o2, o3, o4, o5, o6, o7, o8, o9, o10, o11, o12, o13, o14, o15, o16, o17, o18, o19, o20, o21, o22, o23⟩ := O4_cf q
  obtain ⟨b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11⟩ := S4_cf (2 * q + 1)
  have s : S4 (24 * q + 12) = 15 + 84 * q + 156 * q ^ 2 + 96 * q ^ 3 := by
    rw [show 24 * q + 12 = 12 * (2 * q + 1) + 0 by ring, b0]; ring
  zify at e o12 s
  push_cast at e o12 s
  linarith

open OMA.S_oeis_a309518 in
theorem A_f13 (q : ℕ) : (a (24 * q + 13) : ℤ) = (32 : ℤ) + (178 : ℤ) * ((q : ℕ) : ℤ) ^ 1 + (324 : ℤ) * ((q : ℕ) : ℤ) ^ 2 + (192 : ℤ) * ((q : ℕ) : ℤ) ^ 3 := by
  have e := a518_eq (24 * q + 13)
  obtain ⟨o0, o1, o2, o3, o4, o5, o6, o7, o8, o9, o10, o11, o12, o13, o14, o15, o16, o17, o18, o19, o20, o21, o22, o23⟩ := O4_cf q
  obtain ⟨b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11⟩ := S4_cf (2 * q + 1)
  have s : S4 (24 * q + 13) = 18 + 96 * q + 168 * q ^ 2 + 96 * q ^ 3 := by
    rw [show 24 * q + 13 = 12 * (2 * q + 1) + 1 by ring, b1]; ring
  zify at e o13 s
  push_cast at e o13 s
  linarith

open OMA.S_oeis_a309518 in
theorem A_f14 (q : ℕ) : (a (24 * q + 14) : ℤ) = (40 : ℤ) + (206 : ℤ) * ((q : ℕ) : ℤ) ^ 1 + (348 : ℤ) * ((q : ℕ) : ℤ) ^ 2 + (192 : ℤ) * ((q : ℕ) : ℤ) ^ 3 := by
  have e := a518_eq (24 * q + 14)
  obtain ⟨o0, o1, o2, o3, o4, o5, o6, o7, o8, o9, o10, o11, o12, o13, o14, o15, o16, o17, o18, o19, o20, o21, o22, o23⟩ := O4_cf q
  obtain ⟨b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11⟩ := S4_cf (2 * q + 1)
  have s : S4 (24 * q + 14) = 23 + 112 * q + 180 * q ^ 2 + 96 * q ^ 3 := by
    rw [show 24 * q + 14 = 12 * (2 * q + 1) + 2 by ring, b2]; ring
  zify at e o14 s
  push_cast at e o14 s
  linarith

open OMA.S_oeis_a309518 in
theorem A_f15 (q : ℕ) : (a (24 * q + 15) : ℤ) = (49 : ℤ) + (236 : ℤ) * ((q : ℕ) : ℤ) ^ 1 + (372 : ℤ) * ((q : ℕ) : ℤ) ^ 2 + (192 : ℤ) * ((q : ℕ) : ℤ) ^ 3 := by
  have e := a518_eq (24 * q + 15)
  obtain ⟨o0, o1, o2, o3, o4, o5, o6, o7, o8, o9, o10, o11, o12, o13, o14, o15, o16, o17, o18, o19, o20, o21, o22, o23⟩ := O4_cf q
  obtain ⟨b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11⟩ := S4_cf (2 * q + 1)
  have s : S4 (24 * q + 15) = 27 + 126 * q + 192 * q ^ 2 + 96 * q ^ 3 := by
    rw [show 24 * q + 15 = 12 * (2 * q + 1) + 3 by ring, b3]; ring
  zify at e o15 s
  push_cast at e o15 s
  linarith

open OMA.S_oeis_a309518 in
theorem A_f16 (q : ℕ) : (a (24 * q + 16) : ℤ) = (60 : ℤ) + (268 : ℤ) * ((q : ℕ) : ℤ) ^ 1 + (396 : ℤ) * ((q : ℕ) : ℤ) ^ 2 + (192 : ℤ) * ((q : ℕ) : ℤ) ^ 3 := by
  have e := a518_eq (24 * q + 16)
  obtain ⟨o0, o1, o2, o3, o4, o5, o6, o7, o8, o9, o10, o11, o12, o13, o14, o15, o16, o17, o18, o19, o20, o21, o22, o23⟩ := O4_cf q
  obtain ⟨b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11⟩ := S4_cf (2 * q + 1)
  have s : S4 (24 * q + 16) = 34 + 144 * q + 204 * q ^ 2 + 96 * q ^ 3 := by
    rw [show 24 * q + 16 = 12 * (2 * q + 1) + 4 by ring, b4]; ring
  zify at e o16 s
  push_cast at e o16 s
  linarith

open OMA.S_oeis_a309518 in
theorem A_f17 (q : ℕ) : (a (24 * q + 17) : ℤ) = (71 : ℤ) + (302 : ℤ) * ((q : ℕ) : ℤ) ^ 1 + (420 : ℤ) * ((q : ℕ) : ℤ) ^ 2 + (192 : ℤ) * ((q : ℕ) : ℤ) ^ 3 := by
  have e := a518_eq (24 * q + 17)
  obtain ⟨o0, o1, o2, o3, o4, o5, o6, o7, o8, o9, o10, o11, o12, o13, o14, o15, o16, o17, o18, o19, o20, o21, o22, o23⟩ := O4_cf q
  obtain ⟨b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11⟩ := S4_cf (2 * q + 1)
  have s : S4 (24 * q + 17) = 39 + 160 * q + 216 * q ^ 2 + 96 * q ^ 3 := by
    rw [show 24 * q + 17 = 12 * (2 * q + 1) + 5 by ring, b5]; ring
  zify at e o17 s
  push_cast at e o17 s
  linarith

open OMA.S_oeis_a309518 in
theorem A_f18 (q : ℕ) : (a (24 * q + 18) : ℤ) = (84 : ℤ) + (338 : ℤ) * ((q : ℕ) : ℤ) ^ 1 + (444 : ℤ) * ((q : ℕ) : ℤ) ^ 2 + (192 : ℤ) * ((q : ℕ) : ℤ) ^ 3 := by
  have e := a518_eq (24 * q + 18)
  obtain ⟨o0, o1, o2, o3, o4, o5, o6, o7, o8, o9, o10, o11, o12, o13, o14, o15, o16, o17, o18, o19, o20, o21, o22, o23⟩ := O4_cf q
  obtain ⟨b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11⟩ := S4_cf (2 * q + 1)
  have s : S4 (24 * q + 18) = 47 + 180 * q + 228 * q ^ 2 + 96 * q ^ 3 := by
    rw [show 24 * q + 18 = 12 * (2 * q + 1) + 6 by ring, b6]; ring
  zify at e o18 s
  push_cast at e o18 s
  linarith

open OMA.S_oeis_a309518 in
theorem A_f19 (q : ℕ) : (a (24 * q + 19) : ℤ) = (100 : ℤ) + (376 : ℤ) * ((q : ℕ) : ℤ) ^ 1 + (468 : ℤ) * ((q : ℕ) : ℤ) ^ 2 + (192 : ℤ) * ((q : ℕ) : ℤ) ^ 3 := by
  have e := a518_eq (24 * q + 19)
  obtain ⟨o0, o1, o2, o3, o4, o5, o6, o7, o8, o9, o10, o11, o12, o13, o14, o15, o16, o17, o18, o19, o20, o21, o22, o23⟩ := O4_cf q
  obtain ⟨b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11⟩ := S4_cf (2 * q + 1)
  have s : S4 (24 * q + 19) = 54 + 198 * q + 240 * q ^ 2 + 96 * q ^ 3 := by
    rw [show 24 * q + 19 = 12 * (2 * q + 1) + 7 by ring, b7]; ring
  zify at e o19 s
  push_cast at e o19 s
  linarith

open OMA.S_oeis_a309518 in
theorem A_f20 (q : ℕ) : (a (24 * q + 20) : ℤ) = (116 : ℤ) + (416 : ℤ) * ((q : ℕ) : ℤ) ^ 1 + (492 : ℤ) * ((q : ℕ) : ℤ) ^ 2 + (192 : ℤ) * ((q : ℕ) : ℤ) ^ 3 := by
  have e := a518_eq (24 * q + 20)
  obtain ⟨o0, o1, o2, o3, o4, o5, o6, o7, o8, o9, o10, o11, o12, o13, o14, o15, o16, o17, o18, o19, o20, o21, o22, o23⟩ := O4_cf q
  obtain ⟨b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11⟩ := S4_cf (2 * q + 1)
  have s : S4 (24 * q + 20) = 64 + 220 * q + 252 * q ^ 2 + 96 * q ^ 3 := by
    rw [show 24 * q + 20 = 12 * (2 * q + 1) + 8 by ring, b8]; ring
  zify at e o20 s
  push_cast at e o20 s
  linarith

open OMA.S_oeis_a309518 in
theorem A_f21 (q : ℕ) : (a (24 * q + 21) : ℤ) = (134 : ℤ) + (458 : ℤ) * ((q : ℕ) : ℤ) ^ 1 + (516 : ℤ) * ((q : ℕ) : ℤ) ^ 2 + (192 : ℤ) * ((q : ℕ) : ℤ) ^ 3 := by
  have e := a518_eq (24 * q + 21)
  obtain ⟨o0, o1, o2, o3, o4, o5, o6, o7, o8, o9, o10, o11, o12, o13, o14, o15, o16, o17, o18, o19, o20, o21, o22, o23⟩ := O4_cf q
  obtain ⟨b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11⟩ := S4_cf (2 * q + 1)
  have s : S4 (24 * q + 21) = 72 + 240 * q + 264 * q ^ 2 + 96 * q ^ 3 := by
    rw [show 24 * q + 21 = 12 * (2 * q + 1) + 9 by ring, b9]; ring
  zify at e o21 s
  push_cast at e o21 s
  linarith

open OMA.S_oeis_a309518 in
theorem A_f22 (q : ℕ) : (a (24 * q + 22) : ℤ) = (154 : ℤ) + (502 : ℤ) * ((q : ℕ) : ℤ) ^ 1 + (540 : ℤ) * ((q : ℕ) : ℤ) ^ 2 + (192 : ℤ) * ((q : ℕ) : ℤ) ^ 3 := by
  have e := a518_eq (24 * q + 22)
  obtain ⟨o0, o1, o2, o3, o4, o5, o6, o7, o8, o9, o10, o11, o12, o13, o14, o15, o16, o17, o18, o19, o20, o21, o22, o23⟩ := O4_cf q
  obtain ⟨b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11⟩ := S4_cf (2 * q + 1)
  have s : S4 (24 * q + 22) = 84 + 264 * q + 276 * q ^ 2 + 96 * q ^ 3 := by
    rw [show 24 * q + 22 = 12 * (2 * q + 1) + 10 by ring, b10]; ring
  zify at e o22 s
  push_cast at e o22 s
  linarith

open OMA.S_oeis_a309518 in
theorem A_f23 (q : ℕ) : (a (24 * q + 23) : ℤ) = (176 : ℤ) + (548 : ℤ) * ((q : ℕ) : ℤ) ^ 1 + (564 : ℤ) * ((q : ℕ) : ℤ) ^ 2 + (192 : ℤ) * ((q : ℕ) : ℤ) ^ 3 := by
  have e := a518_eq (24 * q + 23)
  obtain ⟨o0, o1, o2, o3, o4, o5, o6, o7, o8, o9, o10, o11, o12, o13, o14, o15, o16, o17, o18, o19, o20, o21, o22, o23⟩ := O4_cf q
  obtain ⟨b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11⟩ := S4_cf (2 * q + 1)
  have s : S4 (24 * q + 23) = 94 + 286 * q + 288 * q ^ 2 + 96 * q ^ 3 := by
    rw [show 24 * q + 23 = 12 * (2 * q + 1) + 11 by ring, b11]; ring
  zify at e o23 s
  push_cast at e o23 s
  linarith

open OMA.S_oeis_a309518 in
theorem A_cf (q : ℕ) :
    (a (24 * q + 0) : ℤ) = (0 : ℤ) + (-4 : ℤ) * ((q : ℕ) : ℤ) ^ 1 + (12 : ℤ) * ((q : ℕ) : ℤ) ^ 2 + (192 : ℤ) * ((q : ℕ) : ℤ) ^ 3 ∧
    (a (24 * q + 1) : ℤ) = (0 : ℤ) + (-2 : ℤ) * ((q : ℕ) : ℤ) ^ 1 + (36 : ℤ) * ((q : ℕ) : ℤ) ^ 2 + (192 : ℤ) * ((q : ℕ) : ℤ) ^ 3 ∧
    (a (24 * q + 2) : ℤ) = (0 : ℤ) + (2 : ℤ) * ((q : ℕ) : ℤ) ^ 1 + (60 : ℤ) * ((q : ℕ) : ℤ) ^ 2 + (192 : ℤ) * ((q : ℕ) : ℤ) ^ 3 ∧
    (a (24 * q + 3) : ℤ) = (0 : ℤ) + (8 : ℤ) * ((q : ℕ) : ℤ) ^ 1 + (84 : ℤ) * ((q : ℕ) : ℤ) ^ 2 + (192 : ℤ) * ((q : ℕ) : ℤ) ^ 3 ∧
    (a (24 * q + 4) : ℤ) = (0 : ℤ) + (16 : ℤ) * ((q : ℕ) : ℤ) ^ 1 + (108 : ℤ) * ((q : ℕ) : ℤ) ^ 2 + (192 : ℤ) * ((q : ℕ) : ℤ) ^ 3 ∧
    (a (24 * q + 5) : ℤ) = (1 : ℤ) + (26 : ℤ) * ((q : ℕ) : ℤ) ^ 1 + (132 : ℤ) * ((q : ℕ) : ℤ) ^ 2 + (192 : ℤ) * ((q : ℕ) : ℤ) ^ 3 ∧
    (a (24 * q + 6) : ℤ) = (2 : ℤ) + (38 : ℤ) * ((q : ℕ) : ℤ) ^ 1 + (156 : ℤ) * ((q : ℕ) : ℤ) ^ 2 + (192 : ℤ) * ((q : ℕ) : ℤ) ^ 3 ∧
    (a (24 * q + 7) : ℤ) = (5 : ℤ) + (52 : ℤ) * ((q : ℕ) : ℤ) ^ 1 + (180 : ℤ) * ((q : ℕ) : ℤ) ^ 2 + (192 : ℤ) * ((q : ℕ) : ℤ) ^ 3 ∧
    (a (24 * q + 8) : ℤ) = (8 : ℤ) + (68 : ℤ) * ((q : ℕ) : ℤ) ^ 1 + (204 : ℤ) * ((q : ℕ) : ℤ) ^ 2 + (192 : ℤ) * ((q : ℕ) : ℤ) ^ 3 ∧
    (a (24 * q + 9) : ℤ) = (10 : ℤ) + (86 : ℤ) * ((q : ℕ) : ℤ) ^ 1 + (228 : ℤ) * ((q : ℕ) : ℤ) ^ 2 + (192 : ℤ) * ((q : ℕ) : ℤ) ^ 3 ∧
    (a (24 * q + 10) : ℤ) = (14 : ℤ) + (106 : ℤ) * ((q : ℕ) : ℤ) ^ 1 + (252 : ℤ) * ((q : ℕ) : ℤ) ^ 2 + (192 : ℤ) * ((q : ℕ) : ℤ) ^ 3 ∧
    (a (24 * q + 11) : ℤ) = (19 : ℤ) + (128 : ℤ) * ((q : ℕ) : ℤ) ^ 1 + (276 : ℤ) * ((q : ℕ) : ℤ) ^ 2 + (192 : ℤ) * ((q : ℕ) : ℤ) ^ 3 ∧
    (a (24 * q + 12) : ℤ) = (24 : ℤ) + (152 : ℤ) * ((q : ℕ) : ℤ) ^ 1 + (300 : ℤ) * ((q : ℕ) : ℤ) ^ 2 + (192 : ℤ) * ((q : ℕ) : ℤ) ^ 3 ∧
    (a (24 * q + 13) : ℤ) = (32 : ℤ) + (178 : ℤ) * ((q : ℕ) : ℤ) ^ 1 + (324 : ℤ) * ((q : ℕ) : ℤ) ^ 2 + (192 : ℤ) * ((q : ℕ) : ℤ) ^ 3 ∧
    (a (24 * q + 14) : ℤ) = (40 : ℤ) + (206 : ℤ) * ((q : ℕ) : ℤ) ^ 1 + (348 : ℤ) * ((q : ℕ) : ℤ) ^ 2 + (192 : ℤ) * ((q : ℕ) : ℤ) ^ 3 ∧
    (a (24 * q + 15) : ℤ) = (49 : ℤ) + (236 : ℤ) * ((q : ℕ) : ℤ) ^ 1 + (372 : ℤ) * ((q : ℕ) : ℤ) ^ 2 + (192 : ℤ) * ((q : ℕ) : ℤ) ^ 3 ∧
    (a (24 * q + 16) : ℤ) = (60 : ℤ) + (268 : ℤ) * ((q : ℕ) : ℤ) ^ 1 + (396 : ℤ) * ((q : ℕ) : ℤ) ^ 2 + (192 : ℤ) * ((q : ℕ) : ℤ) ^ 3 ∧
    (a (24 * q + 17) : ℤ) = (71 : ℤ) + (302 : ℤ) * ((q : ℕ) : ℤ) ^ 1 + (420 : ℤ) * ((q : ℕ) : ℤ) ^ 2 + (192 : ℤ) * ((q : ℕ) : ℤ) ^ 3 ∧
    (a (24 * q + 18) : ℤ) = (84 : ℤ) + (338 : ℤ) * ((q : ℕ) : ℤ) ^ 1 + (444 : ℤ) * ((q : ℕ) : ℤ) ^ 2 + (192 : ℤ) * ((q : ℕ) : ℤ) ^ 3 ∧
    (a (24 * q + 19) : ℤ) = (100 : ℤ) + (376 : ℤ) * ((q : ℕ) : ℤ) ^ 1 + (468 : ℤ) * ((q : ℕ) : ℤ) ^ 2 + (192 : ℤ) * ((q : ℕ) : ℤ) ^ 3 ∧
    (a (24 * q + 20) : ℤ) = (116 : ℤ) + (416 : ℤ) * ((q : ℕ) : ℤ) ^ 1 + (492 : ℤ) * ((q : ℕ) : ℤ) ^ 2 + (192 : ℤ) * ((q : ℕ) : ℤ) ^ 3 ∧
    (a (24 * q + 21) : ℤ) = (134 : ℤ) + (458 : ℤ) * ((q : ℕ) : ℤ) ^ 1 + (516 : ℤ) * ((q : ℕ) : ℤ) ^ 2 + (192 : ℤ) * ((q : ℕ) : ℤ) ^ 3 ∧
    (a (24 * q + 22) : ℤ) = (154 : ℤ) + (502 : ℤ) * ((q : ℕ) : ℤ) ^ 1 + (540 : ℤ) * ((q : ℕ) : ℤ) ^ 2 + (192 : ℤ) * ((q : ℕ) : ℤ) ^ 3 ∧
    (a (24 * q + 23) : ℤ) = (176 : ℤ) + (548 : ℤ) * ((q : ℕ) : ℤ) ^ 1 + (564 : ℤ) * ((q : ℕ) : ℤ) ^ 2 + (192 : ℤ) * ((q : ℕ) : ℤ) ^ 3 := ⟨A_f0 q, A_f1 q, A_f2 q, A_f3 q, A_f4 q, A_f5 q, A_f6 q, A_f7 q, A_f8 q, A_f9 q, A_f10 q, A_f11 q, A_f12 q, A_f13 q, A_f14 q, A_f15 q, A_f16 q, A_f17 q, A_f18 q, A_f19 q, A_f20 q, A_f21 q, A_f22 q, A_f23 q⟩

end OMA.H4

open OMA.S_oeis_a309518 OMA.H4 in
theorem OMA.solution : type_of% @OMA.S_oeis_a309518.main := by
  intro n hn
  obtain ⟨q, r, hr, rfl⟩ : ∃ q r, r < 24 ∧ n = 24 * q + r := ⟨n / 24, n % 24, by omega, by omega⟩
  interval_cases r
  · obtain ⟨p, rfl⟩ : ∃ p, q = p + 1 := ⟨q - 1, by omega⟩
    have k1 : 24 * (p + 1) + 0 - 1 = 24 * p + 23 := by omega
    have k2 : 24 * (p + 1) + 0 - 2 = 24 * p + 22 := by omega
    have k3 : 24 * (p + 1) + 0 - 3 = 24 * p + 21 := by omega
    have k4 : 24 * (p + 1) + 0 - 4 = 24 * p + 20 := by omega
    have k5 : 24 * (p + 1) + 0 - 5 = 24 * p + 19 := by omega
    have k6 : 24 * (p + 1) + 0 - 6 = 24 * p + 18 := by omega
    have k7 : 24 * (p + 1) + 0 - 7 = 24 * p + 17 := by omega
    have k8 : 24 * (p + 1) + 0 - 8 = 24 * p + 16 := by omega
    have k9 : 24 * (p + 1) + 0 - 9 = 24 * p + 15 := by omega
    have k10 : 24 * (p + 1) + 0 - 10 = 24 * p + 14 := by omega
    have k11 : 24 * (p + 1) + 0 - 11 = 24 * p + 13 := by omega
    have k12 : 24 * (p + 1) + 0 - 12 = 24 * p + 12 := by omega
    have k13 : 24 * (p + 1) + 0 - 13 = 24 * p + 11 := by omega
    have k14 : 24 * (p + 1) + 0 - 14 = 24 * p + 10 := by omega
    have k15 : 24 * (p + 1) + 0 - 15 = 24 * p + 9 := by omega
    rw [k1, k2, k3, k4, k5, k6, k7, k8, k9, k10, k11, k12, k13, k14, k15]
    obtain ⟨u0_0, u0_1, u0_2, u0_3, u0_4, u0_5, u0_6, u0_7, u0_8, u0_9, u0_10, u0_11, u0_12, u0_13, u0_14, u0_15, u0_16, u0_17, u0_18, u0_19, u0_20, u0_21, u0_22, u0_23⟩ := A_cf p
    obtain ⟨u1_0, u1_1, u1_2, u1_3, u1_4, u1_5, u1_6, u1_7, u1_8, u1_9, u1_10, u1_11, u1_12, u1_13, u1_14, u1_15, u1_16, u1_17, u1_18, u1_19, u1_20, u1_21, u1_22, u1_23⟩ := A_cf (p + 1)
    rw [u1_0, u0_23, u0_22, u0_21, u0_20, u0_19, u0_18, u0_17, u0_16, u0_15, u0_14, u0_13, u0_12, u0_11, u0_10, u0_9]
    push_cast
    ring
  · obtain ⟨p, rfl⟩ : ∃ p, q = p + 1 := ⟨q - 1, by omega⟩
    have k1 : 24 * (p + 1) + 1 - 1 = 24 * (p + 1) + 0 := by omega
    have k2 : 24 * (p + 1) + 1 - 2 = 24 * p + 23 := by omega
    have k3 : 24 * (p + 1) + 1 - 3 = 24 * p + 22 := by omega
    have k4 : 24 * (p + 1) + 1 - 4 = 24 * p + 21 := by omega
    have k5 : 24 * (p + 1) + 1 - 5 = 24 * p + 20 := by omega
    have k6 : 24 * (p + 1) + 1 - 6 = 24 * p + 19 := by omega
    have k7 : 24 * (p + 1) + 1 - 7 = 24 * p + 18 := by omega
    have k8 : 24 * (p + 1) + 1 - 8 = 24 * p + 17 := by omega
    have k9 : 24 * (p + 1) + 1 - 9 = 24 * p + 16 := by omega
    have k10 : 24 * (p + 1) + 1 - 10 = 24 * p + 15 := by omega
    have k11 : 24 * (p + 1) + 1 - 11 = 24 * p + 14 := by omega
    have k12 : 24 * (p + 1) + 1 - 12 = 24 * p + 13 := by omega
    have k13 : 24 * (p + 1) + 1 - 13 = 24 * p + 12 := by omega
    have k14 : 24 * (p + 1) + 1 - 14 = 24 * p + 11 := by omega
    have k15 : 24 * (p + 1) + 1 - 15 = 24 * p + 10 := by omega
    rw [k1, k2, k3, k4, k5, k6, k7, k8, k9, k10, k11, k12, k13, k14, k15]
    obtain ⟨u0_0, u0_1, u0_2, u0_3, u0_4, u0_5, u0_6, u0_7, u0_8, u0_9, u0_10, u0_11, u0_12, u0_13, u0_14, u0_15, u0_16, u0_17, u0_18, u0_19, u0_20, u0_21, u0_22, u0_23⟩ := A_cf p
    obtain ⟨u1_0, u1_1, u1_2, u1_3, u1_4, u1_5, u1_6, u1_7, u1_8, u1_9, u1_10, u1_11, u1_12, u1_13, u1_14, u1_15, u1_16, u1_17, u1_18, u1_19, u1_20, u1_21, u1_22, u1_23⟩ := A_cf (p + 1)
    rw [u1_1, u1_0, u0_23, u0_22, u0_21, u0_20, u0_19, u0_18, u0_17, u0_16, u0_15, u0_14, u0_13, u0_12, u0_11, u0_10]
    push_cast
    ring
  · obtain ⟨p, rfl⟩ : ∃ p, q = p + 1 := ⟨q - 1, by omega⟩
    have k1 : 24 * (p + 1) + 2 - 1 = 24 * (p + 1) + 1 := by omega
    have k2 : 24 * (p + 1) + 2 - 2 = 24 * (p + 1) + 0 := by omega
    have k3 : 24 * (p + 1) + 2 - 3 = 24 * p + 23 := by omega
    have k4 : 24 * (p + 1) + 2 - 4 = 24 * p + 22 := by omega
    have k5 : 24 * (p + 1) + 2 - 5 = 24 * p + 21 := by omega
    have k6 : 24 * (p + 1) + 2 - 6 = 24 * p + 20 := by omega
    have k7 : 24 * (p + 1) + 2 - 7 = 24 * p + 19 := by omega
    have k8 : 24 * (p + 1) + 2 - 8 = 24 * p + 18 := by omega
    have k9 : 24 * (p + 1) + 2 - 9 = 24 * p + 17 := by omega
    have k10 : 24 * (p + 1) + 2 - 10 = 24 * p + 16 := by omega
    have k11 : 24 * (p + 1) + 2 - 11 = 24 * p + 15 := by omega
    have k12 : 24 * (p + 1) + 2 - 12 = 24 * p + 14 := by omega
    have k13 : 24 * (p + 1) + 2 - 13 = 24 * p + 13 := by omega
    have k14 : 24 * (p + 1) + 2 - 14 = 24 * p + 12 := by omega
    have k15 : 24 * (p + 1) + 2 - 15 = 24 * p + 11 := by omega
    rw [k1, k2, k3, k4, k5, k6, k7, k8, k9, k10, k11, k12, k13, k14, k15]
    obtain ⟨u0_0, u0_1, u0_2, u0_3, u0_4, u0_5, u0_6, u0_7, u0_8, u0_9, u0_10, u0_11, u0_12, u0_13, u0_14, u0_15, u0_16, u0_17, u0_18, u0_19, u0_20, u0_21, u0_22, u0_23⟩ := A_cf p
    obtain ⟨u1_0, u1_1, u1_2, u1_3, u1_4, u1_5, u1_6, u1_7, u1_8, u1_9, u1_10, u1_11, u1_12, u1_13, u1_14, u1_15, u1_16, u1_17, u1_18, u1_19, u1_20, u1_21, u1_22, u1_23⟩ := A_cf (p + 1)
    rw [u1_2, u1_1, u1_0, u0_23, u0_22, u0_21, u0_20, u0_19, u0_18, u0_17, u0_16, u0_15, u0_14, u0_13, u0_12, u0_11]
    push_cast
    ring
  · obtain ⟨p, rfl⟩ : ∃ p, q = p + 1 := ⟨q - 1, by omega⟩
    have k1 : 24 * (p + 1) + 3 - 1 = 24 * (p + 1) + 2 := by omega
    have k2 : 24 * (p + 1) + 3 - 2 = 24 * (p + 1) + 1 := by omega
    have k3 : 24 * (p + 1) + 3 - 3 = 24 * (p + 1) + 0 := by omega
    have k4 : 24 * (p + 1) + 3 - 4 = 24 * p + 23 := by omega
    have k5 : 24 * (p + 1) + 3 - 5 = 24 * p + 22 := by omega
    have k6 : 24 * (p + 1) + 3 - 6 = 24 * p + 21 := by omega
    have k7 : 24 * (p + 1) + 3 - 7 = 24 * p + 20 := by omega
    have k8 : 24 * (p + 1) + 3 - 8 = 24 * p + 19 := by omega
    have k9 : 24 * (p + 1) + 3 - 9 = 24 * p + 18 := by omega
    have k10 : 24 * (p + 1) + 3 - 10 = 24 * p + 17 := by omega
    have k11 : 24 * (p + 1) + 3 - 11 = 24 * p + 16 := by omega
    have k12 : 24 * (p + 1) + 3 - 12 = 24 * p + 15 := by omega
    have k13 : 24 * (p + 1) + 3 - 13 = 24 * p + 14 := by omega
    have k14 : 24 * (p + 1) + 3 - 14 = 24 * p + 13 := by omega
    have k15 : 24 * (p + 1) + 3 - 15 = 24 * p + 12 := by omega
    rw [k1, k2, k3, k4, k5, k6, k7, k8, k9, k10, k11, k12, k13, k14, k15]
    obtain ⟨u0_0, u0_1, u0_2, u0_3, u0_4, u0_5, u0_6, u0_7, u0_8, u0_9, u0_10, u0_11, u0_12, u0_13, u0_14, u0_15, u0_16, u0_17, u0_18, u0_19, u0_20, u0_21, u0_22, u0_23⟩ := A_cf p
    obtain ⟨u1_0, u1_1, u1_2, u1_3, u1_4, u1_5, u1_6, u1_7, u1_8, u1_9, u1_10, u1_11, u1_12, u1_13, u1_14, u1_15, u1_16, u1_17, u1_18, u1_19, u1_20, u1_21, u1_22, u1_23⟩ := A_cf (p + 1)
    rw [u1_3, u1_2, u1_1, u1_0, u0_23, u0_22, u0_21, u0_20, u0_19, u0_18, u0_17, u0_16, u0_15, u0_14, u0_13, u0_12]
    push_cast
    ring
  · obtain ⟨p, rfl⟩ : ∃ p, q = p + 1 := ⟨q - 1, by omega⟩
    have k1 : 24 * (p + 1) + 4 - 1 = 24 * (p + 1) + 3 := by omega
    have k2 : 24 * (p + 1) + 4 - 2 = 24 * (p + 1) + 2 := by omega
    have k3 : 24 * (p + 1) + 4 - 3 = 24 * (p + 1) + 1 := by omega
    have k4 : 24 * (p + 1) + 4 - 4 = 24 * (p + 1) + 0 := by omega
    have k5 : 24 * (p + 1) + 4 - 5 = 24 * p + 23 := by omega
    have k6 : 24 * (p + 1) + 4 - 6 = 24 * p + 22 := by omega
    have k7 : 24 * (p + 1) + 4 - 7 = 24 * p + 21 := by omega
    have k8 : 24 * (p + 1) + 4 - 8 = 24 * p + 20 := by omega
    have k9 : 24 * (p + 1) + 4 - 9 = 24 * p + 19 := by omega
    have k10 : 24 * (p + 1) + 4 - 10 = 24 * p + 18 := by omega
    have k11 : 24 * (p + 1) + 4 - 11 = 24 * p + 17 := by omega
    have k12 : 24 * (p + 1) + 4 - 12 = 24 * p + 16 := by omega
    have k13 : 24 * (p + 1) + 4 - 13 = 24 * p + 15 := by omega
    have k14 : 24 * (p + 1) + 4 - 14 = 24 * p + 14 := by omega
    have k15 : 24 * (p + 1) + 4 - 15 = 24 * p + 13 := by omega
    rw [k1, k2, k3, k4, k5, k6, k7, k8, k9, k10, k11, k12, k13, k14, k15]
    obtain ⟨u0_0, u0_1, u0_2, u0_3, u0_4, u0_5, u0_6, u0_7, u0_8, u0_9, u0_10, u0_11, u0_12, u0_13, u0_14, u0_15, u0_16, u0_17, u0_18, u0_19, u0_20, u0_21, u0_22, u0_23⟩ := A_cf p
    obtain ⟨u1_0, u1_1, u1_2, u1_3, u1_4, u1_5, u1_6, u1_7, u1_8, u1_9, u1_10, u1_11, u1_12, u1_13, u1_14, u1_15, u1_16, u1_17, u1_18, u1_19, u1_20, u1_21, u1_22, u1_23⟩ := A_cf (p + 1)
    rw [u1_4, u1_3, u1_2, u1_1, u1_0, u0_23, u0_22, u0_21, u0_20, u0_19, u0_18, u0_17, u0_16, u0_15, u0_14, u0_13]
    push_cast
    ring
  · obtain ⟨p, rfl⟩ : ∃ p, q = p + 1 := ⟨q - 1, by omega⟩
    have k1 : 24 * (p + 1) + 5 - 1 = 24 * (p + 1) + 4 := by omega
    have k2 : 24 * (p + 1) + 5 - 2 = 24 * (p + 1) + 3 := by omega
    have k3 : 24 * (p + 1) + 5 - 3 = 24 * (p + 1) + 2 := by omega
    have k4 : 24 * (p + 1) + 5 - 4 = 24 * (p + 1) + 1 := by omega
    have k5 : 24 * (p + 1) + 5 - 5 = 24 * (p + 1) + 0 := by omega
    have k6 : 24 * (p + 1) + 5 - 6 = 24 * p + 23 := by omega
    have k7 : 24 * (p + 1) + 5 - 7 = 24 * p + 22 := by omega
    have k8 : 24 * (p + 1) + 5 - 8 = 24 * p + 21 := by omega
    have k9 : 24 * (p + 1) + 5 - 9 = 24 * p + 20 := by omega
    have k10 : 24 * (p + 1) + 5 - 10 = 24 * p + 19 := by omega
    have k11 : 24 * (p + 1) + 5 - 11 = 24 * p + 18 := by omega
    have k12 : 24 * (p + 1) + 5 - 12 = 24 * p + 17 := by omega
    have k13 : 24 * (p + 1) + 5 - 13 = 24 * p + 16 := by omega
    have k14 : 24 * (p + 1) + 5 - 14 = 24 * p + 15 := by omega
    have k15 : 24 * (p + 1) + 5 - 15 = 24 * p + 14 := by omega
    rw [k1, k2, k3, k4, k5, k6, k7, k8, k9, k10, k11, k12, k13, k14, k15]
    obtain ⟨u0_0, u0_1, u0_2, u0_3, u0_4, u0_5, u0_6, u0_7, u0_8, u0_9, u0_10, u0_11, u0_12, u0_13, u0_14, u0_15, u0_16, u0_17, u0_18, u0_19, u0_20, u0_21, u0_22, u0_23⟩ := A_cf p
    obtain ⟨u1_0, u1_1, u1_2, u1_3, u1_4, u1_5, u1_6, u1_7, u1_8, u1_9, u1_10, u1_11, u1_12, u1_13, u1_14, u1_15, u1_16, u1_17, u1_18, u1_19, u1_20, u1_21, u1_22, u1_23⟩ := A_cf (p + 1)
    rw [u1_5, u1_4, u1_3, u1_2, u1_1, u1_0, u0_23, u0_22, u0_21, u0_20, u0_19, u0_18, u0_17, u0_16, u0_15, u0_14]
    push_cast
    ring
  · obtain ⟨p, rfl⟩ : ∃ p, q = p + 1 := ⟨q - 1, by omega⟩
    have k1 : 24 * (p + 1) + 6 - 1 = 24 * (p + 1) + 5 := by omega
    have k2 : 24 * (p + 1) + 6 - 2 = 24 * (p + 1) + 4 := by omega
    have k3 : 24 * (p + 1) + 6 - 3 = 24 * (p + 1) + 3 := by omega
    have k4 : 24 * (p + 1) + 6 - 4 = 24 * (p + 1) + 2 := by omega
    have k5 : 24 * (p + 1) + 6 - 5 = 24 * (p + 1) + 1 := by omega
    have k6 : 24 * (p + 1) + 6 - 6 = 24 * (p + 1) + 0 := by omega
    have k7 : 24 * (p + 1) + 6 - 7 = 24 * p + 23 := by omega
    have k8 : 24 * (p + 1) + 6 - 8 = 24 * p + 22 := by omega
    have k9 : 24 * (p + 1) + 6 - 9 = 24 * p + 21 := by omega
    have k10 : 24 * (p + 1) + 6 - 10 = 24 * p + 20 := by omega
    have k11 : 24 * (p + 1) + 6 - 11 = 24 * p + 19 := by omega
    have k12 : 24 * (p + 1) + 6 - 12 = 24 * p + 18 := by omega
    have k13 : 24 * (p + 1) + 6 - 13 = 24 * p + 17 := by omega
    have k14 : 24 * (p + 1) + 6 - 14 = 24 * p + 16 := by omega
    have k15 : 24 * (p + 1) + 6 - 15 = 24 * p + 15 := by omega
    rw [k1, k2, k3, k4, k5, k6, k7, k8, k9, k10, k11, k12, k13, k14, k15]
    obtain ⟨u0_0, u0_1, u0_2, u0_3, u0_4, u0_5, u0_6, u0_7, u0_8, u0_9, u0_10, u0_11, u0_12, u0_13, u0_14, u0_15, u0_16, u0_17, u0_18, u0_19, u0_20, u0_21, u0_22, u0_23⟩ := A_cf p
    obtain ⟨u1_0, u1_1, u1_2, u1_3, u1_4, u1_5, u1_6, u1_7, u1_8, u1_9, u1_10, u1_11, u1_12, u1_13, u1_14, u1_15, u1_16, u1_17, u1_18, u1_19, u1_20, u1_21, u1_22, u1_23⟩ := A_cf (p + 1)
    rw [u1_6, u1_5, u1_4, u1_3, u1_2, u1_1, u1_0, u0_23, u0_22, u0_21, u0_20, u0_19, u0_18, u0_17, u0_16, u0_15]
    push_cast
    ring
  · obtain ⟨p, rfl⟩ : ∃ p, q = p + 1 := ⟨q - 1, by omega⟩
    have k1 : 24 * (p + 1) + 7 - 1 = 24 * (p + 1) + 6 := by omega
    have k2 : 24 * (p + 1) + 7 - 2 = 24 * (p + 1) + 5 := by omega
    have k3 : 24 * (p + 1) + 7 - 3 = 24 * (p + 1) + 4 := by omega
    have k4 : 24 * (p + 1) + 7 - 4 = 24 * (p + 1) + 3 := by omega
    have k5 : 24 * (p + 1) + 7 - 5 = 24 * (p + 1) + 2 := by omega
    have k6 : 24 * (p + 1) + 7 - 6 = 24 * (p + 1) + 1 := by omega
    have k7 : 24 * (p + 1) + 7 - 7 = 24 * (p + 1) + 0 := by omega
    have k8 : 24 * (p + 1) + 7 - 8 = 24 * p + 23 := by omega
    have k9 : 24 * (p + 1) + 7 - 9 = 24 * p + 22 := by omega
    have k10 : 24 * (p + 1) + 7 - 10 = 24 * p + 21 := by omega
    have k11 : 24 * (p + 1) + 7 - 11 = 24 * p + 20 := by omega
    have k12 : 24 * (p + 1) + 7 - 12 = 24 * p + 19 := by omega
    have k13 : 24 * (p + 1) + 7 - 13 = 24 * p + 18 := by omega
    have k14 : 24 * (p + 1) + 7 - 14 = 24 * p + 17 := by omega
    have k15 : 24 * (p + 1) + 7 - 15 = 24 * p + 16 := by omega
    rw [k1, k2, k3, k4, k5, k6, k7, k8, k9, k10, k11, k12, k13, k14, k15]
    obtain ⟨u0_0, u0_1, u0_2, u0_3, u0_4, u0_5, u0_6, u0_7, u0_8, u0_9, u0_10, u0_11, u0_12, u0_13, u0_14, u0_15, u0_16, u0_17, u0_18, u0_19, u0_20, u0_21, u0_22, u0_23⟩ := A_cf p
    obtain ⟨u1_0, u1_1, u1_2, u1_3, u1_4, u1_5, u1_6, u1_7, u1_8, u1_9, u1_10, u1_11, u1_12, u1_13, u1_14, u1_15, u1_16, u1_17, u1_18, u1_19, u1_20, u1_21, u1_22, u1_23⟩ := A_cf (p + 1)
    rw [u1_7, u1_6, u1_5, u1_4, u1_3, u1_2, u1_1, u1_0, u0_23, u0_22, u0_21, u0_20, u0_19, u0_18, u0_17, u0_16]
    push_cast
    ring
  · obtain ⟨p, rfl⟩ : ∃ p, q = p + 1 := ⟨q - 1, by omega⟩
    have k1 : 24 * (p + 1) + 8 - 1 = 24 * (p + 1) + 7 := by omega
    have k2 : 24 * (p + 1) + 8 - 2 = 24 * (p + 1) + 6 := by omega
    have k3 : 24 * (p + 1) + 8 - 3 = 24 * (p + 1) + 5 := by omega
    have k4 : 24 * (p + 1) + 8 - 4 = 24 * (p + 1) + 4 := by omega
    have k5 : 24 * (p + 1) + 8 - 5 = 24 * (p + 1) + 3 := by omega
    have k6 : 24 * (p + 1) + 8 - 6 = 24 * (p + 1) + 2 := by omega
    have k7 : 24 * (p + 1) + 8 - 7 = 24 * (p + 1) + 1 := by omega
    have k8 : 24 * (p + 1) + 8 - 8 = 24 * (p + 1) + 0 := by omega
    have k9 : 24 * (p + 1) + 8 - 9 = 24 * p + 23 := by omega
    have k10 : 24 * (p + 1) + 8 - 10 = 24 * p + 22 := by omega
    have k11 : 24 * (p + 1) + 8 - 11 = 24 * p + 21 := by omega
    have k12 : 24 * (p + 1) + 8 - 12 = 24 * p + 20 := by omega
    have k13 : 24 * (p + 1) + 8 - 13 = 24 * p + 19 := by omega
    have k14 : 24 * (p + 1) + 8 - 14 = 24 * p + 18 := by omega
    have k15 : 24 * (p + 1) + 8 - 15 = 24 * p + 17 := by omega
    rw [k1, k2, k3, k4, k5, k6, k7, k8, k9, k10, k11, k12, k13, k14, k15]
    obtain ⟨u0_0, u0_1, u0_2, u0_3, u0_4, u0_5, u0_6, u0_7, u0_8, u0_9, u0_10, u0_11, u0_12, u0_13, u0_14, u0_15, u0_16, u0_17, u0_18, u0_19, u0_20, u0_21, u0_22, u0_23⟩ := A_cf p
    obtain ⟨u1_0, u1_1, u1_2, u1_3, u1_4, u1_5, u1_6, u1_7, u1_8, u1_9, u1_10, u1_11, u1_12, u1_13, u1_14, u1_15, u1_16, u1_17, u1_18, u1_19, u1_20, u1_21, u1_22, u1_23⟩ := A_cf (p + 1)
    rw [u1_8, u1_7, u1_6, u1_5, u1_4, u1_3, u1_2, u1_1, u1_0, u0_23, u0_22, u0_21, u0_20, u0_19, u0_18, u0_17]
    push_cast
    ring
  · obtain ⟨p, rfl⟩ : ∃ p, q = p + 1 := ⟨q - 1, by omega⟩
    have k1 : 24 * (p + 1) + 9 - 1 = 24 * (p + 1) + 8 := by omega
    have k2 : 24 * (p + 1) + 9 - 2 = 24 * (p + 1) + 7 := by omega
    have k3 : 24 * (p + 1) + 9 - 3 = 24 * (p + 1) + 6 := by omega
    have k4 : 24 * (p + 1) + 9 - 4 = 24 * (p + 1) + 5 := by omega
    have k5 : 24 * (p + 1) + 9 - 5 = 24 * (p + 1) + 4 := by omega
    have k6 : 24 * (p + 1) + 9 - 6 = 24 * (p + 1) + 3 := by omega
    have k7 : 24 * (p + 1) + 9 - 7 = 24 * (p + 1) + 2 := by omega
    have k8 : 24 * (p + 1) + 9 - 8 = 24 * (p + 1) + 1 := by omega
    have k9 : 24 * (p + 1) + 9 - 9 = 24 * (p + 1) + 0 := by omega
    have k10 : 24 * (p + 1) + 9 - 10 = 24 * p + 23 := by omega
    have k11 : 24 * (p + 1) + 9 - 11 = 24 * p + 22 := by omega
    have k12 : 24 * (p + 1) + 9 - 12 = 24 * p + 21 := by omega
    have k13 : 24 * (p + 1) + 9 - 13 = 24 * p + 20 := by omega
    have k14 : 24 * (p + 1) + 9 - 14 = 24 * p + 19 := by omega
    have k15 : 24 * (p + 1) + 9 - 15 = 24 * p + 18 := by omega
    rw [k1, k2, k3, k4, k5, k6, k7, k8, k9, k10, k11, k12, k13, k14, k15]
    obtain ⟨u0_0, u0_1, u0_2, u0_3, u0_4, u0_5, u0_6, u0_7, u0_8, u0_9, u0_10, u0_11, u0_12, u0_13, u0_14, u0_15, u0_16, u0_17, u0_18, u0_19, u0_20, u0_21, u0_22, u0_23⟩ := A_cf p
    obtain ⟨u1_0, u1_1, u1_2, u1_3, u1_4, u1_5, u1_6, u1_7, u1_8, u1_9, u1_10, u1_11, u1_12, u1_13, u1_14, u1_15, u1_16, u1_17, u1_18, u1_19, u1_20, u1_21, u1_22, u1_23⟩ := A_cf (p + 1)
    rw [u1_9, u1_8, u1_7, u1_6, u1_5, u1_4, u1_3, u1_2, u1_1, u1_0, u0_23, u0_22, u0_21, u0_20, u0_19, u0_18]
    push_cast
    ring
  · obtain ⟨p, rfl⟩ : ∃ p, q = p + 1 := ⟨q - 1, by omega⟩
    have k1 : 24 * (p + 1) + 10 - 1 = 24 * (p + 1) + 9 := by omega
    have k2 : 24 * (p + 1) + 10 - 2 = 24 * (p + 1) + 8 := by omega
    have k3 : 24 * (p + 1) + 10 - 3 = 24 * (p + 1) + 7 := by omega
    have k4 : 24 * (p + 1) + 10 - 4 = 24 * (p + 1) + 6 := by omega
    have k5 : 24 * (p + 1) + 10 - 5 = 24 * (p + 1) + 5 := by omega
    have k6 : 24 * (p + 1) + 10 - 6 = 24 * (p + 1) + 4 := by omega
    have k7 : 24 * (p + 1) + 10 - 7 = 24 * (p + 1) + 3 := by omega
    have k8 : 24 * (p + 1) + 10 - 8 = 24 * (p + 1) + 2 := by omega
    have k9 : 24 * (p + 1) + 10 - 9 = 24 * (p + 1) + 1 := by omega
    have k10 : 24 * (p + 1) + 10 - 10 = 24 * (p + 1) + 0 := by omega
    have k11 : 24 * (p + 1) + 10 - 11 = 24 * p + 23 := by omega
    have k12 : 24 * (p + 1) + 10 - 12 = 24 * p + 22 := by omega
    have k13 : 24 * (p + 1) + 10 - 13 = 24 * p + 21 := by omega
    have k14 : 24 * (p + 1) + 10 - 14 = 24 * p + 20 := by omega
    have k15 : 24 * (p + 1) + 10 - 15 = 24 * p + 19 := by omega
    rw [k1, k2, k3, k4, k5, k6, k7, k8, k9, k10, k11, k12, k13, k14, k15]
    obtain ⟨u0_0, u0_1, u0_2, u0_3, u0_4, u0_5, u0_6, u0_7, u0_8, u0_9, u0_10, u0_11, u0_12, u0_13, u0_14, u0_15, u0_16, u0_17, u0_18, u0_19, u0_20, u0_21, u0_22, u0_23⟩ := A_cf p
    obtain ⟨u1_0, u1_1, u1_2, u1_3, u1_4, u1_5, u1_6, u1_7, u1_8, u1_9, u1_10, u1_11, u1_12, u1_13, u1_14, u1_15, u1_16, u1_17, u1_18, u1_19, u1_20, u1_21, u1_22, u1_23⟩ := A_cf (p + 1)
    rw [u1_10, u1_9, u1_8, u1_7, u1_6, u1_5, u1_4, u1_3, u1_2, u1_1, u1_0, u0_23, u0_22, u0_21, u0_20, u0_19]
    push_cast
    ring
  · obtain ⟨p, rfl⟩ : ∃ p, q = p + 1 := ⟨q - 1, by omega⟩
    have k1 : 24 * (p + 1) + 11 - 1 = 24 * (p + 1) + 10 := by omega
    have k2 : 24 * (p + 1) + 11 - 2 = 24 * (p + 1) + 9 := by omega
    have k3 : 24 * (p + 1) + 11 - 3 = 24 * (p + 1) + 8 := by omega
    have k4 : 24 * (p + 1) + 11 - 4 = 24 * (p + 1) + 7 := by omega
    have k5 : 24 * (p + 1) + 11 - 5 = 24 * (p + 1) + 6 := by omega
    have k6 : 24 * (p + 1) + 11 - 6 = 24 * (p + 1) + 5 := by omega
    have k7 : 24 * (p + 1) + 11 - 7 = 24 * (p + 1) + 4 := by omega
    have k8 : 24 * (p + 1) + 11 - 8 = 24 * (p + 1) + 3 := by omega
    have k9 : 24 * (p + 1) + 11 - 9 = 24 * (p + 1) + 2 := by omega
    have k10 : 24 * (p + 1) + 11 - 10 = 24 * (p + 1) + 1 := by omega
    have k11 : 24 * (p + 1) + 11 - 11 = 24 * (p + 1) + 0 := by omega
    have k12 : 24 * (p + 1) + 11 - 12 = 24 * p + 23 := by omega
    have k13 : 24 * (p + 1) + 11 - 13 = 24 * p + 22 := by omega
    have k14 : 24 * (p + 1) + 11 - 14 = 24 * p + 21 := by omega
    have k15 : 24 * (p + 1) + 11 - 15 = 24 * p + 20 := by omega
    rw [k1, k2, k3, k4, k5, k6, k7, k8, k9, k10, k11, k12, k13, k14, k15]
    obtain ⟨u0_0, u0_1, u0_2, u0_3, u0_4, u0_5, u0_6, u0_7, u0_8, u0_9, u0_10, u0_11, u0_12, u0_13, u0_14, u0_15, u0_16, u0_17, u0_18, u0_19, u0_20, u0_21, u0_22, u0_23⟩ := A_cf p
    obtain ⟨u1_0, u1_1, u1_2, u1_3, u1_4, u1_5, u1_6, u1_7, u1_8, u1_9, u1_10, u1_11, u1_12, u1_13, u1_14, u1_15, u1_16, u1_17, u1_18, u1_19, u1_20, u1_21, u1_22, u1_23⟩ := A_cf (p + 1)
    rw [u1_11, u1_10, u1_9, u1_8, u1_7, u1_6, u1_5, u1_4, u1_3, u1_2, u1_1, u1_0, u0_23, u0_22, u0_21, u0_20]
    push_cast
    ring
  · obtain ⟨p, rfl⟩ : ∃ p, q = p + 1 := ⟨q - 1, by omega⟩
    have k1 : 24 * (p + 1) + 12 - 1 = 24 * (p + 1) + 11 := by omega
    have k2 : 24 * (p + 1) + 12 - 2 = 24 * (p + 1) + 10 := by omega
    have k3 : 24 * (p + 1) + 12 - 3 = 24 * (p + 1) + 9 := by omega
    have k4 : 24 * (p + 1) + 12 - 4 = 24 * (p + 1) + 8 := by omega
    have k5 : 24 * (p + 1) + 12 - 5 = 24 * (p + 1) + 7 := by omega
    have k6 : 24 * (p + 1) + 12 - 6 = 24 * (p + 1) + 6 := by omega
    have k7 : 24 * (p + 1) + 12 - 7 = 24 * (p + 1) + 5 := by omega
    have k8 : 24 * (p + 1) + 12 - 8 = 24 * (p + 1) + 4 := by omega
    have k9 : 24 * (p + 1) + 12 - 9 = 24 * (p + 1) + 3 := by omega
    have k10 : 24 * (p + 1) + 12 - 10 = 24 * (p + 1) + 2 := by omega
    have k11 : 24 * (p + 1) + 12 - 11 = 24 * (p + 1) + 1 := by omega
    have k12 : 24 * (p + 1) + 12 - 12 = 24 * (p + 1) + 0 := by omega
    have k13 : 24 * (p + 1) + 12 - 13 = 24 * p + 23 := by omega
    have k14 : 24 * (p + 1) + 12 - 14 = 24 * p + 22 := by omega
    have k15 : 24 * (p + 1) + 12 - 15 = 24 * p + 21 := by omega
    rw [k1, k2, k3, k4, k5, k6, k7, k8, k9, k10, k11, k12, k13, k14, k15]
    obtain ⟨u0_0, u0_1, u0_2, u0_3, u0_4, u0_5, u0_6, u0_7, u0_8, u0_9, u0_10, u0_11, u0_12, u0_13, u0_14, u0_15, u0_16, u0_17, u0_18, u0_19, u0_20, u0_21, u0_22, u0_23⟩ := A_cf p
    obtain ⟨u1_0, u1_1, u1_2, u1_3, u1_4, u1_5, u1_6, u1_7, u1_8, u1_9, u1_10, u1_11, u1_12, u1_13, u1_14, u1_15, u1_16, u1_17, u1_18, u1_19, u1_20, u1_21, u1_22, u1_23⟩ := A_cf (p + 1)
    rw [u1_12, u1_11, u1_10, u1_9, u1_8, u1_7, u1_6, u1_5, u1_4, u1_3, u1_2, u1_1, u1_0, u0_23, u0_22, u0_21]
    push_cast
    ring
  · obtain ⟨p, rfl⟩ : ∃ p, q = p + 1 := ⟨q - 1, by omega⟩
    have k1 : 24 * (p + 1) + 13 - 1 = 24 * (p + 1) + 12 := by omega
    have k2 : 24 * (p + 1) + 13 - 2 = 24 * (p + 1) + 11 := by omega
    have k3 : 24 * (p + 1) + 13 - 3 = 24 * (p + 1) + 10 := by omega
    have k4 : 24 * (p + 1) + 13 - 4 = 24 * (p + 1) + 9 := by omega
    have k5 : 24 * (p + 1) + 13 - 5 = 24 * (p + 1) + 8 := by omega
    have k6 : 24 * (p + 1) + 13 - 6 = 24 * (p + 1) + 7 := by omega
    have k7 : 24 * (p + 1) + 13 - 7 = 24 * (p + 1) + 6 := by omega
    have k8 : 24 * (p + 1) + 13 - 8 = 24 * (p + 1) + 5 := by omega
    have k9 : 24 * (p + 1) + 13 - 9 = 24 * (p + 1) + 4 := by omega
    have k10 : 24 * (p + 1) + 13 - 10 = 24 * (p + 1) + 3 := by omega
    have k11 : 24 * (p + 1) + 13 - 11 = 24 * (p + 1) + 2 := by omega
    have k12 : 24 * (p + 1) + 13 - 12 = 24 * (p + 1) + 1 := by omega
    have k13 : 24 * (p + 1) + 13 - 13 = 24 * (p + 1) + 0 := by omega
    have k14 : 24 * (p + 1) + 13 - 14 = 24 * p + 23 := by omega
    have k15 : 24 * (p + 1) + 13 - 15 = 24 * p + 22 := by omega
    rw [k1, k2, k3, k4, k5, k6, k7, k8, k9, k10, k11, k12, k13, k14, k15]
    obtain ⟨u0_0, u0_1, u0_2, u0_3, u0_4, u0_5, u0_6, u0_7, u0_8, u0_9, u0_10, u0_11, u0_12, u0_13, u0_14, u0_15, u0_16, u0_17, u0_18, u0_19, u0_20, u0_21, u0_22, u0_23⟩ := A_cf p
    obtain ⟨u1_0, u1_1, u1_2, u1_3, u1_4, u1_5, u1_6, u1_7, u1_8, u1_9, u1_10, u1_11, u1_12, u1_13, u1_14, u1_15, u1_16, u1_17, u1_18, u1_19, u1_20, u1_21, u1_22, u1_23⟩ := A_cf (p + 1)
    rw [u1_13, u1_12, u1_11, u1_10, u1_9, u1_8, u1_7, u1_6, u1_5, u1_4, u1_3, u1_2, u1_1, u1_0, u0_23, u0_22]
    push_cast
    ring
  · obtain ⟨p, rfl⟩ : ∃ p, q = p + 1 := ⟨q - 1, by omega⟩
    have k1 : 24 * (p + 1) + 14 - 1 = 24 * (p + 1) + 13 := by omega
    have k2 : 24 * (p + 1) + 14 - 2 = 24 * (p + 1) + 12 := by omega
    have k3 : 24 * (p + 1) + 14 - 3 = 24 * (p + 1) + 11 := by omega
    have k4 : 24 * (p + 1) + 14 - 4 = 24 * (p + 1) + 10 := by omega
    have k5 : 24 * (p + 1) + 14 - 5 = 24 * (p + 1) + 9 := by omega
    have k6 : 24 * (p + 1) + 14 - 6 = 24 * (p + 1) + 8 := by omega
    have k7 : 24 * (p + 1) + 14 - 7 = 24 * (p + 1) + 7 := by omega
    have k8 : 24 * (p + 1) + 14 - 8 = 24 * (p + 1) + 6 := by omega
    have k9 : 24 * (p + 1) + 14 - 9 = 24 * (p + 1) + 5 := by omega
    have k10 : 24 * (p + 1) + 14 - 10 = 24 * (p + 1) + 4 := by omega
    have k11 : 24 * (p + 1) + 14 - 11 = 24 * (p + 1) + 3 := by omega
    have k12 : 24 * (p + 1) + 14 - 12 = 24 * (p + 1) + 2 := by omega
    have k13 : 24 * (p + 1) + 14 - 13 = 24 * (p + 1) + 1 := by omega
    have k14 : 24 * (p + 1) + 14 - 14 = 24 * (p + 1) + 0 := by omega
    have k15 : 24 * (p + 1) + 14 - 15 = 24 * p + 23 := by omega
    rw [k1, k2, k3, k4, k5, k6, k7, k8, k9, k10, k11, k12, k13, k14, k15]
    obtain ⟨u0_0, u0_1, u0_2, u0_3, u0_4, u0_5, u0_6, u0_7, u0_8, u0_9, u0_10, u0_11, u0_12, u0_13, u0_14, u0_15, u0_16, u0_17, u0_18, u0_19, u0_20, u0_21, u0_22, u0_23⟩ := A_cf p
    obtain ⟨u1_0, u1_1, u1_2, u1_3, u1_4, u1_5, u1_6, u1_7, u1_8, u1_9, u1_10, u1_11, u1_12, u1_13, u1_14, u1_15, u1_16, u1_17, u1_18, u1_19, u1_20, u1_21, u1_22, u1_23⟩ := A_cf (p + 1)
    rw [u1_14, u1_13, u1_12, u1_11, u1_10, u1_9, u1_8, u1_7, u1_6, u1_5, u1_4, u1_3, u1_2, u1_1, u1_0, u0_23]
    push_cast
    ring
  · obtain ⟨p, hp⟩ : ∃ p, p = q := ⟨q, rfl⟩
    subst hp
    have k1 : 24 * p + 15 - 1 = 24 * p + 14 := by omega
    have k2 : 24 * p + 15 - 2 = 24 * p + 13 := by omega
    have k3 : 24 * p + 15 - 3 = 24 * p + 12 := by omega
    have k4 : 24 * p + 15 - 4 = 24 * p + 11 := by omega
    have k5 : 24 * p + 15 - 5 = 24 * p + 10 := by omega
    have k6 : 24 * p + 15 - 6 = 24 * p + 9 := by omega
    have k7 : 24 * p + 15 - 7 = 24 * p + 8 := by omega
    have k8 : 24 * p + 15 - 8 = 24 * p + 7 := by omega
    have k9 : 24 * p + 15 - 9 = 24 * p + 6 := by omega
    have k10 : 24 * p + 15 - 10 = 24 * p + 5 := by omega
    have k11 : 24 * p + 15 - 11 = 24 * p + 4 := by omega
    have k12 : 24 * p + 15 - 12 = 24 * p + 3 := by omega
    have k13 : 24 * p + 15 - 13 = 24 * p + 2 := by omega
    have k14 : 24 * p + 15 - 14 = 24 * p + 1 := by omega
    have k15 : 24 * p + 15 - 15 = 24 * p + 0 := by omega
    rw [k1, k2, k3, k4, k5, k6, k7, k8, k9, k10, k11, k12, k13, k14, k15]
    obtain ⟨u0_0, u0_1, u0_2, u0_3, u0_4, u0_5, u0_6, u0_7, u0_8, u0_9, u0_10, u0_11, u0_12, u0_13, u0_14, u0_15, u0_16, u0_17, u0_18, u0_19, u0_20, u0_21, u0_22, u0_23⟩ := A_cf p
    rw [u0_15, u0_14, u0_13, u0_12, u0_11, u0_10, u0_9, u0_8, u0_7, u0_6, u0_5, u0_4, u0_3, u0_2, u0_1, u0_0]
    push_cast
    ring
  · obtain ⟨p, hp⟩ : ∃ p, p = q := ⟨q, rfl⟩
    subst hp
    have k1 : 24 * p + 16 - 1 = 24 * p + 15 := by omega
    have k2 : 24 * p + 16 - 2 = 24 * p + 14 := by omega
    have k3 : 24 * p + 16 - 3 = 24 * p + 13 := by omega
    have k4 : 24 * p + 16 - 4 = 24 * p + 12 := by omega
    have k5 : 24 * p + 16 - 5 = 24 * p + 11 := by omega
    have k6 : 24 * p + 16 - 6 = 24 * p + 10 := by omega
    have k7 : 24 * p + 16 - 7 = 24 * p + 9 := by omega
    have k8 : 24 * p + 16 - 8 = 24 * p + 8 := by omega
    have k9 : 24 * p + 16 - 9 = 24 * p + 7 := by omega
    have k10 : 24 * p + 16 - 10 = 24 * p + 6 := by omega
    have k11 : 24 * p + 16 - 11 = 24 * p + 5 := by omega
    have k12 : 24 * p + 16 - 12 = 24 * p + 4 := by omega
    have k13 : 24 * p + 16 - 13 = 24 * p + 3 := by omega
    have k14 : 24 * p + 16 - 14 = 24 * p + 2 := by omega
    have k15 : 24 * p + 16 - 15 = 24 * p + 1 := by omega
    rw [k1, k2, k3, k4, k5, k6, k7, k8, k9, k10, k11, k12, k13, k14, k15]
    obtain ⟨u0_0, u0_1, u0_2, u0_3, u0_4, u0_5, u0_6, u0_7, u0_8, u0_9, u0_10, u0_11, u0_12, u0_13, u0_14, u0_15, u0_16, u0_17, u0_18, u0_19, u0_20, u0_21, u0_22, u0_23⟩ := A_cf p
    rw [u0_16, u0_15, u0_14, u0_13, u0_12, u0_11, u0_10, u0_9, u0_8, u0_7, u0_6, u0_5, u0_4, u0_3, u0_2, u0_1]
    push_cast
    ring
  · obtain ⟨p, hp⟩ : ∃ p, p = q := ⟨q, rfl⟩
    subst hp
    have k1 : 24 * p + 17 - 1 = 24 * p + 16 := by omega
    have k2 : 24 * p + 17 - 2 = 24 * p + 15 := by omega
    have k3 : 24 * p + 17 - 3 = 24 * p + 14 := by omega
    have k4 : 24 * p + 17 - 4 = 24 * p + 13 := by omega
    have k5 : 24 * p + 17 - 5 = 24 * p + 12 := by omega
    have k6 : 24 * p + 17 - 6 = 24 * p + 11 := by omega
    have k7 : 24 * p + 17 - 7 = 24 * p + 10 := by omega
    have k8 : 24 * p + 17 - 8 = 24 * p + 9 := by omega
    have k9 : 24 * p + 17 - 9 = 24 * p + 8 := by omega
    have k10 : 24 * p + 17 - 10 = 24 * p + 7 := by omega
    have k11 : 24 * p + 17 - 11 = 24 * p + 6 := by omega
    have k12 : 24 * p + 17 - 12 = 24 * p + 5 := by omega
    have k13 : 24 * p + 17 - 13 = 24 * p + 4 := by omega
    have k14 : 24 * p + 17 - 14 = 24 * p + 3 := by omega
    have k15 : 24 * p + 17 - 15 = 24 * p + 2 := by omega
    rw [k1, k2, k3, k4, k5, k6, k7, k8, k9, k10, k11, k12, k13, k14, k15]
    obtain ⟨u0_0, u0_1, u0_2, u0_3, u0_4, u0_5, u0_6, u0_7, u0_8, u0_9, u0_10, u0_11, u0_12, u0_13, u0_14, u0_15, u0_16, u0_17, u0_18, u0_19, u0_20, u0_21, u0_22, u0_23⟩ := A_cf p
    rw [u0_17, u0_16, u0_15, u0_14, u0_13, u0_12, u0_11, u0_10, u0_9, u0_8, u0_7, u0_6, u0_5, u0_4, u0_3, u0_2]
    push_cast
    ring
  · obtain ⟨p, hp⟩ : ∃ p, p = q := ⟨q, rfl⟩
    subst hp
    have k1 : 24 * p + 18 - 1 = 24 * p + 17 := by omega
    have k2 : 24 * p + 18 - 2 = 24 * p + 16 := by omega
    have k3 : 24 * p + 18 - 3 = 24 * p + 15 := by omega
    have k4 : 24 * p + 18 - 4 = 24 * p + 14 := by omega
    have k5 : 24 * p + 18 - 5 = 24 * p + 13 := by omega
    have k6 : 24 * p + 18 - 6 = 24 * p + 12 := by omega
    have k7 : 24 * p + 18 - 7 = 24 * p + 11 := by omega
    have k8 : 24 * p + 18 - 8 = 24 * p + 10 := by omega
    have k9 : 24 * p + 18 - 9 = 24 * p + 9 := by omega
    have k10 : 24 * p + 18 - 10 = 24 * p + 8 := by omega
    have k11 : 24 * p + 18 - 11 = 24 * p + 7 := by omega
    have k12 : 24 * p + 18 - 12 = 24 * p + 6 := by omega
    have k13 : 24 * p + 18 - 13 = 24 * p + 5 := by omega
    have k14 : 24 * p + 18 - 14 = 24 * p + 4 := by omega
    have k15 : 24 * p + 18 - 15 = 24 * p + 3 := by omega
    rw [k1, k2, k3, k4, k5, k6, k7, k8, k9, k10, k11, k12, k13, k14, k15]
    obtain ⟨u0_0, u0_1, u0_2, u0_3, u0_4, u0_5, u0_6, u0_7, u0_8, u0_9, u0_10, u0_11, u0_12, u0_13, u0_14, u0_15, u0_16, u0_17, u0_18, u0_19, u0_20, u0_21, u0_22, u0_23⟩ := A_cf p
    rw [u0_18, u0_17, u0_16, u0_15, u0_14, u0_13, u0_12, u0_11, u0_10, u0_9, u0_8, u0_7, u0_6, u0_5, u0_4, u0_3]
    push_cast
    ring
  · obtain ⟨p, hp⟩ : ∃ p, p = q := ⟨q, rfl⟩
    subst hp
    have k1 : 24 * p + 19 - 1 = 24 * p + 18 := by omega
    have k2 : 24 * p + 19 - 2 = 24 * p + 17 := by omega
    have k3 : 24 * p + 19 - 3 = 24 * p + 16 := by omega
    have k4 : 24 * p + 19 - 4 = 24 * p + 15 := by omega
    have k5 : 24 * p + 19 - 5 = 24 * p + 14 := by omega
    have k6 : 24 * p + 19 - 6 = 24 * p + 13 := by omega
    have k7 : 24 * p + 19 - 7 = 24 * p + 12 := by omega
    have k8 : 24 * p + 19 - 8 = 24 * p + 11 := by omega
    have k9 : 24 * p + 19 - 9 = 24 * p + 10 := by omega
    have k10 : 24 * p + 19 - 10 = 24 * p + 9 := by omega
    have k11 : 24 * p + 19 - 11 = 24 * p + 8 := by omega
    have k12 : 24 * p + 19 - 12 = 24 * p + 7 := by omega
    have k13 : 24 * p + 19 - 13 = 24 * p + 6 := by omega
    have k14 : 24 * p + 19 - 14 = 24 * p + 5 := by omega
    have k15 : 24 * p + 19 - 15 = 24 * p + 4 := by omega
    rw [k1, k2, k3, k4, k5, k6, k7, k8, k9, k10, k11, k12, k13, k14, k15]
    obtain ⟨u0_0, u0_1, u0_2, u0_3, u0_4, u0_5, u0_6, u0_7, u0_8, u0_9, u0_10, u0_11, u0_12, u0_13, u0_14, u0_15, u0_16, u0_17, u0_18, u0_19, u0_20, u0_21, u0_22, u0_23⟩ := A_cf p
    rw [u0_19, u0_18, u0_17, u0_16, u0_15, u0_14, u0_13, u0_12, u0_11, u0_10, u0_9, u0_8, u0_7, u0_6, u0_5, u0_4]
    push_cast
    ring
  · obtain ⟨p, hp⟩ : ∃ p, p = q := ⟨q, rfl⟩
    subst hp
    have k1 : 24 * p + 20 - 1 = 24 * p + 19 := by omega
    have k2 : 24 * p + 20 - 2 = 24 * p + 18 := by omega
    have k3 : 24 * p + 20 - 3 = 24 * p + 17 := by omega
    have k4 : 24 * p + 20 - 4 = 24 * p + 16 := by omega
    have k5 : 24 * p + 20 - 5 = 24 * p + 15 := by omega
    have k6 : 24 * p + 20 - 6 = 24 * p + 14 := by omega
    have k7 : 24 * p + 20 - 7 = 24 * p + 13 := by omega
    have k8 : 24 * p + 20 - 8 = 24 * p + 12 := by omega
    have k9 : 24 * p + 20 - 9 = 24 * p + 11 := by omega
    have k10 : 24 * p + 20 - 10 = 24 * p + 10 := by omega
    have k11 : 24 * p + 20 - 11 = 24 * p + 9 := by omega
    have k12 : 24 * p + 20 - 12 = 24 * p + 8 := by omega
    have k13 : 24 * p + 20 - 13 = 24 * p + 7 := by omega
    have k14 : 24 * p + 20 - 14 = 24 * p + 6 := by omega
    have k15 : 24 * p + 20 - 15 = 24 * p + 5 := by omega
    rw [k1, k2, k3, k4, k5, k6, k7, k8, k9, k10, k11, k12, k13, k14, k15]
    obtain ⟨u0_0, u0_1, u0_2, u0_3, u0_4, u0_5, u0_6, u0_7, u0_8, u0_9, u0_10, u0_11, u0_12, u0_13, u0_14, u0_15, u0_16, u0_17, u0_18, u0_19, u0_20, u0_21, u0_22, u0_23⟩ := A_cf p
    rw [u0_20, u0_19, u0_18, u0_17, u0_16, u0_15, u0_14, u0_13, u0_12, u0_11, u0_10, u0_9, u0_8, u0_7, u0_6, u0_5]
    push_cast
    ring
  · obtain ⟨p, hp⟩ : ∃ p, p = q := ⟨q, rfl⟩
    subst hp
    have k1 : 24 * p + 21 - 1 = 24 * p + 20 := by omega
    have k2 : 24 * p + 21 - 2 = 24 * p + 19 := by omega
    have k3 : 24 * p + 21 - 3 = 24 * p + 18 := by omega
    have k4 : 24 * p + 21 - 4 = 24 * p + 17 := by omega
    have k5 : 24 * p + 21 - 5 = 24 * p + 16 := by omega
    have k6 : 24 * p + 21 - 6 = 24 * p + 15 := by omega
    have k7 : 24 * p + 21 - 7 = 24 * p + 14 := by omega
    have k8 : 24 * p + 21 - 8 = 24 * p + 13 := by omega
    have k9 : 24 * p + 21 - 9 = 24 * p + 12 := by omega
    have k10 : 24 * p + 21 - 10 = 24 * p + 11 := by omega
    have k11 : 24 * p + 21 - 11 = 24 * p + 10 := by omega
    have k12 : 24 * p + 21 - 12 = 24 * p + 9 := by omega
    have k13 : 24 * p + 21 - 13 = 24 * p + 8 := by omega
    have k14 : 24 * p + 21 - 14 = 24 * p + 7 := by omega
    have k15 : 24 * p + 21 - 15 = 24 * p + 6 := by omega
    rw [k1, k2, k3, k4, k5, k6, k7, k8, k9, k10, k11, k12, k13, k14, k15]
    obtain ⟨u0_0, u0_1, u0_2, u0_3, u0_4, u0_5, u0_6, u0_7, u0_8, u0_9, u0_10, u0_11, u0_12, u0_13, u0_14, u0_15, u0_16, u0_17, u0_18, u0_19, u0_20, u0_21, u0_22, u0_23⟩ := A_cf p
    rw [u0_21, u0_20, u0_19, u0_18, u0_17, u0_16, u0_15, u0_14, u0_13, u0_12, u0_11, u0_10, u0_9, u0_8, u0_7, u0_6]
    push_cast
    ring
  · obtain ⟨p, hp⟩ : ∃ p, p = q := ⟨q, rfl⟩
    subst hp
    have k1 : 24 * p + 22 - 1 = 24 * p + 21 := by omega
    have k2 : 24 * p + 22 - 2 = 24 * p + 20 := by omega
    have k3 : 24 * p + 22 - 3 = 24 * p + 19 := by omega
    have k4 : 24 * p + 22 - 4 = 24 * p + 18 := by omega
    have k5 : 24 * p + 22 - 5 = 24 * p + 17 := by omega
    have k6 : 24 * p + 22 - 6 = 24 * p + 16 := by omega
    have k7 : 24 * p + 22 - 7 = 24 * p + 15 := by omega
    have k8 : 24 * p + 22 - 8 = 24 * p + 14 := by omega
    have k9 : 24 * p + 22 - 9 = 24 * p + 13 := by omega
    have k10 : 24 * p + 22 - 10 = 24 * p + 12 := by omega
    have k11 : 24 * p + 22 - 11 = 24 * p + 11 := by omega
    have k12 : 24 * p + 22 - 12 = 24 * p + 10 := by omega
    have k13 : 24 * p + 22 - 13 = 24 * p + 9 := by omega
    have k14 : 24 * p + 22 - 14 = 24 * p + 8 := by omega
    have k15 : 24 * p + 22 - 15 = 24 * p + 7 := by omega
    rw [k1, k2, k3, k4, k5, k6, k7, k8, k9, k10, k11, k12, k13, k14, k15]
    obtain ⟨u0_0, u0_1, u0_2, u0_3, u0_4, u0_5, u0_6, u0_7, u0_8, u0_9, u0_10, u0_11, u0_12, u0_13, u0_14, u0_15, u0_16, u0_17, u0_18, u0_19, u0_20, u0_21, u0_22, u0_23⟩ := A_cf p
    rw [u0_22, u0_21, u0_20, u0_19, u0_18, u0_17, u0_16, u0_15, u0_14, u0_13, u0_12, u0_11, u0_10, u0_9, u0_8, u0_7]
    push_cast
    ring
  · obtain ⟨p, hp⟩ : ∃ p, p = q := ⟨q, rfl⟩
    subst hp
    have k1 : 24 * p + 23 - 1 = 24 * p + 22 := by omega
    have k2 : 24 * p + 23 - 2 = 24 * p + 21 := by omega
    have k3 : 24 * p + 23 - 3 = 24 * p + 20 := by omega
    have k4 : 24 * p + 23 - 4 = 24 * p + 19 := by omega
    have k5 : 24 * p + 23 - 5 = 24 * p + 18 := by omega
    have k6 : 24 * p + 23 - 6 = 24 * p + 17 := by omega
    have k7 : 24 * p + 23 - 7 = 24 * p + 16 := by omega
    have k8 : 24 * p + 23 - 8 = 24 * p + 15 := by omega
    have k9 : 24 * p + 23 - 9 = 24 * p + 14 := by omega
    have k10 : 24 * p + 23 - 10 = 24 * p + 13 := by omega
    have k11 : 24 * p + 23 - 11 = 24 * p + 12 := by omega
    have k12 : 24 * p + 23 - 12 = 24 * p + 11 := by omega
    have k13 : 24 * p + 23 - 13 = 24 * p + 10 := by omega
    have k14 : 24 * p + 23 - 14 = 24 * p + 9 := by omega
    have k15 : 24 * p + 23 - 15 = 24 * p + 8 := by omega
    rw [k1, k2, k3, k4, k5, k6, k7, k8, k9, k10, k11, k12, k13, k14, k15]
    obtain ⟨u0_0, u0_1, u0_2, u0_3, u0_4, u0_5, u0_6, u0_7, u0_8, u0_9, u0_10, u0_11, u0_12, u0_13, u0_14, u0_15, u0_16, u0_17, u0_18, u0_19, u0_20, u0_21, u0_22, u0_23⟩ := A_cf p
    rw [u0_23, u0_22, u0_21, u0_20, u0_19, u0_18, u0_17, u0_16, u0_15, u0_14, u0_13, u0_12, u0_11, u0_10, u0_9, u0_8]
    push_cast
    ring

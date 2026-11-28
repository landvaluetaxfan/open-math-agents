import OMAStatements.S_oeis_a307872
import Mathlib

open Finset

namespace OMA.A307872H
open OMA.S_oeis_a307872

theorem a_eq (n : ℕ) : a n = ∑ k ∈ Icc 1 (n / 3), ((n - k) / 2 + 1 - k) * k := by
  unfold a
  refine Finset.sum_congr rfl (fun k _ => ?_)
  simp [Finset.sum_const, Nat.card_Icc]

theorem two_sum (m : ℕ) : 2 * ∑ k ∈ Icc 1 m, k = m * (m + 1) := by
  induction m with
  | zero => simp
  | succ m ih => rw [Finset.sum_Icc_succ_top (by omega), mul_add, ih]; ring

theorem shift (n : ℕ) :
    a (n + 6) = a n + 3 * ∑ k ∈ Icc 1 (n / 3), k
      + ((n + 6 - (n / 3 + 1)) / 2 + 1 - (n / 3 + 1)) * (n / 3 + 1)
      + ((n + 6 - (n / 3 + 1 + 1)) / 2 + 1 - (n / 3 + 1 + 1)) * (n / 3 + 1 + 1) := by
  rw [a_eq (n + 6), a_eq n, show (n + 6) / 3 = n / 3 + 1 + 1 by omega,
    Finset.sum_Icc_succ_top (show 1 ≤ n / 3 + 1 + 1 by omega),
    Finset.sum_Icc_succ_top (show 1 ≤ n / 3 + 1 by omega)]
  have key : ∑ k ∈ Icc 1 (n / 3), ((n + 6 - k) / 2 + 1 - k) * k
      = ∑ k ∈ Icc 1 (n / 3), ((n - k) / 2 + 1 - k) * k + 3 * ∑ k ∈ Icc 1 (n / 3), k := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun k hk => ?_)
    rw [Finset.mem_Icc] at hk
    have h1 : (n + 6 - k) / 2 + 1 - k = (n - k) / 2 + 1 - k + 3 := by omega
    rw [h1]; ring
  rw [key]

theorem step0 (q : ℕ) (ih : 2 * a (6 * q + 0) = 0 + 1 * q + 3 * q ^ 2 + 4 * q ^ 3) :
    2 * a (6 * (q + 1) + 0) = 0 + 1 * (q + 1) + 3 * (q + 1) ^ 2 + 4 * (q + 1) ^ 3 := by
  have h := shift (6 * q + 0)
  have e0 : (6 * q + 0) / 3 = 2 * q + 0 := by omega
  have t1 : (6 * q + 0 + 6 - ((6 * q + 0) / 3 + 1)) / 2 + 1 - ((6 * q + 0) / 3 + 1) = 2 := by omega
  have t2 : (6 * q + 0 + 6 - ((6 * q + 0) / 3 + 1 + 1)) / 2 + 1 - ((6 * q + 0) / 3 + 1 + 1) = 1 := by omega
  have hS := two_sum (2 * q + 0)
  rw [t1, t2, e0] at h
  rw [show 6 * (q + 1) + 0 = 6 * q + 0 + 6 by ring, h]
  nlinarith [ih, hS]

theorem step1 (q : ℕ) (ih : 2 * a (6 * q + 1) = 0 + 1 * q + 5 * q ^ 2 + 4 * q ^ 3) :
    2 * a (6 * (q + 1) + 1) = 0 + 1 * (q + 1) + 5 * (q + 1) ^ 2 + 4 * (q + 1) ^ 3 := by
  have h := shift (6 * q + 1)
  have e0 : (6 * q + 1) / 3 = 2 * q + 0 := by omega
  have t1 : (6 * q + 1 + 6 - ((6 * q + 1) / 3 + 1)) / 2 + 1 - ((6 * q + 1) / 3 + 1) = 3 := by omega
  have t2 : (6 * q + 1 + 6 - ((6 * q + 1) / 3 + 1 + 1)) / 2 + 1 - ((6 * q + 1) / 3 + 1 + 1) = 1 := by omega
  have hS := two_sum (2 * q + 0)
  rw [t1, t2, e0] at h
  rw [show 6 * (q + 1) + 1 = 6 * q + 1 + 6 by ring, h]
  nlinarith [ih, hS]

theorem step2 (q : ℕ) (ih : 2 * a (6 * q + 2) = 0 + 3 * q + 7 * q ^ 2 + 4 * q ^ 3) :
    2 * a (6 * (q + 1) + 2) = 0 + 3 * (q + 1) + 7 * (q + 1) ^ 2 + 4 * (q + 1) ^ 3 := by
  have h := shift (6 * q + 2)
  have e0 : (6 * q + 2) / 3 = 2 * q + 0 := by omega
  have t1 : (6 * q + 2 + 6 - ((6 * q + 2) / 3 + 1)) / 2 + 1 - ((6 * q + 2) / 3 + 1) = 3 := by omega
  have t2 : (6 * q + 2 + 6 - ((6 * q + 2) / 3 + 1 + 1)) / 2 + 1 - ((6 * q + 2) / 3 + 1 + 1) = 2 := by omega
  have hS := two_sum (2 * q + 0)
  rw [t1, t2, e0] at h
  rw [show 6 * (q + 1) + 2 = 6 * q + 2 + 6 by ring, h]
  nlinarith [ih, hS]

theorem step3 (q : ℕ) (ih : 2 * a (6 * q + 3) = 2 + 7 * q + 9 * q ^ 2 + 4 * q ^ 3) :
    2 * a (6 * (q + 1) + 3) = 2 + 7 * (q + 1) + 9 * (q + 1) ^ 2 + 4 * (q + 1) ^ 3 := by
  have h := shift (6 * q + 3)
  have e0 : (6 * q + 3) / 3 = 2 * q + 1 := by omega
  have t1 : (6 * q + 3 + 6 - ((6 * q + 3) / 3 + 1)) / 2 + 1 - ((6 * q + 3) / 3 + 1) = 2 := by omega
  have t2 : (6 * q + 3 + 6 - ((6 * q + 3) / 3 + 1 + 1)) / 2 + 1 - ((6 * q + 3) / 3 + 1 + 1) = 1 := by omega
  have hS := two_sum (2 * q + 1)
  rw [t1, t2, e0] at h
  rw [show 6 * (q + 1) + 3 = 6 * q + 3 + 6 by ring, h]
  nlinarith [ih, hS]

theorem step4 (q : ℕ) (ih : 2 * a (6 * q + 4) = 2 + 9 * q + 11 * q ^ 2 + 4 * q ^ 3) :
    2 * a (6 * (q + 1) + 4) = 2 + 9 * (q + 1) + 11 * (q + 1) ^ 2 + 4 * (q + 1) ^ 3 := by
  have h := shift (6 * q + 4)
  have e0 : (6 * q + 4) / 3 = 2 * q + 1 := by omega
  have t1 : (6 * q + 4 + 6 - ((6 * q + 4) / 3 + 1)) / 2 + 1 - ((6 * q + 4) / 3 + 1) = 3 := by omega
  have t2 : (6 * q + 4 + 6 - ((6 * q + 4) / 3 + 1 + 1)) / 2 + 1 - ((6 * q + 4) / 3 + 1 + 1) = 1 := by omega
  have hS := two_sum (2 * q + 1)
  rw [t1, t2, e0] at h
  rw [show 6 * (q + 1) + 4 = 6 * q + 4 + 6 by ring, h]
  nlinarith [ih, hS]

theorem step5 (q : ℕ) (ih : 2 * a (6 * q + 5) = 4 + 13 * q + 13 * q ^ 2 + 4 * q ^ 3) :
    2 * a (6 * (q + 1) + 5) = 4 + 13 * (q + 1) + 13 * (q + 1) ^ 2 + 4 * (q + 1) ^ 3 := by
  have h := shift (6 * q + 5)
  have e0 : (6 * q + 5) / 3 = 2 * q + 1 := by omega
  have t1 : (6 * q + 5 + 6 - ((6 * q + 5) / 3 + 1)) / 2 + 1 - ((6 * q + 5) / 3 + 1) = 3 := by omega
  have t2 : (6 * q + 5 + 6 - ((6 * q + 5) / 3 + 1 + 1)) / 2 + 1 - ((6 * q + 5) / 3 + 1 + 1) = 2 := by omega
  have hS := two_sum (2 * q + 1)
  rw [t1, t2, e0] at h
  rw [show 6 * (q + 1) + 5 = 6 * q + 5 + 6 by ring, h]
  nlinarith [ih, hS]

theorem cf (q : ℕ) :
    2 * a (6 * q + 0) = 0 + 1 * q + 3 * q ^ 2 + 4 * q ^ 3 ∧
    2 * a (6 * q + 1) = 0 + 1 * q + 5 * q ^ 2 + 4 * q ^ 3 ∧
    2 * a (6 * q + 2) = 0 + 3 * q + 7 * q ^ 2 + 4 * q ^ 3 ∧
    2 * a (6 * q + 3) = 2 + 7 * q + 9 * q ^ 2 + 4 * q ^ 3 ∧
    2 * a (6 * q + 4) = 2 + 9 * q + 11 * q ^ 2 + 4 * q ^ 3 ∧
    2 * a (6 * q + 5) = 4 + 13 * q + 13 * q ^ 2 + 4 * q ^ 3 := by
  induction q with
  | zero => refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> decide
  | succ q ih =>
    obtain ⟨h0, h1, h2, h3, h4, h5⟩ := ih
    exact ⟨step0 q h0, step1 q h1, step2 q h2, step3 q h3, step4 q h4, step5 q h5⟩

end OMA.A307872H

open OMA.S_oeis_a307872 OMA.A307872H in
theorem OMA.solution : type_of% @OMA.S_oeis_a307872.main := by
  intro n hn
  obtain ⟨q, r, hr, rfl⟩ : ∃ q r, r < 6 ∧ n = 6 * q + r := ⟨n / 6, n % 6, by omega, by omega⟩
  interval_cases r
  · obtain ⟨p, rfl⟩ : ∃ p, q = p + 2 := ⟨q - 2, by omega⟩
    have k1 : 6 * (p + 2) + 0 - 1 = 6 * (p + 1) + 5 := by omega
    have k2 : 6 * (p + 2) + 0 - 2 = 6 * (p + 1) + 4 := by omega
    have k3 : 6 * (p + 2) + 0 - 3 = 6 * (p + 1) + 3 := by omega
    have k4 : 6 * (p + 2) + 0 - 4 = 6 * (p + 1) + 2 := by omega
    have k5 : 6 * (p + 2) + 0 - 5 = 6 * (p + 1) + 1 := by omega
    have k6 : 6 * (p + 2) + 0 - 6 = 6 * (p + 1) + 0 := by omega
    have k7 : 6 * (p + 2) + 0 - 7 = 6 * (p + 0) + 5 := by omega
    have k8 : 6 * (p + 2) + 0 - 8 = 6 * (p + 0) + 4 := by omega
    have k9 : 6 * (p + 2) + 0 - 9 = 6 * (p + 0) + 3 := by omega
    rw [k1, k2, k3, k4, k5, k6, k7, k8, k9]
    obtain ⟨u0_0, u0_1, u0_2, u0_3, u0_4, u0_5⟩ := cf (p + 0)
    obtain ⟨u1_0, u1_1, u1_2, u1_3, u1_4, u1_5⟩ := cf (p + 1)
    obtain ⟨u2_0, u2_1, u2_2, u2_3, u2_4, u2_5⟩ := cf (p + 2)
    zify at u2_0 u1_5 u1_4 u1_3 u1_2 u1_1 u1_0 u0_5 u0_4 u0_3
    linarith [u2_0, u1_5, u1_4, u1_3, u1_2, u1_1, u1_0, u0_5, u0_4, u0_3]
  · obtain ⟨p, rfl⟩ : ∃ p, q = p + 2 := ⟨q - 2, by omega⟩
    have k1 : 6 * (p + 2) + 1 - 1 = 6 * (p + 2) + 0 := by omega
    have k2 : 6 * (p + 2) + 1 - 2 = 6 * (p + 1) + 5 := by omega
    have k3 : 6 * (p + 2) + 1 - 3 = 6 * (p + 1) + 4 := by omega
    have k4 : 6 * (p + 2) + 1 - 4 = 6 * (p + 1) + 3 := by omega
    have k5 : 6 * (p + 2) + 1 - 5 = 6 * (p + 1) + 2 := by omega
    have k6 : 6 * (p + 2) + 1 - 6 = 6 * (p + 1) + 1 := by omega
    have k7 : 6 * (p + 2) + 1 - 7 = 6 * (p + 1) + 0 := by omega
    have k8 : 6 * (p + 2) + 1 - 8 = 6 * (p + 0) + 5 := by omega
    have k9 : 6 * (p + 2) + 1 - 9 = 6 * (p + 0) + 4 := by omega
    rw [k1, k2, k3, k4, k5, k6, k7, k8, k9]
    obtain ⟨u0_0, u0_1, u0_2, u0_3, u0_4, u0_5⟩ := cf (p + 0)
    obtain ⟨u1_0, u1_1, u1_2, u1_3, u1_4, u1_5⟩ := cf (p + 1)
    obtain ⟨u2_0, u2_1, u2_2, u2_3, u2_4, u2_5⟩ := cf (p + 2)
    zify at u2_1 u2_0 u1_5 u1_4 u1_3 u1_2 u1_1 u1_0 u0_5 u0_4
    linarith [u2_1, u2_0, u1_5, u1_4, u1_3, u1_2, u1_1, u1_0, u0_5, u0_4]
  · obtain ⟨p, rfl⟩ : ∃ p, q = p + 2 := ⟨q - 2, by omega⟩
    have k1 : 6 * (p + 2) + 2 - 1 = 6 * (p + 2) + 1 := by omega
    have k2 : 6 * (p + 2) + 2 - 2 = 6 * (p + 2) + 0 := by omega
    have k3 : 6 * (p + 2) + 2 - 3 = 6 * (p + 1) + 5 := by omega
    have k4 : 6 * (p + 2) + 2 - 4 = 6 * (p + 1) + 4 := by omega
    have k5 : 6 * (p + 2) + 2 - 5 = 6 * (p + 1) + 3 := by omega
    have k6 : 6 * (p + 2) + 2 - 6 = 6 * (p + 1) + 2 := by omega
    have k7 : 6 * (p + 2) + 2 - 7 = 6 * (p + 1) + 1 := by omega
    have k8 : 6 * (p + 2) + 2 - 8 = 6 * (p + 1) + 0 := by omega
    have k9 : 6 * (p + 2) + 2 - 9 = 6 * (p + 0) + 5 := by omega
    rw [k1, k2, k3, k4, k5, k6, k7, k8, k9]
    obtain ⟨u0_0, u0_1, u0_2, u0_3, u0_4, u0_5⟩ := cf (p + 0)
    obtain ⟨u1_0, u1_1, u1_2, u1_3, u1_4, u1_5⟩ := cf (p + 1)
    obtain ⟨u2_0, u2_1, u2_2, u2_3, u2_4, u2_5⟩ := cf (p + 2)
    zify at u2_2 u2_1 u2_0 u1_5 u1_4 u1_3 u1_2 u1_1 u1_0 u0_5
    linarith [u2_2, u2_1, u2_0, u1_5, u1_4, u1_3, u1_2, u1_1, u1_0, u0_5]
  · obtain ⟨p, rfl⟩ : ∃ p, q = p + 2 := ⟨q - 2, by omega⟩
    have k1 : 6 * (p + 2) + 3 - 1 = 6 * (p + 2) + 2 := by omega
    have k2 : 6 * (p + 2) + 3 - 2 = 6 * (p + 2) + 1 := by omega
    have k3 : 6 * (p + 2) + 3 - 3 = 6 * (p + 2) + 0 := by omega
    have k4 : 6 * (p + 2) + 3 - 4 = 6 * (p + 1) + 5 := by omega
    have k5 : 6 * (p + 2) + 3 - 5 = 6 * (p + 1) + 4 := by omega
    have k6 : 6 * (p + 2) + 3 - 6 = 6 * (p + 1) + 3 := by omega
    have k7 : 6 * (p + 2) + 3 - 7 = 6 * (p + 1) + 2 := by omega
    have k8 : 6 * (p + 2) + 3 - 8 = 6 * (p + 1) + 1 := by omega
    have k9 : 6 * (p + 2) + 3 - 9 = 6 * (p + 1) + 0 := by omega
    rw [k1, k2, k3, k4, k5, k6, k7, k8, k9]
    obtain ⟨u1_0, u1_1, u1_2, u1_3, u1_4, u1_5⟩ := cf (p + 1)
    obtain ⟨u2_0, u2_1, u2_2, u2_3, u2_4, u2_5⟩ := cf (p + 2)
    zify at u2_3 u2_2 u2_1 u2_0 u1_5 u1_4 u1_3 u1_2 u1_1 u1_0
    linarith [u2_3, u2_2, u2_1, u2_0, u1_5, u1_4, u1_3, u1_2, u1_1, u1_0]
  · obtain ⟨p, rfl⟩ : ∃ p, q = p + 1 := ⟨q - 1, by omega⟩
    have k1 : 6 * (p + 1) + 4 - 1 = 6 * (p + 1) + 3 := by omega
    have k2 : 6 * (p + 1) + 4 - 2 = 6 * (p + 1) + 2 := by omega
    have k3 : 6 * (p + 1) + 4 - 3 = 6 * (p + 1) + 1 := by omega
    have k4 : 6 * (p + 1) + 4 - 4 = 6 * (p + 1) + 0 := by omega
    have k5 : 6 * (p + 1) + 4 - 5 = 6 * (p + 0) + 5 := by omega
    have k6 : 6 * (p + 1) + 4 - 6 = 6 * (p + 0) + 4 := by omega
    have k7 : 6 * (p + 1) + 4 - 7 = 6 * (p + 0) + 3 := by omega
    have k8 : 6 * (p + 1) + 4 - 8 = 6 * (p + 0) + 2 := by omega
    have k9 : 6 * (p + 1) + 4 - 9 = 6 * (p + 0) + 1 := by omega
    rw [k1, k2, k3, k4, k5, k6, k7, k8, k9]
    obtain ⟨u0_0, u0_1, u0_2, u0_3, u0_4, u0_5⟩ := cf (p + 0)
    obtain ⟨u1_0, u1_1, u1_2, u1_3, u1_4, u1_5⟩ := cf (p + 1)
    zify at u1_4 u1_3 u1_2 u1_1 u1_0 u0_5 u0_4 u0_3 u0_2 u0_1
    linarith [u1_4, u1_3, u1_2, u1_1, u1_0, u0_5, u0_4, u0_3, u0_2, u0_1]
  · obtain ⟨p, rfl⟩ : ∃ p, q = p + 1 := ⟨q - 1, by omega⟩
    have k1 : 6 * (p + 1) + 5 - 1 = 6 * (p + 1) + 4 := by omega
    have k2 : 6 * (p + 1) + 5 - 2 = 6 * (p + 1) + 3 := by omega
    have k3 : 6 * (p + 1) + 5 - 3 = 6 * (p + 1) + 2 := by omega
    have k4 : 6 * (p + 1) + 5 - 4 = 6 * (p + 1) + 1 := by omega
    have k5 : 6 * (p + 1) + 5 - 5 = 6 * (p + 1) + 0 := by omega
    have k6 : 6 * (p + 1) + 5 - 6 = 6 * (p + 0) + 5 := by omega
    have k7 : 6 * (p + 1) + 5 - 7 = 6 * (p + 0) + 4 := by omega
    have k8 : 6 * (p + 1) + 5 - 8 = 6 * (p + 0) + 3 := by omega
    have k9 : 6 * (p + 1) + 5 - 9 = 6 * (p + 0) + 2 := by omega
    rw [k1, k2, k3, k4, k5, k6, k7, k8, k9]
    obtain ⟨u0_0, u0_1, u0_2, u0_3, u0_4, u0_5⟩ := cf (p + 0)
    obtain ⟨u1_0, u1_1, u1_2, u1_3, u1_4, u1_5⟩ := cf (p + 1)
    zify at u1_5 u1_4 u1_3 u1_2 u1_1 u1_0 u0_5 u0_4 u0_3 u0_2
    linarith [u1_5, u1_4, u1_3, u1_2, u1_1, u1_0, u0_5, u0_4, u0_3, u0_2]

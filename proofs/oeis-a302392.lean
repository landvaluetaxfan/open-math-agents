import OMAStatements.S_oeis_a302392
import Mathlib

open Finset

namespace OMA.A302392H
open OMA.S_oeis_a302392

def F (N k : ℕ) : ℕ := ∑ i ∈ Icc k ((N - k) / 2), (k % 2 + i % 2 + (N - i - k) % 2)

theorem a_eq (n : ℕ) : a n = ∑ k ∈ Icc 1 n, F (3 * n) k := rfl

theorem icc_range (a : ℕ) (f : ℕ → ℕ) (m : ℕ) :
    ∑ i ∈ Icc a (a + m), f i = ∑ j ∈ range (m + 1), f (a + j) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [show a + (m + 1) = (a + m) + 1 by ring, Finset.sum_Icc_succ_top (by omega), ih,
      Finset.sum_range_succ _ (m + 1)]
    rfl

theorem F_shift (n k : ℕ) (hk : 1 ≤ k) (hkn : k ≤ n) :
    F (3 * n + 12) k = F (3 * n) k + (6 * (k % 2) + 6) := by
  unfold F
  rw [show (3 * n + 12 - k) / 2 = (3 * n - k) / 2 + 1 + 1 + 1 + 1 + 1 + 1 by omega,
    Finset.sum_Icc_succ_top (by omega), Finset.sum_Icc_succ_top (by omega),
    Finset.sum_Icc_succ_top (by omega), Finset.sum_Icc_succ_top (by omega),
    Finset.sum_Icc_succ_top (by omega), Finset.sum_Icc_succ_top (by omega)]
  have h : ∑ i ∈ Icc k ((3 * n - k) / 2), (k % 2 + i % 2 + (3 * n + 12 - i - k) % 2)
      = ∑ i ∈ Icc k ((3 * n - k) / 2), (k % 2 + i % 2 + (3 * n - i - k) % 2) := by
    refine Finset.sum_congr rfl (fun i hi => ?_)
    rw [Finset.mem_Icc] at hi
    have : (3 * n + 12 - i - k) % 2 = (3 * n - i - k) % 2 := by omega
    rw [this]
  rw [h]
  omega

theorem top (n : ℕ) :
    F (3 * n + 12) (n + 3 + 1) + F (3 * n + 12) (n + 2 + 1) + F (3 * n + 12) (n + 1 + 1)
      + F (3 * n + 12) (n + 1) = 18 := by
  unfold F
  rw [show (3 * n + 12 - (n + 3 + 1)) / 2 = (n + 3 + 1) + 0 by omega,
    show (3 * n + 12 - (n + 2 + 1)) / 2 = (n + 2 + 1) + 1 by omega,
    show (3 * n + 12 - (n + 1 + 1)) / 2 = (n + 1 + 1) + 3 by omega,
    show (3 * n + 12 - (n + 1)) / 2 = (n + 1) + 4 by omega]
  simp only [icc_range, Finset.sum_range_succ, Finset.sum_range_zero]
  omega

theorem shift (n : ℕ) : a (n + 4) = a n + (6 * n + 6 * ((n + 1) / 2)) + 18 := by
  have hsum : ∀ m : ℕ, ∑ k ∈ Icc 1 m, (6 * (k % 2) + 6) = 6 * m + 6 * ((m + 1) / 2) := by
    intro m
    induction m with
    | zero => simp
    | succ m ih => rw [Finset.sum_Icc_succ_top (by omega), ih]; omega
  rw [a_eq, a_eq, show 3 * (n + 4) = 3 * n + 12 by ring,
    Finset.sum_Icc_succ_top (by omega), Finset.sum_Icc_succ_top (by omega),
    Finset.sum_Icc_succ_top (by omega), Finset.sum_Icc_succ_top (by omega)]
  have h := top n
  have h2 : ∑ k ∈ Icc 1 n, F (3 * n + 12) k = ∑ k ∈ Icc 1 n, F (3 * n) k + ∑ k ∈ Icc 1 n, (6 * (k % 2) + 6) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun k hk => ?_)
    rw [Finset.mem_Icc] at hk
    exact F_shift n k hk.1 hk.2
  rw [h2, hsum n]
  omega

theorem step0 (q : ℕ) (ih : a (4 * q + 0) = 0 + 0 * q + 18 * q ^ 2) :
    a (4 * (q + 1) + 0) = 0 + 0 * (q + 1) + 18 * (q + 1) ^ 2 := by
  have hs := shift (4 * q + 0)
  rw [show 4 * (q + 1) + 0 = 4 * q + 0 + 4 by ring, hs, ih]
  have e : (4 * q + 0 + 1) / 2 = 2 * q + 0 := by omega
  rw [e]; ring

theorem step1 (q : ℕ) (ih : a (4 * q + 1) = 3 + 12 * q + 18 * q ^ 2) :
    a (4 * (q + 1) + 1) = 3 + 12 * (q + 1) + 18 * (q + 1) ^ 2 := by
  have hs := shift (4 * q + 1)
  rw [show 4 * (q + 1) + 1 = 4 * q + 1 + 4 by ring, hs, ih]
  have e : (4 * q + 1 + 1) / 2 = 2 * q + 1 := by omega
  rw [e]; ring

theorem step2 (q : ℕ) (ih : a (4 * q + 2) = 4 + 18 * q + 18 * q ^ 2) :
    a (4 * (q + 1) + 2) = 4 + 18 * (q + 1) + 18 * (q + 1) ^ 2 := by
  have hs := shift (4 * q + 2)
  rw [show 4 * (q + 1) + 2 = 4 * q + 2 + 4 by ring, hs, ih]
  have e : (4 * q + 2 + 1) / 2 = 2 * q + 1 := by omega
  rw [e]; ring

theorem step3 (q : ℕ) (ih : a (4 * q + 3) = 13 + 30 * q + 18 * q ^ 2) :
    a (4 * (q + 1) + 3) = 13 + 30 * (q + 1) + 18 * (q + 1) ^ 2 := by
  have hs := shift (4 * q + 3)
  rw [show 4 * (q + 1) + 3 = 4 * q + 3 + 4 by ring, hs, ih]
  have e : (4 * q + 3 + 1) / 2 = 2 * q + 2 := by omega
  rw [e]; ring

theorem cf (q : ℕ) :
    a (4 * q + 0) = 0 + 0 * q + 18 * q ^ 2 ∧
    a (4 * q + 1) = 3 + 12 * q + 18 * q ^ 2 ∧
    a (4 * q + 2) = 4 + 18 * q + 18 * q ^ 2 ∧
    a (4 * q + 3) = 13 + 30 * q + 18 * q ^ 2 := by
  induction q with
  | zero => refine ⟨?_, ?_, ?_, ?_⟩ <;> decide
  | succ q ih =>
    obtain ⟨h0, h1, h2, h3⟩ := ih
    exact ⟨step0 q h0, step1 q h1, step2 q h2, step3 q h3⟩

end OMA.A302392H

open OMA.S_oeis_a302392 OMA.A302392H in
theorem OMA.solution : type_of% @OMA.S_oeis_a302392.main := by
  intro n hn
  obtain ⟨q, r, hr, rfl⟩ : ∃ q r, r < 4 ∧ n = 4 * q + r := ⟨n / 4, n % 4, by omega, by omega⟩
  interval_cases r
  · obtain ⟨p, rfl⟩ : ∃ p, q = p + 2 := ⟨q - 2, by omega⟩
    have k1 : 4 * (p + 2) + 0 - 1 = 4 * (p + 1) + 3 := by omega
    have k2 : 4 * (p + 2) + 0 - 2 = 4 * (p + 1) + 2 := by omega
    have k3 : 4 * (p + 2) + 0 - 3 = 4 * (p + 1) + 1 := by omega
    have k4 : 4 * (p + 2) + 0 - 4 = 4 * (p + 1) + 0 := by omega
    have k5 : 4 * (p + 2) + 0 - 5 = 4 * (p + 0) + 3 := by omega
    have k6 : 4 * (p + 2) + 0 - 6 = 4 * (p + 0) + 2 := by omega
    have k7 : 4 * (p + 2) + 0 - 7 = 4 * (p + 0) + 1 := by omega
    rw [k1, k2, k3, k4, k5, k6, k7]
    obtain ⟨u0_0, u0_1, u0_2, u0_3⟩ := cf (p + 0)
    obtain ⟨u1_0, u1_1, u1_2, u1_3⟩ := cf (p + 1)
    obtain ⟨u2_0, u2_1, u2_2, u2_3⟩ := cf (p + 2)
    zify at u2_0 u1_3 u1_2 u1_1 u1_0 u0_3 u0_2 u0_1
    linarith [u2_0, u1_3, u1_2, u1_1, u1_0, u0_3, u0_2, u0_1]
  · obtain ⟨p, rfl⟩ : ∃ p, q = p + 2 := ⟨q - 2, by omega⟩
    have k1 : 4 * (p + 2) + 1 - 1 = 4 * (p + 2) + 0 := by omega
    have k2 : 4 * (p + 2) + 1 - 2 = 4 * (p + 1) + 3 := by omega
    have k3 : 4 * (p + 2) + 1 - 3 = 4 * (p + 1) + 2 := by omega
    have k4 : 4 * (p + 2) + 1 - 4 = 4 * (p + 1) + 1 := by omega
    have k5 : 4 * (p + 2) + 1 - 5 = 4 * (p + 1) + 0 := by omega
    have k6 : 4 * (p + 2) + 1 - 6 = 4 * (p + 0) + 3 := by omega
    have k7 : 4 * (p + 2) + 1 - 7 = 4 * (p + 0) + 2 := by omega
    rw [k1, k2, k3, k4, k5, k6, k7]
    obtain ⟨u0_0, u0_1, u0_2, u0_3⟩ := cf (p + 0)
    obtain ⟨u1_0, u1_1, u1_2, u1_3⟩ := cf (p + 1)
    obtain ⟨u2_0, u2_1, u2_2, u2_3⟩ := cf (p + 2)
    zify at u2_1 u2_0 u1_3 u1_2 u1_1 u1_0 u0_3 u0_2
    linarith [u2_1, u2_0, u1_3, u1_2, u1_1, u1_0, u0_3, u0_2]
  · obtain ⟨p, rfl⟩ : ∃ p, q = p + 2 := ⟨q - 2, by omega⟩
    have k1 : 4 * (p + 2) + 2 - 1 = 4 * (p + 2) + 1 := by omega
    have k2 : 4 * (p + 2) + 2 - 2 = 4 * (p + 2) + 0 := by omega
    have k3 : 4 * (p + 2) + 2 - 3 = 4 * (p + 1) + 3 := by omega
    have k4 : 4 * (p + 2) + 2 - 4 = 4 * (p + 1) + 2 := by omega
    have k5 : 4 * (p + 2) + 2 - 5 = 4 * (p + 1) + 1 := by omega
    have k6 : 4 * (p + 2) + 2 - 6 = 4 * (p + 1) + 0 := by omega
    have k7 : 4 * (p + 2) + 2 - 7 = 4 * (p + 0) + 3 := by omega
    rw [k1, k2, k3, k4, k5, k6, k7]
    obtain ⟨u0_0, u0_1, u0_2, u0_3⟩ := cf (p + 0)
    obtain ⟨u1_0, u1_1, u1_2, u1_3⟩ := cf (p + 1)
    obtain ⟨u2_0, u2_1, u2_2, u2_3⟩ := cf (p + 2)
    zify at u2_2 u2_1 u2_0 u1_3 u1_2 u1_1 u1_0 u0_3
    linarith [u2_2, u2_1, u2_0, u1_3, u1_2, u1_1, u1_0, u0_3]
  · obtain ⟨p, rfl⟩ : ∃ p, q = p + 2 := ⟨q - 2, by omega⟩
    have k1 : 4 * (p + 2) + 3 - 1 = 4 * (p + 2) + 2 := by omega
    have k2 : 4 * (p + 2) + 3 - 2 = 4 * (p + 2) + 1 := by omega
    have k3 : 4 * (p + 2) + 3 - 3 = 4 * (p + 2) + 0 := by omega
    have k4 : 4 * (p + 2) + 3 - 4 = 4 * (p + 1) + 3 := by omega
    have k5 : 4 * (p + 2) + 3 - 5 = 4 * (p + 1) + 2 := by omega
    have k6 : 4 * (p + 2) + 3 - 6 = 4 * (p + 1) + 1 := by omega
    have k7 : 4 * (p + 2) + 3 - 7 = 4 * (p + 1) + 0 := by omega
    rw [k1, k2, k3, k4, k5, k6, k7]
    obtain ⟨u1_0, u1_1, u1_2, u1_3⟩ := cf (p + 1)
    obtain ⟨u2_0, u2_1, u2_2, u2_3⟩ := cf (p + 2)
    zify at u2_3 u2_2 u2_1 u2_0 u1_3 u1_2 u1_1 u1_0
    linarith [u2_3, u2_2, u2_1, u2_0, u1_3, u1_2, u1_1, u1_0]

import OMAStatements.S_oeis_a386829
import Mathlib

open Finset

namespace OMA.ZB

noncomputable def Hh (k d : ℕ) : ℚ :=
  (3 : ℚ) ^ k * 2 ^ d * ((2 * k + 2 * d + 1).factorial : ℚ) /
    ((k.factorial : ℚ) * (d.factorial : ℚ) * ((k + d).factorial : ℚ) * ((k + 2 * d + 1 : ℕ) : ℚ))

noncomputable def R0 (k d : ℚ) : ℚ := (-200*d^4*k - 428*d^3*k^2 - 1408*d^3*k - 342*d^2*k^3 - 2216*d^2*k^2 - 3686*d^2*k - 121*d*k^4 - 1160*d*k^3 - 3763*d*k^2 - 4292*d*k - 16*k^5 - 202*k^4 - 960*k^3 - 2102*k^2 - 1904*k) / (4*(2*d + k + 2)*(2*d + k + 3)*(2*d + k + 4)*(2*d + 2*k + 5))
noncomputable def R1 (k d : ℚ) : ℚ := (-200*d^4*k - 200*d^4 - 428*d^3*k^2 - 1464*d^3*k - 1036*d^3 - 342*d^2*k^3 - 1958*d^2*k^2 - 3552*d^2*k - 1936*d^2 - 121*d*k^4 - 960*d*k^3 - 2769*d*k^2 - 3486*d*k - 1556*d - 16*k^5 - 161*k^4 - 626*k^3 - 1199*k^2 - 1174*k - 456) / (4*(2*d + k + 1)*(2*d + k + 2)*(2*d + k + 3)*(2*d + 2*k + 5))

theorem ptwise (k d : ℕ) :
    2 * ((k : ℚ) + d + 2) * Hh k (d + 2) + (-31 * ((k : ℚ) + d + 2) + 20) * Hh k (d + 1)
      + (-180 * ((k : ℚ) + d + 2) + 90) * Hh k d
      = R1 k d * Hh (k + 1) (d + 1) - R0 k d * Hh k (d + 2) := by
  have a5 : ((2 * k + 2 * (d + 2) + 1).factorial : ℚ)
      = (2 * k + 2 * d + 5) * ((2 * k + 2 * d + 4) * ((2 * k + 2 * d + 3) * ((2 * k + 2 * d + 2)
        * ((2 * k + 2 * d + 1).factorial : ℚ)))) := by
    rw [show 2 * k + 2 * (d + 2) + 1 = (2 * k + 2 * d + 1) + 1 + 1 + 1 + 1 by ring]
    simp only [Nat.factorial_succ]
    push_cast
    ring
  have a5' : ((2 * (k + 1) + 2 * (d + 1) + 1).factorial : ℚ)
      = (2 * k + 2 * d + 5) * ((2 * k + 2 * d + 4) * ((2 * k + 2 * d + 3) * ((2 * k + 2 * d + 2)
        * ((2 * k + 2 * d + 1).factorial : ℚ)))) := by
    rw [show 2 * (k + 1) + 2 * (d + 1) + 1 = (2 * k + 2 * d + 1) + 1 + 1 + 1 + 1 by ring]
    simp only [Nat.factorial_succ]
    push_cast
    ring
  have a3 : ((2 * k + 2 * (d + 1) + 1).factorial : ℚ)
      = (2 * k + 2 * d + 3) * ((2 * k + 2 * d + 2) * ((2 * k + 2 * d + 1).factorial : ℚ)) := by
    rw [show 2 * k + 2 * (d + 1) + 1 = (2 * k + 2 * d + 1) + 1 + 1 by ring]
    simp only [Nat.factorial_succ]
    push_cast
    ring
  have d2 : (((d + 2).factorial : ℕ) : ℚ) = (d + 2) * ((d + 1) * (d.factorial : ℚ)) := by
    simp only [Nat.factorial_succ]; push_cast; ring
  have d1 : (((d + 1).factorial : ℕ) : ℚ) = (d + 1) * (d.factorial : ℚ) := by
    simp only [Nat.factorial_succ]; push_cast; ring
  have k1 : (((k + 1).factorial : ℕ) : ℚ) = (k + 1) * (k.factorial : ℚ) := by
    simp only [Nat.factorial_succ]; push_cast; ring
  have e2 : (((k + (d + 2)).factorial : ℕ) : ℚ) = (k + d + 2) * ((k + d + 1) * ((k + d).factorial : ℚ)) := by
    rw [show k + (d + 2) = (k + d) + 1 + 1 by ring]
    simp only [Nat.factorial_succ]; push_cast; ring
  have e1 : (((k + (d + 1)).factorial : ℕ) : ℚ) = (k + d + 1) * ((k + d).factorial : ℚ) := by
    rw [show k + (d + 1) = (k + d) + 1 by ring]
    simp only [Nat.factorial_succ]; push_cast; ring
  have e2' : (((k + 1 + (d + 1)).factorial : ℕ) : ℚ) = (k + d + 2) * ((k + d + 1) * ((k + d).factorial : ℚ)) := by
    rw [show k + 1 + (d + 1) = (k + d) + 1 + 1 by ring]
    simp only [Nat.factorial_succ]; push_cast; ring
  have hA : ((2 * k + 2 * d + 1).factorial : ℚ) ≠ 0 := by positivity
  have hB : (k.factorial : ℚ) ≠ 0 := by positivity
  have hC : (d.factorial : ℚ) ≠ 0 := by positivity
  have hE : ((k + d).factorial : ℚ) ≠ 0 := by positivity
  unfold Hh R0 R1
  rw [a5, a5', a3, d2, d1, k1, e2, e1, e2']
  push_cast

  have p0 : ((2 * (d : ℚ) + k + 1) : ℚ) ≠ 0 := by positivity
  have p1 : ((2 * (d : ℚ) + k + 2) : ℚ) ≠ 0 := by positivity
  have p2 : ((2 * (d : ℚ) + k + 3) : ℚ) ≠ 0 := by positivity
  have p3 : ((2 * (d : ℚ) + k + 4) : ℚ) ≠ 0 := by positivity
  have p4 : ((2 * (d : ℚ) + 2 * k + 5) : ℚ) ≠ 0 := by positivity
  have p5 : ((2 * (d : ℚ) + k + 5) : ℚ) ≠ 0 := by positivity
  have p6 : ((2 * (d : ℚ) + 2 * k + 7) : ℚ) ≠ 0 := by positivity
  have p7 : (((k : ℚ) + 2 * d + 1) : ℚ) ≠ 0 := by positivity
  have p8 : (((k : ℚ) + 2 * (d + 1) + 1) : ℚ) ≠ 0 := by positivity
  have p9 : (((k : ℚ) + 2 * (d + 2) + 1) : ℚ) ≠ 0 := by positivity
  have p10 : (((k : ℚ) + 1 + 2 * (d + 1) + 1) : ℚ) ≠ 0 := by positivity
  have q1 : (((k : ℚ) + 1) : ℚ) ≠ 0 := by positivity
  have q2 : (((d : ℚ) + 1) : ℚ) ≠ 0 := by positivity
  have q3 : (((d : ℚ) + 2) : ℚ) ≠ 0 := by positivity
  have q4 : (((k : ℚ) + d + 1) : ℚ) ≠ 0 := by positivity
  have q5 : (((k : ℚ) + d + 2) : ℚ) ≠ 0 := by positivity
  field_simp
  ring

theorem R_shift (k d : ℕ) : R0 ((k : ℚ) + 1) (d : ℚ) = R1 (k : ℚ) ((d : ℚ) + 1) := by
  unfold R0 R1
  have p1 : (2 * (d : ℚ) + k + 3) ≠ 0 := by positivity
  have p2 : (2 * (d : ℚ) + k + 4) ≠ 0 := by positivity
  have p3 : (2 * (d : ℚ) + k + 5) ≠ 0 := by positivity
  have p4 : (2 * (d : ℚ) + 2 * k + 7) ≠ 0 := by positivity
  have p5 : (2 * ((d : ℚ) + 1) + k + 1) ≠ 0 := by positivity
  have p6 : (2 * ((d : ℚ) + 1) + k + 2) ≠ 0 := by positivity
  have p7 : (2 * ((d : ℚ) + 1) + k + 3) ≠ 0 := by positivity
  have p8 : (2 * ((d : ℚ) + 1) + 2 * k + 5) ≠ 0 := by positivity
  have p9 : (2 * (d : ℚ) + (k + 1) + 2) ≠ 0 := by positivity
  have p10 : (2 * (d : ℚ) + (k + 1) + 3) ≠ 0 := by positivity
  have p11 : (2 * (d : ℚ) + (k + 1) + 4) ≠ 0 := by positivity
  have p12 : (2 * (d : ℚ) + 2 * (k + 1) + 5) ≠ 0 := by positivity
  field_simp
  ring

noncomputable def Fq (m k : ℕ) : ℚ :=
  if k ≤ m then (3 : ℚ) ^ k * 2 ^ (m - k) * ((2 * m + 1).choose k : ℚ) * ((2 * m - k).choose (m - k) : ℚ) else 0

theorem Fq_eq (k d : ℕ) : Fq (k + d) k = Hh k d := by
  unfold Fq Hh
  rw [if_pos (by omega)]
  have e1 : k + d - k = d := by omega
  have e2 : 2 * (k + d) + 1 - k = k + 2 * d + 1 := by omega
  have e3 : 2 * (k + d) - k = k + 2 * d := by omega
  have e4 : k + 2 * d - d = k + d := by omega
  rw [e1, e3, Nat.cast_choose ℚ (show k ≤ 2 * (k + d) + 1 by omega),
    Nat.cast_choose ℚ (show d ≤ k + 2 * d by omega), e2, e4]
  have f1 : ((k + 2 * d + 1).factorial : ℚ) = ((k : ℚ) + 2 * d + 1) * ((k + 2 * d).factorial : ℚ) := by
    simp only [Nat.factorial_succ]; push_cast; ring
  rw [f1]
  push_cast
  have hA : ((2 * (k + d) + 1).factorial : ℚ) ≠ 0 := by positivity
  have hB : (k.factorial : ℚ) ≠ 0 := by positivity
  have hC : (d.factorial : ℚ) ≠ 0 := by positivity
  have hE : ((k + d).factorial : ℚ) ≠ 0 := by positivity
  have hF : ((k + 2 * d).factorial : ℚ) ≠ 0 := by positivity
  have hG : ((k : ℚ) + 2 * d + 1) ≠ 0 := by positivity
  have hH : (2 * ((k : ℚ) + d) + 1) = 2 * k + 2 * d + 1 := by ring
  field_simp
  ring

noncomputable def S (m : ℕ) : ℚ := ∑ k ∈ range (m + 1), Fq m k

theorem Fq_of_lt (m k : ℕ) (h : m < k) : Fq m k = 0 := by
  unfold Fq; rw [if_neg (by omega)]

theorem Hh_pos (k d : ℕ) : 0 < Hh k d := by
  unfold Hh; positivity

theorem step_d (k d : ℕ) :
    Hh k (d + 1) = (2 * ((2 * (k : ℚ) + 2 * d + 3) * ((2 * k + 2 * d + 2) * ((k : ℚ) + 2 * d + 1))))
      / (((d : ℚ) + 1) * ((k + d + 1) * ((k : ℚ) + 2 * d + 3))) * Hh k d := by
  have a3 : ((2 * k + 2 * (d + 1) + 1).factorial : ℚ)
      = (2 * k + 2 * d + 3) * ((2 * k + 2 * d + 2) * ((2 * k + 2 * d + 1).factorial : ℚ)) := by
    rw [show 2 * k + 2 * (d + 1) + 1 = (2 * k + 2 * d + 1) + 1 + 1 by ring]
    simp only [Nat.factorial_succ]; push_cast; ring
  have d1 : (((d + 1).factorial : ℕ) : ℚ) = (d + 1) * (d.factorial : ℚ) := by
    simp only [Nat.factorial_succ]; push_cast; ring
  have e1 : (((k + (d + 1)).factorial : ℕ) : ℚ) = (k + d + 1) * ((k + d).factorial : ℚ) := by
    rw [show k + (d + 1) = (k + d) + 1 by ring]
    simp only [Nat.factorial_succ]; push_cast; ring
  have hA : ((2 * k + 2 * d + 1).factorial : ℚ) ≠ 0 := by positivity
  have hB : (k.factorial : ℚ) ≠ 0 := by positivity
  have hC : (d.factorial : ℚ) ≠ 0 := by positivity
  have hE : ((k + d).factorial : ℚ) ≠ 0 := by positivity
  unfold Hh
  rw [a3, d1, e1]
  push_cast
  have q1 : ((k : ℚ) + 2 * d + 1) ≠ 0 := by positivity
  have q2 : ((k : ℚ) + 2 * (d + 1) + 1) ≠ 0 := by positivity
  have q3 : ((d : ℚ) + 1) ≠ 0 := by positivity
  have q4 : ((k : ℚ) + d + 1) ≠ 0 := by positivity
  have q5 : ((k : ℚ) + 2 * d + 3) ≠ 0 := by positivity
  field_simp
  ring

theorem step_k (k d : ℕ) :
    Hh (k + 1) d = (3 * ((2 * (k : ℚ) + 2 * d + 3) * ((2 * k + 2 * d + 2) * ((k : ℚ) + 2 * d + 1))))
      / (((k : ℚ) + 1) * ((k + d + 1) * ((k : ℚ) + 2 * d + 2))) * Hh k d := by
  have a3 : ((2 * (k + 1) + 2 * d + 1).factorial : ℚ)
      = (2 * k + 2 * d + 3) * ((2 * k + 2 * d + 2) * ((2 * k + 2 * d + 1).factorial : ℚ)) := by
    rw [show 2 * (k + 1) + 2 * d + 1 = (2 * k + 2 * d + 1) + 1 + 1 by ring]
    simp only [Nat.factorial_succ]; push_cast; ring
  have k1 : (((k + 1).factorial : ℕ) : ℚ) = (k + 1) * (k.factorial : ℚ) := by
    simp only [Nat.factorial_succ]; push_cast; ring
  have e1 : (((k + 1 + d).factorial : ℕ) : ℚ) = (k + d + 1) * ((k + d).factorial : ℚ) := by
    rw [show k + 1 + d = (k + d) + 1 by ring]
    simp only [Nat.factorial_succ]; push_cast; ring
  have hA : ((2 * k + 2 * d + 1).factorial : ℚ) ≠ 0 := by positivity
  have hB : (k.factorial : ℚ) ≠ 0 := by positivity
  have hC : (d.factorial : ℚ) ≠ 0 := by positivity
  have hE : ((k + d).factorial : ℚ) ≠ 0 := by positivity
  unfold Hh
  rw [a3, k1, e1]
  push_cast
  have q1 : ((k : ℚ) + 2 * d + 1) ≠ 0 := by positivity
  have q2 : ((k : ℚ) + 1 + 2 * d + 1) ≠ 0 := by positivity
  have q3 : ((k : ℚ) + 1) ≠ 0 := by positivity
  have q4 : ((k : ℚ) + d + 1) ≠ 0 := by positivity
  have q5 : ((k : ℚ) + 2 * d + 2) ≠ 0 := by positivity
  field_simp
  ring

/-- the boundary identity at k = N + 1 and N + 2 -/
theorem boundary (N : ℕ) :
    R1 N 0 * Hh (N + 1) 1
      + 2 * ((N : ℚ) + 2) * (Hh (N + 1) 1 + Hh (N + 2) 0)
      + (-31 * ((N : ℚ) + 2) + 20) * Hh (N + 1) 0 = 0 := by
  have s1 := step_d (N + 1) 0
  have s2 := step_k (N + 1) 0
  simp only [Nat.zero_add, Nat.cast_zero, mul_zero, add_zero] at s1 s2
  have e : N + 1 + 1 = N + 2 := by ring
  rw [e] at s2
  rw [s1, s2]
  unfold R1
  push_cast
  have hp : 0 < Hh (N + 1) 0 := Hh_pos _ _
  have h1 : ((N : ℚ) + 1) ≠ 0 := by positivity
  have h2 : ((N : ℚ) + 2) ≠ 0 := by positivity
  have h3 : ((N : ℚ) + 3) ≠ 0 := by positivity
  have h4 : ((N : ℚ) + 4) ≠ 0 := by positivity
  have h5 : (2 * (N : ℚ) + 5) ≠ 0 := by positivity
  have h6 : ((N : ℚ) + 1 + 1) ≠ 0 := by positivity
  have h7 : ((N : ℚ) + 1 + 2) ≠ 0 := by positivity
  have h8 : ((N : ℚ) + 1 + 3) ≠ 0 := by positivity
  have h9 : (2 * (N : ℚ) + 2 + 3) ≠ 0 := by positivity
  have h10 : (2 * ((0 : ℚ)) + (N + 1) + 1) ≠ 0 := by positivity
  field_simp
  ring


noncomputable def Gk (N k : ℕ) : ℚ :=
  if k ≤ N then R0 (k : ℚ) ((N - k : ℕ) : ℚ) * Fq (N + 2) k else R1 (N : ℚ) 0 * Fq (N + 2) k

theorem ptwise_sum (N k : ℕ) (hk : k ≤ N) :
    2 * ((N : ℚ) + 2) * Fq (N + 2) k + (-31 * ((N : ℚ) + 2) + 20) * Fq (N + 1) k
      + (-180 * ((N : ℚ) + 2) + 90) * Fq N k = Gk N (k + 1) - Gk N k := by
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
      have hs := R_shift k d
      push_cast at hs ⊢
      rw [hs]
  rw [f2, f1, f0, g0, g1]
  push_cast
  exact ptwise k d

theorem rec_q (N : ℕ) :
    2 * ((N : ℚ) + 2) * S (N + 2) + (-31 * ((N : ℚ) + 2) + 20) * S (N + 1)
      + (-180 * ((N : ℚ) + 2) + 90) * S N = 0 := by
  have hS2 : S (N + 2) = ∑ k ∈ range (N + 1), Fq (N + 2) k + Fq (N + 2) (N + 1) + Fq (N + 2) (N + 2) := by
    unfold S
    rw [Finset.sum_range_succ, Finset.sum_range_succ]
  have hS1 : S (N + 1) = ∑ k ∈ range (N + 1), Fq (N + 1) k + Fq (N + 1) (N + 1) := by
    unfold S
    exact Finset.sum_range_succ _ _
  have hS0 : S N = ∑ k ∈ range (N + 1), Fq N k := rfl
  have htel : ∑ k ∈ range (N + 1),
      (2 * ((N : ℚ) + 2) * Fq (N + 2) k + (-31 * ((N : ℚ) + 2) + 20) * Fq (N + 1) k
        + (-180 * ((N : ℚ) + 2) + 90) * Fq N k)
      = Gk N (N + 1) - Gk N 0 := by
    rw [← Finset.sum_range_sub (fun k => Gk N k) (N + 1)]
    refine Finset.sum_congr rfl (fun k hk => ?_)
    rw [Finset.mem_range] at hk
    exact ptwise_sum N k (by omega)
  have hsplit : ∑ k ∈ range (N + 1),
      (2 * ((N : ℚ) + 2) * Fq (N + 2) k + (-31 * ((N : ℚ) + 2) + 20) * Fq (N + 1) k
        + (-180 * ((N : ℚ) + 2) + 90) * Fq N k)
      = 2 * ((N : ℚ) + 2) * ∑ k ∈ range (N + 1), Fq (N + 2) k
        + (-31 * ((N : ℚ) + 2) + 20) * ∑ k ∈ range (N + 1), Fq (N + 1) k
        + (-180 * ((N : ℚ) + 2) + 90) * ∑ k ∈ range (N + 1), Fq N k := by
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
  have hb := boundary N
  rw [hG0, hGN, hsplit] at htel
  rw [hS2, hS1, hS0, hF1, hF2, hF3]
  linarith [htel, hb]

end OMA.ZB

theorem a_cast (n : ℕ) : ((OMA.S_oeis_a386829.a n : ℕ) : ℚ) = OMA.ZB.S n := by
  unfold OMA.S_oeis_a386829.a OMA.ZB.S
  push_cast
  refine Finset.sum_congr rfl (fun k hk => ?_)
  rw [Finset.mem_range] at hk
  unfold OMA.ZB.Fq
  rw [if_pos (by omega)]

theorem OMA.solution : type_of% @OMA.S_oeis_a386829.main := by
  intro n hn
  obtain ⟨N, rfl⟩ : ∃ N, n = N + 2 := ⟨n - 2, by omega⟩
  rw [show N + 2 - 1 = N + 1 by omega, show N + 2 - 2 = N by omega]
  have hq := OMA.ZB.rec_q N
  have e0 := a_cast (N + 2)
  have e1 := a_cast (N + 1)
  have e2 := a_cast N
  have key : ((2 * ((N + 2 : ℕ) : ℤ) * ((OMA.S_oeis_a386829.a (N + 2) : ℕ) : ℤ)
      + (-31 * ((N + 2 : ℕ) : ℤ) + 20) * ((OMA.S_oeis_a386829.a (N + 1) : ℕ) : ℤ)
      + 90 * (-2 * ((N + 2 : ℕ) : ℤ) + 1) * ((OMA.S_oeis_a386829.a N : ℕ) : ℤ) : ℤ) : ℚ) = 0 := by
    push_cast
    rw [e0, e1, e2]
    linarith [hq]
  exact_mod_cast key

import OMAReductions.R_Erdos396_erdos_396_R1_H2_R3_H2_R3

-- Step Erdos396.erdos_396.R1.H2.R3.H2.R3.H2: hypothesis H2 of reduction Erdos396.erdos_396.R1.H2.R3.H2.R3
-- Credit: @landvaluetaxfan
-- The two sides are equal termwise, not merely ordered. Put m = p ^ j and write
-- n = m * (n / m) + n % m. Then
--   2 * n = 2 * m * (n / m) + 2 * (n % m),
-- so (2 * n) / m = 2 * (n / m) + (2 * (n % m)) / m and the j-th summand is (2 * (n % m)) / m.
-- Since n % m < m, we have 2 * (n % m) < 2 * m, so that quotient is 0 or 1, and it is 1
-- exactly when m <= 2 * (n % m) -- which is the filter predicate. The sum of the indicators
-- is the cardinality of the filter, so the inequality holds with equality for every p and n.

open Finset

lemma erdos396_h2_term (n m : ℕ) (hm : 0 < m) :
    (2 * n) / m - 2 * (n / m) = if m ≤ 2 * (n % m) then 1 else 0 := by
  have h0 : m * (n / m) + n % m = n := Nat.div_add_mod n m
  have h1 : 2 * (m * (n / m) + n % m) = m * (2 * (n / m)) + 2 * (n % m) := by ring
  rw [h0] at h1
  have h2 : (2 * n) / m = 2 * (n / m) + (2 * (n % m)) / m := by
    rw [h1, add_comm, Nat.add_mul_div_left _ _ hm]
    exact Nat.add_comm _ _
  have h3 : (2 * n) / m - 2 * (n / m) = (2 * (n % m)) / m := by
    rw [h2, Nat.add_sub_cancel_left]
  rw [h3]
  have hr : n % m < m := Nat.mod_lt n hm
  split_ifs with hle
  · have heq : 2 * (n % m) = (2 * (n % m) - m) + m * 1 := by omega
    rw [heq, Nat.add_mul_div_left _ _ hm, Nat.div_eq_of_lt (by omega)]
  · exact Nat.div_eq_of_lt (by omega)

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R1_H2_R3_H2_R3.H2 := by
  intro p n hp
  have hcard :
      ((Icc 1 (Nat.log p (2 * n))).filter (fun j => p ^ j ≤ 2 * (n % p ^ j))).card
        = ∑ j ∈ Icc 1 (Nat.log p (2 * n)),
            (if p ^ j ≤ 2 * (n % p ^ j) then 1 else 0) := by
    rw [Finset.card_eq_sum_ones, Finset.sum_filter]
  rw [hcard]
  exact Finset.sum_le_sum (fun j _ => le_of_eq (erdos396_h2_term n (p ^ j) (pow_pos hp.pos j)))

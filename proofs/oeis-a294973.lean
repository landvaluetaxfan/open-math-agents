import OMAStatements.S_oeis_a294973
import Mathlib

open PowerSeries OMA.S_oeis_a294973 in
theorem OMA.solution : type_of% @OMA.S_oeis_a294973.main := by
  have tcv : ∀ k j, tailCoeff (4 * k + j) = tailCoeff j := by
    intro k j
    simp only [tailCoeff, Nat.mul_add_mod]
  have hrec : ∀ m, (q (m + 8) : ℤ) = 254 * (q (m + 4) : ℤ) - (q m : ℤ) := by
    intro m
    obtain ⟨k, r, hr, rfl⟩ : ∃ k r, r < 4 ∧ m = 4 * k + r :=
      ⟨m / 4, m % 4, Nat.mod_lt _ (by norm_num), (Nat.div_add_mod m 4).symm⟩
    interval_cases r <;> simp only [q, add_assoc, tcv] <;> simp [tailCoeff] <;> push_cast <;> ring
  refine ⟨?_, ?_⟩
  · intro n hn
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 8 := ⟨n - 8, by omega⟩
    rw [hrec m, show m + 8 - 4 = m + 4 by omega, show m + 8 - 8 = m by omega]
  · rw [show ((1 - 16 * X ^ 2 + X ^ 4) * (1 + 16 * X ^ 2 + X ^ 4) : ℤ⟦X⟧) =
        1 - C 254 * X ^ 4 + X ^ 8 by rw [map_ofNat]; ring,
      show ((1 + 3 * X - X ^ 2) * (1 + 32 * X ^ 2 + X ^ 4) : ℤ⟦X⟧) =
        1 + C 3 * X + C 31 * X ^ 2 + C 96 * X ^ 3 - C 31 * X ^ 4 + C 3 * X ^ 5 - X ^ 6 by
        simp only [map_ofNat]; ring]
    rw [mul_comm]
    ext n
    simp only [sub_mul, add_mul, one_mul, mul_assoc, map_add, map_sub, coeff_C_mul, coeff_X_pow_mul', coeff_mk, coeff_X_pow, coeff_X, coeff_one]
    rcases n with _ | _ | _ | _ | _ | _ | _ | _ | m
    iterate 8 simp [q, tailCoeff]
    rw [if_pos (by omega), if_pos (by omega), show m + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 - 4 = m + 4 by omega,
      show m + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 - 8 = m by omega, show m + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 = m + 8 from rfl, hrec m]
    simp

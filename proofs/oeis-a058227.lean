import OMAStatements.S_oeis_a058227

/-!
# OEIS A058227: Irvine's closed form

`a n = 4 * ∑ k ∈ Icc 1 n, k * (2^k - 1)`. The entry conjectures
`a n = (8n - 8) * 2^n - 2n^2 - 2n + 8` and the one-step recurrence `a n = a (n-1) + 4n(2^n - 1)`.

The sum is handled by its one-step recurrence (`sum_Icc_succ_top`); the closed form then follows by
induction, and the stated recurrence is that same step equation re-indexed. Everything is integer
algebra: no analysis, no computation over the graph.
-/

open Finset
open scoped BigOperators

namespace OMA

/-- The defining sum satisfies `a (n + 1) = a n + 4 (n + 1) (2 ^ (n + 1) - 1)`. -/
private lemma a_succ (n : ℕ) :
    OMA.S_oeis_a058227.a (n + 1) =
      OMA.S_oeis_a058227.a n + 4 * (n + 1) * (2 ^ (n + 1) - 1) := by
  unfold OMA.S_oeis_a058227.a
  rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ n + 1)]
  ring

theorem solution : type_of% @OMA.S_oeis_a058227.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro n
    induction n with
    | zero => simp [OMA.S_oeis_a058227.a]
    | succ n ih =>
      rw [a_succ n]
      have hc : (((OMA.S_oeis_a058227.a n + 4 * (n + 1) * (2 ^ (n + 1) - 1)) : ℕ) : ℤ) =
          (OMA.S_oeis_a058227.a n : ℤ) + 4 * ((n : ℤ) + 1) * ((2 : ℤ) ^ (n + 1) - 1) := by
        push_cast
        rw [Nat.cast_sub (Nat.one_le_two_pow (n := n + 1))]
        push_cast
        ring
      rw [hc, ih, pow_succ]
      push_cast
      ring
  · simp [OMA.S_oeis_a058227.a]
  · intro n hn
    have h := a_succ (n - 1)
    rwa [Nat.sub_add_cancel hn] at h

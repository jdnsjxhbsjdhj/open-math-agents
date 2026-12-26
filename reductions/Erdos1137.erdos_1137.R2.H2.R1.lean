import OMAReductions.R_Erdos1137_erdos_1137_R2

/-!
A pair of large adjacent gaps must have a single gap somewhere up to
its right endpoint that dominates the smaller gap by any prescribed factor.
For pairs below the threshold, one fixed gap from unboundedness suffices.
-/

namespace OMA.R_Erdos1137_erdos_1137_R2_H2_R1

open Finset

/-- Unboundedness of prime gaps, obtainable from factorial blocks of composites. -/
def H1 : Prop :=
  ∀ B : ℕ, ∃ j : ℕ, B ≤ primeGap j

/-- For each scale factor, sufficiently large gaps without a dominating
witness in the prefix cannot occur at two consecutive indices. -/
def H2 : Prop :=
  ∀ M : ℕ, ∃ B : ℕ, ∀ n : ℕ, B ≤ primeGap n → B ≤ primeGap (n - 1) →
    ∃ j : ℕ, j ≤ n ∧ M * min (primeGap n) (primeGap (n - 1)) ≤ primeGap j

theorem main : H1 → H2 → OMA.R_Erdos1137_erdos_1137_R2.H2 := by
  intro unbounded pairs M
  obtain ⟨B, hB⟩ := pairs M
  obtain ⟨k, hk⟩ := unbounded (M * B)
  refine ⟨k + 1, ?_⟩
  intro x hx
  let G := (range x).sup primeGap
  have bound (i : ℕ) (hi : i < x) : primeGap i ≤ G :=
    le_sup (f := primeGap) (mem_range.mpr hi)
  obtain ⟨n, hn, he⟩ := exists_mem_eq_sup (s := range x)
    (show (range x).Nonempty from ⟨k, mem_range.mpr hx⟩)
    (fun i : ℕ ↦ primeGap i * primeGap (i - 1))
  rw [he, pow_two]
  have hn' := mem_range.mp hn
  have small : M * min (primeGap n) (primeGap (n - 1)) ≤ G := by
    by_cases h : B ≤ min (primeGap n) (primeGap (n - 1))
    · obtain ⟨j, hj, hdom⟩ := hB n (le_min_iff.mp h).1 (le_min_iff.mp h).2
      exact hdom.trans (bound j (lt_of_le_of_lt hj hn'))
    · exact (Nat.mul_le_mul_left M (le_of_not_ge h)).trans (hk.trans (bound k hx))
  have large : max (primeGap n) (primeGap (n - 1)) ≤ G :=
    max_le (bound n hn') (bound (n - 1) (by omega))
  rw [← min_mul_max (primeGap n) (primeGap (n - 1)), ← mul_assoc]
  exact Nat.mul_le_mul small large

end OMA.R_Erdos1137_erdos_1137_R2_H2_R1

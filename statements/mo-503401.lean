import Mathlib

/-!
# The one-vertex quiver model of the Mukai flop: two stability chambers over the rank one nilpotents

Source: https://mathoverflow.net/questions/503401
Credit: @Kay0k1

The post asks for a simplest framed doubled quiver for which two choices of the stability
parameter give two different smooth Nakajima quiver varieties resolving the same singularity. The
standard answer is one vertex with V of dimension 1 and W of dimension n: the data are a covector
i and a vector j, the moment map is the pairing of i and j, the group scales (i, j) to
(t i, t^-1 j), and the two chambers impose i nonzero or j nonzero, giving the cotangent bundle of
projective space and of the dual projective space. Main proves the algebra of this model: on the
zero level of the moment map the invariant matrix j i is square zero with trace zero; it is
invariant under the scaling; over the zero matrix the first chamber forces j = 0 and the second
forces i = 0 (the two different exceptional projective spaces); and away from the zero matrix both
stability conditions hold and the fibre is a single orbit of the scaling group, so the two
quotients agree there.
Scope: the explicit orbit and fibre computation only. The quotient varieties, their smoothness and
the statement that the two resolutions are not isomorphic over the base are not formalized.
Partial fit, flagged.
-/

namespace OMA.S_mo_503401

/-- The invariant matrix j i of the pair (i, j). -/
def inv {K : Type} [Field K] {n : ℕ} (i j : Fin n → K) : Matrix (Fin n) (Fin n) K :=
  Matrix.of fun a b => j a * i b

theorem main :
    ∀ (K : Type) [Field K] (n : ℕ) (i j i' j' : Fin n → K),
      (∑ k, i k * j k = 0 → inv i j * inv i j = 0 ∧ Matrix.trace (inv i j) = 0) ∧
      (∀ t : K, t ≠ 0 → inv (fun b => t * i b) (fun a => t⁻¹ * j a) = inv i j) ∧
      (inv i j = 0 → i ≠ 0 → j = 0) ∧
      (inv i j = 0 → j ≠ 0 → i = 0) ∧
      (inv i j ≠ 0 → i ≠ 0 ∧ j ≠ 0) ∧
      (inv i j ≠ 0 → inv i' j' = inv i j →
        ∃ t : K, t ≠ 0 ∧ (∀ b, i' b = t * i b) ∧ (∀ a, j' a = t⁻¹ * j a)) := by
  sorry

end OMA.S_mo_503401

import Mathlib

/-!
# Why ℓ-adic coefficients: no rational, real or p-adic two dimensional H¹ in characteristic p

Source: https://mathoverflow.net/questions/68143

The question asks why Springer and Deligne-Lusztig, working with varieties in characteristic `p`, must use cohomology with
coefficients in `ℚ_ℓ`. The classical reason is an observation of Serre. Let `p` be a prime with `p % 4 = 3`, and let `E` be the
elliptic curve `y² = x³ - x` in characteristic `p`. It has the automorphism `i : (x, y) ↦ (-x, √-1 y)` and the Frobenius
endomorphism `φ : (x, y) ↦ (x^p, y^p)`, with `i² = -1`, `φ² = -p` and `φ i = - i φ`. So `End E` contains the ring
`ℤ + ℤ i + ℤ φ + ℤ i φ`, which is `FrobeniusOrder p` below. A cohomology theory with coefficients in a field `K` of characteristic
zero, in which `H¹` of an elliptic curve has dimension 2, makes this ring act on `K²`.

`main` states that there is no such action for `K = ℚ`, for `K = ℝ`, or for `K = ℚ_p`, and that there is one for `K = ℚ_ℓ` for every
prime `ℓ ≠ p`.

The facts about `E` quoted above are the motivation, and are not part of the formal statement. The ring is commonly made to act on
the right of `H¹`, which is contravariant; this makes no difference, since quaternion conjugation identifies the ring with its
opposite.
-/

namespace OMA.S_mo_68143

open Quaternion

/-- The ring `ℤ + ℤ i + ℤ φ + ℤ i φ` with `i² = -1`, `φ² = -p`, `φ i = - i φ`. -/
abbrev FrobeniusOrder (p : ℕ) := ℍ[ℤ, -1, 0, -(p : ℤ)]

/-- `FrobeniusOrder p` acts by `K`-linear maps on the two dimensional vector space `K²`, with `1` acting as the identity. -/
def ActsOnPlane (p : ℕ) (K : Type) [Field K] : Prop :=
  Nonempty (FrobeniusOrder p →+* Module.End K (Fin 2 → K))

theorem main : ∀ (p : ℕ) [Fact p.Prime], p % 4 = 3 →
    ¬ ActsOnPlane p ℚ ∧ ¬ ActsOnPlane p ℝ ∧ ¬ ActsOnPlane p ℚ_[p] ∧
      ∀ (l : ℕ) [Fact l.Prime], l ≠ p → ActsOnPlane p ℚ_[l] := by
  sorry

end OMA.S_mo_68143

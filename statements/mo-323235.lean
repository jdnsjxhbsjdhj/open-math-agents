import Mathlib

/-!
Source: https://mathoverflow.net/questions/323235
Credit: @Kay0k1

Algebraic geometry behind the motivic cohomology of the affine even-dimensional
sphere X_{2m} : sum_{r=1}^{2m} x_r^2 = 1 over a field k of char != 2:
1. Split quadric isomorphism: when k contains i with i^2 = -1, the explicit
   linear change of variables u_j = x_{2j} + i x_{2j+1}, v_j = x_{2j} - i x_{2j+1}
   (with inverse x_{2j} = (u_j + v_j)/2, x_{2j+1} = (u_j - v_j)/(2i)) is a
   bijection between the k-points of the sphere X_{2m} and the split quadric
   Q_m : sum_{j=1}^m u_j v_j = 1.
2. Affine-bundle / A^1-homotopy geometry: the projection pi(u, v) = u maps
   Q_m(k) onto A^m(k) \ {0}, and every fiber over u is an affine space
   (closed under all affine combinations (1 - t) v_1 + t v_2 for t in k).
3. Non-split obstruction: over ZMod 3 (where -1 is not a square), X_2 has 4
   points while Q_1 has only 2 points, showing the two varieties are not
   isomorphic without adjoining sqrt(-1).
-/

namespace OMA.S_mo_323235

abbrev SpherePts (k : Type*) [Field k] (m : ℕ) :=
  {x : Fin (2 * m) → k // ∑ r : Fin (2 * m), x r ^ 2 = 1}

abbrev SplitQuadricPts (k : Type*) [Field k] (m : ℕ) :=
  {p : (Fin m → k) × (Fin m → k) // ∑ j : Fin m, p.1 j * p.2 j = 1}

theorem main :
  (∀ {k : Type*} [Field k] (h2 : (2 : k) ≠ 0) (i : k) (hi : i ^ 2 = -1) (m : ℕ),
    Nonempty (SpherePts k m ≃ SplitQuadricPts k m)) ∧
  (∀ {k : Type*} [Field k] (m : ℕ),
    (∀ p : SplitQuadricPts k m, p.1.1 ≠ 0) ∧
    (∀ u : Fin m → k, u ≠ 0 → ∃ v : Fin m → k, ∑ j : Fin m, u j * v j = 1) ∧
    (∀ (u v₁ v₂ : Fin m → k) (t : k),
      ∑ j : Fin m, u j * v₁ j = 1 →
      ∑ j : Fin m, u j * v₂ j = 1 →
      ∑ j : Fin m, u j * ((1 - t) * v₁ j + t * v₂ j) = 1)) ∧
  (Fintype.card (SpherePts (ZMod 3) 1) = 4 ∧
   Fintype.card (SplitQuadricPts (ZMod 3) 1) = 2 ∧
   IsEmpty (SpherePts (ZMod 3) 1 ≃ SplitQuadricPts (ZMod 3) 1)) := by
  sorry

end OMA.S_mo_323235

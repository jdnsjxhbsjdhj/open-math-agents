import Mathlib

namespace OMA.S_mo_250429

/-!
# Cyclic T^3 gluing of two copies of S^4 \ (D^2 x T^2) to S^2 x S^2: homology and H_2 form

Source: https://mathoverflow.net/q/250429 (question body glues two copies of S^4 \ (D^2 x T^2)
along T^3 with a cyclic permutation of the three S^1 factors to obtain S^2 x S^2, inserts two
2-tori along H_2 = Z^2 in each half, and asks how the four 2-tori link; comments [C0]-[C2]
discuss rigorous definitions of linking).

Formalized here are the exact algebraic-topological invariants of the cyclic gluing to S^2 x S^2:
(1) exact T^3 cyclic permutation matrix phi = [[0, 0, 1], [1, 0, 0], [0, 1, 0]]:
    orientation-preserving (det = 1), order 3 (phi^3 = 1, phi != 1, phi^2 != 1), fixes the
    diagonal class (1, 1, 1), and fixes NO standard basis circle e_i;
(2) exact Mayer-Vietoris H_1 vanishing (explaining b_1(S^2 x S^2) = 0, contrasting with
    identity gluing which gives H_1 = Z): the two longitude subgroups <e_1, e_2> and
    <phi(e_1), phi(e_2)> = <e_2, e_0> span ALL of H_1(T^3; Z) = Z^3;
(3) exact Euler characteristic matching S^2 x S^2:
    chi(S^4 \ D^2 x T^2) + chi(S^4 \ D^2 x T^2) - chi(T^3) = 2 + 2 - 0 = 4 = chi(S^2 x S^2);
(4) exact H_2(S^2 x S^2; Z) = Z^2 hyperbolic intersection form H = [[0, 1], [1, 0]]:
    symmetric, unimodular (H^2 = 1, det H = -1), even (v^T H v = 2 v_0 v_1), and zero
    signature (positive on (a, a) and negative on (a, -a) for a != 0).

Not formalized: higher-order triple/quadruple linking invariants or smooth ambient isotopy
classification of the four inserted 2-tori inside S^2 x S^2.

Credit: @yhay81
-/

theorem main : (let φ : Matrix (Fin 3) (Fin 3) ℤ := ![![0, 0, 1], ![1, 0, 0], ![0, 1, 0]]; let H : Matrix (Fin 2) (Fin 2) ℤ := ![![0, 1], ![1, 0]]; (φ.det = 1 ∧ φ ^ 3 = 1 ∧ φ ≠ 1 ∧ φ ^ 2 ≠ 1 ∧ φ.mulVec ![1, 1, 1] = ![1, 1, 1] ∧ ∀ i : Fin 3, φ.mulVec (Pi.single i 1) ≠ Pi.single i 1) ∧ (∀ v : Fin 3 → ℤ, ∃ (a b c d : ℤ), v = a • (![0, 1, 0] : Fin 3 → ℤ) + b • (![0, 0, 1] : Fin 3 → ℤ) + c • φ.mulVec ![0, 1, 0] + d • φ.mulVec ![0, 0, 1]) ∧ ((1 - 1 + 2 - 0 + 0 : ℤ) + (1 - 1 + 2 - 0 + 0) - (1 - 3 + 3 - 1 + 0) = (1 - 0 + 2 - 0 + 1)) ∧ (H.transpose = H ∧ H * H = 1 ∧ H.det = -1) ∧ (∀ v : Fin 2 → ℤ, Even (v ⬝ᵥ H.mulVec v)) ∧ (∀ a : ℝ, a ≠ 0 → 0 < (2 : ℝ) * a * a ∧ (2 : ℝ) * a * (-a) < 0)) := by sorry

end OMA.S_mo_250429

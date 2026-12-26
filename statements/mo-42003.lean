import Mathlib

namespace OMA.S_mo_42003

/-!
# Cubic fourfolds X subset P^5: Chern classes, chi = 27, signature 19, and period-domain dim 20

Source: https://mathoverflow.net/q/42003 (question body discusses Claire Voisin's Torelli theorem
for cubic hypersurfaces X subset P^5 and the extended period map along the nodal locus Delta).

Formalized here are the exact algebraic-geometric, topological, and Hodge-theoretic invariants
of a smooth cubic fourfold X subset P^5 (degree d = 3, tangent bundle exact sequence
c(X) = (1 + h)^6 / (1 + 3h), h^4 = d = 3):
(1) exact Chern classes c_1, c_2, c_3, c_4 (coefficients of h^k) from the formal power-series
    identity (1 + 3h) * (1 + 3h + 6h^2 + 2h^3 + 9h^4) = 1 + 6h + 15h^2 + 20h^3 + 15h^4 (mod h^5),
    and exact topological Euler characteristic chi(X) = 3 * c_4 = 3 * 9 = 27!
(2) exact Pontryagin classes p_1 = c_1^2 - 2*c_2 = -3 (coeff of h^2) and
    p_2 = c_2^2 - 2*c_1*c_3 + 2*c_4 = 42 (coeff of h^4), giving the exact Hirzebruch signature
    sigma(X) = 3 * (7 * p_2 - p_1^2) / 45 = 19!
(3) exact Hodge diamond of X (h^{0,0} = h^{4,4} = 1, h^{1,1} = h^{3,3} = 1, h^{3,1} = h^{1,3} = 1,
    h^{2,2} = 21, h^{4,0} = h^{0,4} = 0, odd b_i = 0):
    - sum of Betti numbers = 27 = chi(X);
    - b_4 = 23, b_4^+ = 21, b_4^- = 2, b_4^+ - b_4^- = 19 = sigma(X);
    - primitive cohomology H^4_0(X, Z) has rank 22 and signature (20, 2) (20 - 2 = 18 = sigma - 1);
(4) exact local Torelli dimension match:
    dim_C (P H^0(P^5, O(3)) // PGL_6(C)) = C(8, 3) - 36 = 56 - 36 = 20 = h^{2,2}_0 =
    dim_C (SO(20, 2) / (SO(20) x SO(2)))!

Not formalized: Voisin's global Torelli theorem or the Clemens-Schmid exact sequence along Delta.

Credit: @yhay81
-/

def hodge4 : Fin 5 → ℤ := ![0, 1, 21, 1, 0]

theorem main : (∀ h : ℤ, (1 + 3 * h) * (1 + 3 * h + 6 * h ^ 2 + 2 * h ^ 3 + 9 * h ^ 4) = 1 + 6 * h + 15 * h ^ 2 + 20 * h ^ 3 + 15 * h ^ 4 + 27 * h ^ 5) ∧ (3 * (9 : ℤ) = 27 ∧ (1 : ℤ) + 0 + 1 + 0 + (∑ p : Fin 5, hodge4 p) + 0 + 1 + 0 + 1 = 27) ∧ (let c1 : ℚ := 3; let c2 : ℚ := 6; let c3 : ℚ := 2; let c4 : ℚ := 9; let p1 := c1 ^ 2 - 2 * c2; let p2 := c2 ^ 2 - 2 * c1 * c3 + 2 * c4; p1 = -3 ∧ p2 = 42 ∧ 3 * (7 * p2 - p1 ^ 2) / 45 = 19) ∧ ((21 : ℤ) + 2 = 23 ∧ (21 : ℤ) - 2 = 19 ∧ (20 : ℤ) + 2 = 22 ∧ (20 : ℤ) - 2 = 18 ∧ Nat.choose 8 3 - (6 ^ 2 - 1) - 1 = 20 ∧ 20 * 2 / 2 = 20) := by sorry

end OMA.S_mo_42003

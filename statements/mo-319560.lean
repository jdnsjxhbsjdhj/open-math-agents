import Mathlib

namespace OMA.S_mo_319560

/-!
# Singly branched covers of genus-g curves, Riemann-Hurwitz, and PSL_2(R) uniformization

Source: https://mathoverflow.net/q/319560 (question body considers a curve X = H / Gamma_X
of genus g >= 2 and two degree-n covers Y_{P_1} = H / Gamma_1 and Y_{P_2} = H / Gamma_2
singly branched at P_1 != P_2, asking about the relation among Gamma_X, Gamma_1, Gamma_2).

Formalized here are the exact group-theoretic, Riemann-Hurwitz, and hyperbolic-geometry results:
(1) exact monodromy parity constraint for a singly branched cover: every product of commutators
    in the symmetric group S_n is an even permutation (sign = 1), so a totally ramified single
    branch point (n-cycle, sign = (-1)^{n-1}) requires n to be odd;
(2) exact Riemann-Hurwitz genus formula for a degree-n singly branched cover with total
    ramification contribution r = sum(e_i - 1) even (0 <= r <= n - 1) over genus g >= 2:
    g' = n (g - 1) + 1 + r / 2 satisfies 2 g' - 2 = n (2 g - 2) + r, g' >= g >= 2, and
    strictly exceeds the unbranched cover genus when r > 0 (so the hyperbolic area
    4 pi (g' - 1) strictly exceeds n * 4 pi (g - 1));
(3) exact PSL_2(R) hyperbolic isometry property on the upper half-plane H = {z in C : Im z > 0}:
    for a, b, c, d in R with a d - b c = 1, we have c z + d != 0,
    Im((a z + b) / (c z + d)) = Im z / ||c z + d||^2 > 0, and (-a, -b, -c, -d) induces the
    exact same Mobius transformation as (a, b, c, d).

Not formalized: Fulton's topological identification of Y_{P_1} and Y_{P_2} or the exact
commensurability class comparison between Gamma_1 and Gamma_2 in PSL_2(R).

Credit: @yhay81
-/

theorem main : (∀ (n : ℕ) (L : List (Equiv.Perm (Fin n) × Equiv.Perm (Fin n))), Equiv.Perm.sign ((L.map (fun p => p.1 * p.2 * p.1⁻¹ * p.2⁻¹)).prod) = 1) ∧ (∀ (g n r : ℕ), 2 ≤ g → 1 ≤ n → Even r → (let g' := n * (g - 1) + 1 + r / 2; 2 * (g' : ℤ) - 2 = (n : ℤ) * (2 * (g : ℤ) - 2) + (r : ℤ) ∧ g ≤ g' ∧ (0 < r → (n : ℝ) * (4 * Real.pi * ((g : ℝ) - 1)) < 4 * Real.pi * ((g' : ℝ) - 1)))) ∧ (∀ (a b c d : ℝ) (z : ℂ), a * d - b * c = 1 → 0 < z.im → ((c : ℂ) * z + (d : ℂ)) ≠ 0 ∧ (((a : ℂ) * z + (b : ℂ)) / ((c : ℂ) * z + (d : ℂ))).im = z.im / ‖(c : ℂ) * z + (d : ℂ)‖ ^ 2 ∧ 0 < (((a : ℂ) * z + (b : ℂ)) / ((c : ℂ) * z + (d : ℂ))).im ∧ ((-a : ℂ) * z + (-b : ℂ)) / ((-c : ℂ) * z + (-d : ℂ)) = ((a : ℂ) * z + (b : ℂ)) / ((c : ℂ) * z + (d : ℂ))) := by sorry

end OMA.S_mo_319560

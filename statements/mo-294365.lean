import Mathlib

namespace OMA.S_mo_294365

/-!
# Nevanlinna five-valued theorem: defect-sum proof skeleton and sharpness of four values

Source: https://mathoverflow.net/q/294365 (question body recalls Nevanlinna's five-valued theorem:
if two transcendental meromorphic functions f, g share five distinct values a_1, ..., a_5 in S^2
ignoring multiplicity, then f = g; asks whether a geometrical/topological proof exists).

Formalized here are the exact analytic sharpness example and algebraic Nevanlinna-theory core:
(1) exact sharpness of five values (four shared values do NOT suffice!): the distinct non-constant
    entire functions f(z) = exp(z) and g(z) = exp(-z) satisfy f != g (e.g. f(1) != g(1)) yet share
    all four values {0, 1, -1, infty} in the Riemann sphere (empty preimages at 0 and infty, and
    {z : exp z = 1} = {z : exp (-z) = 1} and {z : exp z = -1} = {z : exp (-z) = -1});
(2) exact algebraic deduction of the five-valued theorem from Nevanlinna's Second Main Theorem
    and counting bound: if T_f, T_g >= 0, S >= 0 satisfies (q - 2) T_f <= S + eps_f,
    (q - 2) T_g <= S + eps_g, and S <= T_f + T_g + eps_0 with q >= 5, then
    T_f + T_g <= (eps_f + eps_g + 2 * eps_0) / (q - 4) (in particular if eps_f = eps_g = eps_0 = 0
    then T_f = T_g = 0, contradicting transcendence);
(3) exact rigidity of degree-1 Mobius transformations: any two Mobius maps z |-> (az+b)/(cz+d)
    and z |-> (a'z+b')/(c'z+d') (nonzero determinants) that agree at three distinct points in C
    agree identically on all of C (where denominators are nonzero);
(4) exact Ahlfors/Nevanlinna defect sum bound arithmetic: if sum_{i=1}^q (1 - r_i) <= 2 with
    r_i <= 1 and q values are completely ramified / shared with r_i = 0, then q <= 2 (and with
    r_i <= 1/2, q <= 4).

Not formalized: Nevanlinna's Second Main Theorem for transcendental meromorphic functions or
Ahlfors's theory of covering surfaces.

Credit: @yhay81
-/

theorem main : (Complex.exp (1 : ℂ) ≠ Complex.exp (-(1 : ℂ)) ∧ (∀ z : ℂ, Complex.exp z = 0 ↔ Complex.exp (-z) = 0) ∧ (∀ z : ℂ, Complex.exp z = 1 ↔ Complex.exp (-z) = 1) ∧ (∀ z : ℂ, Complex.exp z = -1 ↔ Complex.exp (-z) = -1)) ∧ (∀ (q : ℕ) (Tf Tg S ef eg e0 : ℝ), 5 ≤ q → ((q : ℝ) - 2) * Tf ≤ S + ef → ((q : ℝ) - 2) * Tg ≤ S + eg → S ≤ Tf + Tg + e0 → Tf + Tg ≤ (ef + eg + 2 * e0) / ((q : ℝ) - 4)) ∧ (∀ (a b c d a' b' c' d' z1 z2 z3 : ℂ), a * d - b * c ≠ 0 → a' * d' - b' * c' ≠ 0 → z1 ≠ z2 → z1 ≠ z3 → z2 ≠ z3 → (∀ z ∈ ({z1, z2, z3} : Set ℂ), c * z + d ≠ 0 ∧ c' * z + d' ≠ 0 ∧ (a * z + b) / (c * z + d) = (a' * z + b') / (c' * z + d')) → ∀ z : ℂ, c * z + d ≠ 0 → c' * z + d' ≠ 0 → (a * z + b) / (c * z + d) = (a' * z + b') / (c' * z + d')) ∧ (∀ (q : ℕ) (r : Fin q → ℝ), (∑ i : Fin q, (1 - r i)) ≤ 2 → (∀ i, r i ≤ 1 / 2) → q ≤ 4) := by sorry

end OMA.S_mo_294365

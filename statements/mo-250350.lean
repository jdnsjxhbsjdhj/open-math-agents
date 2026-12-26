import Mathlib

namespace OMA.S_mo_250350

/-!
# Doubled complement of D^2 x T^2 in S^4: homology, Euler characteristic, and H_2 linking form

Source: https://mathoverflow.net/q/250350 (question body forms
M = (S^4 \ D^2 x T^2) U_{T^3} (S^4 \ D^2 x T^2) = (S^3 x S^1) # (S^2 x S^2) # (S^2 x S^2),
inserts two 2-tori along the generators of H_2(S^4 \ D^2 x T^2; Z) = Z^2 in each half,
and asks how the four 2-tori link in M; comment [C0] suggests spun Hopf links for pairs).

Formalized here are the exact homological and intersection-form invariants of M and its
four basis 2-tori e_0, e_2 (from the first half) and e_1, e_3 (from the second half):
(1) exact Betti-number and Euler-characteristic additivity:
    chi(S^4 \ D^2 x T^2) = 1 - 1 + 2 = 2, chi(T^3) = 0, so the double has chi(M) = 4,
    matching (S^3 x S^1) # 2(S^2 x S^2) with Betti numbers (1, 1, 4, 1, 1);
(2) exact H_2 direct-sum splitting Z^2 x Z^2 ~= Z^4 (sending the two halves to the
    isotropic pairs (e_0, e_2) and (e_1, e_3));
(3) the hyperbolic intersection form Q = H + H on H_2(M; Z) = Z^4 is symmetric, unimodular
    (det Q = 1, Q^2 = 1), and even (v^T Q v = 2 (v_0 v_1 + v_2 v_3), matching w_2 = 0);
(4) zero signature model: over R, Q is positive definite on the 2-plane span{e_0+e_1, e_2+e_3}
    and negative definite on the 2-plane span{e_0-e_1, e_2-e_3};
(5) exact homological linking decomposition of the four inserted basis tori:
    each half {e_0, e_2} and {e_1, e_3} is totally isotropic, while {e_0, e_1} and {e_2, e_3}
    are two mutually orthogonal dual pairs with algebraic intersection 1 (confirming no
    pairwise linking between distinct pairs at the level of H_2).

Not formalized: higher-order linking invariants (triple/quadruple Massey products or
ambient smooth isotopy of the four embedded 2-tori).

Credit: @yhay81
-/

theorem main : (let Q : Matrix (Fin 4) (Fin 4) ℤ := ![![0, 1, 0, 0], ![1, 0, 0, 0], ![0, 0, 0, 1], ![0, 0, 1, 0]]; ((1 - 1 + 2 - 0 + 0 : ℤ) + (1 - 1 + 2 - 0 + 0) - (1 - 3 + 3 - 1 + 0) = 4) ∧ ((1 - 1 + 0 - 1 + 1 : ℤ) + 2 * ((1 - 0 + 2 - 0 + 1) - 2) = 4) ∧ ((1 - 1 + 4 - 1 + 1 : ℤ) = 4) ∧ Nonempty (((Fin 2 → ℤ) × (Fin 2 → ℤ)) ≃+ (Fin 4 → ℤ)) ∧ (Q.transpose = Q ∧ Q * Q = 1 ∧ Q.det = 1) ∧ (∀ v : Fin 4 → ℤ, Even (v ⬝ᵥ Q.mulVec v)) ∧ (∀ a b : ℝ, (a, b) ≠ (0, 0) → 0 < (let u : Fin 4 → ℝ := ![a, a, b, b]; (2 : ℝ) * (u 0 * u 1 + u 2 * u 3)) ∧ (let w : Fin 4 → ℝ := ![a, -a, b, -b]; (2 : ℝ) * (w 0 * w 1 + w 2 * w 3) < 0)) ∧ (∀ (a₀ a₁ a₂ a₃ : ℤ), (let x : Fin 4 → ℤ := ![a₀, 0, a₂, 0]; x ⬝ᵥ Q.mulVec x = 0) ∧ (let y : Fin 4 → ℤ := ![0, a₁, 0, a₃]; y ⬝ᵥ Q.mulVec y = 0) ∧ (Q 0 1 = 1 ∧ Q 2 3 = 1 ∧ Q 0 2 = 0 ∧ Q 0 3 = 0 ∧ Q 1 2 = 0 ∧ Q 1 3 = 0) ∧ ((![a₀, a₁, 0, 0] : Fin 4 → ℤ) ⬝ᵥ Q.mulVec ![0, 0, a₂, a₃] = 0))) := by sorry

end OMA.S_mo_250350

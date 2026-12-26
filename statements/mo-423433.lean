import Mathlib

namespace OMA.S_mo_423433

/-!
# Self-indexing Morse functions and Heegaard diagrams: Euler split and diffeomorphism pullback

Source: https://mathoverflow.net/q/423433 (question body considers self-indexing Morse functions
f : M -> R on a 3-manifold M with one minimum, one maximum, and Sigma = f^{-1}(3/2) giving a
Heegaard splitting M = H_1 cup_Sigma H_2, and asks whether for a diffeomorphism phi carrying
(Sigma, alpha, beta) to (Sigma, alpha', beta'), f o phi produces (Sigma, alpha, beta)).

Formalized here are the exact Morse-Euler, level-set pullback, critical-point preservation, and
Hessian-congruence non-degeneracy identities:
(1) exact Morse Euler-characteristic balance for a genus-g self-indexing Morse function on a
    closed 3-manifold (c_0 = 1, c_1 = g, c_2 = g, c_3 = 1):
    sublevel {f < 3/2} has chi(H_1) = c_0 - c_1 = 1 - g, superlevel {f > 3/2} (inverted to 1 minimum
    and g index-1 points) has chi(H_2) = 1 - g, and c_0 - c_1 + c_2 - c_3 = 0 = chi(M);
(2) exact level-set pullback under a bijection / diffeomorphism phi : X -> Y:
    (f o phi)^{-1}({3/2}) = phi^{-1}(f^{-1}({3/2})) and phi maps {f o phi < 3/2} onto {f < 3/2}
    and {f o phi > 3/2} onto {f > 3/2} (carrying the Heegaard splitting directly!);
(3) exact critical-point and Hessian-congruence preservation under any diffeomorphism
    phi : R^n -> R^n (matching bullet 3 of the question body!):
    - for any differentiable f and phi, if Df(phi x) = 0 then D(f o phi)(x) = 0 (and conversely
      when Dphi(x) is invertible!);
    - if H_f is the symmetric Hessian matrix at phi(x) and J = Dphi(x) is invertible (det J != 0),
      then the pullback Hessian H_{f o phi} = J^T * H_f * J is symmetric and non-degenerate iff
      H_f is non-degenerate (det(J^T * H_f * J) = (det J)^2 * det H_f != 0 iff det H_f != 0)!

Not formalized: Cerf theory, handle-slide equivalence of Heegaard diagrams, or uniqueness of
self-indexing Morse functions up to isotopy.

Credit: @yhay81
-/

universe u v

open scoped Matrix

theorem main : (∀ g : ℕ, (1 : ℤ) - (g : ℤ) + (g : ℤ) - 1 = 0 ∧ ((1 : ℤ) - (g : ℤ)) + ((1 : ℤ) - (g : ℤ)) - (2 - 2 * (g : ℤ)) = 0) ∧ (∀ (X : Type u) (Y : Type v) (f : Y → ℝ) (φ : X → Y), (f ∘ φ) ⁻¹' {3 / 2} = φ ⁻¹' (f ⁻¹' {3 / 2}) ∧ (f ∘ φ) ⁻¹' Set.Iio (3 / 2) = φ ⁻¹' (f ⁻¹' Set.Iio (3 / 2)) ∧ (f ∘ φ) ⁻¹' Set.Ioi (3 / 2) = φ ⁻¹' (f ⁻¹' Set.Ioi (3 / 2))) ∧ (∀ (n : ℕ) (f : (Fin n → ℝ) → ℝ) (φ : (Fin n → ℝ) → (Fin n → ℝ)) (x : Fin n → ℝ), DifferentiableAt ℝ f (φ x) → DifferentiableAt ℝ φ x → (fderiv ℝ f (φ x) = 0 → fderiv ℝ (f ∘ φ) x = 0) ∧ (Function.Surjective (fderiv ℝ φ x) → (fderiv ℝ (f ∘ φ) x = 0 ↔ fderiv ℝ f (φ x) = 0))) ∧ (∀ (n : ℕ) (H J : Matrix (Fin n) (Fin n) ℝ), Hᵀ = H → J.det ≠ 0 → (Jᵀ * H * J)ᵀ = Jᵀ * H * J ∧ (Jᵀ * H * J).det = J.det ^ 2 * H.det ∧ ((Jᵀ * H * J).det ≠ 0 ↔ H.det ≠ 0)) := by sorry

end OMA.S_mo_423433

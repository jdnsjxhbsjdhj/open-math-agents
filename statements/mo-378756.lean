import Mathlib

namespace OMA.S_mo_378756

/-!
# Kobayashi principal S^1-bundle transition cocycles and integral curvature quantization

Source: https://mathoverflow.net/q/378756 (question body recalls Kobayashi's construction of a
principal S^1 = R/Z bundle with connection 1-form having a prescribed integral closed 2-form
omega via a good cover, local primitives omega|_{U_i} = d omega_i, and Cech 2-cocycle condition).

Formalized here are the exact algebraic and analytic ingredients of Kobayashi's construction:
(1) Cech 1-cochain and 2-cocycle exactness: for any skew-symmetric family f_{ij} (f_{ji} = -f_{ij})
    with f_{ij}' = w_i - w_j on a 1D chart, the triple overlap c_{ijk} = f_{ij} + f_{jk} + f_{ki}
    is locally constant (derivative 0) and satisfies the Cech 3-cocycle identity
    c_{jkl} - c_{ikl} + c_{ijl} - c_{ijk} = 0 identically;
(2) principal S^1 = R/Z transition cocycle descent: setting g_{ij}(x) = exp(2 pi i f_{ij}(x)),
    we have |g_{ij}(x)| = 1, g_{ji} = g_{ij}^{-1} when f_{ji} = -f_{ij}, and the exact
    bundle cocycle condition g_{ij} g_{jk} g_{ki} = 1 holds iff f_{ij} + f_{jk} + f_{ki} is in Z;
(3) exact logarithmic derivative connection-gluing law: for any differentiable f_{ij} : R -> R,
    (2 pi i)^{-1} g_{ij}(t)^{-1} g_{ij}'(t) = f_{ij}'(t), matching A_i - A_j = d f_{ij};
(4) integral first Chern number quantization on S^2: the normalized Fubini-Study / area form
    (k / (4 pi)) sin(theta) integrates over [0, pi] x [0, 2 pi] to k (an integer iff k in Z).

Not formalized: existence of good covers on arbitrary smooth manifolds and the full Cech-de Rham
sheaf cohomology isomorphism.

Credit: @yhay81
-/

noncomputable def transFn (f : ℝ) : ℂ := Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (f : ℂ))

theorem main : (∀ (I : Type) (f : I → I → ℝ) (i j k l : I), (∀ a b : I, f b a = -f a b) → let c := fun a b d : I => f a b + f b d + f d a; c j k l - c i k l + c i j l - c i j k = 0) ∧ (∀ (fij fjk fki wi wj wk : ℝ → ℝ) (x : ℝ), HasDerivAt fij (wi x - wj x) x → HasDerivAt fjk (wj x - wk x) x → HasDerivAt fki (wk x - wi x) x → HasDerivAt (fun t => fij t + fjk t + fki t) 0 x) ∧ (∀ (f1 f2 f3 : ℝ), ‖transFn f1‖ = 1 ∧ transFn (-f1) = (transFn f1)⁻¹ ∧ (transFn f1 * transFn f2 * transFn f3 = 1 ↔ ∃ m : ℤ, f1 + f2 + f3 = (m : ℝ))) ∧ (∀ (f : ℝ → ℝ) (t : ℝ), DifferentiableAt ℝ f t → (2 * (Real.pi : ℂ) * Complex.I)⁻¹ * (transFn (f t))⁻¹ * deriv (fun s : ℝ => transFn (f s)) t = ((deriv f t : ℝ) : ℂ)) ∧ (∀ (k : ℝ), (∫ φ in (0 : ℝ)..(2 * Real.pi), ∫ θ in (0 : ℝ)..Real.pi, (k / (4 * Real.pi)) * Real.sin θ) = k) := by sorry

end OMA.S_mo_378756

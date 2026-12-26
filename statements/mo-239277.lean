import Mathlib.Analysis.Normed.Operator.Bilinear
import Mathlib.Analysis.Normed.Group.InfiniteSum

/-!
# From stochastic particle transport to Eulerian coefficients
Source: https://mathoverflow.net/questions/239277
Use the ordinary Itô formula cited in the post for deterministic
fields, and the Itô–Wentzell product rule for semimartingale fields.

Take H=L² of vector fields, with enough spatial regularity for the
displayed terms to belong to H. Work at a fixed time in Eulerian
coordinates. T is pullback to particle labels by the flow; an invertible
volume-preserving flow gives an isometry, in particular an injection.
All coefficients inside T are fields, not evaluations of L² classes
at a single particle. Use columns σⱼ=ξ Q^(1/2)eⱼ in a field space E
and set D(v)=Du[v], B(v,w)=D²u[v,w], C=Du[u], F=νΔu-∇p.
Here B is bounded e.g. for L⁴ directions with bounded Hessian.
We prove norm convergence of the Hessian trace for square summable
directions. The Itô coefficient is one half this trace.

Particle noise alone does not specify a momentum equation. If one
keeps the pathwise momentum law d(u∘Φ)=(F∘Φ)dt, a stochastic Eulerian
field du=A dt+∑ Gⱼ dβⱼ must cancel the transport noise. We give the
exact equivalence at the level of Itô–Wentzell coefficients.
Lⱼ(v)=Dv[σⱼ] on smooth fields; the assumption on Lⱼ is the ordinary
spatial product rule with Jⱼ=Du[Dσⱼ[σⱼ]]. No boundedness of Lⱼ on L²
is intended. Solvability, preservation of volume and compatibility
with incompressibility have to be checked separately for any model.
-/

namespace OMA.S_mo_239277

theorem main : ∀ {E H K ι : Type}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup H] [NormedSpace ℝ H] [CompleteSpace H]
    [NormedAddCommGroup K] [NormedSpace ℝ K]
    (T : H →ₗ[ℝ] K) (σ : ι → E) (D : E →L[ℝ] H) (B : E →L[ℝ] E →L[ℝ] H)
    (L : ι → H → H) (J : ι → H) (C F : H),
    Function.Injective T → Summable (fun i => ‖σ i‖ ^ 2) → Summable J →
    (∀ i, L i (-(D (σ i))) = -(B (σ i) (σ i) + J i)) →
    let tr := ∑' i, B (σ i) (σ i)
    Summable (fun i => B (σ i) (σ i)) ∧
    Summable (fun i => ‖D (σ i)‖^2) ∧
    ∀ (A : H) (G : ι → H),
      ((∀ i, T (G i + D (σ i)) = 0) ∧
        Summable (fun i => L i (G i)) ∧
        T (A + C + (2:ℝ)⁻¹ • tr + ∑' i, L i (G i)) = T F) ↔
      ((∀ i, G i = -(D (σ i))) ∧ A = F - C + (2:ℝ)⁻¹ • tr + ∑' i, J i) := by
  sorry

end OMA.S_mo_239277

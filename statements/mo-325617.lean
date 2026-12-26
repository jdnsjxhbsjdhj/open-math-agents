import Mathlib

/- The flow of space curves with velocity tau^(-1/2) n, where tau is the torsion and n the principal
   normal. The data are a smooth family of curves on an open time interval, its Frenet frame T, N, B,
   its speed g, curvature kappa and torsion tau, with the Frenet equations at every time, positive
   curvature and torsion, and the evolution law. For every such solution the theorem proves
   (1) the swept surface is immersed, B is its unit normal, and its mean curvature, computed from the
       first and second fundamental forms, vanishes identically;
   (2) the time derivative of sqrt(tau) equals kappa, hence
       tau(u,t) = (sqrt(tau(u,s)) + integral of kappa from s to t)^2 and tau does not decrease;
   (3) the length element satisfies d g / d t = - kappa tau^(-1/2) g, so it does not increase.
   (4) such solutions exist: the family of helices sweeping out the helicoid is one on (-1,0).
   Scope: these are the structural properties of the flow stated in the post, for arbitrary smooth
   solutions, closed or not. General existence and uniqueness of solutions for given initial curves, the maximal
   time and the behaviour at singular times are not treated. -/
namespace OMA.S_mo_325617

open scoped RealInnerProductSpace

abbrev E3 : Type := EuclideanSpace ℝ (Fin 3)

/-- A smooth solution on the time interval (a,b), with Frenet data. -/
structure IsFlow (a b : ℝ) (γ T N B : ℝ → ℝ → E3) (g κ τ : ℝ → ℝ → ℝ) : Prop where
  smooth_γ : ContDiffOn ℝ 3 (Function.uncurry γ) (Set.univ ×ˢ Set.Ioo a b)
  smooth_T : ContDiffOn ℝ 3 (Function.uncurry T) (Set.univ ×ˢ Set.Ioo a b)
  smooth_N : ContDiffOn ℝ 3 (Function.uncurry N) (Set.univ ×ˢ Set.Ioo a b)
  smooth_B : ContDiffOn ℝ 3 (Function.uncurry B) (Set.univ ×ˢ Set.Ioo a b)
  smooth_g : ContDiffOn ℝ 3 (Function.uncurry g) (Set.univ ×ˢ Set.Ioo a b)
  smooth_κ : ContDiffOn ℝ 3 (Function.uncurry κ) (Set.univ ×ˢ Set.Ioo a b)
  smooth_τ : ContDiffOn ℝ 3 (Function.uncurry τ) (Set.univ ×ˢ Set.Ioo a b)
  frame : ∀ u, ∀ t ∈ Set.Ioo a b, Orthonormal ℝ ![T u t, N u t, B u t]
  g_pos : ∀ u, ∀ t ∈ Set.Ioo a b, 0 < g u t
  κ_pos : ∀ u, ∀ t ∈ Set.Ioo a b, 0 < κ u t
  τ_pos : ∀ u, ∀ t ∈ Set.Ioo a b, 0 < τ u t
  /-- g is the speed and T the unit tangent -/
  deriv_γ : ∀ u, ∀ t ∈ Set.Ioo a b, HasDerivAt (fun x => γ x t) (g u t • T u t) u
  /-- Frenet equations, with respect to arc length ds = g du -/
  deriv_T : ∀ u, ∀ t ∈ Set.Ioo a b, HasDerivAt (fun x => T x t) ((g u t * κ u t) • N u t) u
  deriv_N : ∀ u, ∀ t ∈ Set.Ioo a b,
    HasDerivAt (fun x => N x t) (g u t • (-(κ u t) • T u t + τ u t • B u t)) u
  deriv_B : ∀ u, ∀ t ∈ Set.Ioo a b, HasDerivAt (fun x => B x t) (-(g u t * τ u t) • N u t) u
  /-- the evolution law -/
  flow : ∀ u, ∀ t ∈ Set.Ioo a b, HasDerivAt (fun s => γ u s) ((√(τ u t))⁻¹ • N u t) t

noncomputable def Xu (γ : ℝ → ℝ → E3) (u t : ℝ) : E3 := deriv (fun x => γ x t) u
noncomputable def Xt (γ : ℝ → ℝ → E3) (u t : ℝ) : E3 := deriv (fun s => γ u s) t
noncomputable def Xuu (γ : ℝ → ℝ → E3) (u t : ℝ) : E3 := deriv (fun x => Xu γ x t) u
noncomputable def Xut (γ : ℝ → ℝ → E3) (u t : ℝ) : E3 := deriv (fun s => Xu γ u s) t
noncomputable def Xtt (γ : ℝ → ℝ → E3) (u t : ℝ) : E3 := deriv (fun s => Xt γ u s) t

/-- Determinant of the first fundamental form. -/
noncomputable def gram (γ : ℝ → ℝ → E3) (u t : ℝ) : ℝ :=
  ⟪Xu γ u t, Xu γ u t⟫ * ⟪Xt γ u t, Xt γ u t⟫ - ⟪Xu γ u t, Xt γ u t⟫ ^ 2

/-- Mean curvature of the surface (u,t) -> gamma(u,t) with respect to a normal vector n. -/
noncomputable def meanCurv (γ : ℝ → ℝ → E3) (n : E3) (u t : ℝ) : ℝ :=
  (⟪Xuu γ u t, n⟫ * ⟪Xt γ u t, Xt γ u t⟫ - 2 * ⟪Xut γ u t, n⟫ * ⟪Xu γ u t, Xt γ u t⟫
    + ⟪Xtt γ u t, n⟫ * ⟪Xu γ u t, Xu γ u t⟫) / (2 * gram γ u t)

theorem main : (∀ (a b : ℝ) (γ T N B : ℝ → ℝ → E3) (g κ τ : ℝ → ℝ → ℝ),
    IsFlow a b γ T N B g κ τ →
    ((∀ u, ∀ t ∈ Set.Ioo a b, 0 < gram γ u t ∧ ‖B u t‖ = 1 ∧ ⟪Xu γ u t, B u t⟫ = 0 ∧
      ⟪Xt γ u t, B u t⟫ = 0 ∧ meanCurv γ (B u t) u t = 0) ∧
    (∀ u, ∀ t ∈ Set.Ioo a b, HasDerivAt (fun s => √(τ u s)) (κ u t) t ∧
      HasDerivAt (fun s => g u s) (-(κ u t * (√(τ u t))⁻¹ * g u t)) t) ∧
    (∀ u, ∀ s ∈ Set.Ioo a b, ∀ t ∈ Set.Ioo a b, s ≤ t →
      τ u t = (√(τ u s) + ∫ r in s..t, κ u r) ^ 2 ∧ τ u s ≤ τ u t ∧ g u t ≤ g u s))) ∧
    ∃ (T N B : ℝ → ℝ → E3) (g κ τ : ℝ → ℝ → ℝ),
      IsFlow (-1) 0 (fun u t => !₂[Real.sinh (-t) * Real.cos u, Real.sinh (-t) * Real.sin u, u])
        T N B g κ τ := by
  sorry

end OMA.S_mo_325617

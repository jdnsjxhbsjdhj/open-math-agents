import Mathlib

/-!
# Weak solutions of Mullins-Sekerka flow as a Hilbert space gradient flow

Source: https://arxiv.org/abs/2206.08246
Authors: Sebastian Hensel, Kerrek Stinson

We formalize the three core variational and gradient-flow pillars of the functional framework
for Mullins-Sekerka flow with capillary contact angle:
1. **De Giorgi Sharp Energy Dissipation Characterization in Hilbert Spaces**:
   For a differentiable energy `E : H → ℝ` with Hilbert-space gradient `G : H → H` and a `C¹`
   trajectory `u : ℝ → H` on `[0, T]` (`T > 0`), the universal De Giorgi-Young lower bound holds,
   and the sharp energy dissipation inequality
     `E (u T) + (1 / 2) * ∫ t in 0..T, ‖u' t‖^2 + (1 / 2) * ∫ t in 0..T, ‖G (u t)‖^2 ≤ E (u 0)`
   holds if and only if `u` solves the Hilbert-space gradient flow equation `u'(t) = -G (u t)`
   for all `t ∈ [0, T]`.
2. **Minimizing Movements Scheme (Implicit Euler & Discrete Sharp Energy Dissipation)**:
   Any minimizer `x₁` of the proximal step `x ↦ E x + (1 / (2 * τ)) * ‖x - x₀‖^2` (`τ > 0`)
   satisfies the implicit Euler equation `(1 / τ) • (x₁ - x₀) = -G x₁`; if `E` is convex,
   it satisfies the exact discrete De Giorgi sharp energy dissipation inequality
     `E x₁ + (1 / (2 * τ)) * ‖x₁ - x₀‖^2 + (τ / 2) * ‖G x₁‖^2 ≤ E x₀`.
3. **Weak Contact Angle via Distributional First Variation of Capillary Energy**:
   For a `C²` interface graph on `[a, b]` (`a < b`) with capillary slope `h' / √(1 + h'²)` and
   curvature `κ = -(h' / √(1 + h'²))'`, the distributional first variation identity with wetting
   coefficient `cos θ` holds for all `C¹` test functions `φ` if and only if Young's contact angle
   conditions `-h'(a) / √(1 + h'(a)²) = cos θ` and `h'(b) / √(1 + h'(b)²) = cos θ` hold at both
   boundary intersections.
-/

namespace OMA.S_arxiv_2206_08246

/-- The De Giorgi energy dissipation functional along a trajectory `u` with velocity `v` and
energy gradient `G` over `[0, T]`. -/
noncomputable def deGiorgiDissipation {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (E : H → ℝ) (G : H → H) (u v : ℝ → H) (T : ℝ) : ℝ :=
  E (u T) + (1 / 2 : ℝ) * (∫ t in (0 : ℝ)..T, ‖v t‖ ^ 2) +
    (1 / 2 : ℝ) * (∫ t in (0 : ℝ)..T, ‖G (u t)‖ ^ 2)

/-- The interface unit normal horizontal component (slope sine) `p / √(1 + p²)`. -/
noncomputable def capillarySlope (p : ℝ) : ℝ :=
  p / Real.sqrt (1 + p ^ 2)

/-- Main theorem: De Giorgi's sharp energy dissipation characterization of Hilbert-space gradient
flows, variational optimality and discrete sharp energy dissipation of the minimizing movements
scheme, and the distributional first variation characterization of Young's contact angle law. -/
theorem main :
    (∀ (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℝ H]
      (E : H → ℝ) (G : H → H)
      (_ : ∀ x, HasFDerivAt E (innerSL ℝ (G x)) x)
      (T : ℝ) (_ : 0 < T) (u v : ℝ → H)
      (_ : ∀ t ∈ Set.Icc (0 : ℝ) T, HasDerivAt u (v t) t)
      (_ : ContinuousOn v (Set.Icc (0 : ℝ) T))
      (_ : ContinuousOn (fun t => G (u t)) (Set.Icc (0 : ℝ) T)),
      E (u 0) ≤ deGiorgiDissipation E G u v T ∧
      (deGiorgiDissipation E G u v T ≤ E (u 0) ↔
        ∀ t ∈ Set.Icc (0 : ℝ) T, v t = -G (u t))) ∧
    (∀ (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℝ H]
      (E : H → ℝ) (G : H → H)
      (_ : ∀ x, HasFDerivAt E (innerSL ℝ (G x)) x)
      (τ : ℝ) (_ : 0 < τ) (x₀ x₁ : H)
      (_ : ∀ x : H, E x₁ + (1 / (2 * τ)) * ‖x₁ - x₀‖ ^ 2 ≤ E x + (1 / (2 * τ)) * ‖x - x₀‖ ^ 2),
      (1 / τ) • (x₁ - x₀) = -G x₁ ∧
      (ConvexOn ℝ Set.univ E →
        E x₁ + (1 / (2 * τ)) * ‖x₁ - x₀‖ ^ 2 + (τ / 2) * ‖G x₁‖ ^ 2 ≤ E x₀)) ∧
    (∀ (a b θ : ℝ) (_ : a < b) (h' κ : ℝ → ℝ)
      (_ : ∀ x ∈ Set.Icc a b, HasDerivAt (fun t => capillarySlope (h' t)) (-κ x) x)
      (_ : ContinuousOn κ (Set.Icc a b)),
      (∀ (φ φ' : ℝ → ℝ),
        (∀ x ∈ Set.Icc a b, HasDerivAt φ (φ' x) x) →
        ContinuousOn φ' (Set.Icc a b) →
        (∫ x in a..b, capillarySlope (h' x) * φ' x) - Real.cos θ * (φ a + φ b) =
          ∫ x in a..b, κ x * φ x) ↔
      (-capillarySlope (h' a) = Real.cos θ ∧ capillarySlope (h' b) = Real.cos θ)) := by
  sorry

end OMA.S_arxiv_2206_08246

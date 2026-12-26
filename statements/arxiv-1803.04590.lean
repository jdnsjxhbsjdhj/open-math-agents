import Mathlib

namespace OMA.S_arxiv_1803_04590

/-- The unit sphere `S^{n-1}` in `ℝ^n`. -/
def UnitSphere (n : ℕ) : Set (EuclideanSpace ℝ (Fin n)) :=
  {u | ‖u‖ = 1}

/-- The Legendrian sky `𝔖_p` of a point `p = (t, v)` in Minkowski spacetime `ℝ × ℝ^m`,
realized in the space of future-directed light rays `𝒩 ≅ ℝ^m × S^{m-1}` by intersecting
each light ray `s ↦ (t + s, v + s • u)` with the Cauchy surface `{t = 0}`. -/
def minkowskiSky {m : ℕ} (p : ℝ × EuclideanSpace ℝ (Fin m)) :
    Set (EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin m)) :=
  {q | ∃ u ∈ UnitSphere m, q = (p.2 - p.1 • u, u)}

/-- The radial support function `h_p(u) = ⟨v, u⟩ - t` of the Minkowski sky `𝔖_p`. -/
noncomputable def minkowskiSupport {m : ℕ} (p : ℝ × EuclideanSpace ℝ (Fin m))
    (u : EuclideanSpace ℝ (Fin m)) : ℝ :=
  @inner ℝ (EuclideanSpace ℝ (Fin m)) _ p.2 u - p.1

/-- The unit tangent bundle `ST(S^m) ⊂ ℝ^{m+1} × ℝ^{m+1}` of the round unit sphere `S^m`. -/
def UnitTangentSphere (m : ℕ) :
    Set (EuclideanSpace ℝ (Fin (m + 1)) × EuclideanSpace ℝ (Fin (m + 1))) :=
  {xu | ‖xu.1‖ = 1 ∧ ‖xu.2‖ = 1 ∧ @inner ℝ (EuclideanSpace ℝ (Fin (m + 1))) _ xu.1 xu.2 = 0}

/-- The unit-speed geodesic flow on `ST(S^m)`. -/
noncomputable def sphereGeodesicFlow {m : ℕ} (s : ℝ)
    (xu : EuclideanSpace ℝ (Fin (m + 1)) × EuclideanSpace ℝ (Fin (m + 1))) :
    EuclideanSpace ℝ (Fin (m + 1)) × EuclideanSpace ℝ (Fin (m + 1)) :=
  (Real.cos s • xu.1 + Real.sin s • xu.2, (-Real.sin s) • xu.1 + Real.cos s • xu.2)

/-- The Legendrian sky `𝔖_{(t, x)}` of a point `(t, x)` in the Einstein static universe
`ℝ × S^m`, realized in the space of light rays `𝒩 ≅ ST(S^m)` by flowing light rays back
to the Cauchy surface `{t = 0}`. -/
def einsteinSky {m : ℕ} (t : ℝ) (x : EuclideanSpace ℝ (Fin (m + 1))) :
    Set (EuclideanSpace ℝ (Fin (m + 1)) × EuclideanSpace ℝ (Fin (m + 1))) :=
  {q | ∃ u : EuclideanSpace ℝ (Fin (m + 1)),
    (x, u) ∈ UnitTangentSphere m ∧ q = sphereGeodesicFlow (-t) (x, u)}

/-- Causality vs. sky-linking in Minkowski spacetime `ℝ × ℝ^m` (non-compact Cauchy surface)
and its failure in the Einstein static universe `ℝ × S^m` (compact `Y^x_{2π}` Cauchy surface),
for every spatial dimension `m ≥ 1`:
1. In `ℝ × ℝ^m`, distinct points have intersecting skies iff they are lightlike separated.
2. In `ℝ × ℝ^m`, causal (resp. chronological) relatedness is equivalent to weak (resp. strict)
   dominance of the sky support functions `h_p, h_q` on `S^{m-1}`.
3. In `ℝ × ℝ^m`, any continuous path of points from a chronologically related point `q` to a
   spacelike point `q'` must pass through a sky intersecting `𝔖_p`, whereas any spacelike point
   admits a continuous ray to spatial infinity whose skies stay disjoint from `𝔖_p`.
4. On the round sphere `S^m`, the geodesic flow preserves `ST(S^m)` and is `2π`-periodic
   (so `S^m` is a `Y^x_{2π}` manifold for every `x ∈ S^m`).
5. In `ℝ × S^m`, for any distinct `x, y ∈ S^m`, the points `(0, x)` and `(2π, y)` are joined
   by a smooth future-directed timelike curve (spatial speed `< 1` everywhere), yet
   `𝔖_{(2π, y)} = 𝔖_{(0, y)}` coincides with the sky of the simultaneous spacelike point
   `(0, y)` and is disjoint from `𝔖_{(0, x)}`. -/
theorem main :
    (∀ {m : ℕ} (p q : ℝ × EuclideanSpace ℝ (Fin m)), p ≠ q →
      ((minkowskiSky p ∩ minkowskiSky q).Nonempty ↔ ‖q.2 - p.2‖ = |q.1 - p.1|)) ∧
    (∀ {m : ℕ}, 1 ≤ m → ∀ (p q : ℝ × EuclideanSpace ℝ (Fin m)),
      (‖q.2 - p.2‖ ≤ |q.1 - p.1| ↔
        (∀ u ∈ UnitSphere m, minkowskiSupport p u ≤ minkowskiSupport q u) ∨
        (∀ u ∈ UnitSphere m, minkowskiSupport q u ≤ minkowskiSupport p u)) ∧
      (‖q.2 - p.2‖ < |q.1 - p.1| ↔
        (∀ u ∈ UnitSphere m, minkowskiSupport p u < minkowskiSupport q u) ∨
        (∀ u ∈ UnitSphere m, minkowskiSupport q u < minkowskiSupport p u))) ∧
    (∀ {m : ℕ}, 1 ≤ m → ∀ (p q q' : ℝ × EuclideanSpace ℝ (Fin m)),
      ‖q.2 - p.2‖ < |q.1 - p.1| → |q'.1 - p.1| < ‖q'.2 - p.2‖ →
      ∀ γ : ℝ → ℝ × EuclideanSpace ℝ (Fin m), ContinuousOn γ (Set.Icc 0 1) →
        γ 0 = q → γ 1 = q' →
        ∃ s ∈ Set.Ioo (0 : ℝ) 1, (minkowskiSky p ∩ minkowskiSky (γ s)).Nonempty) ∧
    (∀ {m : ℕ} (p q : ℝ × EuclideanSpace ℝ (Fin m)),
      |q.1 - p.1| < ‖q.2 - p.2‖ →
      ∃ γ : ℝ → ℝ × EuclideanSpace ℝ (Fin m), Continuous γ ∧ γ 0 = q ∧
        (∀ s : ℝ, 0 ≤ s → minkowskiSky p ∩ minkowskiSky (γ s) = ∅) ∧
        (∀ s : ℝ, 0 ≤ s → ‖(γ s).2 - p.2‖ = (1 + s) * ‖q.2 - p.2‖)) ∧
    (∀ {m : ℕ} (s : ℝ) (xu : EuclideanSpace ℝ (Fin (m + 1)) × EuclideanSpace ℝ (Fin (m + 1))),
      xu ∈ UnitTangentSphere m →
        sphereGeodesicFlow s xu ∈ UnitTangentSphere m ∧
        sphereGeodesicFlow (2 * Real.pi) xu = xu) ∧
    (∀ {m : ℕ}, 1 ≤ m → ∀ (x y : EuclideanSpace ℝ (Fin (m + 1))),
      x ∈ UnitSphere (m + 1) → y ∈ UnitSphere (m + 1) → x ≠ y →
      einsteinSky (2 * Real.pi) y = einsteinSky 0 y ∧
      einsteinSky (2 * Real.pi) y ∩ einsteinSky 0 x = ∅ ∧
      ∃ (α α' : ℝ → EuclideanSpace ℝ (Fin (m + 1))),
        α 0 = x ∧ α (2 * Real.pi) = y ∧
        (∀ t : ℝ, α t ∈ UnitSphere (m + 1)) ∧
        (∀ t : ℝ, HasDerivAt α (α' t) t) ∧
        (∀ t : ℝ, ‖α' t‖ < 1)) := by
  sorry

end OMA.S_arxiv_1803_04590

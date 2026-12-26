import Mathlib

/-!
# Classification of the first geodesic nets on the round two-sphere S²

Source: https://mathoverflow.net/questions/407338

A geodesic net on the unit round 2-sphere `S² ⊂ ℝ³` is a multigraph embedded into `S²` whose edges
are great-circle geodesic arcs and whose outward unit tangent vectors at every vertex sum to zero
(the stationary / balancing condition).

We formalize spherical geometry on `S² ⊂ ℝ³`, the vertex balancing condition, great-circle geodesic
lengths and outward unit tangent vectors, and prove a unified classification & construction theorem
for the first geodesic nets on `S²` (following Lamarle 1864, Heppes 1964, and Taylor 1976):
1. Local balancing classification: degree-1 vertices are impossible; degree-2 balanced vertices are
   straight (`⟨u₀, u₁⟩ = -1`, angle `π`); degree-3 balanced vertices are equiangular at `120°`
   (`⟨u_i, u_j⟩ = -1/2`, Plateau's Law).
2. Explicit construction, balancing verification, and exact length ordering of the first four
   fundamental geodesic nets on `S²`, all having total length `≤ 10π`:
   - Equatorial great circle (`L = 2π`),
   - The `Θ`-net of three meridian half-circles (`L = 3π`),
   - The spherical regular tetrahedron `K₄` (`L = 6 arccos(-1/3) ∈ (3π, 4π)`),
   - The spherical cube `Q₃` (`L = 12 arccos(1/3) ∈ (4π, 6π)`), with `L_cube + 2 L_tet = 12π`.
3. Global Lamarle–Heppes–Taylor combinatorial and Gauss–Bonnet classification constraints for
   trivalent spherical geodesic nets: from Euler's formula `V - E + F = 2`, `3V = 2E`, and
   positive spherical excess of `120°` convex faces (`k ∈ {2, 3, 4, 5}`), the face counts satisfy
   `4 F₂ + 3 F₃ + 2 F₄ + F₅ = 12`, total area `∑_{k=2}^5 F_k (2 - k/3) π = 4π`, and sharp upper
   bounds `F ≤ 12`, `V ≤ 20`, `E ≤ 30`.
-/

namespace OMA.S_mo_407338

/-- Standard Euclidean inner product on `ℝ³` represented as `Fin 3 → ℝ`. -/
def dot3 (u v : Fin 3 → ℝ) : ℝ :=
  ∑ i : Fin 3, u i * v i

/-- Membership on the unit round 2-sphere `S² ⊂ ℝ³`. -/
def onSphere (p : Fin 3 → ℝ) : Prop :=
  dot3 p p = 1

/-- `u` is a unit tangent vector to `S²` at `p`. -/
def isUnitTangent (p u : Fin 3 → ℝ) : Prop :=
  dot3 p u = 0 ∧ dot3 u u = 1

/-- Balancing condition for a family `u : ι → (Fin 3 → ℝ)` of outward tangent vectors at `p ∈ S²`. -/
def isBalanced {ι : Type*} [Fintype ι] (p : Fin 3 → ℝ) (u : ι → (Fin 3 → ℝ)) : Prop :=
  onSphere p ∧ (∀ i : ι, isUnitTangent p (u i)) ∧ (∑ i : ι, u i) = 0

/-- Great-circle geodesic distance between two points on `S²`. -/
noncomputable def geoDist (p q : Fin 3 → ℝ) : ℝ :=
  Real.arccos (dot3 p q)

/-- Outward unit tangent vector at `p ∈ S²` pointing along the great-circle geodesic toward `q ∈ S²`. -/
noncomputable def outwardTangent (p q : Fin 3 → ℝ) : Fin 3 → ℝ :=
  let c : ℝ := dot3 p q;
  fun k => (q k - c * p k) / Real.sqrt (1 - c ^ 2)

/-- North pole `(0, 0, 1) ∈ S²`. -/
def northPole : Fin 3 → ℝ := ![0, 0, 1]

/-- South pole `(0, 0, -1) ∈ S²`. -/
def southPole : Fin 3 → ℝ := ![0, 0, -1]

/-- The two outward unit tangents at a pole for an equatorial great circle. -/
def eqTangents : Fin 2 → (Fin 3 → ℝ)
  | ⟨0, _⟩ => ![1, 0, 0]
  | ⟨1, _⟩ => ![-1, 0, 0]

/-- The three equiangular outward unit tangents at a pole for the `Θ`-net
(`θ = 0, 2π/3, 4π/3`). -/
noncomputable def thetaTangents : Fin 3 → (Fin 3 → ℝ)
  | ⟨0, _⟩ => ![1, 0, 0]
  | ⟨1, _⟩ => ![-1 / 2, Real.sqrt 3 / 2, 0]
  | ⟨2, _⟩ => ![-1 / 2, -Real.sqrt 3 / 2, 0]

/-- Vertices of the regular spherical tetrahedron `K₄` inscribed in `S²`. -/
noncomputable def tetVert : Fin 4 → (Fin 3 → ℝ)
  | ⟨0, _⟩ => fun k => ![1, 1, 1] k / Real.sqrt 3
  | ⟨1, _⟩ => fun k => ![1, -1, -1] k / Real.sqrt 3
  | ⟨2, _⟩ => fun k => ![-1, 1, -1] k / Real.sqrt 3
  | ⟨3, _⟩ => fun k => ![-1, -1, 1] k / Real.sqrt 3

/-- Vertices of the spherical cube `Q₃` inscribed in `S²`, indexed by `Fin 3 → Bool`. -/
noncomputable def cubeVert (v : Fin 3 → Bool) : Fin 3 → ℝ :=
  fun k => (if v k then (1 : ℝ) else -1) / Real.sqrt 3

/-- Adjacent vertex of `v` in the cube `Q₃` along coordinate `c : Fin 3`. -/
def cubeNeighbor (v : Fin 3 → Bool) (c : Fin 3) : Fin 3 → Bool :=
  fun k => if k = c then !v k else v k

/-- Local balancing classification, explicit construction and length ordering of the first four
geodesic nets on `S²` (with total lengths `≤ 10π`), and global Lamarle–Heppes–Taylor Euler and
Gauss–Bonnet classification bounds for trivalent spherical geodesic nets. -/
theorem main :
    -- 1. Local balancing classification for degrees 1, 2, 3
    (∀ (p : Fin 3 → ℝ) (u : Fin 1 → (Fin 3 → ℝ)), ¬ isBalanced p u) ∧
    (∀ (p : Fin 3 → ℝ) (u : Fin 2 → (Fin 3 → ℝ)),
      isBalanced p u → dot3 (u 0) (u 1) = -1) ∧
    (∀ (p : Fin 3 → ℝ) (u : Fin 3 → (Fin 3 → ℝ)),
      isBalanced p u →
        dot3 (u 0) (u 1) = -1 / 2 ∧
        dot3 (u 1) (u 2) = -1 / 2 ∧
        dot3 (u 2) (u 0) = -1 / 2) ∧
    -- 2. First four fundamental spherical geodesic nets and their exact length hierarchy ≤ 10π
    (isBalanced northPole eqTangents ∧ isBalanced southPole eqTangents ∧
      2 * geoDist northPole southPole = 2 * Real.pi) ∧
    (isBalanced northPole thetaTangents ∧ isBalanced southPole thetaTangents ∧
      3 * geoDist northPole southPole = 3 * Real.pi) ∧
    ((∀ a : Fin 4, onSphere (tetVert a)) ∧
      (∀ a b : Fin 4, a ≠ b → geoDist (tetVert a) (tetVert b) = Real.arccos (-1 / 3)) ∧
      (∀ a : Fin 4,
        (∀ b : Fin 4, b ≠ a → isUnitTangent (tetVert a) (outwardTangent (tetVert a) (tetVert b))) ∧
        (∑ b ∈ Finset.univ.erase a, outwardTangent (tetVert a) (tetVert b)) = 0) ∧
      3 * Real.pi < 6 * Real.arccos (-1 / 3) ∧
      6 * Real.arccos (-1 / 3) < 4 * Real.pi) ∧
    ((∀ v : Fin 3 → Bool, onSphere (cubeVert v)) ∧
      (∀ (v : Fin 3 → Bool) (c : Fin 3),
        geoDist (cubeVert v) (cubeVert (cubeNeighbor v c)) = Real.arccos (1 / 3)) ∧
      (∀ v : Fin 3 → Bool,
        isBalanced (cubeVert v) (fun c : Fin 3 =>
          outwardTangent (cubeVert v) (cubeVert (cubeNeighbor v c)))) ∧
      4 * Real.pi < 12 * Real.arccos (1 / 3) ∧
      12 * Real.arccos (1 / 3) < 6 * Real.pi ∧
      12 * Real.arccos (1 / 3) + 2 * (6 * Real.arccos (-1 / 3)) = 12 * Real.pi) ∧
    -- 3. Global Lamarle–Heppes–Taylor combinatorial & Gauss–Bonnet bounds for trivalent nets on S²
    (∀ (V E F₂ F₃ F₄ F₅ : ℕ),
      let F := F₂ + F₃ + F₄ + F₅
      V + F = E + 2 →
      3 * V = 2 * E →
      2 * F₂ + 3 * F₃ + 4 * F₄ + 5 * F₅ = 2 * E →
      4 * F₂ + 3 * F₃ + 2 * F₄ + F₅ = 12 ∧
      ((F₂ : ℝ) * (4 / 3 : ℝ) + (F₃ : ℝ) * 1 + (F₄ : ℝ) * (2 / 3 : ℝ) +
        (F₅ : ℝ) * (1 / 3 : ℝ)) * Real.pi = 4 * Real.pi ∧
      F ≤ 12 ∧ V ≤ 20 ∧ E ≤ 30) := by
  sorry

end OMA.S_mo_407338

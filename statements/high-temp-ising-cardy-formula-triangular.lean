import Mathlib

/-!
# Cardy's formula for high-temperature Ising spin clusters on the triangular lattice

Source: https://arxiv.org/abs/2611.35535
(Yu Feng, High-temperature Ising spin clusters and Cardy's formula, 2026, Conjecture 1.1)
Credit: @TurtlesMaster1

Consider the ferromagnetic Ising model on the triangular lattice `δ𝒯` (sites `δ(m + n e^{iπ/3})`
for `m, n ∈ ℤ`, mesh size `δ > 0`) at inverse temperature `β ∈ (0, β_c)`, where
`β_c = (1/4) log 3` is the critical inverse temperature on the triangular lattice.

A discrete domain `Ω_δ` is a finite nonempty union of equilateral triangular faces of `δ𝒯` whose
boundary is a simple closed curve (equivalently, the unmatched counterclockwise directed boundary
edges of its faces form a single simple directed cycle `bdry` of length `L ≥ 3`, which forces `Ω_δ`
to be a closed topological disk with counterclockwise boundary orientation). On `Ω_δ`, the Ising
measure with free boundary conditions assigns to each spin configuration `σ : V(Ω_δ) → {-1, +1}`
probability proportional to `exp(β ∑_{zz'} σ_z σ_{z'})`, summed over all undirected edges of `Ω_δ`.

Let `Ω ⊂ ℂ` be a Jordan domain with four marked boundary points `x₁, b, x₂, x₃` in
counterclockwise order, and let `Φ_Ω : closure Ω → Δ` be the conformal map (extending
homeomorphically to `∂Ω` by Carathéodory's theorem) from `Ω` onto the interior of the equilateral
triangle `Δ` with vertices `w_k = e^{2πi k/3}` (`k = 1, 2, 3`), satisfying `Φ_Ω(x_k) = w_k` and
sending `b` to the open segment `(w₁, w₂)`. For any sequence of discrete domains `Ω_{δ_k}` with
mesh `δ_k → 0` and marked counterclockwise boundary sites `x₁^k, b^k, x₂^k, x₃^k` converging to
`x₁, b, x₂, x₃` such that `∂Ω_{δ_k}` converges uniformly to `∂Ω` as a parametrized curve,
Conjecture 1.1 asserts that the probability of a `+1` spin crossing from the counterclockwise arc
`[x₁^k, b^k]` to `[x₂^k, x₃^k]` converges to `‖Φ_Ω(b) - w₁‖ / ‖w₂ - w₁‖`.
-/

namespace OMA.S_high_temp_ising_cardy_formula_triangular

open BigOperators Filter Topology

/-- Lattice coordinates `(m, n) ∈ ℤ × ℤ` for the triangular lattice `𝒯`. -/
abbrev LatPt := ℤ × ℤ

/-- Faces of the triangular lattice `𝒯`: `(m, n, false)` is the up-triangle with vertices
`(m, n), (m+1, n), (m, n+1)` and `(m, n, true)` is the down-triangle with vertices
`(m+1, n), (m+1, n+1), (m, n+1)`. -/
abbrev TriFace := ℤ × ℤ × Bool

/-- Embedding of a site `v = (m, n)` into `δ𝒯 ⊂ ℂ` as `δ (m + n e^{iπ/3})`. -/
noncomputable def latPt (δ : ℝ) (v : LatPt) : ℂ :=
  (δ : ℂ) * ((v.1 : ℂ) + (v.2 : ℂ) * Complex.exp (Complex.I * (Real.pi : ℂ) / 3))

/-- The three vertices of a triangular face. -/
def faceVerts (f : TriFace) : Finset LatPt :=
  match f with
  | (m, n, false) => {(m, n), (m + 1, n), (m, n + 1)}
  | (m, n, true) => {(m + 1, n), (m + 1, n + 1), (m, n + 1)}

/-- The three undirected edges of a triangular face in canonical lexicographic orientation, so
that shared edges between adjacent faces coincide. -/
def faceEdges (f : TriFace) : Finset (LatPt × LatPt) :=
  match f with
  | (m, n, false) =>
      {((m, n), (m + 1, n)), ((m, n), (m, n + 1)), ((m, n + 1), (m + 1, n))}
  | (m, n, true) =>
      {((m, n + 1), (m + 1, n)), ((m, n + 1), (m + 1, n + 1)), ((m + 1, n), (m + 1, n + 1))}

/-- The three counterclockwise directed boundary edges of a triangular face. -/
def faceDirEdges (f : TriFace) : Finset (LatPt × LatPt) :=
  match f with
  | (m, n, false) =>
      {((m, n), (m + 1, n)), ((m + 1, n), (m, n + 1)), ((m, n + 1), (m, n))}
  | (m, n, true) =>
      {((m + 1, n), (m + 1, n + 1)), ((m + 1, n + 1), (m, n + 1)), ((m, n + 1), (m + 1, n))}

/-- All vertices of a finite set of faces `F`. -/
def domainVerts (F : Finset TriFace) : Finset LatPt :=
  F.biUnion faceVerts

/-- All undirected edges of a finite set of faces `F`. -/
def domainEdges (F : Finset TriFace) : Finset (LatPt × LatPt) :=
  F.biUnion faceEdges

/-- All counterclockwise directed edges of faces in `F`. -/
def allDirEdges (F : Finset TriFace) : Finset (LatPt × LatPt) :=
  F.biUnion faceDirEdges

/-- Unmatched counterclockwise directed boundary edges of `F`. -/
def bdryDirEdges (F : Finset TriFace) : Finset (LatPt × LatPt) :=
  (allDirEdges F).filter (fun e => (e.2, e.1) ∉ allDirEdges F)

/-- `F` is a discrete domain (a closed topological disk formed by faces of `𝒯`) with
counterclockwise simple boundary cycle `bdry : Fin L → LatPt`. -/
def IsDiscreteDomain (F : Finset TriFace) (L : ℕ) (bdry : Fin L → LatPt) : Prop :=
  F.Nonempty ∧
  3 ≤ L ∧
  Function.Injective bdry ∧
  ∀ e : LatPt × LatPt,
    e ∈ bdryDirEdges F ↔
      ∃ i j : Fin L, j.val = (i.val + 1) % L ∧ e = (bdry i, bdry j)

/-- Unit-period piecewise-linear parametrization of the discrete boundary cycle `bdry` on `δ𝒯`. -/
noncomputable def polyCurve (δ : ℝ) (L : ℕ) (bdry : Fin L → LatPt) (t : ℝ) : ℂ :=
  if hL : 0 < L then
    let s : ℝ := Int.fract t * (L : ℝ)
    let i : ℕ := Int.toNat (Int.floor s)
    let α : ℝ := s - (i : ℝ)
    ((1 - α : ℝ) : ℂ) * latPt δ (bdry ⟨i % L, Nat.mod_lt i hL⟩) +
      (α : ℂ) * latPt δ (bdry ⟨(i + 1) % L, Nat.mod_lt (i + 1) hL⟩)
  else 0

/-- Safe indexing of the discrete boundary cycle `bdry` at natural index `idx`. -/
def bdryPt (L : ℕ) (bdry : Fin L → LatPt) (idx : ℕ) : LatPt :=
  if h : idx < L then bdry ⟨idx, h⟩ else (0, 0)

/-- Counterclockwise discrete boundary arc `[bdry a, bdry b]` for `0 ≤ a ≤ b < L`. -/
def bdryArc (L : ℕ) (bdry : Fin L → LatPt) (a b : ℕ) : Set LatPt :=
  {v : LatPt | ∃ j : Fin L, a ≤ j.val ∧ j.val ≤ b ∧ bdry j = v}

/-- Spin value `±1` of a site under configuration `σ`. -/
noncomputable def evalSpin (F : Finset TriFace) (σ : {v // v ∈ domainVerts F} → Bool)
    (v : LatPt) : ℝ :=
  if hv : v ∈ domainVerts F then (if σ ⟨v, hv⟩ then 1 else -1) else 0

/-- Unnormalized Ising Boltzmann weight `exp(β ∑_{zz'} σ_z σ_{z'})` with free boundary
conditions. -/
noncomputable def isingWeight (F : Finset TriFace) (β : ℝ)
    (σ : {v // v ∈ domainVerts F} → Bool) : ℝ :=
  Real.exp (β * ∑ e ∈ domainEdges F, evalSpin F σ e.1 * evalSpin F σ e.2)

/-- Existence of a `+1` spin path in `Ω_δ` connecting `arc1` to `arc2`. -/
def HasPlusCrossing (F : Finset TriFace) (arc1 arc2 : Set LatPt)
    (σ : {v // v ∈ domainVerts F} → Bool) : Prop :=
  ∃ (m : ℕ) (p : Fin (m + 1) → LatPt),
    p ⟨0, Nat.zero_lt_succ m⟩ ∈ arc1 ∧
    p ⟨m, Nat.lt_succ_self m⟩ ∈ arc2 ∧
    (∀ j : Fin (m + 1), ∃ hv : p j ∈ domainVerts F, σ ⟨p j, hv⟩ = true) ∧
    (∀ j : Fin m,
      (p j.castSucc, p j.succ) ∈ domainEdges F ∨
      (p j.succ, p j.castSucc) ∈ domainEdges F)

open scoped Classical in
/-- Crossing probability `P_{Ω_δ, β}(arc1 ↔⁺ arc2)` under the free-boundary Ising model. -/
noncomputable def crossingProb (F : Finset TriFace) (β : ℝ) (arc1 arc2 : Set LatPt) : ℝ :=
  (∑ σ : {v // v ∈ domainVerts F} → Bool,
    if HasPlusCrossing F arc1 arc2 σ then isingWeight F β σ else 0) /
  (∑ σ : {v // v ∈ domainVerts F} → Bool, isingWeight F β σ)

/-- The vertices `w₁ = e^{2πi/3}`, `w₂ = e^{4πi/3}`, `w₃ = 1` of the equilateral triangle `Δ`. -/
noncomputable def triVert (k : Fin 3) : ℂ :=
  Complex.exp (2 * (Real.pi : ℂ) * Complex.I * ((k.val + 1 : ℕ) : ℂ) / 3)

/-- Interior of the equilateral triangle `Δ` with vertices `w₁, w₂, w₃`. -/
def equilatTriInt : Set ℂ :=
  {z : ℂ | ∃ a b c : ℝ,
    0 < a ∧ 0 < b ∧ 0 < c ∧ a + b + c = 1 ∧
    z = (a : ℂ) * triVert 0 + (b : ℂ) * triVert 1 + (c : ℂ) * triVert 2}

/-- Closure of the equilateral triangle `Δ` with vertices `w₁, w₂, w₃`. -/
def equilatTriClosed : Set ℂ :=
  {z : ℂ | ∃ a b c : ℝ,
    0 ≤ a ∧ 0 ≤ b ∧ 0 ≤ c ∧ a + b + c = 1 ∧
    z = (a : ℂ) * triVert 0 + (b : ℂ) * triVert 1 + (c : ℂ) * triVert 2}

/-- `(Ω; x₁, b, x₂, x₃)` is a Jordan domain with boundary parametrization `γ`, four marked
boundary points in counterclockwise order, and conformal map `Φ` onto `Δ` sending `x_k ↦ w_k`
and `b` into the open side `(w₁, w₂)`. (Note: `γ` is forced counterclockwise by the uniform
convergence of the counterclockwise discrete boundaries `polyCurve` to `γ`.) -/
def IsJordanQuad (Ω : Set ℂ) (γ : ℝ → ℂ) (x1 b x2 x3 : ℂ) (Φ : ℂ → ℂ) : Prop :=
  IsOpen Ω ∧
  IsCompact (closure Ω) ∧
  Continuous γ ∧
  (∀ t : ℝ, γ (t + 1) = γ t) ∧
  Set.InjOn γ (Set.Ico (0 : ℝ) 1) ∧
  γ '' Set.Ico (0 : ℝ) 1 = frontier Ω ∧
  (∃ tb t2 t3 : ℝ,
    0 < tb ∧ tb < t2 ∧ t2 < t3 ∧ t3 < 1 ∧
    γ 0 = x1 ∧ γ tb = b ∧ γ t2 = x2 ∧ γ t3 = x3) ∧
  ContinuousOn Φ (closure Ω) ∧
  DifferentiableOn ℂ Φ Ω ∧
  Set.BijOn Φ Ω equilatTriInt ∧
  Set.BijOn Φ (closure Ω) equilatTriClosed ∧
  Φ x1 = triVert 0 ∧ Φ x2 = triVert 1 ∧ Φ x3 = triVert 2 ∧
  (∃ s : ℝ, 0 < s ∧ s < 1 ∧
    Φ b = ((1 - s : ℝ) : ℂ) * triVert 0 + (s : ℂ) * triVert 1)

/-- Conjecture 1.1 of Yu Feng (arXiv:2611.35535): Cardy's formula for `+1` spin-cluster crossings
of the ferromagnetic Ising model on the triangular lattice `δ𝒯` for every inverse temperature
`β ∈ (0, (1/4) log 3)`. -/
theorem main :
    ∀ (β : ℝ), 0 < β → β < Real.log 3 / 4 →
      ∀ (Ω : Set ℂ) (γ : ℝ → ℂ) (x1 b x2 x3 : ℂ) (Φ : ℂ → ℂ),
        IsJordanQuad Ω γ x1 b x2 x3 Φ →
        ∀ (δ : ℕ → ℝ) (F : ℕ → Finset TriFace) (L : ℕ → ℕ)
          (bdry : ∀ k, Fin (L k) → LatPt)
          (ib i2 i3 : ℕ → ℕ) (h : ℕ → ℝ → ℝ),
          (∀ k, 0 < δ k) →
          Tendsto δ atTop (𝓝 0) →
          (∀ k, IsDiscreteDomain (F k) (L k) (bdry k)) →
          (∀ k, 0 < ib k ∧ ib k < i2 k ∧ i2 k < i3 k ∧ i3 k < L k) →
          (∀ k, Continuous (h k) ∧ StrictMono (h k) ∧ ∀ t : ℝ, h k (t + 1) = h k t + 1) →
          (∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ k ≥ N, ∀ t : ℝ,
            ‖polyCurve (δ k) (L k) (bdry k) (h k t) - γ t‖ < ε) →
          Tendsto (fun k => latPt (δ k) (bdryPt (L k) (bdry k) 0)) atTop (𝓝 x1) →
          Tendsto (fun k => latPt (δ k) (bdryPt (L k) (bdry k) (ib k))) atTop (𝓝 b) →
          Tendsto (fun k => latPt (δ k) (bdryPt (L k) (bdry k) (i2 k))) atTop (𝓝 x2) →
          Tendsto (fun k => latPt (δ k) (bdryPt (L k) (bdry k) (i3 k))) atTop (𝓝 x3) →
          Tendsto
            (fun k =>
              crossingProb (F k) β
                (bdryArc (L k) (bdry k) 0 (ib k))
                (bdryArc (L k) (bdry k) (i2 k) (i3 k)))
            atTop (𝓝 (‖Φ b - triVert 0‖ / ‖triVert 1 - triVert 0‖)) := by
  sorry

end OMA.S_high_temp_ising_cardy_formula_triangular

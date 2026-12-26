import Mathlib.Geometry.Manifold.Instances.Real
import Mathlib.Geometry.Manifold.Instances.Sphere
import Mathlib.Geometry.Manifold.IsManifold.InteriorBoundary
import Mathlib.Geometry.Manifold.VectorBundle.Tangent

/-!
# Is there a framed nullbordism of $T^4$ with an action of $T^4$ that extends the self-action?

Source: https://mathoverflow.net/questions/432398

Asked by kiran on MathOverflow: under the Pontryagin-Thom identification of the stable homotopy
groups of spheres with the stably framed bordism groups, `η ∈ π_1(𝕊)` is represented by `S^1`
with its Lie group framing, and `η^k` is represented by the `k`-torus `T^k` with its Lie group
framing; since `η^4 = 0`, `T^4` (and hence every `T^k` for `k ≥ 4`) admits a stably framed
nullbordism. Does there exist a stably framed nullbordism of `T^4` (or more generally of any
`T^k` with `k ≥ 4`) carrying a smooth action of `T^k` whose restriction to the boundary agrees
with the standard left-translation action of `T^k` on itself?
-/

namespace OMA.S_mo_432398

open scoped Manifold ContDiff

universe u

/-- The standard `k`-dimensional torus `T^k = (S^1)^k`, realized as `Fin k → Circle`. -/
abbrev Torus (k : ℕ) : Type := Fin k → Circle

/-- The product smooth model with corners on `T^k = Fin k → Circle`. -/
noncomputable def torusModel (k : ℕ) :
    ModelWithCorners ℝ (Fin k → EuclideanSpace ℝ (Fin 1))
      (ModelPi fun _ : Fin k => EuclideanSpace ℝ (Fin 1)) :=
  ModelWithCorners.pi fun _ : Fin k => 𝓡 1

/-- The `j`-th vector of the canonical left-invariant Lie group framing of `T^k` at `g`, obtained
by differentiating the left-translated `j`-th circle subgroup
`t ↦ g * update 1 j (Circle.exp t)` at `t = 0`. -/
noncomputable def torusLieFrame (k : ℕ) (g : Torus k) (j : Fin k) :
    TangentSpace (torusModel k) g :=
  mfderiv 𝓘(ℝ, ℝ) (torusModel k)
    (fun t : ℝ => g * Function.update (1 : Torus k) j (Circle.exp t)) 0 (1 : ℝ)

/-- A map `ι : T^k → W` is a smooth diffeomorphic identification of `T^k` with the boundary `∂W`
of a smooth `(k + 1)`-manifold with boundary `W` when it is `C^∞`, a topological embedding with
image `(𝓡∂ (k + 1)).boundary W`, and an immersion at every point of `T^k`. -/
def IsBoundaryIdentification (k : ℕ) {W : Type u} [TopologicalSpace W]
    [ChartedSpace (EuclideanHalfSpace (k + 1)) W] (ι : Torus k → W) : Prop :=
  ContMDiff (torusModel k) (𝓡∂ (k + 1)) ∞ ι ∧
    Topology.IsEmbedding ι ∧
    Set.range ι = (𝓡∂ (k + 1)).boundary W ∧
    ∀ g : Torus k, Function.Injective (mfderiv (torusModel k) (𝓡∂ (k + 1)) ι g)

/-- A continuous outward-pointing tangent vector field `ν` along a boundary identification
`ι : T^k → W`: in `chartAt (EuclideanHalfSpace (k + 1)) (ι g)`, where `W` is locally modeled on
`{y | 0 ≤ y 0}`, the `0`-th coordinate of `ν g` is strictly negative. -/
def IsOutwardNormalField (k : ℕ) {W : Type u} [TopologicalSpace W]
    [ChartedSpace (EuclideanHalfSpace (k + 1)) W] [IsManifold (𝓡∂ (k + 1)) ∞ W]
    (ι : Torus k → W) (ν : (g : Torus k) → TangentSpace (𝓡∂ (k + 1)) (ι g)) : Prop :=
  Continuous (fun g : Torus k =>
      (⟨ι g, ν g⟩ : TangentBundle (𝓡∂ (k + 1)) W)) ∧
    ∀ g : Torus k, (show EuclideanSpace ℝ (Fin (k + 1)) from ν g).ofLp 0 < 0

/-- The stabilized boundary Lie framing of `TW|_{∂W} ⊕ ℝ^N` along `ι : T^k → W` (using the
standard outward-normal-first convention): vector `0` is the outward normal `(ν g, 0)`, the next
`k` vectors are the pushforwards `(dι_g (torusLieFrame k g j), 0)` of the canonical left-invariant
framing of `T^k`, and the final `N` vectors are the standard basis of `ℝ^N`. -/
noncomputable def stabilizedBoundaryLieFrame (k N : ℕ) {W : Type u} [TopologicalSpace W]
    [ChartedSpace (EuclideanHalfSpace (k + 1)) W] [IsManifold (𝓡∂ (k + 1)) ∞ W]
    (ι : Torus k → W) (ν : (g : Torus k) → TangentSpace (𝓡∂ (k + 1)) (ι g)) (g : Torus k) :
    Fin ((1 + k) + N) → TangentSpace (𝓡∂ (k + 1)) (ι g) × (Fin N → ℝ) :=
  Fin.addCases
    (Fin.addCases
      (fun _ : Fin 1 => (ν g, 0))
      (fun j : Fin k => (mfderiv (torusModel k) (𝓡∂ (k + 1)) ι g (torusLieFrame k g j), 0)))
    (fun r : Fin N => (0, Pi.single r 1))

/-- A continuous stable framing of `W` with stabilization rank `N`: a continuous fiberwise linear
equivalence `TW ⊕ ℝ^N ≃ ℝ^{(1 + k) + N}`. -/
def IsStableFraming (k N : ℕ) {W : Type u} [TopologicalSpace W]
    [ChartedSpace (EuclideanHalfSpace (k + 1)) W] [IsManifold (𝓡∂ (k + 1)) ∞ W]
    (Φ : (x : W) → (TangentSpace (𝓡∂ (k + 1)) x × (Fin N → ℝ)) ≃L[ℝ]
      (Fin ((1 + k) + N) → ℝ)) : Prop :=
  Continuous fun p : TangentBundle (𝓡∂ (k + 1)) W × (Fin N → ℝ) => Φ p.1.1 (p.1.2, p.2)

/-- A stable framing `Φ` of `W` restricts on `∂W` to the Lie group framing of `T^k` when, for some
continuous outward-pointing vector field `ν` along `ι`, the restricted trivialization `Φ ∘ ι` is
homotopic through continuous trivializations of `TW|_{∂W} ⊕ ℝ^N` to the trivialization sending
`stabilizedBoundaryLieFrame k N ι ν` to the standard basis of `ℝ^{(1 + k) + N}`. -/
def RestrictsToLieFraming (k N : ℕ) {W : Type u} [TopologicalSpace W]
    [ChartedSpace (EuclideanHalfSpace (k + 1)) W] [IsManifold (𝓡∂ (k + 1)) ∞ W]
    (ι : Torus k → W) (Φ : (x : W) → (TangentSpace (𝓡∂ (k + 1)) x × (Fin N → ℝ)) ≃L[ℝ]
      (Fin ((1 + k) + N) → ℝ)) : Prop :=
  ∃ ν : (g : Torus k) → TangentSpace (𝓡∂ (k + 1)) (ι g),
    IsOutwardNormalField k ι ν ∧
    ∃ Ψ : unitInterval → (g : Torus k) →
        (TangentSpace (𝓡∂ (k + 1)) (ι g) × (Fin N → ℝ)) ≃L[ℝ] (Fin ((1 + k) + N) → ℝ),
      Continuous (fun q : unitInterval × Torus k × (Fin ((1 + k) + N) → ℝ) =>
        ((⟨ι q.2.1, ((Ψ q.1 q.2.1).symm q.2.2).1⟩ : TangentBundle (𝓡∂ (k + 1)) W),
          ((Ψ q.1 q.2.1).symm q.2.2).2)) ∧
      (∀ g : Torus k, Ψ 0 g = Φ (ι g)) ∧
      ∀ (g : Torus k) (i : Fin ((1 + k) + N)),
        Ψ 1 g (stabilizedBoundaryLieFrame k N ι ν g i) = Pi.single i 1

/-- The `k`-torus `T^k` (with its Lie group framing) admits a compact smooth stably framed
nullbordism `W` carrying a smooth `T^k`-action that restricts to left translation on `∂W ≅ T^k`. -/
def HasEquivariantActionFramedNullbordism (k : ℕ) : Prop :=
  ∃ (W : Type u) (_ : TopologicalSpace W) (_ : T2Space W) (_ : CompactSpace W)
    (_ : ChartedSpace (EuclideanHalfSpace (k + 1)) W)
    (_ : IsManifold (𝓡∂ (k + 1)) ∞ W)
    (_ : MulAction (Torus k) W)
    (ι : Torus k → W) (N : ℕ)
    (Φ : (x : W) → (TangentSpace (𝓡∂ (k + 1)) x × (Fin N → ℝ)) ≃L[ℝ]
      (Fin ((1 + k) + N) → ℝ)),
    ContMDiff ((torusModel k).prod (𝓡∂ (k + 1))) (𝓡∂ (k + 1)) ∞
      (fun p : Torus k × W => p.1 • p.2) ∧
    IsBoundaryIdentification k ι ∧
    (∀ g h : Torus k, g • ι h = ι (g * h)) ∧
    IsStableFraming k N Φ ∧
    RestrictsToLieFraming k N ι Φ

/-- MathOverflow 432398: does there exist `k ≥ 4` (in particular `k = 4`) such that `T^k` with its
Lie group framing admits a compact smooth stably framed nullbordism with a smooth `T^k`-action
restricting to left translation on the boundary? -/
theorem main : ∃ k : ℕ, 4 ≤ k ∧ HasEquivariantActionFramedNullbordism.{u} k := by
  sorry

end OMA.S_mo_432398

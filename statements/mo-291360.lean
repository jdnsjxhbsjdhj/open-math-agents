import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Geometry.Manifold.ContMDiff.Defs
import Mathlib.Geometry.Manifold.Instances.Real
import Mathlib.Geometry.Manifold.IsManifold.Basic
import Mathlib.Geometry.Manifold.MFDeriv.Defs

/-!
# Perturbation of a smooth manifold and transversality

Let `M` be a compact smooth (`C^∞`) boundaryless manifold, let `N ⊆ M` be a compact embedded
smooth submanifold, and let `f : M → M` be a fixed smooth diffeomorphism with no periodic
points in `M`. Can one smoothly perturb `N` (via an arbitrarily `C^∞`-small smooth ambient
isotopy `Φ` of `M` starting at `id_M`) to a compact embedded smooth submanifold
`Ñ = Φ₁(N) ⊆ M` such that `Ñ` and `f(Ñ)` are transverse?

Source: https://mathoverflow.net/questions/291360
-/

namespace OMA.S_mo_291360

open scoped Manifold ContDiff

/-- A subset `N` of a smooth `m`-manifold `M` is an embedded smooth (`C^∞`) submanifold of
dimension `n ≤ m`. -/
def IsEmbeddedSmoothSubmanifold (m n : ℕ) {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin m)) M] (N : Set M) : Prop :=
  n ≤ m ∧
  ∀ p ∈ N,
    ∃ (U : Set M) (V : Set (EuclideanSpace ℝ (Fin m)))
      (φ : M → EuclideanSpace ℝ (Fin m)) (ψ : EuclideanSpace ℝ (Fin m) → M),
      IsOpen U ∧ IsOpen V ∧ p ∈ U ∧
      Set.MapsTo φ U V ∧ Set.MapsTo ψ V U ∧
      Set.LeftInvOn ψ φ U ∧ Set.RightInvOn ψ φ V ∧
      ContMDiffOn (𝓡 m) 𝓘(ℝ, EuclideanSpace ℝ (Fin m)) ∞ φ U ∧
      ContMDiffOn 𝓘(ℝ, EuclideanSpace ℝ (Fin m)) (𝓡 m) ∞ ψ V ∧
      φ p = 0 ∧
      φ '' (U ∩ N) = V ∩ {z | ∀ i : Fin m, n ≤ (i : ℕ) → z i = 0}

/-- A map `f : M → M` is a `C^∞` diffeomorphism of a smooth `m`-manifold `M`. -/
def IsSmoothDiffeo (m : ℕ) {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin m)) M] (f : M → M) : Prop :=
  ∃ g : M → M,
    Function.LeftInverse g f ∧ Function.RightInverse g f ∧
    ContMDiff (𝓡 m) (𝓡 m) ∞ f ∧ ContMDiff (𝓡 m) (𝓡 m) ∞ g

/-- A self-map `f : M → M` has no periodic points in `M`. -/
def HasNoPeriodicPoints {M : Type*} (f : M → M) : Prop :=
  ∀ (k : ℕ), 1 ≤ k → ∀ x : M, f^[k] x ≠ x

/-- The tangent space `T_p N ⊆ T_p M` of a submanifold `N ⊆ M` at `p`, realized as velocities
of differentiable curves in `M` passing through `p` and locally contained in `N`. -/
def submanifoldTangent (m : ℕ) {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin m)) M] (N : Set M) (p : M) :
    Set (TangentSpace (𝓡 m) p) :=
  {v | ∃ c : ℝ → M,
    c 0 = p ∧ (∀ᶠ t in nhds (0 : ℝ), c t ∈ N) ∧
    MDifferentiableAt 𝓘(ℝ, ℝ) (𝓡 m) c 0 ∧
    mfderiv 𝓘(ℝ, ℝ) (𝓡 m) c 0 (1 : ℝ) = v}

/-- Two submanifolds `N₁, N₂ ⊆ M` are transverse if `T_p N₁ + T_p N₂ = T_p M` at every
intersection point `p ∈ N₁ ∩ N₂`. -/
def AreTransverse (m : ℕ) {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin m)) M] (N₁ N₂ : Set M) : Prop :=
  ∀ p ∈ N₁ ∩ N₂, ∀ v : TangentSpace (𝓡 m) p,
    ∃ v₁ ∈ submanifoldTangent m N₁ p, ∃ v₂ ∈ submanifoldTangent m N₂ p, v₁ + v₂ = v

/-- `Φ : ℝ → M → M` is a smooth (`C^∞`) ambient isotopy of `M` starting at `Φ 0 = id_M` and
staying within the `C^0` neighborhood `W` of the diagonal and the `C^r` chart tolerance `ε`
on the compact sets `K i ⊆ (chartAt (c i)).source` throughout `t ∈ [0, 1]`. -/
def IsCrSmallSmoothIsotopy (m : ℕ) {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin m)) M]
    (W : Set (M × M)) (r s : ℕ) (ε : ℝ) (c : Fin s → M) (K : Fin s → Set M)
    (Φ : ℝ → M → M) : Prop :=
  ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 m)) (𝓡 m) ∞ (Function.uncurry Φ) ∧
  (∀ t : ℝ, IsSmoothDiffeo m (Φ t)) ∧
  (∀ x : M, Φ 0 x = x) ∧
  (∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ x : M, (x, Φ t x) ∈ W) ∧
  ∀ (i : Fin s), ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ x ∈ K i,
    Φ t x ∈ (chartAt (EuclideanSpace ℝ (Fin m)) (c i)).source ∧
    ∀ k ≤ r,
      ‖iteratedFDeriv ℝ k
          ((chartAt (EuclideanSpace ℝ (Fin m)) (c i)) ∘ Φ t ∘
            (chartAt (EuclideanSpace ℝ (Fin m)) (c i)).symm)
          (chartAt (EuclideanSpace ℝ (Fin m)) (c i) x) -
        iteratedFDeriv ℝ k id
          (chartAt (EuclideanSpace ℝ (Fin m)) (c i) x)‖ < ε

theorem main :
    ∀ (m n : ℕ) (M : Type*) [TopologicalSpace M] [T2Space M] [CompactSpace M]
      [ChartedSpace (EuclideanSpace ℝ (Fin m)) M] [IsManifold (𝓡 m) ∞ M]
      (N : Set M), IsCompact N → IsEmbeddedSmoothSubmanifold m n N →
      ∀ (f : M → M), IsSmoothDiffeo m f → HasNoPeriodicPoints f →
      ∀ (W : Set (M × M)), IsOpen W → (∀ x : M, (x, x) ∈ W) →
      ∀ (r s : ℕ) (ε : ℝ), 0 < ε →
      ∀ (c : Fin s → M) (K : Fin s → Set M),
        (∀ i : Fin s, IsCompact (K i) ∧
          K i ⊆ (chartAt (EuclideanSpace ℝ (Fin m)) (c i)).source) →
      ∃ Φ : ℝ → M → M,
        IsCrSmallSmoothIsotopy m W r s ε c K Φ ∧
        IsCompact (Φ 1 '' N) ∧
        IsEmbeddedSmoothSubmanifold m n (Φ 1 '' N) ∧
        AreTransverse m (Φ 1 '' N) (f '' (Φ 1 '' N)) := by
  sorry

end OMA.S_mo_291360

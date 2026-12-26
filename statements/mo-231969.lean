import Mathlib

/- Linear algebra core of the Mukai and Kobayashi symplectic form on moduli of simple bundles.
First part: in a finite dimensional symplectic space of infinitesimal deformations with an isotropic
infinitesimal gauge action d, the form descends to the tangent space ker(moment map) / im d and is
alternating and nondegenerate there. Second part: for a nondegenerate skew form s on cotangent
directions, the trace pairing on matrix valued one forms is alternating and nondegenerate, which is the
pointwise model of the form on Ext^1(E,E). -/
namespace OMA.S_mo_231969

def tracePairing {K : Type} [Field K] {m r : ℕ} (s : Matrix (Fin m) (Fin m) K)
    (α β : Fin m → Matrix (Fin r) (Fin r) K) : K :=
  ∑ i, ∑ j, s i j * (α i * β j).trace

theorem main :
    (∀ (K V G : Type) [Field K] [AddCommGroup V] [Module K V] [FiniteDimensional K V]
        [AddCommGroup G] [Module K G] (B : LinearMap.BilinForm K V) (d : G →ₗ[K] V),
        B.IsAlt → B.Nondegenerate → (∀ g h : G, B (d g) (d h) = 0) →
        ∀ Z : Submodule K V, (∀ v, v ∈ Z ↔ ∀ g, B (d g) v = 0) →
          (∀ g, d g ∈ Z) ∧
          ∃ ω : LinearMap.BilinForm K (Z ⧸ (LinearMap.range d).comap Z.subtype),
            (∀ u v : Z, ω (Submodule.Quotient.mk u) (Submodule.Quotient.mk v) = B u v) ∧
            ω.IsAlt ∧ ω.Nondegenerate) ∧
    (∀ (K : Type) [Field K] (m r : ℕ) (s : Matrix (Fin m) (Fin m) K),
        (∀ i j, s j i = - s i j) → (∀ i, s i i = 0) → s.det ≠ 0 →
        (∀ α : Fin m → Matrix (Fin r) (Fin r) K, tracePairing s α α = 0) ∧
        (∀ α : Fin m → Matrix (Fin r) (Fin r) K, (∀ β, tracePairing s α β = 0) → α = 0)) := by
  sorry

end OMA.S_mo_231969

import Mathlib

namespace OMA.S_mo_393991


/- A net of two forms: Om w is the two form on V attached to w in W. -/
variable {K V W : Type} [Field K] [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]

/- Vectors orthogonal to v under every form of the family. -/
def perp (Om : W →ₗ[K] V →ₗ[K] V →ₗ[K] K) (v : V) : Submodule K V :=
  ⨅ w, LinearMap.ker (Om w v)

/- Forms of the family having v in their radical. -/
def forms (Om : W →ₗ[K] V →ₗ[K] V →ₗ[K] K) (v : V) : Submodule K W :=
  LinearMap.ker (Om.flip v)

/- A subspace isotropic for all forms of the family. -/
def Isotropic (Om : W →ₗ[K] V →ₗ[K] V →ₗ[K] K) (U : Submodule K V) : Prop :=
  ∀ w, ∀ a ∈ U, ∀ b ∈ U, Om w a b = 0

theorem main :
    ∀ (K V W : Type) [Field K] [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]
      [FiniteDimensional K V] [FiniteDimensional K W],
      Module.finrank K V = 6 → Module.finrank K W = 5 →
      ∀ Om : W →ₗ[K] V →ₗ[K] V →ₗ[K] K, (∀ w x, Om w x x = 0) →
      ∀ v : V, v ≠ 0 →
        Module.finrank K (perp Om v) = Module.finrank K (forms Om v) + 1 ∧
        ((∃ U : Submodule K V, Module.finrank K U = 2 ∧ v ∈ U ∧ Isotropic Om U) ↔
          ∃ w : W, w ≠ 0 ∧ Om w v = 0) ∧
        (Module.finrank K (forms Om v) = 1 →
          Module.finrank K (perp Om v) = 2 ∧ Isotropic Om (perp Om v) ∧
          ∀ U : Submodule K V, Module.finrank K U = 2 → v ∈ U → Isotropic Om U → U = perp Om v) := by
  sorry

end OMA.S_mo_393991

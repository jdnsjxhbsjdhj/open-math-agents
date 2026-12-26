import Mathlib

/-!
# Two quantizations with the same observables have a unique natural identification

Source: https://mathoverflow.net/questions/72311

The post asks whether the spaces obtained from the character variety of a closed surface by a Kahler
polarization and by a real polarization are naturally isomorphic, where natural means equivariant for
the mapping class group.

`V` and `W` are the two spaces, `X i` and `Y i` the operators of the same observables on them (holonomies
along curves), `ρ` and `σ` the actions of the mapping class group, which may be projective.
-/

namespace OMA.S_mo_72311

open Module

variable {Γ ι V W : Type*} [Group Γ] [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]

/-- The action `ρ` permutes the operators `X i` as prescribed by `act`, up to the scalars `χ`. -/
def Covariant (act : Γ → ι → ι) (χ : Γ → ι → ℂ) (X : ι → End ℂ V) (ρ : Γ → V ≃ₗ[ℂ] V) : Prop :=
  ∀ γ i v, ρ γ (X i v) = χ γ i • X (act γ i) (ρ γ v)

/-- There is an isomorphism that identifies the operators, it is unique up to a scalar, it is
equivariant up to scalars, and it is equivariant if the actions are linear and `Γ` is perfect. -/
def NaturallyIso (X : ι → End ℂ V) (Y : ι → End ℂ W) (ρ : Γ → V ≃ₗ[ℂ] V) (σ : Γ → W ≃ₗ[ℂ] W) :
    Prop :=
  ∃ T : V ≃ₗ[ℂ] W, (∀ i v, T (X i v) = Y i (T v)) ∧
    (∀ T' : V →ₗ[ℂ] W, (∀ i v, T' (X i v) = Y i (T' v)) → ∃ z : ℂ, ∀ v, T' v = z • T v) ∧
    (∀ γ, ∃ s : ℂ, s ≠ 0 ∧ ∀ v, T (ρ γ v) = s • σ γ (T v)) ∧
    ((∀ γ δ v, ρ (γ * δ) v = ρ γ (ρ δ v)) → (∀ γ δ w, σ (γ * δ) w = σ γ (σ δ w)) →
      Group.IsPerfect Γ → ∀ γ v, T (ρ γ v) = σ γ (T v))

/-- A representation of the finite Heisenberg group with cocycle `c`. -/
structure IsHeisenberg {E : Type*} [AddCommGroup E] (c : E → E → ℂ) (U : E → End ℂ V) : Prop where
  zero : U 0 = 1
  mul : ∀ a b, U a * U b = c a b • U (a + b)

theorem main :
    -- any algebra `A` of observables (for `SU(2)`, a skein algebra) that acts irreducibly on both
    -- spaces, i.e. onto all endomorphisms, with the same kernel
    (∀ {Γ V W A : Type*} [Group Γ] [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
      [Ring A] [Algebra ℂ A] (p : A →ₐ[ℂ] End ℂ V) (q : A →ₐ[ℂ] End ℂ W),
      Function.Surjective p → Function.Surjective q → (∀ a, p a = 0 ↔ q a = 0) →
      ∀ (act : Γ → A → A) (χ : Γ → A → ℂ) (ρ : Γ → V ≃ₗ[ℂ] V) (σ : Γ → W ≃ₗ[ℂ] W),
        Covariant act χ p ρ → Covariant act χ q σ → NaturallyIso p q ρ σ) ∧
    -- the group `U(1)`: `E` is the first homology with coefficients in `ℤ/k`, the two spaces have
    -- the dimension `k ^ g` found for both polarizations, and the hypothesis on operators is automatic
    (∀ {Γ V W E : Type*} [Group Γ] [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
      [AddCommGroup E] [Finite E] (c : E → E → ℂ),
      (∀ a b, c a b ≠ 0) → (∀ a, a ≠ 0 → ∃ b, c a b ≠ c b a) →
      ∀ (X : E → End ℂ V) (Y : E → End ℂ W), IsHeisenberg c X → IsHeisenberg c Y →
        finrank ℂ V ^ 2 = Nat.card E → finrank ℂ W ^ 2 = Nat.card E →
      ∀ (act : Γ → E → E) (χ : Γ → E → ℂ) (ρ : Γ → V ≃ₗ[ℂ] V) (σ : Γ → W ≃ₗ[ℂ] W),
        Covariant act χ X ρ → Covariant act χ Y σ → NaturallyIso X Y ρ σ) := by
  sorry

end OMA.S_mo_72311

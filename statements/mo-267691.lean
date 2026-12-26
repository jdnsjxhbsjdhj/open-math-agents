import Mathlib

/-!
# Flat unitary bundles against flat U(1) line bundles as objects of the Fukaya category

Source: https://mathoverflow.net/questions/267691

The post compares two conventions for the objects of the category attached to a symplectic manifold: Lagrangians L with a flat
U(1) line bundle, and Lagrangians with a flat unitary vector bundle of any rank. This file decides when the second kind of
object is only a direct sum of objects of the first kind.

A flat unitary bundle of rank n on a connected L is given by its holonomy, a homomorphism from the fundamental group G of L to
U(n), up to conjugation. `IsSumOfLines ρ` says that a unitary change of frame makes all the holonomies diagonal, with characters
G → U(1) on the diagonal: the bundle is an orthogonal direct sum of flat U(1) line bundles. `main` states:

1. The bundle is a sum of flat line bundles if and only if its holonomies commute with each other.
2. So on a Lagrangian with abelian fundamental group, for example a circle or a torus of any dimension, every flat unitary
   bundle is a sum of flat U(1) line bundles, and the two conventions differ only by direct sums.
3. In general they differ. The quaternion group of order 8 is the fundamental group of the quotient of the 3-sphere by this
   group, which is a Lagrangian (the zero section) in its cotangent bundle. It has a flat U(2) bundle that is not a sum of
   line bundles. The only matrices that commute with all its holonomies are the scalars, that is, the flat endomorphisms of
   the bundle are the scalars.
-/

namespace OMA.S_mo_267691

/-- The flat unitary bundle with holonomy `ρ` is an orthogonal direct sum of flat U(1) line bundles. -/
def IsSumOfLines {G : Type} [Group G] {n : ℕ} (ρ : G →* Matrix.unitaryGroup (Fin n) ℂ) : Prop :=
  ∃ U ∈ Matrix.unitaryGroup (Fin n) ℂ, ∃ χ : Fin n → G →* unitary ℂ,
    ∀ g, star U * (ρ g : Matrix (Fin n) (Fin n) ℂ) * U = Matrix.diagonal fun k => (χ k g : ℂ)

theorem main :
    (∀ (G : Type) [Group G] (n : ℕ) (ρ : G →* Matrix.unitaryGroup (Fin n) ℂ),
      IsSumOfLines ρ ↔ ∀ g h, ρ g * ρ h = ρ h * ρ g) ∧
    (∀ (G : Type) [CommGroup G] (n : ℕ) (ρ : G →* Matrix.unitaryGroup (Fin n) ℂ), IsSumOfLines ρ) ∧
    (∃ ρ : QuaternionGroup 2 →* Matrix.unitaryGroup (Fin 2) ℂ, ¬ IsSumOfLines ρ ∧
      ∀ A : Matrix (Fin 2) (Fin 2) ℂ,
        (∀ g, A * (ρ g : Matrix (Fin 2) (Fin 2) ℂ) = (ρ g : Matrix (Fin 2) (Fin 2) ℂ) * A) →
        ∃ z : ℂ, A = z • (1 : Matrix (Fin 2) (Fin 2) ℂ)) := by
  sorry

end OMA.S_mo_267691

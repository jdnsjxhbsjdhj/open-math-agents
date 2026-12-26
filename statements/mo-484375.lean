import Mathlib

/- Representability in A^1-homotopy theory, for the first Chow group. For a regular ring R the group CH^1(Spec R) is the Picard group. Points of P^infinity over R are the rank one direct summands of the free module with countable basis, and a naive A^1-homotopy between two of them is a point over R[t] with the given specializations at t = 0 and t = 1. The theorem says that the first Chow group is represented by P^infinity on affine schemes as soon as it is A^1-invariant (every line bundle on the affine line over R comes from R): naive homotopy classes of maps Spec R to P^infinity are in bijection with Pic R through the class of the tautological line. Conversely A^1-invariance is necessary: if homotopic points over R[t] always have the same class then every line bundle over R[t] comes from R. The condition is checked for fields. Higher Chow groups, equivariant K-theory and cellular homology are not treated. -/
namespace OMA.S_mo_484375

open Polynomial CommRing

/-- Lines in the free module with basis indexed by the natural numbers. -/
def IsLine {R : Type} [CommRing R] (N : Submodule R (ℕ →₀ R)) : Prop :=
  (∃ Q, IsCompl N Q) ∧ Module.Invertible R N

/-- The set of R-points of P^infinity. -/
def PInf (R : Type) [CommRing R] : Type := {N : Submodule R (ℕ →₀ R) // IsLine N}

/-- The class of the tautological line bundle. -/
noncomputable def cls {R : Type} [CommRing R] (N : PInf R) : Pic R :=
  haveI := N.2.2
  Pic.mk R N.1

/-- The specialization at t = a of a submodule over R[t]. -/
noncomputable def specialize {R : Type} [CommRing R] (a : R) (M : Submodule R[X] (ℕ →₀ R[X])) : Submodule R (ℕ →₀ R) :=
  Submodule.span R ((fun v => v.mapRange (evalRingHom a) (map_zero _)) '' (M : Set (ℕ →₀ R[X])))

/-- Naive A^1-homotopy of points of P^infinity. -/
def Homotopic {R : Type} [CommRing R] (N0 N1 : PInf R) : Prop :=
  ∃ M : PInf R[X], specialize 0 M.1 = N0.1 ∧ specialize 1 M.1 = N1.1

/-- A^1-invariance of the Picard group at R: line bundles on the affine line over R are pulled back. -/
def PicInvariant (R : Type) [CommRing R] : Prop :=
  Function.Surjective (Pic.mapAlgebra R R[X])

theorem main :
    (∀ (R : Type) [CommRing R], PicInvariant R →
      ∃ e : Quot (Homotopic (R := R)) ≃ Pic R, ∀ N, e (Quot.mk _ N) = cls N) ∧
    (∀ (R : Type) [CommRing R], (∀ N0 N1 : PInf R[X], Homotopic N0 N1 → cls N0 = cls N1) →
      PicInvariant R) ∧
    (∀ (k : Type) [Field k], PicInvariant k) := by
  sorry

end OMA.S_mo_484375

import Mathlib.Algebra.Category.Grp.AB
import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion
import Mathlib.AlgebraicGeometry.Morphisms.Smooth
import Mathlib.AlgebraicGeometry.ProjectiveSpectrum.Basic
import Mathlib.CategoryTheory.Abelian.GrothendieckCategory.HasExt
import Mathlib.CategoryTheory.Sites.SheafCohomology.Basic
import Mathlib.LinearAlgebra.TensorProduct.Map
import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Mathlib.Topology.Sheaves.Abelian
import Mathlib.Topology.Sheaves.Sheafify

/-!
# Cohomology of `G_a ⊗_ℤ G_a`

Source: https://mathoverflow.net/questions/295041

Question: For a smooth projective variety `X` over a field `k`, is
`H^p(X_Zar, G_a ⊗_ℤ G_a)` related to `H^p(X_Zar, G_a) = H^p(X, O_X)` via tensor
products and direct sums?

We formalize the affirmative answer as a disjunction of two readings:
1. For every smooth projective variety `X` over a field `k` and every `p : ℕ`,
   `H^p(X_Zar, G_a ⊗_ℤ G_a)` is isomorphic as an abelian group to some finite
   direct sum of nonempty finite `ℤ`-tensor products of the groups
   `H^q(X_Zar, G_a)`.
2. For every field `k` and smooth projective varieties `X, Y` over `k`,
   isomorphic Zariski cohomology groups `H^q(X_Zar, G_a) ≃+ H^q(Y_Zar, G_a)` for
   all `q : ℕ` imply isomorphic `H^p(X_Zar, G_a ⊗_ℤ G_a) ≃+
   H^p(Y_Zar, G_a ⊗_ℤ G_a)` for all `p : ℕ` (so any uniform formula built from
   the graded cohomology `H^•(X_Zar, G_a)` determines `H^p(X_Zar, G_a ⊗_ℤ G_a)`).

Disproving `main` simultaneously refutes both readings.
-/

open CategoryTheory AlgebraicGeometry TopologicalSpace Opposite

namespace OMA.S_mo_295041

/-- Projective `n`-space over a field `k`, realized as `Proj k[X_0, ..., X_n]`. -/
noncomputable def projectiveSpace (k : Type) [Field k] (n : ℕ) : Scheme.{0} :=
  letI := MvPolynomial.gradedAlgebra (σ := Fin (n + 1)) (R := k)
  Proj (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) k)

/-- The canonical ring homomorphism from `k` into degree-`0` homogeneous polynomials. -/
noncomputable def coeffToDegZero (k : Type) [Field k] (n : ℕ) :
    k →+* MvPolynomial.homogeneousSubmodule (Fin (n + 1)) k 0 where
  toFun c := ⟨MvPolynomial.C c, MvPolynomial.isHomogeneous_C (Fin (n + 1)) c⟩
  map_one' := Subtype.ext (map_one MvPolynomial.C)
  map_mul' a b := Subtype.ext (map_mul MvPolynomial.C a b)
  map_zero' := Subtype.ext (map_zero MvPolynomial.C)
  map_add' a b := Subtype.ext (map_add MvPolynomial.C a b)

/-- The canonical structure morphism `ℙ^n_k ⟶ Spec k`. -/
noncomputable def projectiveSpaceToSpec (k : Type) [Field k] (n : ℕ) :
    projectiveSpace k n ⟶ Spec (CommRingCat.of k) :=
  letI := MvPolynomial.gradedAlgebra (σ := Fin (n + 1)) (R := k)
  Proj.toSpecZero (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) k) ≫
    Spec.map (CommRingCat.ofHom (coeffToDegZero k n))

/-- A smooth projective variety over `k`: an integral scheme with a smooth morphism to `Spec k`
that factors through a closed immersion into some projective space `ℙ^n_k`. -/
def IsSmoothProjectiveVariety (k : Type) [Field k] (X : Scheme.{0})
    (f : X ⟶ Spec (CommRingCat.of k)) : Prop :=
  IsIntegral X ∧ Smooth f ∧
    ∃ (n : ℕ) (ι : X ⟶ projectiveSpace k n),
      IsClosedImmersion ι ∧ ι ≫ projectiveSpaceToSpec k n = f

/-- The Zariski sheaf `G_a = O_X` of abelian groups on a scheme `X`. -/
noncomputable def gaSheaf (X : Scheme.{0}) : TopCat.Sheaf AddCommGrpCat.{0} X.carrier :=
  (CategoryTheory.sheafCompose (Opens.grothendieckTopology X.carrier)
    (forget₂ RingCat.{0} AddCommGrpCat.{0})).obj
    ((CategoryTheory.sheafCompose (Opens.grothendieckTopology X.carrier)
      (forget₂ CommRingCat.{0} RingCat.{0})).obj X.sheaf)

/-- The diagonal `ℤ`-tensor product functor `A ↦ A ⊗_ℤ A` on abelian groups. -/
noncomputable def abTensorDiag : AddCommGrpCat.{0} ⥤ AddCommGrpCat.{0} where
  obj A := AddCommGrpCat.of (TensorProduct ℤ A A)
  map f :=
    AddCommGrpCat.ofHom
      (TensorProduct.map f.hom.toIntLinearMap f.hom.toIntLinearMap).toAddMonoidHom
  map_id _ :=
    AddCommGrpCat.hom_ext
      (AddMonoidHom.toIntLinearMap_injective
        (TensorProduct.ext' fun _ _ => rfl))
  map_comp _ _ :=
    AddCommGrpCat.hom_ext
      (AddMonoidHom.toIntLinearMap_injective
        (TensorProduct.ext' fun _ _ => rfl))

/-- The presheaf `U ↦ O_X(U) ⊗_ℤ O_X(U)` of abelian groups on `X_Zar`. -/
noncomputable def gaTensorPresheaf (X : Scheme.{0}) :
    TopCat.Presheaf AddCommGrpCat.{0} X.carrier :=
  X.presheaf ⋙ forget₂ CommRingCat.{0} RingCat.{0} ⋙
    forget₂ RingCat.{0} AddCommGrpCat.{0} ⋙ abTensorDiag

/-- The Zariski sheaf `G_a ⊗_ℤ G_a` on `X_Zar`, defined as the sheafification of
`U ↦ O_X(U) ⊗_ℤ O_X(U)`. -/
noncomputable def gaTensorSheaf (X : Scheme.{0}) : TopCat.Sheaf AddCommGrpCat.{0} X.carrier :=
  (CategoryTheory.presheafToSheaf (Opens.grothendieckTopology X.carrier)
    AddCommGrpCat.{0}).obj (gaTensorPresheaf X)

/-- Zariski sheaf cohomology `H^p(X_Zar, F)` of an abelian sheaf `F` on `X`. -/
noncomputable def zarCohom (X : Scheme.{0}) (F : TopCat.Sheaf AddCommGrpCat.{0} X.carrier)
    (p : ℕ) : AddCommGrpCat.{0} :=
  (CategoryTheory.Sheaf.functorH (Opens.grothendieckTopology X.carrier) p).obj F

/-- Iterated `ℤ`-tensor product of a nonempty finite tuple of abelian groups. -/
noncomputable def iterTensor (A : ℕ → AddCommGrpCat.{0}) :
    (r : ℕ) → (Fin (r + 1) → ℕ) → AddCommGrpCat.{0}
  | 0, q => A (q 0)
  | r + 1, q =>
      AddCommGrpCat.of (TensorProduct ℤ (A (q 0)) (iterTensor A r (fun j => q j.succ)))

/-- Affirmative reading of MathOverflow 295041: either `H^p(X_Zar, G_a ⊗_ℤ G_a)` is always a
finite direct sum of nonempty finite `ℤ`-tensor products of the groups `H^q(X_Zar, G_a)`, or
the graded abelian group `H^•(X_Zar, G_a)` uniformly determines `H^p(X_Zar, G_a ⊗_ℤ G_a)`. -/
theorem main :
    (∀ (k : Type) [Field k] (X : Scheme.{0}) (f : X ⟶ Spec (CommRingCat.of k)),
      IsSmoothProjectiveVariety k X f →
      ∀ p : ℕ, ∃ (m : ℕ) (r : Fin m → ℕ) (q : ∀ i : Fin m, Fin (r i + 1) → ℕ),
        Nonempty (zarCohom X (gaTensorSheaf X) p ≃+
          ∀ i : Fin m, iterTensor (fun n => zarCohom X (gaSheaf X) n) (r i) (q i))) ∨
    (∀ (k : Type) [Field k] (X Y : Scheme.{0})
      (f : X ⟶ Spec (CommRingCat.of k)) (g : Y ⟶ Spec (CommRingCat.of k)),
      IsSmoothProjectiveVariety k X f → IsSmoothProjectiveVariety k Y g →
      (∀ q : ℕ, Nonempty (zarCohom X (gaSheaf X) q ≃+ zarCohom Y (gaSheaf Y) q)) →
      ∀ p : ℕ, Nonempty (zarCohom X (gaTensorSheaf X) p ≃+
        zarCohom Y (gaTensorSheaf Y) p)) := by
  sorry

end OMA.S_mo_295041

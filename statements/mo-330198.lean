import Mathlib.Algebra.Category.ModuleCat.Presheaf.Monoidal
import Mathlib.Algebra.Category.ModuleCat.Sheaf.Free
import Mathlib.AlgebraicGeometry.Modules.Sheaf
import Mathlib.AlgebraicGeometry.Morphisms.Proper
import Mathlib.Data.Complex.Basic

/-!
# Any vector bundle can be twisted to have sections

Source: https://mathoverflow.net/questions/330198

Let `X` be an integral scheme proper over `ℂ`. Let `V` be a locally free `𝒪_X`-module of positive
finite rank. Does there necessarily exist a locally free `𝒪_X`-module `L` of rank `1` such that
`L ⊗_{𝒪_X} V` has non-zero global sections?
-/

namespace OMA.S_mo_330198

open AlgebraicGeometry CategoryTheory MonoidalCategory Opposite

noncomputable section

/-- An `𝒪_X`-module `F` on a scheme `X` is locally free of finite rank `r` if every point of `X`
admits an open neighborhood `U` over which `F|_U` is isomorphic to the free `𝒪_U`-module of
rank `r`. -/
def IsLocallyFreeOfRank {X : Scheme} (F : X.Modules) (r : ℕ) : Prop :=
  ∀ x : X, ∃ U : X.Opens, x ∈ U ∧
    Nonempty (F.restrict U.ι ≅ SheafOfModules.free (Fin r))

/-- The tensor product `L ⊗_{𝒪_X} V` of two `𝒪_X`-modules on a scheme `X`, obtained by
sheafifying the presheaf tensor product of `L` and `V` over `𝒪_X`. -/
def tensorModules {X : Scheme} (L V : X.Modules) : X.Modules :=
  let _ : MonoidalCategory (PresheafOfModules X.ringCatSheaf.obj) :=
    PresheafOfModules.monoidalCategory (R := X.sheaf.obj)
  let J := Opens.grothendieckTopology X
  PresheafOfModules.sheafify (J := J) (R := X.ringCatSheaf) (𝟙 X.ringCatSheaf.obj)
    (CategoryTheory.toSheafify J (L.val ⊗ V.val).presheaf)

/-- MathOverflow 330198: For every integral scheme `X` proper over `ℂ` and every locally free
`𝒪_X`-module `V` of positive finite rank, does there necessarily exist a locally free
`𝒪_X`-module `L` of rank `1` such that `L ⊗_{𝒪_X} V` has a non-zero global section? -/
theorem main :
    ∀ (X : Scheme) (f : X ⟶ Spec (.of ℂ)) [IsIntegral X] [IsProper f]
      (r : ℕ), 0 < r → ∀ (V : X.Modules), IsLocallyFreeOfRank V r →
        ∃ L : X.Modules, IsLocallyFreeOfRank L 1 ∧
          ∃ s : (tensorModules L V).val.obj (op ⊤), s ≠ 0 := by
  sorry

end

end OMA.S_mo_330198

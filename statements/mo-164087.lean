import Mathlib

/-!
# Invertible crossings from representations of categorified quantum `sl₂`

Source: https://mathoverflow.net/questions/164087
Credit: @Kay0k1

The post asks for a braided monoidal 2-category which gives Khovanov homology and is described through a
categorified quantum group, in the way in which braided categories come from quantum groups.

The theorem treats the elementary crossing. A representation of categorified `sl₂` contains, for the
weights 0 and 2, additive categories `𝒜` and `ℬ` with functors `E : 𝒜 ⥤ ℬ` and `F : ℬ ⥤ 𝒜` which are
adjoint on both sides, such that `F ⋙ E`, that is, `Y ↦ E (F Y)`, is a sum of two copies of the
identity. The crossing is the complex of functors `F E ⟶ 1` given by one counit, and the opposite
crossing is the complex `1 ⟶ F E` given by the unit of the other adjunction. The theorem says that these
two complexes are inverse to each other up to homotopy. For every object `X` both composites, applied to
`X`, are homotopy equivalent to `X`. This is the second Reidemeister move. It uses only the structure of
the 2-representation and no choice of objects by hand.
-/

namespace OMA.S_mo_164087

open CategoryTheory CategoryTheory.Limits

universe v u

section

variable {𝒜 : Type u} [Category.{v} 𝒜] [Preadditive 𝒜]

section

variable [HasZeroObject 𝒜] [HasBinaryBiproducts 𝒜]

open ZeroObject

/-- The terms of the total complex `P ⟶ M ⊞ X ⟶ P`, in degrees `2`, `1`, `0`. -/
noncomputable def totalObj (P M X : 𝒜) : ℕ → 𝒜
  | 0 => P
  | 1 => M ⊞ X
  | 2 => P
  | _ + 3 => 0

/-- The differentials of the total complex. -/
noncomputable def totalD {P M X : 𝒜} (a : P ⟶ M) (e : P ⟶ X) (b : M ⟶ P) (i : X ⟶ P) :
    ∀ n, totalObj P M X (n + 1) ⟶ totalObj P M X n
  | 0 => biprod.desc b i
  | 1 => biprod.lift (-a) e
  | _ + 2 => 0

/-- The total complex of a commutative square `a ≫ b = e ≫ i`. -/
noncomputable def total {P M X : 𝒜} (a : P ⟶ M) (e : P ⟶ X) (b : M ⟶ P) (i : X ⟶ P)
    (w : a ≫ b = e ≫ i) : ChainComplex 𝒜 ℕ :=
  ChainComplex.of (totalObj P M X) (totalD a e b i) fun n => by
    rcases n with _ | n
    · change biprod.lift (-a) e ≫ biprod.desc b i = 0
      rw [biprod.lift_desc, Preadditive.neg_comp, w, neg_add_cancel]
    · exact zero_comp

/-- The terms of the complex with `X` in degree `1`. -/
noncomputable def pointObj (X : 𝒜) : ℕ → 𝒜
  | 0 => 0
  | 1 => X
  | _ + 2 => 0

/-- The complex with the single term `X`, in degree `1`. -/
noncomputable def point (X : 𝒜) : ChainComplex 𝒜 ℕ :=
  ChainComplex.of (pointObj X) (fun _ => 0) fun _ => zero_comp

end

variable (𝒜) in
/-- The part of a representation of categorified `sl₂` in the weights 0 and 2. -/
structure SL2Rep (ℬ : Type u) [Category.{v} ℬ] [Preadditive ℬ] where
  E : 𝒜 ⥤ ℬ
  F : ℬ ⥤ 𝒜
  additive_E : E.Additive
  additive_F : F.Additive
  /-- `E` is left adjoint to `F`. -/
  left : E ⊣ F
  /-- `E` is right adjoint to `F`. -/
  right : F ⊣ E
  /-- The bubble without dots, an endomorphism of negative degree, vanishes. -/
  bubble : right.unit ≫ left.counit = 0
  /-- The dotted cup. -/
  cup : 𝟭 ℬ ⟶ F ⋙ E
  /-- The dotted cap. -/
  cap : F ⋙ E ⟶ 𝟭 ℬ
  /-- The functor `F ⋙ E` is a sum of two copies of the identity. -/
  split : 𝟙 (F ⋙ E) = left.counit ≫ cup + cap ≫ right.unit

namespace SL2Rep

variable {ℬ : Type u} [Category.{v} ℬ] [Preadditive ℬ] [HasZeroObject 𝒜] [HasBinaryBiproducts 𝒜]
  (R : SL2Rep 𝒜 ℬ) (X : 𝒜)

/-- The crossing `F E ⟶ 1` applied to the opposite crossing `X ⟶ F E X`. -/
noncomputable def crossingInverse : ChainComplex 𝒜 ℕ :=
  total (P := R.F.obj (R.E.obj X)) (M := R.F.obj (R.E.obj (R.F.obj (R.E.obj X)))) (X := X)
    (R.F.map (R.E.map (R.left.unit.app X))) (R.right.counit.app X)
    (R.right.counit.app (R.F.obj (R.E.obj X))) (R.left.unit.app X)
    (R.right.counit.naturality (R.left.unit.app X))

/-- The opposite crossing `1 ⟶ F E` applied to the crossing `F E X ⟶ X`. -/
noncomputable def inverseCrossing : ChainComplex 𝒜 ℕ :=
  total (P := R.F.obj (R.E.obj X)) (M := R.F.obj (R.E.obj (R.F.obj (R.E.obj X)))) (X := X)
    (R.left.unit.app (R.F.obj (R.E.obj X))) (R.right.counit.app X)
    (R.F.map (R.E.map (R.right.counit.app X))) (R.left.unit.app X)
    (R.left.unit.naturality (R.right.counit.app X)).symm

end SL2Rep

end

theorem main : ∀ (𝒜 ℬ : Type u) [Category.{v} 𝒜] [Category.{v} ℬ] [Preadditive 𝒜] [Preadditive ℬ]
    [HasZeroObject 𝒜] [HasBinaryBiproducts 𝒜] (R : SL2Rep 𝒜 ℬ) (X : 𝒜),
    Nonempty (HomotopyEquiv (R.crossingInverse X) (point X)) ∧
    Nonempty (HomotopyEquiv (R.inverseCrossing X) (point X)) := by
  sorry

end OMA.S_mo_164087

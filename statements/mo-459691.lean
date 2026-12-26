import Mathlib

/-!
Source: https://mathoverflow.net/questions/459691
Credit: @Kay0k1

Do nearby cycles for one function commute with the vanishing cycles functor of Beilinson
for another function?

Beilinson defines vanishing cycles of a perverse sheaf F as the middle homology of
  j_! F ⟶ Ξ F ⊕ F ⟶ j_* F.
The data (j_!, Ξ, j_*, and the four natural maps) is recorded by BGlue, for any abelian category.

Part 1: an exact functor T which commutes with j_!, Ξ, j_*, compatibly with the four maps, commutes
with vanishing cycles by a canonical natural isomorphism: the unique one compatible with the
projections from cycles to homology.
Part 2: the commutation hypotheses cannot be dropped. If the target gluing functors vanish on T X
(as happens for f₁ = f₂, where f₂ restricts to zero on the zero locus of f₁), the target
vanishing cycles of T X are T X itself, so commutation fails at X when T kills the vanishing cycles
of X but not X.
-/

namespace OMA.S_mo_459691

open CategoryTheory CategoryTheory.Limits

/-- Gluing functors: Js is j_! j^*, Jt is j_* j^*, Xi is the maximal extension functor. -/
structure BGlue (A : Type 1) [Category.{0} A] [Abelian A] where
  Js : A ⥤ A
  Xi : A ⥤ A
  Jt : A ⥤ A
  a : Js ⟶ Xi
  b : Js ⟶ 𝟭 A
  c : Xi ⟶ Jt
  e : 𝟭 A ⟶ Jt
  comm : a ≫ c = b ≫ e

variable {A : Type 1} [Category.{0} A] [Abelian A]

/-- The complex j_! F ⟶ Ξ F ⊕ F ⟶ j_* F of Beilinson. -/
noncomputable def BGlue.cplx (D : BGlue A) : A ⥤ ShortComplex A where
  obj F := ShortComplex.mk (biprod.lift (D.a.app F) (D.b.app F))
    (biprod.desc (D.c.app F) (-D.e.app F)) (by
      have h := NatTrans.congr_app D.comm F
      simp only [NatTrans.comp_app] at h
      rw [biprod.lift_desc, h, Preadditive.comp_neg, add_neg_cancel])
  map f :=
    { τ₁ := D.Js.map f
      τ₂ := biprod.map (D.Xi.map f) f
      τ₃ := D.Jt.map f
      comm₁₂ := by
        apply biprod.hom_ext
        · simp
        · simp
      comm₂₃ := by
        apply biprod.hom_ext'
        · simp
        · simpa using D.e.naturality f }

/-- The vanishing cycles functor of Beilinson. -/
noncomputable def BGlue.Phi (D : BGlue A) : A ⥤ A :=
  D.cplx ⋙ ShortComplex.homologyFunctor A

theorem main :
    ∀ (A B : Type 1) [Category.{0} A] [Abelian A] [Category.{0} B] [Abelian B]
      (D : BGlue A) (E : BGlue B) (T : A ⥤ B) [T.Additive]
      [PreservesFiniteLimits T] [PreservesFiniteColimits T],
      (∀ (s : D.Js ⋙ T ≅ T ⋙ E.Js) (x : D.Xi ⋙ T ≅ T ⋙ E.Xi) (t : D.Jt ⋙ T ≅ T ⋙ E.Jt),
        (∀ F, T.map (D.a.app F) ≫ x.hom.app F = s.hom.app F ≫ E.a.app (T.obj F)) →
        (∀ F, T.map (D.b.app F) = s.hom.app F ≫ E.b.app (T.obj F)) →
        (∀ F, T.map (D.c.app F) ≫ t.hom.app F = x.hom.app F ≫ E.c.app (T.obj F)) →
        (∀ F, T.map (D.e.app F) ≫ t.hom.app F = E.e.app (T.obj F)) →
        ∃! θ : D.Phi ⋙ T ≅ T ⋙ E.Phi, ∀ F, ∃ z : T.obj (D.cplx.obj F).cycles ⟶
            (E.cplx.obj (T.obj F)).cycles,
          z ≫ (E.cplx.obj (T.obj F)).iCycles =
            T.map (D.cplx.obj F).iCycles ≫
              biprod.lift (T.map biprod.fst ≫ x.hom.app F) (T.map biprod.snd) ∧
          T.map (D.cplx.obj F).homologyπ ≫ θ.hom.app F =
            z ≫ (E.cplx.obj (T.obj F)).homologyπ) ∧
      (∀ X : A, IsZero (E.Js.obj (T.obj X)) → IsZero (E.Xi.obj (T.obj X)) →
        IsZero (E.Jt.obj (T.obj X)) →
        Nonempty (E.Phi.obj (T.obj X) ≅ T.obj X) ∧
        (IsZero (T.obj (D.Phi.obj X)) → ¬ IsZero (T.obj X) →
          ¬ Nonempty (T.obj (D.Phi.obj X) ≅ E.Phi.obj (T.obj X)))) := by
  sorry

end OMA.S_mo_459691

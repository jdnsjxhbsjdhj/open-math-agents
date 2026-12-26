import Mathlib

/-!
# The image of the obstruction map for the relative Quot scheme

Source: https://mathoverflow.net/questions/339451

A point of the relative Quot scheme over s is a short exact sequence 0 -> K -> H -> F -> 0 of sheaves on
the fibre X_s. A tangent vector v at s gives the first order thickening X_v of X_s and the flat family
restricted to it, i.e. a short exact sequence 0 -> H -> M -> H -> 0 with class kappa(v) (multiplication by
epsilon is the composite M -> H -> M). The obstruction of v is the class obtained from kappa(v) by pulling back
along K -> H and pushing out along H -> F.

Part 1 (geometric meaning): the obstruction of M vanishes exactly when K extends to a subobject K' of M which is
itself an extension of K by K compatibly with M, that is, when the quotient H -> F lifts to a flat quotient M / K'.

Part 2 (next terms of the sequence): the connecting map from Ext^1(K, F) to Ext^2(F, F) kills the image of the
obstruction map; its kernel consists of the classes restricted from Ext^1(H, F), and its image is the kernel of
the map from Ext^2(F, F) to Ext^2(H, F).

Part 3 (the cokernel): if the base sees all first order deformations of H and Ext^2(H, K) = 0, the sequence continues
exactly as T_s S -> Ext^1(K, F) -> Ext^2(F, F) -> Ext^2(H, F), so the cokernel of the obstruction map is the
kernel of the map from Ext^2(F, F) to Ext^2(H, F).

Everything is proved in an arbitrary abelian category with Ext groups.
-/

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian

namespace OMA.S_mo_339451

universe w v u

variable {C : Type u} [Category.{v} C] [Abelian C] [HasExt.{w} C]

/-- The obstruction map: Kodaira--Spencer map, then push out along H -> F and pull back along K -> H. Here S is
the sequence 0 -> K -> H -> F -> 0. -/
noncomputable def obstruction (S : ShortComplex C) {T : Type} [AddCommGroup T]
    (kappa : T →+ Ext.{w} S.X₂ S.X₂ 1) : T →+ Ext.{w} S.X₁ S.X₃ 1 :=
  ((Ext.mk₀ S.f).precomp S.X₃ (zero_add 1)).comp
    (((Ext.mk₀ S.g).postcomp S.X₂ (add_zero 1)).comp kappa)

/-- The connecting map Ext^1(K, F) -> Ext^2(F, F). -/
noncomputable def connecting {S : ShortComplex C} (hS : S.ShortExact) :
    Ext.{w} S.X₁ S.X₃ 1 →+ Ext.{w} S.X₃ S.X₃ 2 :=
  hS.extClass.precomp S.X₃ (by norm_num)

/-- The map Ext^2(F, F) -> Ext^2(H, F) induced by H -> F. -/
noncomputable def restrictTwo (S : ShortComplex C) :
    Ext.{w} S.X₃ S.X₃ 2 →+ Ext.{w} S.X₂ S.X₃ 2 :=
  (Ext.mk₀ S.g).precomp S.X₃ (zero_add 2)

/-- The subobject K of H lifts to the first order deformation 0 -> H -> M -> H -> 0: there is an extension
0 -> K -> K' -> K -> 0 and a monomorphism K' -> M compatible with the inclusions of K in H at both ends. -/
def SubobjectLifts (S : ShortComplex C) {M : C} (a : S.X₂ ⟶ M) (b : M ⟶ S.X₂) : Prop :=
  ∃ (K' : C) (a' : S.X₁ ⟶ K') (b' : K' ⟶ S.X₁) (z : a' ≫ b' = 0) (j : K' ⟶ M),
    (ShortComplex.mk a' b' z).ShortExact ∧ Mono j ∧ a' ≫ j = S.f ≫ a ∧ j ≫ b = b' ≫ S.f

theorem main :
    ∀ (C : Type u) [Category.{v} C] [Abelian C] [HasExt.{w} C] (S : ShortComplex C) (hS : S.ShortExact)
      (T : Type) [AddCommGroup T] (kappa : T →+ Ext.{w} S.X₂ S.X₂ 1),
      (∀ (t : T) (M : C) (a : S.X₂ ⟶ M) (b : M ⟶ S.X₂) (z : a ≫ b = 0)
          (hM : (ShortComplex.mk a b z).ShortExact), kappa t = hM.extClass →
          (obstruction S kappa t = 0 ↔ SubobjectLifts S a b)) ∧
      ((∀ t, connecting hS (obstruction S kappa t) = 0) ∧
        (∀ x, connecting hS x = 0 ↔
          ∃ y : Ext.{w} S.X₂ S.X₃ 1, (Ext.mk₀ S.f).comp y (zero_add 1) = x) ∧
        (∀ y, restrictTwo S y = 0 ↔ ∃ x, connecting hS x = y)) ∧
      (Function.Surjective kappa → Subsingleton (Ext.{w} S.X₂ S.X₁ 2) →
        (∀ x, connecting hS x = 0 ↔ ∃ t, obstruction S kappa t = x) ∧
        ∃ e : (Ext.{w} S.X₁ S.X₃ 1 ⧸ (obstruction S kappa).range) ≃+ (restrictTwo S).ker,
          ∀ x, (e (QuotientAddGroup.mk x) : Ext.{w} S.X₃ S.X₃ 2) = connecting hS x) := by
  sorry

end OMA.S_mo_339451

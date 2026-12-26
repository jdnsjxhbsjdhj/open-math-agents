import Mathlib

/-!
# Is the fibration of (derived) sheaves over schemes monoidal?

Source: https://mathoverflow.net/questions/497797

The total category has tensor product the external product, and the question is whether the
tensor product preserves cartesian arrows. The post asserts that it does not, because
f^*F ⊠ g^*G and (f × g)^*(F ⊠ G) would differ. In fact they are always canonically isomorphic.

1. For modules over commutative rings (quasi-coherent sheaves on affine schemes, over any base k),
with F ⊠ G defined as in the post as the tensor product of the two pullbacks to the product, the
canonical isomorphism exists for every pair of maps, with no flatness or perfectness hypothesis.
2. For any assignment of monoidal categories with monoidal pullbacks compatible with composition
(such as D(QCoh) with derived pullback), the same holds formally from the two projection squares.
-/

open TensorProduct CategoryTheory MonoidalCategory

namespace OMA.S_mo_497797

/-- External product on Spec (R ⊗ S): tensor the two pullbacks. -/
abbrev Ext (R S T M N : Type) [CommRing R] [CommRing S] [CommRing T] [Algebra R T] [Algebra S T]
    [AddCommGroup M] [Module R M] [AddCommGroup N] [Module S N] : Type :=
  (T ⊗[R] M) ⊗[T] (T ⊗[S] N)

theorem main :
    (∀ (R S T R' S' T' : Type) [CommRing R] [CommRing S] [CommRing T] [CommRing R'] [CommRing S']
      [CommRing T'] [Algebra R T] [Algebra S T] [Algebra R R'] [Algebra S S'] [Algebra T T']
      [Algebra R' T'] [Algebra S' T'] [Algebra R T'] [Algebra S T'] [IsScalarTower R T T']
      [IsScalarTower S T T'] [IsScalarTower R R' T'] [IsScalarTower S S' T']
      (M N : Type) [AddCommGroup M] [Module R M] [AddCommGroup N] [Module S N],
      ∃ e : T' ⊗[T] Ext R S T M N ≃ₗ[T'] Ext R' S' T' (R' ⊗[R] M) (S' ⊗[S] N),
        ∀ (m : M) (n : N),
          e (1 ⊗ₜ ((1 ⊗ₜ m) ⊗ₜ (1 ⊗ₜ n))) = (1 ⊗ₜ (1 ⊗ₜ m)) ⊗ₜ (1 ⊗ₜ (1 ⊗ₜ n))) ∧
    (∀ (B : Type) [Category.{0} B] (C : B → Type) [∀ X, Category.{0} (C X)]
      [∀ X, MonoidalCategory (C X)] (pull : ∀ {X Y : B}, (X ⟶ Y) → C Y ⥤ C X)
      [∀ (X Y : B) (u : X ⟶ Y), (pull u).Monoidal]
      (_ : ∀ {X Y Z : B} (u : X ⟶ Y) (v : Y ⟶ Z), pull (u ≫ v) ≅ pull v ⋙ pull u)
      (X W Y Z XW YZ : B) (p1 : XW ⟶ X) (p2 : XW ⟶ W) (q1 : YZ ⟶ Y) (q2 : YZ ⟶ Z)
      (f : Y ⟶ X) (g : Z ⟶ W) (h : YZ ⟶ XW), h ≫ p1 = q1 ≫ f → h ≫ p2 = q2 ≫ g →
      ∀ (F : C X) (G : C W),
        Nonempty ((pull h).obj ((pull p1).obj F ⊗ (pull p2).obj G) ≅
          (pull q1).obj ((pull f).obj F) ⊗ (pull q2).obj ((pull g).obj G))) := by
  sorry

end OMA.S_mo_497797

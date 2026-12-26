import Mathlib

namespace OMA.S_mo_79784

open CategoryTheory MonoidalCategory Functor.LaxMonoidal
open scoped TensorProduct

/-- 从 M 和单位对象出发，允许张量积、子对象、商、直和及对偶。
    各构造的条件直接在纤维上检验，对偶用分离点的配对表示。 -/
def TensorGenerates {k : Type} [Field k] {C : Type 1} [Category.{0} C] [MonoidalCategory C]
    (F : C ⥤ ModuleCat.{0} k) [F.Monoidal] (M : C) : Prop :=
  ∀ P : C → Prop, P M → P (𝟙_ C) →
    (∀ X Y, P X → P Y → P (X ⊗ Y)) →
    (∀ X Y (i : X ⟶ Y), Mono (F.map i) → P Y → P X) →
    (∀ X Y (q : X ⟶ Y), Epi (F.map q) → P X → P Y) →
    (∀ X Y Z (i : X ⟶ Z) (j : Y ⟶ Z),
      (∀ z : F.obj Z, ∃ x : F.obj X, ∃ y : F.obj Y, F.map i x + F.map j y = z) →
      P X → P Y → P Z) →
    (∀ X Y (p : Y ⊗ X ⟶ 𝟙_ C),
      (∀ u v : F.obj Y, (∀ x : F.obj X,
        F.map p (μ F Y X (u ⊗ₜ[k] x)) = F.map p (μ F Y X (v ⊗ₜ[k] x))) → u = v) →
      P X → P Y) →
    ∀ X, P X

/-- 辛相似群 GSp(B) 的 k 点。 -/
def similitudes {k V : Type} [Field k] [AddCommGroup V] [Module k V]
    (B : LinearMap.BilinForm k V) : Set (V ≃ₗ[k] V) :=
  {g | ∃ c : kˣ, ∀ x y, B (g x) (g y) = (c : k) * B x y}

/-- PEL 情形的纤维函子判据。T 是极化的值线，t 给出其纤维的坐标。
    张量自同构在 M 上的像由极化和自同态约束，非标量自同态导致严格包含。 -/
theorem main :
    ∀ (k : Type) [Field k] (C : Type 1) [Category.{0} C] [MonoidalCategory C]
      (F : C ⥤ ModuleCat.{0} k) [F.Monoidal] (M T : C) (p : M ⊗ M ⟶ T)
      (t : F.obj T ≃ₗ[k] k) (B : LinearMap.BilinForm k (F.obj M)),
      (∀ x y : F.obj M, B x y = t (F.map p (μ F M M (x ⊗ₜ[k] y)))) →
      B.IsAlt → B.Nondegenerate →
      ∃ (ρ : Aut (LaxMonoidalFunctor.of F) →* (F.obj M ≃ₗ[k] F.obj M))
        (χ : Aut (LaxMonoidalFunctor.of F) →* kˣ),
        (∀ a x, ρ a x = a.hom.hom.app M x) ∧
        (∀ a z, t (a.hom.hom.app T z) = (χ a : k) * t z) ∧
        (TensorGenerates F M → Function.Injective ρ) ∧
        (∀ a (e : M ⟶ M) x, ρ a (F.map e x) = F.map e (ρ a x)) ∧
        (∀ a x y, B (ρ a x) (ρ a y) = (χ a : k) * B x y) ∧
        Set.range ρ ⊆ similitudes B ∧
        ((∃ e : M ⟶ M, ¬ ∃ c : k, (F.map e).hom = c • (1 : Module.End k (F.obj M))) →
          Set.range ρ ⊂ similitudes B) := by sorry

end OMA.S_mo_79784

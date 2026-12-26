import Mathlib

namespace OMA.S_mo_90007

/-- 将三个有序标记固定在 0、1、∞ 后，余下的 m 个标记。
差为单位保证相应截面在每个纤维上都不相交。 -/
def IsConfiguration {B : Type} [CommRing B] {m : ℕ} (y : Fin m → B) : Prop :=
  (∀ i, IsUnit (y i) ∧ IsUnit (y i - 1)) ∧
  ∀ i j, i ≠ j → IsUnit (y i - y j)

/-- 带有通用坐标 x 的 k-代数 A 表示 M_{0,m+3} 的规范化配置函子。 -/
def RepresentsM0 (k A : Type) [CommRing k] [CommRing A] [Algebra k A]
    {m : ℕ} (x : Fin m → A) : Prop :=
  ∀ (B : Type) [CommRing B] [Algebra k B],
    Set.BijOn (fun f : A →ₐ[k] B => fun i => f (x i)) Set.univ
      {y : Fin m → B | IsConfiguration y}

/-- 在任意唯一分解整环上，M_{0,m+3} 的规范化配置函子有仿射表示，
且每个表示环的 Picard 群都平凡。 -/
theorem main :
    ∀ (k : Type) [CommRing k] [Nontrivial k] [UniqueFactorizationMonoid k] (m : ℕ),
      (∃ (A : Type) (_ : CommRing A) (_ : Algebra k A) (x : Fin m → A),
        RepresentsM0 k A x) ∧
      ∀ (A : Type) [CommRing A] [Algebra k A] (x : Fin m → A),
        RepresentsM0 k A x → Subsingleton (CommRing.Pic A) := by sorry

end OMA.S_mo_90007

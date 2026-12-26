import Mathlib

namespace OMA.S_mo_478368

open CategoryTheory MonoidalCategory
open scoped MonObj

/-- 偶次 KK 对偶的代数步骤。以 A 表示 C(X)，μ 表示对角限制，D 表示 Dirac 类，
c 表示对角 Thom 类的推前。balance 表示对角上两个因子的作用相同，idx 是沿第二
因子的族指标。先计算未归一化的积 T，再刻画它何时为恒等，并给出双变量对偶映射。
取 B 和 Y 都为张量单位，用单位同构即可得到 Hom(𝟙, A) 与 Hom(A, 𝟙) 的加法同构。
几何类的构造以及投影公式和指标的几何验证不在此命题内。 -/
theorem main :
    ∀ (C : Type 1) [Category.{0} C] [MonoidalCategory C] [BraidedCategory C]
      [Preadditive C] [MonoidalPreadditive C] (A : C) [MonObj A] [IsCommMonObj A]
      (D : A ⟶ 𝟙_ C) (c : 𝟙_ C ⟶ A ⊗ A),
    let Δ := μ[A] ≫ D
    let T := (λ_ A).inv ≫ c ▷ A ≫ (α_ A A A).hom ≫ A ◁ Δ ≫ (ρ_ A).hom
    let balance :=
      (λ_ A).inv ≫ c ▷ A ≫ (α_ A A A).hom ≫ A ◁ μ[A] =
      (ρ_ A).inv ≫ A ◁ c ≫ (α_ A A A).inv ≫ μ[A] ▷ A
    let idx := c ≫ A ◁ D ≫ (ρ_ A).hom
    (balance → T = (ρ_ A).inv ≫ A ◁ idx ≫ μ[A]) ∧
    (T = 𝟙 A ↔ balance ∧ idx = η[A]) ∧
    (T = 𝟙 A →
      ((ρ_ A).inv ≫ A ◁ c ≫ (α_ A A A).inv ≫ Δ ▷ A ≫ (λ_ A).hom = 𝟙 A) ∧
      ∀ B Y : C, ∃ e : (B ⟶ A ⊗ Y) ≃+ (A ⊗ B ⟶ Y),
        (∀ f, e f = A ◁ f ≫ (α_ A A Y).inv ≫ Δ ▷ Y ≫ (λ_ Y).hom) ∧
        (∀ g, e.symm g = (λ_ B).inv ≫ c ▷ B ≫ (α_ A A B).hom ≫ A ◁ g)) := by sorry

end OMA.S_mo_478368

import Mathlib

namespace OMA.S_mo_347778

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated
open scoped MonoidalCategory

/-- 约化情形中至少有两个输入，使用自然数作叶标号。 -/
abbrev Inputs := {I : Finset ℕ // 2 ≤ I.card}

/-- 用各内边上方的叶集表示非平面根树。这些真子集两两嵌套或不交。 -/
def Tree (I : Inputs) :=
  {E : Finset (Finset ℕ) //
    (∀ e ∈ E, 2 ≤ e.card ∧ e ⊂ I.val) ∧
    (∀ e ∈ E, ∀ d ∈ E, e ⊆ d ∨ d ⊆ e ∨ Disjoint e d)}

/-- 单顶点树没有内边。 -/
def corolla (I : Inputs) : Tree I := ⟨∅, by simp⟩

/-- 把 V 嫁接到 U 的叶 i 上，新增内边 K，并更新经过 i 的各个叶集。 -/
def Graft {I J K : Inputs} (U : Tree J) (i : ℕ) (V : Tree K) (T : Tree I) : Prop :=
  i ∈ J.val ∧ Disjoint (J.val.erase i) K.val ∧ I.val = (J.val.erase i) ∪ K.val ∧
    T.val = insert K.val (V.val ∪ U.val.image
      (fun e => if i ∈ e then (e.erase i) ∪ K.val else e))

/-- Ching 命题 3.23 和推论 3.27 的普通局部化部分。
P 表示预余操作子范畴，A 表示满足嫁接同构条件的逐项余纤维性对象所成的满子范畴。
假定有函子性替换，且在稳定同伦范畴 C 中有自然的正合三角
「去掉单顶点树的项 → cobar 项 → 单顶点树项的负一次移位」。
第一项只需对非单顶点树上的逐项等价保持不变。
则 A 上逐树等价、单顶点树等价与 cobar 等价一致，且 A 的逐树局部化给出
P 的 cobar 局部化。 -/
theorem main :
    ∀ (P A C : Type*) [Category* P] [Category* A] [Category* C]
      [MonoidalCategory C] [HasZeroObject C] [HasShift C ℤ] [Preadditive C]
      [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C]
      (incl : A ⥤ P) [incl.Full] [incl.Faithful]
      (cobar : Inputs → P ⥤ C) (ev : ∀ I, Tree I → A ⥤ C)
      (D : Inputs → A ⥤ Triangle C)
      (R : P ⥤ A) (ε : R ⋙ incl ⟶ 𝟭 P),
      (∀ X I, IsIso ((cobar I).map (ε.app X))) →
      (∀ (I J K : Inputs) (U : Tree J) (i : ℕ) (V : Tree K) (T : Tree I),
        Graft U i V T → Nonempty ((ev J U ⊗ ev K V) ≅ ev I T)) →
      (∀ I X, (D I).obj X ∈ distTriang C) →
      (∀ I, Nonempty ((D I ⋙ Triangle.π₂) ≅ (incl ⋙ cobar I))) →
      (∀ I, Nonempty ((D I ⋙ Triangle.π₃) ≅ (ev I (corolla I) ⋙ shiftFunctor C (-1 : ℤ)))) →
      (∀ I (X Y : A) (f : X ⟶ Y),
        (∀ T : Tree I, T ≠ corolla I → IsIso ((ev I T).map f)) →
          IsIso ((D I).map f).hom₁) →
      let W : MorphismProperty P := fun _ _ f => ∀ I, IsIso ((cobar I).map f)
      let V : MorphismProperty A := fun _ _ f => ∀ I T, IsIso ((ev I T).map f)
      let S : MorphismProperty A := fun _ _ f => ∀ I, IsIso ((ev I (corolla I)).map f)
      V = S ∧ V = W.inverseImage incl ∧ (incl ⋙ W.Q).IsLocalization V := by sorry

end OMA.S_mo_347778

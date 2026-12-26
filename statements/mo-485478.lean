import Mathlib

namespace OMA.S_mo_485478

open Order

/-- 带有 A 中参数的 Δ₀ 谓词。环境的第 0 项是最近引入的变量。 -/
inductive DeltaZero (A : ZFSet.{0}) :
    ∀ {n : ℕ}, ((Fin n → ZFSet.{0}) → Prop) → Prop where
  | equal {n} (i k : Fin n) : DeltaZero A (fun e => e i = e k)
  | mem {n} (i k : Fin n) : DeltaZero A (fun e => e i ∈ e k)
  | neg {n} {p : (Fin n → ZFSet) → Prop} :
      DeltaZero A p → DeltaZero A (fun e => ¬ p e)
  | conj {n} {p q : (Fin n → ZFSet) → Prop} :
      DeltaZero A p → DeltaZero A q → DeltaZero A (fun e => p e ∧ q e)
  | reindex {m n} {p : (Fin m → ZFSet) → Prop} (f : Fin m → Fin n) :
      DeltaZero A p → DeltaZero A (fun e => p (e ∘ f))
  | param {n : ℕ} {p : (Fin (n+1) → ZFSet) → Prop} {a : ZFSet} :
      a ∈ A → DeltaZero A p → DeltaZero A (fun e => p (Matrix.vecCons a e))
  | bex {n : ℕ} (i : Fin n) {p : (Fin (n+1) → ZFSet) → Prop} :
      DeltaZero A p → DeltaZero A (fun e => ∃ a ∈ e i, p (Matrix.vecCons a e))

/-- 可容许集在证明中用到的性质。α 是 A 的序数高度，也是 A 的秩。 -/
structure CollectionModel (A : ZFSet.{0}) (α : Ordinal.{0}) : Prop where
  transitive : A.IsTransitive
  height : A.rank = α
  ordinals : ∀ u < α, u.toZFSet ∈ A
  pairing : ∀ a ∈ A, ∀ b ∈ A, ({a, b} : ZFSet) ∈ A
  collect : ∀ p : (Fin 2 → ZFSet) → Prop, DeltaZero A p → ∀ a ∈ A,
    (∀ x ∈ a, ∃ w ∈ A, p ![w, x]) → ∃ b ∈ A, ∀ x ∈ a, ∃ w ∈ b, p ![w, x]

/-- 线性迭代一侧的序数片段。κ s 是所追踪的序数，j s t 只在 [0, κ s] 上使用。
后继映射固定阶段编号以下的序数，极限阶段取直极限。 -/
structure Iteration (α : Ordinal.{0}) (κ : Ordinal.{0} → Ordinal.{0})
    (j : Ordinal.{0} → Ordinal.{0} → Ordinal.{0} → Ordinal.{0}) : Prop where
  below : ∀ s < α, κ s < α
  terminal : κ α = α
  mono : ∀ ⦃s t⦄, s ≤ t → t ≤ α → StrictMonoOn (j s t) (Set.Iic (κ s))
  top : ∀ ⦃s t⦄, s ≤ t → t ≤ α → j s t (κ s) = κ t
  ident : ∀ ⦃s⦄, s ≤ α → ∀ x ≤ κ s, j s s x = x
  comp : ∀ ⦃s t u⦄, s ≤ t → t ≤ u → u ≤ α →
    ∀ x ≤ κ s, j t u (j s t x) = j s u x
  fixed : ∀ t < α, ∀ x < t, x < κ t → j t (succ t) x = x
  direct : ∀ u ≤ α, IsSuccLimit u → ∀ y < κ u, ∃ t < u, ∃ x < κ t, j t u x = y

/-- 对每个起点 s，终点严格小于 α 的迭代映射的图在 A 上一致 Σ₁ 可定义。
四个变量依次是计算见证、输出、阶段、输入。这里没有对极限映射 j s α 的定义性要求。 -/
def EffectiveBelow (A : ZFSet.{0}) (α : Ordinal.{0}) (κ : Ordinal.{0} → Ordinal.{0})
    (j : Ordinal.{0} → Ordinal.{0} → Ordinal.{0} → Ordinal.{0}) : Prop :=
  ∀ s < α, ∃ p : (Fin 4 → ZFSet) → Prop, DeltaZero A p ∧
    ∀ x < κ s, ∀ u ∈ A, ∀ v ∈ A,
      (∃ w ∈ A, p ![w, v, u, x.toZFSet]) ↔
        ∃ t, s ≤ t ∧ t < α ∧ u = t.toZFSet ∧ v = (j s t x).toZFSet

/-- 到达可容许高度的障碍。每个早期片段的像在到达 α 前已一致稳定且有界，
并且在任意晚的后继步骤，仍会出现追踪序数处的共尾性中断。 -/
theorem main :
    ∀ (A : ZFSet.{0}) (α : Ordinal.{0}) (κ : Ordinal.{0} → Ordinal.{0})
      (j : Ordinal.{0} → Ordinal.{0} → Ordinal.{0} → Ordinal.{0}),
    CollectionModel A α → IsSuccLimit α → Iteration α κ j → EffectiveBelow A α κ j →
    ∀ s < α,
      (∃ b, s ≤ b ∧ b < α ∧ ∀ t, b ≤ t → t ≤ α →
        ∀ x < κ s, j s t x = j s α x ∧ j s α x < b) ∧
      (∃ t, s ≤ t ∧ t < α ∧ ∃ y < κ (succ t), ∀ x < κ t, j t (succ t) x < y) := by sorry

end OMA.S_mo_485478

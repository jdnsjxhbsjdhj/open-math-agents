import Mathlib

namespace OMA.S_mo_483988

/-- 自然数博弈中，先手在偶数轮、后手在奇数轮按策略走子。 -/
def Follows (p : Fin 2) (σ : (n : ℕ) → (Fin n → ℕ) → ℕ) (x : ℕ → ℕ) : Prop :=
  ∀ n : ℕ, n % 2 = p.val → x n = σ n (fun i => x i.val)

/-- 将每步走出的自然数加一作为增量，得到严格递增的实数编码。 -/
def levels (x : ℕ → ℕ) : ℕ → ℕ
  | 0 => x 0 + 1
  | n + 1 => levels x n + (x (n + 1) + 1)

/-- 两个 Baire 空间的实数分别去掉 a 项与 b 项后相同。 -/
def Align (u v : ℕ → ℕ) (a b : ℕ) : Prop :=
  ∀ k : ℕ, u (a + k) = v (b + k)

/-- 先手的获胜条件。在与累积序列有公共尾部的列项中取序数下标最小者，
要求两边删去的项数同奇偶。没有这样的列项时后手胜。 -/
def payoff (E : Ordinal.{0} → ℕ → ℕ) (x : ℕ → ℕ) : Prop :=
  ∃ i a b, Align (levels x) (E i) a b ∧ a % 2 = b % 2 ∧
    ∀ j < i, ∀ c d, ¬ Align (levels x) (E j) c d

/-- 针对任一策略，有两局遵循它的对局，对所有序数族同时满足下述等价。
该方两局都赢，当且仅当它是后手且整个尾等价类都漏列。
因此若该博弈有必胜策略，序数族就不能列尽实数。这给出 AD 下
用序数可定义实数作见证所受限制的博弈论部分。 -/
theorem main :
    ∀ (p : Fin 2) (σ : (n : ℕ) → (Fin n → ℕ) → ℕ),
      ∃ x y : ℕ → ℕ, Follows p σ x ∧ Follows p σ y ∧ StrictMono (levels x) ∧
        ∀ E : Ordinal.{0} → ℕ → ℕ,
          ((payoff E x ↔ p.val = 0) ∧ (payoff E y ↔ p.val = 0)) ↔
            p.val = 1 ∧ ∀ i a b, ¬ Align (levels x) (E i) a b := by sorry

end OMA.S_mo_483988

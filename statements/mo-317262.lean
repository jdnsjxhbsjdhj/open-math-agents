import Mathlib

/-!
# 强 plus-one 假设中二型见证的可计算性障碍

原题 https://mathoverflow.net/questions/317262

这里只研究三型情形，限制候选见证 G 可由 F 和某个固定实数 a 一致计算。
允许任意 a。结论对这样的所有 G 成立，甚至无需假定 G 正规。
-/

namespace OMA.S_mo_317262

abbrev Baire := ℕ → ℕ
abbrev TypeTwo := Baire → ℕ
abbrev TypeThree := TypeTwo → ℕ

/-- 有限型递归的数值程序。数值参数用 Nat.pair 打包，实数变量按栈下标访问。
    universal 对程序编号作通用求值。 -/
inductive Prog where
  | zero | succ | left | right | param | arg (i : ℕ)
  | pair (p q : Prog) | comp (p q : Prog) | prec (p q : Prog)
  | search (p : Prog) | universal
  | app₂ (p : Prog) | app₃ (p : Prog)
  | subst₁ (p q : Prog) | subst₂ (p q : Prog)
  deriving Encodable

/-- 最小求值关系。依次给出可选的三型预言机、二型预言机、实参数、实数栈、
    程序、输入和输出。高型应用要求实参在其整个定义域上收敛。
    subst₁ 替换实参数，subst₂ 用算出的二型泛函运行仅有二型预言机和实参数的程序。 -/
inductive Eval : Option TypeThree → TypeTwo → Baire → List Baire → Prog → ℕ → ℕ → Prop where
  | zero {F : Option TypeThree} {G : TypeTwo} {r : Baire} {xs : List Baire} {n : ℕ} :
      Eval F G r xs .zero n 0
  | succ {F : Option TypeThree} {G : TypeTwo} {r : Baire} {xs : List Baire} {n : ℕ} :
      Eval F G r xs .succ n (n + 1)
  | left {F : Option TypeThree} {G : TypeTwo} {r : Baire} {xs : List Baire} {n : ℕ} :
      Eval F G r xs .left n n.unpair.1
  | right {F : Option TypeThree} {G : TypeTwo} {r : Baire} {xs : List Baire} {n : ℕ} :
      Eval F G r xs .right n n.unpair.2
  | param {F : Option TypeThree} {G : TypeTwo} {r : Baire} {xs : List Baire} {n : ℕ} :
      Eval F G r xs .param n (r n)
  | arg {F : Option TypeThree} {G : TypeTwo} {r : Baire} {xs : List Baire} {n : ℕ}
      {i : ℕ} {x : Baire}
      (h : xs[i]? = some x) : Eval F G r xs (.arg i) n (x n)
  | pair {F : Option TypeThree} {G : TypeTwo} {r : Baire} {xs : List Baire} {n : ℕ}
      {p q : Prog} {u v : ℕ}
      (hp : Eval F G r xs p n u) (hq : Eval F G r xs q n v) :
      Eval F G r xs (.pair p q) n (Nat.pair u v)
  | comp {F : Option TypeThree} {G : TypeTwo} {r : Baire} {xs : List Baire} {n : ℕ}
      {p q : Prog} {u v : ℕ}
      (hq : Eval F G r xs q n u) (hp : Eval F G r xs p u v) :
      Eval F G r xs (.comp p q) n v
  | precZero {F : Option TypeThree} {G : TypeTwo} {r : Baire} {xs : List Baire} {n : ℕ}
      {p q : Prog} {v : ℕ}
      (h : n.unpair.2 = 0) (hp : Eval F G r xs p n.unpair.1 v) :
      Eval F G r xs (.prec p q) n v
  | precSucc {F : Option TypeThree} {G : TypeTwo} {r : Baire} {xs : List Baire} {n : ℕ}
      {p q : Prog} {k u v : ℕ}
      (h : n.unpair.2 = k + 1)
      (hp : Eval F G r xs (.prec p q) (Nat.pair n.unpair.1 k) u)
      (hq : Eval F G r xs q (Nat.pair n.unpair.1 (Nat.pair k u)) v) :
      Eval F G r xs (.prec p q) n v
  | search {F : Option TypeThree} {G : TypeTwo} {r : Baire} {xs : List Baire} {n : ℕ}
      {p : Prog} {k : ℕ} {y : Baire}
      (hz : Eval F G r xs p (Nat.pair n k) 0)
      (hs : ∀ i < k, Eval F G r xs p (Nat.pair n i) (y i + 1)) :
      Eval F G r xs (.search p) n k
  | universal {F : Option TypeThree} {G : TypeTwo} {r : Baire} {xs : List Baire} {n : ℕ}
      {p : Prog} {v : ℕ}
      (hc : Encodable.decode n.unpair.1 = some p)
      (hp : Eval F G r xs p n.unpair.2 v) : Eval F G r xs .universal n v
  | app₂ {F : Option TypeThree} {G : TypeTwo} {r : Baire} {xs : List Baire} {n : ℕ}
      {p : Prog} {x : Baire}
      (h : ∀ i, Eval F G r xs p (Nat.pair n i) (x i)) :
      Eval F G r xs (.app₂ p) n (G x)
  | app₃ {F : TypeThree} {G : TypeTwo} {r : Baire} {xs : List Baire} {n : ℕ}
      {p : Prog} {H : TypeTwo}
      (h : ∀ x, Eval (some F) G r (x :: xs) p n (H x)) :
      Eval (some F) G r xs (.app₃ p) n (F H)
  | subst₁ {F : Option TypeThree} {G : TypeTwo} {r : Baire} {xs : List Baire} {n : ℕ}
      {p q : Prog} {v : ℕ} {a : Baire}
      (hp : ∀ i, Eval F G r [] p i (a i))
      (hq : Eval F G a xs q n v) : Eval F G r xs (.subst₁ p q) n v
  | subst₂ {F : Option TypeThree} {G : TypeTwo} {r : Baire} {xs : List Baire} {n : ℕ}
      {p q : Prog} {v : ℕ} {H : TypeTwo}
      (hp : ∀ x, Eval F G r [x] p 0 (H x))
      (hq : Eval none H r [] q n v) : Eval F G r xs (.subst₂ p q) n v

/-- 一个程序对所有自然数输入计算同一实数的各位。 -/
def sectionOne (F : Option TypeThree) (G : TypeTwo) (r : Baire) : Set Baire :=
  {x | ∃ p, ∀ n, Eval F G r [] p n (x n)}

/-- 一个程序对所有实数输入一致计算 G。 -/
def computesTwo (F : TypeThree) (a : Baire) (G : TypeTwo) : Prop :=
  ∃ p, ∀ x, Eval (some F) 0 a [x] p 0 (G x)

/-- 存在一个三型 F，第一投影直接给出三型判零泛函。
    若 G 可由 F 和实参数 a 计算，则在 a 以上的整个图灵锥上，
    G 的一阶截面严格包含于 F 的一阶截面。任何其他锥上也不可能处处相等。 -/
theorem main :
    ∃ F : TypeThree,
      (∀ H, (F H).unpair.1 = 0 ↔ ∀ x, H x = 0) ∧
      (∀ H, (F H).unpair.1 ≤ 1) ∧
      ∀ (G : TypeTwo) (a : Baire), computesTwo F a G →
        (∀ r : Baire, TuringReducible a r →
          sectionOne none G r ⊂ sectionOne (some F) 0 r) ∧
        ¬ ∃ b : Baire, ∀ r : Baire, TuringReducible b r →
          sectionOne none G r = sectionOne (some F) 0 r := by sorry

end OMA.S_mo_317262

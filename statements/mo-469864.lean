import Mathlib

namespace OMA.S_mo_469864

/-- 任意关系语言的解释。变量类型为 Empty 时公式是句子。 -/
abbrev Rel (L : ℕ → Type) (D : Type) := ∀ n, L n → (Fin n → D) → Prop

def IsChoice {D : Type} (e : Set D → D) : Prop :=
  ∀ s : Set D, s.Nonempty → e s ∈ s

/-- 新语言只有一个常量和一个 k 元函数，用等式表示它们的图。 -/
structure Table (k : ℕ) (D : Type) where
  point : D
  app : (Fin k → D) → D

/-- 一阶公式。block 是连续 k 个存在量词，any 是有限析取，sub 是变量替换。 -/
inductive FO (L : ℕ → Type) (k : ℕ) : Type → Type 1 where
  | eq {V : Type} (x y : V) : FO L k V
  | rel {V : Type} {n : ℕ} (r : L n) (xs : Fin n → V) : FO L k V
  | neg {V : Type} (p : FO L k V) : FO L k V
  | conj {V : Type} (p q : FO L k V) : FO L k V
  | ex {V : Type} (p : FO L k (Option V)) : FO L k V
  | block {V : Type} (p : FO L k (Fin k ⊕ V)) : FO L k V
  | any {V : Type} (ps : Fin k → FO L k V) : FO L k V
  | sub {V W : Type} (f : W → V) (p : FO L k W) : FO L k V
  | point {V : Type} (x : V) : FO L k V
  | app {V : Type} (xs : Fin k → V) (x : V) : FO L k V

/-- ε 公式。pick x p 表示 ε y. p(y) = x，允许嵌套，空集也有固定选择值。 -/
inductive EF (L : ℕ → Type) (k : ℕ) : Type → Type 1 where
  | eq {V : Type} (x y : V) : EF L k V
  | rel {V : Type} {n : ℕ} (r : L n) (xs : Fin n → V) : EF L k V
  | neg {V : Type} (p : EF L k V) : EF L k V
  | conj {V : Type} (p q : EF L k V) : EF L k V
  | ex {V : Type} (p : EF L k (Option V)) : EF L k V
  | block {V : Type} (p : EF L k (Fin k ⊕ V)) : EF L k V
  | any {V : Type} (ps : Fin k → EF L k V) : EF L k V
  | sub {V W : Type} (f : W → V) (p : EF L k W) : EF L k V
  | pick {V : Type} (x : V) (p : EF L k (Option V)) : EF L k V

variable {L : ℕ → Type} {k : ℕ} {D : Type}

def FO.eval (M : Rel L D) (t : Table k D) :
    {V : Type} → FO L k V → (V → D) → Prop
  | _, .eq x y, v => v x = v y
  | _, .rel r xs, v => M _ r (v ∘ xs)
  | _, .neg p, v => ¬ p.eval M t v
  | _, .conj p q, v => p.eval M t v ∧ q.eval M t v
  | _, .ex p, v => ∃ y, p.eval M t (Option.elim · y v)
  | _, .block p, v => ∃ a, p.eval M t (Sum.elim a v)
  | _, .any ps, v => ∃ i, (ps i).eval M t v
  | _, .sub f p, v => p.eval M t (v ∘ f)
  | _, .point x, v => t.point = v x
  | _, .app xs x, v => t.app (v ∘ xs) = v x

def EF.eval (M : Rel L D) (e : Set D → D) :
    {V : Type} → EF L k V → (V → D) → Prop
  | _, .eq x y, v => v x = v y
  | _, .rel r xs, v => M _ r (v ∘ xs)
  | _, .neg p, v => ¬ p.eval M e v
  | _, .conj p q, v => p.eval M e v ∧ q.eval M e v
  | _, .ex p, v => ∃ y, p.eval M e (Option.elim · y v)
  | _, .block p, v => ∃ a, p.eval M e (Sum.elim a v)
  | _, .any ps, v => ∃ i, (ps i).eval M e v
  | _, .sub f p, v => p.eval M e (v ∘ f)
  | _, .pick x p, v => e {y | p.eval M e (Option.elim · y v)} = v x

/-- 每次 ε 查询的集合为空，或能用允许重复的 k 元组枚举。
在量词的每个赋值下递归检查所有子公式。 -/
def EF.Bounded (M : Rel L D) (e : Set D → D) :
    {V : Type} → EF L k V → (V → D) → Prop
  | _, .eq _ _, _ => True
  | _, .rel _ _, _ => True
  | _, .neg p, v => p.Bounded M e v
  | _, .conj p q, v => p.Bounded M e v ∧ q.Bounded M e v
  | _, .ex p, v => ∀ y, p.Bounded M e (Option.elim · y v)
  | _, .block p, v => ∀ a, p.Bounded M e (Sum.elim a v)
  | _, .any ps, v => ∀ i, (ps i).Bounded M e v
  | _, .sub f p, v => p.Bounded M e (v ∘ f)
  | _, .pick _ p, v =>
    (∀ y, p.Bounded M e (Option.elim · y v)) ∧
    let s := {y | p.eval M e (Option.elim · y v)}
    s = ∅ ∨ ∃ a : Fin k → D, s = Set.range a

/-- φ 不使用任何原语言符号。 -/
def Satisfies (φ : FO (fun _ => Empty) k Empty) (t : Table k D) : Prop :=
  φ.eval (fun _ r => nomatch r) t Empty.elim

/-- 每个正整数 k 都有一个与原语言和模型类无关的一阶句子 φ，
精确刻画所有查询大小至多 k 的 ε 不变片段。 -/
theorem main :
    ∀ k : ℕ, 0 < k → ∃ φ : FO (fun _ => Empty) k Empty,
      ∀ (L : ℕ → Type) (K : ∀ D : Type, Rel L D → Prop),
        (∃ p : EF L k Empty,
          ∀ (D : Type) [Finite D] [Nonempty D] (M : Rel L D) (e : Set D → D),
            IsChoice e → p.Bounded M e Empty.elim ∧ (K D M ↔ p.eval M e Empty.elim)) ↔
        (∃ q : FO L k Empty,
          ∀ (D : Type) [Finite D] [Nonempty D] (M : Rel L D),
            (K D M ↔ ∃ t : Table k D, Satisfies φ t ∧ q.eval M t Empty.elim) ∧
            (K D M ↔ ∀ t : Table k D, Satisfies φ t → q.eval M t Empty.elim)) := by sorry

end OMA.S_mo_469864

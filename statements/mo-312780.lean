import Mathlib

namespace OMA.S_mo_312780

open Filter

/-- 一阶语言含常元 0、等号和二元关系 ∈。项 none 是 0，some i 是 de Bruijn 变量 i。 -/
inductive Fm where
  | bot
  | eq (s t : Option ℕ)
  | mem (s t : Option ℕ)
  | imp (p q : Fm)
  | all (p : Fm)

/-- 同时替换自由变量。进入量词时保留新变量，并提升其余项中的变量。 -/
def sub (σ : ℕ → Option ℕ) : Fm → Fm
  | .bot => .bot
  | .eq s t => .eq (s.bind σ) (t.bind σ)
  | .mem s t => .mem (s.bind σ) (t.bind σ)
  | .imp p q => .imp (sub σ p) (sub σ q)
  | .all p => .all (sub (fun | 0 => some 0 | i + 1 => (σ i).map Nat.succ) p)

def inst (p : Fm) (t : Option ℕ) : Fm :=
  sub (fun | 0 => t | i + 1 => some i) p

abbrev Line := List Fm × Fm

/-- 经典自然演绎的序列表示。d 中的旧行可多次引用，cut 公式不受限制。
    全称引入时，所有未解除假设的自由变量都提升一位。 -/
inductive Step (d : List Line) : List Fm → Fm → Prop where
  | hyp {Γ p} : p ∈ Γ → Step d Γ p
  | refl {Γ t} : Step d Γ (.eq t t)
  | eqE {Γ s t p} : (Γ, .eq s t) ∈ d → (Γ, inst p s) ∈ d → Step d Γ (inst p t)
  | impI {Γ p q} : (p :: Γ, q) ∈ d → Step d Γ (.imp p q)
  | impE {Γ p q} : (Γ, .imp p q) ∈ d → (Γ, p) ∈ d → Step d Γ q
  | raa {Γ p} : (.imp p .bot :: Γ, .bot) ∈ d → Step d Γ p
  | allI {Γ : List Fm} {p} : (Γ.map (sub (fun i => some (i+1))), p) ∈ d → Step d Γ (.all p)
  | allE {Γ p} (t : Option ℕ) : (Γ, .all p) ∈ d → Step d Γ (inst p t)
  | cut {Γ p q} : (Γ, p) ∈ d → (p :: Γ, q) ∈ d → Step d Γ q

inductive Derivation : List Line → Prop where
  | nil : Derivation []
  | add {d Γ p} : Derivation d → Step d Γ p → Derivation ((Γ, p) :: d)

/-- 按公式符号计数，每个项和每个绑定算子各占一个符号。 -/
def width : Fm → ℕ
  | .bot => 1
  | .eq _ _ | .mem _ _ => 3
  | .imp p q => width p + width q + 1
  | .all p => width p + 1

/-- 每行完整写出结论和假设，忽略行号、分隔符和规则名。 -/
def costs (p : Fm) : Set ℕ :=
  {m | ∃ d : List Line, Derivation (([], p) :: d) ∧
    m = ((([], p) :: d).flatMap fun l => (l.2 :: l.1).map width).sum}

def tower : ℕ → Fm
  | 0 => .eq none none
  | n + 1 => .all (tower n)

/-- 紧凑证书从结论向上读，true 表示全称引入，false 表示 0 的自反性。 -/
def script : ℕ → List Bool
  | 0 => [false]
  | n + 1 => true :: script n

/-- 返回是否接受和检查步数。每步只检查公式与证书的头部。 -/
def scan : Fm → List Bool → Bool × ℕ
  | .all p, true :: w =>
    let r := scan p w
    (r.1, r.2 + 1)
  | .eq none none, [false] => (true, 1)
  | _, _ => (false, 1)

/-- 原题的 ∀ⁿ(0=0) 族。紧凑证书可线性检查，逐行书写的最小符号数
    恰为 (n+1)(n+6)/2，且最终超过输入总长的任意拟线性界。 -/
theorem main :
    (∀ (p : Fm) (w : List Bool), (scan p w).2 ≤ w.length + 1 ∧
      ((scan p w).1 = true → ∃ d : List Line, Derivation (([], p) :: d))) ∧
    (∀ n : ℕ, width (tower n) = n + 3 ∧ (script n).length = n + 1 ∧
      scan (tower n) (script n) = (true, n + 1) ∧
      IsLeast (costs (tower n)) ((n + 1) * (n + 6) / 2)) ∧
    (∀ (C : ℝ) (r : ℕ), ∀ᶠ n : ℕ in atTop,
      ∀ m ∈ costs (tower n),
        let L : ℝ := ↑(width (tower n) + (script n).length)
        C * L * (Real.log L) ^ r < (m : ℝ)) := by sorry

end OMA.S_mo_312780

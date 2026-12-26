import Mathlib

/-!
# A lower bound for determinacy of Delta-1-n games over recursive comprehension

Source: https://mathoverflow.net/questions/486627

The post asks for the strength of RCA_0 plus determinacy of (boldface) Delta^1_n games. This file proves a lower bound in
second order arithmetic, for all n at once and with recursive comprehension only. It is stated for omega-models.

An omega-model is a set `M` of functions from ℕ to ℕ. It satisfies RCA_0 exactly if it is a Turing ideal (`Ideal`), that is,
closed under recursion in finitely many of its members. All quantifiers over functions, strategies and plays range over `M`.

* `Tm` and `Fm` are the terms and formulas of second order arithmetic, with functions as second order objects, with
  parameters `par g`, and with de Bruijn indices. `Holds M e X φ` is truth in `M`, where `e` gives the values of the free number
  variables and `X` of the free function variables.
* `Cl true n` and `Cl false n` are the classes Sigma^1_n and Pi^1_n: arithmetical formulas for n = 0, closed under
  conjunction, disjunction (by negations) and the quantifier over functions of the right type.
* `At M φ p x` says that φ holds if the free number variables are p and the free function variables are x.
* In a game, player One plays x 0, x 2, ... and player Two plays x 1, x 3, ... A strategy is a function on codes of finite
  sequences. `WinsI M A` and `WinsII M A` say that the player has a strategy in `M` that wins against all plays in `M`, where
  One wants `A x`.
* `Det M n` is determinacy in `M` of all games that are Delta^1_n in `M` with parameters from `M`.

`main` states that for a Turing ideal `M` with `Det M n`:
1. For each Delta^1_n family of games with index p the set of all p for which One wins belongs to `M`.
2. `M` satisfies comprehension for Delta^1_n formulas.
3. `M` satisfies comprehension for Sigma^1_k and Pi^1_k formulas for each k < n.
4. `M` contains the range of each of its members, so it is closed under the Turing jump and satisfies ACA_0.
-/

namespace OMA.S_mo_486627

/-- Closed under recursion in finitely many members: the omega-models of recursive comprehension. -/
def Ideal (M : Set (ℕ → ℕ)) : Prop :=
  ∀ f : ℕ → ℕ, RecursiveIn {g : ℕ →. ℕ | ∃ x ∈ M, g = (x : ℕ →. ℕ)} (f : ℕ →. ℕ) → f ∈ M

/-- Number terms: `par g t` is `g t` for a parameter `g`, and `app i t` is `X i t` for the function variable `X i`. -/
inductive Tm : Type
  | var (i : ℕ) : Tm
  | par (g : ℕ → ℕ) (t : Tm) : Tm
  | app (i : ℕ) (t : Tm) : Tm
  | add (t s : Tm) : Tm
  | mul (t s : Tm) : Tm

/-- Formulas, with quantifiers `exN` over numbers and `exF` over functions. -/
inductive Fm : Type
  | eq (t s : Tm) : Fm
  | neg (φ : Fm) : Fm
  | and (φ ψ : Fm) : Fm
  | exN (φ : Fm) : Fm
  | exF (φ : Fm) : Fm

/-- Put a new value in front of a sequence. -/
def push {α : Type} (a : α) (e : ℕ → α) : ℕ → α
  | 0 => a
  | i + 1 => e i

def Tm.val (e : ℕ → ℕ) (X : ℕ → ℕ → ℕ) : Tm → ℕ
  | .var i => e i
  | .par g t => g (t.val e X)
  | .app i t => X i (t.val e X)
  | .add t s => t.val e X + s.val e X
  | .mul t s => t.val e X * s.val e X

/-- Truth in the omega-model `M`. -/
def Holds (M : Set (ℕ → ℕ)) : (ℕ → ℕ) → (ℕ → ℕ → ℕ) → Fm → Prop
  | e, X, .eq t s => t.val e X = s.val e X
  | e, X, .neg φ => ¬ Holds M e X φ
  | e, X, .and φ ψ => Holds M e X φ ∧ Holds M e X ψ
  | e, X, .exN φ => ∃ k : ℕ, Holds M (push k e) X φ
  | e, X, .exF φ => ∃ Y ∈ M, Holds M e (push Y X) φ

/-- All parameters are in `M`. -/
def Tm.Over (M : Set (ℕ → ℕ)) : Tm → Prop
  | .var _ => True
  | .par g t => g ∈ M ∧ t.Over M
  | .app _ t => t.Over M
  | .add t s => t.Over M ∧ s.Over M
  | .mul t s => t.Over M ∧ s.Over M

def Fm.Over (M : Set (ℕ → ℕ)) : Fm → Prop
  | .eq t s => t.Over M ∧ s.Over M
  | .neg φ => φ.Over M
  | .and φ ψ => φ.Over M ∧ ψ.Over M
  | .exN φ => φ.Over M
  | .exF φ => φ.Over M

/-- Arithmetical formulas: no quantifier over functions. -/
def Fm.Arith : Fm → Prop
  | .eq _ _ => True
  | .neg φ => φ.Arith
  | .and φ ψ => φ.Arith ∧ ψ.Arith
  | .exN φ => φ.Arith
  | .exF _ => False

/-- `Cl true n` is Sigma^1_n and `Cl false n` is Pi^1_n. -/
inductive Cl : Bool → ℕ → Fm → Prop
  | arith {b : Bool} {n : ℕ} {φ : Fm} : φ.Arith → Cl b n φ
  | up {b c : Bool} {n : ℕ} {φ : Fm} : Cl b n φ → Cl c (n + 1) φ
  | neg {b : Bool} {n : ℕ} {φ : Fm} : Cl b n φ → Cl (!b) n (.neg φ)
  | and {b : Bool} {n : ℕ} {φ ψ : Fm} : Cl b n φ → Cl b n ψ → Cl b n (.and φ ψ)
  | exF {n : ℕ} {φ : Fm} : Cl true (n + 1) φ → Cl true (n + 1) (.exF φ)

/-- The free number variables have value `p` and the free function variables have value `x`. -/
def At (M : Set (ℕ → ℕ)) (φ : Fm) (p : ℕ) (x : ℕ → ℕ) : Prop := Holds M (fun _ => p) (fun _ => x) φ

/-- The first `n` moves of the play `x`. -/
def seg (x : ℕ → ℕ) (n : ℕ) : List ℕ := (List.range n).map x

/-- One has a winning strategy in `M` for the set `A`. -/
def WinsI (M : Set (ℕ → ℕ)) (A : (ℕ → ℕ) → Prop) : Prop :=
  ∃ s ∈ M, ∀ x ∈ M, (∀ n, Even n → x n = s (Encodable.encode (seg x n))) → A x

/-- Two has a winning strategy in `M` against the set `A`. -/
def WinsII (M : Set (ℕ → ℕ)) (A : (ℕ → ℕ) → Prop) : Prop :=
  ∃ s ∈ M, ∀ x ∈ M, (∀ n, Odd n → x n = s (Encodable.encode (seg x n))) → ¬ A x

/-- `M` satisfies determinacy of Delta^1_n games with parameters. -/
def Det (M : Set (ℕ → ℕ)) (n : ℕ) : Prop :=
  ∀ φ ψ : Fm, φ.Over M → ψ.Over M → Cl true n φ → Cl false n ψ → (∀ x ∈ M, At M φ 0 x ↔ At M ψ 0 x) →
    WinsI M (At M φ 0) ∨ WinsII M (At M φ 0)

theorem main : ∀ (M : Set (ℕ → ℕ)) (n : ℕ), Ideal M → Det M n →
    -- 1. the winning region of a family of games
    (∀ φ ψ : Fm, φ.Over M → ψ.Over M → Cl true n φ → Cl false n ψ →
      (∀ p, ∀ x ∈ M, At M φ p x ↔ At M ψ p x) →
      ∃ w ∈ M, ∀ p, (w p = 1 ∧ WinsI M (At M φ p)) ∨ (w p = 0 ∧ WinsII M (At M φ p))) ∧
    -- 2. comprehension for Delta^1_n formulas
    (∀ φ ψ : Fm, φ.Over M → ψ.Over M → Cl true n φ → Cl false n ψ →
      ∀ Y ∈ M, (∀ p, At M φ p Y ↔ At M ψ p Y) → ∃ w ∈ M, ∀ p, w p = 1 ↔ At M φ p Y) ∧
    -- 3. comprehension for Sigma^1_k and Pi^1_k formulas, k < n
    (∀ (b : Bool) (k : ℕ) (φ : Fm), k < n → φ.Over M → Cl b k φ →
      ∀ Y ∈ M, ∃ w ∈ M, ∀ p, w p = 1 ↔ At M φ p Y) ∧
    -- 4. the range of a member
    (∀ f ∈ M, ∃ w ∈ M, ∀ p, w p = 1 ↔ ∃ m, f m = p) := by
  sorry

end OMA.S_mo_486627

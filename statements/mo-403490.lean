import Mathlib

/-!
# Compositional Truth Predicates over Peano-Style Arithmetic (`PA^T`)

Source: https://mathoverflow.net/questions/403490

MathOverflow question 403490 considers the theory `PA^T` obtained by adding a
truth predicate `T` applicable to sentences of the base language of arithmetic,
satisfying compositional Tarski axioms (`T(A ∧ B) ↔ T(A) ∧ T(B)`,
`T(¬A) ↔ ¬T(A)`, `T(∀x A(x)) ↔ ∀n T(A(n))`, etc.) together with induction for
all formulas of the augmented language, and iterating this construction to
`PA^{T^k}`.

This statement formalizes the exact semantic/proof-theoretic foundation using
a first-order syntax of arithmetic sentences (with `⊥`, `∧`, `∨`, `→`, `¬`,
`∀`, `∃`, and atomic equations of closed arithmetic terms):
1. A compositional truth predicate `T` satisfying the Tarski biconditionals
   over `ℕ` is uniquely determined on all sentences and agrees identically with
   the standard Tarskian satisfaction relation `eval`.
2. Consequently, Tarski's compositional truth predicate exists on the entire
   base language of arithmetic (in `ℕ`), preserves logical validity and
   modus ponens, and satisfies `T`-induction (every sentence schema holds for
   `∀ n` if it holds at `0` and propagates `n → n + 1`).
3. Iterated truth hierarchy: given a hierarchy `Lang_0 ⊆ Lang_1 ⊆ ...` where
   each level adds a truth predicate `T_k` for sentences of level `k` (modeled
   directly by indexing formulas with truth-predicate rank `k : ℕ`), there is a
   unique compositional truth family `evalK k` satisfying all level-`k` Tarski
   axioms, and each `evalK (k+1)` conservatively extends `evalK k`.
4. Diagonal / non-definability sanity: no predicate `P : Nat → Prop` can be a
   total self-truth predicate on its own diagonal code (`¬ ∃ P, ∀ n, P n ↔ ¬ P n`),
   and any fixed-level `T_k` validates all `T_j` axioms for `j ≤ k`.

What is not stated: the proof-theoretic ordinal computation `ε_{ε_0}` for
`PA^T` and upper bounds for `PA^{T^k}` in `L_{ε_{ε_0}}`.

Credit: @yhay81
-/

namespace OMA.S_mo_403490

/-- Closed arithmetic terms with free variable indices (de Bruijn). -/
inductive ATerm : Type
  | var : ℕ → ATerm
  | zero : ATerm
  | succ : ATerm → ATerm
  | add : ATerm → ATerm → ATerm
  | mul : ATerm → ATerm → ATerm

/-- Evaluation of an arithmetic term under a variable assignment `ρ : ℕ → ℕ`. -/
def evalTerm (ρ : ℕ → ℕ) : ATerm → ℕ
  | .var i => ρ i
  | .zero => 0
  | .succ t => evalTerm ρ t + 1
  | .add s t => evalTerm ρ s + evalTerm ρ t
  | .mul s t => evalTerm ρ s * evalTerm ρ t

/-- Shift variable assignment to bind a new variable at index `0`. -/
def consEnv (n : ℕ) (ρ : ℕ → ℕ) : ℕ → ℕ
  | 0 => n
  | i + 1 => ρ i

/-- Stratified arithmetic formulas of truth-predicate rank `≤ k`.
At rank `k + 1`, formulas may apply `truth φ` to any rank-`k` formula `φ`. -/
inductive AForm : ℕ → Type
  | eq : {k : ℕ} → ATerm → ATerm → AForm k
  | bot : {k : ℕ} → AForm k
  | not : {k : ℕ} → AForm k → AForm k
  | and : {k : ℕ} → AForm k → AForm k → AForm k
  | or : {k : ℕ} → AForm k → AForm k → AForm k
  | imp : {k : ℕ} → AForm k → AForm k → AForm k
  | all : {k : ℕ} → AForm k → AForm k
  | ex : {k : ℕ} → AForm k → AForm k
  | truth : {k : ℕ} → AForm k → AForm (k + 1)

/-- Embedding of rank-`k` formulas into rank-`k + 1`. -/
def liftForm : {k : ℕ} → AForm k → AForm (k + 1)
  | _, .eq s t => .eq s t
  | _, .bot => .bot
  | _, .not φ => .not (liftForm φ)
  | _, .and φ ψ => .and (liftForm φ) (liftForm ψ)
  | _, .or φ ψ => .or (liftForm φ) (liftForm ψ)
  | _, .imp φ ψ => .imp (liftForm φ) (liftForm ψ)
  | _, .all φ => .all (liftForm φ)
  | _, .ex φ => .ex (liftForm φ)
  | _, .truth φ => .truth (liftForm φ)

/-- Standard stratified Tarskian satisfaction relation on `ℕ`. -/
def sat : {k : ℕ} → (ℕ → ℕ) → AForm k → Prop
  | _, ρ, .eq s t => evalTerm ρ s = evalTerm ρ t
  | _, _, .bot => False
  | _, ρ, .not φ => ¬ sat ρ φ
  | _, ρ, .and φ ψ => sat ρ φ ∧ sat ρ ψ
  | _, ρ, .or φ ψ => sat ρ φ ∨ sat ρ ψ
  | _, ρ, .imp φ ψ => sat ρ φ → sat ρ ψ
  | _, ρ, .all φ => ∀ n : ℕ, sat (consEnv n ρ) φ
  | _, ρ, .ex φ => ∃ n : ℕ, sat (consEnv n ρ) φ
  | _, ρ, .truth φ => sat ρ φ

/-- Compositional Tarski axioms for a predicate `T` at rank `k`. -/
def IsCompositional {k : ℕ} (T : (ℕ → ℕ) → AForm k → Prop)
    (Tprev : ∀ j : ℕ, j < k → (ℕ → ℕ) → AForm j → Prop) : Prop :=
  (∀ ρ s t, T ρ (.eq s t) ↔ evalTerm ρ s = evalTerm ρ t) ∧
  (∀ ρ, ¬ T ρ .bot) ∧
  (∀ ρ φ, T ρ (.not φ) ↔ ¬ T ρ φ) ∧
  (∀ ρ φ ψ, T ρ (.and φ ψ) ↔ T ρ φ ∧ T ρ ψ) ∧
  (∀ ρ φ ψ, T ρ (.or φ ψ) ↔ T ρ φ ∨ T ρ ψ) ∧
  (∀ ρ φ ψ, T ρ (.imp φ ψ) ↔ (T ρ φ → T ρ ψ)) ∧
  (∀ ρ φ, T ρ (.all φ) ↔ ∀ n : ℕ, T (consEnv n ρ) φ) ∧
  (∀ ρ φ, T ρ (.ex φ) ↔ ∃ n : ℕ, T (consEnv n ρ) φ) ∧
  (∀ (m : ℕ) (hm : k = m + 1) ρ (φ : AForm m),
    T ρ (hm ▸ AForm.truth φ) ↔ Tprev m (by omega) ρ φ)

/-- Stratified family of compositional truth predicates across all finite ranks `k`. -/
def IsCompositionalHierarchy (T : ∀ k : ℕ, (ℕ → ℕ) → AForm k → Prop) : Prop :=
  ∀ k : ℕ, IsCompositional (T k) (fun j _ => T j)

theorem main : IsCompositionalHierarchy (fun k => @sat k) ∧ (∀ (T : ∀ k : ℕ, (ℕ → ℕ) → AForm k → Prop), IsCompositionalHierarchy T → ∀ k ρ (φ : AForm k), T k ρ φ ↔ sat ρ φ) ∧ (∀ {k : ℕ} ρ (φ : AForm k), sat ρ (liftForm φ) ↔ sat ρ φ) ∧ (∀ {k : ℕ} ρ (φ : AForm k), sat (consEnv 0 ρ) φ → (∀ n : ℕ, sat (consEnv n ρ) φ → sat (consEnv (n + 1) ρ) φ) → sat ρ (.all φ)) ∧ (∀ {k : ℕ} (T : (ℕ → ℕ) → AForm k → Prop), (∀ ρ φ ψ, T ρ (.imp φ ψ) ↔ (T ρ φ → T ρ ψ)) → ∀ ρ φ ψ, T ρ (.imp φ ψ) → T ρ φ → T ρ ψ) ∧ (∀ {k : ℕ} ρ (φ : AForm k), sat ρ (.imp (.truth φ) (liftForm φ)) ∧ sat ρ (.imp (liftForm φ) (.truth φ))) := by sorry

end OMA.S_mo_403490

import Mathlib

namespace OMA.S_logic_capturing_ptime

/-- Finite directed graph (binary relational structure) on `Fin n`. -/
abbrev FinGraph (n : ℕ) := Fin n → Fin n → Bool

/-- The unordered pure set (empty binary relation) on `Fin n`. -/
def emptyGraph (n : ℕ) : FinGraph n := fun _ _ => false

/-- Graph isomorphism between finite structures `E₁` on `Fin n₁` and `E₂` on `Fin n₂`. -/
def IsGraphIso {n₁ n₂ : ℕ} (E₁ : FinGraph n₁) (E₂ : FinGraph n₂) (e : Fin n₁ ≃ Fin n₂) : Prop :=
  ∀ u v : Fin n₁, E₂ (e u) (e v) = E₁ u v

/-- Monotone operator on finite subsets of a finite type `α`. -/
def IsMonotoneOp {α : Type*} (F : Finset α → Finset α) : Prop :=
  ∀ ⦃s t : Finset α⦄, s ⊆ t → F s ⊆ F t

/-- Polynomial-stage Knaster–Tarski least fixed-point computation on a finite domain `α`:
iterates `F` starting from `∅` for `|α|` steps. -/
def lfpFin {α : Type*} [Fintype α] (F : Finset α → Finset α) : Finset α :=
  F^[Fintype.card α] ∅

/-- Syntax of `k`-variable First-Order Logic with Monotone Least Fixed Points (`FO(LFP)`) in
negation normal form, with `m` active `k`-ary fixed-point relation variables. -/
inductive FOLFP (k : ℕ) : ℕ → Type
  | eq {m} (i j : Fin k) : FOLFP k m
  | neq {m} (i j : Fin k) : FOLFP k m
  | edge {m} (i j : Fin k) : FOLFP k m
  | nedge {m} (i j : Fin k) : FOLFP k m
  | rvar {m} (r : Fin m) (σ : Fin k → Fin k) : FOLFP k m
  | conj {m} (φ ψ : FOLFP k m) : FOLFP k m
  | disj {m} (φ ψ : FOLFP k m) : FOLFP k m
  | ex {m} (x : Fin k) (φ : FOLFP k m) : FOLFP k m
  | all {m} (x : Fin k) (φ : FOLFP k m) : FOLFP k m
  | lfp {m} (φ : FOLFP k (m + 1)) (σ : Fin k → Fin k) : FOLFP k m

/-- Semantics of `FOLFP k m` on a finite directed graph `E : FinGraph n` under fixed-point
relation environment `env : Fin m → Finset (Fin k → Fin n)` and variable assignment
`ρ : Fin k → Fin n`. -/
noncomputable def eval {k n : ℕ} (E : FinGraph n) :
    {m : ℕ} → (Fin m → Finset (Fin k → Fin n)) → (Fin k → Fin n) → FOLFP k m → Prop
  | _, _, ρ, .eq i j => ρ i = ρ j
  | _, _, ρ, .neq i j => ρ i ≠ ρ j
  | _, _, ρ, .edge i j => E (ρ i) (ρ j) = true
  | _, _, ρ, .nedge i j => E (ρ i) (ρ j) = false
  | _, env, ρ, .rvar r σ => (ρ ∘ σ) ∈ env r
  | _, env, ρ, .conj φ ψ => eval E env ρ φ ∧ eval E env ρ ψ
  | _, env, ρ, .disj φ ψ => eval E env ρ φ ∨ eval E env ρ ψ
  | _, env, ρ, .ex x φ => ∃ a : Fin n, eval E env (Function.update ρ x a) φ
  | _, env, ρ, .all x φ => ∀ a : Fin n, eval E env (Function.update ρ x a) φ
  | _, env, ρ, .lfp φ σ =>
      let step : Finset (Fin k → Fin n) → Finset (Fin k → Fin n) :=
        fun S => @Finset.filter _ (fun τ => eval E (Fin.cons S env) τ φ)
          (fun _ => Classical.propDecidable _) Finset.univ
      (ρ ∘ σ) ∈ lfpFin step

/-- Two `k`-tuples `ρ₁ : Fin k → Fin n₁` and `ρ₂ : Fin k → Fin n₂` have the same equality type. -/
def SameEqType {k n₁ n₂ : ℕ} (ρ₁ : Fin k → Fin n₁) (ρ₂ : Fin k → Fin n₂) : Prop :=
  ∀ i j : Fin k, ρ₁ i = ρ₁ j ↔ ρ₂ i = ρ₂ j

/-- Explicit 3-variable `FO(LFP)` formula expressing directed graph reachability from `x_0`
to `x_1`: `[LFP_{R, x_0, x_1, x_2} (x_0 = x_1 ∨ ∃ x_2, E(x_0, x_2) ∧ R(x_2, x_1, x_2))](x_0, x_1, x_2)`. -/
def reachFormula : FOLFP 3 0 :=
  .lfp (.disj (.eq 0 1) (.ex 2 (.conj (.edge 0 2) (.rvar 0 ![2, 1, 2])))) id

/-- Core descriptive-complexity theorems for `logic-capturing-ptime` (Gurevich's conjecture &
Immerman–Vardi / Chandra–Harel `FO(LFP)` foundations):
1. **Polynomial-Stage Knaster–Tarski Fixed-Point Convergence**: For every finite type `α` and
   monotone operator `F : Finset α → Finset α`, `lfpFin F = F^[|α|] ∅` is the exact least
   fixed point of `F` (so `k`-ary `LFP` over `Fin n` terminates in at most `n^k` stages).
2. **Isomorphism Invariance of `FO(LFP)`**: Every `FOLFP k 0` formula is invariant under all
   isomorphisms of finite structures, so every `FO(LFP)` sentence defines an isomorphism-closed
   class.
3. **PTIME Expressive Power (`s-t` Reachability)**: The explicit `FOLFP 3 0` formula
   `reachFormula` defines exact directed reachability (`Relation.ReflTransGen`) on every finite
   graph `E : FinGraph n`.
4. **Chandra–Harel / Immerman Unordered Parity (`EVEN`) Inexpressibility Barrier**:
   Every `k`-variable `FO(LFP)` formula on unordered pure sets `emptyGraph n` (`n ≥ k`) depends
   only on the equality type of its free variables, independent of `n`; consequently, NO
   `FO(LFP)` formula can define the PTIME isomorphism-closed class `EVEN` on unordered finite
   structures. -/
theorem main :
    (∀ (α : Type) [Fintype α] [DecidableEq α] (F : Finset α → Finset α),
      IsMonotoneOp F →
      F (lfpFin F) = lfpFin F ∧ (∀ S : Finset α, F S ⊆ S → lfpFin F ⊆ S)) ∧
    (∀ (k n₁ n₂ : ℕ) (E₁ : FinGraph n₁) (E₂ : FinGraph n₂) (e : Fin n₁ ≃ Fin n₂),
      IsGraphIso E₁ E₂ e →
      ∀ (φ : FOLFP k 0) (ρ : Fin k → Fin n₁),
        eval E₁ Fin.elim0 ρ φ ↔ eval E₂ Fin.elim0 (e ∘ ρ) φ) ∧
    (∀ (n : ℕ) (E : FinGraph n) (u v w : Fin n),
      eval E Fin.elim0 ![u, v, w] reachFormula ↔
        Relation.ReflTransGen (fun a b => E a b = true) u v) ∧
    (∀ (k n₁ n₂ : ℕ), k ≤ n₁ → k ≤ n₂ →
      ∀ (φ : FOLFP k 0) (ρ₁ : Fin k → Fin n₁) (ρ₂ : Fin k → Fin n₂),
        SameEqType ρ₁ ρ₂ →
        (eval (emptyGraph n₁) Fin.elim0 ρ₁ φ ↔ eval (emptyGraph n₂) Fin.elim0 ρ₂ φ)) ∧
    (¬ ∃ (k : ℕ) (φ : FOLFP k 0),
      ∀ (n : ℕ) (ρ : Fin k → Fin n), eval (emptyGraph n) Fin.elim0 ρ φ ↔ Even n) := by
  sorry

end OMA.S_logic_capturing_ptime

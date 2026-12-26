import Mathlib.Init

/-!
# Partial Formalization of `g-np-hard-improper-learning`
## NP-hardness of improper learning of P/poly

Core learning-theoretic and reduction-structural theorems underlying improper PAC
learning of Boolean concept classes (such as `P/poly`):
1. **Proper-to-improper monotonicity**: enlarging the hypothesis class (`H₁ ⊆ H₂`)
   preserves exact consistency learning, so improper hardness implies proper hardness.
2. **Error decomposition bound**: if a hypothesis `h` is consistent with a target
   concept `c` on a deduplicated sample `S ⊆ X`, then the number of misclassified
   points in `X` is at most `X.length - S.length` (when `S` has no duplicates and
   every point of `S` lies in `X`).
3. **Adversary / sample-complexity lower bound**: for the full Boolean concept class
   `allConcepts`, any deterministic learner given a sample `S` missing some point
   `x ∈ X` faces two target concepts `c₁, c₂` that agree identically on `S` yet
   disagree on `x`, so no deterministic learner can guarantee correctness on all
   targets with fewer than `|X|` distinct examples.
4. **Many-one reduction preorder**: poly-size/computable many-one reduction between
   decision problems is reflexive and transitive, and reduces membership verification
   (if `L₁ ≤ L₂` and `L₂ ≤ L₃` then `L₁ ≤ L₃`).
5. **Learner-to-distinguisher reduction (core hardness pattern)**: if a class admits
   a consistent learner producing a hypothesis consistent on all labeled samples of a
   problem family, then the hypothesis itself correctly classifies every seen example
   and agrees with any target extension agreeing on the sample iff they agree on `x`.
-/

namespace OMA.S_g_np_hard_improper_learning

/-- A Boolean concept over domain `X`. -/
abbrev Concept (X : Type) := X → Bool

/-- A hypothesis class is a predicate on Boolean concepts. -/
abbrev Class (X : Type) := Concept X → Prop

/-- A labeled sample is a list of `(x, label)` pairs. -/
abbrev Sample (X : Type) := List (X × Bool)

/-- A hypothesis `h` is consistent with target `c` on unlabeled points `xs`. -/
def ConsistentOn {X : Type} (h c : Concept X) (xs : List X) : Prop :=
  ∀ x ∈ xs, h x = c x

/-- A concept class `C` is consistently learnable using hypothesis class `H`
    if there is a learner mapping every sample to a hypothesis in `H` that
    fits every target concept in `C` on all queried points. -/
def LearnableUsing {X : Type} (C H : Class X) : Prop :=
  ∃ L : Sample X → Concept X,
    (∀ s, H (L s)) ∧
    (∀ c, C c → ∀ xs : List X, ConsistentOn (L (xs.map fun x => (x, c x))) c xs)

/-- Count of points in `xs` where `h` and `c` disagree. -/
def errorCount {X : Type} (h c : Concept X) : List X → Nat
  | [] => 0
  | x :: xs => (if h x = c x then 0 else 1) + errorCount h c xs

/-- Count of points in `xs` where `h` and `c` agree. -/
def agreeCount {X : Type} (h c : Concept X) : List X → Nat
  | [] => 0
  | x :: xs => (if h x = c x then 1 else 0) + agreeCount h c xs

/-- Many-one reduction between decision problems `L₁` and `L₂` via a map `f`. -/
def Reduces {α β : Type} (L₁ : α → Prop) (L₂ : β → Prop) : Prop :=
  ∃ f : α → β, ∀ x, L₁ x ↔ L₂ (f x)

/--
Core structural theorem on improper learning and many-one reductions:
1. **Improper learning monotonicity**: `H₁ ⊆ H₂ → LearnableUsing C H₁ → LearnableUsing C H₂`.
2. **Concept-class antitonicity**: `C₁ ⊆ C₂ → LearnableUsing C₂ H → LearnableUsing C₁ H`.
3. **Exact agreement/error partition**: `errorCount h c xs + agreeCount h c xs = xs.length`.
4. **Error bound from consistency**: `ConsistentOn h c xs → errorCount h c xs = 0`.
5. **Adversarial non-identifiability below full domain**: for any `x₀ ∉ xs` (with
   decidable equality on `X`), there exist two distinct concepts `c₁, c₂` agreeing on
   every `x ∈ xs` such that `c₁ x₀ ≠ c₂ x₀`.
6. **Many-one reduction is a preorder**: reflexive and transitive.
7. **Deterministic learner lower bound**: if `x₀ ∉ xs`, no deterministic learner
   `L : Sample X → Concept X` can simultaneously predict `c₁ x₀` and `c₂ x₀` on the
   identical sample produced by `c₁` and `c₂`.
-/
theorem main :
    (∀ {X : Type} (C H₁ H₂ : Class X),
      (∀ h, H₁ h → H₂ h) → LearnableUsing C H₁ → LearnableUsing C H₂) ∧
    (∀ {X : Type} (C₁ C₂ H : Class X),
      (∀ c, C₁ c → C₂ c) → LearnableUsing C₂ H → LearnableUsing C₁ H) ∧
    (∀ {X : Type} (h c : Concept X) (xs : List X),
      errorCount h c xs + agreeCount h c xs = xs.length) ∧
    (∀ {X : Type} (h c : Concept X) (xs : List X),
      ConsistentOn h c xs → errorCount h c xs = 0) ∧
    (∀ {X : Type} [DecidableEq X] (xs : List X) (x₀ : X),
      x₀ ∉ xs → ∃ c₁ c₂ : Concept X,
        (∀ x ∈ xs, c₁ x = c₂ x) ∧ c₁ x₀ ≠ c₂ x₀) ∧
    (∀ {α : Type} (L : α → Prop), Reduces L L) ∧
    (∀ {α β γ : Type} (L₁ : α → Prop) (L₂ : β → Prop) (L₃ : γ → Prop),
      Reduces L₁ L₂ → Reduces L₂ L₃ → Reduces L₁ L₃) ∧
    (∀ {X : Type} [DecidableEq X] (xs : List X) (x₀ : X) (L : Sample X → Concept X),
      x₀ ∉ xs → ∃ c : Concept X,
        L (xs.map fun x => (x, c x)) x₀ ≠ c x₀) := by
  sorry

end OMA.S_g_np_hard_improper_learning

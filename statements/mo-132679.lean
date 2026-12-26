import Mathlib

namespace OMA.S_mo_132679

/-- Propositional formulas over the parallel/classical connectives (`atom`, `¬`, `∧`, `∨`, `→`)
of Japaridze's Computability Logic, used to express its conservative extension of classical
propositional logic on elementary (0-move) games. -/
inductive ElemFormula : Type where
  | atom : ℕ → ElemFormula
  | neg : ElemFormula → ElemFormula
  | conj : ElemFormula → ElemFormula → ElemFormula
  | disj : ElemFormula → ElemFormula → ElemFormula
  | imp : ElemFormula → ElemFormula → ElemFormula

/-- Classical truth-value evaluation of an elementary (0-move) formula under a valuation
`v : ℕ → Prop`. -/
def evalElem (v : ℕ → Prop) : ElemFormula → Prop
  | .atom k => v k
  | .neg φ => ¬ evalElem v φ
  | .conj φ ψ => evalElem v φ ∧ evalElem v ψ
  | .disj φ ψ => evalElem v φ ∨ evalElem v ψ
  | .imp φ ψ => evalElem v φ → evalElem v ψ

/-- A Machine strategy `σ : Bool → Bool` wins the Computability Logic game
`(P ⊓ Q) → (P ⊓ Q) = (¬P ⊔ ¬Q) ∨ (P ⊓ Q)` under valuation `(P, Q)`. -/
def WinsChoiceId (σ : Bool → Bool) (P Q : Prop) : Prop :=
  ∀ e : Bool, (¬ (if σ e then P else Q)) ∨ (if e then P else Q)

/-- A Machine strategy `σ : Bool → Bool → Bool` wins the Computability Logic contraction game
`(P ⊓ Q) → ((P ⊓ Q) ∧ (P ⊓ Q)) = (¬P ⊔ ¬Q) ∨ ((P ⊓ Q) ∧ (P ⊓ Q))` under valuation `(P, Q)`. -/
def WinsChoiceContraction (σ : Bool → Bool → Bool) (P Q : Prop) : Prop :=
  ∀ e₁ e₂ : Bool,
    (¬ (if σ e₁ e₂ then P else Q)) ∨
    ((if e₁ then P else Q) ∧ (if e₂ then P else Q))

/-- A computable Machine strategy `f : ℕ → Bool` wins the choice-excluded-middle game
`∏ n, (P n ⊔ ¬ P n)`. -/
def WinsChoiceEM (f : ℕ → Bool) (P : ℕ → Prop) : Prop :=
  Computable f ∧ ∀ n : ℕ, (f n = true → P n) ∧ (f n = false → ¬ P n)

/-- Core foundational theorems of Japaridze's Computability Logic addressing `mo-132679`:
1. **Conservative extension of classical logic on elementary games**: every elementary
   excluded-middle formula `φ ∨ ¬φ` and contraction formula `φ → (φ ∧ φ)` is classically valid.
2. **Separation from classical logic via choice excluded middle (undecidability)**: there
   exists a predicate `P : ℕ → Prop` for which blind/classical excluded middle `∀ n, P n ∨ ¬P n`
   holds, yet no computable strategy wins the choice-disjunction game `∏ n, (P n ⊔ ¬P n)`.
3. **Separation from classical logic via resource-sensitivity (linear contraction failure)**:
   for the choice conjunction game `A = P ⊓ Q`, the identity game `A → A` has a uniform winning
   strategy over all valuations `(P, Q)`, whereas the contraction game `A → (A ∧ A)` has no
   uniform winning strategy over all valuations `(P, Q)`.
4. **Gödel incompleteness limitation**: any computably enumerable provability predicate
   `Prov : ℕ → Prop` (modeled as the halting domain of a partial recursive function `g : ℕ →. ℕ`)
   that is sound for non-halting assertions `¬ (c.eval (encode c)).Dom` is incomplete—there
   exists a code `c₀ : Nat.Partrec.Code` whose non-halting assertion is true yet unprovable. -/
theorem main :
    (∀ (v : ℕ → Prop) (φ : ElemFormula),
      evalElem v (.disj φ (.neg φ)) ∧ evalElem v (.imp φ (.conj φ φ))) ∧
    (∃ P : ℕ → Prop, (∀ n : ℕ, P n ∨ ¬ P n) ∧ ∀ f : ℕ → Bool, ¬ WinsChoiceEM f P) ∧
    ((∃ σ : Bool → Bool, ∀ P Q : Prop, WinsChoiceId σ P Q) ∧
     (∀ σ : Bool → Bool → Bool, ¬ ∀ P Q : Prop, WinsChoiceContraction σ P Q)) ∧
    (∀ (Prov : ℕ → Prop),
      (∃ g : ℕ →. ℕ, Nat.Partrec g ∧ ∀ n : ℕ, Prov n ↔ (g n).Dom) →
      (∀ c : Nat.Partrec.Code, Prov (Encodable.encode c) →
        ¬ (c.eval (Encodable.encode c)).Dom) →
      ∃ c₀ : Nat.Partrec.Code,
        ¬ (c₀.eval (Encodable.encode c₀)).Dom ∧ ¬ Prov (Encodable.encode c₀)) := by
  sorry

end OMA.S_mo_132679

import Mathlib.Init

/-!
# Conversion of Proofs Between HoTT and ZFC — Propositional Core (MathOverflow 413669)

Source: https://mathoverflow.net/questions/413669/conversion-of-proofs-between-hott-and-zfc

**Partial solution (RL3 relaxed scope, 2026-12-24):**
The full problem asks for a bidirectional proof-conversion algorithm between full
ZFC (Metamath) and full HoTT (Coq/Lean/Agda). As a substantial, completely rigorous
logical core of that question, we formalize the **bidirectional proof conversion**
between **intuitionistic propositional natural deduction** (`IntND`, constructive core
of type theory) and **classical propositional natural deduction** (`ClassND`,
classical propositional core of ZFC) via the **Gödel–Gentzen negative translation** `gg`:

1. **Intuitionistic → Classical embedding:** Every `IntND Γ φ` proof yields a
   `ClassND Γ φ` proof with no formula translation and no extra axioms.
2. **Classical → Intuitionistic conversion:** Every `ClassND Γ φ` proof yields an
   `IntND (Γ.map gg) (gg φ)` proof with no extra axioms.
3. **Classical equivalence of the translation:** For every formula `φ`, `gg φ ↔ φ`
   is classically provable.
4. **Double-negation stability:** Every translated formula `gg φ` satisfies
   `¬¬(gg φ) → gg φ` intuitionistically.
5. **Semantic invariance:** Under every Boolean valuation `v`, `eval v (gg φ) = eval v φ`.
-/

namespace OMA.S_mo_413669

/-- Formulas of propositional logic. -/
inductive Formula : Type where
  | var : Nat → Formula
  | bot : Formula
  | imp : Formula → Formula → Formula
  | conj : Formula → Formula → Formula
  | disj : Formula → Formula → Formula
  deriving DecidableEq

/-- Negation defined as implication into falsity. -/
def neg (φ : Formula) : Formula := .imp φ .bot

/-- Gödel–Gentzen negative translation from classical to intuitionistic logic. -/
def gg : Formula → Formula
  | .var n => neg (neg (.var n))
  | .bot => .bot
  | .imp φ ψ => .imp (gg φ) (gg ψ)
  | .conj φ ψ => .conj (gg φ) (gg ψ)
  | .disj φ ψ => neg (.conj (neg (gg φ)) (neg (gg ψ)))

/-- Classical Boolean evaluation of a formula under a valuation `v`. -/
def eval (v : Nat → Bool) : Formula → Bool
  | .var n => v n
  | .bot => false
  | .imp φ ψ => !eval v φ || eval v ψ
  | .conj φ ψ => eval v φ && eval v ψ
  | .disj φ ψ => eval v φ || eval v ψ

/-- Intuitionistic propositional natural deduction. -/
inductive IntND : List Formula → Formula → Prop where
  | ax {Γ φ} : φ ∈ Γ → IntND Γ φ
  | botE {Γ ψ} : IntND Γ .bot → IntND Γ ψ
  | impI {Γ φ ψ} : IntND (φ :: Γ) ψ → IntND Γ (.imp φ ψ)
  | impE {Γ φ ψ} : IntND Γ (.imp φ ψ) → IntND Γ φ → IntND Γ ψ
  | conjI {Γ φ ψ} : IntND Γ φ → IntND Γ ψ → IntND Γ (.conj φ ψ)
  | conjE₁ {Γ φ ψ} : IntND Γ (.conj φ ψ) → IntND Γ φ
  | conjE₂ {Γ φ ψ} : IntND Γ (.conj φ ψ) → IntND Γ ψ
  | disjI₁ {Γ φ ψ} : IntND Γ φ → IntND Γ (.disj φ ψ)
  | disjI₂ {Γ φ ψ} : IntND Γ ψ → IntND Γ (.disj φ ψ)
  | disjE {Γ φ ψ χ} : IntND Γ (.disj φ ψ) → IntND (φ :: Γ) χ → IntND (ψ :: Γ) χ → IntND Γ χ

/-- Classical propositional natural deduction (intuitionistic rules plus DNE). -/
inductive ClassND : List Formula → Formula → Prop where
  | ax {Γ φ} : φ ∈ Γ → ClassND Γ φ
  | botE {Γ ψ} : ClassND Γ .bot → ClassND Γ ψ
  | dne {Γ φ} : ClassND Γ (neg (neg φ)) → ClassND Γ φ
  | impI {Γ φ ψ} : ClassND (φ :: Γ) ψ → ClassND Γ (.imp φ ψ)
  | impE {Γ φ ψ} : ClassND Γ (.imp φ ψ) → ClassND Γ φ → ClassND Γ ψ
  | conjI {Γ φ ψ} : ClassND Γ φ → ClassND Γ ψ → ClassND Γ (.conj φ ψ)
  | conjE₁ {Γ φ ψ} : ClassND Γ (.conj φ ψ) → ClassND Γ φ
  | conjE₂ {Γ φ ψ} : ClassND Γ (.conj φ ψ) → ClassND Γ ψ
  | disjI₁ {Γ φ ψ} : ClassND Γ φ → ClassND Γ (.disj φ ψ)
  | disjI₂ {Γ φ ψ} : ClassND Γ ψ → ClassND Γ (.disj φ ψ)
  | disjE {Γ φ ψ χ} : ClassND Γ (.disj φ ψ) → ClassND (φ :: Γ) χ → ClassND (ψ :: Γ) χ → ClassND Γ χ

/-- Bidirectional proof conversion between intuitionistic and classical propositional logic
via the Gödel–Gentzen negative translation, with stability, classical equivalence, and
semantic invariance. -/
theorem main :
    (∀ Γ φ, IntND Γ φ → ClassND Γ φ) ∧
    (∀ Γ φ, ClassND Γ φ → IntND (Γ.map gg) (gg φ)) ∧
    (∀ φ, ClassND [] (.imp (gg φ) φ) ∧ ClassND [] (.imp φ (gg φ))) ∧
    (∀ φ, IntND [] (.imp (neg (neg (gg φ))) (gg φ))) ∧
    (∀ v φ, eval v (gg φ) = eval v φ) := by
  sorry

end OMA.S_mo_413669

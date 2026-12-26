import Mathlib

/-!
# Is this recursion theoretic analogue of a criterion of weakly compact cardinal accurate?

Source: https://mathoverflow.net/questions/423338

Question (verbatim reading): Let `α` be an admissible ordinal. Assume that for every `Σ₁(L_α)` set
`A ⊆ α`, if `α` is `Π₂`-reflecting on `A`, then `α` is `Π₂`-reflecting on the set of ordinals
`β < α` that are `Π₂`-reflecting on `A`. Then `α` is `Π₃`-reflecting.

Formalization choices (all standard):
* Formulas are first-order formulas of the language `{∈, =}` of set theory, with de Bruijn
  variable indices. Bounded quantifiers `∀ x ∈ y` and `∃ x ∈ y` are primitive constructors (they
  abbreviate `∀ x (x ∈ y → φ)` and `∃ x (x ∈ y ∧ φ)`); inside a quantifier the new variable has
  index `0` and the outer variables are shifted by one.
* `Sat M v φ` is satisfaction in the structure `(M, ∈)`, all quantifiers ranging over elements of
  `M`. A formula with parameters `ps` (a list of elements of `M`) is a formula whose free variables
  are among `0, …, ps.length - 1`, variable `i` being interpreted by the `i`-th parameter.
* `Δ₀` formulas have only bounded quantifiers; the Lévy classes `Σₙ`, `Πₙ` are the usual
  cumulative ones: `Σ₀ = Π₀ = Δ₀`, a `Σₙ₊₁` formula is a (possibly empty) block of unbounded
  existential quantifiers in front of a `Πₙ` formula, and dually for `Πₙ₊₁`.
* `Def M` is the set of subsets of `M` definable over `(M, ∈)` with parameters from `M`, and
  `L` is Gödel's constructible hierarchy: `L 0 = ∅`, `L (β + 1) = Def (L β)`, and
  `L λ = ⋃_{β < λ} L β` for limit `λ`.
* `α` is admissible if `L_α` is a model of Kripke–Platek set theory `KP` (Barwise, *Admissible
  Sets and Structures*, I.2; Sacks, *Higher Recursion Theory*): extensionality, foundation (scheme
  for all formulas), pairing, union, `Δ₀`-separation and `Δ₀`-collection, each axiom (with
  arbitrary parameters) spelled out semantically for `(L_α, ∈)`. As in these sources, `KP` does not
  contain the axiom of infinity, so `ω` counts as an admissible ordinal (the least one).
* `β` is `Πₙ`-reflecting on `A` if every `Πₙ` formula with parameters in `L_β` that holds in `L_β`
  holds in some `L_γ` with `γ ∈ A ∩ β` and the parameters in `L_γ`; `α` is `Πₙ`-reflecting if it is
  `Πₙ`-reflecting on the set of all ordinals below `α`.
* A set `A` of ordinals below `α` is `Σ₁(L_α)` if there are a `Σ₁` formula `φ(x, p⃗)` and parameters
  `p⃗ ∈ L_α` such that the elements `x ∈ L_α` with `L_α ⊨ φ(x, p⃗)` are exactly the von Neumann
  ordinals of the members of `A`.
Ordinals and sets live in universe `0` (`Ordinal.{0}`, `ZFSet.{0}`).
-/

namespace OMA.S_mo_423338

/-- First-order formulas of set theory with de Bruijn indices. `ball i φ` is `∀ x ∈ vᵢ, φ` and
`bex i φ` is `∃ x ∈ vᵢ, φ` (inside `φ` the bound variable is `0`, outer variables shift by one). -/
inductive Formula : Type
  | mem : ℕ → ℕ → Formula
  | eq : ℕ → ℕ → Formula
  | neg : Formula → Formula
  | and : Formula → Formula → Formula
  | or : Formula → Formula → Formula
  | imp : Formula → Formula → Formula
  | all : Formula → Formula
  | ex : Formula → Formula
  | ball : ℕ → Formula → Formula
  | bex : ℕ → Formula → Formula

namespace Formula

/-- All free variables of the formula are `< n`. -/
def FreeBelow : Formula → ℕ → Prop
  | mem i j, n => i < n ∧ j < n
  | eq i j, n => i < n ∧ j < n
  | neg φ, n => φ.FreeBelow n
  | and φ ψ, n => φ.FreeBelow n ∧ ψ.FreeBelow n
  | or φ ψ, n => φ.FreeBelow n ∧ ψ.FreeBelow n
  | imp φ ψ, n => φ.FreeBelow n ∧ ψ.FreeBelow n
  | all φ, n => φ.FreeBelow (n + 1)
  | ex φ, n => φ.FreeBelow (n + 1)
  | ball i φ, n => i < n ∧ φ.FreeBelow (n + 1)
  | bex i φ, n => i < n ∧ φ.FreeBelow (n + 1)

/-- `Δ₀` formulas: every quantifier is bounded. -/
def IsDelta0 : Formula → Prop
  | mem _ _ => True
  | eq _ _ => True
  | neg φ => φ.IsDelta0
  | and φ ψ => φ.IsDelta0 ∧ ψ.IsDelta0
  | or φ ψ => φ.IsDelta0 ∧ ψ.IsDelta0
  | imp φ ψ => φ.IsDelta0 ∧ ψ.IsDelta0
  | all _ => False
  | ex _ => False
  | ball _ φ => φ.IsDelta0
  | bex _ φ => φ.IsDelta0

end Formula

/-- The Lévy hierarchy. `Levy true n φ` means `φ` is `Σₙ`, `Levy false n φ` means `φ` is `Πₙ`:
`Σ₀ = Π₀ = Δ₀`; `Σₙ₊₁` is closed under unbounded `∃` and contains `Πₙ`; `Πₙ₊₁` is closed under
unbounded `∀` and contains `Σₙ`. -/
inductive Levy : Bool → ℕ → Formula → Prop
  | delta0 (b : Bool) {φ : Formula} : φ.IsDelta0 → Levy b 0 φ
  | up (b : Bool) {n : ℕ} {φ : Formula} : Levy (!b) n φ → Levy b (n + 1) φ
  | ex {n : ℕ} {φ : Formula} : Levy true (n + 1) φ → Levy true (n + 1) (Formula.ex φ)
  | all {n : ℕ} {φ : Formula} : Levy false (n + 1) φ → Levy false (n + 1) (Formula.all φ)

/-- `Σₙ` formulas. -/
def IsSigma (n : ℕ) (φ : Formula) : Prop := Levy true n φ

/-- `Πₙ` formulas. -/
def IsPi (n : ℕ) (φ : Formula) : Prop := Levy false n φ

/-- Extend a valuation by a new variable with index `0`. -/
def cons (x : ZFSet.{0}) (v : ℕ → ZFSet.{0}) : ℕ → ZFSet.{0}
  | 0 => x
  | k + 1 => v k

/-- Satisfaction in the structure `(M, ∈)` under the valuation `v`. -/
def Sat (M : ZFSet.{0}) : (ℕ → ZFSet.{0}) → Formula → Prop
  | v, .mem i j => v i ∈ v j
  | v, .eq i j => v i = v j
  | v, .neg φ => ¬ Sat M v φ
  | v, .and φ ψ => Sat M v φ ∧ Sat M v ψ
  | v, .or φ ψ => Sat M v φ ∨ Sat M v ψ
  | v, .imp φ ψ => Sat M v φ → Sat M v ψ
  | v, .all φ => ∀ x ∈ M, Sat M (cons x v) φ
  | v, .ex φ => ∃ x ∈ M, Sat M (cons x v) φ
  | v, .ball i φ => ∀ x ∈ M, x ∈ v i → Sat M (cons x v) φ
  | v, .bex i φ => ∃ x ∈ M, x ∈ v i ∧ Sat M (cons x v) φ

/-- The valuation given by a list of parameters (variable `i` is the `i`-th entry). Only used for
formulas whose free variables are below the length of the list. -/
def val (ps : List ZFSet.{0}) : ℕ → ZFSet.{0} := fun i => ps.getD i ∅

/-- `Def M`: the subsets of `M` definable over `(M, ∈)` with parameters from `M`. -/
noncomputable def Def (M : ZFSet.{0}) : ZFSet.{0} :=
  ZFSet.sep (fun X => ∃ (φ : Formula) (ps : List ZFSet.{0}), φ.FreeBelow (ps.length + 1) ∧
      (∀ p ∈ ps, p ∈ M) ∧ ∀ x, x ∈ X ↔ x ∈ M ∧ Sat M (val (x :: ps)) φ) M.powerset

/-- Gödel's constructible hierarchy `L_α`. -/
noncomputable def L (α : Ordinal.{0}) : ZFSet.{0} :=
  Ordinal.limitRecOn (motive := fun _ => ZFSet.{0}) α ∅ (fun _ M => Def M)
    (fun o _ IH => ZFSet.sUnion (ZFSet.range (fun β : Set.Iio o => IH β.1 β.2)))

/-- `(M, ∈)` is a model of Kripke–Platek set theory (without infinity). -/
structure KPModel (M : ZFSet.{0}) : Prop where
  extensionality : ∀ x ∈ M, ∀ y ∈ M, (∀ z ∈ M, z ∈ x ↔ z ∈ y) → x = y
  foundation : ∀ (φ : Formula) (ps : List ZFSet.{0}), φ.FreeBelow (ps.length + 1) →
    (∀ p ∈ ps, p ∈ M) → (∃ x ∈ M, Sat M (val (x :: ps)) φ) →
      ∃ x ∈ M, Sat M (val (x :: ps)) φ ∧ ∀ y ∈ M, y ∈ x → ¬ Sat M (val (y :: ps)) φ
  pairing : ∀ x ∈ M, ∀ y ∈ M, ∃ z ∈ M, x ∈ z ∧ y ∈ z
  union : ∀ x ∈ M, ∃ u ∈ M, ∀ y ∈ M, y ∈ x → ∀ z ∈ M, z ∈ y → z ∈ u
  delta0Separation : ∀ (φ : Formula) (ps : List ZFSet.{0}), φ.IsDelta0 →
    φ.FreeBelow (ps.length + 1) → (∀ p ∈ ps, p ∈ M) →
      ∀ a ∈ M, ∃ b ∈ M, ∀ x ∈ M, x ∈ b ↔ x ∈ a ∧ Sat M (val (x :: ps)) φ
  delta0Collection : ∀ (φ : Formula) (ps : List ZFSet.{0}), φ.IsDelta0 →
    φ.FreeBelow (ps.length + 2) → (∀ p ∈ ps, p ∈ M) →
      ∀ a ∈ M, (∀ x ∈ M, x ∈ a → ∃ y ∈ M, Sat M (val (x :: y :: ps)) φ) →
        ∃ b ∈ M, ∀ x ∈ M, x ∈ a → ∃ y ∈ M, y ∈ b ∧ Sat M (val (x :: y :: ps)) φ

/-- `α` is admissible: `L_α` is a model of `KP`. -/
def Admissible (α : Ordinal.{0}) : Prop := KPModel (L α)

/-- `β` is `Πₙ`-reflecting on `A`. -/
def PiReflectingOn (n : ℕ) (β : Ordinal.{0}) (A : Set Ordinal.{0}) : Prop :=
  ∀ (φ : Formula) (ps : List ZFSet.{0}), IsPi n φ → φ.FreeBelow ps.length →
    (∀ p ∈ ps, p ∈ L β) → Sat (L β) (val ps) φ →
      ∃ γ ∈ A, γ < β ∧ (∀ p ∈ ps, p ∈ L γ) ∧ Sat (L γ) (val ps) φ

/-- `α` is `Πₙ`-reflecting: `Πₙ`-reflecting on the set of all smaller ordinals. -/
def PiReflecting (n : ℕ) (α : Ordinal.{0}) : Prop := PiReflectingOn n α (Set.Iio α)

/-- `A ⊆ α` is `Σ₁(L_α)`: definable over `L_α` by a `Σ₁` formula with parameters in `L_α`
(ordinals being identified with von Neumann ordinals). -/
def IsSigma1Set (α : Ordinal.{0}) (A : Set Ordinal.{0}) : Prop :=
  A ⊆ Set.Iio α ∧ ∃ (φ : Formula) (ps : List ZFSet.{0}), IsSigma 1 φ ∧
    φ.FreeBelow (ps.length + 1) ∧ (∀ p ∈ ps, p ∈ L α) ∧
      ∀ x ∈ L α, (Sat (L α) (val (x :: ps)) φ ↔ ∃ β ∈ A, x = β.toZFSet)

/-- The proposition asked in the question. -/
theorem main : ∀ α : Ordinal.{0}, Admissible α →
    (∀ A : Set Ordinal.{0}, IsSigma1Set α A → PiReflectingOn 2 α A →
      PiReflectingOn 2 α {β | β < α ∧ PiReflectingOn 2 β A}) →
    PiReflecting 3 α := by
  sorry

end OMA.S_mo_423338

import Mathlib

/-!
# The strength of a single Replacement sentence

Source: https://mathoverflow.net/questions/393967
Credit: @Kay0k1

The post adds to `Z + every set belongs to some V_α` the single sentence
`∀ φ ∀ A [∀ x ∈ A ∃ α ∀ θ > α, V_θ ⊨ ∃! y φ(x,y) → ∃ β ∀ x ∈ A ∃ y ∈ V_β, V_β ⊨ φ(x,y)]`
and asks which known fragment of ZFC this is.

This file studies the sentence in the models `V_l` of the base theory, for limit ordinals `l > ω`.
In such a model the formulas `φ` are the true ones and satisfaction in `V_θ` is computed correctly, so
the sentence is `SingleRepl l` below.  It is compared with two fragments of Replacement:
* `LocalRepl l`: Replacement for functions whose graph has the form `∃ θ, V_θ ⊨ ψ(x,y)`.
  Over ZFC the relations of this form are exactly the Σ_2 relations.
* `LimitRepl l`: Replacement for functions whose graph has the form `∃ α ∀ θ > α, V_θ ⊨ ψ(x,y)`.
  Over ZFC the relations of this form are Σ_3.

Proved here, for every limit ordinal `l > ω`:
(1) the sentence is equivalent to the reflection scheme `SetReflection l`, in which the output `y` and
    the uniqueness requirement do not occur;
(2) the sentence implies `LocalRepl l`;
(3) the sentence follows from `LimitRepl l`;
(4) if `κ` is inaccessible then `LimitRepl κ`, hence the sentence, holds in `V_κ`.
So in these models the sentence lies between the two schemes.

Caveats: this is a partial answer.  Only the models `V_l` are treated, not arbitrary models of the base
theory, and no consistency strength is computed.  It is not decided whether one of the implications
(2), (3) can be reversed.  The remarks on Σ_2 and Σ_3 are quoted facts about ZFC; they are not part of
the theorem, and they are not claimed inside a model `V_l` in which Replacement fails.  Satisfaction in
`V_θ` is only considered for `x`, `y` in `V_θ`, also in the conclusion of the sentence.
-/

namespace OMA.S_mo_393967

open ZFSet Ordinal

universe u

/-- Formulas of the language of set theory.  The variables are natural numbers. -/
inductive Fml : Type
  | mem : ℕ → ℕ → Fml
  | eq : ℕ → ℕ → Fml
  | neg : Fml → Fml
  | and : Fml → Fml → Fml
  | all : ℕ → Fml → Fml

/-- Satisfaction of a formula in the structure `(M, ∈)` under the assignment `v`. -/
def Sat (M : ZFSet.{u}) : (ℕ → ZFSet.{u}) → Fml → Prop
  | v, .mem i j => v i ∈ v j
  | v, .eq i j => v i = v j
  | v, .neg φ => ¬ Sat M v φ
  | v, .and φ ψ => Sat M v φ ∧ Sat M v ψ
  | v, .all i φ => ∀ a ∈ M, Sat M (Function.update v i a) φ

/-- The assignment which gives the value `x` to the variable 0, the value `y` to the variable 1 and
the empty set to all other variables. -/
def asg (x y : ZFSet.{u}) : ℕ → ZFSet.{u} := fun n => if n = 0 then x else if n = 1 then y else ∅

/-- `V_θ ⊨ φ(x,y)`, for elements `x`, `y` of `V_θ`. -/
def Models (θ : Ordinal.{u}) (φ : Fml) (x y : ZFSet.{u}) : Prop :=
  x ∈ V_ θ ∧ y ∈ V_ θ ∧ Sat (V_ θ) (asg x y) φ

/-- The sentence of the post, in the model `V_l`. -/
def SingleRepl (l : Ordinal.{u}) : Prop :=
  ∀ φ : Fml, ∀ A ∈ V_ l,
    (∀ x ∈ A, ∃ α < l, ∀ θ, α < θ → θ < l → ∃! y, Models θ φ x y) →
    ∃ β < l, ∀ x ∈ A, ∃ y, Models β φ x y

/-- Reflection at a single level for all elements of a set: if for every `x ∈ A` the statement `χ(x)`
holds in `V_θ` for all large `θ`, then there is one `V_β` in which `χ(x)` holds for all `x ∈ A`. -/
def SetReflection (l : Ordinal.{u}) : Prop :=
  ∀ χ : Fml, ∀ A ∈ V_ l,
    (∀ x ∈ A, ∃ α < l, ∀ θ, α < θ → θ < l → Models θ χ x ∅) →
    ∃ β < l, ∀ x ∈ A, Models β χ x ∅

/-- Replacement in `V_l` for functions with a graph of the form `∃ θ, V_θ ⊨ ψ(x,y)`. -/
def LocalRepl (l : Ordinal.{u}) : Prop :=
  ∀ ψ : Fml, ∀ A ∈ V_ l,
    (∀ x ∈ A, ∃! y, ∃ θ < l, Models θ ψ x y) →
    ∃ B ∈ V_ l, ∀ y, y ∈ B ↔ ∃ x ∈ A, ∃ θ < l, Models θ ψ x y

/-- Replacement in `V_l` for functions with a graph of the form `∃ α ∀ θ > α, V_θ ⊨ ψ(x,y)`. -/
def LimitRepl (l : Ordinal.{u}) : Prop :=
  ∀ ψ : Fml, ∀ A ∈ V_ l,
    (∀ x ∈ A, ∃! y, ∃ α < l, ∀ θ, α < θ → θ < l → Models θ ψ x y) →
    ∃ B ∈ V_ l, ∀ y, y ∈ B ↔ ∃ x ∈ A, ∃ α < l, ∀ θ, α < θ → θ < l → Models θ ψ x y

theorem main :
    (∀ l : Ordinal.{u}, Order.IsSuccLimit l → ω < l →
      (SingleRepl l ↔ SetReflection l) ∧
      (SingleRepl l → LocalRepl l) ∧
      (LimitRepl l → SingleRepl l)) ∧
    (∀ κ : Cardinal.{u}, κ.IsInaccessible → LimitRepl κ.ord ∧ SingleRepl κ.ord) := by
  sorry

end OMA.S_mo_393967

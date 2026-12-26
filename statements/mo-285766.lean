import Mathlib

/-!
# Strong compactness cardinals of second order logic give countably complete ultrafilters

Source: https://mathoverflow.net/questions/285766
Credit: @Kay0k1

A fragment of second order logic (monadic set variables with full semantics, constants,
a family of binary relation symbols) is defined below.  If κ is a strong compactness cardinal
for it, then every κ-complete proper filter on every set extends to a countably complete
ultrafilter.
-/

namespace OMA.S_mo_285766

open Cardinal

/-- Terms: a constant symbol or a first order variable. -/
inductive Term (C : Type) : Type
  | const (c : C)
  | var (i : ℕ)

/-- Formulas with first order variables and monadic second order variables. -/
inductive Form (C R : Type) : Type
  | rel (r : R) (s t : Term C)
  | eq (s t : Term C)
  | mem (s : Term C) (X : ℕ)
  | neg (φ : Form C R)
  | conj (φ ψ : Form C R)
  | ex1 (i : ℕ) (φ : Form C R)
  | ex2 (X : ℕ) (φ : Form C R)

/-- A structure for the signature. -/
structure Model (C R : Type) where
  carrier : Type
  nonempty : Nonempty carrier
  const : C → carrier
  rel : R → carrier → carrier → Prop

/-- Value of a term. -/
def Term.val {C R : Type} (M : Model C R) (v : ℕ → M.carrier) : Term C → M.carrier
  | .const c => M.const c
  | .var i => v i

/-- Full (standard) second order satisfaction. -/
def Sat {C R : Type} (M : Model C R) :
    Form C R → (ℕ → M.carrier) → (ℕ → Set M.carrier) → Prop
  | .rel r s t, v, _ => M.rel r (s.val M v) (t.val M v)
  | .eq s t, v, _ => s.val M v = t.val M v
  | .mem s X, v, V => s.val M v ∈ V X
  | .neg φ, v, V => ¬ Sat M φ v V
  | .conj φ ψ, v, V => Sat M φ v V ∧ Sat M ψ v V
  | .ex1 i φ, v, V => ∃ a, Sat M φ (Function.update v i a) V
  | .ex2 X φ, v, V => ∃ A, Sat M φ v (Function.update V X A)

/-- A theory has a model. -/
def Satisfiable {C R : Type} (T : Set (Form C R)) : Prop :=
  ∃ M : Model C R, ∀ φ ∈ T, ∀ v V, Sat M φ v V

/-- κ is a strong compactness cardinal for this logic. -/
def StrongCompactnessCardinal (κ : Cardinal.{0}) : Prop :=
  ∀ (C R : Type) (T : Set (Form C R)),
    (∀ t : Set (Form C R), t ⊆ T → #t < κ → Satisfiable t) → Satisfiable T

theorem main :
    ∀ κ : Cardinal.{0}, StrongCompactnessCardinal κ →
      ∀ (I : Type) (F : Filter I), F.NeBot →
        (∀ S : Set (Set I), #S < κ → (∀ X ∈ S, X ∈ F) → ⋂₀ S ∈ F) →
        ∃ U : Ultrafilter I, (U : Filter I) ≤ F ∧
          ∀ X : ℕ → Set I, (∀ n, X n ∈ U) → (⋂ n, X n) ∈ U := by
  sorry

end OMA.S_mo_285766

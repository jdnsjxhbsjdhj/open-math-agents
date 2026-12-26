import Mathlib

/-!
# Transferring the quantifier exactly-kappa-many to exactly-mu-many

Source: https://mathoverflow.net/questions/312964
Credit: @Kay0k1

The logic used here is relational L_{kappa,kappa}(Q) restricted to countably many variables:
atomic formulas, negation, conjunctions of fewer than kappa formulas, existential quantification
over blocks of variables, and the quantifier Q.  The meaning of Q is a parameter nu of the
satisfaction relation: exactly nu many elements.  `Transfer kappa mu` says that every theory
satisfiable with Q read as exactly kappa stays satisfiable with Q read as exactly mu.

The theorem extracts large cardinal consequences of this property for regular uncountable kappa
and mu different from kappa.
-/

universe u

namespace OMA.S_mo_312964

/-- Formulas with relation symbols `R n` of arity `n` and variables indexed by the naturals. -/
inductive Fm (κ : Cardinal.{u}) (R : ℕ → Type u) : Type (u + 1)
  | eq (x y : ℕ) : Fm κ R
  | rel {n : ℕ} (r : R n) (xs : Fin n → ℕ) : Fm κ R
  | neg (φ : Fm κ R) : Fm κ R
  | conj (ι : Type u) (h : Cardinal.mk ι < κ) (f : ι → Fm κ R) : Fm κ R
  | ex (s : Set ℕ) (φ : Fm κ R) : Fm κ R
  | q (x : ℕ) (φ : Fm κ R) : Fm κ R

/-- Satisfaction, with the quantifier `q` read as: there are exactly `ν` many. -/
def Sat {κ : Cardinal.{u}} {R : ℕ → Type u} (ν : Cardinal.{u}) {M : Type u}
    (I : ∀ n, R n → Set (Fin n → M)) : Fm κ R → (ℕ → M) → Prop
  | .eq x y, v => v x = v y
  | .rel r xs, v => (fun i => v (xs i)) ∈ I _ r
  | .neg φ, v => ¬ Sat ν I φ v
  | .conj _ _ f, v => ∀ i, Sat ν I (f i) v
  | .ex s φ, v => ∃ w : ℕ → M, (∀ y, y ∉ s → w y = v y) ∧ Sat ν I φ w
  | .q x φ, v => Cardinal.mk {a : M // Sat ν I φ (Function.update v x a)} = ν

/-- A theory is satisfiable (with `q` read as exactly `ν`) if it has a nonempty model. -/
def Satisfiable {κ : Cardinal.{u}} {R : ℕ → Type u} (ν : Cardinal.{u}) (T : Set (Fm κ R)) :
    Prop :=
  ∃ M : Type u, Nonempty M ∧ ∃ I : ∀ n, R n → Set (Fin n → M),
    ∀ φ ∈ T, ∀ v : ℕ → M, Sat ν I φ v

/-- Every theory satisfiable for exactly `κ` is satisfiable for exactly `μ`. -/
def Transfer (κ μ : Cardinal.{u}) : Prop :=
  ∀ (R : ℕ → Type u) (T : Set (Fm κ R)), Satisfiable κ T → Satisfiable μ T

theorem main :
    ∀ κ μ : Cardinal.{u}, Cardinal.aleph0 < κ → κ.IsRegular → μ ≠ κ → Transfer κ μ →
      κ < μ ∧ 2 ^ κ < μ ∧
      (∃ U : Ultrafilter κ.ord.ToType,
        (∀ a, {a} ∉ U) ∧
        (∀ (ι : Type u), Cardinal.mk ι < κ → ∀ A : ι → Set κ.ord.ToType,
          (∀ i, A i ∈ U) → (⋂ i, A i) ∈ U) ∧
        (∀ f : κ.ord.ToType → κ.ord.ToType, {a | f a < a} ∈ U → ∃ b, {a | f a = b} ∈ U)) ∧
      (∃ J : Ordinal.{u} → Ordinal.{u},
        StrictMonoOn J (Set.Iic (Order.succ κ).ord) ∧
        (∀ a < κ.ord, J a = a) ∧
        J κ.ord = μ.ord ∧
        J (Order.succ κ).ord = (Order.succ μ).ord) := by
  sorry

end OMA.S_mo_312964

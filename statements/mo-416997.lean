import Mathlib

/-!
# Countable levels of the constructible hierarchy as models

Source: https://mathoverflow.net/questions/416997
Credit: @Kay0k1

For a countable ordinal `γ` let `S` be ZFC without the power set axiom together with an axiom that
allows less than `γ` applications of the power set operation.  The post asks whether there is a
countable `α` such that `L_α` is a model of `S`, if `S` has a countable model.

The theorem reduces the existence of a countable `α` to the existence of any `α`, for all theories, also
with parameters.
* `L a` is the level `a` of the constructible hierarchy, a class of sets, and `Def M` is the family of
  the subsets of `M` definable over `(M, ∈)` with parameters.
* A theory is a set `T` of pairs `(f, e)` of a formula and a list of parameters, and `Models M T` says
  that all of them hold in `(M, ∈)`.

(1) Let `c` be a countable transitive set of parameters, for example the set of all ordinals `≤ γ`, and
    let `c ⊆ L κ`, `κ` any ordinal.  Then there is a countable ordinal `α` with `c ⊆ L α` such that the
    same formulas with parameters from `c` hold in `L α` and in `L κ`.
(2) So a theory with parameters from `c` has a model `L α ⊇ c` with `α` countable iff it has a model
    `L κ ⊇ c` with some ordinal `κ`.

For the theory `S` of the post the right side of (2) is true in ZFC, with no assumption on models of `S`:
in `L` the cardinal `κ = (ℵ_(γ+1))^L` is regular and `L κ` consists of the sets which are hereditarily of
size at most `ℵ_γ` in `L`.  So the answer is positive in ZFC.

Caveat: this last standard fact is cited and not formalized; the theorem contains the step from an
arbitrary `κ` to a countable `α`.
-/

namespace OMA.S_mo_416997

/-- Formulas of set theory with de Bruijn indices: `ex f` binds the variable `0` of `f`. -/
inductive Fm : Type
  | mem (i j : ℕ) : Fm
  | eq (i j : ℕ) : Fm
  | neg (f : Fm) : Fm
  | and (f g : Fm) : Fm
  | ex (f : Fm) : Fm

/-- Truth in the structure `(M, ∈)`; the list `e` gives the values of the variables, and a variable
without a value is read as the empty set. -/
def Fm.Holds (M : Set ZFSet.{0}) : Fm → List ZFSet.{0} → Prop
  | .mem i j, e => e.getD i ∅ ∈ e.getD j ∅
  | .eq i j, e => e.getD i ∅ = e.getD j ∅
  | .neg f, e => ¬ f.Holds M e
  | .and f g, e => f.Holds M e ∧ g.Holds M e
  | .ex f, e => ∃ x ∈ M, f.Holds M (x :: e)

/-- The subset of `M` defined over `(M, ∈)` by `f` with the parameters `e`. -/
def defSet (M : Set ZFSet.{0}) (f : Fm) (e : List ZFSet.{0}) : Set ZFSet.{0} :=
  {x | x ∈ M ∧ f.Holds M (x :: e)}

/-- The definable power set of `M`. -/
def Def (M : Set ZFSet.{0}) : Set ZFSet.{0} :=
  {y | ∃ (f : Fm) (e : List ZFSet.{0}), (∀ p ∈ e, p ∈ M) ∧ ∀ z, z ∈ y ↔ z ∈ defSet M f e}

/-- The constructible hierarchy. -/
def L (a : Ordinal.{0}) : Set ZFSet.{0} :=
  ⋃ b : Set.Iio a, Def (L b.1)
termination_by a
decreasing_by exact b.2

/-- All members of the theory `T` hold in `(M, ∈)`. -/
def Models (M : Set ZFSet.{0}) (T : Set (Fm × List ZFSet.{0})) : Prop :=
  ∀ t ∈ T, t.1.Holds M t.2

theorem main :
    ∀ c : Set ZFSet.{0}, c.Countable → (∀ x ∈ c, ∀ y ∈ x, y ∈ c) →
      (∀ κ : Ordinal.{0}, c ⊆ L κ → ∃ α < Ordinal.omega.{0} 1, c ⊆ L α ∧
        ∀ (f : Fm) (e : List ZFSet.{0}), (∀ p ∈ e, p ∈ c) → (f.Holds (L α) e ↔ f.Holds (L κ) e)) ∧
      (∀ T : Set (Fm × List ZFSet.{0}), (∀ t ∈ T, ∀ p ∈ t.2, p ∈ c) →
        ((∃ α < Ordinal.omega.{0} 1, c ⊆ L α ∧ Models (L α) T) ↔
          ∃ κ : Ordinal.{0}, c ⊆ L κ ∧ Models (L κ) T)) := by
  sorry

end OMA.S_mo_416997

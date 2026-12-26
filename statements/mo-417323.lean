import Mathlib

/-!
# Mahlo-Ramsey cardinals and the M-rank of Ramsey cardinals

Source: https://mathoverflow.net/questions/417323
Credit: @Kay0k1

In a list of large cardinal axioms, the axiom that there is an `α`-Mahlo Ramsey cardinal is placed
above the axioms on the M-rank of Ramsey cardinals. The post asks how to prove that the consistency
of a 1-Mahlo Ramsey cardinal implies the consistency of a Ramsey cardinal `κ` of M-rank `κ⁺`.

The theorem shows that the order is the opposite one for the rank defined below, which is a reflected
form of the M-rank. A Ramsey cardinal of rank `α` is `α`-Mahlo Ramsey. If its rank is at least `α + 1`, then the cardinals of rank `α` below it are stationary. So the
least `α`-Mahlo Ramsey cardinal does not have rank `α + 1`.

The rank is given by ultrafilters on small families of subsets of `κ`. A weak `κ`-model `M` enters
through the family `P` of all subsets of `κ` in `M`. By the theorem of Łoś, the ultrapower of
`M` satisfies that `κ` has rank `β` iff almost all `ξ < κ` have rank `β`.
-/

namespace OMA.S_mo_417323

open Function Cardinal Set

/-- The ordinal `κ` is a Ramsey cardinal: an uncountable cardinal such that every colouring of
the finite subsets of `κ` with two colours has a homogeneous set of size `κ`. -/
def Ramsey (κ : Ordinal.{0}) : Prop :=
  Ordinal.omega0 < κ ∧ κ.card.ord = κ ∧
    ∀ f : Finset Ordinal.{0} → Bool, ∃ H ⊆ Iio κ, #H = lift.{1} κ.card ∧
      ∀ s t : Finset Ordinal.{0}, ↑s ⊆ H → ↑t ⊆ H → s.card = t.card → f s = f t

/-- `C` is a closed unbounded subset of `κ`. -/
def Club (κ : Ordinal.{0}) (C : Set Ordinal.{0}) : Prop :=
  C ⊆ Iio κ ∧ (∀ ξ < κ, ∃ γ ∈ C, ξ < γ) ∧
    ∀ x < κ, x ≠ 0 → (∀ ξ < x, ∃ γ ∈ C, ξ < γ ∧ γ < x) → x ∈ C

/-- The ordinals below `κ` with property `Q` form a stationary subset of `κ`. -/
def Stationary (κ : Ordinal.{0}) (Q : Ordinal.{0} → Prop) : Prop :=
  ∀ C, Club κ C → ∃ ξ ∈ C, Q ξ

/-- `κ` is `α`-Mahlo Ramsey: it is Ramsey, and for each `β < α` the `β`-Mahlo Ramsey cardinals
below `κ` are stationary. -/
def MahloRamsey (α κ : Ordinal.{0}) : Prop :=
  Ramsey κ ∧ ∀ β, β < α → Stationary κ fun ξ => MahloRamsey β ξ
termination_by α

/-- Formulas about ordinals with parameters `A₀, A₁, …` for sets of ordinals. -/
inductive Fm : Type
  | lt (i j : ℕ) : Fm
  | eq (i j : ℕ) : Fm
  | mem (i n : ℕ) : Fm
  | neg (φ : Fm) : Fm
  | and (φ ψ : Fm) : Fm
  | all (i : ℕ) (φ : Fm) : Fm

/-- Truth in the structure `κ` with parameters `A n`. -/
def Sat (κ : Ordinal.{0}) (A : ℕ → Set Ordinal.{0}) : Fm → (ℕ → Ordinal.{0}) → Prop
  | .lt i j, e => e i < e j
  | .eq i j, e => e i = e j
  | .mem i n, e => e i ∈ A n
  | .neg φ, e => ¬ Sat κ A φ e
  | .and φ ψ, e => Sat κ A φ e ∧ Sat κ A ψ e
  | .all i φ, e => ∀ x < κ, Sat κ A φ (update e i x)

/-- `P` is a family of `κ` subsets of `κ`, closed under definability, and `U` is a normal ultrafilter
on `P` which is weakly amenable and countably complete. The subsets of `κ` in a weak `κ`-model `M`,
with an `M`-ultrafilter witnessing that `κ` is Ramsey, have these properties. -/
structure Witness (κ : Ordinal.{0}) (P U : Set (Set Ordinal.{0})) : Prop where
  sub : ∀ X ∈ P, X ⊆ Iio κ
  card : #P = lift.{1} κ.card
  definable : ∀ (φ : Fm) (A : ℕ → Set Ordinal.{0}) (e : ℕ → Ordinal.{0}) (i : ℕ),
    (∀ n, A n ∈ P) → (∀ n, e n < κ) → {x | x < κ ∧ Sat κ A φ (update e i x)} ∈ P
  ultra_sub : U ⊆ P
  ultra : ∀ X ∈ P, X ∈ U ∨ Iio κ \ X ∈ U
  up : ∀ X ∈ U, ∀ Y ∈ P, X ⊆ Y → Y ∈ U
  tail : ∀ γ < κ, {x | γ < x ∧ x < κ} ∈ U
  normal : ∀ (φ : Fm) (A : ℕ → Set Ordinal.{0}) (e : ℕ → Ordinal.{0}) (i j : ℕ), i ≠ j →
    (∀ n, A n ∈ P) → (∀ n, e n < κ) →
    (∀ ξ < κ, {x | x < κ ∧ Sat κ A φ (update (update e i ξ) j x)} ∈ U) →
    {x | x < κ ∧ ∀ ξ < x, Sat κ A φ (update (update e i ξ) j x)} ∈ U
  amenable : ∀ (φ : Fm) (A : ℕ → Set Ordinal.{0}) (e : ℕ → Ordinal.{0}) (i j : ℕ), i ≠ j →
    (∀ n, A n ∈ P) → (∀ n, e n < κ) →
    {ξ | ξ < κ ∧ {x | x < κ ∧ Sat κ A φ (update (update e i ξ) j x)} ∈ U} ∈ P
  complete : ∀ X : ℕ → Set Ordinal.{0}, (∀ n, X n ∈ U) → (⋂ n, X n).Nonempty

/-- `κ` is a Ramsey cardinal of rank at least `α`: for each `β < α` and each `A ⊆ κ` there is a
witness for a family containing `A` for which almost all `ξ < κ` have rank at least `β`. -/
def Rank (α κ : Ordinal.{0}) : Prop :=
  Ramsey κ ∧ ∀ β, β < α → ∀ A ⊆ Iio κ, ∃ P U, Witness κ P U ∧ A ∈ P ∧
    ∃ X ∈ U, ∀ ξ ∈ X, Rank β ξ
termination_by α

theorem main :
    (∀ α κ, Rank α κ → MahloRamsey α κ) ∧
    (∀ α κ, Rank (α + 1) κ → Stationary κ (Rank α) ∧ ∃ ξ < κ, MahloRamsey α ξ) ∧
    ∀ α κ, MahloRamsey α κ → (∀ ξ < κ, ¬ MahloRamsey α ξ) → ¬ Rank (α + 1) κ := by
  sorry

end OMA.S_mo_417323

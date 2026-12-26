import Mathlib

/-!
# The club dichotomy for analytic sets of codes, and what the dichotomy costs in general

Source: https://mathoverflow.net/questions/251126
Credit: @Kay0k1

For a class Gamma of sets of reals, CD(Gamma) says that every set of countable ordinals whose codes
are given by a set in Gamma contains a club or is disjoint from a club. The post asks for which m, n
the absoluteness principle FA(Sigma^1_m) implies CD(Sigma^1_n) over ZFC.

The theorem settles the row n = 1 and gives a general lower bound for CD.
1. If an analytic (boldface Sigma^1_1) set consists of codes of countable ordinals, then the coded
   ordinals are bounded below omega_1. So CD(Sigma^1_1) is a theorem of ZFC, and FA(Sigma^1_m)
   implies CD(Sigma^1_1) for every m for trivial reasons.
2. If the dichotomy holds for a family D of sets of countable ordinals, then every omega_1-sequence of
   reals whose bit sets all belong to D is constant on a club. So D has no such sequence
   without repetitions. This is the reason why CD(Sigma^1_2) fails when omega_1 is
   omega_1 of L[a] for some real a.
3. The dichotomy for the class of all sets of reals is false in ZFC.
-/

namespace OMA.S_mo_251126

open Cardinal Ordinal

/-- The type of countable ordinals. -/
abbrev CO : Type 1 := Set.Iio (ω₁ : Ordinal.{0})

/-- Reals, in the form of binary relations on the natural numbers, with the product topology. -/
abbrev Real2 : Type := ℕ → ℕ → Bool

/-- The relation `x` codes the ordinal `α`: it is a non-strict linear order of its field
`{n | x n n}`, and `g` is an isomorphism of the field with `α`. -/
def Codes (x : Real2) (α : Ordinal.{0}) : Prop :=
  ∃ g : ℕ → Ordinal.{0}, Set.InjOn g {n | x n n = true} ∧ g '' {n | x n n = true} = Set.Iio α ∧
    ∀ m n, x m n = true ↔ x m m = true ∧ x n n = true ∧ g m ≤ g n

/-- The sets of countable ordinals definable from a class `Γ` of sets of reals: some `A` in `Γ`
consists of codes of countable ordinals, and `X` is the set of the ordinals coded in `A`. -/
def DefinableSets (Γ : Set (Set Real2)) : Set (Set CO) :=
  {X | ∃ A ∈ Γ, (∀ x ∈ A, ∃ α : CO, Codes x α) ∧ X = {α : CO | ∃ x ∈ A, Codes x α}}

/-- The club dichotomy for a family of sets of countable ordinals. -/
def Dichotomy (D : Set (Set CO)) : Prop :=
  ∀ X ∈ D, (∃ C, IsClub C ∧ C ⊆ X) ∨ ∃ C, IsClub C ∧ Disjoint C X

/-- `CD(Γ)`. -/
def CD (Γ : Set (Set Real2)) : Prop := Dichotomy (DefinableSets Γ)

theorem main :
    (∀ X ∈ DefinableSets {A | MeasureTheory.AnalyticSet A}, ∃ β : CO, ∀ α ∈ X, α < β) ∧
    CD {A | MeasureTheory.AnalyticSet A} ∧
    (∀ D : Set (Set CO), Dichotomy D → ∀ r : CO → ℕ → Bool, (∀ n, {α | r α n = true} ∈ D) →
      (∃ C, IsClub C ∧ ∀ α ∈ C, ∀ β ∈ C, r α = r β) ∧ ¬ Function.Injective r) ∧
    ¬ CD Set.univ := by
  sorry

end OMA.S_mo_251126

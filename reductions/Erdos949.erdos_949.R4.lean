import FormalConjectures.ErdosProblems.«949»

/-!
# Countable vs. Uncountable Sum-Free Set Split for Erdős Problem 949 (`R4`)

Splits `Erdos949.erdos_949` across cardinality of the sum-free set `S ⊆ ℝ`:
- `H1`: Countable sum-free sets `S.Countable`.
- `H2`: Uncountable sum-free sets `¬ S.Countable`.
-/

namespace OMA.R_Erdos949_erdos_949_R4

open scoped Pointwise Cardinal

/-- Countable sum-free sets `S ⊆ ℝ` in Erdős Problem 949. -/
def H1 : Prop :=
  ∀ S : Set ℝ, S.Countable → (∀ a ∈ S, ∀ b ∈ S, a + b ∉ S) →
    ∃ A ⊆ Sᶜ, #A = 𝔠 ∧ A + A ⊆ Sᶜ

/-- Uncountable sum-free sets `S ⊆ ℝ` in Erdős Problem 949. -/
def H2 : Prop :=
  ∀ S : Set ℝ, ¬ S.Countable → (∀ a ∈ S, ∀ b ∈ S, a + b ∉ S) →
    ∃ A ⊆ Sᶜ, #A = 𝔠 ∧ A + A ⊆ Sᶜ

theorem main : H1 → H2 → type_of% @Erdos949.erdos_949 := by
  intro h1 h2 S hsf
  by_cases hc : S.Countable
  · exact h1 S hc hsf
  · exact h2 S hc hsf

end OMA.R_Erdos949_erdos_949_R4

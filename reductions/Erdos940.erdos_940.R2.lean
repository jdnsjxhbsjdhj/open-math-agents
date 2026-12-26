import FormalConjectures.ErdosProblems.«940»

/-!
# Base-Exponent (`r = 3`) vs. Higher-Exponent (`4 ≤ r`) Split for Erdős Problem 940 (`R2`)

Splits `Erdos940.erdos_940` (`∀ r ≥ 3`) into:
- `H1`: Sums of at most `3` cubefull (`3`-powerful) numbers (`r = 3`).
- `H2`: Higher exponents `4 ≤ r`.
-/

namespace OMA.R_Erdos940_erdos_940_R2

/-- Base case `r = 3` (sums of at most `3` cubefull numbers) of Erdős Problem 940. -/
def H1 : Prop :=
  {n : ℕ | ∃ (S : Multiset ℕ), S.card ≤ 3 ∧ (∀ s ∈ S, (3 : ℕ).Full s) ∧ n = S.sum}.HasDensity 0

/-- Higher-exponent regime (`4 ≤ r`) of Erdős Problem 940. -/
def H2 : Prop :=
  ∀ r ≥ 4,
    {n : ℕ | ∃ (S : Multiset ℕ), S.card ≤ r ∧ (∀ s ∈ S, r.Full s) ∧ n = S.sum}.HasDensity 0

theorem main : H1 → H2 → type_of% @Erdos940.erdos_940 := by
  intro h1 h2 r hr
  by_cases hr3 : r = 3
  · subst hr3; exact h1
  · exact h2 r (by omega)

end OMA.R_Erdos940_erdos_940_R2

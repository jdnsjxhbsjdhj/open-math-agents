import FormalConjectures.ErdosProblems.«939»

/-!
# Open Low-Exponent (`r ∈ {4, 5}`) vs. Solved (`6 ≤ r`) Split for Erdős Problem 939 (`R2`)

Splits `Erdos939.erdos_939` (`∀ r ≥ 4, (Erdos939Sums r).Nonempty`) at `r = 6`:
- `H1`: Open cases `r = 4` and `r = 5`.
- `H2`: Solved regime `6 ≤ r` (where infinitely many sums exist).
-/

namespace OMA.R_Erdos939_erdos_939_R2

open Erdos939

/-- Open small-exponent cases `r = 4` and `r = 5` of Erdős Problem 939. -/
def H1 : Prop :=
  (Erdos939Sums 4).Nonempty ∧ (Erdos939Sums 5).Nonempty

/-- Solved higher-exponent regime `6 ≤ r` of Erdős Problem 939. -/
def H2 : Prop :=
  ∀ r ≥ 6, (Erdos939Sums r).Nonempty

theorem main : H1 → H2 → type_of% @Erdos939.erdos_939 := by
  rintro ⟨h4, h5⟩ h2 r hr
  by_cases hr4 : r = 4
  · subst hr4; exact h4
  · by_cases hr5 : r = 5
    · subst hr5; exact h5
    · exact h2 r (by omega)

end OMA.R_Erdos939_erdos_939_R2

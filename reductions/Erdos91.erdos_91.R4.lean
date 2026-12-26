import FormalConjectures.ErdosProblems.«91»

/-!
# Even/Odd Cardinality Parity Split for Erdős Problem 91 (`R4`)

Splits `Erdos91.erdos_91` (`∀ᶠ n in atTop, ¬ UniqueMinimizer n`) into:
- `H1`: Eventually all even `n = 2 * k` fail to have a unique minimizer.
- `H2`: Eventually all odd `n = 2 * k + 1` fail to have a unique minimizer.
-/

namespace OMA.R_Erdos91_erdos_91_R4

open Filter Erdos91

/-- Even-cardinality regime (`n = 2 * k`) of Erdős Problem 91. -/
def H1 : Prop :=
  ∀ᶠ k : ℕ in atTop, ¬ UniqueMinimizer (2 * k)

/-- Odd-cardinality regime (`n = 2 * k + 1`) of Erdős Problem 91. -/
def H2 : Prop :=
  ∀ᶠ k : ℕ in atTop, ¬ UniqueMinimizer (2 * k + 1)

theorem main : H1 → H2 → type_of% @Erdos91.erdos_91 := by
  intro h1 h2
  rcases Filter.eventually_atTop.mp h1 with ⟨K₁, hK₁⟩
  rcases Filter.eventually_atTop.mp h2 with ⟨K₂, hK₂⟩
  rw [Filter.eventually_atTop]
  refine ⟨2 * max K₁ K₂, fun n hn => ?_⟩
  by_cases hev : n % 2 = 0
  · have hnk : 2 * (n / 2) = n := by omega
    have hk : K₁ ≤ n / 2 := by omega
    simpa [hnk] using hK₁ (n / 2) hk
  · have hnk : 2 * (n / 2) + 1 = n := by omega
    have hk : K₂ ≤ n / 2 := by omega
    simpa [hnk] using hK₂ (n / 2) hk

end OMA.R_Erdos91_erdos_91_R4

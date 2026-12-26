import FormalConjectures.ErdosProblems.«975»

/-!
# Linear (`deg = 1`) vs. Nonlinear (`2 ≤ deg`) Polynomial Split for Erdős Problem 975 (`R2`)

Splits `Erdos975.erdos_975` across the degree of the irreducible polynomial `f : ℤ[X]`:
- `H1`: Linear irreducible polynomials (`f.natDegree = 1`).
- `H2`: Nonlinear irreducible polynomials (`2 ≤ f.natDegree`).
-/

namespace OMA.R_Erdos975_erdos_975_R2

open Filter Real Polynomial Topology Erdos975

/-- Linear irreducible polynomials (`f.natDegree = 1`) in Erdős Problem 975. -/
def H1 : Prop :=
  ∀ f : ℤ[X], f.natDegree = 1 → Irreducible f → (∀ᶠ n in atTop, 1 ≤ f.eval n) →
    ∃ c > (0 : ℝ), Tendsto (fun x ↦ Erdos975Sum f x / (x * log x)) atTop (𝓝 c)

/-- Nonlinear irreducible polynomials (`2 ≤ f.natDegree`) in Erdős Problem 975. -/
def H2 : Prop :=
  ∀ f : ℤ[X], 2 ≤ f.natDegree → Irreducible f → (∀ᶠ n in atTop, 1 ≤ f.eval n) →
    ∃ c > (0 : ℝ), Tendsto (fun x ↦ Erdos975Sum f x / (x * log x)) atTop (𝓝 c)

theorem main : H1 → H2 → type_of% @Erdos975.erdos_975 := by
  intro h1 h2 f hdeg hirr hpos
  by_cases h1deg : f.natDegree = 1
  · exact h1 f h1deg hirr hpos
  · exact h2 f (by omega) hirr hpos

end OMA.R_Erdos975_erdos_975_R2

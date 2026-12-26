import Mathlib

namespace OMA.S_mo_497600

/- Residue criterion for the cohomology differential in a Laurent representative model. If total residue detects the zero class in degree one of differentials, all termwise derivatives vanish there. In characteristic p the missing coefficients extend to every exponent pk minus one. No duality or moduli smoothness proof. -/
def derivCoeff {K : Type} (f : ℤ → K) [Field K] (n : ℤ) : K :=
  ((n + 1 : ℤ) : K) * f (n + 1)

theorem main :
    ∀ (K H : Type) [Field K] [AddCommGroup H] (p : ℕ) [CharP K p]
      (I : Type) [Fintype I] (cl : (I → ℤ → K) → H),
      (∀ w, cl w = 0 ↔ ∑ i, w i (-1) = 0) →
      (∀ f : I → ℤ → K, cl (fun i => derivCoeff (f i)) = 0) ∧
      (∀ n : ℤ, (∀ f : ℤ → K, derivCoeff f n = 0) ↔ (p : ℤ) ∣ n + 1) := by
  sorry

end OMA.S_mo_497600

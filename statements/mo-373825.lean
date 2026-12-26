import Mathlib

namespace OMA.S_mo_373825


/-- Numerical support and cosupport argument for restriction shifted by minus the base dimension d. On each of finitely many strata assume the expected dimension drop and the stratum stalk and stratum costalk comparison outside finitely many closed points of a curve. Infinitely many points satisfy both perversity bounds. Generic comparison and higher dimensional bases remain open here. -/
theorem main : ∀ (P S : Type) [Infinite P] [Fintype S]
    (d : ℤ) (dim : S → ℤ) (fdim : P → S → ℤ)
    (st co : S → ℤ → Prop) (fs fc : P → S → ℤ → Prop)
    (bad : S → Set P), (∀ s, (bad s).Finite) →
    (∀ s i, st s i → i ≤ -dim s) →
    (∀ s i, co s i → -dim s ≤ i) →
    (∀ p s, p ∉ bad s → fdim p s = dim s - d ∧
      (∀ i, fs p s i → st s (i-d)) ∧ (∀ i, fc p s i → co s (i-d))) →
    {p : P | ∀ s i, (fs p s i → i ≤ -fdim p s) ∧
      (fc p s i → -fdim p s ≤ i)}.Infinite := by sorry

end OMA.S_mo_373825

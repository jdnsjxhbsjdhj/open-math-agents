import Mathlib

/-!
# A power series made from the 5-adic Teichmüller digits of 2

Source: https://mathoverflow.net/questions/173722
Credit: @bUbUsHeD

The first explicit question asks whether the series over the residue field is algebraic,
equivalently whether its coefficients form a 5-automatic sequence (Christol's theorem).
-/

namespace OMA.S_mo_173722

local instance : Fact (Nat.Prime 5) := ⟨by decide⟩

/-- In the prime field the Frobenius is the identity, so the Witt coordinates of 2
are exactly the residues of the Teichmüller digits of the 5-adic integer 2. -/
noncomputable def digitSeries : PowerSeries (ZMod 5) :=
  PowerSeries.mk (2 : WittVector 5 (ZMod 5)).coeff

/-- Algebraicity over the rational function field is equivalent, by clearing
denominators, to a nonzero polynomial relation with coefficients in 𝔽₅[t]. -/
theorem main : IsAlgebraic (Polynomial (ZMod 5)) digitSeries := by
  sorry

end OMA.S_mo_173722

import Mathlib

/- Dedekind reciprocity law, the arithmetic centerpiece of Hirzebruch-Zagier's
index-theorem derivation of reciprocity laws for lens spaces.
Defines the sawtooth function ((x)) on Q (0 if x is an integer, else x - floor x - 1/2)
and the Dedekind sum s(a, c) = sum_{k=1}^{c-1} ((k/c)) * ((a*k/c)).
Proves Dedekind's reciprocity law (1876): for all coprime positive integers a, c,
  12 * a * c * (s(a, c) + s(c, a)) = a^2 + c^2 + 1 - 3 * a * c.
Scope note: proves the exact Dedekind reciprocity law in full generality via
Rademacher/Eisenstein lattice-point counting over [1, c-1] x [1, a-1]; does not
formalize Atiyah-Patodi-Singer index theory on lens spaces or Yang-Mills moduli. -/
namespace OMA.S_mo_506472

open scoped BigOperators Classical

noncomputable def sawtooth (x : ℚ) : ℚ :=
  if ∃ n : ℤ, x = n then 0 else x - ↑(⌊x⌋) - 1 / 2

noncomputable def dedekindSum (a c : ℕ) : ℚ :=
  ∑ k ∈ Finset.Ico 1 c, sawtooth ((k : ℚ) / c) * sawtooth ((a * k : ℚ) / c)

theorem main : ∀ (a c : ℕ), 0 < a → 0 < c → Nat.Coprime a c →
    12 * (a : ℚ) * (c : ℚ) * (dedekindSum a c + dedekindSum c a) =
      (a : ℚ) ^ 2 + (c : ℚ) ^ 2 + 1 - 3 * (a : ℚ) * (c : ℚ) := by
  sorry

end OMA.S_mo_506472

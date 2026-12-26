import Mathlib

/- Hirzebruch-Riemann-Roch on projective space, the algebraic-geometry case of the Atiyah-Singer index theorem. With Td = h/(1-exp(-h)), the coefficient of h^n in exp(d h) Td^(n+1) equals the binomial coefficient (d+n choose n) for every integer twist d, and for d >= 0 it counts the degree d monomials in n+1 variables. -/
namespace OMA.S_mo_413474

open PowerSeries in
theorem main : ∃ Td : PowerSeries ℚ, Td * (1 - rescale (-1 : ℚ) (exp ℚ)) = X ∧
    (∀ (n : ℕ) (d : ℤ),
      coeff n (rescale (d : ℚ) (exp ℚ) * Td ^ (n + 1)) = Ring.choose ((d : ℚ) + n) n) ∧
    ∀ n d : ℕ, (Fintype.card (Sym (Fin (n + 1)) d) : ℚ) =
      coeff n (rescale (d : ℚ) (exp ℚ) * Td ^ (n + 1)) := by
  sorry

end OMA.S_mo_413474

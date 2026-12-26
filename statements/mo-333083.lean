import Mathlib

/-!
MathOverflow 333083: Fields such that there is a single surface into which every
smooth proper curve embeds.

Over C (and more generally over any algebraically closed field of char 0), no
single smooth projective surface S receives a closed immersion from every smooth
proper curve C. Two elementary intersection-theoretic obstructions illustrate
this:
  1. On P^2, smooth curves of degree d have genus g(d) = (d - 1)(d - 2)/2.
     No integer d gives g(d) = 2 (genus gap), and for every d >= 5 the moduli
     dimension deficit is (3 g(d) - 3) - (dim |O(d)| - 8) = (d - 2)(d - 4) > 0.
  2. On any smooth projective surface S with invariants chi = chi(O_S),
     c = C^2 >= 0, k = K_S . C, and genus g obeying:
       adjunction:    2 g - 2 = c + k
       Riemann-Roch:  2 chi_C = 2 chi + c - k
       Hodge bound:   k^2 <= A * c   (for a constant A >= 0 depending on S),
     we have the exact identity
       2 * ((3 g - 3) - (chi_C - 1)) = 2 c + 4 k + 2 - 2 chi,
     and whenever c > 4 A + 2 chi - 2, the moduli dimension 3 g - 3 strictly
     exceeds the linear system estimate chi_C - 1.

Scope note: formalizes the exact P^2 genus/moduli gap and the general
adjunction + Riemann-Roch + Hodge-index dimension deficit inequality for a
single smooth projective surface S, rather than the full Hilbert scheme
dimension bound over arbitrary fields.
-/

namespace OMA.S_mo_333083

/-- The exact P^2 genus/moduli gaps and the general surface moduli-dimension
deficit from adjunction, Riemann-Roch, and a Hodge-index bound. -/
theorem main :
    (∀ d : ℤ, (d - 1) * (d - 2) ≠ 4) ∧
    (∀ d : ℤ, 5 ≤ d →
      let twoG := (d - 1) * (d - 2)
      let twoMod := 3 * twoG - 6
      let twoSys := d * (d + 3) - 16
      twoMod - twoSys = 2 * (d - 2) * (d - 4) ∧ 0 < twoMod - twoSys) ∧
    (∀ (χ A c k g χC : ℤ),
      0 ≤ A → 0 ≤ c →
      2 * g - 2 = c + k →
      2 * χC = 2 * χ + c - k →
      k ^ 2 ≤ A * c →
      2 * ((3 * g - 3) - (χC - 1)) = 2 * c + 4 * k + 2 - 2 * χ ∧
      (4 * A + 2 * χ - 2 < c → χC - 1 < 3 * g - 3)) := by
  sorry

end OMA.S_mo_333083

import Mathlib

/-!
# How the genus one invariants of the quintic are read off from the B-model

Source: https://mathoverflow.net/questions/66132
Credit: @Kay0k1

The post asks how Bershadsky, Cecotti, Ooguri and Vafa obtain the genus one numbers of the quintic
threefold (their Table 1), and what the B-model object is.  The object is the torsion type quantity
F_1 = (1/2) sum over p, q of (-1)^(p+q) p q log det' Delta_(p,q) on the mirror family.  Its holomorphic
anomaly equation, together with the behaviour at the singular fibres, leads to the holomorphic limit
  F_1 = (25/12) g + log ( I0^(-31/3) (1 - 5^5 x)^(-1/12) (1 + theta g)^(-1/2) ),   theta = x d/dx,
in terms of the periods I0 and I0 log x + I1 of the mirror quintic, g = I1/I0; this formula is a theorem
of Zinger for the Gromov-Witten potential.  This file carries out the remaining, purely mathematical
step.

The mirror map is Q = x exp g.  Expanding the Yukawa coupling and F_1 in powers of Q and removing the
multiple cover contributions defines numbers n0 d and n1 d (elliptic instantons, in the convention of
BCOV, where an elliptic curve of degree d contributes - log of prod (1 - Q^(d k))).  It is proved that
the recipe determines n0 and n1 uniquely, and that in degrees 1, ..., 6 it gives exactly the entries
  n0 = 2875, 609250, 317206375, 242467530000, 229305888887625, 248249742118022000,
  n1 = 0, 0, 609250, 3721431625, 12129909700200, 31147299732677250.
-/

namespace OMA.S_mo_66132

open PowerSeries

/-- The holomorphic period of the mirror quintic. -/
noncomputable def I0 : ℚ⟦X⟧ := mk fun d => ((5 * d).factorial : ℚ) / (d.factorial : ℚ) ^ 5

/-- The regular part of the logarithmic period I0 log x + I1. -/
noncomputable def I1 : ℚ⟦X⟧ := mk fun d =>
  ((5 * d).factorial : ℚ) / (d.factorial : ℚ) ^ 5 * (5 * (harmonic (5 * d) - harmonic d))

/-- The derivation x d/dx. -/
noncomputable def theta (f : ℚ⟦X⟧) : ℚ⟦X⟧ := mk fun m => (m : ℚ) * coeff m f

/-- The composite a_0 + a_1 q + a_2 q^2 + ... for a series q without constant term: the powers q^r with
r > m do not contribute to the coefficient of x^m. -/
noncomputable def compose (a : ℕ → ℚ) (q : ℚ⟦X⟧) : ℚ⟦X⟧ :=
  mk fun m => ∑ r ∈ Finset.range (m + 1), a r * coeff m (q ^ r)

/-- The quotient of periods. -/
noncomputable def g : ℚ⟦X⟧ := I1 * I0⁻¹

/-- The mirror map x exp g. -/
noncomputable def Q : ℚ⟦X⟧ := X * compose (fun r => 1 / (r.factorial : ℚ)) g

/-- The discriminant 1 - 5^5 x. -/
noncomputable def disc : ℚ⟦X⟧ := 1 - C (3125 : ℚ) * X

/-- The logarithmic derivative of the flat coordinate log x + g. -/
noncomputable def jac : ℚ⟦X⟧ := 1 + theta g

/-- The normalized Yukawa coupling. -/
noncomputable def yukawa : ℚ⟦X⟧ := C (5 : ℚ) * (I0 ^ 2 * disc * jac ^ 3)⁻¹

/-- The derivative x d/dx of the holomorphic limit of F_1. -/
noncomputable def thetaF1 : ℚ⟦X⟧ :=
  C (25 / 12 : ℚ) * theta g - C (31 / 3 : ℚ) * (theta I0 * I0⁻¹)
    - C (1 / 12 : ℚ) * (theta disc * disc⁻¹) - C (1 / 2 : ℚ) * (theta jac * jac⁻¹)

/-- Coefficients of 5 + sum over d of n0 d * d^3 * Q^d / (1 - Q^d). -/
def coeff0 (n0 : ℕ → ℚ) (m : ℕ) : ℚ :=
  if m = 0 then 5 else ∑ d ∈ m.divisors, n0 d * (d : ℚ) ^ 3

/-- The genus one Gromov-Witten invariants: coefficients of the sum over d of
- n1 d * log (prod over k of (1 - Q^(d k))) - (1/12) * n0 d * log (1 - Q^d). -/
def coeff1 (n0 n1 : ℕ → ℚ) (m : ℕ) : ℚ :=
  ∑ d ∈ m.divisors, (n1 d * ((∑ e ∈ (m / d).divisors, (e : ℚ)) / ((m / d : ℕ) : ℚ))
    + n0 d / 12 / ((m / d : ℕ) : ℚ))

/-- The recipe: the Yukawa coupling determines n0, and then F_1 determines n1. -/
def Recipe (n0 n1 : ℕ → ℚ) : Prop :=
  n0 0 = 0 ∧ n1 0 = 0 ∧ compose (coeff0 n0) Q = yukawa ∧ theta (compose (coeff1 n0 n1) Q) = thetaF1

theorem main :
    (∃! n : (ℕ → ℚ) × (ℕ → ℚ), Recipe n.1 n.2) ∧
    ∀ n0 n1 : ℕ → ℚ, Recipe n0 n1 →
      (n0 1 = 2875 ∧ n0 2 = 609250 ∧ n0 3 = 317206375 ∧ n0 4 = 242467530000 ∧
        n0 5 = 229305888887625 ∧ n0 6 = 248249742118022000) ∧
      (n1 1 = 0 ∧ n1 2 = 0 ∧ n1 3 = 609250 ∧ n1 4 = 3721431625 ∧ n1 5 = 12129909700200 ∧
        n1 6 = 31147299732677250) ∧
      coeff1 n0 n1 1 = 2875 / 12 := by
  sorry

end OMA.S_mo_66132

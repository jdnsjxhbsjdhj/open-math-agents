import Mathlib

/-!
# The genus `g` amplitudes of the B-model and the Yukawa coupling

Source: https://mathoverflow.net/questions/322267
Credit: @Kay0k1

The post asks which quantity on the complex side of mirror symmetry plays, for Gromov-Witten invariants
of genus `g`, the role that the Yukawa coupling plays in genus zero.  The answer of Bershadsky, Cecotti,
Ooguri and Vafa is the topological string amplitude `F_g`.  It is not holomorphic, and its failure to be
holomorphic is governed by the holomorphic anomaly equations.

The theorem treats these equations for one modulus in the local case (no contribution of the
Kähler potential), in the polynomial form of Yamaguchi-Yau and Alim-Länge.
* `A` is a ring of holomorphic functions of the modulus `z`, with the derivation `θ`.
* `C` is the Yukawa coupling, and `s, h` are the holomorphic functions in the special geometry relations.
* The propagator is the variable `X` of `A[X]`.  It carries all of the antiholomorphic dependence.
  The Christoffel symbol is `Γ = s - C X`, and `θ X = C X² - 2 s X + h`.
* `der` is the derivation of `A[X]` with these properties, and `cov φ = θ φ + (C X - s) φ` is the
  covariant derivative of a one-form.
* `dF F f₁ g` is the derivative of the amplitude of genus `g`; in genus one it is `C X / 2 + f₁`.
* `Anomaly`: for `g ≥ 2`, `∂F_g / ∂X = 1/2 (D D F_{g-1} + ∑_{0 < r < g} D F_r D F_{g-r})`.

(1) For every choice of holomorphic functions `f_g` (the holomorphic ambiguities) there is exactly one
    solution with `F_g = f_g` at `X = 0`.  So `F_g` is fixed by the Yukawa coupling, the special geometry
    and one holomorphic function in each genus.
(2) `F_g` is a polynomial in the propagator of degree at most `3 g - 3`.
(3) Its coefficient of `X^(3 g - 3)` is `a_g C^(2 g - 2)`, whatever the ambiguities are.  Here
    `(3 g - 3) a_g = b_g`, and `b_g` are the universal positive rational numbers with `b_1 = 1/2` and
    `2 b_g = (3 g - 4) b_{g-1} + ∑_{0 < r < g} b_r b_{g-r}`.
(4) In genus two `a_2 = 5/24`.

Caveats: the derivation of the anomaly equations from the B-model, and the mirror theorem that relates
`F_g` in the holomorphic limit to Gromov-Witten invariants, are cited and not formalized.  Several moduli
and the terms with the Kähler potential for compact threefolds are not treated.  The theorem does not
determine the ambiguities `f_g`; this needs boundary conditions such as the gap condition at the conifold.
-/

namespace OMA.S_mo_322267

open Polynomial

variable {A : Type} [CommRing A] [Algebra ℚ A]

/-- The derivation `θ` on polynomials in the propagator `X`, with `θ X = C X² - 2 s X + h`. -/
noncomputable def der (θ : Derivation ℚ A A) (c s h : A) (p : A[X]) : A[X] :=
  (p.sum fun n a => monomial n (θ a)) +
    derivative p * (Polynomial.C c * X ^ 2 - 2 * Polynomial.C s * X + Polynomial.C h)

/-- The covariant derivative of a one-form. -/
noncomputable def cov (θ : Derivation ℚ A A) (c s h : A) (p : A[X]) : A[X] :=
  der θ c s h p + (Polynomial.C c * X - Polynomial.C s) * p

/-- The derivative of the amplitude of genus `g`.  In genus one it is `C X / 2 + f₁`. -/
noncomputable def dF (θ : Derivation ℚ A A) (c s h f₁ : A) (F : ℕ → A[X]) (g : ℕ) : A[X] :=
  if g = 1 then Polynomial.C (algebraMap ℚ A (1 / 2) * c) * X + Polynomial.C f₁
  else der θ c s h (F g)

/-- The holomorphic anomaly equations for all genera `g ≥ 2`. -/
def Anomaly (θ : Derivation ℚ A A) (c s h f₁ : A) (F : ℕ → A[X]) : Prop :=
  ∀ g, 2 ≤ g → 2 * derivative (F g) =
    cov θ c s h (dF θ c s h f₁ F (g - 1)) +
      ∑ r ∈ Finset.Ioo 0 g, dF θ c s h f₁ F r * dF θ c s h f₁ F (g - r)

theorem main :
    ∃ b : ℕ → ℚ, b 1 = 1 / 2 ∧ (∀ g, 1 ≤ g → 0 < b g) ∧
      (∀ g, 2 ≤ g → 2 * b g = (3 * g - 4) * b (g - 1) + ∑ r ∈ Finset.Ioo 0 g, b r * b (g - r)) ∧
      ∀ (A : Type) [CommRing A] [Algebra ℚ A] (θ : Derivation ℚ A A) (c s h f₁ : A),
        -- (1)
        (∀ f : ℕ → A, ∃ F : ℕ → A[X], (Anomaly θ c s h f₁ F ∧ ∀ g, 2 ≤ g → (F g).eval 0 = f g) ∧
          ∀ F' : ℕ → A[X], (Anomaly θ c s h f₁ F' ∧ ∀ g, 2 ≤ g → (F' g).eval 0 = f g) →
            ∀ g, 2 ≤ g → F' g = F g) ∧
        ∀ F : ℕ → A[X], Anomaly θ c s h f₁ F →
          -- (2)
          (∀ g, 2 ≤ g → (F g).natDegree ≤ 3 * g - 3) ∧
          -- (3)
          (∀ g, 2 ≤ g → (F g).coeff (3 * g - 3) =
            algebraMap ℚ A (b g / (3 * g - 3)) * c ^ (2 * g - 2)) ∧
          -- (4)
          (F 2).coeff 3 = algebraMap ℚ A (5 / 24) * c ^ 2 := by
  sorry

end OMA.S_mo_322267

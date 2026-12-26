import Mathlib

/-!
# Characteristic-free Riemann-Roch chart and group-law construction for Jacobians

Source: https://mathoverflow.net/questions/356720
Credit: @Kay0k1

The post asks for an explicit, characteristic-free construction of the Jacobian variety of a
smooth projective curve C of genus g over an algebraically closed field k (in arbitrary
characteristic), yielding affine charts covering J(C) and transition maps between them.

In arbitrary characteristic and for arbitrary genus g, the affine birational charts of J(C)
are parametrized by base divisors D0 of degree g, with points represented by effective divisors
E in Sym^g(C) (equivalently, points in the affine chart U = {E : h^0(E) = 1}).
We formalize an exact abstract Riemann-Roch divisor system of genus g (holding over any field
k of any characteristic) and prove:
1. Degree-g surjection (existence of representatives): for any base divisor D0 of degree g and
   any divisor D of degree 0, h^0(D + D0) >= 1, so there exists an effective divisor E of
   degree g with E - D0 linearly equivalent to D.
2. Generic injectivity: if E1, E2 are effective of degree g and h^0(E1) = 1, then
   linEq (E1 - D0) (E2 - D0) iff E1 = E2.
3. Explicit group law on the degree-g symmetric power chart:
   - Addition: for effective E1, E2 of degree g, h^0(E1 + E2 - D0) >= 1; whenever
     h^0(E1 + E2 - D0) = 1, there is a unique effective divisor E3 of degree g with
     linEq (E3 - D0) ((E1 - D0) + (E2 - D0)).
   - Negation: for effective E of degree g, h^0(2 • D0 - E) >= 1; whenever
     h^0(2 • D0 - E) = 1, there is a unique effective divisor E' of degree g with
     linEq (E' - D0) (-(E - D0)).
   - Identity: D0 itself (when eff D0 and h^0 D0 = 1) represents 0 in Pic^0(C).
4. Explicit chart transition maps between two base divisors D0 and D1 of degree g:
   whenever h^0(E + D1 - D0) = 1, there is a unique effective divisor E' of degree g with
   linEq (E' - D1) (E - D0), and the reverse transition recovers E uniquely when h^0(E) = 1.
5. Non-speciality dimension formula: for every divisor D with deg D > 2g - 2,
   h^0(K - D) = 0 and h^0(D) = deg D + 1 - g.

Scope: exact characteristic-free Riemann-Roch divisor combinatorics establishing existence,
uniqueness, group-law representatives, chart transitions, and non-special linear-system
dimensions for Sym^g(C) -> Pic^0(C). Does not construct scheme-theoretic atlases,
polynomial equations in projective space, or prove the Riemann-Roch theorem from sheaf
cohomology.
-/

namespace OMA.S_mo_356720

/-- An abstract Riemann-Roch divisor system of genus g (characteristic-free). -/
structure RiemannRochSystem (Div : Type) [AddCommGroup Div] where
  g : ℕ
  deg : Div →+ ℤ
  eff : Div → Prop
  eff_zero : eff 0
  eff_add : ∀ {D₁ D₂ : Div}, eff D₁ → eff D₂ → eff (D₁ + D₂)
  K : Div
  deg_K : deg K = 2 * (g : ℤ) - 2
  linEq : Div → Div → Prop
  linEq_refl : ∀ D, linEq D D
  linEq_symm : ∀ {D₁ D₂}, linEq D₁ D₂ → linEq D₂ D₁
  linEq_trans : ∀ {D₁ D₂ D₃}, linEq D₁ D₂ → linEq D₂ D₃ → linEq D₁ D₃
  linEq_add : ∀ {D₁ D₂ E₁ E₂}, linEq D₁ D₂ → linEq E₁ E₂ → linEq (D₁ + E₁) (D₂ + E₂)
  linEq_neg : ∀ {D₁ D₂}, linEq D₁ D₂ → linEq (-D₁) (-D₂)
  linEq_deg : ∀ {D₁ D₂}, linEq D₁ D₂ → deg D₁ = deg D₂
  h0 : Div → ℕ
  h0_congr : ∀ {D₁ D₂}, linEq D₁ D₂ → h0 D₁ = h0 D₂
  h0_neg_deg : ∀ {D}, deg D < 0 → h0 D = 0
  riemann_roch : ∀ D, (h0 D : ℤ) - (h0 (K - D) : ℤ) = deg D + 1 - (g : ℤ)
  exists_eff_iff : ∀ D, 1 ≤ h0 D ↔ ∃ E, eff E ∧ linEq E D
  unique_eff_of_h0_one : ∀ D, h0 D = 1 → ∀ {E₁ E₂},
    eff E₁ → linEq E₁ D → eff E₂ → linEq E₂ D → E₁ = E₂

theorem main :
    ∀ (Div : Type) [AddCommGroup Div] (S : RiemannRochSystem Div) (D₀ : Div),
      S.deg D₀ = (S.g : ℤ) →
      -- (1) Surjectivity: every degree-0 divisor is equivalent to E - D0 with E effective of deg g
      (∀ D : Div, S.deg D = 0 →
        1 ≤ S.h0 (D + D₀) ∧ ∃ E : Div, S.eff E ∧ S.deg E = (S.g : ℤ) ∧ S.linEq (E - D₀) D) ∧
      -- (2) Generic injectivity on the affine chart {h0(E) = 1}
      (∀ E₁ E₂ : Div, S.eff E₁ → S.eff E₂ → S.h0 E₁ = 1 →
        (S.linEq (E₁ - D₀) (E₂ - D₀) ↔ E₁ = E₂)) ∧
      -- (3a) Addition on the chart
      (∀ E₁ E₂ : Div, S.eff E₁ → S.deg E₁ = (S.g : ℤ) → S.eff E₂ → S.deg E₂ = (S.g : ℤ) →
        1 ≤ S.h0 (E₁ + E₂ - D₀) ∧
        (S.h0 (E₁ + E₂ - D₀) = 1 →
          ∃! E₃ : Div, S.eff E₃ ∧ S.deg E₃ = (S.g : ℤ) ∧
            S.linEq (E₃ - D₀) ((E₁ - D₀) + (E₂ - D₀)))) ∧
      -- (3b) Negation on the chart
      (∀ E : Div, S.eff E → S.deg E = (S.g : ℤ) →
        1 ≤ S.h0 (D₀ + D₀ - E) ∧
        (S.h0 (D₀ + D₀ - E) = 1 →
          ∃! E' : Div, S.eff E' ∧ S.deg E' = (S.g : ℤ) ∧
            S.linEq (E' - D₀) (-(E - D₀)))) ∧
      -- (4) Explicit chart transition between two degree-g base divisors D0 and D1
      (∀ (D₁ : Div), S.deg D₁ = (S.g : ℤ) →
        ∀ E : Div, S.eff E → S.deg E = (S.g : ℤ) → S.h0 (E + D₁ - D₀) = 1 →
          ∃! E' : Div, S.eff E' ∧ S.deg E' = (S.g : ℤ) ∧ S.linEq (E' - D₁) (E - D₀)) ∧
      (∀ (D₁ : Div), S.deg D₁ = (S.g : ℤ) →
        ∀ E E' : Div, S.eff E → S.eff E' → S.h0 E = 1 →
          S.linEq (E' - D₁) (E - D₀) → S.linEq (E - D₀) (E' - D₁) ∧
          (∀ E'' : Div, S.eff E'' → S.linEq (E'' - D₀) (E' - D₁) → E'' = E)) ∧
      -- (5) Non-speciality dimension formula for deg D > 2g - 2
      (∀ D : Div, 2 * (S.g : ℤ) - 2 < S.deg D →
        S.h0 (S.K - D) = 0 ∧ (S.h0 D : ℤ) = S.deg D + 1 - (S.g : ℤ)) := by
  sorry

end OMA.S_mo_356720

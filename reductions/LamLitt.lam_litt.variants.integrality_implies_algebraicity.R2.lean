import FormalConjectures.LittProblems.«1»

-- Credit: @bigdegenenergy
namespace OMA.R_LamLitt_lam_litt_variants_integrality_implies_algebraicity_R2

open PowerSeries LamLitt

/-- The positive rational Euler-exponent family, with no integrality assumption. -/
def H1 : Prop :=
  ∀ (f : PowerSeries ℚ) (a b : ℕ), 0 < a → 0 < b →
    (b : PowerSeries ℚ) * (1 - X) * derivative ℚ f = (a : PowerSeries ℚ) * f →
    IsAlgebraic (Polynomial ℚ) f

/-- The open remainder: regular algebraic ODE solutions outside the Euler family. -/
def H2 : Prop :=
  ∀ {n : ℕ} (f : PowerSeries ℚ) (g : MvRatFunc (Fin (n + 1)) ℚ),
    IsSolutionOfAlgebraicODE n f g →
    ∀ N : ℕ, IsCoeffIntegralAdjointInvNat f N →
      (¬ ∃ a b : ℕ, 0 < a ∧ 0 < b ∧
        (b : PowerSeries ℚ) * (1 - X) * derivative ℚ f = (a : PowerSeries ℚ) * f) →
      IsAlgebraic (Polynomial ℚ) f

/-- The first integral is `(1 - X)^a * f^b`; it supplies the algebraic relation. -/
theorem euler_case : H1 := by
  intro f a b ha hb he
  let u : PowerSeries ℚ := 1 - X
  have hu : derivative ℚ u = -1 := by
    simp [u, derivative_one]
  change (b : PowerSeries ℚ) * u * derivative ℚ f = (a : PowerSeries ℚ) * f at he
  have hau : u ^ a = u ^ (a - 1) * u := by
    conv_lhs => rw [← Nat.sub_add_cancel (Nat.succ_le_of_lt ha)]
    rw [pow_succ]
  have hbf : f ^ b = f ^ (b - 1) * f := by
    conv_lhs => rw [← Nat.sub_add_cancel (Nat.succ_le_of_lt hb)]
    rw [pow_succ]
  let p : PowerSeries ℚ := u ^ a * f ^ b
  have hp : derivative ℚ p = 0 := by
    dsimp only [p]
    rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, derivative_pow, derivative_pow, hu]
    rw [hau, hbf]
    calc
      _ = u ^ (a - 1) * f ^ (b - 1) *
          ((b : PowerSeries ℚ) * u * derivative ℚ f - (a : PowerSeries ℚ) * f) := by ring
      _ = 0 := by rw [he, sub_self, mul_zero]
  let c : ℚ := constantCoeff p
  have hconst : p = PowerSeries.C c := by
    apply PowerSeries.derivative.ext
    · rw [hp, derivative_C]
    · simp [c]
  let q : Polynomial ℚ := (1 - Polynomial.X) ^ a
  refine ⟨Polynomial.monomial b q - Polynomial.C (Polynomial.C c), ?_, ?_⟩
  · intro hz
    have hq : q = 0 := by
      simpa [Polynomial.coeff_C, hb.ne'] using
        congrArg (fun r : Polynomial (Polynomial ℚ) => r.coeff b) hz
    have hh := congrArg (Polynomial.eval (0 : ℚ)) hq
    simp [q] at hh
  · have hq : algebraMap (Polynomial ℚ) (PowerSeries ℚ) q = u ^ a := by
      simp [q, u, algebraMap_apply']
    have hc : algebraMap (Polynomial ℚ) (PowerSeries ℚ) (Polynomial.C c) = PowerSeries.C c := by
      simp [algebraMap_apply']
    rw [map_sub, Polynomial.aeval_monomial, Polynomial.aeval_C, hq, hc, ← hconst]
    exact sub_self p

/-- Split according to whether the solution satisfies a positive Euler equation. -/
theorem main : H1 → H2 →
    type_of% @LamLitt.lam_litt.variants.integrality_implies_algebraicity := by
  classical
  intro h1 h2 n f g hODE N hN
  by_cases he : ∃ a b : ℕ, 0 < a ∧ 0 < b ∧
    (b : PowerSeries ℚ) * (1 - X) * derivative ℚ f = (a : PowerSeries ℚ) * f
  · obtain ⟨a, b, ha, hb, hab⟩ := he
    exact h1 f a b ha hb hab
  · exact h2 f g hODE N hN he

end OMA.R_LamLitt_lam_litt_variants_integrality_implies_algebraicity_R2

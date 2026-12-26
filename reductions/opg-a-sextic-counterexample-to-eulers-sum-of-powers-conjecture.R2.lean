import OMAStatements.S_opg_a_sextic_counterexample_to_eulers_sum_of_powers_conjecture

/-!
# Projective Rational-Point Reduction for Sextic Counterexamples to Euler's Sum of Powers Conjecture (`R2`)

Reduces `opg-a-sextic-counterexample-to-eulers-sum-of-powers-conjecture`
(`∃ a b c d e f > 0, a^6 + b^6 + c^6 + d^6 + e^6 = f^6`) to:
- `H1`: common-denominator lifting of any positive `5`-tuple `(x₁, x₂, x₃, x₄, x₅) ∈ ℚ⁵` to
  positive natural numbers `(a, b, c, d, e, f)` with `(a : ℚ) / f = x₁`, ..., `(e : ℚ) / f = x₅`,
- `H2`: existence of a positive rational point on the affine sextic hypersurface
  `x₁^6 + x₂^6 + x₃^6 + x₄^6 + x₅^6 = 1`.

Unconditionally clears the sixth-power denominator `f^6 > 0` in `ℚ` and casts back to `ℕ`.
-/

namespace OMA.R_opg_a_sextic_counterexample_to_eulers_sum_of_powers_conjecture_R2

/-- Common-denominator representation of positive rational `5`-tuples. -/
def H1 : Prop :=
  ∀ x₁ x₂ x₃ x₄ x₅ : ℚ, 0 < x₁ → 0 < x₂ → 0 < x₃ → 0 < x₄ → 0 < x₅ →
    ∃ a b c d e f : ℕ, 0 < a ∧ 0 < b ∧ 0 < c ∧ 0 < d ∧ 0 < e ∧ 0 < f ∧
      (a : ℚ) / (f : ℚ) = x₁ ∧ (b : ℚ) / (f : ℚ) = x₂ ∧
      (c : ℚ) / (f : ℚ) = x₃ ∧ (d : ℚ) / (f : ℚ) = x₄ ∧ (e : ℚ) / (f : ℚ) = x₅

/-- Existence of a positive rational point on `x₁^6 + x₂^6 + x₃^6 + x₄^6 + x₅^6 = 1`. -/
def H2 : Prop :=
  ∃ x₁ x₂ x₃ x₄ x₅ : ℚ, 0 < x₁ ∧ 0 < x₂ ∧ 0 < x₃ ∧ 0 < x₄ ∧ 0 < x₅ ∧
    x₁ ^ 6 + x₂ ^ 6 + x₃ ^ 6 + x₄ ^ 6 + x₅ ^ 6 = 1

theorem main : H1 → H2 →
    type_of% @OMA.S_opg_a_sextic_counterexample_to_eulers_sum_of_powers_conjecture.main := by
  intro h1 h2
  rcases h2 with ⟨x₁, x₂, x₃, x₄, x₅, hx₁, hx₂, hx₃, hx₄, hx₅, hsum⟩
  rcases h1 x₁ x₂ x₃ x₄ x₅ hx₁ hx₂ hx₃ hx₄ hx₅ with
    ⟨a, b, c, d, e, f, ha, hb, hc, hd, he, hf, hfa, hfb, hfc, hfd, hfe⟩
  refine ⟨a, b, c, d, e, f, ha, hb, hc, hd, he, hf, ?_⟩
  have hf0 : (f : ℚ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt hf
  have hq : ((a ^ 6 + b ^ 6 + c ^ 6 + d ^ 6 + e ^ 6 : ℕ) : ℚ) = ((f ^ 6 : ℕ) : ℚ) := by
    push_cast
    rw [← hfa, ← hfb, ← hfc, ← hfd, ← hfe] at hsum
    have hmul := congrArg (fun t => t * (f : ℚ) ^ 6) hsum
    simp only [one_mul, add_mul, div_pow] at hmul
    have hf6 : (f : ℚ) ^ 6 ≠ 0 := pow_ne_zero 6 hf0
    simp only [div_mul_cancel₀ _ hf6] at hmul
    exact hmul
  exact_mod_cast hq

end OMA.R_opg_a_sextic_counterexample_to_eulers_sum_of_powers_conjecture_R2

import OMAStatements.S_erdos_84

/-!
Separates the upper limit `f(n) / 2^n → 0` (`H1`) from the lower limit `f(n) / 2^(n/2) → ∞`,
eliminating the fractional real exponent by splitting the lower limit into integer-power
divergences along even (`H2`) and odd (`H3`) vertex counts.
-/

namespace OMA.R_erdos_84_R3

open Filter Topology OMA.S_erdos_84

/-- Upper density decay `f(n) / 2^n → 0`. -/
def H1 : Prop :=
  Tendsto (fun n : ℕ => (numCycleSets n : ℝ) / 2 ^ n) atTop (𝓝 0)

/-- Lower divergence along even vertex counts with integer power `2^k`. -/
def H2 : Prop :=
  Tendsto (fun k : ℕ => (numCycleSets (2 * k) : ℝ) / (2 : ℝ) ^ k) atTop atTop

/-- Lower divergence along odd vertex counts with integer power `2^k`. -/
def H3 : Prop :=
  Tendsto (fun k : ℕ => (numCycleSets (2 * k + 1) : ℝ) / (2 : ℝ) ^ k) atTop atTop

theorem main : H1 → H2 → H3 → type_of% @OMA.S_erdos_84.main := by
  intro h1 h2 h3
  refine ⟨h1, ?_⟩
  unfold H2 at h2
  unfold H3 at h3
  rw [Filter.tendsto_atTop_atTop] at h2 h3 ⊢
  intro b
  obtain ⟨N2, hN2⟩ := h2 b
  obtain ⟨N3, hN3⟩ := h3 (2 * max b 0)
  refine ⟨2 * max N2 N3 + 2, fun n hn => ?_⟩
  rcases Nat.even_or_odd' n with ⟨k, rfl | rfl⟩
  · have hpow : (2 : ℝ) ^ (((2 * k : ℕ) : ℝ) / 2) = (2 : ℝ) ^ k := by
      have hexp : ((2 * k : ℕ) : ℝ) / 2 = (k : ℝ) := by push_cast; ring
      rw [hexp, Real.rpow_natCast]
    rw [hpow]
    exact hN2 k (by omega)
  · have hpow_le : (2 : ℝ) ^ (((2 * k + 1 : ℕ) : ℝ) / 2) ≤ 2 * (2 : ℝ) ^ k := by
      have hexp : ((2 * k + 1 : ℕ) : ℝ) / 2 ≤ ((k + 1 : ℕ) : ℝ) := by push_cast; linarith
      calc (2 : ℝ) ^ (((2 * k + 1 : ℕ) : ℝ) / 2)
          ≤ (2 : ℝ) ^ ((k + 1 : ℕ) : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) hexp
        _ = (2 : ℝ) ^ (k + 1) := Real.rpow_natCast _ _
        _ = 2 * (2 : ℝ) ^ k := by rw [pow_succ, mul_comm]
    have hpos1 : (0 : ℝ) < (2 : ℝ) ^ (((2 * k + 1 : ℕ) : ℝ) / 2) := Real.rpow_pos_of_pos (by norm_num) _
    have hpos2 : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
    have hdiv : (numCycleSets (2 * k + 1) : ℝ) / (2 * (2 : ℝ) ^ k) ≤
        (numCycleSets (2 * k + 1) : ℝ) / (2 : ℝ) ^ (((2 * k + 1 : ℕ) : ℝ) / 2) :=
      div_le_div_of_nonneg_left (Nat.cast_nonneg _) hpos1 hpow_le
    have hk3 := hN3 k (by omega)
    have hhalf : max b 0 ≤ (numCycleSets (2 * k + 1) : ℝ) / (2 * (2 : ℝ) ^ k) := by
      rw [div_mul_eq_div_div_swap, le_div_iff₀ (by norm_num : (0 : ℝ) < 2)]
      linarith
    exact le_trans (le_max_left b 0) (le_trans hhalf hdiv)

end OMA.R_erdos_84_R3

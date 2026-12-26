import OMAReductions.R_arxiv_2402_02660_R1

-- Credit: @ihor-sokoliuk
/-!
# Finite separation tests for the negative indices

Both rational approximations have error at most 1/N. For Euler's constant
the combination 2 H_N - H_(N²) cancels the logarithms exactly. Centering
the resulting interval saves a factor of two. For odd zeta values use the
telescoping majorant 1/m - 1/(m+1). The nonnegative indices reduce to the
real parts of zeta derivatives by removing a rational translation.
-/

namespace OMA.R_arxiv_2402_02660_R1_H2_R1

open OMA.S_arxiv_2402_02660 Polynomial Filter
open scoped Topology

theorem rational_shift (q : ℚ) (x : ℝ) (hx : Transcendental ℚ x) :
    Transcendental ℚ ((q : ℝ) - x) := by
  intro h
  have hq : IsAlgebraic ℚ (q : ℝ) := isAlgebraic_algebraMap q
  apply hx
  simpa only [sub_sub_cancel] using hq.sub h

theorem gamma_error (n : ℕ) (hn : 0 < n) :
    |Real.eulerMascheroniConstant -
      ((2 * harmonic n - harmonic (n ^ 2) - 1 / n : ℚ) : ℝ)| ≤ 1 / (n : ℝ) := by
  have hlow := Real.eulerMascheroniSeq_lt_eulerMascheroniConstant n
  have hhi := Real.eulerMascheroniConstant_lt_eulerMascheroniSeq' (n ^ 2)
  have ham := Real.strictAnti_eulerMascheroniSeq'.antitone
    (show n ≤ n ^ 2 by nlinarith)
  simp only [Real.eulerMascheroniSeq, Real.eulerMascheroniSeq', hn.ne',
    pow_ne_zero 2 hn.ne', ↓reduceIte, Nat.cast_pow, Real.log_pow, Nat.cast_ofNat]
    at hlow hhi ham
  have hlog : Real.log ((n : ℝ) + 1) - Real.log n ≤ 1 / (n : ℝ) := by
    rw [← Real.log_div (by positivity) (by positivity)]
    refine (Real.log_le_sub_one_of_pos (by positivity)).trans ?_
    rw [add_div, div_self (by positivity : (n : ℝ) ≠ 0)]
    linarith
  push_cast
  rw [abs_le]
  constructor <;> linarith [show 0 < 1 / (n : ℝ) by positivity]

theorem zeta_error (s N : ℕ) (hs : 2 ≤ s) (hN : 0 < N) :
    |(riemannZeta (s : ℂ)).re -
      ((∑ m ∈ Finset.range (N + 1), 1 / (m : ℚ) ^ s : ℚ) : ℝ)| ≤ 1 / (N : ℝ) := by
  let f := fun m : ℕ => 1 / (m : ℝ) ^ s
  let P := fun m : ℕ => ∑ j ∈ Finset.range (m + 1), f j
  have hsumm : Summable f := Real.summable_one_div_nat_pow.mpr hs
  have hz : riemannZeta (s : ℂ) = ((∑' m, f m : ℝ) : ℂ) := by
    rw [zeta_nat_eq_tsum_of_gt_one hs, Complex.ofReal_tsum]
    simp only [f, Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_pow, Complex.ofReal_natCast]
  rw [hz, Complex.ofReal_re]
  push_cast
  change |(∑' m, f m) - P N| ≤ 1 / (N : ℝ)
  have hbelow : P N ≤ ∑' m, f m :=
    hsumm.sum_le_tsum _ (fun i _ => by dsimp [f]; positivity)
  rw [abs_of_nonneg (sub_nonneg.mpr hbelow), sub_le_iff_le_add']
  have ht : Tendsto P atTop (𝓝 (∑' m, f m)) :=
    hsumm.hasSum.tendsto_sum_nat.comp (tendsto_add_atTop_nat 1)
  apply le_of_tendsto ht
  filter_upwards [eventually_ge_atTop N] with m hm
  have bound : P m + 1 / (m : ℝ) ≤ P N + 1 / (N : ℝ) := by
    induction m, hm using Nat.le_induction with
    | base => exact le_rfl
    | succ m hm ih =>
      have hpos : 0 < (m : ℝ) := by exact_mod_cast (hN.trans_le hm)
      have hstep : f (m + 1) ≤ 1 / (m : ℝ) - 1 / ((m : ℝ) + 1) := by
        dsimp [f]
        push_cast
        have hpow : ((m : ℝ) + 1) ^ 2 ≤ ((m : ℝ) + 1) ^ s :=
          pow_le_pow_right₀ (by linarith) hs
        refine (one_div_le_one_div_of_le (by positivity) hpow).trans ?_
        field_simp
        nlinarith
      have he : P (m + 1) = P m + f (m + 1) := Finset.sum_range_succ _ _
      rw [he, Nat.cast_add_one]
      linarith
  exact le_trans (le_add_of_nonneg_right (by positivity)) bound

/-- A coefficient-wise error bound gives a complete system of rational
tests for any real with rational approximations of the specified accuracy. -/
def H1 : Prop := ∀ (x : ℝ) (q : ℕ → ℚ), (∀ N : ℕ, 0 < N → |x - q N| ≤ 1 / (N : ℝ)) →
    (Transcendental ℚ x ↔ ∀ p : ℤ[X], p ≠ 0 → ∃ N : ℕ, 0 < N ∧
      (∑ i ∈ p.support, |(p.coeff i : ℚ)| * ((|q N| + 1 / N) ^ i - |q N| ^ i)) <
        |aeval (q N) p|)

/-- Centered harmonic approximation. Every proposed witness is finite and rational. -/
def H2 : Prop := ∀ p : ℤ[X], p ≠ 0 → ∃ N : ℕ, 0 < N ∧
    let q : ℚ := 2 * harmonic N - harmonic (N ^ 2) - 1 / N
    (∑ i ∈ p.support, |(p.coeff i : ℚ)| * ((|q| + 1 / N) ^ i - |q| ^ i)) <
      |aeval q p|

/-- Dirichlet approximation at the odd integers starting with 3. -/
def H3 : Prop := ∀ k : ℕ, ∀ p : ℤ[X], p ≠ 0 → ∃ N : ℕ, 0 < N ∧
    let q : ℚ := ∑ m ∈ Finset.range (N + 1), 1 / (m : ℚ) ^ (2 * k + 3)
    (∑ i ∈ p.support, |(p.coeff i : ℚ)| * ((|q| + 1 / N) ^ i - |q| ^ i)) <
      |aeval q p|

/-- The rational correction term vanishes from the nonnegative-index problem. -/
def H4 : Prop := ∀ n : ℕ, Transcendental ℚ (deriv riemannZeta (-(n : ℂ))).re

theorem main : H1 → H2 → H3 → H4 → OMA.R_arxiv_2402_02660_R1.H2 := by
  intro test gamma zeta derivs n hn
  match n with
  | .ofNat m => exact rational_shift _ _ (derivs m)
  | .negSucc 0 =>
    exact (test Real.eulerMascheroniConstant
      (fun N => 2 * harmonic N - harmonic (N ^ 2) - 1 / N) gamma_error).mpr gamma
  | .negSucc (m + 1) =>
    obtain ⟨k, hk⟩ : ∃ k : ℕ, m = 2 * k + 1 := by
      by_cases h : m % 2 = 0
      · exact (hn ⟨m / 2 + 1, by omega, by omega⟩).elim
      exact ⟨m / 2, by omega⟩
    change Transcendental ℚ (riemannZeta ((m : ℂ) + 2)).re
    rw [show (m : ℂ) + 2 = ((2 * k + 3 : ℕ) : ℂ) by rw [hk]; push_cast; ring]
    exact (test _ (fun N => ∑ i ∈ Finset.range (N + 1), 1 / (i : ℚ) ^ (2 * k + 3))
      (fun N => zeta_error (2 * k + 3) N (by omega))).mpr (zeta k)

end OMA.R_arxiv_2402_02660_R1_H2_R1

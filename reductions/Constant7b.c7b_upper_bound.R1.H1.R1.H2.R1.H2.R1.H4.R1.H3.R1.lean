import OMAReductions.R_Constant7b_c7b_upper_bound_R1_H1_R1_H2_R1_H2_R1_H4_R1
import Mathlib

-- Credit: @bigdegenenergy
/-! Rational interval certificates for the lemniscatic period and quasi-period. -/

namespace OMA.R_Constant7b_c7b_upper_bound_R1_H1_R1_H2_R1_H2_R1_H4_R1_H3_R1

open Filter MeasureTheory
open scoped Topology

/-- Rational series convergence and a certified tail bound for the period. -/
def H1 : Prop :=
  let omega := (∫ t in Set.Ioo (0 : ℝ) 1, 1 / Real.sqrt (1 - t ^ 4))
  let omegaCoeff := (fun n : ℕ => (∏ j ∈ Finset.range n, (1 / 2 + j : ℚ)) / (n.factorial : ℚ))
  let omegaRat := (fun n : ℕ => ∑ i ∈ Finset.range n, (fun n : ℕ => (∏ j ∈ Finset.range n, (1 / 2 + j : ℚ)) / (n.factorial : ℚ)) i / (4 * i + 1))
  0 < omega ∧ Tendsto (fun n => (omegaRat n : ℝ)) atTop (𝓝 omega) ∧
    ∀ n : ℕ, 1 ≤ n → |omega - (omegaRat n : ℝ)| ≤ (omegaCoeff n : ℝ)

/-- Rational interval separation at integer coefficient height.
For each requested tolerance, one rectangle suffices. The inequality on
that rectangle can be tested by clearing positive denominators. -/
def H2 : Prop :=
  let omegaCoeff := (fun n : ℕ => (∏ j ∈ Finset.range n, (1 / 2 + j : ℚ)) / (n.factorial : ℚ))
  let omegaRat := (fun n : ℕ => ∑ i ∈ Finset.range n, (fun n : ℕ => (∏ j ∈ Finset.range n, (1 / 2 + j : ℚ)) / (n.factorial : ℚ)) i / (4 * i + 1))
  let piQuarterRat := (fun n : ℕ => ∑ i ∈ Finset.range n, (-1 : ℚ) ^ i / (2 * i + 1))
  ∃ B₀ : ℕ, ∀ (D B : ℕ) (Q : MvPolynomial (Fin 2) ℤ),
    2 ≤ D → D ≤ 3 * 10 ^ 14 →
    B₀ ≤ B → 2 ≤ B →
    Irreducible Q →
    1 ≤ Q.degreeOf 0 → 1 ≤ Q.degreeOf 1 →
    Q.degreeOf 0 ≤ D → Q.degreeOf 1 ≤ D →
    (∀ m : Fin 2 →₀ ℕ, (Q.coeff m).natAbs ≤ B) →
    ∀ a : ℕ, ∃ n : ℕ, 1 ≤ n ∧ ∀ x y : ℚ,
      0 < x →
      |x - omegaRat n| < 2 * omegaCoeff n →
      |y - piQuarterRat (2 * n)| < 2 / (4 * (n : ℚ) + 1) →
      let b := (1 : ℚ) / (B : ℚ) ^ (89 * 10 ^ 8 * D ^ 2)
      b ≤ |MvPolynomial.aeval ![x, y / x] Q| + b / ((a : ℚ) + 1)

lemma coeff_pos (n : ℕ) : 0 < ((fun n : ℕ => (∏ j ∈ Finset.range n, (1 / 2 + j : ℚ)) / (n.factorial : ℚ)) n : ℝ) := by
  push_cast
  exact div_pos (Finset.prod_pos fun i _ => by positivity) (by positivity)

private lemma piQuarter_limit :
    Tendsto (fun n => ((fun n : ℕ => ∑ i ∈ Finset.range n, (-1 : ℚ) ^ i / (2 * i + 1)) n : ℝ)) atTop (𝓝 (Real.pi / 4)) := by
  simpa using Real.tendsto_sum_pi_div_four

private lemma piQuarter_tail (n : ℕ) :
    |Real.pi / 4 - ((fun n : ℕ => ∑ i ∈ Finset.range n, (-1 : ℚ) ^ i / (2 * i + 1)) (2 * n) : ℝ)| ≤ 1 / (4 * (n : ℝ) + 1) := by
  let f (i : ℕ) : ℝ := 1 / (2 * (i : ℝ) + 1)
  have hf : Antitone f := by
    intro i j hij
    dsimp [f]
    gcongr
  have hlim : Tendsto (fun k => ∑ i ∈ Finset.range k, (-1 : ℝ) ^ i * f i)
      atTop (𝓝 (Real.pi / 4)) := by
    simpa only [f, mul_one_div] using Real.tendsto_sum_pi_div_four
  have hlo := hf.alternating_series_le_tendsto hlim n
  have hhi := hf.tendsto_le_alternating_series hlim n
  have hcast :
      ((fun n : ℕ => ∑ i ∈ Finset.range n, (-1 : ℚ) ^ i / (2 * i + 1)) (2 * n) : ℝ) = ∑ i ∈ Finset.range (2 * n), (-1 : ℝ) ^ i * f i := by
    simp [f, div_eq_mul_inv]
  rw [Finset.sum_range_succ, ← hcast] at hhi
  rw [← hcast] at hlo
  rw [abs_of_nonneg (sub_nonneg.mpr hlo)]
  simp only [pow_mul, neg_one_sq, one_pow, one_mul, f, Nat.cast_mul, Nat.cast_ofNat] at hhi
  rw [show (2 : ℝ) * (2 * n) + 1 = 4 * n + 1 by ring] at hhi
  exact sub_le_iff_le_add.mpr (by simpa [add_comm] using hhi)


private lemma evalPair_eq {R : Type*} [CommRing R] (Q : MvPolynomial (Fin 2) ℤ)
    (x y : R) :
    MvPolynomial.aeval ![x, y] Q =
      ∑ m ∈ Q.support, ((Q.coeff m : ℤ) : R) * x ^ m 0 * y ^ m 1 := by
  simp [MvPolynomial.aeval_def, MvPolynomial.eval₂_eq', 
    Fin.prod_univ_two, mul_assoc]

private lemma eval_limit (Q : MvPolynomial (Fin 2) ℤ)
    {x y : ℕ → ℚ} {u v : ℝ}
    (hx : Tendsto (fun n => (x n : ℝ)) atTop (𝓝 u))
    (hy : Tendsto (fun n => (y n : ℝ)) atTop (𝓝 v)) :
    Tendsto (fun n => ((MvPolynomial.aeval ![x n, y n] Q : ℚ) : ℝ))
      atTop (𝓝 (MvPolynomial.aeval ![u, v] Q)) := by
  simp only [evalPair_eq, Rat.cast_sum, Rat.cast_mul, Rat.cast_pow, Rat.cast_intCast]
  exact tendsto_finsetSum _ fun m _ =>
    ((tendsto_const_nhds.mul (hx.pow (m 0))).mul (hy.pow (m 1)))

private lemma exact_height (h1 : H1) (h2 : H2) :
    ∃ H₁ : ℝ, ∀ (D : ℕ) (H : ℝ) (Q : MvPolynomial (Fin 2) ℤ),
    2 ≤ D → D ≤ 3 * 10 ^ 14 → H₁ ≤ H → Irreducible Q →
    1 ≤ Q.degreeOf 0 → 1 ≤ Q.degreeOf 1 →
    Q.degreeOf 0 ≤ D → Q.degreeOf 1 ≤ D →
    (∀ m : Fin 2 →₀ ℕ, |((Q.coeff m : ℤ) : ℝ)| ≤ Real.exp H) →
    Real.exp (-(89 * (10 : ℝ) ^ 8) * (D : ℝ) ^ 2 * H) ≤
      |MvPolynomial.aeval ![(∫ t in Set.Ioo (0 : ℝ) 1, 1 / Real.sqrt (1 - t ^ 4)), Real.pi / (4 * (∫ t in Set.Ioo (0 : ℝ) 1, 1 / Real.sqrt (1 - t ^ 4)))] Q| := by
  let omega := (∫ t in Set.Ioo (0 : ℝ) 1, 1 / Real.sqrt (1 - t ^ 4))
  let omegaCoeff := (fun n : ℕ => (∏ j ∈ Finset.range n, (1 / 2 + j : ℚ)) / (n.factorial : ℚ))
  let omegaRat := (fun n : ℕ => ∑ i ∈ Finset.range n, (fun n : ℕ => (∏ j ∈ Finset.range n, (1 / 2 + j : ℚ)) / (n.factorial : ℚ)) i / (4 * i + 1))
  let piQuarterRat := (fun n : ℕ => ∑ i ∈ Finset.range n, (-1 : ℚ) ^ i / (2 * i + 1))
  obtain ⟨hωpos, hω, hωtail⟩ := h1
  obtain ⟨B₀, hB₀⟩ := h2
  let B₁ := max B₀ 2
  have hB₁pos : (0 : ℝ) < (B₁ : ℝ) := by
    exact_mod_cast (lt_of_lt_of_le (by decide : 0 < 2) (le_max_right B₀ 2))
  refine ⟨Real.log (B₁ : ℝ), ?_⟩
  intro D H Q hD hDmax hH hirr hQ0 hQ1 hQD0 hQD1 hcoeff
  let B := ⌊Real.exp H⌋₊
  have hB₁ : B₁ ≤ B := Nat.le_floor (by
    rw [← Real.exp_log hB₁pos]
    exact Real.exp_le_exp.mpr hH)
  have hB2 : 2 ≤ B := le_trans (le_max_right B₀ 2) hB₁
  have hBpos : (0 : ℝ) < (B : ℝ) := by positivity
  have hB : (B : ℝ) ≤ Real.exp H := Nat.floor_le (Real.exp_pos H).le
  have hcoeffB (m : Fin 2 →₀ ℕ) : (Q.coeff m).natAbs ≤ B := by
    apply Nat.le_floor
    simpa only [Nat.cast_natAbs, Int.cast_abs] using hcoeff m
  have hη : Tendsto (fun n => ((piQuarterRat n / omegaRat n : ℚ) : ℝ))
      atTop (𝓝 (Real.pi / (4 * omega))) := by
    have hh := piQuarter_limit.div hω hωpos.ne'
    change Tendsto (fun n => (piQuarterRat n : ℝ) / (omegaRat n : ℝ)) atTop
      (𝓝 (Real.pi / 4 / omega)) at hh
    simpa only [Rat.cast_div, div_div] using hh
  have heval := (eval_limit Q hω hη).abs
  let K : ℕ := 89 * 10 ^ 8 * D ^ 2
  let b : ℝ := 1 / (B : ℝ) ^ K
  have hlim (a : ℕ) :
      b ≤ |MvPolynomial.aeval ![omega, Real.pi / (4 * omega)] Q| + b / ((a : ℝ) + 1) := by
    obtain ⟨n, hn, hcert⟩ := hB₀ D B Q hD hDmax (le_trans (le_max_left B₀ 2) hB₁)
      hB2 hirr hQ0 hQ1 hQD0 hQD1 hcoeffB a
    have hωball : ∀ᶠ k in atTop,
        |(omegaRat k : ℝ) - (omegaRat n : ℝ)| < 2 * (omegaCoeff n : ℝ) :=
      ((hω.sub_const (omegaRat n : ℝ)).abs).eventually_lt_const
        (lt_of_le_of_lt (hωtail n hn) (by linarith [coeff_pos n]))
    have hπball : ∀ᶠ k in atTop,
        |(piQuarterRat k : ℝ) - (piQuarterRat (2 * n) : ℝ)| < 2 / (4 * (n : ℝ) + 1) :=
      ((piQuarter_limit.sub_const (piQuarterRat (2 * n) : ℝ)).abs).eventually_lt_const
        (lt_of_le_of_lt (piQuarter_tail n) (div_lt_div_of_pos_right (by norm_num) (by positivity)))
    apply ge_of_tendsto (heval.add_const (b / ((a : ℝ) + 1)))
    filter_upwards [hω.eventually_const_lt hωpos, hωball, hπball] with k kpos kω kπ
    have hrω : |omegaRat k - omegaRat n| < 2 * omegaCoeff n := by exact_mod_cast kω
    have hrπ : |piQuarterRat k - piQuarterRat (2 * n)| < 2 / (4 * (n : ℚ) + 1) := by
      apply (Rat.cast_lt (K := ℝ)).mp
      simpa only [Rat.cast_abs, Rat.cast_sub, Rat.cast_div, Rat.cast_add, Rat.cast_mul,
        Rat.cast_natCast, Rat.cast_one, Rat.cast_ofNat] using kπ
    change 0 < (omegaRat k : ℝ) at kpos
    have hkq : 0 < omegaRat k := (Rat.cast_pos (K := ℝ)).mp kpos
    have hh := hcert (omegaRat k) (piQuarterRat k) hkq hrω hrπ
    simpa only [Rat.cast_div, Rat.cast_pow, Rat.cast_natCast, Rat.cast_one, Rat.cast_add,
      Rat.cast_abs, K, b] using (Rat.cast_le (K := ℝ)).mpr hh
  have hsep :
      b ≤ |MvPolynomial.aeval ![omega, Real.pi / (4 * omega)] Q| := by
    have hlim' := ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul b).const_add
      |MvPolynomial.aeval ![omega, Real.pi / (4 * omega)] Q|
    rw [mul_zero, add_zero] at hlim'
    exact ge_of_tendsto hlim'
      (Eventually.of_forall fun a => by simpa only [mul_one_div] using hlim a)
  calc
    Real.exp (-(89 * (10 : ℝ) ^ 8) * (D : ℝ) ^ 2 * H) =
        (1 : ℝ) / (Real.exp H) ^ K := by
          rw [← Real.exp_nat_mul, one_div, ← Real.exp_neg]
          congr 1
          push_cast [K]
          ring
    _ ≤ (1 : ℝ) / (B : ℝ) ^ K :=
      one_div_le_one_div_of_le (pow_pos hBpos _) (pow_le_pow_left₀ hBpos.le hB _)
    _ ≤ _ := hsep

theorem main : H1 → H2 → OMA.R_Constant7b_c7b_upper_bound_R1_H1_R1_H2_R1_H2_R1_H4_R1.H3 := by
  exact exact_height

end OMA.R_Constant7b_c7b_upper_bound_R1_H1_R1_H2_R1_H2_R1_H4_R1_H3_R1

import OMAReductions.R_Arxiv_2501_03234_conjecture_4_3_R1_H2_R1
import Mathlib

-- Reduction Arxiv.2501.03234.conjecture_4_3.R1.H2.R1.H2.R1 of Arxiv.2501.03234.conjecture_4_3.R1.H2.R1.H2
-- Credit: @bigdegenenergy

/-!
Cotangent-tangent integral reciprocity decomposition of `Arxiv.2501.03234.conjecture_4_3.R1.H2.R1.H2`.

For every integer `M >= 50000` (with odd modulus `p = 2 * M + 1`) and every `1 <= K < M`
(with odd modulus `k = 2 * K + 1`), integrating the algebraic polynomial identity

  `(sum_{s < M} (y^(r_s) - y^(p-1-r_s))) * (1 - y^k) +`
  `  (sum_{j < K} (y^(u_j) - y^(k-1-u_j))) * (1 - y^p) = y^K * (1 - y^(M-K)) * (1 - y^(M+K+1))`

at `y = x^2` over `x in [0, 1]` yields the exact cotangent-tangent reciprocity formula

  `sum_{s < M} cot(pi * (2*K+1) * (2*s+1) / (2*p))`
  `  = (p / k) * sum_{j < K} tan(pi * p * (j+1) / k) + (2*p / pi) * I(M, K),`

where `I(M, K) > 0` is the rational integral on `[0, 1]`.

Summing over `K in Ico 1 M` with weight `(2 / p) * cot(pi * (2*K+1) / (2*p))` and splitting
the dual tangent sum at `K = 7` (`k = 15`) decomposes the off-diagonal remainder as

  `R(M) = A(M) + B_small(M) + B_tail(M).`

Three load-bearing hypotheses remain:
* `H1` (analytic integral main term): `(1 / 6) * C0(M) <= A(M)` for all `M >= 50000`.
* `H2` (small-modulus dual tangent sum, `1 <= K < 7`): `-(1 / 4) * C0(M) <= B_small(M)`.
* `H3` (large-modulus dual tangent tail, `7 <= K < M`): `-(1 / 4) * C0(M) <= B_tail(M)`.

Combining `H1`, `H2`, and `H3` yields `-(1 / 3) * C0(M) <= R(M)`.
-/

open Finset MeasureTheory Set
open scoped Interval

namespace OMA.R_Arxiv_2501_03234_conjecture_4_3_R1_H2_R1_H2_R1

/-- Analytic lower bound on the positive reciprocity integral sum `A(M)` for all `M >= 50000`. -/
def H1 : Prop :=
  ∀ M : ℕ, 50000 ≤ M →
    (1 / 6 : ℝ) *
      ((2 / ((2 * M + 1 : ℕ) : ℝ)) *
        Real.cot (Real.pi / (2 * ((2 * M + 1 : ℕ) : ℝ))) *
        ∑ s ∈ range M,
          Real.cot (Real.pi * ((2 * s + 1 : ℕ) : ℝ) / (2 * ((2 * M + 1 : ℕ) : ℝ)))) ≤
    (4 / Real.pi) *
      ∑ K ∈ Ico 1 M,
        Real.cot (Real.pi * ((2 * K + 1 : ℕ) : ℝ) / (2 * ((2 * M + 1 : ℕ) : ℝ))) *
        ∫ x in (0 : ℝ)..1,
          (x ^ 2) ^ K * (1 - (x ^ 2) ^ (M - K)) * (1 - (x ^ 2) ^ (M + K + 1)) /
            ((1 - (x ^ 2) ^ (2 * M + 1)) * (1 - (x ^ 2) ^ (2 * K + 1)))

/-- Small-modulus dual tangent bound (`1 <= K < 7`) for odd primes `2 * M + 1 >= 100001`. -/
def H2 : Prop :=
  ∀ M : ℕ, (2 * M + 1).Prime → 50000 ≤ M →
    -(1 / 4 : ℝ) *
      ((2 / ((2 * M + 1 : ℕ) : ℝ)) *
        Real.cot (Real.pi / (2 * ((2 * M + 1 : ℕ) : ℝ))) *
        ∑ s ∈ range M,
          Real.cot (Real.pi * ((2 * s + 1 : ℕ) : ℝ) / (2 * ((2 * M + 1 : ℕ) : ℝ)))) ≤
    2 *
      ∑ K ∈ Ico 1 7,
        (Real.cot (Real.pi * ((2 * K + 1 : ℕ) : ℝ) / (2 * ((2 * M + 1 : ℕ) : ℝ))) /
          ((2 * K + 1 : ℕ) : ℝ)) *
        ∑ j ∈ range K,
          Real.tan (Real.pi * ((2 * M + 1 : ℕ) : ℝ) * ((j + 1 : ℕ) : ℝ) / ((2 * K + 1 : ℕ) : ℝ))

/-- Large-modulus dual tangent tail bound (`7 <= K < M`) for odd primes `2 * M + 1 >= 100001`. -/
def H3 : Prop :=
  ∀ M : ℕ, (2 * M + 1).Prime → 50000 ≤ M →
    -(1 / 4 : ℝ) *
      ((2 / ((2 * M + 1 : ℕ) : ℝ)) *
        Real.cot (Real.pi / (2 * ((2 * M + 1 : ℕ) : ℝ))) *
        ∑ s ∈ range M,
          Real.cot (Real.pi * ((2 * s + 1 : ℕ) : ℝ) / (2 * ((2 * M + 1 : ℕ) : ℝ)))) ≤
    2 *
      ∑ K ∈ Ico 7 M,
        (Real.cot (Real.pi * ((2 * K + 1 : ℕ) : ℝ) / (2 * ((2 * M + 1 : ℕ) : ℝ))) /
          ((2 * K + 1 : ℕ) : ℝ)) *
        ∑ j ∈ range K,
          Real.tan (Real.pi * ((2 * M + 1 : ℕ) : ℝ) * ((j + 1 : ℕ) : ℝ) / ((2 * K + 1 : ℕ) : ℝ))

section Reciprocity

private noncomputable def cotKernel (q r : ℕ) (x : ℝ) : ℝ :=
  (x ^ (r - 1) - x ^ (q - r - 1)) / (1 - x ^ q)

private noncomputable def cotSeriesTerm (q r n : ℕ) (x : ℝ) : ℝ :=
  x ^ (q * n + r - 1) - x ^ (q * n + q - r - 1)

private noncomputable def cotCoeff (q r n : ℕ) : ℝ :=
  1 / ((q : ℝ) * (n : ℝ) + (r : ℝ)) - 1 / ((q : ℝ) * (n : ℝ) + (q : ℝ) - (r : ℝ))

private lemma hasSum_telescoping_inv (x : ℝ) (hx : 0 < x) :
    HasSum (fun n : ℕ => 1 / ((n : ℝ) + x) - 1 / ((n : ℝ) + 1 + x)) (1 / x) := by
  rw [hasSum_iff_tendsto_nat_of_nonneg]
  · have hsum : ∀ N : ℕ,
        ∑ n ∈ range N, (1 / ((n : ℝ) + x) - 1 / ((n : ℝ) + 1 + x)) =
          1 / x - 1 / ((N : ℝ) + x) := by
      intro N
      induction N with
      | zero => simp
      | succ N ih =>
        rw [sum_range_succ, ih]
        push_cast
        ring
    simp_rw [hsum]
    have h1 : Filter.Tendsto (fun N : ℕ => (N : ℝ) + x) Filter.atTop Filter.atTop :=
      Filter.Tendsto.atTop_add tendsto_natCast_atTop_atTop tendsto_const_nhds
    have h0 : Filter.Tendsto (fun N : ℕ => 1 / ((N : ℝ) + x)) Filter.atTop (nhds 0) :=
      tendsto_const_nhds.div_atTop h1
    simpa using tendsto_const_nhds.sub h0
  · intro n
    have h1 : 0 < (n : ℝ) + x := by positivity
    have h2 : (n : ℝ) + x ≤ (n : ℝ) + 1 + x := by linarith
    exact sub_nonneg.mpr (one_div_le_one_div_of_le h1 h2)

private lemma hasSum_pi_cot_real (x : ℝ) (hx0 : 0 < x) (hx1 : x < 1) :
    HasSum (fun n : ℕ => 1 / ((n : ℝ) + x) - 1 / ((n : ℝ) + 1 - x))
      (Real.pi * Real.cot (Real.pi * x)) := by
  have hz : (x : ℂ) ∈ Complex.integerComplement := by
    rw [Complex.mem_integerComplement_iff]
    rintro ⟨m, hm⟩
    have hmr : (m : ℝ) = x := by simpa using congrArg Complex.re hm
    have hm0 : (0 : ℤ) < m := by exact_mod_cast (show (0 : ℝ) < (m : ℝ) by linarith)
    have hm1 : m < (1 : ℤ) := by exact_mod_cast (show (m : ℝ) < (1 : ℝ) by linarith)
    omega
  have hC : HasSum (cotTerm (x : ℂ))
      ((Real.pi : ℂ) * Complex.cot ((Real.pi : ℂ) * (x : ℂ)) - 1 / (x : ℂ)) := by
    rw [cot_series_rep' hz]
    exact (summable_cotTerm hz).hasSum
  have hre := Complex.hasSum_re hC
  have hterm : ∀ n : ℕ, (cotTerm (x : ℂ) n).re =
      1 / (x - ((n : ℝ) + 1)) + 1 / (x + ((n : ℝ) + 1)) := by
    intro n
    have he : cotTerm (x : ℂ) n =
        ((1 / (x - ((n : ℝ) + 1)) + 1 / (x + ((n : ℝ) + 1)) : ℝ) : ℂ) := by
      unfold cotTerm
      push_cast
      ring
    simpa only [Complex.ofReal_re] using congrArg Complex.re he
  have hval : ((Real.pi : ℂ) * Complex.cot ((Real.pi : ℂ) * (x : ℂ)) - 1 / (x : ℂ)).re =
      Real.pi * Real.cot (Real.pi * x) - 1 / x := by
    have he : ((Real.pi * Real.cot (Real.pi * x) - 1 / x : ℝ) : ℂ) =
        (Real.pi : ℂ) * Complex.cot ((Real.pi : ℂ) * (x : ℂ)) - 1 / (x : ℂ) := by
      simp only [Complex.ofReal_sub, Complex.ofReal_mul, Complex.ofReal_div,
        Complex.ofReal_one, Complex.ofReal_cot]
    simpa only [Complex.ofReal_re] using (congrArg Complex.re he).symm
  simp only [hterm, hval] at hre
  have hadd := hre.add (hasSum_telescoping_inv x hx0)
  have hfun : ∀ n : ℕ,
      (1 / (x - ((n : ℝ) + 1)) + 1 / (x + ((n : ℝ) + 1))) +
        (1 / ((n : ℝ) + x) - 1 / ((n : ℝ) + 1 + x)) =
      1 / ((n : ℝ) + x) - 1 / ((n : ℝ) + 1 - x) := by
    intro n
    have h1 : x - ((n : ℝ) + 1) = -((n : ℝ) + 1 - x) := by ring
    have h2 : x + ((n : ℝ) + 1) = (n : ℝ) + 1 + x := by ring
    rw [h1, h2, div_neg]
    ring
  simpa only [sub_add_cancel] using hadd.congr_fun (fun n => (hfun n).symm)

private lemma hasSum_cotCoeff (q r : ℕ) (hr : 0 < r) (hrq : r < q) :
    HasSum (cotCoeff q r) ((Real.pi / (q : ℝ)) * Real.cot (Real.pi * (r : ℝ) / (q : ℝ))) := by
  have hq : 0 < q := hr.trans hrq
  have hqR : (0 : ℝ) < q := by exact_mod_cast hq
  have hrR : (0 : ℝ) < r := by exact_mod_cast hr
  let x : ℝ := (r : ℝ) / (q : ℝ)
  have hx0 : 0 < x := div_pos hrR hqR
  have hx1 : x < 1 := (div_lt_one hqR).mpr (by exact_mod_cast hrq)
  have h := (hasSum_pi_cot_real x hx0 hx1).mul_left (1 / (q : ℝ))
  have hfun : ∀ n : ℕ,
      (1 / (q : ℝ)) * (1 / ((n : ℝ) + x) - 1 / ((n : ℝ) + 1 - x)) = cotCoeff q r n := by
    intro n
    unfold cotCoeff
    have hD1 : (q : ℝ) * ((n : ℝ) + x) = (q : ℝ) * (n : ℝ) + (r : ℝ) := by
      dsimp [x]; field_simp [hqR.ne']
    have hD2 : (q : ℝ) * ((n : ℝ) + 1 - x) = (q : ℝ) * (n : ℝ) + (q : ℝ) - (r : ℝ) := by
      dsimp [x]; field_simp [hqR.ne']
    rw [← hD1, ← hD2]
    simp only [one_div, mul_inv_rev]
    ring
  have hval : (1 / (q : ℝ)) * (Real.pi * Real.cot (Real.pi * x)) =
      (Real.pi / (q : ℝ)) * Real.cot (Real.pi * (r : ℝ) / (q : ℝ)) := by
    dsimp [x]
    ring
  simpa only [hval] using h.congr_fun (fun n => (hfun n).symm)

private lemma cotSeriesTerm_hasSum (q r : ℕ) (hr : 0 < r) (hrq : r < q)
    {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1) :
    HasSum (fun n : ℕ => cotSeriesTerm q r n x) (cotKernel q r x) := by
  have hq : 0 < q := hr.trans hrq
  have hxq_nn : 0 ≤ x ^ q := pow_nonneg hx0.le q
  have hxq_lt : x ^ q < 1 := pow_lt_one₀ hx0.le hx1 hq.ne'
  have hgeom := hasSum_geometric_of_lt_one hxq_nn hxq_lt
  have h1 := hgeom.mul_left (x ^ (r - 1))
  have h2 := hgeom.mul_left (x ^ (q - r - 1))
  have hsub := h1.sub h2
  have hfun : ∀ n : ℕ,
      x ^ (r - 1) * (x ^ q) ^ n - x ^ (q - r - 1) * (x ^ q) ^ n = cotSeriesTerm q r n x := by
    intro n
    unfold cotSeriesTerm
    rw [← pow_mul, ← pow_add, ← pow_add]
    have e1 : r - 1 + q * n = q * n + r - 1 := by omega
    have e2 : q - r - 1 + q * n = q * n + q - r - 1 := by omega
    rw [e1, e2]
  have hval : x ^ (r - 1) * (1 - x ^ q)⁻¹ - x ^ (q - r - 1) * (1 - x ^ q)⁻¹ = cotKernel q r x := by
    unfold cotKernel
    ring
  simpa only [hval] using hsub.congr_fun (fun n => (hfun n).symm)

private lemma cotSeriesTerm_integral (q r n : ℕ) (hr : 0 < r) (hrq : r < q) :
    (∫ x in (0 : ℝ)..1, cotSeriesTerm q r n x) = cotCoeff q r n := by
  unfold cotSeriesTerm cotCoeff
  rw [intervalIntegral.integral_sub ((continuous_pow _).intervalIntegrable 0 1)
      ((continuous_pow _).intervalIntegrable 0 1),
    integral_pow, integral_pow]
  have e1 : ((q * n + r - 1 : ℕ) : ℝ) + 1 = (q : ℝ) * (n : ℝ) + (r : ℝ) := by
    have : q * n + r - 1 + 1 = q * n + r := by omega
    exact_mod_cast this
  have e2 : ((q * n + q - r - 1 : ℕ) : ℝ) + 1 = (q : ℝ) * (n : ℝ) + (q : ℝ) - (r : ℝ) := by
    have : q * n + q - r - 1 + 1 + r = q * n + q := by omega
    have hR : (((q * n + q - r - 1 : ℕ) : ℝ) + 1) + (r : ℝ) = (q : ℝ) * (n : ℝ) + (q : ℝ) := by
      exact_mod_cast this
    linarith
  simp only [one_pow, zero_pow (Nat.succ_ne_zero _), sub_zero, e1, e2]

private lemma cotSeriesTerm_norm_integral (q r n : ℕ) (hr : 0 < r) (hrq : r < q) :
    (∫ x in (0 : ℝ)..1, ‖cotSeriesTerm q r n x‖) = ‖cotCoeff q r n‖ := by
  have hab : (0 : ℝ) ≤ 1 := by norm_num
  by_cases hle : 2 * r ≤ q
  · have hnn : ∀ x ∈ Icc (0 : ℝ) 1, 0 ≤ cotSeriesTerm q r n x := by
      intro x hx
      unfold cotSeriesTerm
      have hexp : q * n + r - 1 ≤ q * n + q - r - 1 := by omega
      exact sub_nonneg.mpr (pow_le_pow_of_le_one hx.1 hx.2 hexp)
    have hcn : 0 ≤ cotCoeff q r n := by
      unfold cotCoeff
      have h1 : (0 : ℝ) < (q : ℝ) * (n : ℝ) + (r : ℝ) := by positivity
      have h2 : (q : ℝ) * (n : ℝ) + (r : ℝ) ≤ (q : ℝ) * (n : ℝ) + (q : ℝ) - (r : ℝ) := by
        have : (2 : ℝ) * (r : ℝ) ≤ (q : ℝ) := by exact_mod_cast hle
        linarith
      exact sub_nonneg.mpr (one_div_le_one_div_of_le h1 h2)
    have hcongr : (∫ x in (0 : ℝ)..1, ‖cotSeriesTerm q r n x‖) =
        ∫ x in (0 : ℝ)..1, cotSeriesTerm q r n x := by
      apply intervalIntegral.integral_congr
      intro x hx
      rw [Set.uIcc_of_le hab] at hx
      exact Real.norm_of_nonneg (hnn x hx)
    rw [hcongr, cotSeriesTerm_integral q r n hr hrq, Real.norm_of_nonneg hcn]
  · have hnp : ∀ x ∈ Icc (0 : ℝ) 1, cotSeriesTerm q r n x ≤ 0 := by
      intro x hx
      unfold cotSeriesTerm
      have hexp : q * n + q - r - 1 ≤ q * n + r - 1 := by omega
      exact sub_nonpos.mpr (pow_le_pow_of_le_one hx.1 hx.2 hexp)
    have hcn : cotCoeff q r n ≤ 0 := by
      unfold cotCoeff
      have h1 : (0 : ℝ) < (q : ℝ) * (n : ℝ) + (q : ℝ) - (r : ℝ) := by
        have : (r : ℝ) < (q : ℝ) := by exact_mod_cast hrq
        nlinarith [show (0 : ℝ) ≤ (q : ℝ) * (n : ℝ) by positivity]
      have h2 : (q : ℝ) * (n : ℝ) + (q : ℝ) - (r : ℝ) ≤ (q : ℝ) * (n : ℝ) + (r : ℝ) := by
        have : (q : ℝ) ≤ (2 : ℝ) * (r : ℝ) := by exact_mod_cast (show q ≤ 2 * r by omega)
        linarith
      exact sub_nonpos.mpr (one_div_le_one_div_of_le h1 h2)
    have hcongr : (∫ x in (0 : ℝ)..1, ‖cotSeriesTerm q r n x‖) =
        ∫ x in (0 : ℝ)..1, -(cotSeriesTerm q r n x) := by
      apply intervalIntegral.integral_congr
      intro x hx
      rw [Set.uIcc_of_le hab] at hx
      exact Real.norm_of_nonpos (hnp x hx)
    rw [hcongr, intervalIntegral.integral_neg, cotSeriesTerm_integral q r n hr hrq,
      Real.norm_of_nonpos hcn]

private lemma cotCoeff_norm_summable (q r : ℕ) (hr : 0 < r) (hrq : r < q) :
    Summable (fun n : ℕ => ‖cotCoeff q r n‖) := by
  have hs := (hasSum_cotCoeff q r hr hrq).summable
  by_cases hle : 2 * r ≤ q
  · refine hs.congr (fun n => ?_)
    have hcn : 0 ≤ cotCoeff q r n := by
      unfold cotCoeff
      have h1 : (0 : ℝ) < (q : ℝ) * (n : ℝ) + (r : ℝ) := by positivity
      have h2 : (q : ℝ) * (n : ℝ) + (r : ℝ) ≤ (q : ℝ) * (n : ℝ) + (q : ℝ) - (r : ℝ) := by
        have : (2 : ℝ) * (r : ℝ) ≤ (q : ℝ) := by exact_mod_cast hle
        linarith
      exact sub_nonneg.mpr (one_div_le_one_div_of_le h1 h2)
    exact (Real.norm_of_nonneg hcn).symm
  · refine hs.neg.congr (fun n => ?_)
    have hcn : cotCoeff q r n ≤ 0 := by
      unfold cotCoeff
      have h1 : (0 : ℝ) < (q : ℝ) * (n : ℝ) + (q : ℝ) - (r : ℝ) := by
        have : (r : ℝ) < (q : ℝ) := by exact_mod_cast hrq
        nlinarith [show (0 : ℝ) ≤ (q : ℝ) * (n : ℝ) by positivity]
      have h2 : (q : ℝ) * (n : ℝ) + (q : ℝ) - (r : ℝ) ≤ (q : ℝ) * (n : ℝ) + (r : ℝ) := by
        have : (q : ℝ) ≤ (2 : ℝ) * (r : ℝ) := by exact_mod_cast (show q ≤ 2 * r by omega)
        linarith
      exact sub_nonpos.mpr (one_div_le_one_div_of_le h1 h2)
    exact (Real.norm_of_nonpos hcn).symm

private lemma cotKernel_integrable (q r : ℕ) (hr : 0 < r) (hrq : r < q) :
    IntervalIntegrable (cotKernel q r) volume 0 1 := by
  have hq : 0 < q := hr.trans hrq
  have hden_pos : ∀ x ∈ Icc (0 : ℝ) 1, 0 < ∑ i ∈ range q, x ^ i := by
    intro x hx
    have h0 : 0 ∈ range q := mem_range.mpr hq
    have hle : x ^ 0 ≤ ∑ i ∈ range q, x ^ i :=
      single_le_sum (fun i _ => pow_nonneg hx.1 i) h0
    simpa using lt_of_lt_of_le zero_lt_one hle
  have hgeom_eq : ∀ (n : ℕ) (x : ℝ), (1 - x) * ∑ i ∈ range n, x ^ i = 1 - x ^ n := by
    intro n x
    have h := mul_geom_sum x n
    linarith
  have hcongr_of_Ioo : ∀ g : ℝ → ℝ, ContinuousOn g (Icc 0 1) →
      (∀ x ∈ Ioo (0 : ℝ) 1, g x = cotKernel q r x) →
      IntervalIntegrable (cotKernel q r) volume 0 1 := by
    intro g hcont heq
    have hint : IntervalIntegrable g volume 0 1 :=
      hcont.intervalIntegrable_of_Icc (by norm_num)
    refine hint.congr_ae ?_
    rw [Set.uIoc_of_le (by norm_num : (0 : ℝ) ≤ 1), Filter.EventuallyEq,
      ae_restrict_iff' measurableSet_Ioc]
    have hne : ∀ᵐ x : ℝ ∂volume, x ≠ 1 := by
      rw [ae_iff]
      simp
    filter_upwards [hne] with x hx1 hxIoc
    exact heq x ⟨hxIoc.1, lt_of_le_of_ne hxIoc.2 hx1⟩
  by_cases hle : 2 * r ≤ q
  · let g : ℝ → ℝ := fun x =>
      x ^ (r - 1) * (∑ i ∈ range (q - 2 * r), x ^ i) / (∑ i ∈ range q, x ^ i)
    apply hcongr_of_Ioo g
    · apply ContinuousOn.div
      · exact ((continuous_pow _).mul
          (continuous_finsetSum _ fun i _ => continuous_pow i)).continuousOn
      · exact (continuous_finsetSum _ fun i _ => continuous_pow i).continuousOn
      · intro x hx; exact (hden_pos x hx).ne'
    · intro x hx
      unfold cotKernel
      dsimp only [g]
      have h1x : 1 - x ≠ 0 := by linarith [hx.2]
      have hden0 : (∑ i ∈ range q, x ^ i) ≠ 0 := (hden_pos x ⟨hx.1.le, hx.2.le⟩).ne'
      have hxq0 : 1 - x ^ q ≠ 0 := by
        rw [← hgeom_eq q x]; exact mul_ne_zero h1x hden0
      rw [div_eq_div_iff hden0 hxq0]
      have hexp : r - 1 + (q - 2 * r) = q - r - 1 := by omega
      have hnum : x ^ (r - 1) - x ^ (q - r - 1) = x ^ (r - 1) * (1 - x ^ (q - 2 * r)) := by
        rw [mul_sub, mul_one, ← pow_add, hexp]
      rw [hnum, ← hgeom_eq q x, ← hgeom_eq (q - 2 * r) x]
      ring
  · let g : ℝ → ℝ := fun x =>
      -(x ^ (q - r - 1) * (∑ i ∈ range (2 * r - q), x ^ i)) / (∑ i ∈ range q, x ^ i)
    apply hcongr_of_Ioo g
    · apply ContinuousOn.div
      · exact (((continuous_pow _).mul
          (continuous_finsetSum _ fun i _ => continuous_pow i)).neg).continuousOn
      · exact (continuous_finsetSum _ fun i _ => continuous_pow i).continuousOn
      · intro x hx; exact (hden_pos x hx).ne'
    · intro x hx
      unfold cotKernel
      dsimp only [g]
      have h1x : 1 - x ≠ 0 := by linarith [hx.2]
      have hden0 : (∑ i ∈ range q, x ^ i) ≠ 0 := (hden_pos x ⟨hx.1.le, hx.2.le⟩).ne'
      have hxq0 : 1 - x ^ q ≠ 0 := by
        rw [← hgeom_eq q x]; exact mul_ne_zero h1x hden0
      rw [div_eq_div_iff hden0 hxq0]
      have hexp : q - r - 1 + (2 * r - q) = r - 1 := by omega
      have hnum : x ^ (r - 1) - x ^ (q - r - 1) = -(x ^ (q - r - 1) * (1 - x ^ (2 * r - q))) := by
        rw [mul_sub, mul_one, ← pow_add, hexp]
        ring
      rw [hnum, ← hgeom_eq q x, ← hgeom_eq (2 * r - q) x]
      ring

private lemma cotKernel_int_eq_cot (q r : ℕ) (hr : 0 < r) (hrq : r < q) :
    (∫ x in (0 : ℝ)..1, cotKernel q r x) =
      (Real.pi / (q : ℝ)) * Real.cot (Real.pi * (r : ℝ) / (q : ℝ)) := by
  let μ : Measure ℝ := volume.restrict (Ioc (0 : ℝ) 1)
  have hab : (0 : ℝ) ≤ 1 := by norm_num
  have hF : ∀ n : ℕ, Integrable (cotSeriesTerm q r n) μ := by
    intro n
    have hc : Continuous (cotSeriesTerm q r n) :=
      (continuous_pow _).sub (continuous_pow _)
    exact (hc.intervalIntegrable 0 1).1
  have hI : ∀ n : ℕ, (∫ x, cotSeriesTerm q r n x ∂μ) = cotCoeff q r n := by
    intro n
    rw [show (∫ x, cotSeriesTerm q r n x ∂μ) = (∫ x in (0 : ℝ)..1, cotSeriesTerm q r n x) from
      (intervalIntegral.integral_of_le hab).symm]
    exact cotSeriesTerm_integral q r n hr hrq
  have hN : ∀ n : ℕ, (∫ x, ‖cotSeriesTerm q r n x‖ ∂μ) = ‖cotCoeff q r n‖ := by
    intro n
    rw [show (∫ x, ‖cotSeriesTerm q r n x‖ ∂μ) = (∫ x in (0 : ℝ)..1, ‖cotSeriesTerm q r n x‖) from
      (intervalIntegral.integral_of_le hab).symm]
    exact cotSeriesTerm_norm_integral q r n hr hrq
  have hsum_norm : Summable (fun n : ℕ => ∫ x, ‖cotSeriesTerm q r n x‖ ∂μ) := by
    simpa only [hN] using cotCoeff_norm_summable q r hr hrq
  have htsum := hasSum_integral_of_summable_integral_norm hF hsum_norm
  have hhas : HasSum (cotCoeff q r) (∫ x, (∑' n : ℕ, cotSeriesTerm q r n x) ∂μ) :=
    htsum.congr_fun (fun n => (hI n).symm)
  calc
    (∫ x in (0 : ℝ)..1, cotKernel q r x)
        = ∫ x in (0 : ℝ)..1, (∑' n : ℕ, cotSeriesTerm q r n x) := by
          apply intervalIntegral.integral_congr_Ioo_of_le hab
          intro x hx
          exact (cotSeriesTerm_hasSum q r hr hrq hx.1 hx.2).tsum_eq.symm
    _ = ∫ x, (∑' n : ℕ, cotSeriesTerm q r n x) ∂μ := intervalIntegral.integral_of_le hab
    _ = (Real.pi / (q : ℝ)) * Real.cot (Real.pi * (r : ℝ) / (q : ℝ)) :=
          hhas.unique (hasSum_cotCoeff q r hr hrq)

private def res (m k b s : ℕ) : ℕ := (k * s + b) % m
private def quo (m k b s : ℕ) : ℕ := (k * s + b) / m

private lemma res_lt (m k b s : ℕ) (hm : 0 < m) : res m k b s < m := Nat.mod_lt _ hm

private lemma res_succ (m k b s : ℕ) (hm : 0 < m) (hk : k < m) :
    res m k b (s + 1) =
      if m ≤ res m k b s + k then res m k b s + k - m else res m k b s + k := by
  have he : res m k b (s + 1) = (res m k b s + k) % m := by
    unfold res
    rw [show k * (s + 1) + b = (k * s + b) + k by ring, Nat.add_mod, Nat.mod_eq_of_lt hk]
  have hr := res_lt m k b s hm
  rw [he]
  split_ifs with hw
  · rw [Nat.mod_eq_sub_mod hw, Nat.mod_eq_of_lt (by omega)]
  · exact Nat.mod_eq_of_lt (by omega)

private lemma quo_succ (m k b s : ℕ) (hm : 0 < m) (hk : k < m) :
    quo m k b (s + 1) = quo m k b s + if m ≤ res m k b s + k then 1 else 0 := by
  unfold quo
  rw [show k * (s + 1) + b = (k * s + b) + k by ring]
  split_ifs with hw
  · have hc : m ≤ (k * s + b) % m + k % m := by
      simpa only [res, Nat.mod_eq_of_lt hk] using hw
    rw [Nat.add_div_eq_of_le_mod_add_mod hc hm, Nat.div_eq_of_lt hk]
  · have hc : (k * s + b) % m + k % m < m := by
      simp only [Nat.mod_eq_of_lt hk]
      change res m k b s + k < m
      omega
    rw [Nat.add_div_eq_of_add_mod_lt hc, Nat.div_eq_of_lt hk]

private lemma sum_wrap_eq_Ico (m k b : ℕ) (hm : 0 < m) (hk : k < m) (F : ℕ → ℝ) (N : ℕ) :
    (∑ s ∈ range N, if m ≤ res m k b s + k then F (quo m k b s) else 0) =
      ∑ j ∈ Ico (quo m k b 0) (quo m k b N), F j := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [sum_range_succ, ih, quo_succ m k b N hm hk]
    have hle : quo m k b 0 ≤ quo m k b N := by
      unfold quo
      exact Nat.div_le_div_right (by omega)
    split_ifs with hw
    · rw [sum_Ico_succ_top hle]
    · simp

private def sumPos (y : ℝ) (m k b N : ℕ) : ℝ := ∑ s ∈ range N, y ^ (res m k b s)
private def sumNeg (y : ℝ) (m k b N : ℕ) : ℝ := ∑ s ∈ range N, y ^ (m - 1 - res m k b s)
private def wrapNext (y : ℝ) (m k b N : ℕ) : ℝ :=
  ∑ s ∈ range N, if m ≤ res m k b s + k then y ^ (res m k b (s + 1)) else 0
private def wrapPrev (y : ℝ) (m k b N : ℕ) : ℝ :=
  ∑ s ∈ range N, if m ≤ res m k b s + k then y ^ (m - 1 - res m k b s) else 0

private lemma sumPos_mul (y : ℝ) (m k b : ℕ) (hm : 0 < m) (hk : k < m) (N : ℕ) :
    sumPos y m k b N * (1 - y ^ k) =
      y ^ (res m k b 0) - y ^ (res m k b N) + (1 - y ^ m) * wrapNext y m k b N := by
  induction N with
  | zero => simp [sumPos, wrapNext]
  | succ N ih =>
    have hstep : y ^ (res m k b N) * (1 - y ^ k) =
        y ^ (res m k b N) - y ^ (res m k b (N + 1)) +
          (1 - y ^ m) * (if m ≤ res m k b N + k then y ^ (res m k b (N + 1)) else 0) := by
      by_cases hw : m ≤ res m k b N + k
      · rw [if_pos hw]
        have he : res m k b N + k = m + res m k b (N + 1) := by
          rw [res_succ m k b N hm hk, if_pos hw]; omega
        have hp : y ^ (res m k b N) * y ^ k = y ^ m * y ^ (res m k b (N + 1)) := by
          rw [← pow_add, he, pow_add]
        calc
          y ^ (res m k b N) * (1 - y ^ k) = y ^ (res m k b N) - y ^ (res m k b N) * y ^ k := by ring
          _ = y ^ (res m k b N) - y ^ m * y ^ (res m k b (N + 1)) := by rw [hp]
          _ = _ := by ring
      · rw [if_neg hw, mul_zero, add_zero, res_succ m k b N hm hk, if_neg hw, pow_add]
        ring
    unfold sumPos wrapNext at ih ⊢
    rw [sum_range_succ, sum_range_succ]
    calc
      (∑ s ∈ range N, y ^ res m k b s + y ^ res m k b N) * (1 - y ^ k)
          = (∑ s ∈ range N, y ^ res m k b s) * (1 - y ^ k) + y ^ res m k b N * (1 - y ^ k) := by ring
      _ = _ := by rw [ih, hstep]; ring

private lemma sumNeg_mul (y : ℝ) (m k b : ℕ) (hm : 0 < m) (hk : k < m) (N : ℕ) :
    sumNeg y m k b N * (1 - y ^ k) =
      y ^ k * (y ^ (m - 1 - res m k b N) - y ^ (m - 1 - res m k b 0)) +
        (1 - y ^ m) * wrapPrev y m k b N := by
  induction N with
  | zero => simp [sumNeg, wrapPrev]
  | succ N ih =>
    have hstep : y ^ (m - 1 - res m k b N) * (1 - y ^ k) =
        y ^ k * (y ^ (m - 1 - res m k b (N + 1)) - y ^ (m - 1 - res m k b N)) +
          (1 - y ^ m) * (if m ≤ res m k b N + k then y ^ (m - 1 - res m k b N) else 0) := by
      have hr := res_lt m k b N hm
      have hnext := res_succ m k b N hm hk
      by_cases hw : m ≤ res m k b N + k
      · rw [if_pos hw] at hnext ⊢
        have he : k + (m - 1 - res m k b (N + 1)) = m + (m - 1 - res m k b N) := by omega
        have hp : y ^ k * y ^ (m - 1 - res m k b (N + 1)) = y ^ m * y ^ (m - 1 - res m k b N) := by
          rw [← pow_add, he, pow_add]
        calc
          y ^ (m - 1 - res m k b N) * (1 - y ^ k)
              = y ^ m * y ^ (m - 1 - res m k b N) - y ^ k * y ^ (m - 1 - res m k b N) +
                (1 - y ^ m) * y ^ (m - 1 - res m k b N) := by ring
          _ = _ := by rw [← hp]; ring
      · rw [if_neg hw] at hnext ⊢
        have he : k + (m - 1 - res m k b (N + 1)) = m - 1 - res m k b N := by omega
        have hp : y ^ k * y ^ (m - 1 - res m k b (N + 1)) = y ^ (m - 1 - res m k b N) := by
          rw [← pow_add, he]
        rw [mul_zero, add_zero, mul_sub (y ^ k), hp]
        ring
    unfold sumNeg wrapPrev at ih ⊢
    rw [sum_range_succ, sum_range_succ]
    calc
      (∑ s ∈ range N, y ^ (m - 1 - res m k b s) + y ^ (m - 1 - res m k b N)) * (1 - y ^ k)
          = (∑ s ∈ range N, y ^ (m - 1 - res m k b s)) * (1 - y ^ k) +
              y ^ (m - 1 - res m k b N) * (1 - y ^ k) := by ring
      _ = _ := by rw [ih, hstep]; ring

private lemma wrap_values (M K s : ℕ) (hKM : K < M)
    (hw : 2 * M + 1 ≤ res (2 * M + 1) (2 * K + 1) K s + (2 * K + 1)) :
    (2 * M + 1) - 1 - res (2 * M + 1) (2 * K + 1) K s =
      ((2 * M + 1) * (quo (2 * M + 1) (2 * K + 1) K s + 1) + K) % (2 * K + 1) ∧
    res (2 * M + 1) (2 * K + 1) K (s + 1) =
      (2 * K + 1) - 1 -
        ((2 * M + 1) * (quo (2 * M + 1) (2 * K + 1) K s + 1) + K) % (2 * K + 1) := by
  set m := 2 * M + 1
  set k := 2 * K + 1
  have hm : 0 < m := by omega
  have hk : k < m := by omega
  have hr := res_lt m k K s hm
  have hnext := res_succ m k K s hm hk
  rw [if_pos hw] at hnext
  have hqnext := quo_succ m k K s hm hk
  rw [if_pos hw] at hqnext
  have hdiv : res m k K (s + 1) + m * quo m k K (s + 1) = k * (s + 1) + K :=
    Nat.mod_add_div _ _
  rw [hqnext] at hdiv
  have hprev_lt : m - 1 - res m k K s < k := by omega
  have hmod_eq : m * (quo m k K s + 1) + K =
      k * (s + 1) + (m - 1 - res m k K s) := by
    have hk2 : k = 2 * K + 1 := rfl
    omega
  have hmod : (m * (quo m k K s + 1) + K) % k = m - 1 - res m k K s := by
    rw [hmod_eq, Nat.mul_add_mod, Nat.mod_eq_of_lt hprev_lt]
  refine ⟨hmod.symm, ?_⟩
  rw [hmod, hnext]
  omega

private lemma poly_reciprocity (y : ℝ) (M K : ℕ) (hKM : K < M) :
    let m := 2 * M + 1
    let k := 2 * K + 1
    (sumPos y m k K M - sumNeg y m k K M) * (1 - y ^ k) +
      (∑ j ∈ range K,
        (y ^ ((m * (j + 1) + K) % k) - y ^ (k - 1 - (m * (j + 1) + K) % k))) * (1 - y ^ m) =
      y ^ K * (1 - y ^ (M - K)) * (1 - y ^ (M + K + 1)) := by
  dsimp only
  set m := 2 * M + 1
  set k := 2 * K + 1
  have hm : 0 < m := by omega
  have hk : k < m := by omega
  have hP := sumPos_mul y m k K hm hk M
  have hQ := sumNeg_mul y m k K hm hk M
  have hr0 : res m k K 0 = K := by
    unfold res; simp [Nat.mod_eq_of_lt (show K < m by omega)]
  have hq0 : quo m k K 0 = 0 := by
    unfold quo; simp [Nat.div_eq_of_lt (show K < m by omega)]
  have hMk : k * M + K = m * K + M := by dsimp [m, k]; ring
  have hrM : res m k K M = M := by
    unfold res; rw [hMk, Nat.mul_add_mod, Nat.mod_eq_of_lt (show M < m by omega)]
  have hqM : quo m k K M = K := by
    unfold quo; rw [hMk, Nat.mul_add_div hm, Nat.div_eq_of_lt (show M < m by omega), add_zero]
  have hWP : wrapPrev y m k K M = ∑ j ∈ range K, y ^ ((m * (j + 1) + K) % k) := by
    unfold wrapPrev
    have hcongr : (∑ s ∈ range M, if m ≤ res m k K s + k then y ^ (m - 1 - res m k K s) else 0) =
        ∑ s ∈ range M, if m ≤ res m k K s + k then
          y ^ ((m * (quo m k K s + 1) + K) % k) else 0 := by
      apply sum_congr rfl
      intro s _
      split_ifs with hw
      · rw [(wrap_values M K s hKM hw).1]
      · rfl
    rw [hcongr, sum_wrap_eq_Ico m k K hm hk (fun j => y ^ ((m * (j + 1) + K) % k)) M, hq0, hqM,
      Nat.Ico_zero_eq_range]
  have hWN : wrapNext y m k K M = ∑ j ∈ range K, y ^ (k - 1 - (m * (j + 1) + K) % k) := by
    unfold wrapNext
    have hcongr : (∑ s ∈ range M, if m ≤ res m k K s + k then y ^ (res m k K (s + 1)) else 0) =
        ∑ s ∈ range M, if m ≤ res m k K s + k then
          y ^ (k - 1 - (m * (quo m k K s + 1) + K) % k) else 0 := by
      apply sum_congr rfl
      intro s _
      split_ifs with hw
      · rw [(wrap_values M K s hKM hw).2]
      · rfl
    rw [hcongr, sum_wrap_eq_Ico m k K hm hk (fun j => y ^ (k - 1 - (m * (j + 1) + K) % k)) M,
      hq0, hqM, Nat.Ico_zero_eq_range]
  rw [hr0, hrM] at hP hQ
  have hdiff : (∑ j ∈ range K,
      (y ^ ((m * (j + 1) + K) % k) - y ^ (k - 1 - (m * (j + 1) + K) % k))) =
      wrapPrev y m k K M - wrapNext y m k K M := by
    rw [sum_sub_distrib, hWP, hWN]
  have hpow1 : y ^ k * y ^ (m - 1 - M) = y ^ K * y ^ (M + K + 1) := by
    rw [← pow_add, ← pow_add]; congr 1; omega
  have hpow2 : y ^ k * y ^ (m - 1 - K) = y ^ M * y ^ (M + K + 1) := by
    rw [← pow_add, ← pow_add]; congr 1; omega
  have hpow3 : y ^ K * y ^ (M - K) = y ^ M := by
    rw [← pow_add]; congr 1; omega
  rw [hdiff, sub_mul, hP, hQ, mul_sub, hpow1, hpow2]
  calc
    y ^ K - y ^ M + (1 - y ^ m) * wrapNext y m k K M -
        (y ^ K * y ^ (M + K + 1) - y ^ M * y ^ (M + K + 1) + (1 - y ^ m) * wrapPrev y m k K M) +
        (wrapPrev y m k K M - wrapNext y m k K M) * (1 - y ^ m)
        = y ^ K - y ^ M - y ^ K * y ^ (M + K + 1) + y ^ M * y ^ (M + K + 1) := by ring
    _ = y ^ K - y ^ K * y ^ (M - K) - y ^ K * y ^ (M + K + 1) +
          (y ^ K * y ^ (M - K)) * y ^ (M + K + 1) := by rw [hpow3]
    _ = y ^ K * (1 - y ^ (M - K)) * (1 - y ^ (M + K + 1)) := by ring

private lemma cot_add_nat_mul_pi (x : ℝ) (n : ℕ) :
    Real.cot (x + (n : ℝ) * Real.pi) = Real.cot x := by
  rw [← Real.tan_inv_eq_cot, Real.tan_add_nat_mul_pi, Real.tan_inv_eq_cot]

private lemma cot_add_pi_div_two (x : ℝ) :
    Real.cot (x + Real.pi / 2) = -Real.tan x := by
  rw [Real.cot_eq_cos_div_sin, Real.cos_add_pi_div_two, Real.sin_add_pi_div_two,
    Real.tan_eq_sin_div_cos, neg_div]

private lemma cot_mod_nat (N q : ℕ) (hq : 0 < q) :
    Real.cot (Real.pi * (N : ℝ) / (q : ℝ)) = Real.cot (Real.pi * ((N % q : ℕ) : ℝ) / (q : ℝ)) := by
  have hqR : (q : ℝ) ≠ 0 := by exact_mod_cast hq.ne'
  have hcast : (N : ℝ) = ((N % q : ℕ) : ℝ) + (q : ℝ) * ((N / q : ℕ) : ℝ) := by
    exact_mod_cast (Nat.mod_add_div N q).symm
  have harg : Real.pi * (N : ℝ) / (q : ℝ) =
      Real.pi * ((N % q : ℕ) : ℝ) / (q : ℝ) + ((N / q : ℕ) : ℝ) * Real.pi := by
    rw [hcast]; field_simp [hqR]
  rw [harg, cot_add_nat_mul_pi]

private lemma odd_mod_two_mul (v m : ℕ) (hm : 0 < m) :
    (2 * v + 1) % (2 * m) = 2 * (v % m) + 1 := by
  have hr : v % m < m := Nat.mod_lt v hm
  have he : 2 * v + 1 = (2 * (v % m) + 1) + (2 * m) * (v / m) := by
    calc
      2 * v + 1 = 2 * (v % m + m * (v / m)) + 1 := by rw [Nat.mod_add_div]
      _ = (2 * (v % m) + 1) + (2 * m) * (v / m) := by ring
  rw [he, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]

private lemma cotKernel_sq (m t : ℕ) (ht : t < m) (x : ℝ) :
    cotKernel (2 * m) (2 * t + 1) x = ((x ^ 2) ^ t - (x ^ 2) ^ (m - 1 - t)) / (1 - (x ^ 2) ^ m) := by
  unfold cotKernel
  have e1 : 2 * t + 1 - 1 = 2 * t := by omega
  have e2 : 2 * m - (2 * t + 1) - 1 = 2 * (m - 1 - t) := by omega
  rw [e1, e2, pow_mul, pow_mul, pow_mul]

private lemma cot_tan_reciprocity (M K : ℕ) (hKM : K < M) :
    ∑ s ∈ range M,
      Real.cot (Real.pi * (((2 * K + 1) * (2 * s + 1) : ℕ) : ℝ) / (2 * ((2 * M + 1 : ℕ) : ℝ))) =
    (((2 * M + 1 : ℕ) : ℝ) / ((2 * K + 1 : ℕ) : ℝ)) *
      (∑ j ∈ range K,
        Real.tan (Real.pi * ((2 * M + 1 : ℕ) : ℝ) * ((j + 1 : ℕ) : ℝ) / ((2 * K + 1 : ℕ) : ℝ))) +
    ((2 * ((2 * M + 1 : ℕ) : ℝ)) / Real.pi) *
      ∫ x in (0 : ℝ)..1,
        (x ^ 2) ^ K * (1 - (x ^ 2) ^ (M - K)) * (1 - (x ^ 2) ^ (M + K + 1)) /
          ((1 - (x ^ 2) ^ (2 * M + 1)) * (1 - (x ^ 2) ^ (2 * K + 1))) := by
  set m := 2 * M + 1
  set k := 2 * K + 1
  have hm : 0 < m := by omega
  have hk : 0 < k := by omega
  let f1 : ℝ → ℝ := fun x => ∑ s ∈ range M, cotKernel (2 * m) (2 * res m k K s + 1) x
  let f2 : ℝ → ℝ := fun x => ∑ j ∈ range K, cotKernel (2 * k) (2 * ((m * (j + 1) + K) % k) + 1) x
  let g : ℝ → ℝ := fun x =>
    (x ^ 2) ^ K * (1 - (x ^ 2) ^ (M - K)) * (1 - (x ^ 2) ^ (M + K + 1)) /
      ((1 - (x ^ 2) ^ m) * (1 - (x ^ 2) ^ k))
  have hf1_int : IntervalIntegrable f1 volume 0 1 := by
    have hf1_eq : f1 = ∑ s ∈ range M, cotKernel (2 * m) (2 * res m k K s + 1) := by
      funext x; simp only [f1, Finset.sum_apply]
    rw [hf1_eq]
    exact IntervalIntegrable.sum (range M) fun s _ =>
      have hr := res_lt m k K s hm
      cotKernel_integrable (2 * m) (2 * res m k K s + 1) (by omega) (by omega)
  have hf2_int : IntervalIntegrable f2 volume 0 1 := by
    have hf2_eq : f2 = ∑ j ∈ range K, cotKernel (2 * k) (2 * ((m * (j + 1) + K) % k) + 1) := by
      funext x; simp only [f2, Finset.sum_apply]
    rw [hf2_eq]
    exact IntervalIntegrable.sum (range K) fun j _ =>
      have hu := Nat.mod_lt (m * (j + 1) + K) hk
      cotKernel_integrable (2 * k) (2 * ((m * (j + 1) + K) % k) + 1) (by omega) (by omega)
  have hpt : ∀ x ∈ Ioo (0 : ℝ) 1, f1 x + f2 x = g x := by
    intro x hx
    have hx2_nn : 0 ≤ x ^ 2 := sq_nonneg x
    have hx2_lt : x ^ 2 < 1 := by nlinarith [hx.1, hx.2]
    have hdm : 1 - (x ^ 2) ^ m ≠ 0 := ne_of_gt (sub_pos.mpr (pow_lt_one₀ hx2_nn hx2_lt hm.ne'))
    have hdk : 1 - (x ^ 2) ^ k ≠ 0 := ne_of_gt (sub_pos.mpr (pow_lt_one₀ hx2_nn hx2_lt hk.ne'))
    have h1 : f1 x = (sumPos (x ^ 2) m k K M - sumNeg (x ^ 2) m k K M) / (1 - (x ^ 2) ^ m) := by
      dsimp only [f1]
      unfold sumPos sumNeg
      rw [← sum_sub_distrib, sum_div]
      apply sum_congr rfl
      intro s _
      exact cotKernel_sq m (res m k K s) (res_lt m k K s hm) x
    have h2 : f2 x = (∑ j ∈ range K,
        ((x ^ 2) ^ ((m * (j + 1) + K) % k) - (x ^ 2) ^ (k - 1 - (m * (j + 1) + K) % k))) /
          (1 - (x ^ 2) ^ k) := by
      dsimp only [f2]
      rw [sum_div]
      apply sum_congr rfl
      intro j _
      exact cotKernel_sq k ((m * (j + 1) + K) % k) (Nat.mod_lt _ hk) x
    rw [h1, h2]
    dsimp only [g]
    have hpoly := poly_reciprocity (x ^ 2) M K hKM
    dsimp only at hpoly
    rw [div_add_div _ _ hdm hdk, div_eq_div_iff (mul_ne_zero hdm hdk) (mul_ne_zero hdm hdk)]
    have hpoly' : (sumPos (x ^ 2) m k K M - sumNeg (x ^ 2) m k K M) * (1 - (x ^ 2) ^ k) +
        (1 - (x ^ 2) ^ m) * ∑ j ∈ range K,
          ((x ^ 2) ^ ((m * (j + 1) + K) % k) - (x ^ 2) ^ (k - 1 - (m * (j + 1) + K) % k)) =
        (x ^ 2) ^ K * (1 - (x ^ 2) ^ (M - K)) * (1 - (x ^ 2) ^ (M + K + 1)) := by
      rw [mul_comm (1 - (x ^ 2) ^ m)]
      exact hpoly
    rw [hpoly']
  have hint_eq : (∫ x in (0 : ℝ)..1, f1 x) + (∫ x in (0 : ℝ)..1, f2 x) =
      ∫ x in (0 : ℝ)..1, g x := by
    rw [← intervalIntegral.integral_add hf1_int hf2_int]
    exact intervalIntegral.integral_congr_Ioo_of_le (by norm_num) hpt
  have hint1 : (∫ x in (0 : ℝ)..1, f1 x) =
      (Real.pi / (2 * (m : ℝ))) *
        ∑ s ∈ range M,
          Real.cot (Real.pi * (((2 * K + 1) * (2 * s + 1) : ℕ) : ℝ) / (2 * (m : ℝ))) := by
    dsimp only [f1]
    rw [intervalIntegral.integral_finsetSum]
    · rw [mul_sum]
      apply sum_congr rfl
      intro s _
      have hr := res_lt m k K s hm
      rw [cotKernel_int_eq_cot (2 * m) (2 * res m k K s + 1) (by omega) (by omega)]
      have hmod := cot_mod_nat (k * (2 * s + 1)) (2 * m) (by omega)
      have harg : (k * (2 * s + 1)) % (2 * m) = 2 * res m k K s + 1 := by
        have he : k * (2 * s + 1) = 2 * (k * s + K) + 1 := by dsimp [k]; ring
        rw [he, odd_mod_two_mul (k * s + K) m hm]; rfl
      rw [harg] at hmod
      push_cast at hmod ⊢
      rw [← hmod]
      dsimp only [k]
      push_cast
      rfl
    · intro s _
      have hr := res_lt m k K s hm
      exact cotKernel_integrable (2 * m) (2 * res m k K s + 1) (by omega) (by omega)
  have hint2 : (∫ x in (0 : ℝ)..1, f2 x) =
      -(Real.pi / (2 * (k : ℝ))) *
        ∑ j ∈ range K,
          Real.tan (Real.pi * (m : ℝ) * ((j + 1 : ℕ) : ℝ) / (k : ℝ)) := by
    dsimp only [f2]
    rw [intervalIntegral.integral_finsetSum]
    · rw [mul_sum]
      apply sum_congr rfl
      intro j _
      have hu := Nat.mod_lt (m * (j + 1) + K) hk
      rw [cotKernel_int_eq_cot (2 * k) (2 * ((m * (j + 1) + K) % k) + 1) (by omega) (by omega)]
      have hmod := cot_mod_nat (2 * m * (j + 1) + k) (2 * k) (by omega)
      have harg : (2 * m * (j + 1) + k) % (2 * k) = 2 * ((m * (j + 1) + K) % k) + 1 := by
        have he : 2 * m * (j + 1) + k = 2 * (m * (j + 1) + K) + 1 := by dsimp [k]; ring
        rw [he, odd_mod_two_mul (m * (j + 1) + K) k hk]
      rw [harg] at hmod
      have hshift : Real.pi * ((2 * m * (j + 1) + k : ℕ) : ℝ) / ((2 * k : ℕ) : ℝ) =
          Real.pi * (m : ℝ) * ((j + 1 : ℕ) : ℝ) / (k : ℝ) + Real.pi / 2 := by
        have hkR : (k : ℝ) ≠ 0 := by positivity
        push_cast
        field_simp [hkR]
      rw [← hmod, hshift, cot_add_pi_div_two]
      push_cast
      ring
    · intro j _
      have hu := Nat.mod_lt (m * (j + 1) + K) hk
      exact cotKernel_integrable (2 * k) (2 * ((m * (j + 1) + K) % k) + 1) (by omega) (by omega)
  rw [hint1, hint2] at hint_eq
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  have hmR : (m : ℝ) ≠ 0 := by positivity
  have hkR : (k : ℝ) ≠ 0 := by positivity
  have hscale := congrArg (fun t => (2 * (m : ℝ) / Real.pi) * t) hint_eq
  have hL : (2 * (m : ℝ) / Real.pi) *
      ((Real.pi / (2 * (m : ℝ))) *
          (∑ s ∈ range M,
            Real.cot (Real.pi * (((2 * K + 1) * (2 * s + 1) : ℕ) : ℝ) / (2 * (m : ℝ)))) +
        -(Real.pi / (2 * (k : ℝ))) *
          (∑ j ∈ range K, Real.tan (Real.pi * (m : ℝ) * ((j + 1 : ℕ) : ℝ) / (k : ℝ)))) =
      (∑ s ∈ range M,
        Real.cot (Real.pi * (((2 * K + 1) * (2 * s + 1) : ℕ) : ℝ) / (2 * (m : ℝ)))) -
      ((m : ℝ) / (k : ℝ)) *
        (∑ j ∈ range K, Real.tan (Real.pi * (m : ℝ) * ((j + 1 : ℕ) : ℝ) / (k : ℝ))) := by
    field_simp [hpi, hmR, hkR]
    ring
  rw [hL] at hscale
  linarith

end Reciprocity

theorem main : H1 → H2 → H3 → OMA.R_Arxiv_2501_03234_conjecture_4_3_R1_H2_R1.H2 := by
  intro h1 h2 h3 M hp hM
  have h1M := h1 M hM
  have h2M := h2 M hp hM
  have h3M := h3 M hp hM
  have hmR : ((2 * M + 1 : ℕ) : ℝ) ≠ 0 := by positivity
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  have hdecomp :
      (2 / ((2 * M + 1 : ℕ) : ℝ)) *
        ∑ K ∈ Ico 1 M,
          Real.cot (Real.pi * ((2 * K + 1 : ℕ) : ℝ) / (2 * ((2 * M + 1 : ℕ) : ℝ))) *
          ∑ s ∈ range M,
            Real.cot (Real.pi * (((2 * K + 1) * (2 * s + 1) : ℕ) : ℝ) /
              (2 * ((2 * M + 1 : ℕ) : ℝ))) =
      2 *
        (∑ K ∈ Ico 1 M,
          (Real.cot (Real.pi * ((2 * K + 1 : ℕ) : ℝ) / (2 * ((2 * M + 1 : ℕ) : ℝ))) /
            ((2 * K + 1 : ℕ) : ℝ)) *
          ∑ j ∈ range K,
            Real.tan (Real.pi * ((2 * M + 1 : ℕ) : ℝ) * ((j + 1 : ℕ) : ℝ) /
              ((2 * K + 1 : ℕ) : ℝ))) +
      (4 / Real.pi) *
        ∑ K ∈ Ico 1 M,
          Real.cot (Real.pi * ((2 * K + 1 : ℕ) : ℝ) / (2 * ((2 * M + 1 : ℕ) : ℝ))) *
          ∫ x in (0 : ℝ)..1,
            (x ^ 2) ^ K * (1 - (x ^ 2) ^ (M - K)) * (1 - (x ^ 2) ^ (M + K + 1)) /
              ((1 - (x ^ 2) ^ (2 * M + 1)) * (1 - (x ^ 2) ^ (2 * K + 1))) := by
    rw [mul_sum, mul_sum, mul_sum, ← sum_add_distrib]
    apply sum_congr rfl
    intro K hK
    have hKM : K < M := (mem_Ico.mp hK).2
    rw [cot_tan_reciprocity M K hKM]
    have hkR : ((2 * K + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    field_simp [hmR, hkR, hpi]
    ring
  have hsplit :
      ∑ K ∈ Ico 1 M,
        (Real.cot (Real.pi * ((2 * K + 1 : ℕ) : ℝ) / (2 * ((2 * M + 1 : ℕ) : ℝ))) /
          ((2 * K + 1 : ℕ) : ℝ)) *
        ∑ j ∈ range K,
          Real.tan (Real.pi * ((2 * M + 1 : ℕ) : ℝ) * ((j + 1 : ℕ) : ℝ) /
            ((2 * K + 1 : ℕ) : ℝ)) =
      (∑ K ∈ Ico 1 7,
        (Real.cot (Real.pi * ((2 * K + 1 : ℕ) : ℝ) / (2 * ((2 * M + 1 : ℕ) : ℝ))) /
          ((2 * K + 1 : ℕ) : ℝ)) *
        ∑ j ∈ range K,
          Real.tan (Real.pi * ((2 * M + 1 : ℕ) : ℝ) * ((j + 1 : ℕ) : ℝ) /
            ((2 * K + 1 : ℕ) : ℝ))) +
      (∑ K ∈ Ico 7 M,
        (Real.cot (Real.pi * ((2 * K + 1 : ℕ) : ℝ) / (2 * ((2 * M + 1 : ℕ) : ℝ))) /
          ((2 * K + 1 : ℕ) : ℝ)) *
        ∑ j ∈ range K,
          Real.tan (Real.pi * ((2 * M + 1 : ℕ) : ℝ) * ((j + 1 : ℕ) : ℝ) /
            ((2 * K + 1 : ℕ) : ℝ))) :=
    (sum_Ico_consecutive _ (by omega : 1 ≤ 7) (by omega : 7 ≤ M)).symm
  rw [hdecomp, hsplit]
  linarith

end OMA.R_Arxiv_2501_03234_conjecture_4_3_R1_H2_R1_H2_R1

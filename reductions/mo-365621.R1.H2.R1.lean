import OMAReductions.R_mo_365621_R1
import Mathlib

-- Credit: @bigdegenenergy

/-!
Major-arc model-integral / exponential-sum replacement reduction for mo-365621.R1.H2.

We decompose the major-arc integral over pairwise disjoint arcs M(q, a) (1 <= q <= Q(2*n),
Q(N) = floor(N^(1/16)), half-width W(N) = Q(N) / N) into:
  H1: the elementary generating-function integral error on [-W(2*n), W(2*n)],
      norm (integral_{-W}^W v(2*n, beta)^2 e(-2*n * beta) d beta - 2*n) <= 2*n / Q(2*n) + 1,
  H2: the major-arc exponential-sum replacement error comparing S(2*n, a/q + beta)^2
      against ((moebius q / totient q) * v(2*n, beta))^2.

Inside this reduction we prove:
  1. Pairwise disjointness of the major arcs M(q, a) for N >= 16.
  2. Exact decomposition of majorIntegral as a double sum over (q, a) of shifted integrals.
  3. Exact factorization of the model major-arc sum as truncatedSingularSeries * modelInnerIntegral.
  4. Elementary bound q <= 2 * totient(q)^2 and |truncatedSingularSeries N| <= 2 * sqrt 2 * sqrt Q.
  5. Combination of H1 and H2 into OMA.R_mo_365621_R1.H2.
-/

namespace OMA.R_mo_365621_R1_H2_R1

open OMA.S_mo_365621 Filter Asymptotics MeasureTheory
open scoped BigOperators Topology

private def arcCutoff (N : ℕ) : ℕ :=
  Nat.sqrt (Nat.sqrt (Nat.sqrt (Nat.sqrt N)))

private noncomputable def arcWidth (N : ℕ) : ℝ :=
  (arcCutoff N : ℝ) / (N : ℝ)

private noncomputable def expSum (N : ℕ) (α : ℝ) : ℂ :=
  ∑ m ∈ Finset.Icc 1 N,
    (ArithmeticFunction.vonMangoldt m : ℂ) *
      Complex.exp (2 * Real.pi * Complex.I * (m : ℂ) * (α : ℂ))

private noncomputable def geomSum (N : ℕ) (β : ℝ) : ℂ :=
  ∑ m ∈ Finset.Icc 1 N,
    Complex.exp (2 * Real.pi * Complex.I * (m : ℂ) * (β : ℂ))

private noncomputable def goldbachIntegrand (N : ℕ) (α : ℝ) : ℂ :=
  expSum N α ^ 2 * Complex.exp (-(2 * Real.pi * Complex.I * (N : ℂ) * (α : ℂ)))

private def majorArc (N q a : ℕ) : Set ℝ :=
  Set.Icc ((a : ℝ) / (q : ℝ) - arcWidth N) ((a : ℝ) / (q : ℝ) + arcWidth N)

private def majorArcs (N : ℕ) : Set ℝ :=
  ⋃ q ∈ Finset.Icc 1 (arcCutoff N),
    ⋃ a ∈ (Finset.range q).filter (fun a => Nat.Coprime a q),
      majorArc N q a

private noncomputable def majorIntegral (N : ℕ) : ℂ :=
  ∫ α in majorArcs N, goldbachIntegrand N α

private noncomputable def ramanujanSum (q N : ℕ) : ℝ :=
  ∑ a ∈ (Finset.range q).filter (fun a => Nat.Coprime a q),
    Real.cos (2 * Real.pi * (a : ℝ) * (N : ℝ) / (q : ℝ))

private noncomputable def truncatedSingularSeries (N : ℕ) : ℝ :=
  ∑ q ∈ Finset.Icc 1 (arcCutoff N),
    ((ArithmeticFunction.moebius q : ℝ) ^ 2 / (Nat.totient q : ℝ) ^ 2) * ramanujanSum q N

private noncomputable def singularSeries (N : ℕ) : ℝ :=
  2 * twinPrimeConstant *
    ∏ p ∈ N.primeFactors.filter (fun p => 2 < p), ((p : ℝ) - 1) / ((p : ℝ) - 2)

private noncomputable def modelInnerIntegral (N : ℕ) : ℂ :=
  ∫ β in Set.Icc (-arcWidth N) (arcWidth N),
    geomSum N β ^ 2 * Complex.exp (-(2 * Real.pi * Complex.I * (N : ℂ) * (β : ℂ)))

/-- Hypothesis 1: elementary generating-function integral error on [-W(2*n), W(2*n)]. -/
def H1 : Prop :=
  ∀ n : ℕ, 2 ^ 15 ≤ n →
    ‖(∫ β in Set.Icc
        (-((Nat.sqrt (Nat.sqrt (Nat.sqrt (Nat.sqrt (2 * n)))) : ℝ) / ((2 * n : ℕ) : ℝ)))
        ((Nat.sqrt (Nat.sqrt (Nat.sqrt (Nat.sqrt (2 * n)))) : ℝ) / ((2 * n : ℕ) : ℝ)),
      (∑ m ∈ Finset.Icc 1 (2 * n),
        Complex.exp (2 * Real.pi * Complex.I * (m : ℂ) * (β : ℂ))) ^ 2 *
      Complex.exp (-(2 * Real.pi * Complex.I * ((2 * n : ℕ) : ℂ) * (β : ℂ)))) -
      (((2 * n : ℕ) : ℝ) : ℂ)‖ ≤
    ((2 * n : ℕ) : ℝ) / (Nat.sqrt (Nat.sqrt (Nat.sqrt (Nat.sqrt (2 * n)))) : ℝ) + 1

/-- Hypothesis 2: major-arc exponential-sum replacement error. -/
def H2 : Prop :=
  (fun n : ℕ =>
    ∑ q ∈ Finset.Icc 1 (Nat.sqrt (Nat.sqrt (Nat.sqrt (Nat.sqrt (2 * n))))),
      ∑ a ∈ (Finset.range q).filter (fun a => Nat.Coprime a q),
        ∫ β in Set.Icc
          (-((Nat.sqrt (Nat.sqrt (Nat.sqrt (Nat.sqrt (2 * n)))) : ℝ) / ((2 * n : ℕ) : ℝ)))
          ((Nat.sqrt (Nat.sqrt (Nat.sqrt (Nat.sqrt (2 * n)))) : ℝ) / ((2 * n : ℕ) : ℝ)),
          ((∑ m ∈ Finset.Icc 1 (2 * n),
              (ArithmeticFunction.vonMangoldt m : ℂ) *
                Complex.exp (2 * Real.pi * Complex.I * (m : ℂ) * (((a : ℝ) / (q : ℝ) + β : ℝ) : ℂ))) ^ 2 -
            (((ArithmeticFunction.moebius q : ℂ) / (Nat.totient q : ℂ)) *
              ∑ m ∈ Finset.Icc 1 (2 * n),
                Complex.exp (2 * Real.pi * Complex.I * (m : ℂ) * (β : ℂ))) ^ 2) *
          Complex.exp (-(2 * Real.pi * Complex.I * ((2 * n : ℕ) : ℂ) * (((a : ℝ) / (q : ℝ) + β : ℝ) : ℂ))))
    =o[Filter.atTop]
  (fun n : ℕ =>
    (((2 * twinPrimeConstant *
      ∏ p ∈ (2 * n).primeFactors.filter (fun p => 2 < p), ((p : ℝ) - 1) / ((p : ℝ) - 2)) *
      ((2 * n : ℕ) : ℝ) : ℝ) : ℂ))

section DisjointArcs

private lemma arcCutoff_pow_four_le_sqrt (N : ℕ) : arcCutoff N ^ 4 ≤ Nat.sqrt N := by
  unfold arcCutoff
  set a1 := Nat.sqrt N
  set a2 := Nat.sqrt a1
  set a3 := Nat.sqrt a2
  set a4 := Nat.sqrt a3
  have h4 : a4 ^ 2 ≤ a3 := by simpa [sq] using Nat.sqrt_le a3
  have h3 : a3 ^ 2 ≤ a2 := by simpa [sq] using Nat.sqrt_le a2
  have h2 : a2 ≤ a1 := Nat.sqrt_le_self a1
  calc a4 ^ 4 = (a4 ^ 2) ^ 2 := by ring
    _ ≤ a3 ^ 2 := Nat.pow_le_pow_left h4 2
    _ ≤ a2 := h3
    _ ≤ a1 := h2

private lemma two_mul_arcCutoff_cube_lt (N : ℕ) (hN : 16 ≤ N) :
    2 * arcCutoff N ^ 3 < N := by
  have h4 : arcCutoff N ^ 4 ≤ Nat.sqrt N := arcCutoff_pow_four_le_sqrt N
  have h3 : arcCutoff N ^ 3 ≤ arcCutoff N ^ 4 := by
    by_cases h0 : arcCutoff N = 0
    · simp [h0]
    · exact Nat.pow_le_pow_right (Nat.pos_of_ne_zero h0) (by norm_num)
  have hsqrt_sq : (Nat.sqrt N) ^ 2 ≤ N := by simpa [sq] using Nat.sqrt_le N
  have h2sqrt : 2 * Nat.sqrt N < N := by nlinarith
  omega

private lemma majorArc_disjoint {N q₁ q₂ a₁ a₂ : ℕ} (hN : 16 ≤ N)
    (hq₁ : 1 ≤ q₁) (hq₁Q : q₁ ≤ arcCutoff N)
    (hq₂ : 1 ≤ q₂) (hq₂Q : q₂ ≤ arcCutoff N)
    (hcop₁ : Nat.Coprime a₁ q₁) (hcop₂ : Nat.Coprime a₂ q₂)
    (hne : (q₁, a₁) ≠ (q₂, a₂)) :
    Disjoint (majorArc N q₁ a₁) (majorArc N q₂ a₂) := by
  rw [Set.disjoint_left]
  intro x hx₁ hx₂
  simp only [majorArc, Set.mem_Icc] at hx₁ hx₂
  have hne_cross : (a₁ : ℤ) * (q₂ : ℤ) ≠ (a₂ : ℤ) * (q₁ : ℤ) := by
    intro heq
    have hnat : a₁ * q₂ = a₂ * q₁ := by exact_mod_cast heq
    have hd₁ : q₁ ∣ q₂ := by
      have : q₁ ∣ a₁ * q₂ := ⟨a₂, by linarith⟩
      exact hcop₁.symm.dvd_of_dvd_mul_left this
    have hd₂ : q₂ ∣ q₁ := by
      have : q₂ ∣ a₂ * q₁ := ⟨a₁, by linarith⟩
      exact hcop₂.symm.dvd_of_dvd_mul_left this
    have hqeq : q₁ = q₂ := Nat.dvd_antisymm hd₁ hd₂
    subst hqeq
    have haeq : a₁ = a₂ := Nat.eq_of_mul_eq_mul_right (by omega : 0 < q₁) hnat
    exact hne (Prod.ext rfl haeq)
  have habs_int : (1 : ℤ) ≤ |(a₁ : ℤ) * (q₂ : ℤ) - (a₂ : ℤ) * (q₁ : ℤ)| :=
    Int.one_le_abs (sub_ne_zero.mpr hne_cross)
  have habs_real : (1 : ℝ) ≤ |(a₁ : ℝ) * (q₂ : ℝ) - (a₂ : ℝ) * (q₁ : ℝ)| := by
    exact_mod_cast habs_int
  have hq₁pos : (0 : ℝ) < (q₁ : ℝ) := by positivity
  have hq₂pos : (0 : ℝ) < (q₂ : ℝ) := by positivity
  have hdiff_ge : 1 / ((q₁ : ℝ) * (q₂ : ℝ)) ≤ |(a₁ : ℝ) / (q₁ : ℝ) - (a₂ : ℝ) / (q₂ : ℝ)| := by
    have hsub : (a₁ : ℝ) / (q₁ : ℝ) - (a₂ : ℝ) / (q₂ : ℝ) =
        ((a₁ : ℝ) * (q₂ : ℝ) - (a₂ : ℝ) * (q₁ : ℝ)) / ((q₁ : ℝ) * (q₂ : ℝ)) := by
      field_simp [hq₁pos.ne', hq₂pos.ne']
    rw [hsub, abs_div, abs_of_pos (mul_pos hq₁pos hq₂pos)]
    exact div_le_div_of_nonneg_right habs_real (le_of_lt (mul_pos hq₁pos hq₂pos))
  have hdiff_le : |(a₁ : ℝ) / (q₁ : ℝ) - (a₂ : ℝ) / (q₂ : ℝ)| ≤ 2 * arcWidth N := by
    rw [abs_le]
    constructor <;> linarith
  have hQpos : (0 : ℝ) < (arcCutoff N : ℝ) := by
    have : 1 ≤ arcCutoff N := le_trans hq₁ hq₁Q
    positivity
  have hNpos : (0 : ℝ) < (N : ℝ) := by positivity
  have hq12_le : (q₁ : ℝ) * (q₂ : ℝ) ≤ (arcCutoff N : ℝ) ^ 2 := by
    have h1 : (q₁ : ℝ) ≤ (arcCutoff N : ℝ) := by exact_mod_cast hq₁Q
    have h2 : (q₂ : ℝ) ≤ (arcCutoff N : ℝ) := by exact_mod_cast hq₂Q
    nlinarith
  have hinv_ge : 1 / (arcCutoff N : ℝ) ^ 2 ≤ 1 / ((q₁ : ℝ) * (q₂ : ℝ)) :=
    one_div_le_one_div_of_le (mul_pos hq₁pos hq₂pos) hq12_le
  have h2W_lt : 2 * arcWidth N < 1 / (arcCutoff N : ℝ) ^ 2 := by
    unfold arcWidth
    rw [mul_div_assoc', div_lt_div_iff₀ hNpos (sq_pos_of_pos hQpos)]
    have hlt : (2 : ℝ) * (arcCutoff N : ℝ) ^ 3 < (N : ℝ) := by
      exact_mod_cast two_mul_arcCutoff_cube_lt N hN
    nlinarith
  linarith

private lemma majorIntegral_eq_sum (N : ℕ) (hN : 16 ≤ N) :
    majorIntegral N =
      ∑ q ∈ Finset.Icc 1 (arcCutoff N),
        ∑ a ∈ (Finset.range q).filter (fun a => Nat.Coprime a q),
          ∫ β in Set.Icc (-arcWidth N) (arcWidth N),
            goldbachIntegrand N ((a : ℝ) / (q : ℝ) + β) := by
  have hcont : Continuous (goldbachIntegrand N) := by
    unfold goldbachIntegrand expSum
    fun_prop
  have hW_nonneg : 0 ≤ arcWidth N := by unfold arcWidth; positivity
  have houter_meas : ∀ q ∈ Finset.Icc 1 (arcCutoff N),
      MeasurableSet (⋃ a ∈ (Finset.range q).filter (fun a => Nat.Coprime a q), majorArc N q a) := by
    intro q _
    exact Finset.measurableSet_biUnion _ fun _ _ => measurableSet_Icc
  have houter_disj : Set.Pairwise (Finset.Icc 1 (arcCutoff N) : Set ℕ)
      (Function.onFun Disjoint fun q => ⋃ a ∈ (Finset.range q).filter (fun a => Nat.Coprime a q), majorArc N q a) := by
    intro q₁ hq₁ q₂ hq₂ hne
    dsimp only [Function.onFun]
    rw [Set.disjoint_iUnion_left]
    intro a₁
    rw [Set.disjoint_iUnion_left]
    intro ha₁
    rw [Set.disjoint_iUnion_right]
    intro a₂
    rw [Set.disjoint_iUnion_right]
    intro ha₂
    simp only [Finset.mem_coe, Finset.mem_Icc] at hq₁ hq₂
    simp only [Finset.mem_filter, Finset.mem_range] at ha₁ ha₂
    exact majorArc_disjoint hN hq₁.1 hq₁.2 hq₂.1 hq₂.2 ha₁.2 ha₂.2 (fun h => hne (congrArg Prod.fst h))
  have houter_int : ∀ q ∈ Finset.Icc 1 (arcCutoff N),
      IntegrableOn (goldbachIntegrand N)
        (⋃ a ∈ (Finset.range q).filter (fun a => Nat.Coprime a q), majorArc N q a) volume := by
    intro q _
    refine (integrableOn_finset_iUnion).mpr fun a _ => ?_
    exact hcont.integrableOn_Icc
  unfold majorIntegral majorArcs
  rw [MeasureTheory.integral_biUnion_finset _ houter_meas houter_disj houter_int]
  refine Finset.sum_congr rfl fun q hq => ?_
  have hinner_meas : ∀ a ∈ (Finset.range q).filter (fun a => Nat.Coprime a q),
      MeasurableSet (majorArc N q a) := fun _ _ => measurableSet_Icc
  have hinner_disj : Set.Pairwise ((Finset.range q).filter (fun a => Nat.Coprime a q) : Set ℕ)
      (Function.onFun Disjoint fun a => majorArc N q a) := by
    intro a₁ ha₁ a₂ ha₂ hne
    dsimp only [Function.onFun]
    simp only [Finset.mem_Icc] at hq
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_range] at ha₁ ha₂
    exact majorArc_disjoint hN hq.1 hq.2 hq.1 hq.2 ha₁.2 ha₂.2 (fun h => hne (congrArg Prod.snd h))
  have hinner_int : ∀ a ∈ (Finset.range q).filter (fun a => Nat.Coprime a q),
      IntegrableOn (goldbachIntegrand N) (majorArc N q a) volume := fun _ _ => hcont.integrableOn_Icc
  rw [MeasureTheory.integral_biUnion_finset _ hinner_meas hinner_disj hinner_int]
  refine Finset.sum_congr rfl fun a _ => ?_
  unfold majorArc
  rw [MeasureTheory.integral_Icc_eq_integral_Ioc, MeasureTheory.integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le (by linarith : (a : ℝ) / (q : ℝ) - arcWidth N ≤ (a : ℝ) / (q : ℝ) + arcWidth N),
    ← intervalIntegral.integral_of_le (by linarith : -arcWidth N ≤ arcWidth N)]
  have hshift := intervalIntegral.integral_comp_add_left (f := goldbachIntegrand N)
    ((a : ℝ) / (q : ℝ)) (a := -arcWidth N) (b := arcWidth N)
  have h1 : (a : ℝ) / (q : ℝ) + -arcWidth N = (a : ℝ) / (q : ℝ) - arcWidth N := by ring
  rw [h1] at hshift
  exact hshift.symm

end DisjointArcs

section ModelFactorization

private lemma sum_exp_neg_eq_ramanujanSum (q N : ℕ) (hq : 1 ≤ q) :
    ∑ a ∈ (Finset.range q).filter (fun a => Nat.Coprime a q),
      Complex.exp (-(2 * Real.pi * Complex.I * (N : ℂ) * ((a : ℝ) / (q : ℝ) : ℂ))) =
    (ramanujanSum q N : ℂ) := by
  apply Complex.ext
  · rw [Complex.re_sum, Complex.ofReal_re]
    unfold ramanujanSum
    refine Finset.sum_congr rfl fun a _ => ?_
    have harg : -(2 * Real.pi * Complex.I * (N : ℂ) * ((a : ℝ) / (q : ℝ) : ℂ)) =
        ((-(2 * Real.pi * (a : ℝ) * (N : ℝ) / (q : ℝ)) : ℝ) : ℂ) * Complex.I := by
      push_cast; ring
    rw [harg, Complex.exp_ofReal_mul_I_re, Real.cos_neg]
  · rw [Complex.im_sum, Complex.ofReal_im]
    have him : ∑ a ∈ (Finset.range q).filter (fun a => Nat.Coprime a q),
        (Complex.exp (-(2 * Real.pi * Complex.I * (N : ℂ) * ((a : ℝ) / (q : ℝ) : ℂ)))).im =
        ∑ a ∈ (Finset.range q).filter (fun a => Nat.Coprime a q),
          -Real.sin (2 * Real.pi * (a : ℝ) * (N : ℝ) / (q : ℝ)) := by
      refine Finset.sum_congr rfl fun a _ => ?_
      have harg : -(2 * Real.pi * Complex.I * (N : ℂ) * ((a : ℝ) / (q : ℝ) : ℂ)) =
          ((-(2 * Real.pi * (a : ℝ) * (N : ℝ) / (q : ℝ)) : ℝ) : ℂ) * Complex.I := by
        push_cast; ring
      rw [harg, Complex.exp_ofReal_mul_I_im, Real.sin_neg]
    rw [him, Finset.sum_neg_distrib, neg_eq_zero]
    by_cases hq1 : q = 1
    · subst hq1
      simp
    · have hq2 : 2 ≤ q := by omega
      let S := (Finset.range q).filter (fun a => Nat.Coprime a q)
      have hneg_eq : ∑ a ∈ S, Real.sin (2 * Real.pi * (a : ℝ) * (N : ℝ) / (q : ℝ)) =
          ∑ a ∈ S, -Real.sin (2 * Real.pi * (a : ℝ) * (N : ℝ) / (q : ℝ)) := by
        refine Finset.sum_nbij (fun a => q - a) ?_ ?_ ?_ ?_
        · intro a ha
          simp only [S, Finset.mem_filter, Finset.mem_range] at ha ⊢
          have ha_pos : 1 ≤ a := by
            by_contra h0
            have ha0 : a = 0 := by omega
            subst ha0
            have : q = 1 := by simpa using ha.2
            omega
          refine ⟨by omega, ?_⟩
          exact (Nat.coprime_self_sub_left (le_of_lt ha.1)).mpr ha.2
        · intro a ha b hb hab
          dsimp only at hab
          simp only [Finset.mem_coe, S, Finset.mem_filter, Finset.mem_range] at ha hb
          omega
        · intro b hb
          simp only [Finset.mem_coe, S, Finset.mem_filter, Finset.mem_range] at hb
          have hb_pos : 1 ≤ b := by
            by_contra h0
            have hb0 : b = 0 := by omega
            subst hb0
            have : q = 1 := by simpa using hb.2
            omega
          refine ⟨q - b, ?_, by dsimp only; omega⟩
          simp only [Finset.mem_coe, S, Finset.mem_filter, Finset.mem_range]
          exact ⟨by omega, (Nat.coprime_self_sub_left (le_of_lt hb.1)).mpr hb.2⟩
        · intro a ha
          simp only [S, Finset.mem_filter, Finset.mem_range] at ha
          have hqne : (q : ℝ) ≠ 0 := by positivity
          have hsub : 2 * Real.pi * ((q - a : ℕ) : ℝ) * (N : ℝ) / (q : ℝ) =
              (N : ℝ) * (2 * Real.pi) - 2 * Real.pi * (a : ℝ) * (N : ℝ) / (q : ℝ) := by
            rw [Nat.cast_sub (le_of_lt ha.1)]
            field_simp [hqne]
          rw [hsub, Real.sin_nat_mul_two_pi_sub, neg_neg]
      rw [Finset.sum_neg_distrib] at hneg_eq
      linarith

private lemma modelMajor_eq_mul (N : ℕ) :
    ∑ q ∈ Finset.Icc 1 (arcCutoff N),
      ∑ a ∈ (Finset.range q).filter (fun a => Nat.Coprime a q),
        ∫ β in Set.Icc (-arcWidth N) (arcWidth N),
          (((ArithmeticFunction.moebius q : ℂ) / (Nat.totient q : ℂ)) * geomSum N β) ^ 2 *
          Complex.exp (-(2 * Real.pi * Complex.I * (N : ℂ) * (((a : ℝ) / (q : ℝ) + β : ℝ) : ℂ))) =
    (truncatedSingularSeries N : ℂ) * modelInnerIntegral N := by
  unfold truncatedSingularSeries modelInnerIntegral
  push_cast
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun q hq => ?_
  simp only [Finset.mem_Icc] at hq
  rw [← sum_exp_neg_eq_ramanujanSum q N hq.1]
  rw [mul_assoc, Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [← MeasureTheory.integral_const_mul]
  refine MeasureTheory.setIntegral_congr_fun measurableSet_Icc fun β _ => ?_
  have hexp :
      Complex.exp (-(2 * ↑Real.pi * (Complex.I * (N : ℂ)) * ((a : ℂ) / (q : ℂ) + (β : ℂ)))) =
      Complex.exp (-(2 * ↑Real.pi * (Complex.I * (N : ℂ)) * (((a : ℝ) / (q : ℝ) : ℝ) : ℂ))) *
      Complex.exp (-(2 * ↑Real.pi * (Complex.I * (N : ℂ)) * (β : ℂ))) := by
    rw [← Complex.exp_add]
    congr 1
    push_cast
    ring
  rw [hexp, mul_pow, div_pow]
  push_cast
  ring

end ModelFactorization

section TotientBound

private lemma odd_le_totient_sq : ∀ m : ℕ, 1 ≤ m → Odd m → m ≤ (Nat.totient m) ^ 2 := by
  intro m
  induction m using Nat.strong_induction_on with
  | h m ih =>
    intro hm hodd
    by_cases hm1 : m = 1
    · subst hm1; simp
    set p := m.minFac
    have hp : p.Prime := Nat.minFac_prime hm1
    have hp_dvd : p ∣ m := Nat.minFac_dvd m
    have hp3 : 3 ≤ p := by
      have hp2 : 2 ≤ p := hp.two_le
      have hne2 : p ≠ 2 := by
        intro h2
        rw [h2] at hp_dvd
        obtain ⟨k, hk⟩ := hodd
        omega
      omega
    set k := m.factorization p
    have hk_pos : 0 < k := Nat.Prime.factorization_pos_of_dvd hp (by omega) hp_dvd
    have hpk_dvd : p ^ k ∣ m := Nat.ordProj_dvd m p
    set r := m / p ^ k
    have hmul : p ^ k * r = m := Nat.mul_div_cancel' hpk_dvd
    have hr_pos : 1 ≤ r := Nat.pos_of_ne_zero fun hr0 => by rw [hr0, mul_zero] at hmul; omega
    have hr_lt : r < m := by
      have hpk_ge : 2 ≤ p ^ k := le_trans (by omega : 2 ≤ p) (Nat.le_self_pow (by omega) p)
      nlinarith
    have hr_odd : Odd r := by
      obtain ⟨j, hj⟩ := hodd
      by_contra heven
      rw [Nat.not_odd_iff_even] at heven
      obtain ⟨t, ht⟩ := heven
      have : 2 ∣ m := ⟨p ^ k * t, by rw [← hmul, ht]; ring⟩
      omega
    have hcop : Nat.Coprime (p ^ k) r := by
      have hnot_dvd : ¬ p ∣ r := by
        intro hdvd
        have h1 : p ^ (k + 1) ∣ m := by
          obtain ⟨t, ht⟩ := hdvd
          exact ⟨t, by rw [← hmul, ht]; ring⟩
        have hle : k + 1 ≤ k := (hp.pow_dvd_iff_le_factorization (by omega)).mp h1
        omega
      exact ((hp.coprime_iff_not_dvd).mpr hnot_dvd).pow_left k
    have hpk_le : p ^ k ≤ (Nat.totient (p ^ k)) ^ 2 := by
      rw [Nat.totient_prime_pow hp hk_pos]
      have h1 : p ≤ (p - 1) ^ 2 := by
        nlinarith [Nat.sub_add_cancel (by omega : 1 ≤ p)]
      have h2 : p ^ (k - 1) ≤ (p ^ (k - 1)) ^ 2 := by
        simpa [sq] using Nat.le_mul_self (p ^ (k - 1))
      calc p ^ k = p ^ (k - 1) * p := by
            rw [← pow_succ, Nat.sub_add_cancel hk_pos]
        _ ≤ (p ^ (k - 1)) ^ 2 * (p - 1) ^ 2 := Nat.mul_le_mul h2 h1
        _ = (p ^ (k - 1) * (p - 1)) ^ 2 := by ring
    have hr_le : r ≤ (Nat.totient r) ^ 2 := ih r hr_lt hr_pos hr_odd
    rw [← hmul, Nat.totient_mul hcop, mul_pow]
    exact Nat.mul_le_mul hpk_le hr_le

private lemma nat_le_two_mul_totient_sq (q : ℕ) (hq : 1 ≤ q) :
    q ≤ 2 * (Nat.totient q) ^ 2 := by
  set k := q.factorization 2
  have h2k_dvd : 2 ^ k ∣ q := Nat.ordProj_dvd q 2
  set m := q / 2 ^ k
  have hmul : 2 ^ k * m = q := Nat.mul_div_cancel' h2k_dvd
  have hm_pos : 1 ≤ m := Nat.pos_of_ne_zero fun hm0 => by rw [hm0, mul_zero] at hmul; omega
  have hnot_dvd : ¬ 2 ∣ m := by
    intro hdvd
    have h1 : 2 ^ (k + 1) ∣ q := by
      obtain ⟨t, ht⟩ := hdvd
      exact ⟨t, by rw [← hmul, ht]; ring⟩
    have hle : k + 1 ≤ k := (Nat.prime_two.pow_dvd_iff_le_factorization (by omega)).mp h1
    omega
  have hm_odd : Odd m := by
    rw [Nat.odd_iff]
    omega
  have hcop : Nat.Coprime (2 ^ k) m := ((Nat.prime_two.coprime_iff_not_dvd).mpr hnot_dvd).pow_left k
  have h2k_le : 2 ^ k ≤ 2 * (Nat.totient (2 ^ k)) ^ 2 := by
    by_cases hk0 : k = 0
    · rw [hk0]; simp
    · rw [Nat.totient_prime_pow Nat.prime_two (Nat.pos_of_ne_zero hk0)]
      have hsub : 2 - 1 = 1 := rfl
      rw [hsub, mul_one, ← pow_mul, ← pow_succ']
      exact Nat.pow_le_pow_right (by norm_num) (by omega)
  have hm_le : m ≤ (Nat.totient m) ^ 2 := odd_le_totient_sq m hm_pos hm_odd
  rw [← hmul, Nat.totient_mul hcop, mul_pow]
  calc 2 ^ k * m ≤ (2 * (Nat.totient (2 ^ k)) ^ 2) * (Nat.totient m) ^ 2 :=
        Nat.mul_le_mul h2k_le hm_le
    _ = 2 * ((Nat.totient (2 ^ k)) ^ 2 * (Nat.totient m) ^ 2) := by ring

private lemma sum_inv_sqrt_le (Q : ℕ) :
    ∑ q ∈ Finset.Icc 1 Q, (1 : ℝ) / Real.sqrt (q : ℝ) ≤ 2 * Real.sqrt (Q : ℝ) := by
  induction Q with
  | zero => simp
  | succ k ih =>
    have hsplit : Finset.Icc 1 (k + 1) = insert (k + 1) (Finset.Icc 1 k) := by
      ext x
      simp only [Finset.mem_Icc, Finset.mem_insert]
      omega
    rw [hsplit, Finset.sum_insert (by simp)]
    have hstep : (1 : ℝ) / Real.sqrt ((k + 1 : ℕ) : ℝ) ≤
        2 * Real.sqrt ((k + 1 : ℕ) : ℝ) - 2 * Real.sqrt (k : ℝ) := by
      have hk1_pos : (0 : ℝ) < Real.sqrt ((k + 1 : ℕ) : ℝ) := by positivity
      have hk_le : Real.sqrt (k : ℝ) ≤ Real.sqrt ((k + 1 : ℕ) : ℝ) :=
        Real.sqrt_le_sqrt (by exact_mod_cast Nat.le_succ k)
      have hdiff_sq : (Real.sqrt ((k + 1 : ℕ) : ℝ) - Real.sqrt (k : ℝ)) *
          (Real.sqrt ((k + 1 : ℕ) : ℝ) + Real.sqrt (k : ℝ)) = 1 := by
        have h1 : Real.sqrt ((k + 1 : ℕ) : ℝ) * Real.sqrt ((k + 1 : ℕ) : ℝ) = ((k + 1 : ℕ) : ℝ) :=
          Real.mul_self_sqrt (Nat.cast_nonneg _)
        have h2 : Real.sqrt (k : ℝ) * Real.sqrt (k : ℝ) = (k : ℝ) :=
          Real.mul_self_sqrt (Nat.cast_nonneg _)
        push_cast at h1 ⊢
        nlinarith
      rw [div_le_iff₀ hk1_pos]
      nlinarith
    linarith

private lemma abs_truncatedSingularSeries_le (N : ℕ) :
    |truncatedSingularSeries N| ≤ 2 * Real.sqrt 2 * Real.sqrt (arcCutoff N : ℝ) := by
  unfold truncatedSingularSeries
  calc |∑ q ∈ Finset.Icc 1 (arcCutoff N),
          ((ArithmeticFunction.moebius q : ℝ) ^ 2 / (Nat.totient q : ℝ) ^ 2) * ramanujanSum q N|
      ≤ ∑ q ∈ Finset.Icc 1 (arcCutoff N),
          |((ArithmeticFunction.moebius q : ℝ) ^ 2 / (Nat.totient q : ℝ) ^ 2) * ramanujanSum q N| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ q ∈ Finset.Icc 1 (arcCutoff N), Real.sqrt 2 * (1 / Real.sqrt (q : ℝ)) := by
        refine Finset.sum_le_sum fun q hq => ?_
        simp only [Finset.mem_Icc] at hq
        have hq_pos : 0 < q := by omega
        have hphi_pos : (0 : ℝ) < (Nat.totient q : ℝ) := by
          exact_mod_cast Nat.totient_pos.mpr hq_pos
        have hmu_le : |(ArithmeticFunction.moebius q : ℝ)| ≤ 1 := by
          have := ArithmeticFunction.abs_moebius_le_one (n := q)
          exact_mod_cast this
        have hmu2_le : (ArithmeticFunction.moebius q : ℝ) ^ 2 ≤ 1 := by
          nlinarith [abs_nonneg (ArithmeticFunction.moebius q : ℝ), sq_abs (ArithmeticFunction.moebius q : ℝ)]
        have hram_le : |ramanujanSum q N| ≤ (Nat.totient q : ℝ) := by
          unfold ramanujanSum
          calc |∑ a ∈ (Finset.range q).filter (fun a => Nat.Coprime a q),
                  Real.cos (2 * Real.pi * (a : ℝ) * (N : ℝ) / (q : ℝ))|
              ≤ ∑ a ∈ (Finset.range q).filter (fun a => Nat.Coprime a q),
                  |Real.cos (2 * Real.pi * (a : ℝ) * (N : ℝ) / (q : ℝ))| :=
                Finset.abs_sum_le_sum_abs _ _
            _ ≤ ∑ _a ∈ (Finset.range q).filter (fun a => Nat.Coprime a q), (1 : ℝ) :=
                Finset.sum_le_sum fun _ _ => Real.abs_cos_le_one _
            _ = (Nat.totient q : ℝ) := by
                simp only [Finset.sum_const, nsmul_eq_mul, mul_one]
                have hcard : ((Finset.range q).filter (fun a => Nat.Coprime a q)).card = Nat.totient q := by
                  rw [Nat.totient_eq_card_coprime]
                  congr 1
                  ext a
                  simp [Nat.coprime_comm]
                exact_mod_cast hcard
        have hterm_le : |((ArithmeticFunction.moebius q : ℝ) ^ 2 / (Nat.totient q : ℝ) ^ 2) * ramanujanSum q N| ≤
            1 / (Nat.totient q : ℝ) := by
          rw [abs_mul, abs_div, abs_of_nonneg (sq_nonneg _), abs_of_pos (sq_pos_of_pos hphi_pos)]
          have h1 : (ArithmeticFunction.moebius q : ℝ) ^ 2 / (Nat.totient q : ℝ) ^ 2 * |ramanujanSum q N| ≤
              1 / (Nat.totient q : ℝ) ^ 2 * (Nat.totient q : ℝ) :=
            mul_le_mul (div_le_div_of_nonneg_right hmu2_le (sq_nonneg _)) hram_le (abs_nonneg _) (by positivity)
          have h2 : 1 / (Nat.totient q : ℝ) ^ 2 * (Nat.totient q : ℝ) = 1 / (Nat.totient q : ℝ) := by
            field_simp [hphi_pos.ne']
          linarith
        have hphi_ge : Real.sqrt (q : ℝ) / Real.sqrt 2 ≤ (Nat.totient q : ℝ) := by
          have hle : (q : ℝ) ≤ 2 * (Nat.totient q : ℝ) ^ 2 := by
            exact_mod_cast nat_le_two_mul_totient_sq q hq.1
          have hsq := Real.sqrt_le_sqrt hle
          rw [Real.sqrt_mul (by norm_num), Real.sqrt_sq (le_of_lt hphi_pos)] at hsq
          rw [div_le_iff₀ (Real.sqrt_pos.mpr (by norm_num))]
          linarith
        have hinv_le : 1 / (Nat.totient q : ℝ) ≤ Real.sqrt 2 * (1 / Real.sqrt (q : ℝ)) := by
          have h1 : 1 / (Nat.totient q : ℝ) ≤ 1 / (Real.sqrt (q : ℝ) / Real.sqrt 2) :=
            one_div_le_one_div_of_le (by positivity) hphi_ge
          have h2 : 1 / (Real.sqrt (q : ℝ) / Real.sqrt 2) = Real.sqrt 2 * (1 / Real.sqrt (q : ℝ)) := by
            field_simp [Real.sqrt_pos.mpr (by positivity : (0 : ℝ) < (q : ℝ))]
          linarith
        linarith
    _ = Real.sqrt 2 * ∑ q ∈ Finset.Icc 1 (arcCutoff N), (1 : ℝ) / Real.sqrt (q : ℝ) := by
        rw [← Finset.mul_sum]
    _ ≤ Real.sqrt 2 * (2 * Real.sqrt (arcCutoff N : ℝ)) :=
        mul_le_mul_of_nonneg_left (sum_inv_sqrt_le (arcCutoff N)) (Real.sqrt_nonneg _)
    _ = 2 * Real.sqrt 2 * Real.sqrt (arcCutoff N : ℝ) := by ring

private lemma twinPrimeConstant_pos : 0 < twinPrimeConstant := by
  unfold twinPrimeConstant
  have hpos : ∀ p : {p : ℕ // p.Prime ∧ 2 < p}, 0 < 1 - 1 / ((p.val : ℝ) - 1) ^ 2 := by
    intro p
    have hp : (3 : ℝ) ≤ (p.val : ℝ) := by exact_mod_cast p.property.2
    have h2 : (4 : ℝ) ≤ ((p.val : ℝ) - 1) ^ 2 := by nlinarith
    have h3 : 1 / ((p.val : ℝ) - 1) ^ 2 ≤ 1 / 4 := by
      rw [one_div_le_one_div (by linarith) (by norm_num)]
      exact h2
    linarith
  have hsum_nat : Summable (fun n : ℕ => (2 : ℝ) * (1 / ((n : ℝ) ^ 2))) := by
    simpa [one_div] using (Real.summable_one_div_nat_pow.mpr (by norm_num : 1 < 2)).mul_left 2
  have hinj : Function.Injective (fun p : {p : ℕ // p.Prime ∧ 2 < p} => p.val - 1) := by
    intro a b hab
    dsimp only at hab
    apply Subtype.ext
    have ha : 2 < a.val := a.property.2
    have hb : 2 < b.val := b.property.2
    omega
  have hsum_dom : Summable (fun p : {p : ℕ // p.Prime ∧ 2 < p} =>
      (2 : ℝ) * (1 / ((p.val - 1 : ℕ) : ℝ) ^ 2)) :=
    hsum_nat.comp_injective hinj
  have hsum_log : Summable (fun p : {p : ℕ // p.Prime ∧ 2 < p} =>
      Real.log (1 - 1 / ((p.val : ℝ) - 1) ^ 2)) := by
    refine Summable.of_norm_bounded (g := fun p : {p : ℕ // p.Prime ∧ 2 < p} =>
        (2 : ℝ) * (1 / ((p.val - 1 : ℕ) : ℝ) ^ 2)) hsum_dom ?_
    intro p
    have hp3 : 3 ≤ p.val := p.property.2
    have hp3r : (3 : ℝ) ≤ (p.val : ℝ) := by exact_mod_cast hp3
    have hcast : ((p.val - 1 : ℕ) : ℝ) = (p.val : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega), Nat.cast_one]
    have hx0 : 0 ≤ 1 / ((p.val : ℝ) - 1) ^ 2 := by positivity
    have hx1 : 1 / ((p.val : ℝ) - 1) ^ 2 ≤ 1 / 2 := by
      have hsq : (2 : ℝ) ≤ ((p.val : ℝ) - 1) ^ 2 := by nlinarith
      rw [one_div_le_one_div (by linarith) (by norm_num)]
      exact hsq
    have hlog_le0 : Real.log (1 - 1 / ((p.val : ℝ) - 1) ^ 2) ≤ 0 :=
      Real.log_nonpos (le_of_lt (hpos p)) (by linarith)
    rw [Real.norm_eq_abs, abs_of_nonpos hlog_le0, hcast]
    have h1 : 0 < 1 - 1 / ((p.val : ℝ) - 1) ^ 2 := hpos p
    have hinv : (1 - 1 / ((p.val : ℝ) - 1) ^ 2)⁻¹ =
        1 + (1 / ((p.val : ℝ) - 1) ^ 2) / (1 - 1 / ((p.val : ℝ) - 1) ^ 2) := by
      field_simp [h1.ne']
      ring
    have hlog : -Real.log (1 - 1 / ((p.val : ℝ) - 1) ^ 2) =
        Real.log (1 + (1 / ((p.val : ℝ) - 1) ^ 2) / (1 - 1 / ((p.val : ℝ) - 1) ^ 2)) := by
      rw [← Real.log_inv, hinv]
    rw [hlog]
    have hle := Real.log_le_sub_one_of_pos (by positivity :
      0 < 1 + (1 / ((p.val : ℝ) - 1) ^ 2) / (1 - 1 / ((p.val : ℝ) - 1) ^ 2))
    have hle2 : (1 / ((p.val : ℝ) - 1) ^ 2) / (1 - 1 / ((p.val : ℝ) - 1) ^ 2) ≤
        2 * (1 / ((p.val : ℝ) - 1) ^ 2) := by
      rw [div_le_iff₀ h1]
      nlinarith
    linarith
  rw [← Real.rexp_tsum_eq_tprod hpos hsum_log]
  exact Real.exp_pos _

private lemma singularSeries_ge (N : ℕ) : 2 * twinPrimeConstant ≤ singularSeries N := by
  unfold singularSeries
  have hC : 0 < twinPrimeConstant := twinPrimeConstant_pos
  have hprod : (1 : ℝ) ≤ ∏ p ∈ N.primeFactors.filter (fun p => 2 < p),
      ((p : ℝ) - 1) / ((p : ℝ) - 2) := by
    refine Finset.one_le_prod fun p hp => ?_
    simp only [Finset.mem_filter] at hp
    have hp3 : (3 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp.2
    rw [one_le_div (by linarith)]
    linarith
  nlinarith

private lemma arcCutoff_tendsto_atTop :
    Tendsto (fun n : ℕ => (arcCutoff (2 * n) : ℝ)) Filter.atTop Filter.atTop := by
  rw [Filter.tendsto_atTop]
  intro b
  obtain ⟨K, hK⟩ := exists_nat_ge b
  filter_upwards [Filter.eventually_ge_atTop (K ^ 16)] with n hn
  have hle : K ≤ arcCutoff (2 * n) := by
    unfold arcCutoff
    have h1 : K ^ 8 ≤ Nat.sqrt (2 * n) := Nat.le_sqrt.mpr (by
      have : K ^ 8 * K ^ 8 = K ^ 16 := by ring
      omega)
    have h2 : K ^ 4 ≤ Nat.sqrt (Nat.sqrt (2 * n)) := Nat.le_sqrt.mpr (by
      have : K ^ 4 * K ^ 4 = K ^ 8 := by ring
      omega)
    have h3 : K ^ 2 ≤ Nat.sqrt (Nat.sqrt (Nat.sqrt (2 * n))) := Nat.le_sqrt.mpr (by
      have : K ^ 2 * K ^ 2 = K ^ 4 := by ring
      omega)
    exact Nat.le_sqrt.mpr (by simpa [sq] using h3)
  exact hK.trans (by exact_mod_cast hle)

end TotientBound

theorem main : H1 → H2 → OMA.R_mo_365621_R1.H2 := by
  intro h1 h2
  change (fun n : ℕ => majorIntegral (2 * n) - ((truncatedSingularSeries (2 * n) * ((2 * n : ℕ) : ℝ) : ℝ) : ℂ))
    =o[Filter.atTop] (fun n : ℕ => ((singularSeries (2 * n) * ((2 * n : ℕ) : ℝ) : ℝ) : ℂ))
  have h2' :
      (fun n : ℕ =>
        ∑ q ∈ Finset.Icc 1 (arcCutoff (2 * n)),
          ∑ a ∈ (Finset.range q).filter (fun a => Nat.Coprime a q),
            ∫ β in Set.Icc (-arcWidth (2 * n)) (arcWidth (2 * n)),
              (expSum (2 * n) ((a : ℝ) / (q : ℝ) + β) ^ 2 -
                (((ArithmeticFunction.moebius q : ℂ) / (Nat.totient q : ℂ)) * geomSum (2 * n) β) ^ 2) *
              Complex.exp (-(2 * Real.pi * Complex.I * ((2 * n : ℕ) : ℂ) * (((a : ℝ) / (q : ℝ) + β : ℝ) : ℂ))))
        =o[Filter.atTop]
      (fun n : ℕ => ((singularSeries (2 * n) * ((2 * n : ℕ) : ℝ) : ℝ) : ℂ)) := h2
  have hreplace_eq : ∀ n : ℕ, 8 ≤ n →
      majorIntegral (2 * n) - (truncatedSingularSeries (2 * n) : ℂ) * modelInnerIntegral (2 * n) =
      ∑ q ∈ Finset.Icc 1 (arcCutoff (2 * n)),
        ∑ a ∈ (Finset.range q).filter (fun a => Nat.Coprime a q),
          ∫ β in Set.Icc (-arcWidth (2 * n)) (arcWidth (2 * n)),
            (expSum (2 * n) ((a : ℝ) / (q : ℝ) + β) ^ 2 -
              (((ArithmeticFunction.moebius q : ℂ) / (Nat.totient q : ℂ)) * geomSum (2 * n) β) ^ 2) *
            Complex.exp (-(2 * Real.pi * Complex.I * ((2 * n : ℕ) : ℂ) * (((a : ℝ) / (q : ℝ) + β : ℝ) : ℂ))) := by
    intro n hn
    rw [majorIntegral_eq_sum (2 * n) (by omega), ← modelMajor_eq_mul (2 * n),
      ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun q _ => ?_
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun a _ => ?_
    have hc1 : Continuous (fun β : ℝ => goldbachIntegrand (2 * n) ((a : ℝ) / (q : ℝ) + β)) := by
      unfold goldbachIntegrand expSum; fun_prop
    have hc2 : Continuous (fun β : ℝ =>
        (((ArithmeticFunction.moebius q : ℂ) / (Nat.totient q : ℂ)) * geomSum (2 * n) β) ^ 2 *
          Complex.exp (-(2 * Real.pi * Complex.I * ((2 * n : ℕ) : ℂ) * (((a : ℝ) / (q : ℝ) + β : ℝ) : ℂ)))) := by
      unfold geomSum; fun_prop
    rw [← MeasureTheory.integral_sub hc1.integrableOn_Icc hc2.integrableOn_Icc]
    refine MeasureTheory.setIntegral_congr_fun measurableSet_Icc fun β _ => ?_
    unfold goldbachIntegrand
    ring
  have hpart_replace :
      (fun n : ℕ => majorIntegral (2 * n) - (truncatedSingularSeries (2 * n) : ℂ) * modelInnerIntegral (2 * n))
        =o[Filter.atTop]
      (fun n : ℕ => ((singularSeries (2 * n) * ((2 * n : ℕ) : ℝ) : ℝ) : ℂ)) := by
    refine h2'.congr' ?_ EventuallyEq.rfl
    filter_upwards [Filter.eventually_ge_atTop 8] with n hn
    exact (hreplace_eq n hn).symm
  have hpart_model :
      (fun n : ℕ => (truncatedSingularSeries (2 * n) : ℂ) * modelInnerIntegral (2 * n) -
          ((truncatedSingularSeries (2 * n) * ((2 * n : ℕ) : ℝ) : ℝ) : ℂ))
        =o[Filter.atTop]
      (fun n : ℕ => ((singularSeries (2 * n) * ((2 * n : ℕ) : ℝ) : ℝ) : ℂ)) := by
    rw [Asymptotics.isLittleO_iff]
    intro c hc
    have hC : 0 < twinPrimeConstant := twinPrimeConstant_pos
    have hsqrtQ_atTop : Tendsto (fun n : ℕ => Real.sqrt (arcCutoff (2 * n) : ℝ)) Filter.atTop Filter.atTop :=
      Real.tendsto_sqrt_atTop.comp arcCutoff_tendsto_atTop
    have hinv_zero : Tendsto (fun n : ℕ =>
        (2 * Real.sqrt 2 / twinPrimeConstant) / Real.sqrt (arcCutoff (2 * n) : ℝ))
        Filter.atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop hsqrtQ_atTop
    filter_upwards [Filter.eventually_ge_atTop (2 ^ 15),
      hinv_zero.eventually (gt_mem_nhds hc)] with n hn hsmall
    have hQ1 : 1 ≤ arcCutoff (2 * n) := by
      unfold arcCutoff
      have h1' : 2 ^ 8 ≤ Nat.sqrt (2 * n) := Nat.le_sqrt.mpr (by omega)
      have h2' : 2 ^ 4 ≤ Nat.sqrt (Nat.sqrt (2 * n)) := Nat.le_sqrt.mpr (by omega)
      have h3' : 2 ^ 2 ≤ Nat.sqrt (Nat.sqrt (Nat.sqrt (2 * n))) := Nat.le_sqrt.mpr (by omega)
      have h4' : 2 ≤ Nat.sqrt (Nat.sqrt (Nat.sqrt (Nat.sqrt (2 * n)))) := Nat.le_sqrt.mpr (by omega)
      omega
    have hQpos : (0 : ℝ) < (arcCutoff (2 * n) : ℝ) := by exact_mod_cast hQ1
    have hNpos : (0 : ℝ) < ((2 * n : ℕ) : ℝ) := by positivity
    have hQleN : (arcCutoff (2 * n) : ℝ) ≤ ((2 * n : ℕ) : ℝ) := by
      have : 2 * arcCutoff (2 * n) ^ 3 < 2 * n := two_mul_arcCutoff_cube_lt (2 * n) (by omega)
      have : arcCutoff (2 * n) ≤ arcCutoff (2 * n) ^ 3 :=
        Nat.le_self_pow (by norm_num) (arcCutoff (2 * n))
      exact_mod_cast (by omega : arcCutoff (2 * n) ≤ 2 * n)
    have h1n : ‖modelInnerIntegral (2 * n) - (((2 * n : ℕ) : ℝ) : ℂ)‖ ≤
        ((2 * n : ℕ) : ℝ) / (arcCutoff (2 * n) : ℝ) + 1 := h1 n hn
    have h1n' : ‖modelInnerIntegral (2 * n) - (((2 * n : ℕ) : ℝ) : ℂ)‖ ≤
        2 * (((2 * n : ℕ) : ℝ) / (arcCutoff (2 * n) : ℝ)) := by
      have h1le : (1 : ℝ) ≤ ((2 * n : ℕ) : ℝ) / (arcCutoff (2 * n) : ℝ) :=
        (one_le_div hQpos).mpr hQleN
      linarith
    have hSge : 2 * twinPrimeConstant ≤ singularSeries (2 * n) := singularSeries_ge (2 * n)
    have hSpos : 0 < singularSeries (2 * n) := by linarith
    have hfactor : (truncatedSingularSeries (2 * n) : ℂ) * modelInnerIntegral (2 * n) -
        ((truncatedSingularSeries (2 * n) * ((2 * n : ℕ) : ℝ) : ℝ) : ℂ) =
        (truncatedSingularSeries (2 * n) : ℂ) * (modelInnerIntegral (2 * n) - (((2 * n : ℕ) : ℝ) : ℂ)) := by
      push_cast; ring
    rw [hfactor, norm_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_real,
      Real.norm_of_nonneg (mul_nonneg (le_of_lt hSpos) (le_of_lt hNpos))]
    have htrunc_le := abs_truncatedSingularSeries_le (2 * n)
    have hmul_le : |truncatedSingularSeries (2 * n)| *
        ‖modelInnerIntegral (2 * n) - (((2 * n : ℕ) : ℝ) : ℂ)‖ ≤
        (2 * Real.sqrt 2 * Real.sqrt (arcCutoff (2 * n) : ℝ)) *
          (2 * (((2 * n : ℕ) : ℝ) / (arcCutoff (2 * n) : ℝ))) :=
      mul_le_mul htrunc_le h1n' (norm_nonneg _) (by positivity)
    have hsimp : (2 * Real.sqrt 2 * Real.sqrt (arcCutoff (2 * n) : ℝ)) *
        (2 * (((2 * n : ℕ) : ℝ) / (arcCutoff (2 * n) : ℝ))) =
        ((2 * Real.sqrt 2 / twinPrimeConstant) / Real.sqrt (arcCutoff (2 * n) : ℝ)) *
          (2 * twinPrimeConstant * ((2 * n : ℕ) : ℝ)) := by
      have hsq : Real.sqrt (arcCutoff (2 * n) : ℝ) * Real.sqrt (arcCutoff (2 * n) : ℝ) =
          (arcCutoff (2 * n) : ℝ) := Real.mul_self_sqrt (le_of_lt hQpos)
      have hsqrt_ne : Real.sqrt (arcCutoff (2 * n) : ℝ) ≠ 0 := by positivity
      field_simp [hQpos.ne', hC.ne', hsqrt_ne]
      nlinarith
    have hdenom_le : 2 * twinPrimeConstant * ((2 * n : ℕ) : ℝ) ≤
        singularSeries (2 * n) * ((2 * n : ℕ) : ℝ) :=
      mul_le_mul_of_nonneg_right hSge (le_of_lt hNpos)
    calc |truncatedSingularSeries (2 * n)| *
          ‖modelInnerIntegral (2 * n) - (((2 * n : ℕ) : ℝ) : ℂ)‖
        ≤ ((2 * Real.sqrt 2 / twinPrimeConstant) / Real.sqrt (arcCutoff (2 * n) : ℝ)) *
            (2 * twinPrimeConstant * ((2 * n : ℕ) : ℝ)) := by linarith
      _ ≤ c * (2 * twinPrimeConstant * ((2 * n : ℕ) : ℝ)) :=
          mul_le_mul_of_nonneg_right (le_of_lt hsmall) (by positivity)
      _ ≤ c * (singularSeries (2 * n) * ((2 * n : ℕ) : ℝ)) :=
          mul_le_mul_of_nonneg_left hdenom_le (le_of_lt hc)
  have hsum := hpart_replace.add hpart_model
  refine hsum.congr (fun n => by ring) (fun _ => rfl)

end OMA.R_mo_365621_R1_H2_R1

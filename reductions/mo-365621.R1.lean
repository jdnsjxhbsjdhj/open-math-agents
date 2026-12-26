import OMAStatements.S_mo_365621
import Mathlib

-- Credit: @bigdegenenergy

/-!
Hardy-Littlewood circle-method reduction for mo-365621.

For even N = 2 * n, we reduce the unweighted unordered Goldbach asymptotic
  representationCount (2 * n) ~ predictedCount (2 * n)
to three standard circle-method hypotheses at cutoff Q(N) = floor(N^(1/16)):
  H1: the truncated singular series is asymptotically equivalent to singularSeries (2 * n),
  H2: the major-arc integral matches truncatedSingularSeries (2 * n) * (2 * n),
  H3: the minor-arc integral is o(singularSeries (2 * n) * (2 * n)).

Inside this reduction we prove:
  1. Positivity of twinPrimeConstant and the uniform lower bound singularSeries (2 * n) >= 2 * C2.
  2. Exact circle-method orthogonality and major/minor arc splitting for goldbachWeighted.
  3. Proper prime-power stripping, weighted-to-unweighted squeeze, and ordered-to-unordered conversion.
-/

namespace OMA.R_mo_365621_R1

open OMA.S_mo_365621 Filter Asymptotics MeasureTheory
open scoped BigOperators Topology

/-- Von Mangoldt function as a real-valued function. -/
private noncomputable def Lam (m : ℕ) : ℝ := ArithmeticFunction.vonMangoldt m

/-- Weighted Goldbach representation count over 1 <= m <= N - 1. -/
private noncomputable def goldbachWeighted (N : ℕ) : ℝ :=
  ∑ m ∈ Finset.Icc 1 (N - 1), Lam m * Lam (N - m)

/-- Hardy-Littlewood singular series S(N) for even N. -/
private noncomputable def singularSeries (N : ℕ) : ℝ :=
  2 * twinPrimeConstant *
    ∏ p ∈ N.primeFactors.filter (fun p => 2 < p), ((p : ℝ) - 1) / ((p : ℝ) - 2)

/-- Major-arc modulus cutoff Q(N) = floor(N^(1/16)). -/
private def arcCutoff (N : ℕ) : ℕ :=
  Nat.sqrt (Nat.sqrt (Nat.sqrt (Nat.sqrt N)))

/-- Major-arc half-width Q(N) / N. -/
private noncomputable def arcWidth (N : ℕ) : ℝ :=
  (arcCutoff N : ℝ) / (N : ℝ)

/-- Exponential sum S(N, alpha) = sum_{1 <= m <= N} Lam(m) e(m * alpha). -/
private noncomputable def expSum (N : ℕ) (α : ℝ) : ℂ :=
  ∑ m ∈ Finset.Icc 1 N, (Lam m : ℂ) * Complex.exp (2 * Real.pi * Complex.I * (m : ℂ) * (α : ℂ))

/-- Circle-method integrand S(N, alpha)^2 e(-N * alpha). -/
private noncomputable def goldbachIntegrand (N : ℕ) (α : ℝ) : ℂ :=
  expSum N α ^ 2 * Complex.exp (-(2 * Real.pi * Complex.I * (N : ℂ) * (α : ℂ)))

/-- Union of major arcs centered at reduced fractions a / q with 1 <= q <= Q(N). -/
private def majorArcs (N : ℕ) : Set ℝ :=
  ⋃ q ∈ Finset.Icc 1 (arcCutoff N),
    ⋃ a ∈ (Finset.range q).filter (fun a => Nat.Coprime a q),
      Set.Icc ((a : ℝ) / (q : ℝ) - arcWidth N) ((a : ℝ) / (q : ℝ) + arcWidth N)

/-- Complement of the major arcs inside the fundamental period [-W(N), 1 - W(N)]. -/
private def minorArcs (N : ℕ) : Set ℝ :=
  Set.Icc (-arcWidth N) (1 - arcWidth N) \ majorArcs N

/-- Major-arc contribution to the circle-method integral. -/
private noncomputable def majorIntegral (N : ℕ) : ℂ :=
  ∫ α in majorArcs N, goldbachIntegrand N α

/-- Minor-arc contribution to the circle-method integral. -/
private noncomputable def minorIntegral (N : ℕ) : ℂ :=
  ∫ α in minorArcs N, goldbachIntegrand N α

/-- Ramanujan sum c_q(N) = sum_{a < q, gcd(a,q) = 1} cos(2 * pi * a * N / q). -/
private noncomputable def ramanujanSum (q N : ℕ) : ℝ :=
  ∑ a ∈ (Finset.range q).filter (fun a => Nat.Coprime a q),
    Real.cos (2 * Real.pi * (a : ℝ) * (N : ℝ) / (q : ℝ))

/-- Truncated singular series up to modulus Q(N). -/
private noncomputable def truncatedSingularSeries (N : ℕ) : ℝ :=
  ∑ q ∈ Finset.Icc 1 (arcCutoff N),
    ((ArithmeticFunction.moebius q : ℝ) ^ 2 / (Nat.totient q : ℝ) ^ 2) * ramanujanSum q N

/-- Hypothesis 1: truncated singular series is asymptotically equivalent to singularSeries. -/
def H1 : Prop :=
  Asymptotics.IsEquivalent Filter.atTop
    (fun n : ℕ =>
      ∑ q ∈ Finset.Icc 1 (Nat.sqrt (Nat.sqrt (Nat.sqrt (Nat.sqrt (2 * n))))),
        ((ArithmeticFunction.moebius q : ℝ) ^ 2 / (Nat.totient q : ℝ) ^ 2) *
          ∑ a ∈ (Finset.range q).filter (fun a => Nat.Coprime a q),
            Real.cos (2 * Real.pi * (a : ℝ) * ((2 * n : ℕ) : ℝ) / (q : ℝ)))
    (fun n : ℕ =>
      2 * twinPrimeConstant *
        ∏ p ∈ (2 * n).primeFactors.filter (fun p => 2 < p), ((p : ℝ) - 1) / ((p : ℝ) - 2))

/-- Hypothesis 2: major-arc integral matches the truncated singular series main term. -/
def H2 : Prop :=
  (fun n : ℕ =>
    (∫ α in (⋃ q ∈ Finset.Icc 1 (Nat.sqrt (Nat.sqrt (Nat.sqrt (Nat.sqrt (2 * n))))),
        ⋃ a ∈ (Finset.range q).filter (fun a => Nat.Coprime a q),
          Set.Icc
            ((a : ℝ) / (q : ℝ) - (Nat.sqrt (Nat.sqrt (Nat.sqrt (Nat.sqrt (2 * n)))) : ℝ) / ((2 * n : ℕ) : ℝ))
            ((a : ℝ) / (q : ℝ) + (Nat.sqrt (Nat.sqrt (Nat.sqrt (Nat.sqrt (2 * n)))) : ℝ) / ((2 * n : ℕ) : ℝ))),
      (∑ m ∈ Finset.Icc 1 (2 * n),
        (ArithmeticFunction.vonMangoldt m : ℂ) *
          Complex.exp (2 * Real.pi * Complex.I * (m : ℂ) * (α : ℂ))) ^ 2 *
        Complex.exp (-(2 * Real.pi * Complex.I * ((2 * n : ℕ) : ℂ) * (α : ℂ)))) -
    (((∑ q ∈ Finset.Icc 1 (Nat.sqrt (Nat.sqrt (Nat.sqrt (Nat.sqrt (2 * n))))),
        ((ArithmeticFunction.moebius q : ℝ) ^ 2 / (Nat.totient q : ℝ) ^ 2) *
          ∑ a ∈ (Finset.range q).filter (fun a => Nat.Coprime a q),
            Real.cos (2 * Real.pi * (a : ℝ) * ((2 * n : ℕ) : ℝ) / (q : ℝ))) * ((2 * n : ℕ) : ℝ) : ℝ) : ℂ))
    =o[Filter.atTop]
  (fun n : ℕ =>
    (((2 * twinPrimeConstant *
      ∏ p ∈ (2 * n).primeFactors.filter (fun p => 2 < p), ((p : ℝ) - 1) / ((p : ℝ) - 2)) *
      ((2 * n : ℕ) : ℝ) : ℝ) : ℂ))

/-- Hypothesis 3: minor-arc integral is o(singularSeries (2 * n) * (2 * n)). -/
def H3 : Prop :=
  (fun n : ℕ =>
    ∫ α in (Set.Icc
          (-((Nat.sqrt (Nat.sqrt (Nat.sqrt (Nat.sqrt (2 * n)))) : ℝ) / ((2 * n : ℕ) : ℝ)))
          (1 - (Nat.sqrt (Nat.sqrt (Nat.sqrt (Nat.sqrt (2 * n)))) : ℝ) / ((2 * n : ℕ) : ℝ)) \
        (⋃ q ∈ Finset.Icc 1 (Nat.sqrt (Nat.sqrt (Nat.sqrt (Nat.sqrt (2 * n))))),
          ⋃ a ∈ (Finset.range q).filter (fun a => Nat.Coprime a q),
            Set.Icc
              ((a : ℝ) / (q : ℝ) - (Nat.sqrt (Nat.sqrt (Nat.sqrt (Nat.sqrt (2 * n)))) : ℝ) / ((2 * n : ℕ) : ℝ))
              ((a : ℝ) / (q : ℝ) + (Nat.sqrt (Nat.sqrt (Nat.sqrt (Nat.sqrt (2 * n)))) : ℝ) / ((2 * n : ℕ) : ℝ)))),
      (∑ m ∈ Finset.Icc 1 (2 * n),
        (ArithmeticFunction.vonMangoldt m : ℂ) *
          Complex.exp (2 * Real.pi * Complex.I * (m : ℂ) * (α : ℂ))) ^ 2 *
        Complex.exp (-(2 * Real.pi * Complex.I * ((2 * n : ℕ) : ℂ) * (α : ℂ))))
    =o[Filter.atTop]
  (fun n : ℕ =>
    (((2 * twinPrimeConstant *
      ∏ p ∈ (2 * n).primeFactors.filter (fun p => 2 < p), ((p : ℝ) - 1) / ((p : ℝ) - 2)) *
      ((2 * n : ℕ) : ℝ) : ℝ) : ℂ))

section Positivity

private lemma twinPrimeFactor_pos (p : {p : ℕ // p.Prime ∧ 2 < p}) :
    0 < 1 - 1 / ((p.val : ℝ) - 1) ^ 2 := by
  have hp : (3 : ℝ) ≤ (p.val : ℝ) := by exact_mod_cast p.property.2
  have h1 : (2 : ℝ) ≤ (p.val : ℝ) - 1 := by linarith
  have h2 : (4 : ℝ) ≤ ((p.val : ℝ) - 1) ^ 2 := by nlinarith
  have h3 : 1 / ((p.val : ℝ) - 1) ^ 2 ≤ 1 / 4 := by
    rw [one_div_le_one_div (by linarith) (by norm_num)]
    exact h2
  linarith

private lemma neg_log_one_sub_le_two_mul {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1 / 2) :
    -Real.log (1 - x) ≤ 2 * x := by
  have h1 : 0 < 1 - x := by linarith
  have hinv : (1 - x)⁻¹ = 1 + x / (1 - x) := by
    field_simp
    ring
  have hlog : -Real.log (1 - x) = Real.log (1 + x / (1 - x)) := by
    rw [← Real.log_inv, hinv]
  rw [hlog]
  have hle : Real.log (1 + x / (1 - x)) ≤ x / (1 - x) := by
    have := Real.log_le_sub_one_of_pos (by positivity : 0 < 1 + x / (1 - x))
    linarith
  have hle2 : x / (1 - x) ≤ 2 * x := by
    rw [div_le_iff₀ h1]
    nlinarith
  linarith

private lemma twinPrimeConstant_pos : 0 < twinPrimeConstant := by
  unfold twinPrimeConstant
  have hpos : ∀ p : {p : ℕ // p.Prime ∧ 2 < p}, 0 < 1 - 1 / ((p.val : ℝ) - 1) ^ 2 :=
    twinPrimeFactor_pos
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
    have hlog_le0 : Real.log (1 - 1 / ((p.val : ℝ) - 1) ^ 2) ≤ 0 := by
      exact Real.log_nonpos (le_of_lt (hpos p)) (by linarith)
    rw [Real.norm_eq_abs, abs_of_nonpos hlog_le0, hcast]
    exact neg_log_one_sub_le_two_mul hx0 hx1
  rw [← Real.rexp_tsum_eq_tprod hpos hsum_log]
  exact Real.exp_pos _

private lemma prod_singular_ge_one (N : ℕ) :
    (1 : ℝ) ≤ ∏ p ∈ N.primeFactors.filter (fun p => 2 < p), ((p : ℝ) - 1) / ((p : ℝ) - 2) := by
  refine Finset.one_le_prod fun p hp => ?_
  simp only [Finset.mem_filter] at hp
  have hp3 : (3 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp.2
  rw [one_le_div (by linarith)]
  linarith

private lemma singularSeries_ge (N : ℕ) :
    2 * twinPrimeConstant ≤ singularSeries N := by
  unfold singularSeries
  have hC : 0 < twinPrimeConstant := twinPrimeConstant_pos
  have hprod : (1 : ℝ) ≤ ∏ p ∈ N.primeFactors.filter (fun p => 2 < p),
      ((p : ℝ) - 1) / ((p : ℝ) - 2) := prod_singular_ge_one N
  nlinarith

private lemma singularSeries_pos (N : ℕ) : 0 < singularSeries N :=
  lt_of_lt_of_le (by linarith [twinPrimeConstant_pos]) (singularSeries_ge N)

private lemma predictedCount_eq (N : ℕ) :
    predictedCount N = singularSeries N * (N : ℝ) / (2 * (Real.log (N : ℝ)) ^ 2) := by
  unfold predictedCount singularSeries
  ring

end Positivity

section CircleMethod

private lemma arcCutoff_sq_le_sqrt (N : ℕ) : arcCutoff N ^ 2 ≤ Nat.sqrt N := by
  unfold arcCutoff
  have h1 : (Nat.sqrt (Nat.sqrt (Nat.sqrt (Nat.sqrt N)))) ^ 2 ≤ Nat.sqrt (Nat.sqrt (Nat.sqrt N)) := by
    simpa [sq] using Nat.sqrt_le (Nat.sqrt (Nat.sqrt (Nat.sqrt N)))
  have h2 : Nat.sqrt (Nat.sqrt (Nat.sqrt N)) ≤ Nat.sqrt (Nat.sqrt N) :=
    Nat.sqrt_le_self _
  have h3 : Nat.sqrt (Nat.sqrt N) ≤ Nat.sqrt N :=
    Nat.sqrt_le_self _
  omega

private lemma two_mul_arcCutoff_sq_le (N : ℕ) (hN : 4 ≤ N) :
    2 * arcCutoff N ^ 2 ≤ N := by
  have h1 : arcCutoff N ^ 2 ≤ Nat.sqrt N := arcCutoff_sq_le_sqrt N
  have h2 : 2 * Nat.sqrt N ≤ N := by
    have hsq : (Nat.sqrt N) ^ 2 ≤ N := by simpa [sq] using Nat.sqrt_le N
    nlinarith
  omega

private lemma majorArcs_subset (N : ℕ) (hN : 4 ≤ N) :
    majorArcs N ⊆ Set.Icc (-arcWidth N) (1 - arcWidth N) := by
  intro x hx
  simp only [majorArcs, Set.mem_iUnion, Finset.mem_Icc, Finset.mem_filter, Finset.mem_range,
    Set.mem_Icc] at hx ⊢
  obtain ⟨q, ⟨hq1, hqQ⟩, a, ⟨haq, _⟩, hxl, hxr⟩ := hx
  have hNpos : (0 : ℝ) < (N : ℝ) := by positivity
  have hqpos : (0 : ℝ) < (q : ℝ) := by positivity
  have hQpos : (0 : ℝ) < (arcCutoff N : ℝ) := by
    have : 1 ≤ arcCutoff N := le_trans hq1 hqQ
    positivity
  have h2Q2 : (2 : ℝ) * (arcCutoff N : ℝ) ^ 2 ≤ (N : ℝ) := by
    exact_mod_cast two_mul_arcCutoff_sq_le N hN
  constructor
  · have ha0 : (0 : ℝ) ≤ (a : ℝ) / (q : ℝ) := by positivity
    linarith
  · by_cases ha0 : a = 0
    · subst ha0
      simp only [Nat.cast_zero, zero_div, zero_add] at hxr
      have h2W : 2 * arcWidth N ≤ 1 := by
        unfold arcWidth
        rw [mul_div_assoc', div_le_one hNpos]
        have hQ1 : (1 : ℝ) ≤ (arcCutoff N : ℝ) := by
          have : 1 ≤ arcCutoff N := le_trans hq1 hqQ
          exact_mod_cast this
        nlinarith
      linarith
    · have ha_le : (a : ℝ) ≤ (q : ℝ) - 1 := by
        have : a + 1 ≤ q := haq
        have : (a : ℝ) + 1 ≤ (q : ℝ) := by exact_mod_cast this
        linarith
      have hdiv_le : (a : ℝ) / (q : ℝ) ≤ 1 - 1 / (arcCutoff N : ℝ) := by
        have h1 : (a : ℝ) / (q : ℝ) ≤ 1 - 1 / (q : ℝ) := by
          rw [div_le_iff₀ hqpos]
          have : (1 - 1 / (q : ℝ)) * (q : ℝ) = (q : ℝ) - 1 := by field_simp
          linarith
        have h2 : 1 / (arcCutoff N : ℝ) ≤ 1 / (q : ℝ) := by
          rw [one_div_le_one_div hQpos hqpos]
          exact_mod_cast hqQ
        linarith
      have h2W_le : 2 * arcWidth N ≤ 1 / (arcCutoff N : ℝ) := by
        unfold arcWidth
        rw [mul_div_assoc', div_le_div_iff₀ hNpos hQpos]
        nlinarith
      linarith

private lemma measurableSet_majorArcs (N : ℕ) : MeasurableSet (majorArcs N) := by
  unfold majorArcs
  refine Finset.measurableSet_biUnion _ fun q _ => ?_
  refine Finset.measurableSet_biUnion _ fun a _ => ?_
  exact measurableSet_Icc

private lemma measurableSet_minorArcs (N : ℕ) : MeasurableSet (minorArcs N) :=
  measurableSet_Icc.diff (measurableSet_majorArcs N)

private lemma continuous_goldbachIntegrand (N : ℕ) : Continuous (goldbachIntegrand N) := by
  unfold goldbachIntegrand expSum
  fun_prop

private lemma intervalIntegral_exp_int (c : ℝ) (k : ℤ) :
    ∫ α in c..(c + 1), Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) * (α : ℂ)) =
      if k = 0 then (1 : ℂ) else 0 := by
  by_cases hk : k = 0
  · subst hk
    simp
  · rw [if_neg hk]
    set a : ℂ := 2 * Real.pi * Complex.I * (k : ℂ)
    have ha : a ≠ 0 := by
      simp only [a, ne_eq, mul_eq_zero, OfNat.ofNat_ne_zero, Complex.ofReal_eq_zero,
        Real.pi_ne_zero, Complex.I_ne_zero, Int.cast_eq_zero, hk, or_self, not_false_eq_true]
    have hderiv : ∀ x ∈ Set.uIcc c (c + 1),
        HasDerivAt (fun α : ℝ => Complex.exp (a * (α : ℂ)) / a)
          (Complex.exp (a * (x : ℂ))) x := by
      intro x _
      have h1 : HasDerivAt (fun α : ℝ => a * (α : ℂ)) a x := by
        simpa using (Complex.ofRealCLM.hasDerivAt (x := x)).const_mul a
      have h2 : HasDerivAt (fun α : ℝ => Complex.exp (a * (α : ℂ)))
          (Complex.exp (a * (x : ℂ)) * a) x :=
        (Complex.hasDerivAt_exp (a * (x : ℂ))).comp x h1
      simpa [mul_div_cancel_right₀ _ ha] using h2.div_const a
    have hint : IntervalIntegrable (fun α : ℝ => Complex.exp (a * (α : ℂ))) volume c (c + 1) := by
      exact (Continuous.intervalIntegrable (by fun_prop) c (c + 1))
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
    have hexp : Complex.exp (a * ((c + 1 : ℝ) : ℂ)) = Complex.exp (a * (c : ℂ)) := by
      have hmul : a * ((c + 1 : ℝ) : ℂ) = a * (c : ℂ) + (k : ℂ) * (2 * Real.pi * Complex.I) := by
        simp only [a, Complex.ofReal_add, Complex.ofReal_one]
        ring
      rw [hmul, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
    rw [hexp, sub_self]

private lemma goldbachWeighted_eq_intervalIntegral (N : ℕ) (hN : 2 ≤ N) (c : ℝ) :
    (goldbachWeighted N : ℂ) = ∫ α in c..(c + 1), goldbachIntegrand N α := by
  have hexpand : ∀ α : ℝ, goldbachIntegrand N α =
      ∑ m₁ ∈ Finset.Icc 1 N, ∑ m₂ ∈ Finset.Icc 1 N,
        ((Lam m₁ * Lam m₂ : ℝ) : ℂ) *
          Complex.exp (2 * Real.pi * Complex.I * (((m₁ : ℤ) + (m₂ : ℤ) - (N : ℤ) : ℤ) : ℂ) * (α : ℂ)) := by
    intro α
    unfold goldbachIntegrand expSum
    rw [sq, Finset.sum_mul, Finset.sum_mul]
    refine Finset.sum_congr rfl fun m₁ _ => ?_
    rw [Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun m₂ _ => ?_
    push_cast
    calc (Lam m₁ : ℂ) * Complex.exp (2 * Real.pi * Complex.I * (m₁ : ℂ) * (α : ℂ)) *
          ((Lam m₂ : ℂ) * Complex.exp (2 * Real.pi * Complex.I * (m₂ : ℂ) * (α : ℂ))) *
          Complex.exp (-(2 * Real.pi * Complex.I * (N : ℂ) * (α : ℂ)))
        = (Lam m₁ : ℂ) * (Lam m₂ : ℂ) *
            (Complex.exp (2 * Real.pi * Complex.I * (m₁ : ℂ) * (α : ℂ)) *
              Complex.exp (2 * Real.pi * Complex.I * (m₂ : ℂ) * (α : ℂ)) *
              Complex.exp (-(2 * Real.pi * Complex.I * (N : ℂ) * (α : ℂ)))) := by ring
      _ = (Lam m₁ : ℂ) * (Lam m₂ : ℂ) *
            Complex.exp (2 * Real.pi * Complex.I * ((m₁ : ℂ) + (m₂ : ℂ) - (N : ℂ)) * (α : ℂ)) := by
            rw [← Complex.exp_add, ← Complex.exp_add]
            congr 2
            ring
  simp_rw [hexpand]
  rw [intervalIntegral.integral_finsetSum]
  · have hinner : ∀ m₁ : ℕ,
        ∫ α in c..(c + 1), ∑ m₂ ∈ Finset.Icc 1 N,
          ((Lam m₁ * Lam m₂ : ℝ) : ℂ) *
            Complex.exp (2 * Real.pi * Complex.I * (((m₁ : ℤ) + (m₂ : ℤ) - (N : ℤ) : ℤ) : ℂ) * (α : ℂ)) =
        ∑ m₂ ∈ Finset.Icc 1 N, ∫ α in c..(c + 1),
          ((Lam m₁ * Lam m₂ : ℝ) : ℂ) *
            Complex.exp (2 * Real.pi * Complex.I * (((m₁ : ℤ) + (m₂ : ℤ) - (N : ℤ) : ℤ) : ℂ) * (α : ℂ)) :=
      fun m₁ => intervalIntegral.integral_finsetSum fun m₂ _ => Continuous.intervalIntegrable (by fun_prop) _ _
    simp_rw [hinner, intervalIntegral.integral_const_mul, intervalIntegral_exp_int]
    unfold goldbachWeighted
    push_cast
    have hsplit : Finset.Icc 1 N = insert N (Finset.Icc 1 (N - 1)) := by
      ext x
      simp only [Finset.mem_Icc, Finset.mem_insert]
      omega
    have hNzero : ∑ m₂ ∈ Finset.Icc 1 N, ((Lam N : ℂ) * (Lam m₂ : ℂ)) *
        (if (N : ℤ) + (m₂ : ℤ) - (N : ℤ) = 0 then (1 : ℂ) else 0) = 0 := by
      refine Finset.sum_eq_zero fun m₂ hm₂ => ?_
      simp only [Finset.mem_Icc] at hm₂
      have hne : (N : ℤ) + (m₂ : ℤ) - (N : ℤ) ≠ 0 := by omega
      rw [if_neg hne, mul_zero]
    have houter :
        ∑ m₁ ∈ Finset.Icc 1 N, ∑ m₂ ∈ Finset.Icc 1 N,
          ((Lam m₁ : ℂ) * (Lam m₂ : ℂ)) *
            (if (m₁ : ℤ) + (m₂ : ℤ) - (N : ℤ) = 0 then (1 : ℂ) else 0) =
        ∑ m₁ ∈ Finset.Icc 1 (N - 1), ∑ m₂ ∈ Finset.Icc 1 N,
          ((Lam m₁ : ℂ) * (Lam m₂ : ℂ)) *
            (if (m₁ : ℤ) + (m₂ : ℤ) - (N : ℤ) = 0 then (1 : ℂ) else 0) := by
      conv_lhs => arg 1; rw [hsplit]
      rw [Finset.sum_insert (by simp; omega), hNzero, zero_add]
    rw [houter]
    refine Finset.sum_congr rfl fun m₁ hm₁ => ?_
    simp only [Finset.mem_Icc] at hm₁
    have hmem : N - m₁ ∈ Finset.Icc 1 N := by
      simp only [Finset.mem_Icc]
      omega
    rw [Finset.sum_eq_single (N - m₁)]
    · have heq : (m₁ : ℤ) + ((N - m₁ : ℕ) : ℤ) - (N : ℤ) = 0 := by omega
      rw [if_pos heq, mul_one]
    · intro m₂ _ hne
      have hne' : (m₁ : ℤ) + (m₂ : ℤ) - (N : ℤ) ≠ 0 := by omega
      rw [if_neg hne', mul_zero]
    · intro hnot
      exact absurd hmem hnot
  · intro m₁ _
    exact Continuous.intervalIntegrable (by fun_prop) _ _

private lemma goldbachWeighted_eq_major_add_minor (N : ℕ) (hN : 4 ≤ N) :
    (goldbachWeighted N : ℂ) = majorIntegral N + minorIntegral N := by
  have hsub : majorArcs N ⊆ Set.Icc (-arcWidth N) (1 - arcWidth N) := majorArcs_subset N hN
  have hint : IntegrableOn (goldbachIntegrand N) (Set.Icc (-arcWidth N) (1 - arcWidth N)) volume :=
    (continuous_goldbachIntegrand N).integrableOn_Icc
  have hunion : majorArcs N ∪ minorArcs N = Set.Icc (-arcWidth N) (1 - arcWidth N) :=
    Set.union_sdiff_cancel hsub
  have hdisj : Disjoint (majorArcs N) (minorArcs N) := disjoint_sdiff_self_right
  have hsplit : majorIntegral N + minorIntegral N =
      ∫ α in Set.Icc (-arcWidth N) (1 - arcWidth N), goldbachIntegrand N α := by
    unfold majorIntegral minorIntegral
    rw [← MeasureTheory.setIntegral_union hdisj (measurableSet_minorArcs N)
      (hint.mono_set hsub) (hint.mono_set Set.sdiff_subset), hunion]
  rw [hsplit, MeasureTheory.integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le (by linarith : -arcWidth N ≤ 1 - arcWidth N)]
  have h1 : -arcWidth N + 1 = 1 - arcWidth N := by ring
  rw [← h1]
  exact goldbachWeighted_eq_intervalIntegral N (by omega) (-arcWidth N)

end CircleMethod

section PrimePowerAndPartialSummation

private noncomputable def primeWeighted (N : ℕ) : ℝ :=
  ∑ m ∈ (Finset.Icc 1 (N - 1)).filter (fun m => m.Prime ∧ (N - m).Prime), Lam m * Lam (N - m)

private noncomputable def primePowWeighted (N : ℕ) : ℝ :=
  ∑ m ∈ (Finset.Icc 1 (N - 1)).filter (fun m => ¬ (m.Prime ∧ (N - m).Prime)), Lam m * Lam (N - m)

private def orderedCount (N : ℕ) : ℕ :=
  ((Finset.Icc 1 (N - 1)).filter (fun m => m.Prime ∧ (N - m).Prime)).card

private lemma goldbachWeighted_eq_split (N : ℕ) :
    goldbachWeighted N = primeWeighted N + primePowWeighted N := by
  unfold goldbachWeighted primeWeighted primePowWeighted
  exact (Finset.sum_filter_add_sum_filter_not (Finset.Icc 1 (N - 1))
    (fun m => m.Prime ∧ (N - m).Prime) (fun m => Lam m * Lam (N - m))).symm

private lemma properPrimePow_card_le (N : ℕ) :
    ((Finset.Icc 1 N).filter (fun k => IsPrimePow k ∧ ¬ k.Prime)).card ≤
      Nat.sqrt N * (Nat.log 2 N + 1) := by
  classical
  let f : ℕ × ℕ → ℕ := fun p => p.1 ^ p.2
  have hsub : (Finset.Icc 1 N).filter (fun k => IsPrimePow k ∧ ¬ k.Prime) ⊆
      ((Finset.Icc 1 (Nat.sqrt N)) ×ˢ (Finset.Icc 0 (Nat.log 2 N))).image f := by
    intro k hk
    simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_image, Finset.mem_product,
      Prod.exists] at hk ⊢
    obtain ⟨⟨hk1, hkN⟩, hpp, hnp⟩ := hk
    obtain ⟨p, e, hp, he, rfl⟩ := (isPrimePow_nat_iff k).mp hpp
    have hp_prime : p.Prime := hp
    have he2 : 2 ≤ e := by
      by_contra hlt
      have he1 : e = 1 := by omega
      subst he1
      simp only [pow_one] at hnp
      exact hnp hp_prime
    have hp_sq : p ^ 2 ≤ N := le_trans (Nat.pow_le_pow_right hp_prime.pos he2) hkN
    have hp_le_sqrt : p ≤ Nat.sqrt N := Nat.le_sqrt.mpr (by simpa [sq] using hp_sq)
    have h2e : 2 ^ e ≤ N := le_trans (Nat.pow_le_pow_left hp_prime.two_le e) hkN
    have he_le_log : e ≤ Nat.log 2 N := Nat.le_log_of_pow_le (by norm_num) h2e
    exact ⟨p, e, ⟨⟨hp_prime.pos, hp_le_sqrt⟩, ⟨Nat.zero_le e, he_le_log⟩⟩, rfl⟩
  calc ((Finset.Icc 1 N).filter (fun k => IsPrimePow k ∧ ¬ k.Prime)).card
      ≤ (((Finset.Icc 1 (Nat.sqrt N)) ×ˢ (Finset.Icc 0 (Nat.log 2 N))).image f).card :=
        Finset.card_le_card hsub
    _ ≤ ((Finset.Icc 1 (Nat.sqrt N)) ×ˢ (Finset.Icc 0 (Nat.log 2 N))).card :=
        Finset.card_image_le
    _ = Nat.sqrt N * (Nat.log 2 N + 1) := by
        rw [Finset.card_product, Nat.card_Icc, Nat.card_Icc]
        simp

private lemma primePowWeighted_nonneg (N : ℕ) : 0 ≤ primePowWeighted N := by
  unfold primePowWeighted Lam
  exact Finset.sum_nonneg fun _ _ =>
    mul_nonneg ArithmeticFunction.vonMangoldt_nonneg ArithmeticFunction.vonMangoldt_nonneg

private lemma primePowWeighted_le (N : ℕ) (hN : 2 ≤ N) :
    primePowWeighted N ≤
      2 * (Real.log (N : ℝ)) ^ 2 * ((Nat.sqrt N : ℝ) * ((Nat.log 2 N : ℝ) + 1)) := by
  classical
  let S := (Finset.Icc 1 (N - 1)).filter (fun m => ¬ (m.Prime ∧ (N - m).Prime))
  let P := (Finset.Icc 1 N).filter (fun k => IsPrimePow k ∧ ¬ k.Prime)
  let S1 := S.filter (fun m => IsPrimePow m ∧ ¬ m.Prime)
  let S2 := S.filter (fun m => IsPrimePow (N - m) ∧ ¬ (N - m).Prime)
  have hlogN_nonneg : 0 ≤ Real.log (N : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ N))
  have hterm_le : ∀ m ∈ S, Lam m * Lam (N - m) ≤ (Real.log (N : ℝ)) ^ 2 := by
    intro m hm
    simp only [S, Finset.mem_filter, Finset.mem_Icc] at hm
    have h1 : Lam m ≤ Real.log (N : ℝ) := by
      unfold Lam
      exact le_trans ArithmeticFunction.vonMangoldt_le_log
        (Real.log_le_log (by exact_mod_cast hm.1.1) (by exact_mod_cast (by omega : m ≤ N)))
    have h2 : Lam (N - m) ≤ Real.log (N : ℝ) := by
      unfold Lam
      exact le_trans ArithmeticFunction.vonMangoldt_le_log
        (Real.log_le_log (by exact_mod_cast (by omega : 1 ≤ N - m))
          (by exact_mod_cast (by omega : N - m ≤ N)))
    rw [sq]
    exact mul_le_mul h1 h2 ArithmeticFunction.vonMangoldt_nonneg hlogN_nonneg
  have hzero : ∀ m ∈ S, m ∉ S1 ∪ S2 → Lam m * Lam (N - m) = 0 := by
    intro m hm hnot
    simp only [S, S1, S2, Finset.mem_union, Finset.mem_filter, not_or] at hm hnot
    by_cases hpp1 : IsPrimePow m
    · have hp1 : m.Prime := by tauto
      by_cases hpp2 : IsPrimePow (N - m)
      · have hp2 : (N - m).Prime := by tauto
        exact absurd ⟨hp1, hp2⟩ hm.2
      · unfold Lam
        rw [ArithmeticFunction.vonMangoldt_eq_zero_iff.mpr hpp2, mul_zero]
    · unfold Lam
      rw [ArithmeticFunction.vonMangoldt_eq_zero_iff.mpr hpp1, zero_mul]
  have hS1_sub : S1 ⊆ P := by
    intro m hm
    simp only [S1, S, P, Finset.mem_filter, Finset.mem_Icc] at hm ⊢
    exact ⟨⟨hm.1.1.1, by omega⟩, hm.2⟩
  have hS2_card : S2.card ≤ P.card := by
    have hinj : Set.InjOn (fun m => N - m) (S2 : Set ℕ) := by
      intro a ha b hb hab
      dsimp only at hab
      simp only [Finset.mem_coe, S2, S, Finset.mem_filter, Finset.mem_Icc] at ha hb
      omega
    have himg : S2.image (fun m => N - m) ⊆ P := by
      intro k hk
      simp only [Finset.mem_image, S2, S, P, Finset.mem_filter, Finset.mem_Icc] at hk ⊢
      obtain ⟨m, ⟨⟨⟨hm1, hm2⟩, _⟩, hpp2⟩, rfl⟩ := hk
      exact ⟨⟨by omega, by omega⟩, hpp2⟩
    calc S2.card = (S2.image (fun m => N - m)).card := (Finset.card_image_of_injOn hinj).symm
      _ ≤ P.card := Finset.card_le_card himg
  have hsum_eq : primePowWeighted N = ∑ m ∈ S1 ∪ S2, Lam m * Lam (N - m) := by
    unfold primePowWeighted
    symm
    refine Finset.sum_subset (Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _)) ?_
    intro m hm hnot
    exact hzero m hm hnot
  rw [hsum_eq]
  have hsum_le : ∑ m ∈ S1 ∪ S2, Lam m * Lam (N - m) ≤ ((S1 ∪ S2).card : ℝ) * (Real.log (N : ℝ)) ^ 2 := by
    calc ∑ m ∈ S1 ∪ S2, Lam m * Lam (N - m)
        ≤ ∑ _m ∈ S1 ∪ S2, (Real.log (N : ℝ)) ^ 2 := by
          refine Finset.sum_le_sum fun m hm => hterm_le m ?_
          exact (Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _)) hm
      _ = ((S1 ∪ S2).card : ℝ) * (Real.log (N : ℝ)) ^ 2 := by simp
  have hcard_le : ((S1 ∪ S2).card : ℝ) ≤ 2 * ((Nat.sqrt N : ℝ) * ((Nat.log 2 N : ℝ) + 1)) := by
    have hc1 : (S1 ∪ S2).card ≤ 2 * P.card := by
      have hu := Finset.card_union_le S1 S2
      have h1 := Finset.card_le_card hS1_sub
      omega
    have hc2 : P.card ≤ Nat.sqrt N * (Nat.log 2 N + 1) := properPrimePow_card_le N
    have hc3 : (S1 ∪ S2).card ≤ 2 * (Nat.sqrt N * (Nat.log 2 N + 1)) := by omega
    exact_mod_cast hc3
  have hsq_nonneg : 0 ≤ (Real.log (N : ℝ)) ^ 2 := sq_nonneg _
  calc ∑ m ∈ S1 ∪ S2, Lam m * Lam (N - m)
      ≤ ((S1 ∪ S2).card : ℝ) * (Real.log (N : ℝ)) ^ 2 := hsum_le
    _ ≤ (2 * ((Nat.sqrt N : ℝ) * ((Nat.log 2 N : ℝ) + 1))) * (Real.log (N : ℝ)) ^ 2 :=
        mul_le_mul_of_nonneg_right hcard_le hsq_nonneg
    _ = 2 * (Real.log (N : ℝ)) ^ 2 * ((Nat.sqrt N : ℝ) * ((Nat.log 2 N : ℝ) + 1)) := by ring

private lemma nat_log2_le_real_log (N : ℕ) (hN : 1 ≤ N) :
    (Nat.log 2 N : ℝ) ≤ Real.log (N : ℝ) / Real.log 2 := by
  have hpow : (2 : ℝ) ^ (Nat.log 2 N) ≤ (N : ℝ) := by
    exact_mod_cast Nat.pow_log_le_self 2 (by omega)
  have hlog := Real.log_le_log (by positivity) hpow
  rw [Real.log_pow] at hlog
  rw [le_div_iff₀ (Real.log_pos (by norm_num))]
  exact hlog

private lemma primePowWeighted_isLittleO :
    (fun n : ℕ => primePowWeighted (2 * n)) =o[Filter.atTop] (fun n : ℕ => (2 * n : ℝ)) := by
  have hlog_lim : Tendsto (fun x : ℝ => (Real.log x) ^ 3 / x ^ (1 / 2 : ℝ))
      Filter.atTop (𝓝 0) := by
    have h := isLittleO_log_rpow_atTop (show (0 : ℝ) < 1 / 6 by norm_num)
    have hlim : Tendsto (fun x : ℝ => Real.log x / x ^ (1 / 6 : ℝ)) Filter.atTop (𝓝 0) := by
      simpa using h.tendsto_div_nhds_zero
    have hcub : Tendsto (fun x : ℝ => (Real.log x / x ^ (1 / 6 : ℝ)) ^ 3) Filter.atTop (𝓝 (0 ^ 3)) :=
      hlim.pow 3
    rw [zero_pow (by norm_num)] at hcub
    refine hcub.congr' ?_
    filter_upwards [Filter.eventually_ge_atTop (1 : ℝ)] with x hx
    rw [div_pow, ← Real.rpow_natCast (x ^ (1 / 6 : ℝ)) 3, ← Real.rpow_mul (by linarith)]
    norm_num
  have hcomp : Tendsto (fun n : ℕ => (Real.log (2 * n : ℝ)) ^ 3 / ((2 * n : ℝ)) ^ (1 / 2 : ℝ))
      Filter.atTop (𝓝 0) := by
    have h2n : Tendsto (fun n : ℕ => (2 * n : ℝ)) Filter.atTop Filter.atTop :=
      (tendsto_natCast_atTop_atTop.const_mul_atTop (by norm_num : (0 : ℝ) < 2))
    exact hlog_lim.comp h2n
  rw [Asymptotics.isLittleO_iff_tendsto' (by
    filter_upwards [Filter.eventually_ge_atTop 1] with n hn h0
    exfalso
    have : (0 : ℝ) < (2 * n : ℝ) := by positivity
    linarith)]
  have hbound : ∀ᶠ n : ℕ in Filter.atTop,
      0 ≤ primePowWeighted (2 * n) / (2 * n : ℝ) ∧
      primePowWeighted (2 * n) / (2 * n : ℝ) ≤
        (2 * (1 / Real.log 2 + 1)) * ((Real.log (2 * n : ℝ)) ^ 3 / ((2 * n : ℝ)) ^ (1 / 2 : ℝ)) := by
    filter_upwards [Filter.eventually_ge_atTop 4] with n hn
    have h2n : 2 ≤ 2 * n := by omega
    have h2npos : (0 : ℝ) < (2 * n : ℝ) := by positivity
    have hlog1 : (1 : ℝ) ≤ Real.log (2 * n : ℝ) := by
      have he : Real.exp 1 ≤ (2 * n : ℝ) := by
        have h3 : (3 : ℝ) ≤ (2 * n : ℝ) := by exact_mod_cast (by omega : 3 ≤ 2 * n)
        linarith [Real.exp_one_lt_d9]
      simpa using Real.log_le_log (Real.exp_pos 1) he
    constructor
    · exact div_nonneg (primePowWeighted_nonneg _) (le_of_lt h2npos)
    · have hle := primePowWeighted_le (2 * n) h2n
      push_cast at hle
      have hsqrt : (Nat.sqrt (2 * n) : ℝ) ≤ ((2 * n : ℝ)) ^ (1 / 2 : ℝ) := by
        rw [← Real.sqrt_eq_rpow]
        refine Real.le_sqrt_of_sq_le ?_
        have hsq : (Nat.sqrt (2 * n)) ^ 2 ≤ 2 * n := by simpa [sq] using Nat.sqrt_le (2 * n)
        have hsq' : ((Nat.sqrt (2 * n) : ℝ)) ^ 2 ≤ ((2 * n : ℕ) : ℝ) := by exact_mod_cast hsq
        push_cast at hsq'
        exact hsq'
      have hlog2 : (Nat.log 2 (2 * n) : ℝ) + 1 ≤ (1 / Real.log 2 + 1) * Real.log (2 * n : ℝ) := by
        have hl := nat_log2_le_real_log (2 * n) (by omega)
        push_cast at hl
        have : Real.log (2 * n : ℝ) / Real.log 2 = (1 / Real.log 2) * Real.log (2 * n : ℝ) := by ring
        nlinarith
      have hprod_le : primePowWeighted (2 * n) ≤
          2 * (1 / Real.log 2 + 1) * (Real.log (2 * n : ℝ)) ^ 3 * ((2 * n : ℝ)) ^ (1 / 2 : ℝ) := by
        have h1 : (Nat.sqrt (2 * n) : ℝ) * ((Nat.log 2 (2 * n) : ℝ) + 1) ≤
            ((2 * n : ℝ)) ^ (1 / 2 : ℝ) * ((1 / Real.log 2 + 1) * Real.log (2 * n : ℝ)) := by
          exact mul_le_mul hsqrt hlog2 (by positivity) (by positivity)
        have h2 : 2 * (Real.log (2 * n : ℝ)) ^ 2 * ((Nat.sqrt (2 * n) : ℝ) * ((Nat.log 2 (2 * n) : ℝ) + 1)) ≤
            2 * (Real.log (2 * n : ℝ)) ^ 2 *
              (((2 * n : ℝ)) ^ (1 / 2 : ℝ) * ((1 / Real.log 2 + 1) * Real.log (2 * n : ℝ))) :=
          mul_le_mul_of_nonneg_left h1 (by positivity)
        linarith
      have hdiv_eq : ((2 * n : ℝ)) ^ (1 / 2 : ℝ) / (2 * n : ℝ) = 1 / ((2 * n : ℝ)) ^ (1 / 2 : ℝ) := by
        have hr : ((2 * n : ℝ)) ^ (1 / 2 : ℝ) * ((2 * n : ℝ)) ^ (1 / 2 : ℝ) = (2 * n : ℝ) := by
          rw [← Real.rpow_add h2npos]
          norm_num
        have hne : ((2 * n : ℝ)) ^ (1 / 2 : ℝ) ≠ 0 := by positivity
        field_simp [hne, h2npos.ne']
        linarith
      rw [div_le_iff₀ h2npos]
      calc primePowWeighted (2 * n)
          ≤ 2 * (1 / Real.log 2 + 1) * (Real.log (2 * n : ℝ)) ^ 3 * ((2 * n : ℝ)) ^ (1 / 2 : ℝ) := hprod_le
        _ = 2 * (1 / Real.log 2 + 1) * ((Real.log (2 * n : ℝ)) ^ 3 / ((2 * n : ℝ)) ^ (1 / 2 : ℝ)) * (2 * n : ℝ) := by
            have hne : ((2 * n : ℝ)) ^ (1 / 2 : ℝ) ≠ 0 := by positivity
            have hr : ((2 * n : ℝ)) ^ (1 / 2 : ℝ) * ((2 * n : ℝ)) ^ (1 / 2 : ℝ) = (2 * n : ℝ) := by
              rw [← Real.rpow_add h2npos]; norm_num
            field_simp [hne]
            nlinarith
  have hupper : Tendsto (fun n : ℕ =>
      (2 * (1 / Real.log 2 + 1)) * ((Real.log (2 * n : ℝ)) ^ 3 / ((2 * n : ℝ)) ^ (1 / 2 : ℝ)))
      Filter.atTop (𝓝 0) := by
    simpa using hcomp.const_mul (2 * (1 / Real.log 2 + 1))
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupper
    (hbound.mono fun _ h => h.1) (hbound.mono fun _ h => h.2)

private lemma orderedCount_eq_two_mul_rep (n : ℕ) (hn : 2 ≤ n) :
    orderedCount (2 * n) + (if n.Prime then 1 else 0) = 2 * representationCount (2 * n) := by
  classical
  let S := (Finset.Icc 1 (2 * n - 1)).filter (fun m => m.Prime ∧ (2 * n - m).Prime)
  let Slt := S.filter (fun m => m < n)
  let Sgt := S.filter (fun m => n < m)
  let Seq := S.filter (fun m => m = n)
  let Sle := S.filter (fun m => m ≤ n)
  have hrep : representationCount (2 * n) = Sle.card := by
    unfold representationCount
    congr 1
    ext p
    simp only [Sle, S, Finset.mem_filter, Finset.mem_range, Finset.mem_Icc]
    constructor
    · rintro ⟨hp_lt, hp, hq, hle⟩
      have hp1 : 1 ≤ p := hp.one_le
      have hp_le_n : p ≤ n := by omega
      exact ⟨⟨⟨hp1, by omega⟩, hp, hq⟩, hp_le_n⟩
    · rintro ⟨⟨⟨_, _⟩, hp, hq⟩, hle⟩
      exact ⟨by omega, hp, hq, by omega⟩
  have hbij : Sgt.card = Slt.card := by
    symm
    refine Finset.card_bij (fun m _ => 2 * n - m) ?_ ?_ ?_
    · intro m hm
      simp only [Slt, Sgt, S, Finset.mem_filter, Finset.mem_Icc] at hm ⊢
      obtain ⟨⟨⟨hm1, _⟩, hp, hq⟩, hlt⟩ := hm
      have hsub : 2 * n - (2 * n - m) = m := by omega
      exact ⟨⟨⟨by omega, by omega⟩, hq, by rwa [hsub]⟩, by omega⟩
    · intro a ha b hb hab
      simp only [Slt, S, Finset.mem_filter, Finset.mem_Icc] at ha hb
      omega
    · intro m hm
      simp only [Slt, Sgt, S, Finset.mem_filter, Finset.mem_Icc] at hm ⊢
      obtain ⟨⟨⟨_, hm2⟩, hp, hq⟩, hgt⟩ := hm
      refine ⟨2 * n - m, ⟨⟨⟨by omega, by omega⟩, hq, ?_⟩, by omega⟩, by omega⟩
      have hsub : 2 * n - (2 * n - m) = m := by omega
      rwa [hsub]
  have hpart1 : S.card = Sle.card + Sgt.card := by
    have hdisj : Disjoint Sle Sgt := by
      rw [Finset.disjoint_filter]
      intro m _ h1 h2; omega
    have hu : Sle ∪ Sgt = S := by
      ext m
      simp only [Sle, Sgt, Finset.mem_union, Finset.mem_filter]
      constructor
      · rintro (⟨hm, _⟩ | ⟨hm, _⟩) <;> exact hm
      · intro hm
        by_cases h : m ≤ n
        · exact Or.inl ⟨hm, h⟩
        · exact Or.inr ⟨hm, by omega⟩
    rw [← hu, Finset.card_union_of_disjoint hdisj]
  have hpart2 : Sle.card = Slt.card + Seq.card := by
    have hdisj : Disjoint Slt Seq := by
      rw [Finset.disjoint_filter]
      intro m _ h1 h2; omega
    have hu : Slt ∪ Seq = Sle := by
      ext m
      simp only [Slt, Seq, Sle, Finset.mem_union, Finset.mem_filter]
      constructor
      · rintro (⟨hm, h1⟩ | ⟨hm, h2⟩) <;> exact ⟨hm, by omega⟩
      · rintro ⟨hm, hle⟩
        by_cases h : m < n
        · exact Or.inl ⟨hm, h⟩
        · exact Or.inr ⟨hm, by omega⟩
    rw [← hu, Finset.card_union_of_disjoint hdisj]
  have hSeq : Seq.card = if n.Prime then 1 else 0 := by
    by_cases hnp : n.Prime
    · rw [if_pos hnp]
      have hEq : Seq = {n} := by
        ext m
        simp only [Seq, S, Finset.mem_filter, Finset.mem_Icc, Finset.mem_singleton]
        constructor
        · rintro ⟨_, rfl⟩; rfl
        · rintro rfl
          have hsub : 2 * m - m = m := by omega
          exact ⟨⟨⟨by omega, by omega⟩, hnp, by rwa [hsub]⟩, rfl⟩
      rw [hEq, Finset.card_singleton]
    · rw [if_neg hnp]
      have hEq : Seq = ∅ := by
        ext m
        simp only [Seq, S, Finset.mem_filter, Finset.notMem_empty, iff_false]
        rintro ⟨⟨_, hp, _⟩, rfl⟩
        exact hnp hp
      rw [hEq, Finset.card_empty]
  change S.card + (if n.Prime then 1 else 0) = 2 * representationCount (2 * n)
  rw [hrep]
  omega

private lemma primeWeighted_le_orderedCount (N : ℕ) (hN : 2 ≤ N) :
    primeWeighted N ≤ (Real.log (N : ℝ)) ^ 2 * (orderedCount N : ℝ) := by
  unfold primeWeighted orderedCount
  have hlogN : 0 ≤ Real.log (N : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ N))
  calc ∑ m ∈ (Finset.Icc 1 (N - 1)).filter (fun m => m.Prime ∧ (N - m).Prime), Lam m * Lam (N - m)
      ≤ ∑ _m ∈ (Finset.Icc 1 (N - 1)).filter (fun m => m.Prime ∧ (N - m).Prime), (Real.log (N : ℝ)) ^ 2 := by
        refine Finset.sum_le_sum fun m hm => ?_
        simp only [Finset.mem_filter, Finset.mem_Icc] at hm
        unfold Lam
        rw [ArithmeticFunction.vonMangoldt_apply_prime hm.2.1,
          ArithmeticFunction.vonMangoldt_apply_prime hm.2.2, sq]
        exact mul_le_mul
          (Real.log_le_log (by exact_mod_cast hm.1.1) (by exact_mod_cast (by omega : m ≤ N)))
          (Real.log_le_log (by exact_mod_cast (by omega : 1 ≤ N - m)) (by exact_mod_cast (by omega : N - m ≤ N)))
          (Real.log_nonneg (by exact_mod_cast hm.2.2.one_le)) hlogN
    _ = (Real.log (N : ℝ)) ^ 2 *
          (((Finset.Icc 1 (N - 1)).filter (fun m => m.Prime ∧ (N - m).Prime)).card : ℝ) := by
        simp [mul_comm]

private lemma orderedCount_le_two_mul_add_div (N Y : ℕ) (hY : 2 ≤ Y) :
    (orderedCount N : ℝ) ≤ 2 * (Y : ℝ) + primeWeighted N / (Real.log (Y : ℝ)) ^ 2 := by
  classical
  let S := (Finset.Icc 1 (N - 1)).filter (fun m => m.Prime ∧ (N - m).Prime)
  let Sbulk := S.filter (fun m => Y ≤ m ∧ Y ≤ N - m)
  let Sleft := S.filter (fun m => m < Y)
  let Sright := S.filter (fun m => N - m < Y)
  have hlogY_pos : 0 < Real.log (Y : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < Y))
  have hlogY2_pos : 0 < (Real.log (Y : ℝ)) ^ 2 := sq_pos_of_pos hlogY_pos
  have hcover : S ⊆ Sleft ∪ Sright ∪ Sbulk := by
    intro m hm
    simp only [Sleft, Sright, Sbulk, Finset.mem_union, Finset.mem_filter]
    by_cases h1 : m < Y
    · exact Or.inl (Or.inl ⟨hm, h1⟩)
    · by_cases h2 : N - m < Y
      · exact Or.inl (Or.inr ⟨hm, h2⟩)
      · exact Or.inr ⟨hm, by omega, by omega⟩
  have hSleft_card : Sleft.card ≤ Y := by
    have hsub : Sleft ⊆ Finset.range Y := by
      intro m hm
      simp only [Sleft, Finset.mem_filter, Finset.mem_range] at hm ⊢
      exact hm.2
    exact (Finset.card_le_card hsub).trans (by simp)
  have hSright_card : Sright.card ≤ Y := by
    have hinj : Set.InjOn (fun m => N - m) (Sright : Set ℕ) := by
      intro a ha b hb hab
      dsimp only at hab
      simp only [Finset.mem_coe, Sright, S, Finset.mem_filter, Finset.mem_Icc] at ha hb
      omega
    have himg : Sright.image (fun m => N - m) ⊆ Finset.range Y := by
      intro k hk
      simp only [Finset.mem_image, Sright, Finset.mem_filter, Finset.mem_range] at hk ⊢
      obtain ⟨m, ⟨_, hlt⟩, rfl⟩ := hk
      exact hlt
    calc Sright.card = (Sright.image (fun m => N - m)).card := (Finset.card_image_of_injOn hinj).symm
      _ ≤ (Finset.range Y).card := Finset.card_le_card himg
      _ = Y := by simp
  have hcard_le : S.card ≤ 2 * Y + Sbulk.card := by
    have h1 := Finset.card_le_card hcover
    have h2 := Finset.card_union_le (Sleft ∪ Sright) Sbulk
    have h3 := Finset.card_union_le Sleft Sright
    omega
  have hbulk_le : (Sbulk.card : ℝ) * (Real.log (Y : ℝ)) ^ 2 ≤ primeWeighted N := by
    unfold primeWeighted
    calc (Sbulk.card : ℝ) * (Real.log (Y : ℝ)) ^ 2
        = ∑ _m ∈ Sbulk, (Real.log (Y : ℝ)) ^ 2 := by simp
      _ ≤ ∑ m ∈ Sbulk, Lam m * Lam (N - m) := by
          refine Finset.sum_le_sum fun m hm => ?_
          simp only [Sbulk, S, Finset.mem_filter, Finset.mem_Icc] at hm
          unfold Lam
          rw [ArithmeticFunction.vonMangoldt_apply_prime hm.1.2.1,
            ArithmeticFunction.vonMangoldt_apply_prime hm.1.2.2, sq]
          exact mul_le_mul
            (Real.log_le_log (by exact_mod_cast (by omega : 0 < Y)) (by exact_mod_cast hm.2.1))
            (Real.log_le_log (by exact_mod_cast (by omega : 0 < Y)) (by exact_mod_cast hm.2.2))
            (le_of_lt hlogY_pos)
            (Real.log_nonneg (by exact_mod_cast hm.1.2.1.one_le))
      _ ≤ ∑ m ∈ S, Lam m * Lam (N - m) := by
          refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) ?_
          intro _ _ _
          unfold Lam
          exact mul_nonneg ArithmeticFunction.vonMangoldt_nonneg ArithmeticFunction.vonMangoldt_nonneg
  have hbulk_div : (Sbulk.card : ℝ) ≤ primeWeighted N / (Real.log (Y : ℝ)) ^ 2 := by
    rwa [le_div_iff₀ hlogY2_pos]
  have hcard_le_r : (orderedCount N : ℝ) ≤ 2 * (Y : ℝ) + (Sbulk.card : ℝ) := by
    change (S.card : ℝ) ≤ 2 * (Y : ℝ) + (Sbulk.card : ℝ)
    exact_mod_cast hcard_le
  linarith

private lemma log_cutoff_ratio_tendsto_one :
    Tendsto (fun n : ℕ => Real.log ((Nat.floor ((2 * n : ℝ) / (Real.log (2 * n : ℝ)) ^ 3) : ℕ) : ℝ) /
      Real.log (2 * n : ℝ)) Filter.atTop (𝓝 1) := by
  have h2n : Tendsto (fun n : ℕ => (2 * n : ℝ)) Filter.atTop Filter.atTop :=
    tendsto_natCast_atTop_atTop.const_mul_atTop (by norm_num : (0 : ℝ) < 2)
  have hlog2n : Tendsto (fun n : ℕ => Real.log (2 * n : ℝ)) Filter.atTop Filter.atTop :=
    Real.tendsto_log_atTop.comp h2n
  have hloglog : Tendsto (fun n : ℕ => Real.log (Real.log (2 * n : ℝ)) / Real.log (2 * n : ℝ))
      Filter.atTop (𝓝 0) := by
    have h := (isLittleO_log_rpow_atTop (show (0 : ℝ) < 1 by norm_num)).tendsto_div_nhds_zero
    simpa [Real.rpow_one, Function.comp_def] using h.comp hlog2n
  have hdiv_atTop : Tendsto (fun n : ℕ => (2 * n : ℝ) / (Real.log (2 * n : ℝ)) ^ 3)
      Filter.atTop Filter.atTop := by
    have h0 : Tendsto (fun x : ℝ => (Real.log x) ^ 3 / x) Filter.atTop (𝓝 0) := by
      have h := (isLittleO_log_rpow_atTop (show (0 : ℝ) < 1 / 3 by norm_num)).tendsto_div_nhds_zero
      have h3 := h.pow 3
      rw [zero_pow (by norm_num)] at h3
      refine h3.congr' ?_
      filter_upwards [Filter.eventually_ge_atTop (1 : ℝ)] with x hx
      rw [div_pow, ← Real.rpow_natCast (x ^ (1 / 3 : ℝ)) 3, ← Real.rpow_mul (by linarith)]
      norm_num
    have h1 : Tendsto (fun n : ℕ => (Real.log (2 * n : ℝ)) ^ 3 / (2 * n : ℝ)) Filter.atTop (𝓝[>] 0) := by
      rw [tendsto_nhdsWithin_iff]
      refine ⟨h0.comp h2n, ?_⟩
      filter_upwards [Filter.eventually_ge_atTop 2] with n hn
      have : (1 : ℝ) < (2 * n : ℝ) := by exact_mod_cast (by omega : 1 < 2 * n)
      have := Real.log_pos this
      rw [Set.mem_Ioi]
      positivity
    exact (Filter.Tendsto.inv_tendsto_nhdsGT_zero h1).congr fun n => inv_div _ _
  have hbound : ∀ᶠ n : ℕ in Filter.atTop,
      1 - (3 * Real.log (Real.log (2 * n : ℝ)) + Real.log 2) / Real.log (2 * n : ℝ) ≤
        Real.log ((Nat.floor ((2 * n : ℝ) / (Real.log (2 * n : ℝ)) ^ 3) : ℕ) : ℝ) /
          Real.log (2 * n : ℝ) ∧
      Real.log ((Nat.floor ((2 * n : ℝ) / (Real.log (2 * n : ℝ)) ^ 3) : ℕ) : ℝ) /
          Real.log (2 * n : ℝ) ≤ 1 := by
    filter_upwards [hdiv_atTop.eventually_ge_atTop 2, Filter.eventually_ge_atTop 4] with n hY2 hn
    set x : ℝ := (2 * n : ℝ) / (Real.log (2 * n : ℝ)) ^ 3
    have hlogN_pos : 0 < Real.log (2 * n : ℝ) :=
      Real.log_pos (by exact_mod_cast (by omega : 1 < 2 * n))
    have hx_pos : 0 < x := by linarith
    have hfl_ge : x / 2 ≤ (Nat.floor x : ℝ) := by
      have hlt : x - 1 < (Nat.floor x : ℝ) := Nat.sub_one_lt_floor x
      linarith
    have hfl_le : (Nat.floor x : ℝ) ≤ (2 * n : ℝ) := by
      have h1 : (Nat.floor x : ℝ) ≤ x := Nat.floor_le (le_of_lt hx_pos)
      have hlog1 : (1 : ℝ) ≤ Real.log (2 * n : ℝ) := by
        have h3 : (3 : ℝ) ≤ (2 * n : ℝ) := by exact_mod_cast (by omega : 3 ≤ 2 * n)
        have he : Real.exp 1 ≤ (2 * n : ℝ) := by linarith [Real.exp_one_lt_d9]
        simpa using Real.log_le_log (Real.exp_pos 1) he
      have hlog3 : (1 : ℝ) ≤ (Real.log (2 * n : ℝ)) ^ 3 := one_le_pow₀ hlog1
      have h2 : x ≤ (2 * n : ℝ) := div_le_self (by positivity) hlog3
      linarith
    constructor
    · have hlog_ge : Real.log (x / 2) ≤ Real.log (Nat.floor x : ℝ) :=
        Real.log_le_log (by linarith) hfl_ge
      have hexp : Real.log (x / 2) =
          Real.log (2 * n : ℝ) - (3 * Real.log (Real.log (2 * n : ℝ)) + Real.log 2) := by
        rw [Real.log_div (ne_of_gt hx_pos) (by norm_num)]
        simp only [x]
        rw [Real.log_div (by positivity) (by positivity), Real.log_pow]
        ring
      rw [hexp] at hlog_ge
      have hdiv := div_le_div_of_nonneg_right hlog_ge (le_of_lt hlogN_pos)
      rw [sub_div, div_self (ne_of_gt hlogN_pos)] at hdiv
      exact hdiv
    · rw [div_le_one hlogN_pos]
      exact Real.log_le_log (by linarith) hfl_le
  have hlow : Tendsto (fun n : ℕ =>
      1 - (3 * Real.log (Real.log (2 * n : ℝ)) + Real.log 2) / Real.log (2 * n : ℝ))
      Filter.atTop (𝓝 1) := by
    have h1 : Tendsto (fun n : ℕ => 3 * (Real.log (Real.log (2 * n : ℝ)) / Real.log (2 * n : ℝ)) +
        Real.log 2 / Real.log (2 * n : ℝ)) Filter.atTop (𝓝 (3 * 0 + 0)) := by
      exact (hloglog.const_mul 3).add (tendsto_const_nhds.div_atTop hlog2n)
    have h2 : Tendsto (fun n : ℕ =>
        1 - (3 * (Real.log (Real.log (2 * n : ℝ)) / Real.log (2 * n : ℝ)) +
          Real.log 2 / Real.log (2 * n : ℝ))) Filter.atTop (𝓝 (1 - (3 * 0 + 0))) :=
      tendsto_const_nhds.sub h1
    simp only [mul_zero, add_zero, sub_zero] at h2
    refine h2.congr fun n => ?_
    ring
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow tendsto_const_nhds
    (hbound.mono fun _ h => h.1) (hbound.mono fun _ h => h.2)

private lemma repCount_equiv_of_weighted_equiv
    (hw : Asymptotics.IsEquivalent Filter.atTop
      (fun n : ℕ => goldbachWeighted (2 * n))
      (fun n : ℕ => singularSeries (2 * n) * (2 * n : ℝ))) :
    Asymptotics.IsEquivalent Filter.atTop
      (fun n : ℕ => (representationCount (2 * n) : ℝ))
      (fun n : ℕ => predictedCount (2 * n)) := by
  have hS_ge : ∀ n : ℕ, 2 * twinPrimeConstant ≤ singularSeries (2 * n) := fun n =>
    singularSeries_ge (2 * n)
  have hC_pos : 0 < twinPrimeConstant := twinPrimeConstant_pos
  have hS_pos : ∀ n : ℕ, 0 < singularSeries (2 * n) := fun n => singularSeries_pos (2 * n)
  have h2n_atTop : Tendsto (fun n : ℕ => (2 * n : ℝ)) Filter.atTop Filter.atTop :=
    tendsto_natCast_atTop_atTop.const_mul_atTop (by norm_num : (0 : ℝ) < 2)
  have hlog2n_atTop : Tendsto (fun n : ℕ => Real.log (2 * n : ℝ)) Filter.atTop Filter.atTop :=
    Real.tendsto_log_atTop.comp h2n_atTop
  -- Step 1: primeWeighted (2 * n) ~ singularSeries (2 * n) * (2 * n)
  have hpp_o : (fun n : ℕ => primePowWeighted (2 * n)) =o[Filter.atTop]
      (fun n : ℕ => singularSeries (2 * n) * (2 * n : ℝ)) := by
    have hO : (fun n : ℕ => (2 * n : ℝ)) =O[Filter.atTop]
        (fun n : ℕ => singularSeries (2 * n) * (2 * n : ℝ)) := by
      rw [Asymptotics.isBigO_iff]
      refine ⟨1 / (2 * twinPrimeConstant), ?_⟩
      filter_upwards [Filter.eventually_ge_atTop 1] with n hn
      rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by have := hS_pos n; positivity)]
      have hge := hS_ge n
      have h1 : 2 * twinPrimeConstant * (2 * n : ℝ) ≤ singularSeries (2 * n) * (2 * n : ℝ) :=
        mul_le_mul_of_nonneg_right hge (by positivity)
      rw [one_div_mul_eq_div, le_div_iff₀ (by positivity)]
      linarith
    exact primePowWeighted_isLittleO.trans_isBigO hO
  have hprime_equiv : Asymptotics.IsEquivalent Filter.atTop
      (fun n : ℕ => primeWeighted (2 * n))
      (fun n : ℕ => singularSeries (2 * n) * (2 * n : ℝ)) := by
    have heq : (fun n : ℕ => primeWeighted (2 * n)) =
        (fun n : ℕ => goldbachWeighted (2 * n) - primePowWeighted (2 * n)) := by
      ext n
      linarith [goldbachWeighted_eq_split (2 * n)]
    rw [heq]
    exact hw.sub_isLittleO hpp_o
  have hprime_ratio : Tendsto (fun n : ℕ => primeWeighted (2 * n) / (singularSeries (2 * n) * (2 * n : ℝ)))
      Filter.atTop (𝓝 1) := by
    have hz : ∀ᶠ n : ℕ in Filter.atTop, singularSeries (2 * n) * (2 * n : ℝ) ≠ 0 := by
      filter_upwards [Filter.eventually_ge_atTop 1] with n hn
      exact ne_of_gt (mul_pos (hS_pos n) (by positivity))
    exact (Asymptotics.isEquivalent_iff_tendsto_one hz).mp hprime_equiv
  -- Step 2: orderedCount (2 * n) / (2 * predictedCount (2 * n)) -> 1
  have hdiv_atTop : Tendsto (fun n : ℕ => (2 * n : ℝ) / (Real.log (2 * n : ℝ)) ^ 3)
      Filter.atTop Filter.atTop := by
    have h0 : Tendsto (fun x : ℝ => (Real.log x) ^ 3 / x) Filter.atTop (𝓝 0) := by
      have h := (isLittleO_log_rpow_atTop (show (0 : ℝ) < 1 / 3 by norm_num)).tendsto_div_nhds_zero
      have h3 := h.pow 3
      rw [zero_pow (by norm_num)] at h3
      refine h3.congr' ?_
      filter_upwards [Filter.eventually_ge_atTop (1 : ℝ)] with x hx
      rw [div_pow, ← Real.rpow_natCast (x ^ (1 / 3 : ℝ)) 3, ← Real.rpow_mul (by linarith)]
      norm_num
    have h1 : Tendsto (fun n : ℕ => (Real.log (2 * n : ℝ)) ^ 3 / (2 * n : ℝ)) Filter.atTop (𝓝[>] 0) := by
      rw [tendsto_nhdsWithin_iff]
      refine ⟨h0.comp h2n_atTop, ?_⟩
      filter_upwards [Filter.eventually_ge_atTop 2] with n hn
      have : (1 : ℝ) < (2 * n : ℝ) := by exact_mod_cast (by omega : 1 < 2 * n)
      have := Real.log_pos this
      rw [Set.mem_Ioi]
      positivity
    exact (Filter.Tendsto.inv_tendsto_nhdsGT_zero h1).congr fun n => inv_div _ _
  have hord_ratio : Tendsto (fun n : ℕ => (orderedCount (2 * n) : ℝ) / (2 * predictedCount (2 * n)))
      Filter.atTop (𝓝 1) := by
    let Y : ℕ → ℕ := fun n => Nat.floor ((2 * n : ℝ) / (Real.log (2 * n : ℝ)) ^ 3)
    have hupper_lim : Tendsto (fun n : ℕ =>
        1 / (twinPrimeConstant * Real.log (2 * n : ℝ)) +
          (primeWeighted (2 * n) / (singularSeries (2 * n) * (2 * n : ℝ))) /
            (Real.log (Y n : ℝ) / Real.log (2 * n : ℝ)) ^ 2)
        Filter.atTop (𝓝 1) := by
      have hterm1 : Tendsto (fun n : ℕ => 1 / (twinPrimeConstant * Real.log (2 * n : ℝ)))
          Filter.atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop (hlog2n_atTop.const_mul_atTop hC_pos)
      have hterm2 : Tendsto (fun n : ℕ =>
          (primeWeighted (2 * n) / (singularSeries (2 * n) * (2 * n : ℝ))) /
            (Real.log (Y n : ℝ) / Real.log (2 * n : ℝ)) ^ 2)
          Filter.atTop (𝓝 (1 / 1 ^ 2)) :=
        hprime_ratio.div (log_cutoff_ratio_tendsto_one.pow 2) (by norm_num)
      simpa using hterm1.add hterm2
    have hsqueeze : ∀ᶠ n : ℕ in Filter.atTop,
        primeWeighted (2 * n) / (singularSeries (2 * n) * (2 * n : ℝ)) ≤
          (orderedCount (2 * n) : ℝ) / (2 * predictedCount (2 * n)) ∧
        (orderedCount (2 * n) : ℝ) / (2 * predictedCount (2 * n)) ≤
          1 / (twinPrimeConstant * Real.log (2 * n : ℝ)) +
            (primeWeighted (2 * n) / (singularSeries (2 * n) * (2 * n : ℝ))) /
              (Real.log (Y n : ℝ) / Real.log (2 * n : ℝ)) ^ 2 := by
      filter_upwards [hdiv_atTop.eventually_ge_atTop 2, Filter.eventually_ge_atTop 4] with n hY2 hn
      have h2n_pos : (0 : ℝ) < (2 * n : ℝ) := by positivity
      have hlogN_pos : 0 < Real.log (2 * n : ℝ) :=
        Real.log_pos (by exact_mod_cast (by omega : 1 < 2 * n))
      have hpred_eq : 2 * predictedCount (2 * n) =
          singularSeries (2 * n) * (2 * n : ℝ) / (Real.log (2 * n : ℝ)) ^ 2 := by
        rw [predictedCount_eq]
        push_cast
        ring
      have hpred_pos : 0 < 2 * predictedCount (2 * n) := by
        rw [hpred_eq]
        have := hS_pos n
        positivity
      have hY_ge2 : 2 ≤ Y n := Nat.le_floor (by exact_mod_cast hY2)
      have hlogY_pos : 0 < Real.log (Y n : ℝ) :=
        Real.log_pos (by exact_mod_cast (by omega : 1 < Y n))
      constructor
      · have hle := primeWeighted_le_orderedCount (2 * n) (by omega)
        push_cast at hle
        rw [hpred_eq, le_div_iff₀ (by have := hS_pos n; positivity)]
        have h1 : primeWeighted (2 * n) / (Real.log (2 * n : ℝ)) ^ 2 ≤ (orderedCount (2 * n) : ℝ) := by
          rw [div_le_iff₀ (sq_pos_of_pos hlogN_pos)]
          linarith
        have h2 : primeWeighted (2 * n) / (singularSeries (2 * n) * (2 * n : ℝ)) *
            (singularSeries (2 * n) * (2 * n : ℝ) / (Real.log (2 * n : ℝ)) ^ 2) =
            primeWeighted (2 * n) / (Real.log (2 * n : ℝ)) ^ 2 := by
          have := (hS_pos n).ne'
          field_simp
        linarith
      · have hle := orderedCount_le_two_mul_add_div (2 * n) (Y n) hY_ge2
        have h1 : (orderedCount (2 * n) : ℝ) / (2 * predictedCount (2 * n)) ≤
            2 * (Y n : ℝ) / (2 * predictedCount (2 * n)) +
              (primeWeighted (2 * n) / (Real.log (Y n : ℝ)) ^ 2) / (2 * predictedCount (2 * n)) := by
          rw [← add_div]
          exact div_le_div_of_nonneg_right hle (le_of_lt hpred_pos)
        have hY_le : (Y n : ℝ) ≤ (2 * n : ℝ) / (Real.log (2 * n : ℝ)) ^ 3 :=
          Nat.floor_le (by positivity)
        have hpart1 : 2 * (Y n : ℝ) / (2 * predictedCount (2 * n)) ≤
            1 / (twinPrimeConstant * Real.log (2 * n : ℝ)) := by
          rw [hpred_eq]
          have hSge := hS_ge n
          have hdenom_ge : 2 * twinPrimeConstant * (2 * n : ℝ) / (Real.log (2 * n : ℝ)) ^ 2 ≤
              singularSeries (2 * n) * (2 * n : ℝ) / (Real.log (2 * n : ℝ)) ^ 2 := by
            exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hSge (le_of_lt h2n_pos))
              (sq_nonneg _)
          calc 2 * (Y n : ℝ) / (singularSeries (2 * n) * (2 * n : ℝ) / (Real.log (2 * n : ℝ)) ^ 2)
              ≤ 2 * ((2 * n : ℝ) / (Real.log (2 * n : ℝ)) ^ 3) /
                  (2 * twinPrimeConstant * (2 * n : ℝ) / (Real.log (2 * n : ℝ)) ^ 2) := by
                exact div_le_div₀ (by positivity) (by linarith) (by positivity) hdenom_ge
            _ = 1 / (twinPrimeConstant * Real.log (2 * n : ℝ)) := by
                field_simp [hC_pos.ne', h2n_pos.ne', hlogN_pos.ne']
        have hpart2 : (primeWeighted (2 * n) / (Real.log (Y n : ℝ)) ^ 2) / (2 * predictedCount (2 * n)) =
            (primeWeighted (2 * n) / (singularSeries (2 * n) * (2 * n : ℝ))) /
              (Real.log (Y n : ℝ) / Real.log (2 * n : ℝ)) ^ 2 := by
          rw [hpred_eq]
          have := (hS_pos n).ne'
          field_simp [hlogY_pos.ne', hlogN_pos.ne', h2n_pos.ne']
        linarith
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' hprime_ratio hupper_lim
      (hsqueeze.mono fun _ h => h.1) (hsqueeze.mono fun _ h => h.2)
  -- Step 3: representationCount (2 * n) / predictedCount (2 * n) -> 1
  have hpred_atTop : Tendsto (fun n : ℕ => 2 * predictedCount (2 * n)) Filter.atTop Filter.atTop := by
    have hlow_atTop : Tendsto (fun n : ℕ => 2 * twinPrimeConstant * ((2 * n : ℝ) / (Real.log (2 * n : ℝ)) ^ 2))
        Filter.atTop Filter.atTop := by
      have h0 : Tendsto (fun x : ℝ => (Real.log x) ^ 2 / x) Filter.atTop (𝓝 0) := by
        have h := (isLittleO_log_rpow_atTop (show (0 : ℝ) < 1 / 2 by norm_num)).tendsto_div_nhds_zero
        have h2 := h.pow 2
        rw [zero_pow (by norm_num)] at h2
        refine h2.congr' ?_
        filter_upwards [Filter.eventually_ge_atTop (1 : ℝ)] with x hx
        rw [div_pow, ← Real.rpow_natCast (x ^ (1 / 2 : ℝ)) 2, ← Real.rpow_mul (by linarith)]
        norm_num
      have h1 : Tendsto (fun n : ℕ => (Real.log (2 * n : ℝ)) ^ 2 / (2 * n : ℝ)) Filter.atTop (𝓝[>] 0) := by
        rw [tendsto_nhdsWithin_iff]
        refine ⟨h0.comp h2n_atTop, ?_⟩
        filter_upwards [Filter.eventually_ge_atTop 2] with n hn
        have : (1 : ℝ) < (2 * n : ℝ) := by exact_mod_cast (by omega : 1 < 2 * n)
        have := Real.log_pos this
        rw [Set.mem_Ioi]
        positivity
      have hinv : Tendsto (fun n : ℕ => (2 * n : ℝ) / (Real.log (2 * n : ℝ)) ^ 2) Filter.atTop Filter.atTop :=
        (Filter.Tendsto.inv_tendsto_nhdsGT_zero h1).congr fun n => inv_div _ _
      exact hinv.const_mul_atTop (by linarith)
    refine Filter.tendsto_atTop_mono' Filter.atTop ?_ hlow_atTop
    filter_upwards [Filter.eventually_ge_atTop 2] with n hn
    rw [predictedCount_eq]
    push_cast
    have h1 : 2 * (singularSeries (2 * n) * (2 * n : ℝ) / (2 * (Real.log (2 * n : ℝ)) ^ 2)) =
        singularSeries (2 * n) * ((2 * n : ℝ) / (Real.log (2 * n : ℝ)) ^ 2) := by ring
    rw [h1]
    exact mul_le_mul_of_nonneg_right (hS_ge n) (by positivity)
  have hrep_ratio : Tendsto (fun n : ℕ => (representationCount (2 * n) : ℝ) / predictedCount (2 * n))
      Filter.atTop (𝓝 1) := by
    have hdiff : Tendsto (fun n : ℕ =>
        (representationCount (2 * n) : ℝ) / predictedCount (2 * n) -
          (orderedCount (2 * n) : ℝ) / (2 * predictedCount (2 * n)))
        Filter.atTop (𝓝 0) := by
      have hinv : Tendsto (fun n : ℕ => 1 / (2 * predictedCount (2 * n))) Filter.atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop hpred_atTop
      have hbound : ∀ᶠ n : ℕ in Filter.atTop,
          0 ≤ (representationCount (2 * n) : ℝ) / predictedCount (2 * n) -
              (orderedCount (2 * n) : ℝ) / (2 * predictedCount (2 * n)) ∧
          (representationCount (2 * n) : ℝ) / predictedCount (2 * n) -
              (orderedCount (2 * n) : ℝ) / (2 * predictedCount (2 * n)) ≤
            1 / (2 * predictedCount (2 * n)) := by
        filter_upwards [Filter.eventually_ge_atTop 2] with n hn
        have hpred_pos : 0 < predictedCount (2 * n) := by
          rw [predictedCount_eq]
          push_cast
          have h1 := hS_pos n
          have h2 : 0 < Real.log (2 * n : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < 2 * n))
          positivity
        have hrel : (orderedCount (2 * n) : ℝ) + (if n.Prime then (1 : ℝ) else 0) =
            2 * (representationCount (2 * n) : ℝ) := by
          have h := orderedCount_eq_two_mul_rep n hn
          split_ifs at h ⊢ <;> exact_mod_cast h
        have hsub : (representationCount (2 * n) : ℝ) / predictedCount (2 * n) -
            (orderedCount (2 * n) : ℝ) / (2 * predictedCount (2 * n)) =
            (if n.Prime then (1 : ℝ) else 0) / (2 * predictedCount (2 * n)) := by
          field_simp [hpred_pos.ne']
          linarith
        rw [hsub]
        split_ifs
        · exact ⟨by positivity, le_rfl⟩
        · exact ⟨by simp, by rw [zero_div]; positivity⟩
      exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hinv
        (hbound.mono fun _ h => h.1) (hbound.mono fun _ h => h.2)
    have hsum := hord_ratio.add hdiff
    simp only [add_zero] at hsum
    refine hsum.congr fun n => ?_
    ring
  exact Asymptotics.isEquivalent_of_tendsto_one hrep_ratio

end PrimePowerAndPartialSummation

theorem main : H1 → H2 → H3 → type_of% @OMA.S_mo_365621.main := by
  intro h1 h2 h3 _hGoldbach
  have h1' : Asymptotics.IsEquivalent Filter.atTop
      (fun n : ℕ => truncatedSingularSeries (2 * n))
      (fun n : ℕ => singularSeries (2 * n)) := h1
  have h2_nat : (fun n : ℕ => majorIntegral (2 * n) -
      ((truncatedSingularSeries (2 * n) * ((2 * n : ℕ) : ℝ) : ℝ) : ℂ))
      =o[Filter.atTop] (fun n : ℕ => ((singularSeries (2 * n) * ((2 * n : ℕ) : ℝ) : ℝ) : ℂ)) := h2
  have h3_nat : (fun n : ℕ => minorIntegral (2 * n))
      =o[Filter.atTop] (fun n : ℕ => ((singularSeries (2 * n) * ((2 * n : ℕ) : ℝ) : ℝ) : ℂ)) := h3
  have h2' : (fun n : ℕ => majorIntegral (2 * n) -
      ((truncatedSingularSeries (2 * n) * (2 * n : ℝ) : ℝ) : ℂ))
      =o[Filter.atTop] (fun n : ℕ => ((singularSeries (2 * n) * (2 * n : ℝ) : ℝ) : ℂ)) :=
    h2_nat.congr (fun n => by push_cast; rfl) (fun n => by push_cast; rfl)
  have h3' : (fun n : ℕ => minorIntegral (2 * n))
      =o[Filter.atTop] (fun n : ℕ => ((singularSeries (2 * n) * (2 * n : ℝ) : ℝ) : ℂ)) :=
    h3_nat.congr (fun _ => rfl) (fun n => by push_cast; rfl)
  have hsum_o :
      (fun n : ℕ => (majorIntegral (2 * n) + minorIntegral (2 * n)) -
          ((truncatedSingularSeries (2 * n) * (2 * n : ℝ) : ℝ) : ℂ))
        =o[Filter.atTop] (fun n : ℕ => ((singularSeries (2 * n) * (2 * n : ℝ) : ℝ) : ℂ)) := by
    have h := h2'.add h3'
    refine h.congr' (Eventually.of_forall fun n => ?_) EventuallyEq.rfl
    ring
  have hreal_o :
      (fun n : ℕ => goldbachWeighted (2 * n) - truncatedSingularSeries (2 * n) * (2 * n : ℝ))
        =o[Filter.atTop] (fun n : ℕ => singularSeries (2 * n) * (2 * n : ℝ)) := by
    rw [Asymptotics.isLittleO_iff] at hsum_o ⊢
    intro c hc
    filter_upwards [hsum_o hc, Filter.eventually_ge_atTop 2] with n hn hge
    have hsplit := goldbachWeighted_eq_major_add_minor (2 * n) (by omega)
    rw [← hsplit, ← Complex.ofReal_sub, Complex.norm_real, Complex.norm_real] at hn
    exact hn
  have htrunc_o :
      (fun n : ℕ => truncatedSingularSeries (2 * n) * (2 * n : ℝ) -
          singularSeries (2 * n) * (2 * n : ℝ))
        =o[Filter.atTop] (fun n : ℕ => singularSeries (2 * n) * (2 * n : ℝ)) := by
    have h1o : (fun n : ℕ => truncatedSingularSeries (2 * n) - singularSeries (2 * n))
        =o[Filter.atTop] (fun n : ℕ => singularSeries (2 * n)) := h1'
    have hmul := h1o.mul_isBigO (Asymptotics.isBigO_refl (fun n : ℕ => (2 * n : ℝ)) Filter.atTop)
    refine hmul.congr (fun n => by ring) (fun n => rfl)
  have hweighted_equiv :
      Asymptotics.IsEquivalent Filter.atTop
        (fun n : ℕ => goldbachWeighted (2 * n))
        (fun n : ℕ => singularSeries (2 * n) * (2 * n : ℝ)) := by
    change (fun n : ℕ => goldbachWeighted (2 * n) - singularSeries (2 * n) * (2 * n : ℝ))
      =o[Filter.atTop] (fun n : ℕ => singularSeries (2 * n) * (2 * n : ℝ))
    have h := hreal_o.add htrunc_o
    refine h.congr (fun n => by ring) (fun n => rfl)
  exact repCount_equiv_of_weighted_equiv hweighted_equiv

end OMA.R_mo_365621_R1

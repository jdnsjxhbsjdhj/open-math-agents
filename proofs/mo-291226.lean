import OMAStatements.S_mo_291226
namespace OMAProof_mo_291226
open MeasureTheory Real Filter Set Topology OMA.S_mo_291226
open scoped ENNReal BoundedContinuousFunction
noncomputable section

def empirical (x : ℕ → Profile) (n : ℕ) : ProbabilityMeasure Profile :=
  ⟨((n:ℝ≥0∞)+1)⁻¹ • ∑ i ∈ Finset.range (n+1), Measure.dirac (x i), by
    constructor
    rw [Measure.smul_apply,Measure.finsetSum_apply]
    simp [smul_eq_mul, ENNReal.inv_mul_cancel]⟩

lemma test (x : ℕ → Profile) (n : ℕ) (f : Profile →ᵇ ℝ) :
    (∫ p, f p ∂(empirical x n : Measure Profile)) = mean x f n := by
  unfold mean
  change (∫ p, f p ∂(((n:ℝ≥0∞)+1)⁻¹ • ∑ i ∈ Finset.range (n+1), Measure.dirac (x i))) = _
  rw [integral_smul_measure,integral_finsetSum_measure (fun i _ => f.integrable (Measure.dirac (x i)))]
  simp [ENNReal.toReal_add,smul_eq_mul,div_eq_inv_mul]

lemma existsT (x : ℕ → Profile) : ∃ P, Tangent x P := by
  obtain ⟨P,u,hu,h⟩ := CompactSpace.tendsto_subseq (empirical x)
  refine ⟨P,u,hu,fun f => ?_⟩
  simpa only [Function.comp_apply,test] using
    (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp h) f

lemma denom {u : ℕ → ℕ} (hu : StrictMono u) (b : ℝ) :
    Tendsto (fun n => b / ((u n : ℝ)+1)) atTop (𝓝 0) := by
  have h : Tendsto (fun n => (u n : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp hu.tendsto_atTop
  exact tendsto_const_nhds.div_atTop (tendsto_atTop_mono (fun n => le_add_of_nonneg_right zero_le_one) h)

def shiftC : C(Profile, Profile) := ⟨shift, continuous_pi fun i => continuous_apply (i+1)⟩

lemma stationary {x : ℕ → Profile} (hx : ∀ n, shift (x n) = x (n+1))
    {P : ProbabilityMeasure Profile} (hp : Tangent x P) (f : Profile →ᵇ ℝ) :
    (∫ p, f (shift p) ∂(P : Measure Profile)) = ∫ p, f p ∂(P : Measure Profile) := by
  obtain ⟨u,hu,h⟩ := hp
  let g := f.compContinuous shiftC
  have error (n : ℕ) : mean x g n - mean x f n =
      (f (x (n+1)) - f (x 0)) / ((n:ℝ)+1) := by
    unfold mean
    rw [← sub_div, ← Finset.sum_sub_distrib]
    have he (i : ℕ) : g (x i) = f (x (i+1)) := congrArg f (hx i)
    simp_rw [he]
    rw [Finset.sum_range_sub (fun i => f (x i))]
  have hz : Tendsto (fun n => mean x g (u n) - mean x f (u n)) atTop (𝓝 0) := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le (denom hu (-2*‖f‖)) (denom hu (2*‖f‖))
    · intro n
      simp only [error]
      apply div_le_div_of_nonneg_right _ (by positivity)
      linarith [(abs_le.mp (show |f (x (u n+1))| ≤ ‖f‖ by simpa using f.norm_coe_le_norm (x (u n+1)))).1,
        (abs_le.mp (show |f (x 0)| ≤ ‖f‖ by simpa using f.norm_coe_le_norm (x 0))).2]
    · intro n
      simp only [error]
      apply div_le_div_of_nonneg_right _ (by positivity)
      linarith [(abs_le.mp (show |f (x (u n+1))| ≤ ‖f‖ by simpa using f.norm_coe_le_norm (x (u n+1)))).2,
        (abs_le.mp (show |f (x 0)| ≤ ‖f‖ by simpa using f.norm_coe_le_norm (x 0))).1]
  exact sub_eq_zero.mp (tendsto_nhds_unique ((h g).sub (h f)) hz)


def loss (i : ℕ) (L : ℝ) : Profile →ᵇ ℝ :=
  BoundedContinuousFunction.mkOfCompact ⟨fun p => -log (max (p i : ℝ) (exp (-L))), by
    apply Continuous.neg
    exact Continuous.log (by fun_prop) (fun p => (lt_of_lt_of_le (exp_pos _) (le_max_right _ _)).ne')⟩

lemma budget {m : ℕ → ℝ} {hp : ∀ n, 0 < m n} {hd : Antitone m} {C a : ℝ}
    (hb : ∀ n : ℕ, -log (m n) ≤ C + a*n) {P : ProbabilityMeasure Profile}
    (ht : Tangent (viewAt m hp hd) P) (i : ℕ) (L : ℝ) :
    (∫ p, loss i L p ∂(P : Measure Profile)) ≤ a := by
  obtain ⟨u,hu,h⟩ := ht
  let b := log (m i) + C + a*i
  have hz := (denom hu b).const_add a
  rw [add_zero] at hz
  apply le_of_tendsto_of_tendsto (h (loss i L)) hz
  filter_upwards with k
  let n := u k
  have point (j : ℕ) :
      loss i L (viewAt m hp hd j) ≤ log (m (j+i)) - log (m (j+1+i)) := by
    change -log (max (m (j+i+1) / m (j+i)) (exp (-L))) ≤ _
    have le := Real.log_le_log (div_pos (hp (j+i+1)) (hp (j+i)))
      (le_max_left _ (exp (-L)))
    rw [Real.log_div (hp _).ne' (hp _).ne'] at le
    rw [show j+1+i = j+i+1 by omega]
    linarith
  have sumle := Finset.sum_le_sum (s := Finset.range (n+1)) (fun j _ => point j)
  rw [Finset.sum_range_sub' (fun j => log (m (j+i))), zero_add] at sumle
  have hlast := hb (n+1+i)
  push_cast at hlast
  change (∑ j ∈ Finset.range (n+1), loss i L (viewAt m hp hd j)) / ((n:ℝ)+1) ≤
    a + b/((n:ℝ)+1)
  rw [div_le_iff₀ (by positivity),add_mul,div_mul_cancel₀ _ (by positivity)]
  unfold b
  linarith


lemma noZero {P : ProbabilityMeasure Profile} {a : ℝ}
    (h : ∀ i L, (∫ p, loss i L p ∂(P : Measure Profile)) ≤ a) :
    ∀ᵐ p ∂(P : Measure Profile), ∀ i, (p i : ℝ) ≠ 0 := by
  rw [ae_all_iff]
  intro i
  let μ : Measure Profile := P
  let S := {p : Profile | (p i : ℝ) = 0}
  have hs : MeasurableSet S := measurableSet_eq_fun (by fun_prop) measurable_const
  have ctrl (L : ℝ) (hl : 0 ≤ L) : μ.real S * L ≤ a := by
    have key : S.indicator (fun _ => L) ≤ ⇑(loss i L) := by
      intro p
      change S.indicator (fun _ => L) p ≤ -log (max (p i : ℝ) (exp (-L)))
      by_cases hw : p ∈ S
      · rw [Set.indicator_of_mem hw, show (p i : ℝ) = 0 from hw,
          max_eq_right (exp_pos _).le, Real.log_exp,neg_neg]
      · rw [Set.indicator_of_notMem hw]
        exact neg_nonneg.mpr (Real.log_nonpos (le_max_of_le_left (p i).2.1)
          (max_le (p i).2.2 (exp_le_one_iff.mpr (neg_nonpos.mpr hl))))
    have hi := (integral_mono ((integrable_const L).indicator hs) ((loss i L).integrable μ) key).trans (h i L)
    rw [integral_indicator_const L hs,smul_eq_mul] at hi
    exact hi
  have zero : μ.real S = 0 := by
    by_contra hz
    have hp : 0 < μ.real S := lt_of_le_of_ne measureReal_nonneg (Ne.symm hz)
    have hi := ctrl ((|a|+1)/μ.real S) (by positivity)
    rw [mul_div_cancel₀ _ hp.ne'] at hi
    linarith [le_abs_self a]
  rw [ae_iff]
  simpa only [ne_eq,not_not] using ((measureReal_eq_zero_iff (μ := μ) (s := S) (measure_ne_top _ _)).mp zero)
end
end OMAProof_mo_291226

open OMA.S_mo_291226 OMAProof_mo_291226
theorem OMA.solution : type_of% @OMA.S_mo_291226.main := by
  intro m hp hd C a hb x
  refine ⟨existsT x, ?_⟩
  intro P h
  have hx (n : ℕ) : shift (x n) = x (n+1) := by
    funext i
    apply Subtype.ext
    change m (n + (i+1) + 1) / m (n + (i+1)) = m (n+1+i+1) / m (n+1+i)
    rw [show n+(i+1) = n+1+i by omega]
  exact ⟨stationary hx h, fun i L _ => budget hb h i L, noZero (budget hb h)⟩


import OMAStatements.S_mo_235375
import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Cosine orthogonality gives the covariance as the theta signal at twice
the damping. At a quarter period the odd frequencies vanish, so pairing
consecutive coefficients gives a bounded error compared with half the mass. -/

namespace ThetaCorrelation

open Real Filter MeasureTheory OMA.S_mo_235375
open scoped Topology

private noncomputable def w (a : ℝ) (n : ℕ) := exp (-a * ((n : ℝ)+1)^2)

private noncomputable def mode (m : ℕ) (x : ℝ) := cos ((m : ℝ) * (2*π) * x)

private def freq (n : ℕ) := (n+1)^2

private lemma freq_pos (n : ℕ) : 0 < freq n := by unfold freq; positivity

private lemma wave_sum (a x : ℝ) :
    wave a x = ∑' n : ℕ, w a n * mode (freq n) x := by
  simp [wave, w, mode, freq]

private lemma summable_w {a : ℝ} (ha : 0 < a) : Summable (w a) := by
  refine Summable.of_nonneg_of_le (fun n => (exp_pos _).le) ?_
    (summable_geometric_of_lt_one (exp_pos (-a)).le (exp_lt_one_iff.mpr (by linarith)))
  intro n
  rw [w, ← exp_nat_mul, exp_le_exp]
  have hn : (n : ℝ) ≤ ((n : ℝ)+1)^2 := by nlinarith [Nat.cast_nonneg (α := ℝ) n]
  rw [mul_comm (n : ℝ)]
  exact mul_le_mul_of_nonpos_left hn (by linarith)

private lemma norm_bound (a x : ℝ) (n : ℕ) : ‖w a n * mode (freq n) x‖ ≤ w a n := by
  have hw : 0 ≤ w a n := (exp_pos _).le
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hw]
  exact mul_le_of_le_one_right hw (abs_cos_le_one _)

private lemma signal_cont {a : ℝ} (ha : 0 < a) : Continuous (wave a) := by
  rw [show wave a = fun x => ∑' n, w a n * mode (freq n) x from funext (wave_sum a)]
  exact continuous_tsum (fun n => by unfold mode; fun_prop) (summable_w ha)
    (fun n x => norm_bound a x n)

private lemma periodic (a : ℝ) : Function.Periodic (wave a) 1 := by
  intro x
  rw [wave_sum, wave_sum]
  apply tsum_congr
  intro n
  rw [mode, mode, mul_add, mul_one, cos_add_nat_mul_two_pi]

/-- Uniform summability of the theta weights permits testing against any
continuous function on the period. -/
private lemma integrate {a : ℝ} (ha : 0 < a) (h : ℝ) (g : ℝ → ℝ) (hg : Continuous g) :
    (∫ x in (0 : ℝ)..1, wave a (x+h) * g x) =
      ∑' n, w a n * ∫ x in (0 : ℝ)..1, mode (freq n) (x+h) * g x := by
  let F := fun (n : ℕ) (x : ℝ) => w a n * mode (freq n) (x+h) * g x
  let μ := volume.restrict (Set.Ioc (0 : ℝ) 1)
  have hc (n : ℕ) : Continuous (F n) := by unfold F mode; fun_prop
  have H : HasSum (fun n => ∫ x, F n x ∂μ) (∫ x, wave a (x+h) * g x ∂μ) := by
    apply hasSum_integral_of_dominated_convergence (fun n x => w a n * ‖g x‖)
    · exact fun n => (hc n).aestronglyMeasurable
    · intro n
      exact ae_of_all _ (fun x => by
        dsimp only [F]; rw [norm_mul]
        exact mul_le_mul_of_nonneg_right (norm_bound a (x+h) n) (norm_nonneg _))
    · exact ae_of_all _ (fun x => (summable_w ha).mul_right ‖g x‖)
    · simp_rw [tsum_mul_right]
      exact (hg.norm.integrableOn_Ioc (a := 0) (b := 1) (μ := volume)).const_mul _
    · apply ae_of_all
      intro x
      rw [wave_sum]
      exact ((summable_w ha).of_norm_bounded
        (f := fun n => w a n * mode (freq n) (x+h)) (norm_bound a (x+h))).hasSum.mul_right _
  rw [intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1), ← H.tsum_eq]
  apply tsum_congr
  intro n
  simp only [intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1), F, μ, mul_assoc,
    MeasureTheory.integral_const_mul]

private lemma cos_integral (k : ℤ) (d : ℝ) :
    (∫ x in (0 : ℝ)..1, cos ((k : ℝ) * (2*π) * x + d)) = if k = 0 then cos d else 0 := by
  by_cases hk : k = 0
  · simp [hk]
  rw [if_neg hk, intervalIntegral.integral_comp_mul_add cos
    (by exact mul_ne_zero (by exact_mod_cast hk) (by positivity) : (k : ℝ) * (2*π) ≠ 0),
    integral_cos, mul_one, mul_zero, zero_add, add_comm _ d, sin_add_int_mul_two_pi, sub_self,
    smul_zero]

private lemma orthogonal {m : ℕ} (hm : 0 < m) (k : ℕ) (h u : ℝ) :
    (∫ x in (0 : ℝ)..1, mode m (x+h) * mode k (x+u)) =
      if m = k then mode m (h-u) / 2 else 0 := by
  let v := (m : ℝ) * (2*π) * h
  let b := (k : ℝ) * (2*π) * u
  have he (x : ℝ) : mode m (x+h) * mode k (x+u) =
      (cos ((((m : ℤ) + k : ℤ) : ℝ) * (2*π) * x + (v+b)) +
      cos ((((m : ℤ) - k : ℤ) : ℝ) * (2*π) * x + (v-b))) / 2 := by
    rw [cos_add_cos, mode, mode]
    dsimp [v,b]
    push_cast
    ring_nf
  simp_rw [he]
  rw [intervalIntegral.integral_div, intervalIntegral.integral_add
    (Continuous.intervalIntegrable (by fun_prop) _ _)
    (Continuous.intervalIntegrable (by fun_prop) _ _), cos_integral, cos_integral,
    if_neg (by omega : (m : ℤ) + k ≠ 0), zero_add]
  by_cases heq : m = k
  · subst k
    rw [if_pos (by omega), if_pos rfl, mode]
    simp only [v, b, mul_sub]
  · rw [if_neg heq, if_neg (by omega), zero_div]

private lemma test_mode {a : ℝ} (ha : 0 < a) (h u : ℝ) (k : ℕ) :
    (∫ x in (0 : ℝ)..1, wave a (x+h) * mode k (x+u)) =
      ∑' n, w a n * (if freq n = k then mode (freq n) (h-u) / 2 else 0) := by
  rw [integrate ha h (fun x => mode k (x+u)) (by unfold mode; fun_prop)]
  exact tsum_congr (fun n => by rw [orthogonal (freq_pos n)])

private lemma zero_mean {a : ℝ} (ha : 0 < a) : (∫ x in (0 : ℝ)..1, wave a x) = 0 := by
  have h := test_mode ha 0 0 0
  simpa [mode, (freq_pos _).ne'] using h

private lemma missing {a : ℝ} (ha : 0 < a) (u : ℝ) :
    (∫ x in (0 : ℝ)..1, wave a (x+u) * cos (4*π*x)) = 0 := by
  have hh (n : ℕ) : freq n ≠ 2 := by
    unfold freq
    by_cases hn : n = 0
    · simp [hn]
    · have : 1 ≤ n := by omega
      nlinarith
  have h := test_mode ha u 0 2
  simpa [hh, mode, show (2 : ℝ) * (2*π) = 4*π by ring] using h

private lemma coefficient {a : ℝ} (ha : 0 < a) (h : ℝ) (m : ℕ) :
    (∫ x in (0 : ℝ)..1, mode (freq m) (x+h) * wave a x) =
      w a m * (mode (freq m) h / 2) := by
  have he := test_mode ha 0 h (freq m)
  rw [tsum_eq_single m] at he
  · simp only [add_zero, zero_sub, if_true] at he
    simp only [mul_comm (mode (freq m) (_ + h)) (wave a _)]
    simpa only [mode, mul_neg, cos_neg] using he
  · intro n hn
    have hne : freq n ≠ freq m :=
      fun e => hn (Nat.succ.inj (Nat.pow_left_injective (by decide : 2 ≠ 0) e))
    rw [if_neg hne, mul_zero]

private lemma covariance_eq {a : ℝ} (ha : 0 < a) (h : ℝ) :
    covariance a h = wave (2*a) h / 2 := by
  unfold covariance
  simp_rw [mul_comm (wave a _) (wave a (_+h))]
  rw [integrate ha h (wave a) (signal_cont ha), wave_sum (2*a), ← tsum_div_const]
  apply tsum_congr
  intro n
  rw [coefficient ha]
  have hw : w (2*a) n = w a n * w a n := by
    unfold w
    rw [← exp_add]
    congr 1
    ring
  rw [hw]
  ring

private lemma mass (a : ℝ) : wave a 0 = ∑' n, w a n := by
  rw [wave_sum]
  simp [mode]

private lemma mass_pos {a : ℝ} (ha : 0 < a) : 0 < wave a 0 := by
  rw [mass]
  exact (summable_w ha).tsum_pos (fun i => (exp_pos _).le) 0 (exp_pos _)

private lemma quarter_odd (n : ℕ) : mode (freq (2*n)) (1/4) = 0 := by
  have he : (freq (2*n) : ℝ) * (2*π) * (1/4) = π/2 + ((n*(n+1) : ℕ) : ℝ) * (2*π) := by
    unfold freq
    push_cast
    ring
  rw [mode, he, cos_add_nat_mul_two_pi, cos_pi_div_two]

private lemma quarter_even (n : ℕ) : mode (freq (2*n+1)) (1/4) = 1 := by
  have he : (freq (2*n+1) : ℝ) * (2*π) * (1/4) = (((n+1)^2 : ℕ) : ℝ) * (2*π) := by
    unfold freq
    push_cast
    ring
  rw [mode, he, cos_nat_mul_two_pi]

private lemma anti {a : ℝ} (ha : 0 < a) : Antitone (w a) := by
  intro i j hij
  rw [w, w, exp_le_exp]
  exact mul_le_mul_of_nonpos_left (pow_le_pow_left₀ (by positivity)
    (by exact add_le_add_left (Nat.cast_le.mpr hij) 1) 2) (by linarith)

/-- At a quarter period the sum of even-frequency weights remains. The
complementary sum lies between this sum and this sum plus the first weight. -/
private lemma quarter {a : ℝ} (ha : 0 < a) :
    wave a 0 - 1 ≤ 2 * wave a (1/4) ∧ 2 * wave a (1/4) ≤ wave a 0 := by
  let p := fun n => w a (2*n)
  let q := fun n => w a (2*n+1)
  have hp : Summable p :=
    (summable_w ha).comp_injective (i := fun n : ℕ => 2*n) (by intro i j h; dsimp at h; omega)
  have hq : Summable q :=
    (summable_w ha).comp_injective (i := fun n : ℕ => 2*n+1) (by intro i j h; dsimp at h; omega)
  have hsum : wave a 0 = (∑' n, p n) + ∑' n, q n := by
    rw [mass]
    exact (HasSum.even_add_odd (f := w a) hp.hasSum hq.hasSum).tsum_eq
  have hquarter : wave a (1/4) = ∑' n, q n := by
    rw [wave_sum]
    have h : HasSum (fun i => w a i * mode (freq i) (1/4)) (0 + ∑' n, q n) := by
      apply HasSum.even_add_odd
      · simp only [quarter_odd, mul_zero]
        exact hasSum_zero
      · simpa only [quarter_even, mul_one] using hq.hasSum
    simpa using h.tsum_eq
  have hqp : (∑' n, q n) ≤ ∑' n, p n :=
    hq.tsum_le_tsum (fun n => anti ha (Nat.le_succ _)) hp
  have hpt : Summable fun n => p (n+1) :=
    hp.comp_injective (i := fun n : ℕ => n+1) (by intro i j h; dsimp at h; omega)
  have htail : (∑' n, p (n+1)) ≤ ∑' n, q n :=
    hpt.tsum_le_tsum (fun n => anti ha (show 2*n+1 ≤ 2*(n+1) by omega)) hq
  have hfirst : p 0 ≤ 1 := by
    change exp _ ≤ 1
    rw [exp_le_one_iff]
    exact mul_nonpos_of_nonpos_of_nonneg (by linarith) (sq_nonneg _)
  rw [hsum, hquarter]
  constructor <;> linarith [hp.tsum_eq_zero_add]

private lemma mass_large :
    Tendsto (fun a : ℝ => wave (2*a) 0) (𝓝[>] 0) atTop := by
  apply tendsto_atTop.mpr
  intro b
  obtain ⟨n,hn⟩ := exists_nat_gt b
  have hc : Continuous (fun a : ℝ => ∑ i ∈ Finset.range n, w (2*a) i) := by
    unfold w
    fun_prop
  have ht : Tendsto (fun a : ℝ => ∑ i ∈ Finset.range n, w (2*a) i) (𝓝[>] 0) (𝓝 (n : ℝ)) := by
    apply tendsto_nhdsWithin_of_tendsto_nhds
    simpa [w] using hc.tendsto 0
  filter_upwards [ht.eventually_const_le hn, self_mem_nhdsWithin] with a hb ha
  have ha' : 0 < a := ha
  rw [mass]
  exact hb.trans ((summable_w (by positivity : 0 < 2*a)).sum_le_tsum _
    (fun i _ => (exp_pos _).le))

private lemma quarter_limit :
    Tendsto (fun a => covariance a (1/4) / covariance a 0) (𝓝[>] 0) (𝓝 (1/2)) := by
  have hl : Tendsto (fun a : ℝ => 1/2 - 1 / wave (2*a) 0) (𝓝[>] 0) (𝓝 (1/2)) := by
    simpa using (tendsto_const_nhds (x := (1:ℝ)/2)).sub
      ((tendsto_const_nhds (x := (1:ℝ))).div_atTop mass_large)
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' hl tendsto_const_nhds
  · filter_upwards [self_mem_nhdsWithin] with a ha
    have ha' : 0 < a := ha
    have hp := mass_pos (by positivity : 0 < 2*a)
    rw [covariance_eq ha', covariance_eq ha']
    field_simp
    linarith [(quarter (by positivity : 0 < 2*a)).1]
  · filter_upwards [self_mem_nhdsWithin] with a ha
    have ha' : 0 < a := ha
    have hp := mass_pos (by positivity : 0 < 2*a)
    rw [covariance_eq ha', covariance_eq ha']
    field_simp
    linarith [(quarter (by positivity : 0 < 2*a)).2]

end ThetaCorrelation

open ThetaCorrelation

theorem OMA.solution : type_of% @OMA.S_mo_235375.main := by
  refine ⟨fun a ha => ⟨signal_cont ha, periodic a, zero_mean ha, ?_, covariance_eq ha, missing ha⟩,
    quarter_limit⟩
  rw [covariance_eq ha]
  exact div_pos (mass_pos (by positivity)) (by norm_num)

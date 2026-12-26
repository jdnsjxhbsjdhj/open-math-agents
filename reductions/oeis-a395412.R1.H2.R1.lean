import OMAReductions.R_oeis_a395412_R1
import Mathlib

/-!
# A quadratic error budget for the primorial prime count

Credit: @Zihanbubu. Alain Rocchelli, https://oeis.org/A395412.
For p the last prime, P its primorial and Q the squarefree pool
below p, the finite model is Q * P / (phi(P) log P). The normalization
splits into a squarefree density and the factor suggested by the prime
number theorem and Mertens' product theorem. Both analytic inputs
are kept explicit. The substantive open estimate is a sum of squared
errors around this finite predictor, on the scale of the total log
weight. Pointwise asymptotics for the counts are not needed.
-/

namespace OMA.R_oeis_a395412_R1_H2_R1
open OMA.S_oeis_a395412 Filter Finset Asymptotics
open scoped Topology Classical

def H1 : Prop :=
  ∀ (w f v : ℕ → ℝ) (L : ℝ), (∀ i, 0 < w i) → Tendsto w atTop atTop →
    Tendsto v atTop (𝓝 L) →
    (∃ C : ℝ, ∀ᶠ N : ℕ in atTop,
      (∑ i ∈ range N, (f i - w i * v i)^2) ≤ C * ∑ i ∈ range N, w i) →
    Tendsto (fun N => (∑ i ∈ range N, f i) / (∑ i ∈ range N, w i)) atTop (𝓝 L)

def H2 : Prop :=
  Tendsto (fun k : ℕ =>
    (((range (pr (k+1))).filter Squarefree).card : ℝ) / pr (k+1))
    atTop (𝓝 (6 / Real.pi^2))

def H3 : Prop :=
  Tendsto (fun k : ℕ =>
    let p : ℝ := pr (k+1)
    let P := primorial' (k+1)
    p * P / (Nat.totient P * Real.log P * Real.log p))
    atTop (𝓝 (Real.exp Real.eulerMascheroniConstant))

def H4 : Prop :=
  let v (k : ℕ) :=
    let p := pr (k+1)
    let P := primorial' (k+1)
    (((range p).filter Squarefree).card : ℝ) / p *
      ((p:ℝ) * P / (Nat.totient P * Real.log P * Real.log p))
  ∃ C : ℝ, ∀ᶠ N : ℕ in atTop,
    (∑ i ∈ range N, ((a (i+1) : ℝ) - Real.log (pr (i+1)) * v i)^2) ≤
      C * ∑ i ∈ range N, Real.log (pr (i+1))

theorem weighted : H1 := by
  intro w f v L pos grow hv err
  obtain ⟨C,hC⟩ := err
  let W (n : ℕ) := ∑ i ∈ range n, w i
  have wp (n : ℕ) (hn : 0 < n) : 0 < W n :=
    sum_pos (fun i _ => pos i) (nonempty_range_iff.mpr hn.ne')
  have top : Tendsto W atTop atTop := by
    apply tendsto_atTop.2
    intro y
    obtain ⟨j,hj⟩ := (eventually_atTop.1 (grow.eventually (eventually_ge_atTop y)))
    filter_upwards [eventually_gt_atTop j] with n hn
    exact (hj j le_rfl).trans (single_le_sum (f := w) (fun i _ => (pos i).le) (mem_range.mpr hn))
  have lift (u : ℕ → ℝ) (hu : Tendsto (fun i => u i / w i) atTop (𝓝 0)) :
      Tendsto (fun N => (∑ i ∈ range N, u i) / W N) atTop (𝓝 0) := by
    have h : u =o[atTop] w := isLittleO_of_tendsto
      (fun i he => ((pos i).ne' he).elim) hu
    exact (h.sum_range (fun i => (pos i).le) top).tendsto_div_nhds_zero
  have small : Tendsto (fun n : ℕ => (n:ℝ)/W n) atTop (𝓝 0) := by
    simpa using lift (fun _ => 1) (tendsto_const_nhds.div_atTop grow)
  have model := lift (fun i => w i * v i - L * w i) (by
    apply (tendsto_sub_nhds_zero_iff.mpr hv).congr'
    filter_upwards with i
    have := pos i
    field_simp)
  let D (n : ℕ) := ∑ i ∈ range n, (f i - w i * v i)
  have delta : Tendsto (fun n => D n / W n) atTop (𝓝 0) := by
    have h := (small.const_mul C).sqrt
    rw [mul_zero,Real.sqrt_zero] at h
    rw [tendsto_zero_iff_norm_tendsto_zero]
    simp only [Real.norm_eq_abs]
    apply squeeze_zero' (Eventually.of_forall (fun _ => abs_nonneg _)) _ h
    filter_upwards [hC, eventually_gt_atTop 0] with n he hn
    have p := wp n hn
    have cs := sq_sum_le_card_mul_sum_sq (s := range n) (f := fun i => f i - w i * v i)
    rw [card_range] at cs
    have b : (D n)^2 ≤ n * (C * W n) :=
      cs.trans (mul_le_mul_of_nonneg_left he (Nat.cast_nonneg n))
    apply Real.le_sqrt_of_sq_le
    rw [sq_abs, div_pow, ← mul_div_assoc, div_le_div_iff₀ (by positivity) p]
    nlinarith only [mul_le_mul_of_nonneg_right b p.le]
  have t := (delta.add model).add_const L
  rw [zero_add,zero_add] at t
  apply t.congr'
  filter_upwards [eventually_gt_atTop 0] with n hn
  have p := wp n hn
  unfold D
  rw [sum_sub_distrib, sum_sub_distrib, ← mul_sum]
  change (_ - _) / W n + (_ - L * W n) / W n + L = _ / W n
  field_simp
  <;> ring

theorem main : H1 → H2 → H3 → H4 → OMA.R_oeis_a395412_R1.H2 := by
  intro avg density sieve mse
  let w (k : ℕ) := Real.log (pr (k+1))
  have prime (k : ℕ) : (pr (k+1)).Prime := Nat.nth_mem_of_infinite Nat.infinite_setOfPred_prime _
  have pos (k : ℕ) : 0 < w k := Real.log_pos (by exact_mod_cast (prime k).one_lt)
  have grow : Tendsto w atTop atTop := by
    have pt : Tendsto (fun k => pr (k+1)) atTop atTop := by
      simpa [pr] using (Nat.nth_strictMono Nat.infinite_setOfPred_prime).tendsto_atTop
    exact Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop.comp pt)
  unfold H2 at density
  unfold H3 at sieve
  have h := avg w (fun i => (a (i+1) : ℝ)) _ _ pos grow (density.mul sieve) mse
  rw [show 6 / Real.pi^2 * Real.exp Real.eulerMascheroniConstant = 6 * Real.exp Real.eulerMascheroniConstant / Real.pi^2 by ring] at h
  apply h.congr'
  filter_upwards with N
  have sh (g : ℕ → ℝ) :
      (∑ i ∈ Icc 1 N, g i) = ∑ i ∈ range N, g (i+1) := by
    rw [← Ico_add_one_right_eq_Icc, sum_Ico_eq_sum_range]
    simp [add_comm]
  exact congrArg₂ (· / ·) (sh (fun i => (a i : ℝ))).symm
    (sh (fun i => Real.log (pr i))).symm

end OMA.R_oeis_a395412_R1_H2_R1

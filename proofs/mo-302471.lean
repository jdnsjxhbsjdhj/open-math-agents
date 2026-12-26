import OMAStatements.S_mo_302471
import Mathlib

namespace OMA_Helpers
open OMA.S_mo_302471 Filter Topology

lemma hasD (ρ θ : ℝ → ℝ) (ρ' θ' s : ℝ) (h1 : HasDerivAt ρ ρ' s) (h2 : HasDerivAt θ θ' s) :
    HasDerivAt (fun s => (ρ s : ℂ) * Complex.exp (θ s * Complex.I))
      ((ρ' : ℂ) * Complex.exp (θ s * Complex.I)
        + (ρ s : ℂ) * (Complex.exp (θ s * Complex.I) * ((θ' : ℂ) * Complex.I))) s :=
  h1.ofReal_comp.mul ((h2.ofReal_comp.mul_const Complex.I).cexp)

lemma hasD' (ρ θ : ℝ → ℝ) (ρ' θ' s : ℝ) (h1 : HasDerivAt ρ ρ' s) (h2 : HasDerivAt θ θ' s) :
    HasDerivAt (fun s => (ρ s : ℂ) * Complex.exp (-(θ s * Complex.I)))
      ((ρ' : ℂ) * Complex.exp (-(θ s * Complex.I))
        + (ρ s : ℂ) * (Complex.exp (-(θ s * Complex.I)) * (((-θ' : ℝ) : ℂ) * Complex.I))) s := by
  have h := hasD ρ (fun s => - θ s) ρ' (-θ') s h1 h2.neg
  simpa only [Complex.ofReal_neg, neg_mul] using h

lemma nsq1 (p : ℝ) : Complex.normSq (Complex.exp (p * Complex.I)) = 1 := by
  rw [Complex.normSq_eq_norm_sq, Complex.norm_exp_ofReal_mul_I]; norm_num

lemma nsq2 (p : ℝ) : Complex.normSq (Complex.exp (-(p * Complex.I))) = 1 := by
  have := nsq1 (-p)
  simpa only [Complex.ofReal_neg, neg_mul] using this

lemma nsq (e : ℂ) (he : Complex.normSq e = 1) (u v w : ℝ) :
    Complex.normSq ((u : ℂ) * e + (v : ℂ) * (e * ((w : ℂ) * Complex.I))) = u ^ 2 + (v * w) ^ 2 := by
  have : (u : ℂ) * e + (v : ℂ) * (e * ((w : ℂ) * Complex.I)) = e * ((u : ℂ) + ((v * w : ℝ) : ℂ) * Complex.I) := by
    push_cast; ring
  rw [this, Complex.normSq_mul, he, Complex.normSq_add_mul_I, one_mul]

lemma Gp_half (t : ℝ) (ht : 0 < t) : Gp t (1 / 2) = 2 * t := by
  unfold Gp
  rw [show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num, ← Real.sqrt_eq_rpow, Real.sq_sqrt ht.le]; ring

lemma key (t r : ℝ) (hr : 0 < r) : 2 * t ≤ r ^ 2 + t ^ 2 / r ^ 2 := by
  have : r ^ 2 + t ^ 2 / r ^ 2 - 2 * t = (r - t / r) ^ 2 := by field_simp; ring
  nlinarith [sq_nonneg (r - t / r)]

lemma part2 (t a p : ℝ) (ht : 0 < t) : ∃ xa ya xp yp : ℂ,
      HasDerivAt (fun a => X t a p) xa a ∧ HasDerivAt (fun a => Y t a p) ya a ∧
      HasDerivAt (fun p => X t a p) xp p ∧ HasDerivAt (fun p => Y t a p) yp p ∧
      Complex.normSq xa + Complex.normSq ya = Ga t a ∧
      Complex.normSq xp + Complex.normSq yp = Gp t a ∧
      (xa * (starRingEnd ℂ) xp + ya * (starRingEnd ℂ) yp).re = 0 := by
  have d1 : HasDerivAt (fun a : ℝ => t ^ a) (t ^ a * Real.log t) a :=
    (Real.hasStrictDerivAt_const_rpow ht a).hasDerivAt
  have d2 : HasDerivAt (fun a : ℝ => t ^ (1 - a)) (-(t ^ (1 - a) * Real.log t)) a := by
    have h := (Real.hasStrictDerivAt_const_rpow ht (1 - a)).hasDerivAt.comp a
      ((hasDerivAt_id a).const_sub 1)
    simpa [Function.comp_def] using h
  refine ⟨_, _, _, _, hasD _ (fun _ => p) _ 0 a d1 (hasDerivAt_const _ _),
    hasD' _ (fun _ => p) _ 0 a d2 (hasDerivAt_const _ _),
    hasD (fun _ => t ^ a) (fun p => p) 0 1 p (hasDerivAt_const _ _) (hasDerivAt_id p),
    hasD' (fun _ => t ^ (1 - a)) (fun p => p) 0 1 p (hasDerivAt_const _ _) (hasDerivAt_id p), ?_, ?_, ?_⟩
  · rw [nsq _ (nsq1 p), nsq _ (nsq2 p)]; unfold Ga Gp; ring
  · rw [nsq _ (nsq1 p), nsq _ (nsq2 p)]; unfold Gp; ring
  · generalize Complex.exp (p * Complex.I) = e
    generalize Complex.exp (-(p * Complex.I)) = f
    simp only [Complex.add_re, Complex.mul_re, Complex.mul_im, Complex.add_im, Complex.conj_re,
      Complex.conj_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]
    ring

lemma part3 (t0 : ℝ) (h0 : 0 < t0) (h1 : t0 < 1) :
      Tendsto (fun t => Gp t (1 / 2) / Gp t0 (1 / 2)) (𝓝[>] 0) (𝓝 0) ∧
      Tendsto (fun t => Ga t (1 / 2) / Ga t0 (1 / 2)) (𝓝[>] 0) (𝓝 0) ∧
      Tendsto (fun t => Ga t 0 / Ga t0 0) (𝓝[>] 0) atTop ∧
      ¬ ∃ C δ : ℝ, 0 < C ∧ 0 < δ ∧ ∀ t, 0 < t → t < δ → ∀ a ∈ Set.Icc (0 : ℝ) 1,
        Gp t0 a ≤ C * Gp t a := by
  have hid : Tendsto (fun t : ℝ => t) (𝓝[>] 0) (𝓝 0) := tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
  refine ⟨?_, ?_, ?_, ?_⟩
  · have h : Tendsto (fun t : ℝ => 2 * t / Gp t0 (1 / 2)) (𝓝[>] 0) (𝓝 0) := by
      simpa using (hid.const_mul 2).div_const (Gp t0 (1 / 2))
    refine h.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t ht
    rw [Gp_half t ht]
  · have hl : Tendsto (fun t : ℝ => Real.log t * t ^ (1 / 2 : ℝ)) (𝓝[>] 0) (𝓝 0) :=
      tendsto_log_mul_rpow_nhdsGT_zero (by norm_num)
    have h : Tendsto (fun t : ℝ => 2 * (Real.log t * t ^ (1 / 2 : ℝ)) ^ 2 / Ga t0 (1 / 2))
        (𝓝[>] 0) (𝓝 0) := by
      simpa using ((hl.pow 2).const_mul 2).div_const (Ga t0 (1 / 2))
    refine h.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t ht
    unfold Ga Gp
    rw [show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num]; ring
  · have hpos : 0 < Ga t0 0 := by
      unfold Ga Gp
      have := (Real.log_neg h0 h1).ne
      positivity
    refine Tendsto.atTop_div_const hpos ?_
    have hs : Tendsto (fun t : ℝ => Real.log t ^ 2) (𝓝[>] 0) atTop := by
      have := (tendsto_pow_atTop (α := ℝ) two_ne_zero).comp
        (tendsto_neg_atBot_atTop.comp Real.tendsto_log_nhdsGT_zero)
      refine this.congr fun t => ?_
      simp
    refine tendsto_atTop_mono (fun t => ?_) hs
    unfold Ga Gp
    rw [Real.rpow_zero]
    nlinarith [mul_nonneg (sq_nonneg (Real.log t)) (sq_nonneg (t ^ ((1 : ℝ) - 0)))]
  · rintro ⟨C, δ, hC, hδ, h⟩
    have hm : 0 < min (δ / 2) (t0 / (2 * C)) := by positivity
    have h2 := h _ hm (lt_of_le_of_lt (min_le_left _ _) (by linarith)) (1 / 2) ⟨by norm_num, by norm_num⟩
    rw [Gp_half _ h0, Gp_half _ hm] at h2
    have h3 : C * min (δ / 2) (t0 / (2 * C)) ≤ C * (t0 / (2 * C)) :=
      mul_le_mul_of_nonneg_left (min_le_right _ _) hC.le
    have h4 : C * (t0 / (2 * C)) = t0 / 2 := by field_simp
    linarith

lemma part4 (t : ℝ) (r r1 q q1 : ℝ → ℝ) (b c : ℝ) (hbc : b ≤ c)
      (hr : ∀ s, HasDerivAt r (r1 s) s) (hq : ∀ s, HasDerivAt q (q1 s) s)
      (cr : Continuous r1) (cq : Continuous q1) (hp : ∀ s, 0 < r s) :
      Real.sqrt (2 * t) * |q c - q b| ≤
        ∫ s in b..c, Real.sqrt (r1 s ^ 2 * (1 + t ^ 2 / r s ^ 4) +
          q1 s ^ 2 * (r s ^ 2 + t ^ 2 / r s ^ 2)) := by
  have hc : Continuous r := continuous_iff_continuousAt.2 fun s => (hr s).continuousAt
  have h2 : ∀ s, r s ^ 2 ≠ 0 := fun s => pow_ne_zero _ (hp s).ne'
  have h4 : ∀ s, r s ^ 4 ≠ 0 := fun s => pow_ne_zero _ (hp s).ne'
  rw [← intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ => hq s) (cq.intervalIntegrable _ _)]
  refine (mul_le_mul_of_nonneg_left (intervalIntegral.abs_integral_le_integral_abs hbc)
    (Real.sqrt_nonneg _)).trans ?_
  rw [← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_mono_on hbc ((cq.abs.const_mul _).intervalIntegrable _ _) ?_ ?_
  · refine Continuous.intervalIntegrable ?_ _ _
    exact (((cr.pow 2).mul (continuous_const.add (continuous_const.div (hc.pow 4) h4))).add
      ((cq.pow 2).mul ((hc.pow 2).add (continuous_const.div (hc.pow 2) h2)))).sqrt
  · intro s _
    rw [← Real.sqrt_sq_eq_abs, ← Real.sqrt_mul' _ (sq_nonneg _)]
    refine Real.sqrt_le_sqrt ?_
    have := mul_le_mul_of_nonneg_left (key t (r s) (hp s)) (sq_nonneg (q1 s))
    have h5 : 0 ≤ r1 s ^ 2 * (1 + t ^ 2 / r s ^ 4) := by positivity
    linarith

end OMA_Helpers

open OMA_Helpers in
theorem OMA.solution : type_of% @OMA.S_mo_302471.main := by
  refine ⟨?_, part2, part3, ?_, ?_⟩
  · intro t a p ht
    unfold OMA.S_mo_302471.X OMA.S_mo_302471.Y
    rw [mul_mul_mul_comm, ← Complex.exp_add, add_neg_cancel, Complex.exp_zero, mul_one,
      ← Complex.ofReal_mul, ← Real.rpow_add ht, add_sub_cancel, Real.rpow_one]
  · intro t r r1 q q1 b c ht hbc hr hq cr cq hp
    refine ⟨fun s => ?_, part4 t r r1 q q1 b c hbc hr hq cr cq hp⟩
    have hne := (hp s).ne'
    refine ⟨_, _, hasD r q _ _ s (hr s) (hq s),
      hasD' (fun s => t / r s) q _ _ s ((hasDerivAt_const s t).div (hr s) hne) (hq s), ?_⟩
    rw [nsq _ (nsq1 _), nsq _ (nsq2 _)]
    field_simp
    ring
  · intro t ht
    rw [Real.sq_sqrt ht.le]
    congr 1
    field_simp
    ring

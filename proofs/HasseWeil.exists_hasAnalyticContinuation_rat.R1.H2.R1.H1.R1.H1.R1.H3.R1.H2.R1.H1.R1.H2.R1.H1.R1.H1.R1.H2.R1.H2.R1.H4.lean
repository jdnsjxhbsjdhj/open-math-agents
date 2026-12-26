import OMAReductions.R_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1
import Mathlib

-- Credit: @drdedge

/-!
# Logarithms of Euler products at one

The quadratic remainder after subtracting the linear term converges
uniformly down to one. The nonzero limit of the product controls the
logarithm on a small interval by discreteness of the exponential fibre.
-/

namespace Ray

open Filter NumberField
open scoped Classical Topology nonZeroDivisors
noncomputable section


open Filter
open scoped Classical Topology

lemma ray_neg_log (z : ℂ) (hz : ‖z‖ ≤ 1 / 2) :
    ‖-Complex.log (1 - z) - z‖ ≤ 2 * ‖z‖ ^ 2 := by
  have hn : ‖-z‖ < 1 := by
    rw [norm_neg]
    exact hz.trans_lt one_half_lt_one
  have hb := Complex.norm_log_one_add_sub_self_le hn
  rw [norm_neg] at hb
  have hi : (1 - ‖z‖)⁻¹ ≤ 2 := by
    rw [inv_eq_one_div, div_le_iff₀ (show 0 < 1 - ‖z‖ by linarith)]
    linarith
  have he : -Complex.log (1 - z) - z = -(Complex.log (1 + -z) - -z) := by
    rw [sub_eq_add_neg (1 : ℂ) z]
    ring
  rw [he, norm_neg]
  calc
    _ ≤ ‖z‖ ^ 2 * (1 - ‖z‖)⁻¹ / 2 := hb
    _ ≤ ‖z‖ ^ 2 * 2 / 2 :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hi (sq_nonneg _)) (by norm_num)
    _ = ‖z‖ ^ 2 := by ring
    _ ≤ 2 * ‖z‖ ^ 2 := le_mul_of_one_le_left (sq_nonneg _) (by norm_num)

lemma ray_log_cont (z : ℂ) (hz : ‖z‖ ≤ 1 / 2) :
    ContinuousAt Complex.log (1 - z) := by
  apply continuousAt_clog
  rw [sub_eq_add_neg]
  apply Complex.mem_slitPlane_of_norm_lt_one
  rw [norm_neg]
  exact hz.trans_lt one_half_lt_one


open Filter
open scoped Classical Topology

/-- A continuous lift of a convergent exponential has a finite one-sided
limit when the exponential tends to a nonzero value. -/
lemma ray_exp_limit (F : ℝ → ℂ) (hF : ContinuousOn F (Set.Ioi 1)) (w : ℂ) (hw : w ≠ 0)
    (ht : Tendsto (fun s => Complex.exp (F s)) (𝓝[>] 1) (𝓝 w)) :
    ∃ z : ℂ, Tendsto F (𝓝[>] 1) (𝓝 z) := by
  let R : ℝ → ℂ := fun s => Complex.exp (F s) / w
  have hR : Tendsto R (𝓝[>] 1) (𝓝 1) := by
    simpa only [R, div_self hw] using ht.div_const w
  have hsl : R ⁻¹' Complex.slitPlane ∈ 𝓝[>] (1 : ℝ) :=
    hR (Complex.isOpen_slitPlane.mem_nhds Complex.one_mem_slitPlane)
  obtain ⟨r, hr, hsub⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp hsl
  change 1 < r at hr
  let D : ℝ → ℂ := fun s => F s - Complex.log (R s)
  have hI : ContinuousOn F (Set.Ioo 1 r) := hF.mono fun _ hs => hs.1
  have hRc : ContinuousOn R (Set.Ioo 1 r) := hI.cexp.div_const w
  have hD : ContinuousOn D (Set.Ioo 1 r) :=
    hI.sub (hRc.clog fun _ hs => hsub hs)
  have hdisc : IsDiscrete (Complex.exp ⁻¹' {w}) :=
    isDiscrete_iff_discreteTopology.mpr
      (Complex.isCoveringMapOn_exp w (by simpa using hw)).discreteTopology_fiber
  have hmap : Set.MapsTo D (Set.Ioo 1 r) (Complex.exp ⁻¹' {w}) := by
    intro s _
    change Complex.exp (F s - Complex.log (Complex.exp (F s) / w)) = w
    rw [Complex.exp_sub, Complex.exp_log (div_ne_zero (Complex.exp_ne_zero _) hw),
      div_div_cancel₀ (Complex.exp_ne_zero _)]
  obtain ⟨t, ht1, htr⟩ := exists_between hr
  have hsum : Tendsto (fun s => D t + Complex.log (R s)) (𝓝[>] 1) (𝓝 (D t)) := by
    simpa only [Complex.log_one, add_zero] using
      (hR.clog Complex.one_mem_slitPlane).const_add (D t)
  refine ⟨D t, hsum.congr' ?_⟩
  filter_upwards [Ioo_mem_nhdsGT hr] with s hs
  have he : D s = D t :=
    isPreconnected_Ioo.constant_of_mapsTo hdisc hD hmap hs ⟨ht1, htr⟩
  exact (sub_eq_iff_eq_add.mp he).symm

theorem prime_limit : OMA.R_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.H4 := by
  intro ι q χ hq hχ hs hh
  obtain ⟨w, hw, hlim⟩ := hh
  let z : ι → ℝ → ℂ := fun i s => χ i * (((q i : ℝ)^(-s) : ℝ) : ℂ)
  let L : ι → ℝ → ℂ := fun i s => Complex.log (1-z i s)
  let R : ι → ℝ → ℂ := fun i s => -L i s - z i s
  have h2 (i : ι) : 2 ≤ (q i : ℝ) := by exact_mod_cast hq i
  have hp (i : ι) : 0 < (q i : ℝ) := lt_of_lt_of_le (by norm_num) (h2 i)
  have hz (i : ι) (s t : ℝ) (h : t ≤ s) : ‖z i s‖ ≤ (q i : ℝ) ^ (-t) := by
    dsimp [z]
    rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg (Real.rpow_nonneg (hp i).le _)]
    exact (mul_le_of_le_one_left (by positivity) (hχ i)).trans
      (Real.rpow_le_rpow_of_exponent_le (one_le_two.trans (h2 i)) (neg_le_neg h))
  have hhalf (i : ι) (s : ℝ) (h : 1 ≤ s) : ‖z i s‖ ≤ 1/2 := by
    refine (hz i s 1 h).trans ?_
    rw [Real.rpow_neg_one,one_div]
    exact inv_anti₀ (by norm_num) (h2 i)
  have hzc (i : ι) : Continuous (z i) := by
    dsimp [z]
    fun_prop (disch := exact (hp i).ne')
  have hLc (i : ι) : ContinuousOn (L i) (Set.Ici 1) := by
    intro s h
    exact ((ray_log_cont _ (hhalf i s h)).comp (f := fun t => 1 - z i t)
      (continuousAt_const.sub (hzc i).continuousAt)).continuousWithinAt
  have hRb (i : ι) (s : ℝ) (h : 1 ≤ s) : ‖R i s‖ ≤ 2 * (q i : ℝ) ^ (-(2 : ℝ)) := by
    refine (ray_neg_log _ (hhalf i s h)).trans (mul_le_mul_of_nonneg_left ?_ (by norm_num))
    have hz' := hz i s 1 h
    rw [Real.rpow_neg_one] at hz'
    rw [Real.rpow_neg (hp i).le, Real.rpow_two, ← inv_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) hz' _
  have hRc : ContinuousOn (fun s => ∑' i, R i s) (Set.Ici 1) :=
    continuousOn_tsum (fun i => (hLc i).neg.sub (hzc i).continuousOn)
      ((hs 2 one_lt_two).mul_left 2) hRb
  have hsum (s : ℝ) (h : 1 < s) : Summable (fun i => z i s) :=
    .of_norm_bounded (hs s h) (fun i => hz i s s le_rfl)
  have hLs (s : ℝ) (h : 1 < s) : Summable (fun i => L i s) := by
    simpa only [L, sub_eq_add_neg] using
      Complex.summable_log_one_add_of_summable (hsum s h).neg
  have hZc : ContinuousOn (fun s => ∑' i, z i s) (Set.Ioi 1) := by
    intro s h
    obtain ⟨t,ht,hts⟩ := exists_between (show 1 < s from h)
    have hc : ContinuousOn (fun v => ∑' i, z i v) (Set.Ici t) :=
      continuousOn_tsum (fun i => (hzc i).continuousOn) (hs t ht) (fun i x h => hz i x t h)
    exact (hc.continuousAt (Ici_mem_nhds hts)).continuousWithinAt
  have hrel (s : ℝ) (h : 1 < s) :
      (∑' i, L i s) = -(∑' i, R i s) - ∑' i, z i s := by
    dsimp only [R]
    rw [((hLs s h).neg).tsum_sub (hsum s h),tsum_neg]
    ring
  have hcont : ContinuousOn (fun s => ∑' i, L i s) (Set.Ioi 1) :=
    ((hRc.mono Set.Ioi_subset_Ici_self).neg.sub hZc).congr (fun s h => hrel s h)
  have he : Tendsto (fun s => Complex.exp (∑' i, L i s)) (𝓝[>] 1) (𝓝 w) := by
    refine hlim.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with s h
    refine (Complex.cexp_tsum_eq_tprod (f := fun i => 1 - z i s) ?_ (hLs s h)).symm
    intro i
    apply sub_ne_zero.mpr
    exact ne_of_apply_ne norm (by rw [norm_one]; exact ne_of_gt ((hhalf i s (le_of_lt h)).trans_lt one_half_lt_one))
  obtain ⟨v,hv⟩ := ray_exp_limit _ hcont w hw he
  have hr : Tendsto (fun s => ∑' i, R i s) (𝓝[>] 1) (𝓝 (∑' i, R i 1)) :=
    (hRc 1 Set.self_mem_Ici).mono Set.Ioi_subset_Ici_self
  refine ⟨_, (hr.neg.sub hv).congr' ?_⟩
  filter_upwards [self_mem_nhdsWithin] with s h
  change -(∑' i, R i s) - (∑' i, L i s) = ∑' i, z i s
  rw [hrel s h]
  ring

end

end Ray

theorem OMA.solution : OMA.R_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.H4 := Ray.prime_limit

import FormalConjectures.Paper.RiemannZetaZeros

-- Reduction riemannZeta.simple_prop_one_hundred.R3 of Simple zeros of the Riemann zeta function on the critical line — simple prop one hundred
-- Credit: @Ethant35
-- Author: Ethan

namespace OMA.R_riemannZeta_simple_prop_one_hundred_R3

open Filter Topology MeasureTheory ZetaZeros Complex
open scoped ComplexConjugate

/-
A short-shift sign test for full density of simple critical-line zeros.

Write F(t) for the real part of completed zeta at 1/2 + it. For a fixed
fraction a of the mean spacing, put h = 2πa/log T. A sign change from t to
t+h forces a zero on the critical line, and one distinct zero can explain
at most h units of measure. Counting the excess multiplicity at each such
zero gives the unconditional inequality

  2 volume { t in (T, 2T-h) | F(t) F(t+h) < 0 } ≤ h (N + Ns).

H1 is the classical leading term of the Riemann–von Mangoldt formula.
H2 asks only about the values of the function at two nearby heights.
The shift parameter may depend on the allowed loss but must then stay
fixed as the height tends to infinity.
-/

/-- The standard total count, in the form used by the existing leading-term proof.
See riemannZeta.simple_prop_one_hundred.R1.H2.R2.H3. -/
def H1 : Prop :=
  Tendsto (fun T : ℝ => (N riemannZeta 0 T : ℝ) / (T * (Real.log T / (2 * Real.pi))))
    atTop (𝓝 1)

/-- At some fixed small scale the measure of sign changes nearly saturates
the bound predicted by the mean spacing. -/
def H2 : Prop :=
  let F (t : ℝ) := (completedRiemannZeta (1/2 + t * I)).re
  ∀ ε : ℝ, 0 < ε → ∃ a : ℝ, 0 < a ∧ a < 1 ∧ ∀ᶠ T : ℝ in atTop,
    let h := 2 * Real.pi * a / Real.log T
    (1 - ε) * a * T ≤ volume.real {t : ℝ | T < t ∧ t + h < 2*T ∧ F t * F (t+h) < 0}

section Line

theorem completed_real {s : ℂ} (hs : s.re = 1/2) :
    (completedRiemannZeta s).im = 0 := by
  have hp : 0 < s.re := by linarith
  have hc : conj s = 1 - s := by
    apply Complex.ext <;> simp
    linarith
  have hg : Gammaℝ (conj s) = conj (Gammaℝ s) := by
    have ha : (Real.pi : ℂ).arg ≠ Real.pi := by
      rw [arg_ofReal_of_nonneg Real.pi_pos.le]
      exact Real.pi_ne_zero.symm
    have hpow := Complex.cpow_conj (Real.pi : ℂ) (-s / 2) ha
    rw [conj_ofReal] at hpow
    rw [Gammaℝ_def, Gammaℝ_def, map_mul, ← Gamma_conj, ← hpow]
    simp [map_ofNat]
  have express (z : ℂ) (hz : 0 < z.re) :
      completedRiemannZeta z = riemannZeta z * Gammaℝ z := by
    have h0 : z ≠ 0 := by rintro rfl; simp at hz
    rw [riemannZeta_def_of_ne_zero h0, div_mul_cancel₀ _ (Gammaℝ_ne_zero_of_re_pos hz)]
  apply Complex.conj_eq_iff_im.mp
  calc
    _ = riemannZeta (conj s) * Gammaℝ (conj s) := by
      rw [express s hp, map_mul, riemannZeta_conj, hg]
    _ = completedRiemannZeta (conj s) := (express _ (by simpa using hp)).symm
    _ = _ := by rw [hc, completedRiemannZeta_one_sub]

theorem continuous_line :
    Continuous (fun t : ℝ => (completedRiemannZeta (1/2 + t * I)).re) := by
  apply continuous_iff_continuousAt.mpr
  intro t
  have ht : (1 / 2 + (t:ℂ) * I).re = 1/2 := by norm_num
  have h0 : (1 / 2 + (t:ℂ) * I) ≠ 0 := by
    intro h
    rw [h] at ht
    norm_num at ht
  have h1 : (1 / 2 + (t:ℂ) * I) ≠ 1 := by
    intro h
    rw [h] at ht
    norm_num at ht
  have hc : Continuous (fun x : ℝ => 1/2 + (x:ℂ)*I) := by fun_prop
  have hd : ContinuousAt (fun x : ℝ => completedRiemannZeta (1/2 + (x:ℂ)*I)) t :=
    ContinuousAt.comp (f := fun x : ℝ => 1/2 + (x:ℂ)*I) (g := completedRiemannZeta)
      (differentiableAt_completedZeta h0 h1).continuousAt hc.continuousAt
  exact ContinuousAt.comp (g := Complex.re) (f := fun x : ℝ =>
    completedRiemannZeta (1/2 + (x:ℂ)*I)) continuous_re.continuousAt hd

theorem sign_zero {t h : ℝ} (hh : 0 < h)
    (hflip : (completedRiemannZeta (1/2 + t * I)).re *
      (completedRiemannZeta (1/2 + (t+h : ℝ) * I)).re < 0) :
    ∃ z : ℂ, riemannZeta z = 0 ∧ z.re = 1/2 ∧ t < z.im ∧ z.im < t+h := by
  let F (u : ℝ) := (completedRiemannZeta (1/2 + u * I)).re
  have hf : Continuous F := continuous_line
  have hit : 0 ∈ F '' Set.Ioo t (t+h) := by
    rcases (mul_neg_iff.mp (show F t * F (t+h) < 0 from hflip)) with ha | ha
    · exact intermediate_value_Ioo' (by linarith) hf.continuousOn ⟨ha.2, ha.1⟩
    · exact intermediate_value_Ioo (by linarith) hf.continuousOn ha
  obtain ⟨u, hu, hFu⟩ := hit
  let z := 1/2 + (u:ℂ) * I
  have hr : z.re = 1/2 := by norm_num [z]
  have h0 : z ≠ 0 := by intro he; rw [he] at hr; norm_num at hr
  refine ⟨z, ?_, hr, by simpa [z] using hu.1, by simpa [z] using hu.2⟩
  have he : completedRiemannZeta z = 0 :=
    Complex.ext hFu (completed_real hr)
  rw [riemannZeta_def_of_ne_zero h0, he, zero_div]

end Line

-- The compact-window and analytic-order arguments adapt work by @vavo
-- and @ptc-prover-bot from the following files.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/77f181f8d7/proofs/riemannZeta.simple_prop_one_hundred.R2.H2.R1.H1.lean
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/0b1eb3df73dea896bad72d49729553f57e6c5c19/proofs/riemannZeta.simple_prop_one_hundred.R1.H2.R2.H3.lean
-- Copyright (c) 2026 Anthropic, PBC. All rights reserved.
-- SPDX-License-Identifier: Apache-2.0

theorem finite_window {a b : ℝ} (ha : 0 ≤ a) :
    (nontrivialZeros riemannZeta a b).Finite := by
  apply (isCompact_closedBall (0 : ℂ) (1 + b)).inter_riemannZetaZeros_finite.subset
  rintro z ⟨hz, h0, h1, hlo, hhi⟩
  refine ⟨?_, mem_riemannZetaZeros.mpr hz⟩
  rw [Metric.mem_closedBall, dist_zero_right]
  apply (Complex.norm_le_abs_re_add_abs_im z).trans
  rw [abs_of_pos h0, abs_of_pos (ha.trans_lt hlo)]
  linarith

theorem line_hit_bound {T h : ℝ} (hT : 0 < T) (hh : 0 < h) :
    let F (t : ℝ) := (completedRiemannZeta (1/2 + t * I)).re
    volume.real {t : ℝ | T < t ∧ t+h < 2*T ∧ F t * F (t+h) < 0} ≤
      ({z ∈ nontrivialZeros riemannZeta T (2*T) | z.re = 1/2}.ncard : ℝ) * h := by
  classical
  intro F
  have hf : {z ∈ nontrivialZeros riemannZeta T (2*T) | z.re = 1/2}.Finite :=
    (finite_window hT.le).subset (fun _ hz => hz.1)
  let L := hf.toFinset
  let J (z : ℂ) := Set.Ioo (z.im - h) z.im
  have sub : {t : ℝ | T < t ∧ t+h < 2*T ∧ F t * F (t+h) < 0} ⊆ ⋃ z ∈ L, J z := by
    rintro t ⟨ht, ht', hs⟩
    obtain ⟨z, hz, hr, hl, hu⟩ := sign_zero hh hs
    have hL : z ∈ L := hf.mem_toFinset.mpr ⟨⟨hz, by linarith, by linarith,
      ht.trans hl, (hu.trans ht').le⟩, hr⟩
    exact Set.mem_iUnion.mpr ⟨z, Set.mem_iUnion.mpr ⟨hL, by exact ⟨by linarith, hl⟩⟩⟩
  have hfinite : volume (⋃ z ∈ L, J z) ≠ ⊤ := by
    apply ne_of_lt
    exact (measure_biUnion_finset_le L J).trans_lt
      (ENNReal.sum_lt_top.mpr fun z _ => measure_Ioo_lt_top)
  have hJ (z : ℂ) : volume.real (J z) = h := by
    simp [J, Real.volume_real_Ioo, hh.le]
  rw [Set.ncard_eq_toFinset_card _ hf]
  refine (measureReal_mono sub hfinite).trans ((measureReal_biUnion_finset_le L J).trans ?_)
  simp [hJ, L]

theorem positive_order {z : ℂ} (h : z.re < 1) (hz : riemannZeta z = 0) :
    0 < analyticOrderNatAt riemannZeta z := by
  have hz1 : z ∈ ({1}ᶜ : Set ℂ) := by
    change z ≠ 1
    intro he
    simp [he] at h
  have hc : IsConnected ({1}ᶜ : Set ℂ) :=
    isConnected_compl_singleton_of_one_lt_rank (by simp [Complex.rank_real_complex]) 1
  have h2 : (2 : ℂ) ∈ ({1}ᶜ : Set ℂ) := by norm_num
  have hfin : analyticOrderAt riemannZeta z ≠ ⊤ := by
    refine analyticOn_riemannZeta.analyticOrderAt_ne_top_of_isPreconnected
      hc.isPreconnected h2 hz1 ?_
    rw [(analyticOn_riemannZeta _ h2).analyticOrderAt_eq_zero.mpr
      (riemannZeta_ne_zero_of_one_lt_re (by norm_num))]
    exact ENat.zero_ne_top
  have hne := (analyticOn_riemannZeta z hz1).analyticOrderAt_ne_zero.mpr hz
  obtain ⟨m, hm⟩ := ENat.ne_top_iff_exists.mp hfin
  unfold analyticOrderNatAt
  rw [← hm] at hne ⊢
  simp only [ENat.toNat_natCast, ne_eq, Nat.cast_eq_zero] at hne ⊢
  omega

theorem count_distinct_line {T : ℝ} (hT : 0 < T) :
    2 * {z ∈ nontrivialZeros riemannZeta T (2*T) | z.re = 1/2}.ncard ≤
      N riemannZeta T (2*T) + Ns riemannZeta T (2*T) := by
  classical
  have hf := finite_window (b := 2*T) hT.le
  let Z := hf.toFinset
  let A (z : ℂ) := z.re = 1/2
  let S (z : ℂ) := A z ∧ analyticOrderAt riemannZeta z = 1
  have filter_count (P : ℂ → Prop) [DecidablePred P] :
      {z ∈ nontrivialZeros riemannZeta T (2*T) | P z}.ncard = (Z.filter P).card := by
    rw [← Set.ncard_coe_finset]
    congr 1
    ext z
    simp [Z]
  unfold N Complex.zeroCountOn Ns
  rw [finsum_mem_eq_finite_toFinset_sum _ hf, filter_count A, filter_count S]
  change 2 * (Z.filter A).card ≤
    (∑ z ∈ Z, analyticOrderNatAt riemannZeta z) + (Z.filter S).card
  rw [← Nat.cast_id (Z.filter A).card, ← Finset.sum_boole A Z,
    ← Nat.cast_id (Z.filter S).card, ← Finset.sum_boole S Z,
    Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro z hz
  by_cases ha : A z
  · rw [if_pos ha]
    have hz0 := hf.mem_toFinset.mp hz
    have hp := positive_order hz0.2.2.1 hz0.1
    by_cases hm : analyticOrderNatAt riemannZeta z = 1
    · have hs : S z := ⟨ha, by
        simpa using (ENat.toNat_eq_iff (by decide : (1 : ℕ) ≠ 0)).mp hm⟩
      rw [if_pos hs, hm]
      norm_num
    · omega
  · rw [if_neg ha]
    simp

/-- A bound at every positive shift, with no unproved analytic inputs. -/
theorem sign_change_bound {T h : ℝ} (hT : 0 < T) (hh : 0 < h) :
    let F (t : ℝ) := (completedRiemannZeta (1/2 + t * I)).re
    2 * volume.real {t : ℝ | T < t ∧ t+h < 2*T ∧ F t * F (t+h) < 0} ≤
      ((N riemannZeta T (2*T) : ℝ) + Ns riemannZeta T (2*T)) * h := by
  have hc : 2 * ({z ∈ nontrivialZeros riemannZeta T (2*T) | z.re = 1/2}.ncard : ℝ) ≤
      (N riemannZeta T (2*T) : ℝ) + Ns riemannZeta T (2*T) := by
    exact_mod_cast count_distinct_line hT
  intro F
  have hv := line_hit_bound hT hh
  dsimp only [F] at hv ⊢
  linarith only [hv, mul_le_mul_of_nonneg_right hc hh.le]

theorem count_add {T : ℝ} (hT : 0 < T) :
    N riemannZeta 0 (2*T) = N riemannZeta 0 T + N riemannZeta T (2*T) := by
  let A := nontrivialZeros riemannZeta 0 T
  let B := nontrivialZeros riemannZeta T (2*T)
  have hdisj : Disjoint A B := by
    apply Set.disjoint_left.mpr
    exact fun z hz hw => (not_lt_of_ge hz.2.2.2.2) hw.2.2.2.1
  have hu : nontrivialZeros riemannZeta 0 (2*T) = A ∪ B := by
    ext z
    simp only [A, B, nontrivialZeros, Set.mem_ofPred_eq, Set.mem_union]
    constructor
    · rintro ⟨hz, h0, h1, hi, hj⟩
      rcases le_or_gt z.im T with ht | ht
      · exact Or.inl ⟨hz, h0, h1, hi, ht⟩
      · exact Or.inr ⟨hz, h0, h1, ht, hj⟩
    · rintro (⟨hz, h0, h1, hi, hj⟩ | ⟨hz, h0, h1, hi, hj⟩)
      · exact ⟨hz, h0, h1, hi, by linarith⟩
      · exact ⟨hz, h0, h1, by linarith, hj⟩
  unfold N Complex.zeroCountOn
  rw [hu]
  exact finsum_mem_union hdisj (finite_window le_rfl) (finite_window hT.le)

theorem dyadic_count (h1 : H1) :
    Tendsto (fun T : ℝ => (N riemannZeta T (2*T) : ℝ) /
      (T * (Real.log T / (2 * Real.pi)))) atTop (𝓝 1) := by
  let M (T : ℝ) := T * (Real.log T / (2 * Real.pi))
  have hratio : Tendsto (fun T => M (2*T) / M T) atTop (𝓝 2) := by
    have h : Tendsto (fun T : ℝ => 2 + 2 * Real.log 2 / Real.log T)
        atTop (𝓝 (2+0)) := tendsto_const_nhds.add
          (tendsto_const_nhds.div_atTop Real.tendsto_log_atTop)
    rw [add_zero] at h
    refine h.congr' ?_
    filter_upwards [eventually_gt_atTop (1:ℝ)] with T hT
    have ht : 0 < T := by linarith
    have hl := Real.log_pos hT
    unfold M
    rw [Real.log_mul (by norm_num) ht.ne']
    field_simp
    ring
  unfold H1 at h1
  have h2 : Tendsto (fun T : ℝ => 2*T) atTop atTop :=
    tendsto_id.const_mul_atTop (by norm_num)
  have h := ((h1.comp h2).mul hratio).sub h1
  norm_num only [one_mul, show (2:ℝ)-1 = 1 by norm_num] at h
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop (1:ℝ)] with T hT
  have ht : 0 < T := by linarith
  have hu : 1 < 2*T := by linarith
  have hm : 0 < M T := by unfold M; exact mul_pos ht (div_pos (Real.log_pos hT) (by positivity))
  have hm' : 0 < M (2*T) := by
    unfold M
    exact mul_pos (by positivity) (div_pos (Real.log_pos hu) (by positivity))
  change (N riemannZeta 0 (2*T) : ℝ) / M (2*T) * (M (2*T) / M T) -
    (N riemannZeta 0 T : ℝ) / M T = (N riemannZeta T (2*T) : ℝ) / M T
  rw [count_add ht, Nat.cast_add]
  field_simp
  ring

theorem density_bound (h1 : H1) (h2 : H2) (ε : ℝ) (he : 0 < ε) :
    ∀ᶠ T : ℝ in atTop, (1-ε) * N riemannZeta T (2*T) ≤ Ns riemannZeta T (2*T) := by
  let d := min (ε/4) (1/4 : ℝ)
  have hd : 0 < d := lt_min (by positivity) (by norm_num)
  have hde : 4*d ≤ ε := by linarith [show d ≤ ε/4 from min_le_left _ _]
  have hd' : d ≤ 1/4 := min_le_right _ _
  obtain ⟨a, ha, _, hflip⟩ := h2 d hd
  have hn := (dyadic_count h1).eventually (gt_mem_nhds (show 1 < 1+d by linarith))
  filter_upwards [eventually_gt_atTop (1 : ℝ), hflip, hn] with T hT hsign hc
  have ht : 0 < T := by linarith
  have hl := Real.log_pos hT
  let M := T * (Real.log T / (2 * Real.pi))
  let h := 2 * Real.pi * a / Real.log T
  have hm : 0 < M := by unfold M; positivity
  have hh : 0 < h := by unfold h; positivity
  have hMh : M * h = a * T := by unfold M h; field_simp
  let n : ℝ := N riemannZeta T (2*T)
  let s : ℝ := Ns riemannZeta T (2*T)
  have hit : 2 * (1-d) * M ≤ n + s := by
    apply (mul_le_mul_iff_left₀ hh).mp
    rw [mul_assoc, hMh]
    have hub := sign_change_bound ht hh
    dsimp only [n, s, h] at hub hsign ⊢
    linarith only [hsign, hub]
  have hn' : n ≤ (1+d) * M := ((div_lt_iff₀ hm).mp hc).le
  have hnn : 0 ≤ n := by unfold n; positivity
  change (1-ε)*n ≤ s
  linarith only [hit, mul_le_mul_of_nonneg_right hde hnn,
    mul_le_mul_of_nonneg_left hn' (show 0 ≤ 2-4*d by linarith),
    mul_nonneg (sq_nonneg d) hm.le]

/-- Package eventual estimates with arbitrary fixed losses as one error function.
Division by zero is dealt with explicitly. -/
theorem package_bound (n s : ℝ → ℝ) (hn : ∀ T, 0 ≤ n T) (hs : ∀ T, 0 ≤ s T)
    (h : ∀ ε : ℝ, 0 < ε → ∀ᶠ T in atTop, (1-ε)*n T ≤ s T) :
    ∃ o : ℝ → ℝ, o =o[atTop] (1 : ℝ → ℝ) ∧ ∀ T > 0, (1-o T)*n T ≤ s T := by
  let o (T : ℝ) := max 0 ((n T - s T) / n T)
  refine ⟨o, (Asymptotics.isLittleO_one_iff ℝ).mpr ?_, ?_⟩
  · apply tendsto_order.mpr
    constructor
    · intro a ha
      exact Eventually.of_forall fun T => ha.trans_le (le_max_left _ _)
    · intro b hb
      filter_upwards [h (b/2) (by positivity)] with T hT
      apply max_lt hb
      rcases (hn T).eq_or_lt with he | hp
      · simpa [← he]
      · apply (div_lt_iff₀ hp).mpr
        nlinarith
  · intro T _
    rcases (hn T).eq_or_lt with he | hp
    · simpa [← he] using hs T
    have ho : (n T - s T) / n T ≤ o T := le_max_right _ _
    linarith only [(div_le_iff₀ hp).mp ho]

theorem main : H1 → H2 → type_of% @riemannZeta.simple_prop_one_hundred := by
  intro h1 h2
  exact package_bound (fun T => N riemannZeta T (2*T)) (fun T => Ns riemannZeta T (2*T))
    (by intro; positivity) (by intro; positivity) (density_bound h1 h2)

end OMA.R_riemannZeta_simple_prop_one_hundred_R3

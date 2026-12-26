import OMAReductions.R_mo_365621_R1_H3_R1_H2_R1_H3_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H3_R1
import Mathlib

-- Credit: @bigdegenenergy

/-!
Unconditional proof of
mo-365621.R1.H3.R1.H2.R1.H3.R1.H1.R1.H3.R1.H3.R1.H2.R1.H1.R1.H3.R1.H1:

If `G : ℂ → ℂ` is holomorphic on the open unit disk `Metric.ball (0 : ℂ) 1` with `G 0 ≠ 0`, and
every Maclaurin coefficient of `deriv G / G` at `0` has nonnegative real part, then `G` has no
zeros in the open unit disk.

Proof strategy:
  1. If `G` has a zero in `Metric.ball (0 : ℂ) 1`, compactness yields a smallest modulus `R ∈ (0, 1)`
     of a zero of `G`, and isolated zeros yield finiteness of zeros in `closedBall 0 R`.
  2. Iterated `dslope` extraction factors `G z = (∏_{a ∈ L} (z - a)) * H z` with `L` nonempty,
     `‖a‖ = R` for all `a ∈ L`, `H` holomorphic on `ball 0 1`, and `H` nonvanishing on `closedBall 0 R`.
  3. On `ball 0 R`, `deriv G / G = deriv H / H + ∑_{a ∈ L} (z - a)⁻¹`, so the `n`-th Maclaurin
     coefficient equals that of `deriv H / H` minus `∑_{a ∈ L} (a ^ (n + 1))⁻¹`.
  4. Compactness enlarges the zero-free radius of `H` to `R₁ ∈ (R, 1)`, and Cauchy's integral
     formula bounds the `n`-th Taylor coefficient of `deriv H / H` by `M / R₁ ^ n`.
  5. Finite pigeonhole simultaneous Diophantine approximation chooses `m = n + 1` arbitrarily large
     with `cos (m * a.arg) ≥ 1 / 2` for all `a ∈ L`, forcing the `n`-th real part strictly negative.
-/

namespace OMA.P_mo_365621_R1_H3_R1_H2_R1_H3_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H3_R1_H1

open Complex Filter Metric MeasureTheory
open scoped BigOperators Topology

private theorem cauchy_taylor_coeff_le {f : ℂ → ℂ} {R M : ℝ}
    (hR : 0 < R)
    (hf : DifferentiableOn ℂ f (Metric.closedBall (0 : ℂ) R))
    (hbound : ∀ z ∈ Metric.sphere (0 : ℂ) R, ‖f z‖ ≤ M) (n : ℕ) :
    ‖iteratedDeriv n f 0 / (n.factorial : ℂ)‖ ≤ M / R ^ n := by
  have hci := hf.circleIntegral_one_div_sub_center_pow_smul hR n
  have h2pi_ne : (2 * (Real.pi : ℂ) * Complex.I) ≠ 0 := by
    simp [Real.pi_ne_zero, Complex.I_ne_zero]
  have hcoeff :
      iteratedDeriv n f 0 / (n.factorial : ℂ) =
        (2 * (Real.pi : ℂ) * Complex.I)⁻¹ •
          ∮ z in C((0 : ℂ), R), (1 / (z - 0) ^ (n + 1)) • f z := by
    rw [hci, smul_smul]
    have hmul :
        (2 * (Real.pi : ℂ) * Complex.I)⁻¹ * (2 * (Real.pi : ℂ) * Complex.I / (n.factorial : ℂ)) =
          ((n.factorial : ℂ))⁻¹ := by
      field_simp [h2pi_ne]
    rw [hmul, smul_eq_mul, div_eq_inv_mul]
  rw [hcoeff]
  have hpt : ∀ z ∈ Metric.sphere (0 : ℂ) R,
      ‖(1 / (z - 0) ^ (n + 1)) • f z‖ ≤ M / R ^ (n + 1) := by
    intro z hz
    have hznorm : ‖z‖ = R := by simpa [Metric.mem_sphere, dist_zero_right] using hz
    rw [smul_eq_mul, sub_zero, norm_mul, norm_div, norm_one, norm_pow, hznorm, one_div]
    have hfz : ‖f z‖ ≤ M := hbound z hz
    calc (R ^ (n + 1))⁻¹ * ‖f z‖
        ≤ (R ^ (n + 1))⁻¹ * M := mul_le_mul_of_nonneg_left hfz (by positivity)
      _ = M / R ^ (n + 1) := by ring
  have hle := circleIntegral.norm_two_pi_i_inv_smul_integral_le_of_norm_le_const hR.le hpt
  calc ‖(2 * (Real.pi : ℂ) * Complex.I)⁻¹ •
          ∮ z in C((0 : ℂ), R), (1 / (z - 0) ^ (n + 1)) • f z‖
      ≤ R * (M / R ^ (n + 1)) := hle
    _ = M / R ^ n := by
        rw [pow_succ']
        field_simp [hR.ne']

private theorem analyticOrderAt_ne_top_of_zero_ne {H : ℂ → ℂ}
    (hH_diff : DifferentiableOn ℂ H (Metric.ball (0 : ℂ) 1)) (hH0 : H 0 ≠ 0)
    {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    analyticOrderAt H z ≠ ⊤ := by
  intro htop
  have hH_an : AnalyticOnNhd ℂ H (Metric.ball (0 : ℂ) 1) :=
    hH_diff.analyticOnNhd Metric.isOpen_ball
  have hfreq : ∃ᶠ w in 𝓝[≠] z, H w = 0 := by
    have hev : ∀ᶠ w in 𝓝 z, H w = 0 := analyticOrderAt_eq_top.mp htop
    have hev' : ∀ᶠ w in 𝓝[≠] z, H w = 0 := hev.filter_mono nhdsWithin_le_nhds
    exact hev'.frequently
  have hpre : IsPreconnected (Metric.ball (0 : ℂ) 1) :=
    (convex_ball (0 : ℂ) 1).isPreconnected
  have heq0 := hH_an.eqOn_zero_of_preconnected_of_frequently_eq_zero hpre hz hfreq
  exact hH0 (heq0 (Metric.mem_ball_self (by norm_num)))

private theorem finite_zeros_closedBall {H : ℂ → ℂ}
    (hH_diff : DifferentiableOn ℂ H (Metric.ball (0 : ℂ) 1)) (hH0 : H 0 ≠ 0)
    {R : ℝ} (hR1 : R < 1) :
    {w ∈ Metric.closedBall (0 : ℂ) R | H w = 0}.Finite := by
  by_contra hinf
  have hinf' : {w ∈ Metric.closedBall (0 : ℂ) R | H w = 0}.Infinite := hinf
  have hsub : {w ∈ Metric.closedBall (0 : ℂ) R | H w = 0} ⊆ Metric.closedBall (0 : ℂ) R :=
    fun _ hw => hw.1
  obtain ⟨z, hzK, hacc⟩ := hinf'.exists_accPt_of_subset_isCompact (isCompact_closedBall (0 : ℂ) R) hsub
  have hz_ball : z ∈ Metric.ball (0 : ℂ) 1 := Metric.closedBall_subset_ball hR1 hzK
  have hfreq : ∃ᶠ w in 𝓝[≠] z, H w = 0 := by
    rw [accPt_principal_iff_clusterPt, clusterPt_principal_iff] at hacc
    rw [Filter.frequently_iff]
    intro U hU
    rw [mem_nhdsWithin] at hU
    obtain ⟨V, hVopen, hzV, hVU⟩ := hU
    obtain ⟨w, hwV, hwS, hwne⟩ := hacc V (hVopen.mem_nhds hzV)
    exact ⟨w, hVU ⟨hwV, hwne⟩, hwS.2⟩
  have hH_an : AnalyticOnNhd ℂ H (Metric.ball (0 : ℂ) 1) :=
    hH_diff.analyticOnNhd Metric.isOpen_ball
  have hpre : IsPreconnected (Metric.ball (0 : ℂ) 1) :=
    (convex_ball (0 : ℂ) 1).isPreconnected
  have heq0 := hH_an.eqOn_zero_of_preconnected_of_frequently_eq_zero hpre hz_ball hfreq
  exact hH0 (heq0 (Metric.mem_ball_self (by norm_num)))

private theorem exists_min_norm_zero {G : ℂ → ℂ}
    (hG_diff : DifferentiableOn ℂ G (Metric.ball (0 : ℂ) 1)) (hG0 : G 0 ≠ 0)
    {w₀ : ℂ} (hw₀ : ‖w₀‖ < 1) (hGw₀ : G w₀ = 0) :
    ∃ R : ℝ, 0 < R ∧ R < 1 ∧ (∀ w : ℂ, ‖w‖ < R → G w ≠ 0) ∧ (∃ z : ℂ, ‖z‖ = R ∧ G z = 0) := by
  set K : Set ℂ := Metric.closedBall (0 : ℂ) ‖w₀‖
  set Z : Set ℂ := {w ∈ K | G w = 0}
  have hK_sub : K ⊆ Metric.ball (0 : ℂ) 1 := Metric.closedBall_subset_ball hw₀
  have hK_comp : IsCompact K := isCompact_closedBall (0 : ℂ) ‖w₀‖
  have hG_cont : ContinuousOn G K := (hG_diff.mono hK_sub).continuousOn
  have hZ_closed : IsClosed Z := by
    have h1 : Z = K ∩ G ⁻¹' {0} := rfl
    rw [h1]
    exact hG_cont.preimage_isClosed_of_isClosed Metric.isClosed_closedBall isClosed_singleton
  have hZ_comp : IsCompact Z := hK_comp.of_isClosed_subset hZ_closed (fun _ h => h.1)
  have hZ_ne : Z.Nonempty := ⟨w₀, by simp [K, Metric.mem_closedBall, dist_zero_right], hGw₀⟩
  obtain ⟨z, hzZ, hzMin⟩ := hZ_comp.exists_isMinOn hZ_ne continuous_norm.continuousOn
  refine ⟨‖z‖, ?_, ?_, ?_, ⟨z, rfl, hzZ.2⟩⟩
  · have hz_ne : z ≠ 0 := by
      intro h0
      rw [h0] at hzZ
      exact hG0 hzZ.2
    exact norm_pos_iff.mpr hz_ne
  · have hzle : ‖z‖ ≤ ‖w₀‖ := by simpa [K, Metric.mem_closedBall, dist_zero_right] using hzZ.1
    linarith
  · intro w hw hGw
    have hzle : ‖z‖ ≤ ‖w₀‖ := by simpa [K, Metric.mem_closedBall, dist_zero_right] using hzZ.1
    have hwZ : w ∈ Z := ⟨by simpa [K, Metric.mem_closedBall, dist_zero_right] using le_trans hw.le hzle, hGw⟩
    have hmin : ‖z‖ ≤ ‖w‖ := hzMin hwZ
    linarith

private theorem factor_zeros_aux (R : ℝ) (hR1 : R < 1) :
    ∀ N : ℕ, ∀ H : ℂ → ℂ,
      (hH_diff : DifferentiableOn ℂ H (Metric.ball (0 : ℂ) 1)) →
      (hH0 : H 0 ≠ 0) →
      (∀ w : ℂ, ‖w‖ < R → H w ≠ 0) →
      (∑ w ∈ (finite_zeros_closedBall hH_diff hH0 hR1).toFinset, analyticOrderNatAt H w) ≤ N →
      ∃ (L : List ℂ) (H' : ℂ → ℂ),
        (∀ a ∈ L, ‖a‖ = R) ∧
        DifferentiableOn ℂ H' (Metric.ball (0 : ℂ) 1) ∧
        (∀ z : ℂ, H z = (L.map (fun a => z - a)).prod * H' z) ∧
        (∀ z ∈ Metric.closedBall (0 : ℂ) R, H' z ≠ 0) := by
  intro N
  induction N with
  | zero =>
    intro H hH_diff hH0 hH_ball hsum0
    refine ⟨[], H, by simp, hH_diff, by simp, ?_⟩
    intro z hz hHz
    have hz_mem : z ∈ (finite_zeros_closedBall hH_diff hH0 hR1).toFinset := by
      rw [Set.Finite.mem_toFinset]
      exact ⟨hz, hHz⟩
    have hord_pos : 0 < analyticOrderNatAt H z := by
      have hz_ball : z ∈ Metric.ball (0 : ℂ) 1 := Metric.closedBall_subset_ball hR1 hz
      have hH_an : AnalyticAt ℂ H z := hH_diff.analyticAt (Metric.isOpen_ball.mem_nhds hz_ball)
      have hne_top : analyticOrderAt H z ≠ ⊤ := analyticOrderAt_ne_top_of_zero_ne hH_diff hH0 hz_ball
      have hne_zero : analyticOrderAt H z ≠ 0 := by
        rw [ne_eq, hH_an.analyticOrderAt_eq_zero]
        push Not
        exact hHz
      have hcast : (analyticOrderNatAt H z : ℕ∞) = analyticOrderAt H z :=
        ENat.natCast_toNat hne_top
      by_contra hle0
      have h0 : analyticOrderNatAt H z = 0 := by omega
      rw [h0, Nat.cast_zero] at hcast
      exact hne_zero hcast.symm
    have hle_sum : analyticOrderNatAt H z ≤
        ∑ w ∈ (finite_zeros_closedBall hH_diff hH0 hR1).toFinset, analyticOrderNatAt H w :=
      Finset.single_le_sum (fun _ _ => Nat.zero_le _) hz_mem
    omega
  | succ N ih =>
    intro H hH_diff hH0 hH_ball hsum_le
    by_cases hall : ∀ z ∈ Metric.closedBall (0 : ℂ) R, H z ≠ 0
    · exact ⟨[], H, by simp, hH_diff, by simp, hall⟩
    · push Not at hall
      obtain ⟨a, ha_cb, ha_zero⟩ := hall
      have ha_norm_le : ‖a‖ ≤ R := by simpa [Metric.mem_closedBall, dist_zero_right] using ha_cb
      have ha_norm : ‖a‖ = R := by
        by_contra hne
        have hlt : ‖a‖ < R := lt_of_le_of_ne ha_norm_le hne
        exact hH_ball a hlt ha_zero
      have ha_ball : a ∈ Metric.ball (0 : ℂ) 1 := Metric.closedBall_subset_ball hR1 ha_cb
      set H₁ : ℂ → ℂ := dslope H a
      have hH₁_diff : DifferentiableOn ℂ H₁ (Metric.ball (0 : ℂ) 1) :=
        (Complex.differentiableOn_dslope (Metric.isOpen_ball.mem_nhds ha_ball)).mpr hH_diff
      have hmul_eq : ∀ z : ℂ, (z - a) * H₁ z = H z := fun z => by
        simpa [smul_eq_mul] using sub_smul_dslope_of_zero ha_zero z
      have hH₁_0 : H₁ 0 ≠ 0 := by
        intro h0
        have := hmul_eq 0
        rw [h0, mul_zero] at this
        exact hH0 this.symm
      have hH₁_ball : ∀ w : ℂ, ‖w‖ < R → H₁ w ≠ 0 := by
        intro w hw h0
        have := hmul_eq w
        rw [h0, mul_zero] at this
        exact hH_ball w hw this.symm
      set S := (finite_zeros_closedBall hH_diff hH0 hR1).toFinset
      set S₁ := (finite_zeros_closedBall hH₁_diff hH₁_0 hR1).toFinset
      have hS₁_sub : S₁ ⊆ S := by
        intro w hw
        rw [Set.Finite.mem_toFinset] at hw ⊢
        refine ⟨hw.1, ?_⟩
        rw [← hmul_eq w, hw.2, mul_zero]
      have ha_mem_S : a ∈ S := by
        rw [Set.Finite.mem_toFinset]
        exact ⟨ha_cb, ha_zero⟩
      have hord_rel : ∀ w ∈ S,
          analyticOrderNatAt H w =
            (if w = a then 1 else 0) + analyticOrderNatAt H₁ w := by
        intro w hw
        have hw_cb : w ∈ Metric.closedBall (0 : ℂ) R := ((Set.Finite.mem_toFinset _).mp hw).1
        have hw_ball : w ∈ Metric.ball (0 : ℂ) 1 := Metric.closedBall_subset_ball hR1 hw_cb
        have hlin_an : AnalyticAt ℂ (fun z : ℂ => z - a) w :=
          analyticAt_id.sub analyticAt_const
        have hH₁_an : AnalyticAt ℂ H₁ w :=
          hH₁_diff.analyticAt (Metric.isOpen_ball.mem_nhds hw_ball)
        have hH₁_ne_top : analyticOrderAt H₁ w ≠ ⊤ :=
          analyticOrderAt_ne_top_of_zero_ne hH₁_diff hH₁_0 hw_ball
        have hlin_ord : analyticOrderAt (fun z : ℂ => z - a) w = if w = a then 1 else 0 := by
          split_ifs with hwa
          · rw [hwa]
            exact analyticOrderAt_id_sub_const_self
          · exact analyticOrderAt_id_sub_const_of_ne hwa
        have hlin_ne_top : analyticOrderAt (fun z : ℂ => z - a) w ≠ ⊤ := by
          rw [hlin_ord]
          split_ifs <;> simp
        have hfun_eq : H = (fun z : ℂ => z - a) * H₁ := funext fun z => (hmul_eq z).symm
        rw [hfun_eq, analyticOrderNatAt_mul hlin_an hH₁_an hlin_ne_top hH₁_ne_top]
        congr 1
        simp only [analyticOrderNatAt, hlin_ord]
        split_ifs <;> simp
      have hsum_drop :
          ∑ w ∈ S₁, analyticOrderNatAt H₁ w + 1 ≤ ∑ w ∈ S, analyticOrderNatAt H w := by
        have h1 : ∑ w ∈ S₁, analyticOrderNatAt H₁ w ≤ ∑ w ∈ S, analyticOrderNatAt H₁ w :=
          Finset.sum_le_sum_of_subset hS₁_sub
        have h2 : ∑ w ∈ S, analyticOrderNatAt H w =
            (∑ w ∈ S, if w = a then 1 else 0) + ∑ w ∈ S, analyticOrderNatAt H₁ w := by
          rw [← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl hord_rel
        have h3 : (∑ w ∈ S, if w = a then 1 else 0) = 1 := by
          rw [Finset.sum_ite_eq' S a (fun _ => 1), if_pos ha_mem_S]
        omega
      have hsum₁_le : ∑ w ∈ S₁, analyticOrderNatAt H₁ w ≤ N := by omega
      obtain ⟨L₁, H', hL₁_norm, hH'_diff, hH'_eq, hH'_ne⟩ :=
        ih H₁ hH₁_diff hH₁_0 hH₁_ball hsum₁_le
      refine ⟨a :: L₁, H', ?_, hH'_diff, ?_, hH'_ne⟩
      · intro x hx
        rcases List.mem_cons.mp hx with rfl | hx'
        · exact ha_norm
        · exact hL₁_norm x hx'
      · intro z
        rw [List.map_cons, List.prod_cons, mul_assoc, ← hH'_eq z, hmul_eq z]

private theorem iteratedDeriv_inv_sub (a : ℂ) :
    ∀ n : ℕ, ∀ z : ℂ, z ≠ a →
      iteratedDeriv n (fun w : ℂ => (w - a)⁻¹) z =
        (-1 : ℂ) ^ n * (n.factorial : ℂ) * ((z - a)⁻¹) ^ (n + 1) := by
  intro n
  induction n with
  | zero =>
    intro z _
    simp
  | succ n ih =>
    intro z hza
    rw [iteratedDeriv_succ]
    have hU : {w : ℂ | w ≠ a} ∈ 𝓝 z := isOpen_ne.mem_nhds hza
    have hev : iteratedDeriv n (fun w : ℂ => (w - a)⁻¹) =ᶠ[𝓝 z]
        fun w : ℂ => (-1 : ℂ) ^ n * (n.factorial : ℂ) * ((w - a)⁻¹) ^ (n + 1) := by
      filter_upwards [hU] with w hw
      exact ih w hw
    rw [hev.deriv_eq]
    have hsub_ne : z - a ≠ 0 := sub_ne_zero.mpr hza
    have h1 : HasDerivAt (fun w : ℂ => (w - a)⁻¹) (-1 / (z - a) ^ 2) z := by
      have h0 : HasDerivAt (fun w : ℂ => w - a) 1 z := (hasDerivAt_id z).sub_const a
      exact h0.inv hsub_ne
    have h2 : HasDerivAt (fun w : ℂ => ((w - a)⁻¹) ^ (n + 1))
        (((n + 1 : ℕ) : ℂ) * ((z - a)⁻¹) ^ n * (-1 / (z - a) ^ 2)) z :=
      h1.pow (n + 1)
    have h3 := h2.const_mul ((-1 : ℂ) ^ n * (n.factorial : ℂ))
    rw [h3.deriv]
    push_cast [Nat.factorial_succ]
    simp only [inv_pow]
    field_simp [hsub_ne]
    ring

private theorem iteratedDeriv_inv_sub_at_zero {a : ℂ} (ha : a ≠ 0) (n : ℕ) :
    iteratedDeriv n (fun w : ℂ => (w - a)⁻¹) 0 / (n.factorial : ℂ) = -((a ^ (n + 1))⁻¹) := by
  rw [iteratedDeriv_inv_sub a n 0 ha.symm, zero_sub]
  have hfac : (n.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  have hneg : ((-a)⁻¹) ^ (n + 1) = (-1 : ℂ) ^ (n + 1) * (a ^ (n + 1))⁻¹ := by
    rw [inv_neg, neg_eq_neg_one_mul, mul_pow, inv_pow]
  have hpow : (-1 : ℂ) ^ n * (-1 : ℂ) ^ (n + 1) = -1 := by
    rw [← pow_add]
    have heven : n + (n + 1) = 2 * n + 1 := by omega
    rw [heven, pow_succ, pow_mul]
    norm_num
  rw [hneg]
  calc ((-1 : ℂ) ^ n * (n.factorial : ℂ) * ((-1 : ℂ) ^ (n + 1) * (a ^ (n + 1))⁻¹)) / (n.factorial : ℂ)
      = ((-1 : ℂ) ^ n * (-1 : ℂ) ^ (n + 1)) * (a ^ (n + 1))⁻¹ := by
          field_simp [hfac, ha]
    _ = -((a ^ (n + 1))⁻¹) := by rw [hpow]; ring

private theorem differentiable_list_prod (L : List ℂ) :
    Differentiable ℂ (fun w : ℂ => (L.map (fun a => w - a)).prod) := by
  induction L with
  | nil =>
    simp [differentiable_const]
  | cons a L ih =>
    have h1 : Differentiable ℂ (fun w : ℂ => w - a) :=
      differentiable_id.sub (differentiable_const a)
    intro w
    simp only [List.map_cons, List.prod_cons]
    exact (h1 w).mul (ih w)

private theorem list_prod_ne_zero : ∀ L : List ℂ, (∀ x ∈ L, x ≠ 0) → L.prod ≠ 0
  | [], _ => by simp
  | x :: xs, h => by
    rw [List.prod_cons]
    exact mul_ne_zero (h x (List.mem_cons_self ..))
      (list_prod_ne_zero xs (fun y hy => h y (List.mem_cons_of_mem x hy)))

private theorem logDeriv_prod_mul {R : ℝ} (hR1 : R < 1) :
    ∀ (L : List ℂ) (H : ℂ → ℂ),
      (∀ a ∈ L, ‖a‖ = R) →
      DifferentiableOn ℂ H (Metric.ball (0 : ℂ) 1) →
      (∀ z ∈ Metric.ball (0 : ℂ) R, H z ≠ 0) →
      ∀ z ∈ Metric.ball (0 : ℂ) R,
        deriv (fun w => (L.map (fun a => w - a)).prod * H w) z /
          ((L.map (fun a => z - a)).prod * H z) =
        deriv H z / H z + (L.map (fun a => (z - a)⁻¹)).sum := by
  intro L
  induction L with
  | nil =>
    intro H _ _ _ z _
    simp
  | cons a L ih =>
    intro H hnorm hH_diff hH_ne z hz
    have hznorm : ‖z‖ < R := by simpa [Metric.mem_ball, dist_zero_right] using hz
    have ha_norm : ‖a‖ = R := hnorm a (List.mem_cons_self ..)
    have hza : z - a ≠ 0 := by
      intro h0
      have : z = a := sub_eq_zero.mp h0
      rw [this, ha_norm] at hznorm
      exact lt_irrefl R hznorm
    set f : ℂ → ℂ := fun w => (L.map (fun b => w - b)).prod * H w
    have hf_ne : f z ≠ 0 := by
      refine mul_ne_zero ?_ (hH_ne z hz)
      refine list_prod_ne_zero _ fun x hx => ?_
      rw [List.mem_map] at hx
      obtain ⟨b, hbL, rfl⟩ := hx
      intro h0
      have hzb : z = b := sub_eq_zero.mp h0
      have hb_norm : ‖b‖ = R := hnorm b (List.mem_cons_of_mem a hbL)
      rw [hzb, hb_norm] at hznorm
      exact lt_irrefl R hznorm
    have hz_ball1 : z ∈ Metric.ball (0 : ℂ) 1 := by
      simpa [Metric.mem_ball, dist_zero_right] using lt_trans hznorm hR1
    have hH_at : DifferentiableAt ℂ H z :=
      hH_diff.differentiableAt (Metric.isOpen_ball.mem_nhds hz_ball1)
    have hf_at : DifferentiableAt ℂ f z :=
      (differentiable_list_prod L z).mul hH_at
    have hlin_at : HasDerivAt (fun w : ℂ => w - a) 1 z := (hasDerivAt_id z).sub_const a
    have hprod_deriv : HasDerivAt (fun w : ℂ => (w - a) * f w) (1 * f z + (z - a) * deriv f z) z :=
      hlin_at.mul hf_at.hasDerivAt
    have hfun_eq : (fun w : ℂ => ((a :: L).map (fun b => w - b)).prod * H w) =
        fun w : ℂ => (w - a) * f w := by
      ext w
      simp [f, mul_assoc]
    have hden_eq : ((a :: L).map (fun b => z - b)).prod * H z = (z - a) * f z := by
      simp [f, mul_assoc]
    rw [hfun_eq, hden_eq, hprod_deriv.deriv]
    have hsplit : (1 * f z + (z - a) * deriv f z) / ((z - a) * f z) =
        (z - a)⁻¹ + deriv f z / f z := by
      field_simp [hza, hf_ne]
    rw [hsplit]
    have hih := ih H (fun b hb => hnorm b (List.mem_cons_of_mem a hb)) hH_diff hH_ne z hz
    rw [List.map_cons, List.sum_cons]
    dsimp only [f] at hih ⊢
    rw [hih]
    ring

private theorem analyticAt_sum_inv_sub {R : ℝ} (hR0 : 0 < R) :
    ∀ L : List ℂ, (∀ a ∈ L, ‖a‖ = R) →
      AnalyticAt ℂ (fun w : ℂ => (L.map (fun a => (w - a)⁻¹)).sum) 0 := by
  intro L
  induction L with
  | nil =>
    intro _
    simpa using (analyticAt_const (v := (0 : ℂ)))
  | cons b L' ih =>
    intro hnorm
    have hb_norm : ‖b‖ = R := hnorm b (List.mem_cons_self ..)
    have hb_ne : b ≠ 0 := by
      intro h0; rw [h0, norm_zero] at hb_norm; linarith
    have hb_an : AnalyticAt ℂ (fun w : ℂ => (w - b)⁻¹) 0 :=
      (analyticAt_id.sub analyticAt_const).inv (by simpa using neg_ne_zero.mpr hb_ne)
    have hrest := ih (fun c hc => hnorm c (List.mem_cons_of_mem b hc))
    simpa only [List.map_cons, List.sum_cons] using hb_an.fun_add hrest

private theorem iteratedDeriv_sum_inv_sub {R : ℝ} (hR0 : 0 < R) (n : ℕ) :
    ∀ L : List ℂ, (∀ a ∈ L, ‖a‖ = R) →
      iteratedDeriv n (fun w : ℂ => (L.map (fun a => (w - a)⁻¹)).sum) 0 / (n.factorial : ℂ) =
        -(L.map (fun a => (a ^ (n + 1))⁻¹)).sum := by
  intro L
  induction L with
  | nil =>
    intro _
    simp
  | cons a L ih =>
    intro hnorm
    have ha_norm : ‖a‖ = R := hnorm a (List.mem_cons_self ..)
    have ha_ne : a ≠ 0 := by
      intro h0
      rw [h0, norm_zero] at ha_norm
      linarith
    have hL_norm : ∀ b ∈ L, ‖b‖ = R := fun b hb => hnorm b (List.mem_cons_of_mem a hb)
    have hf1_an : AnalyticAt ℂ (fun w : ℂ => (w - a)⁻¹) 0 := by
      have hsub_ne : (0 : ℂ) - a ≠ 0 := by simpa using neg_ne_zero.mpr ha_ne
      exact (analyticAt_id.sub analyticAt_const).inv hsub_ne
    have hf2_an : AnalyticAt ℂ (fun w : ℂ => (L.map (fun b => (w - b)⁻¹)).sum) 0 :=
      analyticAt_sum_inv_sub hR0 L hL_norm
    have hfun : (fun w : ℂ => ((a :: L).map (fun b => (w - b)⁻¹)).sum) =
        (fun w : ℂ => (w - a)⁻¹) + (fun w : ℂ => (L.map (fun b => (w - b)⁻¹)).sum) := by
      ext w; simp
    rw [hfun, iteratedDeriv_add hf1_an.contDiffAt hf2_an.contDiffAt, add_div,
      iteratedDeriv_inv_sub_at_zero ha_ne n, ih hL_norm, List.map_cons, List.sum_cons]
    ring

private theorem exists_larger_zero_free_radius {H : ℂ → ℂ} {R : ℝ}
    (hR1 : R < 1)
    (hH_diff : DifferentiableOn ℂ H (Metric.ball (0 : ℂ) 1))
    (hH_ne : ∀ z ∈ Metric.closedBall (0 : ℂ) R, H z ≠ 0) :
    ∃ R₁ : ℝ, R < R₁ ∧ R₁ < 1 ∧ DifferentiableOn ℂ (fun w => deriv H w / H w) (Metric.closedBall (0 : ℂ) R₁) := by
  set R_top : ℝ := (R + 1) / 2
  have hR_lt_top : R < R_top := by dsimp only [R_top]; linarith
  have htop_lt_1 : R_top < 1 := by dsimp only [R_top]; linarith
  set K : Set ℂ := Metric.closedBall (0 : ℂ) R_top
  set Z : Set ℂ := {w ∈ K | H w = 0}
  have hK_sub : K ⊆ Metric.ball (0 : ℂ) 1 := Metric.closedBall_subset_ball htop_lt_1
  have hH_cont : ContinuousOn H K := (hH_diff.mono hK_sub).continuousOn
  have hZ_closed : IsClosed Z :=
    hH_cont.preimage_isClosed_of_isClosed Metric.isClosed_closedBall isClosed_singleton
  have hZ_comp : IsCompact Z := (isCompact_closedBall (0 : ℂ) R_top).of_isClosed_subset hZ_closed (fun _ h => h.1)
  have hex_open : ∃ R_open : ℝ, R < R_open ∧ R_open ≤ R_top ∧ ∀ z ∈ Metric.ball (0 : ℂ) R_open, H z ≠ 0 := by
    by_cases hne : Z.Nonempty
    · obtain ⟨z₀, hz₀Z, hz₀Min⟩ := hZ_comp.exists_isMinOn hne continuous_norm.continuousOn
      have hz₀_gt : R < ‖z₀‖ := by
        by_contra hle
        push Not at hle
        exact hH_ne z₀ (by simpa [Metric.mem_closedBall, dist_zero_right] using hle) hz₀Z.2
      have hz₀_le : ‖z₀‖ ≤ R_top := by
        simpa [K, Metric.mem_closedBall, dist_zero_right] using hz₀Z.1
      refine ⟨‖z₀‖, hz₀_gt, hz₀_le, fun z hz hHz => ?_⟩
      have hznorm : ‖z‖ < ‖z₀‖ := by simpa [Metric.mem_ball, dist_zero_right] using hz
      have hzZ : z ∈ Z := ⟨by simpa [K, Metric.mem_closedBall, dist_zero_right] using le_trans hznorm.le hz₀_le, hHz⟩
      have hmin : ‖z₀‖ ≤ ‖z‖ := hz₀Min hzZ
      linarith
    · rw [Set.not_nonempty_iff_eq_empty] at hne
      refine ⟨R_top, hR_lt_top, le_rfl, fun z hz hHz => ?_⟩
      have hzK : z ∈ K := Metric.ball_subset_closedBall hz
      have hzZ : z ∈ Z := ⟨hzK, hHz⟩
      rw [hne] at hzZ
      exact hzZ
  obtain ⟨R_open, hR_lt_open, hopen_le_top, hH_open⟩ := hex_open
  set R₁ : ℝ := (R + R_open) / 2
  have hR_lt_R₁ : R < R₁ := by dsimp only [R₁]; linarith
  have hR₁_lt_open : R₁ < R_open := by dsimp only [R₁]; linarith
  have hR₁_lt_1 : R₁ < 1 := by linarith
  have hopen_sub : Metric.ball (0 : ℂ) R_open ⊆ Metric.ball (0 : ℂ) 1 :=
    Metric.ball_subset_ball (by linarith)
  have hH_diff_open : DifferentiableOn ℂ H (Metric.ball (0 : ℂ) R_open) :=
    hH_diff.mono hopen_sub
  have hlog_open : DifferentiableOn ℂ (fun w => deriv H w / H w) (Metric.ball (0 : ℂ) R_open) :=
    (hH_diff_open.deriv Metric.isOpen_ball).div hH_diff_open hH_open
  exact ⟨R₁, hR_lt_R₁, hR₁_lt_1, hlog_open.mono (Metric.closedBall_subset_ball hR₁_lt_open)⟩

private theorem dirichlet_simultaneous_cos (θs : List ℝ) (N₀ : ℕ) (hN₀ : 1 ≤ N₀) :
    ∃ m : ℕ, N₀ ≤ m ∧ ∀ θ ∈ θs, (1 / 2 : ℝ) ≤ Real.cos ((m : ℝ) * θ) := by
  set k : ℕ := θs.length
  set Q : ℕ := 6 ^ k
  let α : Fin k → ℝ := fun i => θs[i.val] / (2 * Real.pi)
  let box : Fin (Q + 1) → (Fin k → Fin 6) := fun r i =>
    let f : ℝ := Int.fract ((r.val : ℝ) * (N₀ : ℝ) * α i)
    have hf0 : 0 ≤ 6 * f := by have := Int.fract_nonneg ((r.val : ℝ) * (N₀ : ℝ) * α i); linarith
    have hf6 : 6 * f < 6 := by have := Int.fract_lt_one ((r.val : ℝ) * (N₀ : ℝ) * α i); linarith
    have hfl0 : (0 : ℤ) ≤ ⌊6 * f⌋ := Int.floor_nonneg.mpr hf0
    have hfl6 : ⌊6 * f⌋ < 6 := Int.floor_lt.mpr (by exact_mod_cast hf6)
    ⟨Int.toNat ⌊6 * f⌋, by omega⟩
  have hcard : Fintype.card (Fin k → Fin 6) < Fintype.card (Fin (Q + 1)) := by
    simp [Q]
  obtain ⟨r₁, r₂, hne, heq⟩ := Fintype.exists_ne_map_eq_of_card_lt box hcard
  have hpair : ∃ a b : Fin (Q + 1), a.val < b.val ∧ box a = box b := by
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
    · exact ⟨r₁, r₂, hlt, heq⟩
    · exact ⟨r₂, r₁, hgt, heq.symm⟩
  obtain ⟨a, b, hab, hbox_eq⟩ := hpair
  set m : ℕ := (b.val - a.val) * N₀
  have hm_ge : N₀ ≤ m := by
    have h1 : 1 ≤ b.val - a.val := by omega
    calc N₀ = 1 * N₀ := (one_mul N₀).symm
      _ ≤ (b.val - a.val) * N₀ := Nat.mul_le_mul_right N₀ h1
  refine ⟨m, hm_ge, fun θ hθ => ?_⟩
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hθ
  let iFin : Fin k := ⟨i, hi⟩
  have hbi : (box a iFin).val = (box b iFin).val := congrArg (fun g => (g iFin).val) hbox_eq
  set xa : ℝ := (a.val : ℝ) * (N₀ : ℝ) * α iFin
  set xb : ℝ := (b.val : ℝ) * (N₀ : ℝ) * α iFin
  set fa : ℝ := Int.fract xa
  set fb : ℝ := Int.fract xb
  have hfa0 : 0 ≤ 6 * fa := by have := Int.fract_nonneg xa; linarith
  have hfb0 : 0 ≤ 6 * fb := by have := Int.fract_nonneg xb; linarith
  have hfloor_eq : ⌊6 * fa⌋ = ⌊6 * fb⌋ := by
    have h1 : (Int.toNat ⌊6 * fa⌋ : ℤ) = ⌊6 * fa⌋ := Int.toNat_of_nonneg (Int.floor_nonneg.mpr hfa0)
    have h2 : (Int.toNat ⌊6 * fb⌋ : ℤ) = ⌊6 * fb⌋ := Int.toNat_of_nonneg (Int.floor_nonneg.mpr hfb0)
    have h3 : Int.toNat ⌊6 * fa⌋ = Int.toNat ⌊6 * fb⌋ := hbi
    omega
  have hfa_lo : (⌊6 * fa⌋ : ℝ) ≤ 6 * fa := Int.floor_le (6 * fa)
  have hfa_hi : 6 * fa < (⌊6 * fa⌋ : ℝ) + 1 := Int.lt_floor_add_one (6 * fa)
  have hfb_lo : (⌊6 * fa⌋ : ℝ) ≤ 6 * fb := by rw [hfloor_eq]; exact Int.floor_le (6 * fb)
  have hfb_hi : 6 * fb < (⌊6 * fa⌋ : ℝ) + 1 := by rw [hfloor_eq]; exact Int.lt_floor_add_one (6 * fb)
  have hdiff_abs : |fb - fa| ≤ 1 / 6 := by
    rw [abs_le]
    constructor <;> linarith
  set p : ℤ := ⌊xb⌋ - ⌊xa⌋
  have hm_cast : (m : ℝ) = ((b.val : ℝ) - (a.val : ℝ)) * (N₀ : ℝ) := by
    dsimp only [m]
    rw [Nat.cast_mul, Nat.cast_sub (le_of_lt hab)]
  have hxb_sub_xa : xb - xa = (p : ℝ) + (fb - fa) := by
    dsimp only [p, fa, fb]
    rw [Int.cast_sub, Int.fract, Int.fract]
    ring
  have hang : (m : ℝ) * θs[i] = (fb - fa) * (2 * Real.pi) + (p : ℝ) * (2 * Real.pi) := by
    have h1 : (m : ℝ) * θs[i] = (xb - xa) * (2 * Real.pi) := by
      dsimp only [xb, xa, α, iFin]
      rw [hm_cast]
      have hpi : (2 * Real.pi : ℝ) ≠ 0 := by positivity
      field_simp [hpi]
    rw [h1, hxb_sub_xa]
    ring
  rw [hang, Real.cos_add_int_mul_two_pi]
  have harg_le : |(fb - fa) * (2 * Real.pi)| ≤ Real.pi / 3 := by
    rw [abs_mul, abs_of_pos Real.two_pi_pos]
    have hpi : 0 < Real.pi := Real.pi_pos
    nlinarith
  have hcos_ge : Real.cos (Real.pi / 3) ≤ Real.cos ((fb - fa) * (2 * Real.pi)) := by
    rw [← Real.cos_abs ((fb - fa) * (2 * Real.pi))]
    exact Real.strictAntiOn_cos.antitoneOn
      ⟨abs_nonneg _, le_trans harg_le (by linarith [Real.pi_pos])⟩
      ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
      harg_le
  rw [Real.cos_pi_div_three] at hcos_ge
  exact hcos_ge

theorem main_proof :
    OMA.R_mo_365621_R1_H3_R1_H2_R1_H3_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H3_R1.H1 := by
  intro G hG_diff hG0 hpos w₀ hw₀ hGw₀
  obtain ⟨R, hR0, hR1, hG_ball, z_min, hz_norm, hGz_min⟩ :=
    exists_min_norm_zero hG_diff hG0 hw₀ hGw₀
  set N_tot := ∑ w ∈ (finite_zeros_closedBall hG_diff hG0 hR1).toFinset, analyticOrderNatAt G w
  obtain ⟨L, H, hL_norm, hH_diff, hG_fac, hH_ne_cb⟩ :=
    factor_zeros_aux R hR1 N_tot G hG_diff hG0 hG_ball le_rfl
  have hL_nonempty : 1 ≤ L.length := by
    by_contra hlen
    have hnil : L = [] := List.eq_nil_of_length_eq_zero (by omega)
    have hz_cb : z_min ∈ Metric.closedBall (0 : ℂ) R := by
      simpa [Metric.mem_closedBall, dist_zero_right] using hz_norm.le
    have h1 := hG_fac z_min
    rw [hnil, List.map_nil, List.prod_nil, one_mul, hGz_min] at h1
    exact hH_ne_cb z_min hz_cb h1.symm
  obtain ⟨R₁, hR_lt_R₁, hR₁_lt_1, hHlog_diff⟩ :=
    exists_larger_zero_free_radius hR1 hH_diff hH_ne_cb
  have hR₁_pos : 0 < R₁ := lt_trans hR0 hR_lt_R₁
  obtain ⟨M₀, hM₀⟩ := (isCompact_sphere (0 : ℂ) R₁).exists_bound_of_continuousOn
    (hHlog_diff.continuousOn.mono Metric.sphere_subset_closedBall)
  set M : ℝ := max M₀ 0
  have hM_nn : 0 ≤ M := le_max_right M₀ 0
  have hH_bound : ∀ z ∈ Metric.sphere (0 : ℂ) R₁, ‖deriv H z / H z‖ ≤ M := fun z hz =>
    le_trans (hM₀ z hz) (le_max_left M₀ 0)
  have hcoeff_eq : ∀ n : ℕ,
      iteratedDeriv n (fun w => deriv G w / G w) 0 / (n.factorial : ℂ) =
        iteratedDeriv n (fun w => deriv H w / H w) 0 / (n.factorial : ℂ) -
          (L.map (fun a => (a ^ (n + 1))⁻¹)).sum := by
    intro n
    have hev : (fun w => deriv G w / G w) =ᶠ[𝓝 (0 : ℂ)]
        (fun w => deriv H w / H w + (L.map (fun a => (w - a)⁻¹)).sum) := by
      filter_upwards [Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hR0)] with z hz
      have hG_eq : G = fun w => (L.map (fun a => w - a)).prod * H w := funext hG_fac
      rw [hG_eq]
      exact logDeriv_prod_mul hR1 L H hL_norm hH_diff
        (fun w hw => hH_ne_cb w (Metric.ball_subset_closedBall hw)) z hz
    rw [hev.iteratedDeriv_eq n]
    have h1_an : AnalyticAt ℂ (fun w => deriv H w / H w) 0 :=
      hHlog_diff.analyticAt (Metric.closedBall_mem_nhds (0 : ℂ) hR₁_pos)
    have h2_an : AnalyticAt ℂ (fun w => (L.map (fun a => (w - a)⁻¹)).sum) 0 :=
      analyticAt_sum_inv_sub hR0 L hL_norm
    have hadd_fn : (fun w => deriv H w / H w + (L.map (fun a => (w - a)⁻¹)).sum) =
        (fun w => deriv H w / H w) + (fun w => (L.map (fun a => (w - a)⁻¹)).sum) := rfl
    rw [hadd_fn, iteratedDeriv_add h1_an.contDiffAt h2_an.contDiffAt, add_div,
      iteratedDeriv_sum_inv_sub hR0 n L hL_norm, sub_eq_add_neg]
  have hratio_lt : R / R₁ < 1 := (div_lt_one hR₁_pos).mpr hR_lt_R₁
  have hratio_nn : 0 ≤ R / R₁ := by positivity
  have htend : Tendsto (fun n : ℕ => M * R * (R / R₁) ^ n) Filter.atTop (𝓝 0) := by
    have h0 := tendsto_pow_atTop_nhds_zero_of_lt_one hratio_nn hratio_lt
    simpa using h0.const_mul (M * R)
  obtain ⟨K₀, hK₀⟩ := (Metric.tendsto_atTop.mp htend) (1 / 4 : ℝ) (by norm_num)
  set N₀ : ℕ := K₀ + 1
  obtain ⟨m, hm_ge, hm_cos⟩ := dirichlet_simultaneous_cos (L.map Complex.arg) N₀ (by omega)
  set n : ℕ := m - 1
  have hn_succ : n + 1 = m := by omega
  have hn_ge : K₀ ≤ n := by omega
  have hMR_lt : M * R * (R / R₁) ^ n < 1 / 4 := by
    have hd := hK₀ n hn_ge
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at hd
    exact hd
  have hre_term : ∀ a ∈ L, (1 / 2 : ℝ) * (R ^ (n + 1))⁻¹ ≤ ((a ^ (n + 1))⁻¹).re := by
    intro a ha
    have ha_norm : ‖a‖ = R := hL_norm a ha
    have ha_polar : a = (R : ℂ) * Complex.exp ((a.arg : ℂ) * Complex.I) := by
      have := Complex.norm_mul_exp_arg_mul_I a
      rw [ha_norm] at this
      exact this.symm
    have hpow_inv : (a ^ (n + 1))⁻¹ =
        (((R ^ (n + 1))⁻¹ : ℝ) : ℂ) * Complex.exp (-((((n + 1 : ℕ) : ℝ) * a.arg : ℝ) : ℂ) * Complex.I) := by
      conv_lhs => rw [ha_polar]
      rw [mul_pow, ← Complex.exp_nat_mul, mul_inv, ← Complex.exp_neg]
      have h1 : ((R : ℂ) ^ (n + 1))⁻¹ = (((R ^ (n + 1))⁻¹ : ℝ) : ℂ) := by push_cast; rfl
      rw [h1]
      congr 2
      push_cast
      ring
    rw [hpow_inv, Complex.re_ofReal_mul]
    have hexp_re : (Complex.exp (-((((n + 1 : ℕ) : ℝ) * a.arg : ℝ) : ℂ) * Complex.I)).re =
        Real.cos (((n + 1 : ℕ) : ℝ) * a.arg) := by
      have harg : -((((n + 1 : ℕ) : ℝ) * a.arg : ℝ) : ℂ) * Complex.I =
          ((-(((n + 1 : ℕ) : ℝ) * a.arg) : ℝ) : ℂ) * Complex.I := by push_cast; ring
      rw [harg, Complex.exp_ofReal_mul_I_re, Real.cos_neg]
    rw [hexp_re, hn_succ]
    have hcos : (1 / 2 : ℝ) ≤ Real.cos ((m : ℝ) * a.arg) :=
      hm_cos a.arg (List.mem_map.mpr ⟨a, ha, rfl⟩)
    nlinarith [inv_pos.mpr (pow_pos hR0 m)]
  have hsum_re_ge : (1 / 2 : ℝ) * (R ^ (n + 1))⁻¹ ≤ ((L.map (fun a => (a ^ (n + 1))⁻¹)).sum).re := by
    have hre_sum : ∀ l : List ℂ, (l.sum).re = (l.map Complex.re).sum := by
      intro l
      induction l with
      | nil => simp
      | cons x xs ih => simp [ih]
    rw [hre_sum, List.map_map]
    have hlen_ge : ∀ l : List ℂ,
        (∀ a ∈ l, (1 / 2 : ℝ) * (R ^ (n + 1))⁻¹ ≤ ((a ^ (n + 1))⁻¹).re) →
        (l.length : ℝ) * ((1 / 2 : ℝ) * (R ^ (n + 1))⁻¹) ≤
          (l.map (Complex.re ∘ fun a => (a ^ (n + 1))⁻¹)).sum := by
      intro l
      induction l with
      | nil => intro _; simp
      | cons x xs ih =>
        intro hx
        rw [List.length_cons, List.map_cons, List.sum_cons, Nat.cast_add, Nat.cast_one]
        have h1 := hx x (List.mem_cons_self ..)
        have h2 := ih (fun y hy => hx y (List.mem_cons_of_mem x hy))
        dsimp [Function.comp]
        linarith
    have h1 := hlen_ge L hre_term
    have hL_r : (1 : ℝ) ≤ (L.length : ℝ) := by exact_mod_cast hL_nonempty
    have hpos_term : 0 ≤ (1 / 2 : ℝ) * (R ^ (n + 1))⁻¹ := by positivity
    nlinarith
  have hH_re_le : (iteratedDeriv n (fun w => deriv H w / H w) 0 / (n.factorial : ℂ)).re <
      (1 / 4 : ℝ) * (R ^ (n + 1))⁻¹ := by
    have hc := cauchy_taylor_coeff_le hR₁_pos hHlog_diff hH_bound n
    have hre_le_norm : (iteratedDeriv n (fun w => deriv H w / H w) 0 / (n.factorial : ℂ)).re ≤
        ‖iteratedDeriv n (fun w => deriv H w / H w) 0 / (n.factorial : ℂ)‖ :=
      Complex.re_le_norm _
    have heq_rhs : M / R₁ ^ n = (M * R * (R / R₁) ^ n) * (R ^ (n + 1))⁻¹ := by
      rw [div_pow, pow_succ]
      field_simp [hR0.ne', hR₁_pos.ne']
    have hlt : (M * R * (R / R₁) ^ n) * (R ^ (n + 1))⁻¹ < (1 / 4 : ℝ) * (R ^ (n + 1))⁻¹ :=
      mul_lt_mul_of_pos_right hMR_lt (inv_pos.mpr (pow_pos hR0 (n + 1)))
    linarith
  have hfinal_lt : (iteratedDeriv n (fun w => deriv G w / G w) 0 / (n.factorial : ℂ)).re < 0 := by
    rw [hcoeff_eq n, Complex.sub_re]
    have hinv_pos : 0 < (R ^ (n + 1))⁻¹ := inv_pos.mpr (pow_pos hR0 (n + 1))
    linarith
  linarith [hpos n]

end OMA.P_mo_365621_R1_H3_R1_H2_R1_H3_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H3_R1_H1

theorem OMA.solution :
    OMA.R_mo_365621_R1_H3_R1_H2_R1_H3_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H3_R1.H1 :=
  OMA.P_mo_365621_R1_H3_R1_H2_R1_H3_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H3_R1_H1.main_proof

import OMAStatements.S_mo_404911
import Mathlib

namespace OMA_Helpers

open ComplexConjugate OMA.S_mo_404911

lemma den_ne {z : ℂ} (hz : ‖z‖ < 1) : 1 - z * conj z ≠ 0 := by
  intro h
  rw [Complex.mul_conj, Complex.normSq_eq_norm_sq] at h
  have h2 : (1 : ℝ) - ‖z‖ ^ 2 = 0 := by exact_mod_cast h
  nlinarith [norm_nonneg z]

lemma param_leaf {z : ℂ} (hz : ‖z‖ < 1) (a : ℂ) : leafParam (leafMap (z, a)) = a := by
  have h := den_ne hz
  simp only [leafParam, leafMap, map_add, map_mul, Complex.conj_conj]
  rw [div_eq_iff h]
  ring

lemma leaf_param {z : ℂ} (hz : ‖z‖ < 1) (w : ℂ) :
    leafParam (z, w) + z * conj (leafParam (z, w)) = w := by
  have h := den_ne hz
  have h' : 1 - conj z * z ≠ 0 := by rwa [mul_comm (conj z) z]
  simp only [leafParam, map_div₀, map_sub, map_mul, map_one, Complex.conj_conj]
  rw [mul_comm (conj z) z]
  field_simp
  ring

/-- real derivative of the leaf map in the parameter -/
noncomputable def L (z : ℂ) : ℂ →L[ℝ] ℂ :=
  ContinuousLinearMap.id ℝ ℂ + z • (Complex.conjCLE : ℂ →L[ℝ] ℂ)

lemma L_apply (z v : ℂ) : L z v = v + z * conj v := by
  simp [L]

lemma hasL (z a : ℂ) : HasFDerivAt (fun b : ℂ => b + z * conj b) (L z) a := by
  have h := (L z).hasFDerivAt (x := a)
  have e : (fun b : ℂ => b + z * conj b) = L z := by
    funext b; rw [L_apply]
  rw [e]; exact h

lemma smooth_conj : ContDiff ℝ (⊤ : ℕ∞) (fun z : ℂ => conj z) :=
  Complex.conjCLE.contDiff

lemma comp_deriv {f : ℂ × ℂ → ℂ} {z a : ℂ} (hf : DifferentiableAt ℂ f (z, a + z * conj a)) :
    HasFDerivAt (fun b : ℂ => f (z, b + z * conj b))
      (((fderiv ℂ f (z, a + z * conj a)).restrictScalars ℝ).comp
        ((0 : ℂ →L[ℝ] ℂ).prod (L z))) a := by
  have h1 : HasFDerivAt (fun b : ℂ => (z, b + z * conj b))
      ((0 : ℂ →L[ℝ] ℂ).prod (L z)) a := (hasFDerivAt_const z a).prodMk (hasL z a)
  exact (hf.hasFDerivAt.restrictScalars ℝ).comp a h1

lemma lin (T : ℂ × ℂ →L[ℂ] ℂ) (x y : ℂ) : T (x, y) = x * T (1, 0) + y * T (0, 1) := by
  have : ((x, y) : ℂ × ℂ) = x • ((1, 0) : ℂ × ℂ) + y • ((0, 1) : ℂ × ℂ) := by simp
  rw [this, map_add, map_smul, map_smul]; simp

lemma const_leaf {U : Set (ℂ × ℂ)} (hD : U ⊆ D) {f : ℂ × ℂ → ℂ}
    (hf : ∀ p ∈ U, DifferentiableAt ℂ f p)
    (h0 : ∀ p ∈ U, fderiv ℂ f p (1, conj (leafParam p)) = 0) {z0 a : ℂ} {δ : ℝ}
    (hU : ∀ z ∈ Metric.ball z0 δ, leafMap (z, a) ∈ U) {z1 : ℂ} (h1 : z1 ∈ Metric.ball z0 δ)
    (hδ : 0 < δ) : f (leafMap (z0, a)) = f (leafMap (z1, a)) := by
  have key : ∀ z ∈ Metric.ball z0 δ, HasDerivAt (fun z => f (leafMap (z, a))) 0 z := by
    intro z hz
    have hu := hU z hz
    have hz1 : ‖z‖ < 1 := hD hu
    have h2 : HasDerivAt (fun z : ℂ => leafMap (z, a)) (1, conj a) z := by
      have h3 : HasDerivAt (fun z : ℂ => a + z * conj a) (conj a) z := by
        simpa using ((hasDerivAt_id z).mul_const (conj a)).const_add a
      exact (hasDerivAt_id z).prodMk h3
    have h4 := (hf _ hu).hasFDerivAt.comp_hasDerivAt z h2
    have h5 := h0 _ hu
    rw [param_leaf hz1] at h5
    rw [h5] at h4
    exact h4
  refine Metric.isOpen_ball.is_const_of_deriv_eq_zero (convex_ball z0 δ).isPreconnected
    (fun z hz => (key z hz).differentiableAt.differentiableWithinAt)
    (fun z hz => (key z hz).deriv) (Metric.mem_ball_self hδ) h1

lemma part4 (U : Set (ℂ × ℂ)) (hU : IsOpen U) (hD : U ⊆ D) (f : ℂ × ℂ → ℂ)
    (hf : DifferentiableOn ℂ f U)
    (h0 : ∀ p ∈ U, fderiv ℂ f p (1, conj (leafParam p)) = 0) :
    ∀ p ∈ U, fderiv ℂ f p = 0 := by
  rintro ⟨z0, w0⟩ hp
  have hf' : ∀ p ∈ U, DifferentiableAt ℂ f p := fun p hp => hf.differentiableAt (hU.mem_nhds hp)
  have hz0 : ‖z0‖ < 1 := hD hp
  obtain ⟨a0, ha0⟩ : ∃ a0, a0 = leafParam (z0, w0) := ⟨_, rfl⟩
  have hw : a0 + z0 * conj a0 = w0 := by rw [ha0]; exact leaf_param hz0 w0
  have hcont : Continuous leafMap := by
    unfold leafMap
    exact continuous_fst.prodMk
      (continuous_snd.add (continuous_fst.mul (Complex.continuous_conj.comp continuous_snd)))
  have hmem : ((z0, a0) : ℂ × ℂ) ∈ leafMap ⁻¹' U := by
    change (z0, a0 + z0 * conj a0) ∈ U
    rw [hw]; exact hp
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.1 (hU.preimage hcont) _ hmem
  have hin : ∀ z ∈ Metric.ball z0 δ, ∀ a ∈ Metric.ball a0 δ, leafMap (z, a) ∈ U := by
    intro z hz a ha
    apply hball
    rw [← ball_prod_same]
    exact ⟨hz, ha⟩
  obtain ⟨z1, hz1, hne⟩ : ∃ z1 ∈ Metric.ball z0 δ, z1 ≠ z0 := by
    refine ⟨z0 + ((δ / 2 : ℝ) : ℂ), ?_, ?_⟩
    · rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, Complex.norm_real,
        Real.norm_of_nonneg (by positivity)]
      linarith
    · intro h
      have : ((δ / 2 : ℝ) : ℂ) = 0 := by simpa using h
      have := Complex.ofReal_eq_zero.1 this
      linarith
  have ha0m := Metric.mem_ball_self (x := a0) hδ
  have ev : (fun b : ℂ => f (z0, b + z0 * conj b)) =ᶠ[nhds a0]
      (fun b : ℂ => f (z1, b + z1 * conj b)) := by
    filter_upwards [Metric.ball_mem_nhds a0 hδ] with a ha
    exact const_leaf hD hf' h0 (fun z hz => hin z hz a ha) hz1 hδ
  have d0 := comp_deriv (hf' _ (hin z0 (Metric.mem_ball_self hδ) a0 ha0m))
  have d1 := comp_deriv (hf' _ (hin z1 hz1 a0 ha0m))
  have e := d0.unique (d1.congr_of_eventuallyEq ev)
  have e1 := DFunLike.congr_fun e 1
  have e2 := DFunLike.congr_fun e Complex.I
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
    ContinuousLinearMap.coe_restrictScalars', ContinuousLinearMap.zero_apply, L_apply,
    map_one, Complex.conj_I] at e1 e2
  rw [lin, lin (fderiv ℂ f (z1, _))] at e1 e2
  rw [hw] at e1 e2
  have h00 := h0 _ hp
  rw [lin] at h00
  generalize fderiv ℂ f (z1, a0 + z1 * conj a0) = T1 at e1 e2
  have hA : fderiv ℂ f (z0, w0) (0, 1) = 0 := by
    have e3 : (1 - z0) * fderiv ℂ f (z0, w0) (0, 1) = (1 - z1) * T1 (0, 1) := by
      apply mul_left_cancel₀ Complex.I_ne_zero
      linear_combination e2
    have e4 : (z1 - z0) * fderiv ℂ f (z0, w0) (0, 1) = 0 := by
      linear_combination ((z1 - 1) / 2) * e1 + ((z1 + 1) / 2) * e3
    exact (mul_eq_zero.1 e4).resolve_left (sub_ne_zero.2 hne)
  rw [hA] at h00
  ext
  · simpa using h00
  · simpa using hA

lemma not_diff (z1 : ℂ) (hz : z1 ≠ 0) (a : ℂ) :
    ¬ DifferentiableAt ℂ (fun b : ℂ => b + z1 * conj b) a := by
  intro h
  have e := (h.hasFDerivAt.restrictScalars ℝ).unique (hasL z1 a)
  have e1 := DFunLike.congr_fun e 1
  have e2 := DFunLike.congr_fun e Complex.I
  simp only [ContinuousLinearMap.coe_restrictScalars', L_apply, map_one, Complex.conj_I] at e1 e2
  generalize fderiv ℂ (fun b : ℂ => b + z1 * conj b) a = T at e1 e2
  have e3 : T Complex.I = Complex.I * T 1 := by
    rw [← smul_eq_mul, ← map_smul]; simp
  rw [e3, e1] at e2
  apply hz
  apply mul_left_cancel₀ Complex.I_ne_zero
  linear_combination e2 / 2

end OMA_Helpers

open OMA_Helpers OMA.S_mo_404911 ComplexConjugate in
theorem OMA.solution : type_of% @OMA.S_mo_404911.main := by
  have hinv : Set.InvOn chartInv leafMap D D := by
    constructor
    · rintro ⟨z, a⟩ hz
      exact Prod.ext rfl (param_leaf hz a)
    · rintro ⟨z, w⟩ hz
      exact Prod.ext rfl (leaf_param hz w)
  refine ⟨⟨hinv.bijOn (fun p hp => hp) (fun p hp => hp), hinv, ?_, ?_⟩, ?_, ?_, part4⟩
  · exact contDiff_fst.prodMk
      (contDiff_snd.add (contDiff_fst.mul (smooth_conj.comp contDiff_snd)))
  · refine contDiff_fst.contDiffOn.prodMk ?_
    have hn : ContDiff ℝ (⊤ : ℕ∞) (fun p : ℂ × ℂ => p.2 - p.1 * conj p.2) :=
      contDiff_snd.sub (contDiff_fst.mul (smooth_conj.comp contDiff_snd))
    have hd : ContDiff ℝ (⊤ : ℕ∞) (fun p : ℂ × ℂ => 1 - p.1 * conj p.1) :=
      contDiff_const.sub (contDiff_fst.mul (smooth_conj.comp contDiff_fst))
    have := hn.contDiffOn.mul (hd.contDiffOn.inv (s := D) (fun p hp => den_ne hp))
    exact this.congr (fun p _ => div_eq_mul_inv _ _)
  · intro a
    exact (differentiable_id.mul_const (conj a)).const_add a
  · intro z1
    exact ⟨contDiff_id.add (contDiff_const.mul smooth_conj), fun hz a => not_diff z1 hz a⟩

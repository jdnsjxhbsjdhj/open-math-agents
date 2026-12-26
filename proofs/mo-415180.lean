import OMAStatements.S_mo_415180
import Mathlib

namespace OMA_Helpers
open MeasureTheory OMA.S_mo_415180 Filter Topology

variable {d : ℕ} {ι : Type} [Fintype ι]

lemma scale_int (F : Sp d → ℝ) {r : ℝ} (hr : 0 < r) :
    ∫ x, F (r • x) = r ^ (-(d : ℝ)) * ∫ x, F x := by
  rw [Measure.integral_comp_smul, finrank_euclideanSpace_fin, abs_of_pos (by positivity),
    smul_eq_mul, Real.rpow_neg hr.le, Real.rpow_natCast]

lemma fd_dil {f : Sp d → ℝ} (hf : ContDiff ℝ (⊤ : ℕ∞) f) (c r : ℝ) (x : Sp d) :
    fderiv ℝ (fun x => c * f (r • x)) x = (c * r) • fderiv ℝ f (r • x) := by
  have h1 : DifferentiableAt ℝ (fun x => f (r • x)) x :=
    ((hf.differentiable (by simp)).comp (differentiable_id.const_smul r)) x
  rw [fderiv_const_mul h1, fderiv_comp_smul, smul_smul]

lemma kin_dil {φ : ι → Sp d → ℝ} (hφ : IsTest φ) (s : ℝ) {r : ℝ} (hr : 0 < r) :
    kin (dil (fun _ => s) r φ) = r ^ (2 * s + 2 - d) * kin φ := by
  unfold kin dil
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  have h : ∀ x, ‖fderiv ℝ (fun x => r ^ s * φ i (r • x)) x‖ ^ 2
      = (r ^ s * r) ^ 2 * (fun y => ‖fderiv ℝ (φ i) y‖ ^ 2) (r • x) := by
    intro x
    rw [fd_dil (hφ i).1, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
  simp_rw [h]
  rw [integral_const_mul, scale_int (fun y => ‖fderiv ℝ (φ i) y‖ ^ 2) hr, ← mul_assoc]
  congr 1
  rw [show 2 * s + 2 - (d : ℝ) = s + s + 1 + 1 + -(d : ℝ) by ring, Real.rpow_add hr,
    Real.rpow_add hr, Real.rpow_add hr, Real.rpow_add hr, Real.rpow_one]
  ring

lemma kin₁_dil (G : ι → ι → Fin d → ℝ) {φ : ι → Sp d → ℝ} (hφ : IsTest φ) (s : ℝ) {r : ℝ}
    (hr : 0 < r) :
    kin₁ G (dil (fun _ => s) r φ) = r ^ (2 * s + 1 - d) * kin₁ G φ := by
  unfold kin₁ dil
  have h : ∀ x, (∑ i, ∑ j, ∑ μ, G i j μ * (r ^ s * φ i (r • x) *
      fderiv ℝ (fun x => r ^ s * φ j (r • x)) x (EuclideanSpace.single μ 1)))
      = (r ^ s * r ^ s * r) * (fun y => ∑ i, ∑ j, ∑ μ, G i j μ * (φ i y *
      fderiv ℝ (φ j) y (EuclideanSpace.single μ 1))) (r • x) := by
    intro x
    simp only [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
      Finset.sum_congr rfl fun μ _ => ?_
    rw [fd_dil (hφ j).1, ContinuousLinearMap.smul_apply, smul_eq_mul]
    ring
  simp_rw [h]
  rw [integral_const_mul, scale_int (fun y => ∑ i, ∑ j, ∑ μ, G i j μ * (φ i y *
      fderiv ℝ (φ j) y (EuclideanSpace.single μ 1))) hr, ← mul_assoc]
  congr 1
  rw [show 2 * s + 1 - (d : ℝ) = s + s + 1 + -(d : ℝ) by ring, Real.rpow_add hr,
    Real.rpow_add hr, Real.rpow_add hr, Real.rpow_one]

lemma exp_zero {a c : ℝ} (hc : c ≠ 0) (h : (2 : ℝ) ^ a * c = c) : a = 0 := by
  have h1 : (2 : ℝ) ^ a = 1 := mul_right_cancel₀ hc (by rw [h, one_mul])
  have h2 := congrArg Real.log h1
  rw [Real.log_rpow two_pos, Real.log_one] at h2
  exact (mul_eq_zero.1 h2).resolve_right (Real.log_pos one_lt_two).ne'

lemma exists_bump (d : ℕ) (hd : 1 ≤ d) : ∃ f : Sp d → ℝ, ContDiff ℝ (⊤ : ℕ∞) f ∧
    HasCompactSupport f ∧ (∀ x, 0 ≤ f x) ∧ f 0 = 1 ∧ ∃ y, f y = 0 := by
  let χ : ContDiffBump (0 : Sp d) := ⟨1, 2, one_pos, one_lt_two⟩
  refine ⟨χ, χ.contDiff, χ.hasCompactSupport, fun x => χ.nonneg, ?_,
    EuclideanSpace.single ⟨0, hd⟩ 3, ?_⟩
  · exact χ.one_of_mem_closedBall (by simp [χ])
  · apply χ.zero_of_le_dist
    simp [χ]
    norm_num

lemma kin_ne (d : ℕ) (hd : 1 ≤ d) : ∃ φ : Unit → Sp d → ℝ, IsTest φ ∧ kin φ ≠ 0 := by
  obtain ⟨f, h1, h2, h3, h4, y, h5⟩ := exists_bump d hd
  refine ⟨fun _ => f, fun _ => ⟨h1, h2⟩, ?_⟩
  have hc : Continuous (fderiv ℝ f) := h1.continuous_fderiv (by simp)
  have hne : ∃ x, fderiv ℝ f x ≠ 0 := by
    by_contra hcon
    push Not at hcon
    have := is_const_of_fderiv_eq_zero (h1.differentiable (by simp)) hcon 0 y
    rw [h4, h5] at this
    exact one_ne_zero this
  obtain ⟨x, hx⟩ := hne
  have : 0 < ∫ x, ‖fderiv ℝ f x‖ ^ 2 := by
    refine Continuous.integral_pos_of_hasCompactSupport_nonneg_nonzero (x := x)
      (by fun_prop) ?_ (fun x => by positivity) (by simpa using hx)
    exact (h2.fderiv (𝕜 := ℝ)).comp_left (g := fun v => ‖v‖ ^ 2) (by simp)
  simpa [kin] using this.ne'

lemma integrable_mono {φ : ι → Sp d → ℝ} (hφ : IsTest φ) {m : ι →₀ ℕ} (hm : m ≠ 0) :
    Integrable (fun x => ∏ i, φ i x ^ m i) := by
  obtain ⟨j, hj⟩ := Finsupp.ne_iff.1 hm
  have hj : m j ≠ 0 := by simpa using hj
  apply Continuous.integrable_of_hasCompactSupport
  · exact continuous_finset_prod _ fun i _ => ((hφ i).1.continuous).pow _
  · refine (hφ j).2.mono fun x hx => ?_
    rw [Function.mem_support] at hx ⊢
    intro h0
    exact hx (Finset.prod_eq_zero (Finset.mem_univ j) (by rw [h0, zero_pow hj]))

lemma dil_test {φ : ι → Sp d → ℝ} (hφ : IsTest φ) (w : ι → ℝ) {r : ℝ} (hr : 0 < r) :
    IsTest (dil w r φ) := by
  intro i
  refine ⟨contDiff_const.mul ((hφ i).1.comp (contDiff_const_smul r)), ?_⟩
  exact ((hφ i).2.comp_smul hr.ne').mul_left

lemma pot_dil {φ : ι → Sp d → ℝ} (hφ : IsTest φ) (w : ι → ℝ) (P : MvPolynomial ι ℝ)
    (hP : P.coeff 0 = 0) {r : ℝ} (hr : 0 < r) :
    pot P (dil w r φ) = ∑ m ∈ P.support, P.coeff m *
      (r ^ (wt w m - d) * ∫ x, ∏ i, φ i x ^ m i) := by
  unfold pot
  simp_rw [MvPolynomial.eval_eq']
  rw [integral_finset_sum]
  · refine Finset.sum_congr rfl fun m _ => ?_
    rw [integral_const_mul]
    congr 1
    have h : ∀ x, ∏ i, dil w r φ i x ^ m i
        = r ^ wt w m * (fun y => ∏ i, φ i y ^ m i) (r • x) := by
      intro x
      simp only [dil, mul_pow, Finset.prod_mul_distrib, wt]
      rw [Real.rpow_sum_of_pos hr]
      congr 1
      refine Finset.prod_congr rfl fun i _ => ?_
      rw [mul_comm, Real.rpow_mul hr.le, Real.rpow_natCast]
    simp_rw [h]
    rw [integral_const_mul, scale_int (fun y => ∏ i, φ i y ^ m i) hr, ← mul_assoc,
      ← Real.rpow_add hr, sub_eq_add_neg]
  · intro m hm
    refine (integrable_mono (dil_test hφ w hr) ?_).const_mul _
    rintro rfl
    exact (MvPolynomial.mem_support_iff.1 hm) hP

lemma key (s : Finset (ι →₀ ℕ)) (c e : (ι →₀ ℕ) → ℝ) (hc : ∀ m ∈ s, c m ≠ 0)
    (h : ∀ t : ι → ℝ, ∃ B : ℝ, ∀ r : ℝ, 1 ≤ r →
      |∑ m ∈ s, c m * (r ^ e m * ∏ i, t i ^ m i)| ≤ B) : ∀ m ∈ s, e m ≤ 0 := by
  classical
  by_contra hcon
  push Not at hcon
  obtain ⟨m1, hm1, he1⟩ := hcon
  obtain ⟨m0, hm0, hmax⟩ := s.exists_max_image e ⟨m1, hm1⟩
  have he0 : 0 < e m0 := he1.trans_le (hmax m1 hm1)
  let Q : MvPolynomial ι ℝ :=
    ∑ m ∈ s, MvPolynomial.monomial m (if e m = e m0 then c m else 0)
  have hQ : Q = 0 := by
    apply MvPolynomial.funext
    intro t
    obtain ⟨B, hB⟩ := h t
    have h1 : Tendsto (fun r : ℝ => r ^ (-e m0) * ∑ m ∈ s, c m * (r ^ e m * ∏ i, t i ^ m i))
        atTop (𝓝 0) := by
      have h0 : Tendsto (fun r : ℝ => r ^ (-e m0) * B) atTop (𝓝 0) := by
        simpa using (tendsto_rpow_neg_atTop he0).mul_const B
      refine squeeze_zero_norm' ?_ h0
      filter_upwards [eventually_ge_atTop 1] with r hr
      have hp : 0 ≤ r ^ (-e m0) := Real.rpow_nonneg (by linarith) _
      rw [norm_mul, Real.norm_of_nonneg hp]
      exact mul_le_mul_of_nonneg_left (hB r hr) hp
    have h2 : Tendsto (fun r : ℝ => r ^ (-e m0) * ∑ m ∈ s, c m * (r ^ e m * ∏ i, t i ^ m i))
        atTop (𝓝 (∑ m ∈ s, (if e m = e m0 then c m else 0) * ∏ i, t i ^ m i)) := by
      have h3 : Tendsto (fun r : ℝ => ∑ m ∈ s, r ^ (e m - e m0) * (c m * ∏ i, t i ^ m i))
          atTop (𝓝 (∑ m ∈ s, (if e m = e m0 then c m else 0) * ∏ i, t i ^ m i)) := by
        refine tendsto_finset_sum _ fun m hm => ?_
        by_cases hem : e m = e m0
        · simp [hem]
        · have hlt : 0 < e m0 - e m := sub_pos.2 (lt_of_le_of_ne (hmax m hm) hem)
          have := (tendsto_rpow_neg_atTop hlt).mul_const (c m * ∏ i, t i ^ m i)
          simpa [hem] using this
      refine h3.congr' ?_
      filter_upwards [eventually_ge_atTop 1] with r hr
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun m _ => ?_
      rw [sub_eq_add_neg, Real.rpow_add (by linarith)]
      ring
    have h4 := tendsto_nhds_unique h2 h1
    simp only [Q, map_sum, map_zero, MvPolynomial.eval_monomial]
    refine Eq.trans (Finset.sum_congr rfl fun m _ => ?_) h4
    rw [Finsupp.prod_fintype _ _ (by simp)]
  have h5 := congrArg (MvPolynomial.coeff m0) hQ
  simp only [Q, MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial, MvPolynomial.coeff_zero] at h5
  rw [Finset.sum_eq_single m0 (fun b _ hb => by simp [hb]) (fun hh => absurd hm0 hh)] at h5
  exact hc m0 hm0 (by simpa using h5)

lemma test_family (hd : 1 ≤ d) (w : ι → ℝ) (P : MvPolynomial ι ℝ) (hP : P.coeff 0 = 0) :
    ∃ c : (ι →₀ ℕ) → ℝ, (∀ m ∈ P.support, c m ≠ 0) ∧ ∀ t : ι → ℝ, ∃ φ : ι → Sp d → ℝ,
      IsTest φ ∧ ∀ r : ℝ, 0 < r → pot P (dil w r φ) =
        ∑ m ∈ P.support, c m * (r ^ (wt w m - d) * ∏ i, t i ^ m i) := by
  obtain ⟨f, h1, h2, h3, h4, -⟩ := exists_bump d hd
  refine ⟨fun m => P.coeff m * ∫ x, f x ^ (∑ i, m i), fun m hm => ?_, fun t => ?_⟩
  · refine mul_ne_zero (MvPolynomial.mem_support_iff.1 hm) (ne_of_gt ?_)
    have hm0 : ∑ i, m i ≠ 0 := by
      intro h0
      have : m = 0 := by
        ext i
        exact (Finset.sum_eq_zero_iff.1 h0) i (Finset.mem_univ i)
      exact (MvPolynomial.mem_support_iff.1 hm) (this ▸ hP)
    refine Continuous.integral_pos_of_hasCompactSupport_nonneg_nonzero (x := 0)
      (h1.continuous.pow _) ?_ (fun x => pow_nonneg (h3 x) _) (by simp [h4])
    exact h2.comp_left (g := fun v => v ^ (∑ i, m i)) (by simp [hm0])
  · have hT : IsTest (fun i x => t i * f x : ι → Sp d → ℝ) :=
      fun i => ⟨contDiff_const.mul h1, h2.mul_left⟩
    refine ⟨_, hT, fun r hr => ?_⟩
    rw [pot_dil hT w P hP hr]
    refine Finset.sum_congr rfl fun m _ => ?_
    simp_rw [mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]
    rw [integral_const_mul]
    ring

lemma uv_iff (hd : 1 ≤ d) (w : ι → ℝ) (P : MvPolynomial ι ℝ) (hP : P.coeff 0 = 0) :
    UVBounded d w (pot P) ↔ ∀ m ∈ P.support, wt w m ≤ d := by
  constructor
  · intro h m hm
    obtain ⟨c, hc, hT⟩ := test_family hd w P hP
    refine sub_nonpos.1 (key P.support c (fun m => wt w m - d) hc (fun t => ?_) m hm)
    obtain ⟨φ, hφ, he⟩ := hT t
    obtain ⟨B, hB⟩ := h φ hφ
    exact ⟨B, fun r hr => by rw [← he r (by linarith)]; exact hB r hr⟩
  · intro h φ hφ
    refine ⟨∑ m ∈ P.support, |P.coeff m * ∫ x, ∏ i, φ i x ^ m i|, fun r hr => ?_⟩
    have hr0 : 0 < r := by linarith
    rw [pot_dil hφ w P hP hr0]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun m hm => ?_)
    rw [mul_left_comm, abs_mul, abs_of_pos (Real.rpow_pos_of_pos hr0 _)]
    exact mul_le_of_le_one_left (abs_nonneg _)
      (Real.rpow_le_one_of_one_le_of_nonpos hr (sub_nonpos.2 (h m hm)))

lemma inv_iff (hd : 1 ≤ d) (w : ι → ℝ) (P : MvPolynomial ι ℝ) (hP : P.coeff 0 = 0) :
    ScaleInv d w (pot P) ↔ ∀ m ∈ P.support, wt w m = d := by
  constructor
  · intro h m hm
    apply le_antisymm
    · refine (uv_iff hd w P hP).1 (fun φ hφ => ⟨|pot P φ|, fun r hr => ?_⟩) m hm
      rw [h φ hφ r (by linarith)]
    · obtain ⟨c, hc, hT⟩ := test_family hd w P hP
      have := key P.support c (fun m => -(wt w m - d)) hc (fun t => ?_) m hm
      · linarith
      obtain ⟨φ, hφ, he⟩ := hT t
      refine ⟨|pot P φ|, fun r hr => ?_⟩
      have hr0 : 0 < r := by linarith
      have h1 := he r⁻¹ (inv_pos.2 hr0)
      rw [h φ hφ _ (inv_pos.2 hr0)] at h1
      rw [h1]
      simp only [Real.inv_rpow hr0.le, Real.rpow_neg hr0.le, le_refl]
  · intro h φ hφ r hr
    have h1 := pot_dil hφ w P hP hr
    have h2 := pot_dil hφ w P hP one_pos
    have h3 : dil w 1 φ = φ := by
      funext i x
      simp [dil]
    rw [h3] at h2
    rw [h1, h2]
    refine Finset.sum_congr rfl fun m hm => ?_
    simp [h m hm]

lemma fin_wt (w : ι → ℝ) (hw : ∀ i, 0 < w i) : {m : ι →₀ ℕ | wt w m ≤ d}.Finite := by
  classical
  refine (Set.finite_Iic (Finsupp.equivFunOnFinite.symm fun i => ⌊(d : ℝ) / w i⌋₊)).subset ?_
  intro m hm i
  have hm : ∑ i, (m i : ℝ) * w i ≤ d := hm
  have h1 : (m i : ℝ) * w i ≤ ∑ i, (m i : ℝ) * w i :=
    Finset.single_le_sum (f := fun i => (m i : ℝ) * w i)
      (fun j _ => mul_nonneg (Nat.cast_nonneg _) (hw j).le) (Finset.mem_univ i)
  exact Nat.le_floor ((le_div_iff₀ (hw i)).2 (h1.trans hm))

lemma scalar (hd : 1 ≤ d) (P : MvPolynomial ι ℝ) (hP : P.coeff 0 = 0) :
    UVBounded d (fun _ : ι => ((d : ℝ) - 2) / 2) (fun φ => 1 / 2 * kin φ + pot P φ) ↔
        (P.totalDegree : ℝ) * ((d : ℝ) - 2) ≤ 2 * d := by
  have hk : ∀ φ : ι → Sp d → ℝ, IsTest φ → ∀ r : ℝ, 1 ≤ r →
      kin (dil (fun _ : ι => ((d : ℝ) - 2) / 2) r φ) = kin φ := by
    intro φ hφ r hr
    rw [kin_dil hφ _ (by linarith), show 2 * (((d : ℝ) - 2) / 2) + 2 - d = 0 by ring]
    simp
  have h1 : UVBounded d (fun _ : ι => ((d : ℝ) - 2) / 2) (fun φ => 1 / 2 * kin φ + pot P φ) ↔
      UVBounded d (fun _ : ι => ((d : ℝ) - 2) / 2) (pot P) := by
    constructor
    · intro h φ hφ
      obtain ⟨B, hB⟩ := h φ hφ
      refine ⟨B + |1 / 2 * kin φ|, fun r hr => ?_⟩
      have := hB r hr
      simp only [hk φ hφ r hr] at this
      have h2 := abs_sub (1 / 2 * kin φ + pot P (dil (fun _ : ι => ((d : ℝ) - 2) / 2) r φ))
        (1 / 2 * kin φ)
      rw [add_sub_cancel_left] at h2
      linarith
    · intro h φ hφ
      obtain ⟨B, hB⟩ := h φ hφ
      refine ⟨|1 / 2 * kin φ| + B, fun r hr => ?_⟩
      simp only [hk φ hφ r hr]
      exact (abs_add_le _ _).trans (by linarith [hB r hr])
  rw [h1, uv_iff hd _ P hP]
  have hw : ∀ m : ι →₀ ℕ, wt (fun _ : ι => ((d : ℝ) - 2) / 2) m
      = ((m.sum fun _ e => e : ℕ) : ℝ) * (((d : ℝ) - 2) / 2) := by
    intro m
    rw [Finsupp.sum_fintype _ _ (by simp)]
    simp [wt, Finset.sum_mul]
  simp_rw [hw]
  have hd' : (1 : ℝ) ≤ d := by exact_mod_cast hd
  constructor
  · intro h
    by_cases h0 : P = 0
    · subst h0
      simp
    · obtain ⟨m, hm, he⟩ := P.support.exists_mem_eq_sup (MvPolynomial.support_nonempty.2 h0)
        (fun m => m.sum fun _ e => e)
      have := h m hm
      rw [← he] at this
      change (P.totalDegree : ℝ) * _ ≤ _ at this
      linarith
  · intro h m hm
    have hle : ((m.sum fun _ e => e : ℕ) : ℝ) ≤ P.totalDegree := by
      exact_mod_cast MvPolynomial.le_totalDegree hm
    have hn : (0 : ℝ) ≤ ((m.sum fun _ e => e : ℕ) : ℝ) := Nat.cast_nonneg _
    rcases le_total (d : ℝ) 2 with h2 | h2
    · have := mul_nonneg hn (sub_nonneg.2 h2)
      linarith
    · have := mul_le_mul_of_nonneg_right hle (sub_nonneg.2 h2)
      linarith

end OMA_Helpers

open OMA_Helpers OMA.S_mo_415180 in
theorem OMA.solution : type_of% @OMA.S_mo_415180.main := by
  intro d hd
  refine ⟨fun s => ⟨fun h => ?_, fun h φ hφ r hr => ?_⟩, fun ι _ G hG s =>
    ⟨fun h => ?_, fun h φ hφ r hr => ?_⟩, fun ι _ w P hP => ⟨uv_iff hd w P hP, inv_iff hd w P hP⟩,
    fun ι _ w hw => fin_wt w hw, fun ι _ P hP => scalar hd P hP, fun α β _ _ P hP => ?_⟩
  · obtain ⟨φ, hφ, h0⟩ := kin_ne d hd
    have h1 := h φ hφ 2 two_pos
    rw [kin_dil hφ s two_pos] at h1
    linarith [exp_zero h0 h1]
  · rw [kin_dil hφ s hr, h, show 2 * (((d : ℝ) - 2) / 2) + 2 - d = 0 by ring]
    simp
  · obtain ⟨φ, hφ, h0⟩ := hG
    have h1 := h φ hφ 2 two_pos
    rw [kin₁_dil G hφ s two_pos] at h1
    linarith [exp_zero h0 h1]
  · rw [kin₁_dil G hφ s hr, h, show 2 * (((d : ℝ) - 1) / 2) + 1 - d = 0 by ring]
    simp
  · rw [uv_iff hd _ P hP]
    refine forall₂_congr fun m _ => ?_
    simp only [wt, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, ← Finset.sum_mul,
      Nat.cast_sum]
    constructor <;> intro h <;> linarith

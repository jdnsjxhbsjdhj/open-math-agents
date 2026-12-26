import OMAStatements.S_mo_235568
import Mathlib

namespace Aux235568
open Complex
open OMA.S_mo_235568


/-- real-linear map w ↦ A w + B conj w -/
noncomputable def W (A B : ℂ) : ℂ →L[ℝ] ℂ := A • (ContinuousLinearMap.id ℝ ℂ) + B • (conjCLE : ℂ →L[ℝ] ℂ)

theorem W_apply (A B w : ℂ) : W A B w = A * w + B * (starRingEnd ℂ) w := by simp [W]

theorem W_ext {A B A' B' : ℂ} (h1 : A = A') (h2 : B = B') : W A B = W A' B' := by rw [h1, h2]

theorem dz_of {f : ℂ → ℂ} {A B z : ℂ} (h : HasFDerivAt f (W A B) z) : dz f z = A := by
  rw [dz, h.fderiv, W_apply, W_apply, conj_I, map_one]
  linear_combination (-(A - B) / 2) * I_mul_I

theorem dzbar_of {f : ℂ → ℂ} {A B z : ℂ} (h : HasFDerivAt f (W A B) z) : dzbar f z = B := by
  rw [dzbar, h.fderiv, W_apply, W_apply, conj_I, map_one]
  linear_combination ((A - B) / 2) * I_mul_I

theorem of_hol {f : ℂ → ℂ} {f' z : ℂ} (h : HasDerivAt f f' z) : HasFDerivAt f (W f' 0) z := by
  refine (h.hasFDerivAt.restrictScalars ℝ).congr_fderiv ?_
  ext1 w
  rw [W_apply]
  simp [mul_comm]

theorem hW_log (p z : ℂ) (h : z ≠ p) :
    HasFDerivAt (fun w : ℂ => ((Real.log (‖w - p‖ ^ 2) : ℝ) : ℂ)) (W (1 / (z - p)) (1 / (starRingEnd ℂ) (z - p))) z := by
  have h0 : z - p ≠ 0 := sub_ne_zero.2 h
  have h1 : HasFDerivAt (fun w : ℂ => w - p) (ContinuousLinearMap.id ℝ ℂ) z := (hasFDerivAt_id z).sub_const p
  have h2 := (h1.norm_sq).log (pow_ne_zero 2 (norm_ne_zero_iff.2 h0))
  have h3 := (ofRealCLM.hasFDerivAt (x := Real.log (‖z - p‖ ^ 2))).comp z h2
  refine HasFDerivAt.congr_fderiv h3 ?_
  ext1 w
  rw [W_apply]
  have hn : ((‖z - p‖ ^ 2 : ℝ) : ℂ) = (z - p) * (starRingEnd ℂ) (z - p) := by rw [mul_conj, normSq_eq_norm_sq]
  have h4 : (2 : ℂ) * ((inner ℝ (z - p) w : ℝ) : ℂ) = w * (starRingEnd ℂ) (z - p) + (starRingEnd ℂ) w * (z - p) := by
    rw [Complex.inner]
    have := add_conj ((starRingEnd ℂ) (z - p) * w)
    rw [map_mul, conj_conj] at this
    rw [mul_comm w, mul_comm ((starRingEnd ℂ) w), this]
    push_cast
    ring
  have h5 : (starRingEnd ℂ) (z - p) ≠ 0 := (map_ne_zero _).2 h0
  have h6 : (ofRealCLM.comp ((‖z - p‖ ^ 2)⁻¹ • (2 • (innerSL ℝ (z - p)).comp (ContinuousLinearMap.id ℝ ℂ)))) w =
      ((‖z - p‖ ^ 2 : ℝ) : ℂ)⁻¹ * (2 * ((inner ℝ (z - p) w : ℝ) : ℂ)) := by
    change (((‖z - p‖ ^ 2)⁻¹ * (2 • (inner ℝ (z - p) w : ℝ)) : ℝ) : ℂ) = _
    rw [nsmul_eq_mul]
    push_cast
    rfl
  refine Eq.trans h6 ?_
  rw [hn, h4]
  field_simp

theorem W_sum {ι : Type*} (s : Finset ι) (A B : ι → ℂ) : ∑ i ∈ s, W (A i) (B i) = W (∑ i ∈ s, A i) (∑ i ∈ s, B i) := by
  ext1 w
  rw [ContinuousLinearMap.sum_apply, W_apply, Finset.sum_mul, Finset.sum_mul, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => W_apply _ _ _

theorem hW_sum {n : ℕ} (p : Fin n → ℂ) (a : Fin n → ℂ) (z : ℂ) (hz : z ∈ U p) :
    HasFDerivAt (fun w : ℂ => ∑ i, a i * ((Real.log (‖w - p i‖ ^ 2) : ℝ) : ℂ))
      (W (∑ i, a i / (z - p i)) (∑ i, a i / (starRingEnd ℂ) (z - p i))) z := by
  rw [← W_sum]
  refine HasFDerivAt.fun_sum fun i _ => ?_
  refine ((hW_log (p i) z (hz i)).const_mul (a i)).congr_fderiv ?_
  ext1 w
  change a i * W _ _ w = _
  rw [W_apply, W_apply]
  ring

theorem φ_eq {n : ℕ} (p : Fin n → ℂ) (α : Fin n → ℝ) (z : ℂ) : ((φ p α z : ℝ) : ℂ) = ∑ i, (α i : ℂ) * ((Real.log (‖z - p i‖ ^ 2) : ℝ) : ℂ) := by
  rw [φ]; push_cast; rfl

theorem hW_φ {n : ℕ} (p : Fin n → ℂ) (α : Fin n → ℝ) (z : ℂ) (hz : z ∈ U p) :
    HasFDerivAt (fun w : ℂ => ((φ p α w : ℝ) : ℂ)) (W (∑ i, (α i : ℂ) / (z - p i)) (∑ i, (α i : ℂ) / (starRingEnd ℂ) (z - p i))) z := by
  simp only [φ_eq]
  exact hW_sum p (fun i => (α i : ℂ)) z hz

theorem hol_g {n : ℕ} (p : Fin n → ℂ) (b : Fin n → ℂ) (z : ℂ) (hz : z ∈ U p) : ∃ d, HasDerivAt (g p b) d z := by
  refine ⟨_, HasDerivAt.fun_sum fun i _ => ((hasDerivAt_const z (b i)).div ((hasDerivAt_id z).sub_const (p i)) (sub_ne_zero.2 (hz i)))⟩

theorem U_open {n : ℕ} (p : Fin n → ℂ) : IsOpen (U p) := by
  have : U p = ⋂ i, {p i}ᶜ := by ext z; simp [U]
  rw [this]
  exact isOpen_iInter_of_finite fun i => isOpen_compl_singleton

theorem smooth_log (p z : ℂ) (h : z ≠ p) : ContDiffAt ℝ ⊤ (fun w : ℂ => Real.log (‖w - p‖ ^ 2)) z := by
  refine ContDiffAt.log ?_ (pow_ne_zero 2 (norm_ne_zero_iff.2 (sub_ne_zero.2 h)))
  exact ContDiffAt.norm_sq ℝ (contDiffAt_id.sub contDiffAt_const)

theorem part1a {n : ℕ} (p : Fin n → ℂ) (α : Fin n → ℝ) (b : Fin n → ℂ) : IsHarmonic (U p) (φ p α) (g p b) := by
  intro z hz
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact ContDiffAt.sum fun i _ => contDiffAt_const.mul (smooth_log _ _ (hz i))
  · refine ContDiffAt.sum fun i _ => ?_
    simp only [div_eq_mul_inv]
    exact contDiffAt_const.mul (ContDiffAt.inv (contDiffAt_id.sub contDiffAt_const) (sub_ne_zero.2 (hz i)))
  · obtain ⟨d, hd⟩ := hol_g p b z hz
    exact dzbar_of (of_hol hd)
  · have h1 : (dz fun w => ((φ p α w : ℝ) : ℂ)) =ᶠ[nhds z] g p (fun i => (α i : ℂ)) := by
      filter_upwards [(U_open p).mem_nhds hz] with w hw
      exact dz_of (hW_φ p α w hw)
    obtain ⟨d, hd⟩ := hol_g p (fun i => (α i : ℂ)) z hz
    rw [dzbar, h1.fderiv_eq]
    exact dzbar_of (of_hol hd)

/-- the frame -/
noncomputable def vv {n : ℕ} (p : Fin n → ℂ) (b : Fin n → ℂ) (l : ℂ) (z : ℂ) : ℂ :=
  exp (∑ i, (-l * (starRingEnd ℂ) (b i)) * ((Real.log (‖z - p i‖ ^ 2) : ℝ) : ℂ))

theorem hW_v {n : ℕ} (p : Fin n → ℂ) (b : Fin n → ℂ) (l z : ℂ) (hz : z ∈ U p) :
    HasFDerivAt (vv p b l) (W (vv p b l z * ∑ i, (-l * (starRingEnd ℂ) (b i)) / (z - p i))
      (vv p b l z * ∑ i, (-l * (starRingEnd ℂ) (b i)) / (starRingEnd ℂ) (z - p i))) z := by
  refine (hW_sum p (fun i => -l * (starRingEnd ℂ) (b i)) z hz).cexp.congr_fderiv ?_
  ext1 w
  change vv p b l z * W _ _ w = _
  rw [W_apply, W_apply]
  ring

theorem part1b {n : ℕ} (p : Fin n → ℂ) (α : Fin n → ℝ) (b : Fin n → ℂ) (l : ℂ) :
    IsFrame (U p) (φ p α) (g p b) l (vv p b l) (fun z => ∑ i, res (α i) (b i) l / (z - p i)) := by
  intro z hz
  refine ⟨exp_ne_zero _, ?_, ?_, ?_⟩
  · refine ContDiffAt.cexp (ContDiffAt.sum fun i _ => contDiffAt_const.mul ?_)
    exact ofRealCLM.contDiff.contDiffAt.comp z (smooth_log _ _ (hz i))
  · rw [dzbar_of (hW_v p b l z hz)]
    have : l * (starRingEnd ℂ) (g p b z) = -∑ i, (-l * (starRingEnd ℂ) (b i)) / (starRingEnd ℂ) (z - p i) := by
      rw [g, map_sum, Finset.mul_sum, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [map_div₀]
      ring
    rw [this]
    ring
  · rw [dz_of (hW_v p b l z hz), dz_of (hW_φ p α z hz)]
    have : ∑ i, res (α i) (b i) l / (z - p i) = l * ∑ i, (-l * (starRingEnd ℂ) (b i)) / (z - p i) + l * ∑ i, (α i : ℂ) / (z - p i) + g p b z := by
      rw [g, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [res]
      ring
    simp only [this]
    ring

theorem part1c {n : ℕ} (p : Fin n → ℂ) (α : Fin n → ℝ) (b : Fin n → ℂ) (l z : ℂ) (hz : z ∈ U p) :
    ‖vv p b l z‖ * Real.exp (φ p α z / 2) = ∏ i, ‖z - p i‖ ^ wt (α i) (b i) l := by
  rw [vv, norm_exp, ← Real.exp_add, re_sum, φ, Finset.sum_div, ← Finset.sum_add_distrib, Real.exp_sum]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [Real.rpow_def_of_pos (norm_pos_iff.2 (sub_ne_zero.2 (hz i))), re_mul_ofReal, Real.log_pow, wt]
  congr 1
  rw [neg_mul, neg_re]
  push_cast
  ring

theorem part2 (l : ℂ) : Function.Bijective fun x : ℝ × ℂ => (wt x.1 x.2 l, res x.1 x.2 l) := by
  have key : ∀ (α : ℝ) (b : ℂ), res α b l = b * (1 + (normSq l : ℝ)) + l * (wt α b l : ℝ) := by
    intro α b
    have h1 := add_conj (l * (starRingEnd ℂ) b)
    rw [map_mul, conj_conj] at h1
    rw [res, wt]
    push_cast at h1 ⊢
    rw [← h1, ← mul_conj]
    ring
  have hpos : ((1 : ℂ) + (normSq l : ℝ)) ≠ 0 := by
    have : (0 : ℝ) < 1 + normSq l := by linarith [normSq_nonneg l]
    exact_mod_cast this.ne'
  constructor
  · rintro ⟨α, b⟩ ⟨α', b'⟩ h
    simp only [Prod.mk.injEq] at h
    obtain ⟨h1, h2⟩ := h
    rw [key, key, h1] at h2
    have h3 : b = b' := mul_right_cancel₀ hpos (add_right_cancel h2)
    subst h3
    simp only [wt] at h1
    simp only [Prod.mk.injEq, and_true]
    linarith
  · rintro ⟨w, r⟩
    let b := (r - l * w) / (1 + (normSq l : ℝ))
    have hw : wt (w + 2 * (l * (starRingEnd ℂ) b).re) b l = w := by rw [wt]; ring
    refine ⟨(w + 2 * (l * (starRingEnd ℂ) b).re, b), ?_⟩
    simp only [Prod.mk.injEq]
    refine ⟨hw, ?_⟩
    rw [key, hw, div_mul_cancel₀ _ hpos]
    ring

theorem part3 (l : ℂ) (hl : l ≠ 0) : ¬ Function.Injective fun x : ℝ × ℂ => res x.1 x.2 l := by
  intro h
  obtain ⟨⟨α, b⟩, h1⟩ := (part2 l).2 (1, 0)
  simp only [Prod.mk.injEq] at h1
  have h2 := @h (α, b) (0, 0) (by
    have h3 := h1.2
    simp only [res] at h3 ⊢
    rw [h3]
    simp)
  simp only [Prod.mk.injEq] at h2
  rw [h2.1, h2.2] at h1
  simp [wt] at h1

theorem part4 (P : Polynomial ℂ) :
    (P.natDegree ≤ 2 ∧ ∀ l : ℂ, l ≠ 0 → P.eval l = -l ^ 2 * (starRingEnd ℂ) (P.eval (-1 / (starRingEnd ℂ) l))) ↔
      ∃ (α : ℝ) (b : ℂ), ∀ l, P.eval l = res α b l := by
  constructor
  · rintro ⟨hd, h⟩
    have hP : ∀ l, P.eval l = P.coeff 0 + P.coeff 1 * l + P.coeff 2 * l ^ 2 := by
      intro l
      rw [Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le hd), Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
      ring
    set a := P.coeff 0
    set c := P.coeff 1
    set d := P.coeff 2
    have h1 := h 1 one_ne_zero
    have h2 := h (-1) (by norm_num)
    have h3 := h 2 two_ne_zero
    have c2 : (starRingEnd ℂ) 2 = 2 := map_ofNat _ 2
    simp only [hP, map_add, map_mul, map_pow, map_one, map_neg, map_div₀, conj_conj, c2] at h1 h2 h3
    norm_num at h1 h2 h3
    have e1 : (starRingEnd ℂ) c = c := by linear_combination (h2 - h1) / 2
    have e2 : d = -(starRingEnd ℂ) a := by linear_combination h3 / 3 - (h1 + h2) / 6 + 2 / 3 * e1
    obtain ⟨r, hr⟩ := conj_eq_iff_real.1 e1
    refine ⟨r, a, fun l => ?_⟩
    rw [hP, res, e2, hr]
    ring
  · rintro ⟨α, b, h⟩
    have hP : P = Polynomial.C b + Polynomial.C (α : ℂ) * Polynomial.X + Polynomial.C (-(starRingEnd ℂ) b) * Polynomial.X ^ 2 := by
      refine Polynomial.funext fun l => ?_
      rw [h, res]
      simp
      ring
    constructor
    · rw [hP]
      compute_degree
    · intro l hl
      have hl' : (starRingEnd ℂ) l ≠ 0 := (map_ne_zero _).2 hl
      rw [h, h, res, res]
      simp only [map_add, map_sub, map_mul, map_pow, map_neg, map_div₀, map_one, conj_conj, conj_ofReal]
      field_simp
      ring

section transport
variable {n : ℕ} (p : Fin n → ℂ) (γ : ℝ → ℂ)

/-- logarithmic integral along the curve -/
noncomputable def J (i : Fin n) (t : ℝ) : ℂ := ∫ s in (0 : ℝ)..t, deriv γ s / (γ s - p i)

theorem J_deriv (hγ : ContDiff ℝ 1 γ) (hU : ∀ t, γ t ∈ U p) (i : Fin n) (t : ℝ) : HasDerivAt (J p γ i) (deriv γ t / (γ t - p i)) t := by
  have hc : Continuous fun s => deriv γ s / (γ s - p i) :=
    (hγ.continuous_deriv le_rfl).div (hγ.continuous.sub continuous_const) fun s => sub_ne_zero.2 (hU s i)
  exact intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable _ _) (hc.stronglyMeasurableAtFilter _ _) hc.continuousAt

theorem const_of {F : ℝ → ℂ} (h : ∀ t, HasDerivAt F 0 t) : F 1 = F 0 :=
  is_const_of_deriv_eq_zero (fun t => (h t).differentiableAt) (fun t => (h t).deriv) 1 0

theorem winding (hγ : ContDiff ℝ 1 γ) (hU : ∀ t, γ t ∈ U p) (h01 : γ 0 = γ 1) (i : Fin n) : ∃ w : ℤ, J p γ i 1 = 2 * Real.pi * I * w := by
  have h1 : ∀ t, HasDerivAt (fun t => exp (-J p γ i t) * (γ t - p i)) 0 t := by
    intro t
    have hd : HasDerivAt γ (deriv γ t) t := (hγ.differentiable one_ne_zero t).hasDerivAt
    refine ((J_deriv p γ hγ hU i t).neg.cexp.mul (hd.sub_const (p i))).congr_deriv ?_
    have := sub_ne_zero.2 (hU t i)
    field_simp
    ring
  have h2 := const_of h1
  have h3 : J p γ i 0 = 0 := intervalIntegral.integral_same
  rw [h3, neg_zero, exp_zero, one_mul, h01] at h2
  have h4 : exp (-J p γ i 1) = 1 := mul_right_cancel₀ (sub_ne_zero.2 (hU 1 i)) (h2.trans (one_mul _).symm)
  obtain ⟨m, hm⟩ := exp_eq_one_iff.1 h4
  refine ⟨-m, ?_⟩
  push_cast
  linear_combination -hm

theorem transport (hγ : ContDiff ℝ 1 γ) (hU : ∀ t, γ t ∈ U p) (α : Fin n → ℝ) (b : Fin n → ℂ) (f : ℝ → ℂ)
    (hf : IsParallel (φ p α) (g p b) γ f) :
    f 1 = exp (-∑ i, ((α i + b i) * J p γ i 1 + (starRingEnd ℂ) (b i * J p γ i 1))) * f 0 := by
  let S : ℝ → ℂ := fun t => ∑ i, ((α i + b i) * J p γ i t + (starRingEnd ℂ) (b i * J p γ i t))
  have hS : ∀ t, HasDerivAt S (∑ i, ((α i + b i) * (deriv γ t / (γ t - p i)) + (starRingEnd ℂ) (b i * (deriv γ t / (γ t - p i))))) t := by
    intro t
    refine HasDerivAt.fun_sum fun i _ => ((J_deriv p γ hγ hU i t).const_mul _).add ?_
    exact (conjCLE : ℂ →L[ℝ] ℂ).hasFDerivAt.comp_hasDerivAt t ((J_deriv p γ hγ hU i t).const_mul (b i))
  have h1 : ∀ t, HasDerivAt (fun t => exp (S t) * f t) 0 t := by
    intro t
    refine ((hS t).cexp.mul (hf t)).congr_deriv ?_
    rw [dz_of (hW_φ p α _ (hU t)), g]
    have : ∑ i, ((α i + b i) * (deriv γ t / (γ t - p i)) + (starRingEnd ℂ) (b i * (deriv γ t / (γ t - p i)))) =
        (∑ i, (α i : ℂ) / (γ t - p i) + ∑ i, b i / (γ t - p i)) * deriv γ t + (starRingEnd ℂ) ((∑ i, b i / (γ t - p i)) * deriv γ t) := by
      rw [← Finset.sum_add_distrib, Finset.sum_mul, Finset.sum_mul, map_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      congr 1
      · ring
      · congr 1; ring
    rw [this]
    ring
  have h2 := const_of h1
  have h3 : S 0 = 0 := by simp [S, J]
  simp only [h3, exp_zero, one_mul] at h2
  rw [← h2, ← mul_assoc, ← exp_add]
  change _ = exp (-S 1 + S 1) * _
  rw [neg_add_cancel, exp_zero, one_mul]

theorem part5 (hγ : ContDiff ℝ 1 γ) (hU : ∀ t, γ t ∈ U p) (h01 : γ 0 = γ 1) :
    ∃ w : Fin n → ℤ, (∀ i, ∫ t in (0 : ℝ)..1, deriv γ t / (γ t - p i) = 2 * Real.pi * I * w i) ∧
      ∀ (α : Fin n → ℝ) (b : Fin n → ℂ) (f : ℝ → ℂ), IsParallel (φ p α) (g p b) γ f → f 1 = (∏ i, mon (α i) (b i) ^ w i) * f 0 := by
  choose w hw using winding p γ hγ hU h01
  refine ⟨w, hw, fun α b f hf => ?_⟩
  rw [transport p γ hγ hU α b f hf, ← Finset.sum_neg_distrib, exp_sum]
  congr 1
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [mon, ← exp_int_mul, hw]
  congr 1
  have h1 := sub_conj (b i)
  simp only [map_mul, conj_I, conj_ofReal, map_ofNat, map_intCast]
  push_cast at h1
  linear_combination (-2 * Real.pi * I * w i) * h1 - 4 * Real.pi * w i * (b i).im * I_mul_I
end transport

theorem beta (α : ℝ) (b : ℂ) : wt α b 1 - (res α b 1).re = -2 * b.re := by
  simp [wt, res]

theorem part6 (α α' : ℝ) (b b' : ℂ) : (mon α b = mon α' b' ∧ wt α b 1 - (res α b 1).re = wt α' b' 1 - (res α' b' 1).re) ↔
      (b = b' ∧ ∃ m : ℤ, α' = α + m) := by
  have hpi := Real.pi_ne_zero
  rw [beta, beta, mon, mon, exp_eq_exp_iff_exists_int]
  constructor
  · rintro ⟨⟨m, hm⟩, h2⟩
    have h3 := congrArg re hm
    have h4 := congrArg im hm
    simp at h3 h4
    refine ⟨Complex.ext (by linarith) ?_, m, ?_⟩
    · simpa [hpi] using h3
    · have h5 : (2 * Real.pi) * (α' - α - m) = 0 := by linear_combination h4
      have := (mul_eq_zero.1 h5).resolve_left (by positivity)
      linarith
  · rintro ⟨hb, m, hm⟩
    subst hb hm
    refine ⟨⟨m, ?_⟩, rfl⟩
    push_cast
    ring

theorem part7 (c : ℂ) (β : ℝ) (hc : c ≠ 0) : ∃ (α : ℝ) (b : ℂ), mon α b = c ∧ wt α b 1 - (res α b 1).re = β := by
  have hpi : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  refine ⟨-(log c).im / (2 * Real.pi), ⟨-β / 2, (log c).re / (4 * Real.pi)⟩, ?_, ?_⟩
  · rw [mon]
    conv_rhs => rw [← exp_log hc, ← re_add_im (log c)]
    congr 1
    push_cast
    field_simp
    ring
  · rw [beta]
    ring

theorem part8 (x : ℝ) : mon 0 x = 1 := by simp [mon]

end Aux235568

open Aux235568 in
theorem OMA.solution : type_of% @OMA.S_mo_235568.main := by
  refine ⟨fun n p α b => ⟨part1a p α b, fun l => ⟨vv p b l, part1b p α b l, fun z hz => part1c p α b l z hz⟩⟩, part2, part3, part4, ?_,
    part6, part7, part8⟩
  intro n p γ hγ hU h01
  exact part5 p γ hγ hU h01

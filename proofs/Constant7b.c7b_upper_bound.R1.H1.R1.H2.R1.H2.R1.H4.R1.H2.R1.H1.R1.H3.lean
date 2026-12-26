import OMAReductions.R_Constant7b_c7b_upper_bound_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1
import Mathlib

-- Credit: @bigdegenenergy

namespace OMA.P_Constant7b_c7b_upper_bound_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1_H3

open Real Complex MeasureTheory Filter Topology Metric

private noncomputable def θFn (z : ℂ) : ℂ :=
  Complex.exp (Real.pi * Complex.I * z - Real.pi / 4) *
    jacobiTheta₂ (z + Complex.I / 2) Complex.I

private noncomputable def PFn (z : ℂ) : ℂ :=
  -(1 / 4 : ℂ) * (Real.pi + (deriv (deriv θFn) z * θFn z - deriv θFn z ^ 2) / θFn z ^ 2)

private noncomputable def SFn (t : ℂ) : ℂ :=
  Complex.exp (Real.pi * t ^ 2 / 2) * θFn (1 / 2 + t)

private lemma differentiable_θFn : Differentiable ℂ θFn := by
  intro z
  have h1 : DifferentiableAt ℂ (fun w => Complex.exp (Real.pi * Complex.I * w - Real.pi / 4)) z := by
    fun_prop
  have h2 : DifferentiableAt ℂ (fun w => jacobiTheta₂ (w + Complex.I / 2) Complex.I) z := by
    have hjt := differentiableAt_jacobiTheta₂_fst (z + Complex.I / 2) (by norm_num : 0 < Complex.I.im)
    exact hjt.comp z ((differentiableAt_id).add (differentiableAt_const _))
  exact h1.mul h2

private lemma differentiable_SFn : Differentiable ℂ SFn := by
  intro t
  have h1 : DifferentiableAt ℂ (fun w => Complex.exp (Real.pi * w ^ 2 / 2)) t := by fun_prop
  have h2 : DifferentiableAt ℂ (fun w => θFn (1 / 2 + w)) t :=
    (differentiable_θFn (1 / 2 + t)).comp t ((differentiableAt_const _).add differentiableAt_id)
  exact h1.mul h2

private lemma θFn_add_one (z : ℂ) : θFn (z + 1) = -θFn z := by
  dsimp [θFn]
  have h1 : (z + 1) + Complex.I / 2 = (z + Complex.I / 2) + 1 := by ring
  rw [h1, jacobiTheta₂_add_left]
  have h2 : Real.pi * Complex.I * (z + 1) - Real.pi / 4 =
      Real.pi * Complex.I + (Real.pi * Complex.I * z - Real.pi / 4) := by ring
  rw [h2, Complex.exp_add, Complex.exp_pi_mul_I]
  ring

private lemma θFn_add_I (z : ℂ) :
    θFn (z + Complex.I) = Complex.exp (Real.pi - 2 * Real.pi * Complex.I * z) * θFn z := by
  dsimp [θFn]
  have h1 : (z + Complex.I) + Complex.I / 2 = (z + Complex.I / 2) + Complex.I := by ring
  rw [h1, jacobiTheta₂_add_left']
  rw [← mul_assoc, ← Complex.exp_add, ← mul_assoc, ← Complex.exp_add]
  congr 2; ring_nf; rw [Complex.I_sq]; ring

private lemma θFn_neg (z : ℂ) : θFn (-z) = θFn z := by
  dsimp [θFn]
  have h1 : -z + Complex.I / 2 = -(z - Complex.I / 2) := by ring
  rw [h1, jacobiTheta₂_neg_left]
  have h2 := jacobiTheta₂_add_left' (z - Complex.I / 2) Complex.I
  have h3 : z - Complex.I / 2 + Complex.I = z + Complex.I / 2 := by ring
  rw [h3] at h2
  have hexp : -↑Real.pi * Complex.I * (Complex.I + 2 * (z - Complex.I / 2)) =
      -(2 * Real.pi * Complex.I * z) := by ring
  rw [hexp] at h2
  have hjt : jacobiTheta₂ (z - Complex.I / 2) Complex.I =
      Complex.exp (2 * Real.pi * Complex.I * z) * jacobiTheta₂ (z + Complex.I / 2) Complex.I := by
    rw [h2, ← mul_assoc, ← Complex.exp_add, add_neg_cancel, Complex.exp_zero, one_mul]
  rw [hjt, ← mul_assoc, ← Complex.exp_add]
  congr 2; ring

private lemma θFn_half_zero : θFn (1 / 2) = 0 := by
  have h1 := θFn_add_one (-(1 / 2 : ℂ))
  have h2 : -(1 / 2 : ℂ) + 1 = 1 / 2 := by ring
  rw [h2, θFn_neg] at h1
  have h3 : 2 * θFn (1 / 2) = 0 := by linear_combination h1
  exact (mul_eq_zero.mp h3).resolve_left (by norm_num)

private lemma deriv_θFn_zero : deriv θFn 0 = 0 := by
  have hd : HasDerivAt (fun z => θFn (-z)) (-deriv θFn 0) 0 := by
    have h1 : HasDerivAt θFn (deriv θFn 0) (-0) := by simpa using (differentiable_θFn 0).hasDerivAt
    have h2 : HasDerivAt (fun z : ℂ => -z) (-1) 0 := (hasDerivAt_id (0 : ℂ)).neg
    have h3 := HasDerivAt.comp (0 : ℂ) h1 h2
    rw [mul_neg_one] at h3; exact h3
  have heq : (fun z => θFn (-z)) = θFn := funext θFn_neg
  rw [heq] at hd
  have h4 := hd.unique (differentiable_θFn 0).hasDerivAt
  have h5 : 2 * deriv θFn 0 = 0 := by linear_combination -h4
  exact (mul_eq_zero.mp h5).resolve_left (by norm_num)

private lemma θFn_add_int (a : ℤ) (z : ℂ) :
    θFn (z + (a : ℂ)) = (-1 : ℂ) ^ a * θFn z := by
  induction a using Int.induction_on with
  | zero => simp
  | succ n ih =>
    have h1 : z + ((n + 1 : ℤ) : ℂ) = (z + ((n : ℤ) : ℂ)) + 1 := by push_cast; ring
    rw [h1, θFn_add_one, ih, zpow_add_one₀ (by norm_num : (-1 : ℂ) ≠ 0)]; ring
  | pred n ih =>
    have h1 : z + ((-n : ℤ) : ℂ) = (z + ((-n - 1 : ℤ) : ℂ)) + 1 := by push_cast; ring
    have h2 := θFn_add_one (z + ((-n - 1 : ℤ) : ℂ))
    rw [← h1, ih] at h2
    have h3 : (-1 : ℂ) ^ (-((n : ℤ)) - 1) = -((-1 : ℂ) ^ (-(n : ℤ))) := by
      rw [zpow_sub_one₀ (by norm_num : (-1 : ℂ) ≠ 0)]; norm_num
    rw [h3]; linear_combination h2

private lemma θFn_add_int_I (b₀ : ℤ) (z : ℂ) :
    θFn (z + (b₀ : ℂ) * Complex.I) =
      Complex.exp (Real.pi * (b₀ : ℂ) ^ 2 - 2 * Real.pi * Complex.I * (b₀ : ℂ) * z) * θFn z := by
  induction b₀ using Int.induction_on with
  | zero => simp
  | succ n ih =>
    have h1 : z + ((n + 1 : ℤ) : ℂ) * Complex.I = (z + ((n : ℤ) : ℂ) * Complex.I) + Complex.I := by
      push_cast; ring
    rw [h1, θFn_add_I, ih, ← mul_assoc, ← Complex.exp_add]
    congr 2; push_cast; ring_nf; rw [Complex.I_sq]; ring
  | pred n ih =>
    have h1 : z + ((-n : ℤ) : ℂ) * Complex.I = (z + ((-n - 1 : ℤ) : ℂ) * Complex.I) + Complex.I := by
      push_cast; ring
    have h2 := θFn_add_I (z + ((-n - 1 : ℤ) : ℂ) * Complex.I)
    rw [← h1, ih] at h2
    apply mul_left_cancel₀ (Complex.exp_ne_zero _)
    rw [← h2, ← mul_assoc, ← Complex.exp_add]
    congr 2; push_cast; ring_nf; rw [Complex.I_sq]; ring

private lemma θFn_shift (a b₀ : ℤ) (z : ℂ) :
    θFn ((a : ℂ) + (b₀ : ℂ) * Complex.I + z) =
      ((-1 : ℂ) ^ a * Complex.exp (Real.pi * (b₀ : ℂ) ^ 2 - 2 * Real.pi * Complex.I * (b₀ : ℂ) * z)) * θFn z := by
  have h1 : (a : ℂ) + (b₀ : ℂ) * Complex.I + z = (z + (b₀ : ℂ) * Complex.I) + (a : ℂ) := by ring
  rw [h1, θFn_add_int, θFn_add_int_I]; ring

private lemma deriv_θFn_shift (a b₀ : ℤ) (z : ℂ) :
    deriv θFn ((a : ℂ) + (b₀ : ℂ) * Complex.I + z) =
      ((-1 : ℂ) ^ a * Complex.exp (Real.pi * (b₀ : ℂ) ^ 2 - 2 * Real.pi * Complex.I * (b₀ : ℂ) * z)) *
        (deriv θFn z - 2 * Real.pi * Complex.I * (b₀ : ℂ) * θFn z) := by
  let z₀ : ℂ := (a : ℂ) + (b₀ : ℂ) * Complex.I
  let c : ℂ → ℂ := fun w =>
    (-1 : ℂ) ^ a * Complex.exp (Real.pi * (b₀ : ℂ) ^ 2 - 2 * Real.pi * Complex.I * (b₀ : ℂ) * w)
  have hc_deriv : HasDerivAt c (-(2 * Real.pi * Complex.I * (b₀ : ℂ)) * c z) z := by
    have hlin : HasDerivAt (fun w => Real.pi * (b₀ : ℂ) ^ 2 - 2 * Real.pi * Complex.I * (b₀ : ℂ) * w)
        (-(2 * Real.pi * Complex.I * (b₀ : ℂ))) z := by
      simpa using ((hasDerivAt_id z).const_mul (2 * Real.pi * Complex.I * (b₀ : ℂ))).const_sub (Real.pi * (b₀ : ℂ) ^ 2)
    have hexp := hlin.cexp.const_mul ((-1 : ℂ) ^ a)
    have hval : (-1 : ℂ) ^ a * (Complex.exp (Real.pi * (b₀ : ℂ) ^ 2 - 2 * Real.pi * Complex.I * (b₀ : ℂ) * z) *
        -(2 * Real.pi * Complex.I * (b₀ : ℂ))) = -(2 * Real.pi * Complex.I * (b₀ : ℂ)) * c z := by
      dsimp [c]; ring
    rwa [hval] at hexp
  have h1 : HasDerivAt (fun w => θFn (z₀ + w)) (deriv θFn (z₀ + z)) z := by
    have hc := (differentiable_θFn (z₀ + z)).hasDerivAt.comp z ((hasDerivAt_id z).const_add z₀)
    rw [mul_one] at hc; exact hc
  have h2 := hc_deriv.mul (differentiable_θFn z).hasDerivAt
  have hfun : (fun w => θFn (z₀ + w)) = (fun w => c w * θFn w) := funext fun w => θFn_shift a b₀ w
  rw [hfun] at h1
  have heq := h1.unique h2
  dsimp [z₀, c] at heq ⊢; linear_combination heq

private lemma deriv2_θFn_shift (a b₀ : ℤ) (z : ℂ) :
    deriv (deriv θFn) ((a : ℂ) + (b₀ : ℂ) * Complex.I + z) =
      ((-1 : ℂ) ^ a * Complex.exp (Real.pi * (b₀ : ℂ) ^ 2 - 2 * Real.pi * Complex.I * (b₀ : ℂ) * z)) *
        (deriv (deriv θFn) z - 4 * Real.pi * Complex.I * (b₀ : ℂ) * deriv θFn z -
          4 * Real.pi ^ 2 * (b₀ : ℂ) ^ 2 * θFn z) := by
  let z₀ : ℂ := (a : ℂ) + (b₀ : ℂ) * Complex.I
  let c : ℂ → ℂ := fun w =>
    (-1 : ℂ) ^ a * Complex.exp (Real.pi * (b₀ : ℂ) ^ 2 - 2 * Real.pi * Complex.I * (b₀ : ℂ) * w)
  have hc_deriv : HasDerivAt c (-(2 * Real.pi * Complex.I * (b₀ : ℂ)) * c z) z := by
    have hlin : HasDerivAt (fun w => Real.pi * (b₀ : ℂ) ^ 2 - 2 * Real.pi * Complex.I * (b₀ : ℂ) * w)
        (-(2 * Real.pi * Complex.I * (b₀ : ℂ))) z := by
      simpa using ((hasDerivAt_id z).const_mul (2 * Real.pi * Complex.I * (b₀ : ℂ))).const_sub (Real.pi * (b₀ : ℂ) ^ 2)
    have hexp := hlin.cexp.const_mul ((-1 : ℂ) ^ a)
    have hval : (-1 : ℂ) ^ a * (Complex.exp (Real.pi * (b₀ : ℂ) ^ 2 - 2 * Real.pi * Complex.I * (b₀ : ℂ) * z) *
        -(2 * Real.pi * Complex.I * (b₀ : ℂ))) = -(2 * Real.pi * Complex.I * (b₀ : ℂ)) * c z := by
      dsimp [c]; ring
    rwa [hval] at hexp
  have hd_diff : Differentiable ℂ (deriv θFn) := differentiable_θFn.deriv
  have h1 : HasDerivAt (fun w => deriv θFn (z₀ + w)) (deriv (deriv θFn) (z₀ + z)) z := by
    have hc := (hd_diff (z₀ + z)).hasDerivAt.comp z ((hasDerivAt_id z).const_add z₀)
    rw [mul_one] at hc; exact hc
  have hinner : HasDerivAt (fun w => deriv θFn w - 2 * Real.pi * Complex.I * (b₀ : ℂ) * θFn w)
      (deriv (deriv θFn) z - 2 * Real.pi * Complex.I * (b₀ : ℂ) * deriv θFn z) z :=
    (hd_diff z).hasDerivAt.sub ((differentiable_θFn z).hasDerivAt.const_mul _)
  have h2 := hc_deriv.mul hinner
  have hfun : (fun w => deriv θFn (z₀ + w)) =
      (fun w => c w * (deriv θFn w - 2 * Real.pi * Complex.I * (b₀ : ℂ) * θFn w)) :=
    funext fun w => deriv_θFn_shift a b₀ w
  rw [hfun] at h1
  have heq := h1.unique h2
  dsimp [z₀, c] at heq ⊢
  rw [heq]; ring_nf; rw [Complex.I_sq]; ring

private lemma PFn_shift (a b₀ : ℤ) (z : ℂ) (hθ : θFn z ≠ 0) :
    PFn ((a : ℂ) + (b₀ : ℂ) * Complex.I + z) = PFn z := by
  dsimp [PFn]
  rw [θFn_shift, deriv_θFn_shift, deriv2_θFn_shift]
  set c : ℂ := (-1 : ℂ) ^ a * Complex.exp (Real.pi * (b₀ : ℂ) ^ 2 - 2 * Real.pi * Complex.I * (b₀ : ℂ) * z)
  have hc_ne : c ≠ 0 := mul_ne_zero (zpow_ne_zero a (by norm_num)) (Complex.exp_ne_zero _)
  field_simp [hc_ne, hθ]
  ring_nf; rw [Complex.I_sq]; ring

private lemma PFn_neg (z : ℂ) : PFn (-z) = PFn z := by
  have h1 : ∀ w, deriv θFn (-w) = -deriv θFn w := by
    intro w
    have hd1 : HasDerivAt (fun u => θFn (-u)) (-deriv θFn (-w)) w := by
      have hc := (differentiable_θFn (-w)).hasDerivAt.comp w (hasDerivAt_id w).neg
      rw [mul_neg_one] at hc; exact hc
    have hfun : (fun u => θFn (-u)) = θFn := funext θFn_neg
    rw [hfun] at hd1
    have heq := hd1.unique (differentiable_θFn w).hasDerivAt
    linear_combination -heq
  have h2 : deriv (deriv θFn) (-z) = deriv (deriv θFn) z := by
    have hd1 : HasDerivAt (fun u => deriv θFn (-u)) (-deriv (deriv θFn) (-z)) z := by
      have hc := (differentiable_θFn.deriv (-z)).hasDerivAt.comp z (hasDerivAt_id z).neg
      rw [mul_neg_one] at hc; exact hc
    have hfun : (fun u => deriv θFn (-u)) = (fun u => -deriv θFn u) := funext h1
    rw [hfun] at hd1
    have heq := hd1.unique (differentiable_θFn.deriv z).hasDerivAt.neg
    linear_combination -heq
  dsimp [PFn]
  rw [θFn_neg, h1 z, h2]
  ring

private lemma θFn_eq_tsum (z : ℂ) :
    θFn z = ∑' n : ℤ, Complex.exp (Real.pi * Complex.I * (2 * (n : ℂ) + 1) * z -
      Real.pi * ((n : ℂ) + 1 / 2) ^ 2) := by
  dsimp [θFn]
  rw [jacobiTheta₂, ← tsum_mul_left]
  refine tsum_congr fun n => ?_
  dsimp [jacobiTheta₂_term]
  rw [← Complex.exp_add]
  congr 1; ring_nf; rw [Complex.I_sq]; ring

private lemma summable_θFn_term (z : ℂ) :
    Summable (fun n : ℤ => ‖Complex.exp (Real.pi * Complex.I * (2 * (n : ℂ) + 1) * z -
      Real.pi * ((n : ℂ) + 1 / 2) ^ 2)‖) := by
  have hs := ((summable_jacobiTheta₂_term_iff (z + Complex.I / 2) Complex.I).mpr (by simp)).norm
  refine (hs.mul_left ‖Complex.exp (Real.pi * Complex.I * z - Real.pi / 4)‖).congr fun n => ?_
  rw [← norm_mul]
  congr 1; dsimp [jacobiTheta₂_term]; rw [← Complex.exp_add]; congr 1; ring_nf; rw [Complex.I_sq]; ring

private lemma θFn_conj (z : ℂ) : starRingEnd ℂ (θFn z) = θFn (starRingEnd ℂ z) := by
  rw [θFn_eq_tsum, θFn_eq_tsum, conj_tsum]
  let e : ℤ ≃ ℤ :=
    { toFun := fun n => -n - 1
      invFun := fun n => -n - 1
      left_inv := fun n => by dsimp; omega
      right_inv := fun n => by dsimp; omega }
  rw [← e.tsum_eq]
  refine tsum_congr fun n => ?_
  rw [← Complex.exp_conj]
  congr 1
  simp only [e, Equiv.coe_fn_mk, map_sub, map_mul, map_add, map_pow, map_div₀, map_ofNat,
    map_one, Complex.conj_ofReal, Complex.conj_I, Int.cast_sub, Int.cast_neg, Int.cast_one,
    map_neg, map_intCast]
  ring

private lemma deriv_conj_eq {f : ℂ → ℂ} (hf : Differentiable ℂ f)
    (hconj : ∀ z, starRingEnd ℂ (f z) = f (starRingEnd ℂ z)) (z : ℂ) :
    starRingEnd ℂ (deriv f z) = deriv f (starRingEnd ℂ z) := by
  have ht1 : Filter.Tendsto (fun t : ℝ => (f (z + (t : ℂ)) - f z) / (t : ℂ))
      (nhdsWithin (0 : ℝ) {(0 : ℝ)}ᶜ) (nhds (deriv f z)) := by
    have h0 := hasDerivAt_iff_tendsto_slope_zero.mp (hf z).hasDerivAt
    have hcomp : Filter.Tendsto (fun t : ℝ => (t : ℂ)) (nhdsWithin (0 : ℝ) {(0 : ℝ)}ᶜ)
        (nhdsWithin (0 : ℂ) {(0 : ℂ)}ᶜ) := by
      refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
        (Complex.continuous_ofReal.continuousAt.tendsto.mono_left nhdsWithin_le_nhds) ?_
      filter_upwards [self_mem_nhdsWithin] with t ht
      exact Complex.ofReal_ne_zero.mpr ht
    have hc := h0.comp hcomp
    simp only [Function.comp_def, smul_eq_mul, ← div_eq_inv_mul] at hc
    exact hc
  have ht2 : Filter.Tendsto (fun t : ℝ => (f (starRingEnd ℂ z + (t : ℂ)) - f (starRingEnd ℂ z)) / (t : ℂ))
      (nhdsWithin (0 : ℝ) {(0 : ℝ)}ᶜ) (nhds (deriv f (starRingEnd ℂ z))) := by
    have h0 := hasDerivAt_iff_tendsto_slope_zero.mp (hf (starRingEnd ℂ z)).hasDerivAt
    have hcomp : Filter.Tendsto (fun t : ℝ => (t : ℂ)) (nhdsWithin (0 : ℝ) {(0 : ℝ)}ᶜ)
        (nhdsWithin (0 : ℂ) {(0 : ℂ)}ᶜ) := by
      refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
        (Complex.continuous_ofReal.continuousAt.tendsto.mono_left nhdsWithin_le_nhds) ?_
      filter_upwards [self_mem_nhdsWithin] with t ht
      exact Complex.ofReal_ne_zero.mpr ht
    have hc := h0.comp hcomp
    simp only [Function.comp_def, smul_eq_mul, ← div_eq_inv_mul] at hc
    exact hc
  have ht1' := (Complex.continuous_conj.continuousAt.tendsto).comp ht1
  have hfun : (fun t : ℝ => starRingEnd ℂ ((f (z + (t : ℂ)) - f z) / (t : ℂ))) =
      (fun t : ℝ => (f (starRingEnd ℂ z + (t : ℂ)) - f (starRingEnd ℂ z)) / (t : ℂ)) := by
    ext t
    simp only [map_div₀, map_sub, hconj, map_add, Complex.conj_ofReal]
  rw [Function.comp_def, hfun] at ht1'
  exact tendsto_nhds_unique ht1' ht2

private lemma PFn_conj (z : ℂ) : starRingEnd ℂ (PFn z) = PFn (starRingEnd ℂ z) := by
  have hd1 : ∀ w, starRingEnd ℂ (deriv θFn w) = deriv θFn (starRingEnd ℂ w) :=
    deriv_conj_eq differentiable_θFn θFn_conj
  have hd2 : ∀ w, starRingEnd ℂ (deriv (deriv θFn) w) = deriv (deriv θFn) (starRingEnd ℂ w) :=
    deriv_conj_eq differentiable_θFn.deriv hd1
  dsimp [PFn]
  simp only [map_mul, map_neg, map_div₀, map_one, map_ofNat, map_add, map_sub, map_pow,
    Complex.conj_ofReal, θFn_conj, hd1, hd2]

private lemma θFn_eq_tsum_cos (z : ℂ) :
    θFn z = ∑' k : ℕ, 2 * Complex.exp (-Real.pi * ((k : ℂ) + 1 / 2) ^ 2) *
      Complex.cos ((2 * (k : ℂ) + 1) * Real.pi * z) := by
  rw [θFn_eq_tsum]
  let term : ℤ → ℂ := fun n =>
    Complex.exp (Real.pi * Complex.I * (2 * (n : ℂ) + 1) * z - Real.pi * ((n : ℂ) + 1 / 2) ^ 2)
  have hs := (summable_θFn_term z).of_norm
  have hs1 : Summable (fun k : ℕ => term (k : ℤ)) :=
    hs.comp_injective (fun a b h => by exact_mod_cast h)
  have hs2 : Summable (fun k : ℕ => term (-(k : ℤ) - 1)) :=
    hs.comp_injective (fun a b h => by omega)
  have hsplit : ∑' n : ℤ, term n = (∑' k : ℕ, term (k : ℤ)) + ∑' k : ℕ, term (-(k : ℤ) - 1) := by
    have h := tsum_of_nat_of_neg_add_one (f := term) hs1
      (hs.comp_injective (fun a b h => by omega))
    convert h using 2
    congr 1; ext k; congr 1; omega
  rw [hsplit, ← Summable.tsum_add hs1 hs2]
  refine tsum_congr fun k => ?_
  dsimp [term]
  rw [Complex.cos, Int.cast_natCast]
  have h1 : Real.pi * Complex.I * (2 * (k : ℂ) + 1) * z - Real.pi * ((k : ℂ) + 1 / 2) ^ 2 =
      -Real.pi * ((k : ℂ) + 1 / 2) ^ 2 + (2 * (k : ℂ) + 1) * Real.pi * z * Complex.I := by ring
  have h2 : Real.pi * Complex.I * (2 * (-(k : ℤ) - 1 : ℤ) + 1) * z -
      Real.pi * ((-(k : ℤ) - 1 : ℤ) + 1 / 2) ^ 2 =
      -Real.pi * ((k : ℂ) + 1 / 2) ^ 2 + -((2 * (k : ℂ) + 1) * Real.pi * z) * Complex.I := by
    push_cast; ring
  rw [h1, h2, Complex.exp_add, Complex.exp_add]
  ring

private lemma exp_neg_pi_lt : Real.exp (-Real.pi) < 1 / 20 := by
  have hpi : (3 : ℝ) < Real.pi := Real.pi_gt_three
  have he2718 : (2718 / 1000 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
  have he3 : (20 : ℝ) < Real.exp 3 := by
    have h3 : (2718 / 1000 : ℝ) ^ 3 < Real.exp 3 := by
      rw [show (3 : ℝ) = ((3 : ℕ) : ℝ) * 1 by norm_num, Real.exp_nat_mul]
      exact pow_lt_pow_left₀ he2718 (by norm_num) (by norm_num)
    have h4 : (20 : ℝ) < (2718 / 1000 : ℝ) ^ 3 := by norm_num
    linarith
  have hepi : (20 : ℝ) < Real.exp Real.pi := lt_trans he3 (Real.exp_lt_exp.mpr hpi)
  rw [Real.exp_neg, inv_lt_comm₀ (Real.exp_pos Real.pi) (by norm_num)]
  linarith

private lemma exp_neg_pi_div_four_ge : (44 / 100 : ℝ) ≤ Real.exp (-Real.pi / 4) := by
  have hpi : Real.pi < 32 / 10 := by linarith [Real.pi_lt_d2]
  have harg : -(4 / 5 : ℝ) ≤ -Real.pi / 4 := by linarith
  have he45 : (44 / 100 : ℝ) ≤ Real.exp (-(4 / 5 : ℝ)) := by
    rw [Real.exp_neg]
    have hlt : Real.exp (4 / 5 : ℝ) ≤ 100 / 44 := by
      have he : Real.exp 1 < 272 / 100 := by linarith [Real.exp_one_lt_d9]
      have hpow : (Real.exp (4 / 5 : ℝ)) ^ 5 = Real.exp 4 := by rw [← Real.exp_nat_mul]; norm_num
      have h4 : Real.exp 4 < (100 / 44 : ℝ) ^ 5 := by
        rw [show (4 : ℝ) = ((4 : ℕ) : ℝ) * 1 by norm_num, Real.exp_nat_mul]
        calc (Real.exp 1) ^ 4 < (272 / 100 : ℝ) ^ 4 :=
              pow_lt_pow_left₀ he (Real.exp_pos 1).le (by norm_num)
          _ < (100 / 44 : ℝ) ^ 5 := by norm_num
      by_contra hgt; push Not at hgt
      have := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 100 / 44) hgt.le 5; linarith
    rw [le_inv_comm₀ (by norm_num) (Real.exp_pos _)]; linarith
  exact le_trans he45 (Real.exp_le_exp.mpr harg)

private lemma norm_cos_le_exp (w : ℂ) : ‖Complex.cos w‖ ≤ Real.exp ‖w‖ := by
  rw [Complex.cos, neg_mul]
  have h1 : ‖Complex.exp (w * Complex.I)‖ ≤ Real.exp ‖w‖ := by
    rw [Complex.norm_exp]; apply Real.exp_le_exp.mpr
    have : (w * Complex.I).re = -w.im := by simp
    rw [this]; linarith [neg_le_abs w.im, Complex.abs_im_le_norm w]
  have h2 : ‖Complex.exp (-(w * Complex.I))‖ ≤ Real.exp ‖w‖ := by
    rw [Complex.norm_exp]; apply Real.exp_le_exp.mpr
    have : (-(w * Complex.I)).re = w.im := by simp
    rw [this]; linarith [le_abs_self w.im, Complex.abs_im_le_norm w]
  calc ‖(Complex.exp (w * Complex.I) + Complex.exp (-(w * Complex.I))) / 2‖
      = ‖Complex.exp (w * Complex.I) + Complex.exp (-(w * Complex.I))‖ / 2 := by
          rw [norm_div, Complex.norm_ofNat]
    _ ≤ (Real.exp ‖w‖ + Real.exp ‖w‖) / 2 := by
          linarith [norm_add_le (Complex.exp (w * Complex.I)) (Complex.exp (-(w * Complex.I)))]
    _ = Real.exp ‖w‖ := by ring

private lemma norm_sin_le_mul_exp (w : ℂ) : ‖Complex.sin w‖ ≤ ‖w‖ * Real.exp ‖w‖ := by
  have h := (convex_closedBall (0 : ℂ) ‖w‖).norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := Complex.sin) (f' := Complex.cos) (C := Real.exp ‖w‖)
    (fun z _ => (Complex.hasDerivAt_sin z).hasDerivWithinAt)
    (fun z hz => le_trans (norm_cos_le_exp z) (Real.exp_le_exp.mpr (by simpa [Metric.mem_closedBall] using hz)))
    (Metric.mem_closedBall_self (norm_nonneg w))
    (Metric.mem_closedBall.mpr (by rw [dist_zero_right]))
  simpa [Complex.sin_zero, mul_comm] using h

private lemma norm_sin_sub_self_le (w : ℂ) : ‖Complex.sin w - w‖ ≤ ‖w‖ ^ 3 * Real.exp ‖w‖ := by
  have hcos : ∀ z : ℂ, ‖z‖ ≤ ‖w‖ → ‖Complex.cos z - 1‖ ≤ ‖w‖ ^ 2 * Real.exp ‖w‖ := by
    intro z hz
    have h1 := (convex_closedBall (0 : ℂ) ‖z‖).norm_image_sub_le_of_norm_hasDerivWithin_le
      (f := Complex.cos) (f' := fun u => -Complex.sin u) (C := ‖w‖ * Real.exp ‖w‖)
      (fun u _ => (Complex.hasDerivAt_cos u).hasDerivWithinAt)
      (fun u hu => by
        have hu' : ‖u‖ ≤ ‖w‖ := le_trans (by simpa [Metric.mem_closedBall] using hu) hz
        rw [norm_neg]
        exact le_trans (norm_sin_le_mul_exp u)
          (mul_le_mul hu' (Real.exp_le_exp.mpr hu') (Real.exp_pos _).le (norm_nonneg w)))
      (Metric.mem_closedBall_self (norm_nonneg z))
      (Metric.mem_closedBall.mpr (by rw [dist_zero_right]))
    simp only [Complex.cos_zero, sub_zero] at h1
    calc ‖Complex.cos z - 1‖ ≤ ‖w‖ * Real.exp ‖w‖ * ‖z‖ := h1
      _ ≤ ‖w‖ * Real.exp ‖w‖ * ‖w‖ := mul_le_mul_of_nonneg_left hz (by positivity)
      _ = ‖w‖ ^ 2 * Real.exp ‖w‖ := by ring
  have h2 := (convex_closedBall (0 : ℂ) ‖w‖).norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := fun z => Complex.sin z - z) (f' := fun z => Complex.cos z - 1)
    (C := ‖w‖ ^ 2 * Real.exp ‖w‖)
    (fun z _ => ((Complex.hasDerivAt_sin z).sub (hasDerivAt_id z)).hasDerivWithinAt)
    (fun z hz => hcos z (by simpa [Metric.mem_closedBall] using hz))
    (Metric.mem_closedBall_self (norm_nonneg w))
    (Metric.mem_closedBall.mpr (by rw [dist_zero_right]))
  simp only [Complex.sin_zero, sub_zero] at h2
  calc ‖Complex.sin w - w‖ ≤ ‖w‖ ^ 2 * Real.exp ‖w‖ * ‖w‖ := h2
    _ = ‖w‖ ^ 3 * Real.exp ‖w‖ := by ring

private lemma cos_add_nat_mul_pi_c (z : ℂ) (k : ℕ) :
    Complex.cos (z + (k : ℂ) * Real.pi) = (-1 : ℂ) ^ k * Complex.cos z := by
  induction k with
  | zero => simp
  | succ n ih =>
    have h1 : z + ((n + 1 : ℕ) : ℂ) * Real.pi = (z + (n : ℂ) * Real.pi) + Real.pi := by
      push_cast; ring
    rw [h1, Complex.cos_add_pi, ih, pow_succ]
    ring

private lemma θFn_half_add_eq_tsum_sin (t : ℂ) :
    θFn (1 / 2 + t) = ∑' k : ℕ, (-2) * ((-1 : ℂ) ^ k) *
      Complex.exp (-Real.pi * ((k : ℂ) + 1 / 2) ^ 2) *
      Complex.sin ((2 * (k : ℂ) + 1) * Real.pi * t) := by
  rw [θFn_eq_tsum_cos]
  refine tsum_congr fun k => ?_
  have harg : (2 * (k : ℂ) + 1) * Real.pi * (1 / 2 + t) =
      ((2 * (k : ℂ) + 1) * Real.pi * t + Real.pi / 2) + (k : ℂ) * Real.pi := by ring
  rw [harg, cos_add_nat_mul_pi_c, Complex.cos_add_pi_div_two]
  ring

private lemma norm_θFn_half_sin_ge {t : ℂ} (ht : ‖t‖ ≤ 1 / 10) :
    (3 / 4 : ℝ) * (Real.pi * ‖t‖) ≤ ‖Complex.sin (Real.pi * t)‖ := by
  have hsub := norm_sin_sub_self_le (Real.pi * t)
  have hwn : ‖(Real.pi : ℂ) * t‖ = Real.pi * ‖t‖ := by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le]
  rw [hwn] at hsub
  have hw_le : Real.pi * ‖t‖ ≤ 32 / 100 := by
    have hpi : Real.pi < 32 / 10 := by linarith [Real.pi_lt_d2]
    nlinarith [norm_nonneg t]
  have hexp_le : Real.exp (Real.pi * ‖t‖) ≤ 2 := by
    have h1 : Real.exp (Real.pi * ‖t‖) ≤ Real.exp (1 / 2 : ℝ) := Real.exp_le_exp.mpr (by linarith)
    have h2 : Real.exp (1 / 2 : ℝ) ≤ 2 := by
      have he : Real.exp 1 < 4 := by linarith [Real.exp_one_lt_d9]
      have hsq : (Real.exp (1 / 2 : ℝ)) ^ 2 = Real.exp 1 := by rw [← Real.exp_nat_mul]; norm_num
      nlinarith [Real.exp_pos (1 / 2 : ℝ)]
    linarith
  have hcub : (Real.pi * ‖t‖) ^ 3 * Real.exp (Real.pi * ‖t‖) ≤ (1 / 4 : ℝ) * (Real.pi * ‖t‖) := by
    have hsq : (Real.pi * ‖t‖) ^ 2 * Real.exp (Real.pi * ‖t‖) ≤ 1 / 4 := by
      have : (Real.pi * ‖t‖) ^ 2 ≤ (32 / 100 : ℝ) ^ 2 := pow_le_pow_left₀ (by positivity) hw_le 2
      nlinarith [Real.exp_pos (Real.pi * ‖t‖)]
    calc (Real.pi * ‖t‖) ^ 3 * Real.exp (Real.pi * ‖t‖)
        = ((Real.pi * ‖t‖) ^ 2 * Real.exp (Real.pi * ‖t‖)) * (Real.pi * ‖t‖) := by ring
      _ ≤ (1 / 4 : ℝ) * (Real.pi * ‖t‖) := mul_le_mul_of_nonneg_right hsq (by positivity)
  have htri := norm_sub_norm_le ((Real.pi : ℂ) * t) (Complex.sin ((Real.pi : ℂ) * t))
  rw [hwn, norm_sub_rev] at htri; linarith

private lemma norm_θFn_half_term_le (t : ℂ) (k : ℕ) :
    ‖(-2) * ((-1 : ℂ) ^ k) * Complex.exp (-Real.pi * ((k : ℂ) + 1 / 2) ^ 2) *
      Complex.sin ((2 * (k : ℂ) + 1) * Real.pi * t)‖ ≤
    2 * Real.exp (-Real.pi / 4) * (Real.pi * ‖t‖) *
      ((2 * (k : ℝ) + 1) * Real.exp (-Real.pi * ((k : ℝ) ^ 2 + (k : ℝ)) +
        (2 * (k : ℝ) + 1) * Real.pi * ‖t‖)) := by
  rw [norm_mul, norm_mul, norm_mul, norm_neg, Complex.norm_ofNat, norm_pow, norm_neg, norm_one,
    one_pow, mul_one, Complex.norm_exp]
  have hre : (-(Real.pi : ℂ) * ((k : ℂ) + 1 / 2) ^ 2).re =
      -Real.pi / 4 + (-Real.pi * ((k : ℝ) ^ 2 + (k : ℝ))) := by
    rw [show -(Real.pi : ℂ) * ((k : ℂ) + 1 / 2) ^ 2 =
        (((-Real.pi / 4 + (-Real.pi * ((k : ℝ) ^ 2 + (k : ℝ))) : ℝ) : ℂ)) by push_cast; ring,
      Complex.ofReal_re]
  rw [hre, Real.exp_add]
  have hsin := norm_sin_le_mul_exp ((2 * (k : ℂ) + 1) * Real.pi * t)
  have harg_norm : ‖(2 * (k : ℂ) + 1) * Real.pi * t‖ = (2 * (k : ℝ) + 1) * Real.pi * ‖t‖ := by
    rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le]
    have h1 : ‖(2 * (k : ℂ) + 1)‖ = 2 * (k : ℝ) + 1 := by
      have : (2 * (k : ℂ) + 1) = ((2 * (k : ℝ) + 1 : ℝ) : ℂ) := by push_cast; ring
      rw [this, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    rw [h1]
  rw [harg_norm] at hsin
  calc 2 * (Real.exp (-Real.pi / 4) * Real.exp (-Real.pi * ((k : ℝ) ^ 2 + (k : ℝ)))) *
        ‖Complex.sin ((2 * (k : ℂ) + 1) * Real.pi * t)‖
      ≤ 2 * (Real.exp (-Real.pi / 4) * Real.exp (-Real.pi * ((k : ℝ) ^ 2 + (k : ℝ)))) *
        ((2 * (k : ℝ) + 1) * Real.pi * ‖t‖ * Real.exp ((2 * (k : ℝ) + 1) * Real.pi * ‖t‖)) :=
        mul_le_mul_of_nonneg_left hsin (by positivity)
    _ = 2 * Real.exp (-Real.pi / 4) * (Real.pi * ‖t‖) *
        ((2 * (k : ℝ) + 1) * (Real.exp (-Real.pi * ((k : ℝ) ^ 2 + (k : ℝ))) *
          Real.exp ((2 * (k : ℝ) + 1) * Real.pi * ‖t‖))) := by ring
    _ = 2 * Real.exp (-Real.pi / 4) * (Real.pi * ‖t‖) *
        ((2 * (k : ℝ) + 1) * Real.exp (-Real.pi * ((k : ℝ) ^ 2 + (k : ℝ)) +
          (2 * (k : ℝ) + 1) * Real.pi * ‖t‖)) := by rw [← Real.exp_add]

private lemma norm_θFn_half_add_ge {t : ℂ} (ht : ‖t‖ ≤ 1 / 10) :
    (1 : ℝ) * ‖t‖ ≤ ‖θFn (1 / 2 + t)‖ := by
  rw [θFn_half_add_eq_tsum_sin]
  let f : ℕ → ℂ := fun k => (-2) * ((-1 : ℂ) ^ k) *
    Complex.exp (-Real.pi * ((k : ℂ) + 1 / 2) ^ 2) *
    Complex.sin ((2 * (k : ℂ) + 1) * Real.pi * t)
  have hf_tail : ∀ k : ℕ, ‖f (k + 1)‖ ≤ 2 * Real.exp (-Real.pi / 4) * (Real.pi * ‖t‖) *
      ((3 / 20 : ℝ) ^ (k + 1)) := by
    intro k
    refine le_trans (norm_θFn_half_term_le t (k + 1)) (mul_le_mul_of_nonneg_left ?_ (by positivity))
    have h2k : 2 * ((k + 1 : ℕ) : ℝ) + 1 ≤ (3 : ℝ) ^ (k + 1) := by
      induction k with
      | zero => norm_num
      | succ j ih => push_cast at ih ⊢; rw [pow_succ]; nlinarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 3) (j + 1)]
    have hexp : Real.exp (-Real.pi * (((k + 1 : ℕ) : ℝ) ^ 2 + ((k + 1 : ℕ) : ℝ)) +
        (2 * ((k + 1 : ℕ) : ℝ) + 1) * Real.pi * ‖t‖) ≤ (1 / 20 : ℝ) ^ (k + 1) := by
      have harg : -Real.pi * (((k + 1 : ℕ) : ℝ) ^ 2 + ((k + 1 : ℕ) : ℝ)) +
          (2 * ((k + 1 : ℕ) : ℝ) + 1) * Real.pi * ‖t‖ ≤ -Real.pi * ((k + 1 : ℕ) : ℝ) := by
        have h1 : (2 * ((k + 1 : ℕ) : ℝ) + 1) * Real.pi * ‖t‖ ≤
            (2 * ((k + 1 : ℕ) : ℝ) + 1) * Real.pi * (1 / 10) :=
          mul_le_mul_of_nonneg_left ht (by positivity)
        have hpoly : ((k + 1 : ℕ) : ℝ) + (2 * ((k + 1 : ℕ) : ℝ) + 1) * (1 / 10) ≤
            ((k + 1 : ℕ) : ℝ) ^ 2 + ((k + 1 : ℕ) : ℝ) := by
          have hk : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
          push_cast; nlinarith
        nlinarith [Real.pi_pos, h1, hpoly]
      calc Real.exp _ ≤ Real.exp (-Real.pi * ((k + 1 : ℕ) : ℝ)) := Real.exp_le_exp.mpr harg
        _ = (Real.exp (-Real.pi)) ^ (k + 1) := by rw [mul_comm, Real.exp_nat_mul]
        _ ≤ (1 / 20 : ℝ) ^ (k + 1) := pow_le_pow_left₀ (Real.exp_pos _).le exp_neg_pi_lt.le _
    calc (2 * ((k + 1 : ℕ) : ℝ) + 1) * Real.exp _
        ≤ (3 : ℝ) ^ (k + 1) * (1 / 20 : ℝ) ^ (k + 1) := mul_le_mul h2k hexp (Real.exp_pos _).le (by positivity)
      _ = (3 / 20 : ℝ) ^ (k + 1) := by rw [← mul_pow]; norm_num
  have hgeom : Summable (fun k : ℕ => (3 / 20 : ℝ) ^ (k + 1)) :=
    ((summable_geometric_of_lt_one (r := (3 / 20 : ℝ)) (by norm_num) (by norm_num)).mul_left (3 / 20 : ℝ)).congr
      fun k => by rw [pow_succ']
  have hf_sum_tail : Summable (fun k : ℕ => ‖f (k + 1)‖) :=
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hf_tail (hgeom.mul_left _)
  have hf_sum : Summable f := ((summable_nat_add_iff (f := fun k => ‖f k‖) 1).mp hf_sum_tail).of_norm
  have htail_le : ‖∑' k : ℕ, f (k + 1)‖ ≤
      2 * Real.exp (-Real.pi / 4) * (Real.pi * ‖t‖) * (3 / 17 : ℝ) := by
    have hgeom_val : ∑' k : ℕ, (3 / 20 : ℝ) ^ (k + 1) = 3 / 17 := by
      have h1 : ∑' k : ℕ, (3 / 20 : ℝ) ^ (k + 1) = (3 / 20 : ℝ) * ∑' k : ℕ, (3 / 20 : ℝ) ^ k := by
        rw [← tsum_mul_left]; congr 1; ext k; rw [pow_succ']
      rw [h1, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]; norm_num
    calc ‖∑' k : ℕ, f (k + 1)‖ ≤ ∑' k : ℕ, ‖f (k + 1)‖ := norm_tsum_le_tsum_norm hf_sum_tail
      _ ≤ ∑' k : ℕ, 2 * Real.exp (-Real.pi / 4) * (Real.pi * ‖t‖) * (3 / 20 : ℝ) ^ (k + 1) :=
          Summable.tsum_le_tsum hf_tail hf_sum_tail (hgeom.mul_left _)
      _ = 2 * Real.exp (-Real.pi / 4) * (Real.pi * ‖t‖) * (3 / 17 : ℝ) := by rw [tsum_mul_left, hgeom_val]
  have hf0_ge : 2 * Real.exp (-Real.pi / 4) * (Real.pi * ‖t‖) * (3 / 4 : ℝ) ≤ ‖f 0‖ := by
    have hf0_eq : ‖f 0‖ = 2 * Real.exp (-Real.pi / 4) * ‖Complex.sin (Real.pi * t)‖ := by
      dsimp [f]
      simp only [pow_zero, mul_one, Nat.cast_zero, mul_zero, zero_add, one_mul, norm_mul, norm_neg,
        Complex.norm_ofNat, Complex.norm_exp]
      congr 2
      rw [show -(Real.pi : ℂ) * (1 / 2 : ℂ) ^ 2 = ((-Real.pi / 4 : ℝ) : ℂ) by push_cast; ring,
        Complex.ofReal_re]
    rw [hf0_eq]
    calc 2 * Real.exp (-Real.pi / 4) * (Real.pi * ‖t‖) * (3 / 4 : ℝ)
        = 2 * Real.exp (-Real.pi / 4) * ((3 / 4 : ℝ) * (Real.pi * ‖t‖)) := by ring
      _ ≤ 2 * Real.exp (-Real.pi / 4) * ‖Complex.sin (Real.pi * t)‖ :=
          mul_le_mul_of_nonneg_left (norm_θFn_half_sin_ge ht) (by positivity)
  change (1 : ℝ) * ‖t‖ ≤ ‖∑' k : ℕ, f k‖
  rw [Summable.tsum_eq_zero_add hf_sum]
  have htri : ‖f 0‖ - ‖∑' k : ℕ, f (k + 1)‖ ≤ ‖f 0 + ∑' k : ℕ, f (k + 1)‖ := by
    have := norm_sub_norm_le (f 0) (-(∑' k : ℕ, f (k + 1))); simpa [sub_neg_eq_add] using this
  have hdiff : 2 * Real.exp (-Real.pi / 4) * (Real.pi * ‖t‖) * (3 / 4 - 3 / 17 : ℝ) ≤
      ‖f 0 + ∑' k : ℕ, f (k + 1)‖ := by linarith
  have hcoef : (1 : ℝ) ≤ 2 * Real.exp (-Real.pi / 4) * Real.pi * (3 / 4 - 3 / 17 : ℝ) := by
    have h1 := exp_neg_pi_div_four_ge; have hpi : (3 : ℝ) < Real.pi := Real.pi_gt_three; nlinarith
  calc 1 * ‖t‖ ≤ (2 * Real.exp (-Real.pi / 4) * Real.pi * (3 / 4 - 3 / 17 : ℝ)) * ‖t‖ :=
        mul_le_mul_of_nonneg_right hcoef (norm_nonneg t)
    _ = 2 * Real.exp (-Real.pi / 4) * (Real.pi * ‖t‖) * (3 / 4 - 3 / 17 : ℝ) := by ring
    _ ≤ ‖f 0 + ∑' k : ℕ, f (k + 1)‖ := hdiff

private lemma deriv_SFn_zero_ne : deriv SFn 0 ≠ 0 := by
  have hd : HasDerivAt SFn (deriv SFn 0) 0 := (differentiable_SFn 0).hasDerivAt
  have hSF0 : SFn 0 = 0 := by dsimp [SFn]; rw [add_zero, θFn_half_zero, mul_zero]
  have htend : Filter.Tendsto (fun t : ℂ => ‖(SFn t - SFn 0) / t‖) (nhdsWithin 0 {(0 : ℂ)}ᶜ) (nhds ‖deriv SFn 0‖) := by
    simpa [smul_eq_mul, div_eq_inv_mul] using (hasDerivAt_iff_tendsto_slope_zero.mp hd).norm
  have hge : ∀ᶠ t : ℂ in nhdsWithin 0 {(0 : ℂ)}ᶜ, (1 / 2 : ℝ) ≤ ‖(SFn t - SFn 0) / t‖ := by
    filter_upwards [nhdsWithin_le_nhds (isOpen_ball.mem_nhds (Metric.mem_ball_self (by norm_num : (0 : ℝ) < 1 / 10))),
      self_mem_nhdsWithin] with t ht hne
    have ht10 : ‖t‖ ≤ 1 / 10 := (by simpa [Metric.mem_ball] using ht : ‖t‖ < 1 / 10).le
    have ht_pos : 0 < ‖t‖ := norm_pos_iff.mpr hne
    rw [hSF0, sub_zero, norm_div]; dsimp [SFn]; rw [norm_mul, Complex.norm_exp]
    have hexp_ge : (1 / 2 : ℝ) ≤ Real.exp (Real.pi * t ^ 2 / 2).re := by
      have hre_ge : -(1 / 2 : ℝ) ≤ (Real.pi * t ^ 2 / 2).re := by
        have h1 : |(Real.pi * t ^ 2 / 2).re| ≤ ‖(Real.pi : ℂ) * t ^ 2 / 2‖ := Complex.abs_re_le_norm _
        have h2 : ‖(Real.pi : ℂ) * t ^ 2 / 2‖ ≤ 1 / 2 := by
          rw [norm_div, norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le, Complex.norm_ofNat]
          have hpi : Real.pi ≤ 4 := Real.pi_lt_four.le
          have hsq : ‖t‖ ^ 2 ≤ (1 / 10 : ℝ) ^ 2 := pow_le_pow_left₀ (norm_nonneg t) ht10 2
          nlinarith
        linarith [(abs_le.mp (le_trans h1 h2)).1]
      have he_half : (1 / 2 : ℝ) ≤ Real.exp (-(1 / 2 : ℝ)) := by
        rw [Real.exp_neg, le_inv_comm₀ (by norm_num) (Real.exp_pos _)]
        have he : Real.exp 1 < 4 := by linarith [Real.exp_one_lt_d9]
        have hsq : (Real.exp (1 / 2 : ℝ)) ^ 2 = Real.exp 1 := by rw [← Real.exp_nat_mul]; norm_num
        nlinarith [Real.exp_pos (1 / 2 : ℝ)]
      exact le_trans he_half (Real.exp_le_exp.mpr hre_ge)
    rw [le_div_iff₀ ht_pos]
    have hmul := mul_le_mul hexp_ge (norm_θFn_half_add_ge ht10) (by positivity) (by positivity)
    linarith
  have hlim_ge : (1 / 2 : ℝ) ≤ ‖deriv SFn 0‖ := ge_of_tendsto htend hge
  intro h0; rw [h0, norm_zero] at hlim_ge; linarith

private lemma exp_neg_three_fourths_pi_le : Real.exp (-(3 / 4 : ℝ) * Real.pi) ≤ 1 / 9 := by
  have hpow4 : (Real.exp (-(3 / 4 : ℝ) * Real.pi)) ^ 4 = (Real.exp (-Real.pi)) ^ 3 := by
    rw [← Real.exp_nat_mul, ← Real.exp_nat_mul]; congr 1; ring
  have hlt : (Real.exp (-(3 / 4 : ℝ) * Real.pi)) ^ 4 < (1 / 9 : ℝ) ^ 4 := by
    rw [hpow4]
    calc (Real.exp (-Real.pi)) ^ 3 < (1 / 20 : ℝ) ^ 3 :=
          pow_lt_pow_left₀ exp_neg_pi_lt (Real.exp_pos _).le (by norm_num)
      _ < (1 / 9 : ℝ) ^ 4 := by norm_num
  by_contra hgt; push Not at hgt
  have := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 1 / 9) hgt.le 4; linarith

private lemma sinh_ge_self {u : ℝ} (hu : 0 ≤ u) : u ≤ Real.sinh u := by
  have hmono : MonotoneOn (fun x : ℝ => Real.sinh x - x) (Set.Ici 0) :=
    monotoneOn_of_deriv_nonneg (convex_Ici 0) (by fun_prop) (by fun_prop) fun x _ => by
      have hd : HasDerivAt (fun t : ℝ => Real.sinh t - t) (Real.cosh x - 1) x :=
        (Real.hasDerivAt_sinh x).sub (hasDerivAt_id x)
      rw [hd.deriv]; linarith [Real.one_le_cosh x]
  have h0 : (0 : ℝ) ∈ Set.Ici (0 : ℝ) := Set.mem_Ici.mpr le_rfl
  have h1 := hmono h0 hu hu
  simpa [Real.sinh_zero] using h1

private lemma cos_pi_re_im (z : ℂ) :
    (Complex.cos (Real.pi * z)).re = Real.cos (Real.pi * z.re) * Real.cosh (Real.pi * z.im) ∧
    (Complex.cos (Real.pi * z)).im = -Real.sin (Real.pi * z.re) * Real.sinh (Real.pi * z.im) ∧
    ‖Complex.cos (Real.pi * z)‖ ^ 2 = Real.cos (Real.pi * z.re) ^ 2 + Real.sinh (Real.pi * z.im) ^ 2 := by
  have hcos_re : (Complex.cos (Real.pi * z)).re = Real.cos (Real.pi * z.re) * Real.cosh (Real.pi * z.im) := by
    rw [Complex.cos, Real.cosh_eq]
    simp only [Complex.div_ofNat_re, Complex.add_re, Complex.exp_re, Complex.mul_re,
      Complex.mul_im, Complex.neg_re, Complex.neg_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.I_re, Complex.I_im, zero_mul, sub_zero, add_zero, mul_one, mul_zero, zero_sub]
    rw [Real.cos_neg]; ring
  have hcos_im : (Complex.cos (Real.pi * z)).im = -Real.sin (Real.pi * z.re) * Real.sinh (Real.pi * z.im) := by
    rw [Complex.cos, Real.sinh_eq]
    simp only [Complex.div_ofNat_im, Complex.add_im, Complex.exp_im, Complex.mul_re,
      Complex.mul_im, Complex.neg_re, Complex.neg_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.I_re, Complex.I_im, zero_mul, sub_zero, add_zero, mul_one, mul_zero, zero_sub]
    rw [Real.sin_neg]; ring
  refine ⟨hcos_re, hcos_im, ?_⟩
  rw [Complex.sq_norm, Complex.normSq_apply, hcos_re, hcos_im]
  have hsc := Real.sin_sq_add_cos_sq (Real.pi * z.re)
  have hch := Real.cosh_sq_sub_sinh_sq (Real.pi * z.im)
  nlinarith

private lemma θFn_ne_zero_fund_quad {z : ℂ} (hx0 : 0 ≤ z.re) (hx1 : z.re ≤ 1 / 2)
    (hy0 : 0 ≤ z.im) (hy1 : z.im ≤ 1 / 2) (hne : z ≠ 1 / 2) : θFn z ≠ 0 := by
  by_cases hclose : ‖z - 1 / 2‖ ≤ 1 / 10
  · have hge := norm_θFn_half_add_ge hclose
    have hrew : (1 / 2 : ℂ) + (z - 1 / 2) = z := by ring
    rw [hrew] at hge
    intro h0; rw [h0, norm_zero] at hge
    have hpos : 0 < ‖z - 1 / 2‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hne)
    linarith
  · push Not at hclose
    rw [θFn_eq_tsum_cos]
    let g : ℕ → ℂ := fun k => 2 * Complex.exp (-Real.pi * ((k : ℂ) + 1 / 2) ^ 2) *
      Complex.cos ((2 * (k : ℂ) + 1) * Real.pi * z)
    have hg_norm : ∀ k : ℕ, ‖g (k + 1)‖ ≤
        2 * Real.exp (-Real.pi * (((k + 1 : ℕ) : ℝ) + 1 / 2) ^ 2 +
          (2 * ((k + 1 : ℕ) : ℝ) + 1) * Real.pi * z.im) := by
      intro k; dsimp [g]
      rw [norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_exp]
      have hre : (-(Real.pi : ℂ) * (((k + 1 : ℕ) : ℂ) + 1 / 2) ^ 2).re =
          -Real.pi * (((k + 1 : ℕ) : ℝ) + 1 / 2) ^ 2 := by
        rw [show -(Real.pi : ℂ) * (((k + 1 : ℕ) : ℂ) + 1 / 2) ^ 2 =
            (((-Real.pi * (((k + 1 : ℕ) : ℝ) + 1 / 2) ^ 2 : ℝ) : ℂ)) by push_cast; ring,
          Complex.ofReal_re]
      rw [hre]
      have hcos_bd : ‖Complex.cos ((2 * ((k + 1 : ℕ) : ℂ) + 1) * Real.pi * z)‖ ≤
          Real.exp ((2 * ((k + 1 : ℕ) : ℝ) + 1) * Real.pi * z.im) := by
        rw [Complex.cos, neg_mul]
        have him_arg : ((2 * ((k + 1 : ℕ) : ℂ) + 1) * Real.pi * z * Complex.I).re =
            -((2 * ((k + 1 : ℕ) : ℝ) + 1) * Real.pi * z.im) := by
          rw [show (2 * ((k + 1 : ℕ) : ℂ) + 1) * Real.pi * z * Complex.I =
              ((((2 * ((k + 1 : ℕ) : ℝ) + 1) * Real.pi : ℝ) : ℂ) * (z * Complex.I)) by push_cast; ring]
          simp
        have hnn : 0 ≤ (2 * ((k + 1 : ℕ) : ℝ) + 1) * Real.pi * z.im := by positivity
        set M : ℝ := Real.exp ((2 * ((k + 1 : ℕ) : ℝ) + 1) * Real.pi * z.im)
        have h1 : ‖Complex.exp ((2 * ((k + 1 : ℕ) : ℂ) + 1) * Real.pi * z * Complex.I)‖ ≤ M := by
          rw [Complex.norm_exp, him_arg]; exact Real.exp_le_exp.mpr (by linarith)
        have h2 : ‖Complex.exp (-((2 * ((k + 1 : ℕ) : ℂ) + 1) * Real.pi * z * Complex.I))‖ ≤ M := by
          rw [Complex.norm_exp, Complex.neg_re, him_arg, neg_neg]
        calc ‖(Complex.exp ((2 * ((k + 1 : ℕ) : ℂ) + 1) * Real.pi * z * Complex.I) +
              Complex.exp (-((2 * ((k + 1 : ℕ) : ℂ) + 1) * Real.pi * z * Complex.I))) / 2‖
            = ‖Complex.exp ((2 * ((k + 1 : ℕ) : ℂ) + 1) * Real.pi * z * Complex.I) +
              Complex.exp (-((2 * ((k + 1 : ℕ) : ℂ) + 1) * Real.pi * z * Complex.I))‖ / 2 := by
              rw [norm_div, Complex.norm_ofNat]
          _ ≤ (M + M) / 2 := by linarith [norm_add_le (Complex.exp ((2 * ((k + 1 : ℕ) : ℂ) + 1) * Real.pi * z * Complex.I)) (Complex.exp (-((2 * ((k + 1 : ℕ) : ℂ) + 1) * Real.pi * z * Complex.I)))]
          _ = M := by ring
      calc 2 * Real.exp (-Real.pi * (((k + 1 : ℕ) : ℝ) + 1 / 2) ^ 2) *
            ‖Complex.cos ((2 * ((k + 1 : ℕ) : ℂ) + 1) * Real.pi * z)‖
          ≤ 2 * Real.exp (-Real.pi * (((k + 1 : ℕ) : ℝ) + 1 / 2) ^ 2) *
            Real.exp ((2 * ((k + 1 : ℕ) : ℝ) + 1) * Real.pi * z.im) :=
            mul_le_mul_of_nonneg_left hcos_bd (by positivity)
        _ = 2 * Real.exp (-Real.pi * (((k + 1 : ℕ) : ℝ) + 1 / 2) ^ 2 +
            (2 * ((k + 1 : ℕ) : ℝ) + 1) * Real.pi * z.im) := by rw [mul_assoc, ← Real.exp_add]
    have hg_step9 : ∀ k : ℕ, ‖g (k + 1)‖ ≤ 2 * (1 / 9 : ℝ) ^ (k + 1) := by
      intro k
      refine le_trans (hg_norm k) (mul_le_mul_of_nonneg_left ?_ (by norm_num))
      have harg : -Real.pi * (((k + 1 : ℕ) : ℝ) + 1 / 2) ^ 2 +
          (2 * ((k + 1 : ℕ) : ℝ) + 1) * Real.pi * z.im ≤ -(3 / 4 : ℝ) * Real.pi * ((k + 1 : ℕ) : ℝ) := by
        have h1 : (2 * ((k + 1 : ℕ) : ℝ) + 1) * Real.pi * z.im ≤
            (2 * ((k + 1 : ℕ) : ℝ) + 1) * Real.pi * (1 / 2) :=
          mul_le_mul_of_nonneg_left hy1 (by positivity)
        have hpoly : (3 / 4 : ℝ) * ((k + 1 : ℕ) : ℝ) + (2 * ((k + 1 : ℕ) : ℝ) + 1) * (1 / 2) ≤
            (((k + 1 : ℕ) : ℝ) + 1 / 2) ^ 2 := by
          have hk : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
          push_cast; nlinarith
        nlinarith [Real.pi_pos, h1, hpoly]
      calc Real.exp _ ≤ Real.exp (-(3 / 4 : ℝ) * Real.pi * ((k + 1 : ℕ) : ℝ)) := Real.exp_le_exp.mpr harg
        _ = (Real.exp (-(3 / 4 : ℝ) * Real.pi)) ^ (k + 1) := by rw [mul_comm, Real.exp_nat_mul]
        _ ≤ (1 / 9 : ℝ) ^ (k + 1) := pow_le_pow_left₀ (Real.exp_pos _).le exp_neg_three_fourths_pi_le _
    have hgeom9 : Summable (fun k : ℕ => 2 * (1 / 9 : ℝ) ^ (k + 1)) :=
      (((summable_geometric_of_lt_one (r := (1 / 9 : ℝ)) (by norm_num) (by norm_num)).mul_left (1 / 9 : ℝ)).congr
        fun k => by rw [pow_succ']).mul_left 2
    have hg_sum_tail : Summable (fun k : ℕ => ‖g (k + 1)‖) :=
      Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hg_step9 hgeom9
    have hg_sum : Summable g := ((summable_nat_add_iff (f := fun k => ‖g k‖) 1).mp hg_sum_tail).of_norm
    change ∑' k : ℕ, g k ≠ 0
    rw [Summable.tsum_eq_zero_add hg_sum]
    have hg0_norm : ‖g 0‖ = 2 * Real.exp (-Real.pi / 4) * ‖Complex.cos (Real.pi * z)‖ := by
      dsimp [g]
      simp only [Nat.cast_zero, mul_zero, zero_add, one_mul, norm_mul, Complex.norm_ofNat, Complex.norm_exp]
      congr 2
      rw [show -(Real.pi : ℂ) * (1 / 2 : ℂ) ^ 2 = ((-Real.pi / 4 : ℝ) : ℂ) by push_cast; ring,
        Complex.ofReal_re]
    obtain ⟨hcos_re, _, hnorm_sq⟩ := cos_pi_re_im z
    have hsinh_ge : Real.pi * z.im ≤ Real.sinh (Real.pi * z.im) :=
      sinh_ge_self (mul_nonneg Real.pi_pos.le hy0)
    by_cases hy4 : z.im ≤ 1 / 4
    · have htail_small : ‖∑' k : ℕ, g (k + 1)‖ ≤ 1 / 20 := by
        have hstep : ∀ k : ℕ, ‖g (k + 1)‖ ≤ 2 * (1 / 20 : ℝ) ^ (k + 1) * (1 / 4 : ℝ) := by
          intro k; refine le_trans (hg_norm k) ?_
          have harg : -Real.pi * (((k + 1 : ℕ) : ℝ) + 1 / 2) ^ 2 +
              (2 * ((k + 1 : ℕ) : ℝ) + 1) * Real.pi * z.im ≤
              -Real.pi * ((k + 1 : ℕ) : ℝ) + (-Real.pi / 2) := by
            have h1 : (2 * ((k + 1 : ℕ) : ℝ) + 1) * Real.pi * z.im ≤
                (2 * ((k + 1 : ℕ) : ℝ) + 1) * Real.pi * (1 / 4) :=
              mul_le_mul_of_nonneg_left hy4 (by positivity)
            have hpoly : ((k + 1 : ℕ) : ℝ) + 1 / 2 + (2 * ((k + 1 : ℕ) : ℝ) + 1) * (1 / 4) ≤
                (((k + 1 : ℕ) : ℝ) + 1 / 2) ^ 2 := by
              have hk : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
              push_cast; nlinarith
            nlinarith [Real.pi_pos, h1, hpoly]
          have hehalf : Real.exp (-Real.pi / 2) ≤ 1 / 4 := by
            have hsq : (Real.exp (-Real.pi / 2)) ^ 2 = Real.exp (-Real.pi) := by
              rw [← Real.exp_nat_mul]; congr 1; ring
            nlinarith [Real.exp_pos (-Real.pi / 2), exp_neg_pi_lt]
          calc 2 * Real.exp _ ≤ 2 * Real.exp (-Real.pi * ((k + 1 : ℕ) : ℝ) + (-Real.pi / 2)) :=
                mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr harg) (by norm_num)
            _ = 2 * ((Real.exp (-Real.pi)) ^ (k + 1) * Real.exp (-Real.pi / 2)) := by
                rw [Real.exp_add, mul_comm (-Real.pi), Real.exp_nat_mul]
            _ ≤ 2 * ((1 / 20 : ℝ) ^ (k + 1) * (1 / 4 : ℝ)) :=
                mul_le_mul_of_nonneg_left (mul_le_mul (pow_le_pow_left₀ (Real.exp_pos _).le exp_neg_pi_lt.le _)
                  hehalf (Real.exp_pos _).le (by positivity)) (by norm_num)
            _ = 2 * (1 / 20 : ℝ) ^ (k + 1) * (1 / 4 : ℝ) := by ring
        have hgeom : Summable (fun k : ℕ => 2 * (1 / 20 : ℝ) ^ (k + 1) * (1 / 4 : ℝ)) :=
          ((((summable_geometric_of_lt_one (r := (1 / 20 : ℝ)) (by norm_num) (by norm_num)).mul_left (1 / 20 : ℝ)).congr
            fun k => by rw [pow_succ']).mul_left 2).mul_right (1 / 4 : ℝ)
        have hgeom_val : ∑' k : ℕ, 2 * (1 / 20 : ℝ) ^ (k + 1) * (1 / 4 : ℝ) = 1 / 38 := by
          have h1 : (fun k : ℕ => 2 * (1 / 20 : ℝ) ^ (k + 1) * (1 / 4 : ℝ)) =
              (fun k : ℕ => (1 / 40 : ℝ) * (1 / 20 : ℝ) ^ k) := by ext k; rw [pow_succ']; ring
          rw [h1, tsum_mul_left, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]; norm_num
        calc ‖∑' k : ℕ, g (k + 1)‖ ≤ ∑' k : ℕ, ‖g (k + 1)‖ := norm_tsum_le_tsum_norm hg_sum_tail
          _ ≤ ∑' k : ℕ, 2 * (1 / 20 : ℝ) ^ (k + 1) * (1 / 4 : ℝ) := Summable.tsum_le_tsum hstep hg_sum_tail hgeom
          _ = 1 / 38 := hgeom_val
          _ ≤ 1 / 20 := by norm_num
      have hsq_gt : (1 / 100 : ℝ) < (1 / 2 - z.re) ^ 2 + z.im ^ 2 := by
        have h1 : ‖z - 1 / 2‖ ^ 2 = (1 / 2 - z.re) ^ 2 + z.im ^ 2 := by
          rw [Complex.sq_norm, Complex.normSq_apply]
          simp only [Complex.sub_re, Complex.sub_im, Complex.div_ofNat_re, Complex.div_ofNat_im,
            Complex.one_re, Complex.one_im]; ring
        have h2 : (1 / 10 : ℝ) ^ 2 < ‖z - 1 / 2‖ ^ 2 := pow_lt_pow_left₀ hclose (by norm_num) (by norm_num)
        linarith
      have hcos_ge : (1 / 8 : ℝ) ≤ ‖Complex.cos (Real.pi * z)‖ := by
        by_cases hx_far : 1 / 15 ≤ 1 / 2 - z.re
        · have hre_ge : (1 / 8 : ℝ) ≤ Real.cos (Real.pi * z.re) := by
            have h1 : Real.cos (Real.pi * z.re) = Real.sin (Real.pi * (1 / 2 - z.re)) := by
              rw [show Real.pi * (1 / 2 - z.re) = Real.pi / 2 - Real.pi * z.re by ring,
                Real.sin_pi_div_two_sub]
            rw [h1]
            have hsin_lb := Real.mul_le_sin (by nlinarith [Real.pi_pos] : 0 ≤ Real.pi * (1 / 2 - z.re))
              (by nlinarith [Real.pi_pos] : Real.pi * (1 / 2 - z.re) ≤ Real.pi / 2)
            have : (1 / 8 : ℝ) ≤ (2 / Real.pi) * (Real.pi * (1 / 2 - z.re)) := by
              field_simp [Real.pi_pos.ne']; linarith
            linarith
          have hcosh : (1 : ℝ) ≤ Real.cosh (Real.pi * z.im) := Real.one_le_cosh _
          have hre_norm := Complex.re_le_norm (Complex.cos (Real.pi * z))
          rw [hcos_re] at hre_norm; nlinarith
        · push Not at hx_far
          have hy_far : 1 / 15 ≤ z.im := by nlinarith
          have hpi3 : (3 : ℝ) < Real.pi := Real.pi_gt_three
          have hge15 : (1 / 5 : ℝ) ≤ Real.sinh (Real.pi * z.im) := by nlinarith
          nlinarith [norm_nonneg (Complex.cos (Real.pi * z)), sq_nonneg (Real.cos (Real.pi * z.re))]
      have hg0_ge : (1 / 10 : ℝ) ≤ ‖g 0‖ := by
        rw [hg0_norm]; have h1 := exp_neg_pi_div_four_ge
        nlinarith [Real.exp_pos (-Real.pi / 4), norm_nonneg (Complex.cos (Real.pi * z))]
      intro h0
      have htri := norm_sub_norm_le (g 0) (-(∑' k : ℕ, g (k + 1)))
      simp only [sub_neg_eq_add, h0, norm_zero, norm_neg] at htri; linarith
    · push Not at hy4
      have htail_small : ‖∑' k : ℕ, g (k + 1)‖ ≤ 1 / 4 := by
        have hgeom_val : ∑' k : ℕ, 2 * (1 / 9 : ℝ) ^ (k + 1) = 1 / 4 := by
          have h1 : (fun k : ℕ => 2 * (1 / 9 : ℝ) ^ (k + 1)) =
              (fun k : ℕ => (2 / 9 : ℝ) * (1 / 9 : ℝ) ^ k) := by ext k; rw [pow_succ']; ring
          rw [h1, tsum_mul_left, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]; norm_num
        calc ‖∑' k : ℕ, g (k + 1)‖ ≤ ∑' k : ℕ, ‖g (k + 1)‖ := norm_tsum_le_tsum_norm hg_sum_tail
          _ ≤ ∑' k : ℕ, 2 * (1 / 9 : ℝ) ^ (k + 1) := Summable.tsum_le_tsum hg_step9 hg_sum_tail hgeom9
          _ = 1 / 4 := hgeom_val
      have hcos_ge : (3 / 4 : ℝ) ≤ ‖Complex.cos (Real.pi * z)‖ := by
        have hpi3 : (3 : ℝ) < Real.pi := Real.pi_gt_three
        have hge : (3 / 4 : ℝ) ≤ Real.sinh (Real.pi * z.im) := by nlinarith
        nlinarith [norm_nonneg (Complex.cos (Real.pi * z)), sq_nonneg (Real.cos (Real.pi * z.re))]
      have hg0_ge : (1 / 2 : ℝ) ≤ ‖g 0‖ := by
        rw [hg0_norm]; have h1 := exp_neg_pi_div_four_ge
        nlinarith [Real.exp_pos (-Real.pi / 4), norm_nonneg (Complex.cos (Real.pi * z))]
      intro h0
      have htri := norm_sub_norm_le (g 0) (-(∑' k : ℕ, g (k + 1)))
      simp only [sub_neg_eq_add, h0, norm_zero, norm_neg] at htri; linarith

private lemma θFn_ne_zero_of_not_half_lattice {z : ℂ}
    (h : ∀ a b₀ : ℤ, z ≠ (a : ℂ) + (b₀ : ℂ) * Complex.I + 1 / 2) : θFn z ≠ 0 := by
  set a : ℤ := ⌊z.re + 1 / 2⌋
  set b₀ : ℤ := ⌊z.im + 1 / 2⌋
  set w : ℂ := z - ((a : ℂ) + (b₀ : ℂ) * Complex.I)
  have hz_eq : z = (a : ℂ) + (b₀ : ℂ) * Complex.I + w := by dsimp [w]; ring
  have hw_re : |w.re| ≤ 1 / 2 := by
    have : w.re = z.re - (a : ℝ) := by dsimp [w]; simp
    rw [this, abs_le]
    constructor <;> linarith [Int.floor_le (z.re + 1 / 2), Int.lt_floor_add_one (z.re + 1 / 2)]
  have hw_im : |w.im| ≤ 1 / 2 := by
    have : w.im = z.im - (b₀ : ℝ) := by dsimp [w]; simp
    rw [this, abs_le]
    constructor <;> linarith [Int.floor_le (z.im + 1 / 2), Int.lt_floor_add_one (z.im + 1 / 2)]
  have hw_ne_pos : w ≠ 1 / 2 := fun hw => h a b₀ (by rw [hz_eq, hw])
  have hw_ne_neg : w ≠ -(1 / 2 : ℂ) := fun hw => h (a - 1) b₀ (by rw [hz_eq, hw]; push_cast; ring)
  rw [hz_eq, θFn_shift]
  refine mul_ne_zero (mul_ne_zero (zpow_ne_zero a (by norm_num)) (Complex.exp_ne_zero _)) ?_
  have h1 : ∀ u : ℂ, |u.re| ≤ 1 / 2 → |u.im| ≤ 1 / 2 → u ≠ 1 / 2 → u ≠ -(1 / 2 : ℂ) → θFn u ≠ 0 := by
    intro u hure huim hune1 hune2
    by_cases hre0 : 0 ≤ u.re
    · by_cases him0 : 0 ≤ u.im
      · exact θFn_ne_zero_fund_quad hre0 (abs_le.mp hure).2 him0 (abs_le.mp huim).2 hune1
      · push Not at him0
        have hhalf : starRingEnd ℂ (1 / 2 : ℂ) = 1 / 2 := by simp [map_ofNat]
        have hconj_ne : starRingEnd ℂ u ≠ 1 / 2 := by
          intro hc; apply hune1
          have := congrArg (starRingEnd ℂ) hc
          rwa [starRingEnd_self_apply, hhalf] at this
        have hne_c := θFn_ne_zero_fund_quad (z := starRingEnd ℂ u) (by simpa using hre0)
          (by simpa using (abs_le.mp hure).2) (by simp; linarith)
          (by simp; linarith [(abs_le.mp huim).1]) hconj_ne
        intro h0; apply hne_c; rw [← θFn_conj, h0, map_zero]
    · push Not at hre0
      have hneg_ne1 : -u ≠ 1 / 2 := by intro hc; apply hune2; linear_combination -hc
      by_cases him0 : 0 ≤ (-u).im
      · rw [← θFn_neg]
        exact θFn_ne_zero_fund_quad (z := -u) (by simp; linarith) (by simp; linarith [(abs_le.mp hure).1])
          him0 (by simp; linarith [(abs_le.mp huim).1]) hneg_ne1
      · push Not at him0
        have hhalf : starRingEnd ℂ (1 / 2 : ℂ) = 1 / 2 := by simp [map_ofNat]
        have hconj_ne : starRingEnd ℂ (-u) ≠ 1 / 2 := by
          intro hc; apply hneg_ne1
          have := congrArg (starRingEnd ℂ) hc
          rwa [starRingEnd_self_apply, hhalf] at this
        have hne_c := θFn_ne_zero_fund_quad (z := starRingEnd ℂ (-u)) (by simp; linarith)
          (by simp; linarith [(abs_le.mp hure).1])
          (by simp at him0 ⊢; linarith) (by simp; linarith [(abs_le.mp huim).2]) hconj_ne
        intro h0; apply hne_c; rw [← θFn_conj, θFn_neg, h0, map_zero]
  exact h1 w hw_re hw_im hw_ne_pos hw_ne_neg

private lemma θFn_ne_zero_of_norm_lt_half {z : ℂ} (hz : ‖z‖ < 1 / 2) : θFn z ≠ 0 := by
  refine θFn_ne_zero_of_not_half_lattice fun a b₀ h => ?_
  have hre : z.re = (a : ℝ) + 1 / 2 := by
    have := congrArg Complex.re h; simpa using this
  have hre_abs : |z.re| < 1 / 2 := lt_of_le_of_lt (Complex.abs_re_le_norm z) hz
  rw [hre] at hre_abs
  have ha1 : (a : ℝ) < 0 := by linarith [(abs_lt.mp hre_abs).2]
  have ha2 : (-1 : ℝ) < (a : ℝ) := by linarith [(abs_lt.mp hre_abs).1]
  have ha1' : a < 0 := by exact_mod_cast ha1
  have ha2' : -1 < a := by exact_mod_cast ha2
  omega

private lemma SFn_mul_I (t : ℂ) : SFn (Complex.I * t) = Complex.I * SFn t := by
  dsimp [SFn, θFn]
  have hfe := jacobiTheta₂_functional_equation (1 / 2 + Complex.I * t + Complex.I / 2) Complex.I
  have h1 : (-Complex.I * Complex.I : ℂ) = 1 := by rw [neg_mul, Complex.I_mul_I, neg_neg]
  have h2 : (-1 / Complex.I : ℂ) = Complex.I := by
    rw [div_eq_iff Complex.I_ne_zero, Complex.I_mul_I]
  have h3 : (1 / 2 + Complex.I * t + Complex.I / 2) / Complex.I =
      (1 / 2 + t + Complex.I / 2) - Complex.I := by
    rw [div_eq_iff Complex.I_ne_zero]; ring_nf; rw [Complex.I_sq]; ring
  rw [h1, Complex.one_cpow, div_one, one_mul, h2, h3] at hfe
  have hshift := jacobiTheta₂_add_left' ((1 / 2 + t + Complex.I / 2) - Complex.I) Complex.I
  rw [sub_add_cancel] at hshift
  have hexp_s : -↑Real.pi * Complex.I * (Complex.I + 2 * (1 / 2 + t + Complex.I / 2 - Complex.I)) =
      -(2 * Real.pi * Complex.I * t + Real.pi * Complex.I) := by
    ring
  rw [hexp_s] at hshift
  have hjt_sub : jacobiTheta₂ (1 / 2 + t + Complex.I / 2 - Complex.I) Complex.I =
      Complex.exp (2 * Real.pi * Complex.I * t + Real.pi * Complex.I) *
        jacobiTheta₂ (1 / 2 + t + Complex.I / 2) Complex.I := by
    rw [hshift, ← mul_assoc, ← Complex.exp_add, add_neg_cancel, Complex.exp_zero, one_mul]
  rw [hjt_sub] at hfe
  rw [hfe]
  have hI_eq : Complex.I = Complex.exp (Real.pi * Complex.I / 2) := by
    rw [mul_div_right_comm, Complex.exp_pi_div_two_mul_I]
  have hrhs_rew : Complex.I * (Complex.exp (Real.pi * t ^ 2 / 2) *
      (Complex.exp (Real.pi * Complex.I * (1 / 2 + t) - Real.pi / 4) *
        jacobiTheta₂ (1 / 2 + t + Complex.I / 2) Complex.I)) =
      Complex.exp (Real.pi * Complex.I / 2) * (Complex.exp (Real.pi * t ^ 2 / 2) *
      (Complex.exp (Real.pi * Complex.I * (1 / 2 + t) - Real.pi / 4) *
        jacobiTheta₂ (1 / 2 + t + Complex.I / 2) Complex.I)) := by
    rw [← hI_eq]
  rw [hrhs_rew]
  simp only [← mul_assoc, ← Complex.exp_add]
  congr 2
  field_simp [Complex.I_ne_zero]
  ring_nf; rw [Complex.I_sq]; ring

private lemma PFn_diff_of_ne {z : ℂ} (hθ : θFn z ≠ 0) : DifferentiableAt ℂ PFn z := by
  have h0 := differentiable_θFn z
  have h1 := differentiable_θFn.deriv z
  have h2 := differentiable_θFn.deriv.deriv z
  change DifferentiableAt ℂ (fun w => -(1 / 4 : ℂ) * (Real.pi + (deriv (deriv θFn) w * θFn w - deriv θFn w ^ 2) / θFn w ^ 2)) z
  refine (differentiableAt_const _).mul ((differentiableAt_const _).add ?_)
  exact ((h2.mul h0).sub (h1.pow 2)).div (h0.pow 2) (pow_ne_zero 2 hθ)

private lemma PFn_laurent_at_half :
    ∃ (r₀ : ℝ) (c₂ : ℂ) (Q : ℂ → ℂ),
      0 < r₀ ∧ r₀ ≤ 1 / 4 ∧
      DifferentiableOn ℂ Q (ball 0 r₀) ∧
      (∀ t ∈ ball (0 : ℂ) r₀, t ≠ 0 → PFn (1 / 2 + t) = 1 / (4 * t ^ 2) + Q t) ∧
      Filter.Tendsto (fun t : ℂ =>
        (deriv PFn (1 / 2 + t)) ^ 2 - 16 * PFn (1 / 2 + t) ^ 3 + 20 * c₂ * PFn (1 / 2 + t))
        (nhdsWithin 0 {(0 : ℂ)}ᶜ) (nhds 0) := by
  let g : ℂ → ℂ := dslope SFn 0
  have hg_diff : Differentiable ℂ g :=
    differentiableOn_univ.mp ((Complex.differentiableOn_dslope (s := Set.univ) Filter.univ_mem).mpr
      differentiable_SFn.differentiableOn)
  have hSF0 : SFn 0 = 0 := by dsimp [SFn]; rw [add_zero, θFn_half_zero, mul_zero]
  have hg0 : g 0 = deriv SFn 0 := dslope_same SFn 0
  have hg0_ne : g 0 ≠ 0 := by rw [hg0]; exact deriv_SFn_zero_ne
  have hSF_eq : ∀ t : ℂ, SFn t = t * g t := fun t => by
    simpa [hSF0, smul_eq_mul] using (sub_smul_dslope SFn 0 t).symm
  have hg_mul_I : ∀ t : ℂ, g (Complex.I * t) = g t := by
    intro t; by_cases ht : t = 0
    · subst ht; simp
    · have h1 : Complex.I * t * g (Complex.I * t) = Complex.I * t * g t := by
        rw [← hSF_eq (Complex.I * t), SFn_mul_I, hSF_eq t]; ring
      exact mul_left_cancel₀ (mul_ne_zero Complex.I_ne_zero ht) h1
  obtain ⟨r₁, hr₁_pos, hr₁⟩ := Metric.isOpen_iff.mp
    (hg_diff.continuous.isOpen_preimage _ isOpen_ne) 0 hg0_ne
  set r₀ : ℝ := min r₁ (1 / 4)
  have hr₀_pos : 0 < r₀ := lt_min hr₁_pos (by norm_num)
  have hg_ne_ball : ∀ t ∈ ball (0 : ℂ) r₀, g t ≠ 0 := fun t ht =>
    hr₁ (Metric.ball_subset_ball (min_le_left _ _) ht)
  let logDerivG : ℂ → ℂ := fun t => deriv g t / g t
  have hlogG_diff : DifferentiableOn ℂ logDerivG (ball 0 r₀) :=
    hg_diff.deriv.differentiableOn.div hg_diff.differentiableOn hg_ne_ball
  let Q : ℂ → ℂ := fun t => -(1 / 4 : ℂ) * deriv logDerivG t
  have hQ_diff : DifferentiableOn ℂ Q (ball 0 r₀) :=
    (differentiableOn_const _).mul (hlogG_diff.deriv isOpen_ball)
  have hθ_ne_punct : ∀ t ∈ ball (0 : ℂ) r₀, t ≠ 0 → θFn (1 / 2 + t) ≠ 0 := by
    intro t ht ht0
    have ht4 : ‖t‖ < 1 / 4 := lt_of_lt_of_le (by rw [Metric.mem_ball, dist_zero_right] at ht; exact ht) (min_le_right _ _)
    refine θFn_ne_zero_of_not_half_lattice fun a b₀ h => ?_
    have hsub : t = (a : ℂ) + (b₀ : ℂ) * Complex.I := by linear_combination h
    have hnorm_sq : ‖t‖ ^ 2 = (a : ℝ) ^ 2 + (b₀ : ℝ) ^ 2 := by
      rw [hsub, Complex.sq_norm, Complex.normSq_apply]; simp [sq]
    have hlt1 : (a : ℝ) ^ 2 + (b₀ : ℝ) ^ 2 < 1 := by nlinarith [norm_nonneg t]
    have ha0 : a = 0 := by
      by_contra ha
      have ha_sq : (1 : ℤ) ≤ a ^ 2 := by
        have : a ≤ -1 ∨ 1 ≤ a := by omega
        rcases this with h | h <;> nlinarith
      have : (1 : ℝ) ≤ (a : ℝ) ^ 2 := by exact_mod_cast ha_sq
      nlinarith [sq_nonneg (b₀ : ℝ)]
    have hb0 : b₀ = 0 := by
      by_contra hb
      have hb_sq : (1 : ℤ) ≤ b₀ ^ 2 := by
        have : b₀ ≤ -1 ∨ 1 ≤ b₀ := by omega
        rcases this with h | h <;> nlinarith
      have : (1 : ℝ) ≤ (b₀ : ℝ) ^ 2 := by exact_mod_cast hb_sq
      nlinarith [sq_nonneg (a : ℝ)]
    rw [ha0, hb0] at hsub; simp at hsub; exact ht0 hsub
  have hP_eq : ∀ t ∈ ball (0 : ℂ) r₀, t ≠ 0 → PFn (1 / 2 + t) = 1 / (4 * t ^ 2) + Q t := by
    intro t ht ht0
    have hθ_ne := hθ_ne_punct t ht ht0
    have hU : IsOpen ((ball (0 : ℂ) r₀ ∩ {(0 : ℂ)}ᶜ) ∩ (fun w => θFn (1 / 2 + w)) ⁻¹' {(0 : ℂ)}ᶜ) :=
      (isOpen_ball.inter isOpen_ne).inter
        ((differentiable_θFn.continuous.comp (continuous_const.add continuous_id)).isOpen_preimage _ isOpen_ne)
    have hlog_eq : (fun w => Real.pi * w + deriv θFn (1 / 2 + w) / θFn (1 / 2 + w)) =ᶠ[nhds t]
        (fun w => 1 / w + logDerivG w) := by
      filter_upwards [hU.mem_nhds ⟨⟨ht, ht0⟩, hθ_ne⟩] with w ⟨⟨hw_b, hw0⟩, hwθ⟩
      have hw0' : w ≠ 0 := hw0
      have hwθ' : θFn (1 / 2 + w) ≠ 0 := hwθ
      have hd1 : HasDerivAt SFn (Complex.exp (Real.pi * w ^ 2 / 2) *
          (Real.pi * w * θFn (1 / 2 + w) + deriv θFn (1 / 2 + w))) w := by
        have hA : HasDerivAt (fun u => Complex.exp (Real.pi * u ^ 2 / 2))
            (Complex.exp (Real.pi * w ^ 2 / 2) * (Real.pi * w)) w := by
          have hlin : HasDerivAt (fun u : ℂ => Real.pi * u ^ 2 / 2) (Real.pi * w) w := by
            have h0 := ((hasDerivAt_pow 2 w).const_mul (Real.pi : ℂ)).div_const 2
            have heq : (Real.pi : ℂ) * (((2 : ℕ) : ℂ) * w ^ (2 - 1)) / 2 = Real.pi * w := by push_cast; ring
            rwa [heq] at h0
          simpa [mul_comm] using hlin.cexp
        have hB : HasDerivAt (fun u => θFn (1 / 2 + u)) (deriv θFn (1 / 2 + w)) w := by
          have hc := (differentiable_θFn (1 / 2 + w)).hasDerivAt.comp w ((hasDerivAt_id w).const_add (1 / 2 : ℂ))
          rw [mul_one] at hc; exact hc
        have hm := hA.mul hB
        have heq : Complex.exp (Real.pi * w ^ 2 / 2) * (Real.pi * w) * θFn (1 / 2 + w) +
            Complex.exp (Real.pi * w ^ 2 / 2) * deriv θFn (1 / 2 + w) =
            Complex.exp (Real.pi * w ^ 2 / 2) * (Real.pi * w * θFn (1 / 2 + w) + deriv θFn (1 / 2 + w)) := by ring
        rwa [heq] at hm
      have hd2 : HasDerivAt SFn (g w + w * deriv g w) w := by
        have hfun : SFn = fun u => u * g u := funext hSF_eq
        rw [hfun]
        have hm := (hasDerivAt_id w).mul (hg_diff w).hasDerivAt
        rw [one_mul] at hm
        exact hm
      have hS1 : deriv SFn w / SFn w = Real.pi * w + deriv θFn (1 / 2 + w) / θFn (1 / 2 + w) := by
        rw [hd1.deriv]; dsimp [SFn]
        rw [mul_div_mul_left _ _ (Complex.exp_ne_zero _), add_div, mul_div_cancel_right₀ _ hwθ']
      have hS2 : deriv SFn w / SFn w = 1 / w + logDerivG w := by
        rw [hd2.deriv, hSF_eq w]; dsimp [logDerivG]; field_simp [hw0', hg_ne_ball w hw_b]
      rw [← hS1, hS2]
    have hd_lhs : HasDerivAt (fun w => Real.pi * w + deriv θFn (1 / 2 + w) / θFn (1 / 2 + w))
        (-4 * PFn (1 / 2 + t)) t := by
      have h1 : HasDerivAt (fun w : ℂ => (Real.pi : ℂ) * w) (Real.pi : ℂ) t := by
        have h0 := (hasDerivAt_id t).const_mul (Real.pi : ℂ)
        rw [mul_one] at h0; exact h0
      have h2 : HasDerivAt (fun w => deriv θFn (1 / 2 + w)) (deriv (deriv θFn) (1 / 2 + t)) t := by
        have hc := (differentiable_θFn.deriv (1 / 2 + t)).hasDerivAt.comp t ((hasDerivAt_id t).const_add (1 / 2 : ℂ))
        rw [mul_one] at hc; exact hc
      have h3 : HasDerivAt (fun w => θFn (1 / 2 + w)) (deriv θFn (1 / 2 + t)) t := by
        have hc := (differentiable_θFn (1 / 2 + t)).hasDerivAt.comp t ((hasDerivAt_id t).const_add (1 / 2 : ℂ))
        rw [mul_one] at hc; exact hc
      have h4 := h1.add (h2.div h3 hθ_ne)
      have heq : (Real.pi : ℂ) + (deriv (deriv θFn) (1 / 2 + t) * θFn (1 / 2 + t) -
          deriv θFn (1 / 2 + t) * deriv θFn (1 / 2 + t)) / θFn (1 / 2 + t) ^ 2 = -4 * PFn (1 / 2 + t) := by
        dsimp [PFn]; ring
      rwa [heq] at h4
    have hd_rhs : HasDerivAt (fun w => 1 / w + logDerivG w) (-1 / t ^ 2 + deriv logDerivG t) t :=
      (by simpa [one_div, neg_div] using hasDerivAt_inv ht0 : HasDerivAt (fun w : ℂ => 1 / w) (-1 / t ^ 2) t).add
        (hlogG_diff.differentiableAt (isOpen_ball.mem_nhds ht)).hasDerivAt
    have hdeq := (hd_lhs.congr_of_eventuallyEq hlog_eq.symm).unique hd_rhs
    dsimp [Q]; linear_combination -(1 / 4 : ℂ) * hdeq
  have hQ_mul_I : ∀ t ∈ ball (0 : ℂ) r₀, Q (Complex.I * t) = -Q t := by
    have hlogG_I : ∀ t ∈ ball (0 : ℂ) r₀, logDerivG (Complex.I * t) = -Complex.I * logDerivG t := by
      intro t ht
      have hd1 : HasDerivAt (fun w => g (Complex.I * w)) (deriv g (Complex.I * t) * Complex.I) t := by
        have hc := (hg_diff (Complex.I * t)).hasDerivAt.comp t ((hasDerivAt_id t).const_mul Complex.I)
        rw [mul_one] at hc; exact hc
      have hfun : (fun w => g (Complex.I * w)) = g := funext hg_mul_I
      rw [hfun] at hd1
      have heq := hd1.unique (hg_diff t).hasDerivAt
      dsimp [logDerivG]; rw [hg_mul_I t]
      have hdg : deriv g (Complex.I * t) = -Complex.I * deriv g t := by
        apply mul_right_cancel₀ Complex.I_ne_zero
        rw [heq]; ring_nf; rw [Complex.I_sq]; ring
      rw [hdg]; ring
    intro t ht
    have htI : Complex.I * t ∈ ball (0 : ℂ) r₀ := by simpa [Metric.mem_ball, norm_mul] using ht
    have hd1 : HasDerivAt (fun w => logDerivG (Complex.I * w)) (deriv logDerivG (Complex.I * t) * Complex.I) t := by
      have hc := (hlogG_diff.differentiableAt (isOpen_ball.mem_nhds htI)).hasDerivAt.comp t
        ((hasDerivAt_id t).const_mul Complex.I)
      rw [mul_one] at hc; exact hc
    have hd2 : HasDerivAt (fun w => -Complex.I * logDerivG w) (-Complex.I * deriv logDerivG t) t :=
      (hlogG_diff.differentiableAt (isOpen_ball.mem_nhds ht)).hasDerivAt.const_mul (-Complex.I)
    have hev : (fun w => logDerivG (Complex.I * w)) =ᶠ[nhds t] (fun w => -Complex.I * logDerivG w) := by
      filter_upwards [isOpen_ball.mem_nhds ht] with w hw; exact hlogG_I w hw
    have heq := (hd1.congr_of_eventuallyEq hev.symm).unique hd2
    have hd_eq : deriv logDerivG (Complex.I * t) = -deriv logDerivG t := by
      apply mul_right_cancel₀ Complex.I_ne_zero
      rw [heq]; ring
    dsimp [Q]; rw [hd_eq]; ring
  set r₂ : ℝ := r₀ / 2
  have hr₂_pos : 0 < r₂ := by positivity
  let Rnn : NNReal := ⟨r₂, hr₂_pos.le⟩
  have hQ_fp : HasFPowerSeriesOnBall Q (cauchyPowerSeries Q 0 Rnn) 0 (Rnn : ENNReal) :=
    (hQ_diff.mono (Metric.closedBall_subset_ball (by change r₀ / 2 < r₀; linarith))).hasFPowerSeriesOnBall hr₂_pos
  let qCoeff : ℕ → ℂ := fun n => cauchyPowerSeries Q 0 Rnn n (fun _ => 1)
  have hiter_I_all : ∀ n : ℕ, ∀ z ∈ ball (0 : ℂ) r₀,
      iteratedDeriv n (fun w => Q (Complex.I * w)) z = Complex.I ^ n * iteratedDeriv n Q (Complex.I * z) := by
    intro n
    induction n with
    | zero => intro z _; simp
    | succ m ih =>
      intro z hz
      rw [iteratedDeriv_succ, iteratedDeriv_succ]
      have hzI : Complex.I * z ∈ ball (0 : ℂ) r₀ := by simpa [Metric.mem_ball, norm_mul] using hz
      have hdiff_m : DifferentiableOn ℂ (iteratedDeriv m Q) (ball 0 r₀) := by
        clear ih
        induction m with
        | zero => simpa using hQ_diff
        | succ k ihk => rw [iteratedDeriv_succ]; exact ihk.deriv isOpen_ball
      have hev_m : iteratedDeriv m (fun w => Q (Complex.I * w)) =ᶠ[nhds z]
          (fun w => Complex.I ^ m * iteratedDeriv m Q (Complex.I * w)) := by
        filter_upwards [isOpen_ball.mem_nhds hz] with w hw; exact ih w hw
      have hd1 : HasDerivAt (fun w => Complex.I ^ m * iteratedDeriv m Q (Complex.I * w))
          (Complex.I ^ m * (deriv (iteratedDeriv m Q) (Complex.I * z) * Complex.I)) z := by
        have hc := (hdiff_m.differentiableAt (isOpen_ball.mem_nhds hzI)).hasDerivAt.comp z
          ((hasDerivAt_id z).const_mul Complex.I)
        rw [mul_one] at hc
        exact hc.const_mul (Complex.I ^ m)
      rw [hev_m.deriv_eq, hd1.deriv, pow_succ]
      ring
  have hq_sym : ∀ n : ℕ, Complex.I ^ n * qCoeff n = -qCoeff n := by
    intro n
    have hq_eq : (n.factorial : ℂ) * qCoeff n = iteratedDeriv n Q 0 := by
      rw [iteratedDeriv_eq_iteratedFDeriv]
      simpa [qCoeff, nsmul_eq_mul] using hQ_fp.factorial_smul (y := (1 : ℂ)) n
    have hiter_I : iteratedDeriv n (fun w => Q (Complex.I * w)) 0 = Complex.I ^ n * iteratedDeriv n Q 0 := by
      simpa [mul_zero] using hiter_I_all n 0 (Metric.mem_ball_self hr₀_pos)
    have hev : (fun w => Q (Complex.I * w)) =ᶠ[nhds (0 : ℂ)] (-Q) := by
      filter_upwards [isOpen_ball.mem_nhds (Metric.mem_ball_self hr₀_pos)] with w hw; exact hQ_mul_I w hw
    have h1 : Complex.I ^ n * iteratedDeriv n Q 0 = -iteratedDeriv n Q 0 := by
      rw [← hiter_I, hev.iteratedDeriv_eq, iteratedDeriv_neg]
    have hne : (n.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
    apply mul_left_cancel₀ hne
    calc (n.factorial : ℂ) * (Complex.I ^ n * qCoeff n) = Complex.I ^ n * ((n.factorial : ℂ) * qCoeff n) := by ring
      _ = Complex.I ^ n * iteratedDeriv n Q 0 := by rw [hq_eq]
      _ = -iteratedDeriv n Q 0 := h1
      _ = (n.factorial : ℂ) * -qCoeff n := by rw [← hq_eq]; ring
  have hq0 : qCoeff 0 = 0 := by
    have h := hq_sym 0; simp only [pow_zero, one_mul] at h
    exact (mul_eq_zero.mp (by linear_combination h : 2 * qCoeff 0 = 0)).resolve_left (by norm_num)
  have hq1 : qCoeff 1 = 0 := by
    have h := hq_sym 1; simp only [pow_one] at h
    exact (mul_eq_zero.mp (by linear_combination h : (Complex.I + 1) * qCoeff 1 = 0)).resolve_left
      (by intro hc; have := congrArg Complex.re hc; simp at this)
  have hq3 : qCoeff 3 = 0 := by
    have h := hq_sym 3
    have hI3 : Complex.I ^ 3 = -Complex.I := by rw [pow_succ, Complex.I_sq]; ring
    rw [hI3] at h
    exact (mul_eq_zero.mp (by linear_combination h : (-Complex.I + 1) * qCoeff 3 = 0)).resolve_left
      (by intro hc; have := congrArg Complex.re hc; simp at this)
  have hq4 : qCoeff 4 = 0 := by
    have h := hq_sym 4; rw [Complex.I_pow_four, one_mul] at h
    exact (mul_eq_zero.mp (by linear_combination h : 2 * qCoeff 4 = 0)).resolve_left (by norm_num)
  let R : ℂ → ℂ := fun t => ∑' m : ℕ, qCoeff (5 + m) * t ^ m
  have hQ_eval : ∀ t ∈ ball (0 : ℂ) r₂, HasSum (fun n : ℕ => qCoeff n * t ^ n) (Q t) := by
    intro t ht
    have hte : t ∈ Metric.eball (0 : ℂ) (Rnn : ENNReal) := by
      rw [Metric.mem_eball, edist_dist, dist_zero_right, ← ENNReal.ofReal_coe_nnreal]
      exact (ENNReal.ofReal_lt_ofReal_iff hr₂_pos).mpr (by simpa [Metric.mem_ball] using ht)
    simpa [qCoeff, FormalMultilinearSeries.apply_eq_pow_smul_coeff, smul_eq_mul, mul_comm] using hQ_fp.hasSum hte
  have hQ_norm_sum : ∀ t ∈ ball (0 : ℂ) r₂, Summable (fun n : ℕ => ‖qCoeff n * t ^ n‖) := by
    intro t ht
    have htn : ‖t‖ < r₂ := by simpa [Metric.mem_ball] using ht
    obtain ⟨ρ, htρ, hρr⟩ := exists_between htn
    have hρ_pos : 0 < ρ := lt_of_le_of_lt (norm_nonneg t) htρ
    have hρ_mem : (ρ : ℂ) ∈ ball (0 : ℂ) r₂ := by
      rw [Metric.mem_ball, dist_zero_right, Complex.norm_real, Real.norm_of_nonneg hρ_pos.le]; exact hρr
    have hsρ := (hQ_eval (ρ : ℂ) hρ_mem).summable.tendsto_cofinite_zero
    have htend0 : Filter.Tendsto (fun n : ℕ => qCoeff n * (ρ : ℂ) ^ n) Filter.atTop (nhds 0) :=
      hsρ.comp Nat.cofinite_eq_atTop.symm.le
    obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp htend0) 1 zero_lt_one
    set C : ℝ := max 1 (Finset.sup' (Finset.range (N + 1)) ⟨0, by simp⟩ (fun k => ‖qCoeff k * (ρ : ℂ) ^ k‖))
    have hC : ∀ n : ℕ, ‖qCoeff n * (ρ : ℂ) ^ n‖ ≤ C := by
      intro n
      by_cases hn : N ≤ n
      · have hd := hN n hn; rw [dist_zero_right] at hd; exact le_trans hd.le (le_max_left _ _)
      · exact le_trans (Finset.le_sup' (fun k => ‖qCoeff k * (ρ : ℂ) ^ k‖)
          (Finset.mem_range.mpr (by omega))) (le_max_right _ _)
    have hgeom : Summable (fun n : ℕ => C * (‖t‖ / ρ) ^ n) :=
      (summable_geometric_of_lt_one (div_nonneg (norm_nonneg t) hρ_pos.le)
        ((div_lt_one hρ_pos).mpr htρ)).mul_left C
    refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun n => ?_) hgeom
    have hCn : ‖qCoeff n‖ * ρ ^ n ≤ C := by
      simpa [norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg hρ_pos.le] using hC n
    rw [norm_mul, norm_pow]
    calc ‖qCoeff n‖ * ‖t‖ ^ n
        = (‖qCoeff n‖ * ρ ^ n) * (‖t‖ / ρ) ^ n := by
          rw [div_pow, mul_assoc, mul_div_cancel₀ _ (pow_ne_zero n hρ_pos.ne')]
      _ ≤ C * (‖t‖ / ρ) ^ n := mul_le_mul_of_nonneg_right hCn (by positivity)
  have hR_sum : ∀ t ∈ ball (0 : ℂ) r₂,
      Summable (fun m : ℕ => ‖qCoeff (5 + m) * t ^ m‖) ∧ HasSum (fun m : ℕ => qCoeff (5 + m) * t ^ m) (R t) := by
    intro t ht
    have hn : Summable (fun m : ℕ => ‖qCoeff (5 + m) * t ^ m‖) := by
      by_cases ht0 : t = 0
      · subst ht0; refine summable_of_ne_finset_zero (s := {0}) fun m hm => by simp [zero_pow (show m ≠ 0 by simpa using hm)]
      · have hs := ((hQ_norm_sum t ht).comp_injective (add_right_injective 5)).mul_left (‖t‖ ^ 5)⁻¹
        refine hs.congr fun m => ?_
        simp only [Function.comp_def, pow_add, norm_mul, norm_pow]
        have hne : ‖t‖ ^ 5 ≠ 0 := pow_ne_zero 5 (norm_ne_zero_iff.mpr ht0)
        field_simp [hne]
    exact ⟨hn, hn.of_norm.hasSum⟩
  have hQ_split : ∀ t ∈ ball (0 : ℂ) r₂, Q t = qCoeff 2 * t ^ 2 + t ^ 5 * R t := by
    intro t ht
    have h2 : HasSum (fun m : ℕ => qCoeff (m + 5) * t ^ (m + 5)) (t ^ 5 * R t) :=
      ((hR_sum t ht).2.mul_left (t ^ 5)).congr_fun fun m => by rw [add_comm m 5, pow_add]; ring
    have h3 : HasSum (fun n : ℕ => qCoeff n * t ^ n)
        ((∑ j ∈ Finset.range 5, qCoeff j * t ^ j) + t ^ 5 * R t) :=
      (hasSum_nat_add_iff' 5).mp (by simpa only [add_sub_cancel_left] using h2)
    have hfin : ∑ j ∈ Finset.range 5, qCoeff j * t ^ j = qCoeff 2 * t ^ 2 := by
      simp [Finset.sum_range_succ, hq0, hq1, hq3, hq4]
    rw [hfin] at h3
    exact (hQ_eval t ht).unique h3
  have hR_diff : DifferentiableOn ℂ R (ball 0 r₂) := by
    have hR_eq_div : ∀ t ∈ ball (0 : ℂ) r₂, t ≠ 0 → R t = (Q t - qCoeff 2 * t ^ 2) / t ^ 5 := by
      intro t ht ht0
      have h1 := hQ_split t ht
      field_simp [pow_ne_zero 5 ht0]; linear_combination -h1
    have hR_diff_punct : DifferentiableOn ℂ R (ball 0 r₂ \ {0}) := by
      intro t ⟨ht, ht0⟩
      have hev : R =ᶠ[nhds t] (fun w => (Q w - qCoeff 2 * w ^ 2) / w ^ 5) := by
        filter_upwards [(isOpen_ball.inter isOpen_ne).mem_nhds ⟨ht, ht0⟩] with w ⟨hw, hw0⟩
        exact hR_eq_div w hw hw0
      have hd : DifferentiableAt ℂ (fun w => (Q w - qCoeff 2 * w ^ 2) / w ^ 5) t := by
        have hQ_da : DifferentiableAt ℂ Q t :=
          hQ_diff.differentiableAt (isOpen_ball.mem_nhds (Metric.ball_subset_ball (by change r₀ / 2 ≤ r₀; linarith) ht))
        exact (hQ_da.sub ((differentiableAt_const _).mul (differentiableAt_id.pow 2))).div
          (differentiableAt_id.pow 5) (pow_ne_zero 5 ht0)
      exact (hd.congr_of_eventuallyEq hev).differentiableWithinAt
    -- Removable singularity at 0: R t → qCoeff 5 = R 0 as t → 0
    have hr3_pos : 0 < r₂ / 2 := by positivity
    have hR0 : R 0 = qCoeff 5 := by
      dsimp [R]; rw [tsum_eq_single 0]
      · simp
      · intro m hm; simp [zero_pow hm]
    have hsum_half := (hR_sum ((r₂ / 2 : ℝ) : ℂ) (by
      rw [Metric.mem_ball, dist_zero_right, Complex.norm_real, Real.norm_of_nonneg hr3_pos.le]; linarith)).1
    have hR_cont0 : Filter.Tendsto R (nhdsWithin (0 : ℂ) {(0 : ℂ)}ᶜ) (nhds (qCoeff 5)) := by
      have hbd : ∀ t ∈ ball (0 : ℂ) (r₂ / 2), ‖R t - qCoeff 5‖ ≤
          (2 / r₂) * (∑' m : ℕ, ‖qCoeff (5 + m) * ((r₂ / 2 : ℝ) : ℂ) ^ m‖) * ‖t‖ := by
        intro t ht
        have htn : ‖t‖ < r₂ / 2 := by simpa [Metric.mem_ball] using ht
        have htr2 : t ∈ ball (0 : ℂ) r₂ := Metric.ball_subset_ball (by linarith) ht
        have hsR := (hR_sum t htr2).1
        have hsub_eq : R t - qCoeff 5 = ∑' m : ℕ, qCoeff (5 + (m + 1)) * t ^ (m + 1) := by
          dsimp [R]
          rw [Summable.tsum_eq_zero_add hsR.of_norm]
          simp
        rw [hsub_eq]
        have hs1 : Summable (fun m : ℕ => ‖qCoeff (5 + (m + 1)) * t ^ (m + 1)‖) :=
          hsR.comp_injective (fun a b h => by omega)
        have hs_half1 : Summable (fun m : ℕ => ‖qCoeff (5 + (m + 1)) * ((r₂ / 2 : ℝ) : ℂ) ^ (m + 1)‖) :=
          hsum_half.comp_injective (fun a b h => by omega)
        calc ‖∑' m : ℕ, qCoeff (5 + (m + 1)) * t ^ (m + 1)‖
            ≤ ∑' m : ℕ, ‖qCoeff (5 + (m + 1)) * t ^ (m + 1)‖ := norm_tsum_le_tsum_norm hs1
          _ ≤ ∑' m : ℕ, (‖t‖ / (r₂ / 2)) * ‖qCoeff (5 + (m + 1)) * ((r₂ / 2 : ℝ) : ℂ) ^ (m + 1)‖ := by
              refine Summable.tsum_le_tsum (fun m => ?_) hs1 (hs_half1.mul_left _)
              rw [norm_mul, norm_mul, norm_pow, norm_pow, Complex.norm_real, Real.norm_of_nonneg hr3_pos.le]
              have hpow : ‖t‖ ^ (m + 1) ≤ (‖t‖ / (r₂ / 2)) * (r₂ / 2) ^ (m + 1) := by
                rw [pow_succ', pow_succ', ← mul_assoc, div_mul_cancel₀ _ hr3_pos.ne']
                exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg t) htn.le m) (norm_nonneg t)
              calc ‖qCoeff (5 + (m + 1))‖ * ‖t‖ ^ (m + 1)
                  ≤ ‖qCoeff (5 + (m + 1))‖ * ((‖t‖ / (r₂ / 2)) * (r₂ / 2) ^ (m + 1)) :=
                    mul_le_mul_of_nonneg_left hpow (norm_nonneg _)
                _ = (‖t‖ / (r₂ / 2)) * (‖qCoeff (5 + (m + 1))‖ * (r₂ / 2) ^ (m + 1)) := by ring
          _ = (‖t‖ / (r₂ / 2)) * ∑' m : ℕ, ‖qCoeff (5 + (m + 1)) * ((r₂ / 2 : ℝ) : ℂ) ^ (m + 1)‖ := by
              rw [tsum_mul_left]
          _ ≤ (‖t‖ / (r₂ / 2)) * ∑' m : ℕ, ‖qCoeff (5 + m) * ((r₂ / 2 : ℝ) : ℂ) ^ m‖ := by
              have hle : ∑' m : ℕ, ‖qCoeff (5 + (m + 1)) * ((r₂ / 2 : ℝ) : ℂ) ^ (m + 1)‖ ≤
                  ∑' m : ℕ, ‖qCoeff (5 + m) * ((r₂ / 2 : ℝ) : ℂ) ^ m‖ := by
                rw [Summable.tsum_eq_zero_add hsum_half]; linarith [norm_nonneg (qCoeff (5 + 0) * ((r₂ / 2 : ℝ) : ℂ) ^ 0)]
              exact mul_le_mul_of_nonneg_left hle (div_nonneg (norm_nonneg t) hr3_pos.le)
          _ = (2 / r₂) * (∑' m : ℕ, ‖qCoeff (5 + m) * ((r₂ / 2 : ℝ) : ℂ) ^ m‖) * ‖t‖ := by
              field_simp [hr₂_pos.ne']
      have hzero : Filter.Tendsto (fun t : ℂ => (2 / r₂) * (∑' m : ℕ, ‖qCoeff (5 + m) * ((r₂ / 2 : ℝ) : ℂ) ^ m‖) * ‖t‖)
          (nhdsWithin (0 : ℂ) {(0 : ℂ)}ᶜ) (nhds 0) := by
        have hc : ContinuousAt (fun t : ℂ => (2 / r₂) * (∑' m : ℕ, ‖qCoeff (5 + m) * ((r₂ / 2 : ℝ) : ℂ) ^ m‖) * ‖t‖) 0 := by fun_prop
        simpa using hc.tendsto.mono_left nhdsWithin_le_nhds
      rw [tendsto_iff_norm_sub_tendsto_zero]
      refine squeeze_zero_norm' ?_ hzero
      filter_upwards [nhdsWithin_le_nhds (isOpen_ball.mem_nhds (Metric.mem_ball_self hr3_pos))] with t ht
      rw [Real.norm_of_nonneg (norm_nonneg _)]
      exact hbd t ht
    have hbdd : BddAbove (norm ∘ R '' (ball (0 : ℂ) (r₂ / 2) \ {0})) := by
      refine ⟨∑' m : ℕ, ‖qCoeff (5 + m) * ((r₂ / 2 : ℝ) : ℂ) ^ m‖, ?_⟩
      rintro _ ⟨t, ⟨ht, _⟩, rfl⟩
      have htn : ‖t‖ < r₂ / 2 := by simpa [Metric.mem_ball] using ht
      have hsR := (hR_sum t (Metric.ball_subset_ball (by linarith) ht)).1
      calc ‖R t‖ ≤ ∑' m : ℕ, ‖qCoeff (5 + m) * t ^ m‖ := norm_tsum_le_tsum_norm hsR
        _ ≤ ∑' m : ℕ, ‖qCoeff (5 + m) * ((r₂ / 2 : ℝ) : ℂ) ^ m‖ := by
            refine Summable.tsum_le_tsum (fun m => ?_) hsR hsum_half
            rw [norm_mul, norm_mul, norm_pow, norm_pow, Complex.norm_real, Real.norm_of_nonneg hr3_pos.le]
            exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg t) htn.le m) (norm_nonneg _)
    have hrem := Complex.differentiableOn_update_limUnder_of_bddAbove
      (isOpen_ball.mem_nhds (Metric.mem_ball_self hr3_pos))
      (hR_diff_punct.mono (Set.diff_subset_diff_left (Metric.ball_subset_ball (by linarith)))) hbdd
    have hupd : Function.update R 0 (limUnder (nhdsWithin (0 : ℂ) {(0 : ℂ)}ᶜ) R) = R := by
      rw [hR_cont0.limUnder_eq, ← hR0, Function.update_eq_self]
    rw [hupd] at hrem
    intro t ht
    by_cases ht0 : t = 0
    · subst ht0; exact (hrem.differentiableAt (isOpen_ball.mem_nhds (Metric.mem_ball_self hr3_pos))).differentiableWithinAt
    · exact (hR_diff_punct.differentiableAt ((isOpen_ball.inter isOpen_ne).mem_nhds ⟨ht, ht0⟩)).differentiableWithinAt
  refine ⟨r₀, qCoeff 2, Q, hr₀_pos, min_le_right _ _, hQ_diff, hP_eq, ?_⟩
  let c₂ : ℂ := qCoeff 2
  have hF_expr :
      (fun t : ℂ => (deriv PFn (1 / 2 + t)) ^ 2 - 16 * PFn (1 / 2 + t) ^ 3 + 20 * c₂ * PFn (1 / 2 + t)) =ᶠ[nhdsWithin 0 {(0 : ℂ)}ᶜ]
      (fun t : ℂ => t * (-8 * R t - t * deriv R t +
        t * (2 * c₂ + t ^ 3 * (5 * R t + t * deriv R t)) ^ 2 -
        12 * t * (c₂ + t ^ 3 * R t) ^ 2 -
        16 * t ^ 5 * (c₂ + t ^ 3 * R t) ^ 3 +
        20 * c₂ * t * (c₂ + t ^ 3 * R t))) := by
    filter_upwards [nhdsWithin_le_nhds (isOpen_ball.mem_nhds (Metric.mem_ball_self hr₂_pos)),
      self_mem_nhdsWithin] with t ht ht0
    have ht0' : t ≠ 0 := ht0
    have htr₀ : t ∈ ball (0 : ℂ) r₀ := Metric.ball_subset_ball (by dsimp [r₂]; linarith) ht
    have hP_val : PFn (1 / 2 + t) = 1 / (4 * t ^ 2) + t ^ 2 * (c₂ + t ^ 3 * R t) := by
      rw [hP_eq t htr₀ ht0', hQ_split t ht]; dsimp [c₂]; ring
    have hdP_val : deriv PFn (1 / 2 + t) =
        -1 / (2 * t ^ 3) + t * (2 * c₂ + t ^ 3 * (5 * R t + t * deriv R t)) := by
      have hev : (fun w => PFn (1 / 2 + w)) =ᶠ[nhds t] (fun w => 1 / (4 * w ^ 2) + c₂ * w ^ 2 + w ^ 5 * R w) := by
        filter_upwards [(isOpen_ball.inter isOpen_ne).mem_nhds ⟨ht, ht0'⟩] with w ⟨hw, hw0⟩
        rw [hP_eq w (Metric.ball_subset_ball (by dsimp [r₂]; linarith) hw) hw0, hQ_split w hw]
        dsimp [c₂]; ring
      have hd1 : HasDerivAt (fun w => PFn (1 / 2 + w)) (deriv PFn (1 / 2 + t)) t := by
        have hc := (PFn_diff_of_ne (hθ_ne_punct t htr₀ ht0')).hasDerivAt.comp t
          ((hasDerivAt_id t).const_add (1 / 2 : ℂ))
        rw [mul_one] at hc; exact hc
      have hd_inv : HasDerivAt (fun w : ℂ => 1 / (4 * w ^ 2)) (-1 / (2 * t ^ 3)) t := by
        have h1 : HasDerivAt (fun w : ℂ => 4 * w ^ 2) (8 * t) t := by
          have h0 := (hasDerivAt_pow 2 t).const_mul (4 : ℂ)
          have heq : (4 : ℂ) * (((2 : ℕ) : ℂ) * t ^ (2 - 1)) = 8 * t := by push_cast; ring
          rwa [heq] at h0
        have h2 := (hasDerivAt_const t (1 : ℂ)).div h1 (mul_ne_zero (by norm_num) (pow_ne_zero 2 ht0'))
        have heq : (0 * (4 * t ^ 2) - 1 * (8 * t)) / (4 * t ^ 2) ^ 2 = -1 / (2 * t ^ 3) := by
          field_simp [ht0']; ring
        rwa [heq] at h2
      have hd_c2 : HasDerivAt (fun w : ℂ => c₂ * w ^ 2) (2 * c₂ * t) t := by
        have h0 := (hasDerivAt_pow 2 t).const_mul c₂
        have heq : c₂ * (((2 : ℕ) : ℂ) * t ^ (2 - 1)) = 2 * c₂ * t := by push_cast; ring
        rwa [heq] at h0
      have hd_R : HasDerivAt (fun w : ℂ => w ^ 5 * R w) (5 * t ^ 4 * R t + t ^ 5 * deriv R t) t := by
        have h0 := (hasDerivAt_pow 5 t).mul (hR_diff.differentiableAt (isOpen_ball.mem_nhds ht)).hasDerivAt
        have heq : ((5 : ℕ) : ℂ) * t ^ (5 - 1) * R t + t ^ 5 * deriv R t = 5 * t ^ 4 * R t + t ^ 5 * deriv R t := by
          push_cast; ring
        rwa [heq] at h0
      have heq := (hd1.congr_of_eventuallyEq hev.symm).unique ((hd_inv.add hd_c2).add hd_R)
      rw [heq]; ring
    rw [hP_val, hdP_val]; field_simp [ht0']; ring
  have hcont_rhs : ContinuousAt (fun t : ℂ =>
      t * (-8 * R t - t * deriv R t +
        t * (2 * c₂ + t ^ 3 * (5 * R t + t * deriv R t)) ^ 2 -
        12 * t * (c₂ + t ^ 3 * R t) ^ 2 -
        16 * t ^ 5 * (c₂ + t ^ 3 * R t) ^ 3 +
        20 * c₂ * t * (c₂ + t ^ 3 * R t))) 0 := by
    have hR0 : ContinuousAt R 0 :=
      (hR_diff.differentiableAt (isOpen_ball.mem_nhds (Metric.mem_ball_self hr₂_pos))).continuousAt
    have hdR0 : ContinuousAt (deriv R) 0 :=
      ((hR_diff.deriv isOpen_ball).differentiableAt (isOpen_ball.mem_nhds (Metric.mem_ball_self hr₂_pos))).continuousAt
    fun_prop
  have htend0 : Filter.Tendsto (fun t : ℂ =>
      t * (-8 * R t - t * deriv R t +
        t * (2 * c₂ + t ^ 3 * (5 * R t + t * deriv R t)) ^ 2 -
        12 * t * (c₂ + t ^ 3 * R t) ^ 2 -
        16 * t ^ 5 * (c₂ + t ^ 3 * R t) ^ 3 +
        20 * c₂ * t * (c₂ + t ^ 3 * R t))) (nhdsWithin 0 {(0 : ℂ)}ᶜ) (nhds 0) := by
    simpa using hcont_rhs.tendsto.mono_left nhdsWithin_le_nhds
  exact htend0.congr' hF_expr.symm

private lemma PFn_zero_re_pos : 0 < (PFn 0).re ∧ (PFn 0).im = 0 := by
  have him0 : (PFn 0).im = 0 := by
    have h := PFn_conj 0
    simp only [map_zero] at h
    have him := congrArg Complex.im h
    simp only [Complex.conj_im] at him
    linarith
  refine ⟨?_, him0⟩
  -- Compute θFn 0 and deriv (deriv θFn) 0 from the cosine series on (-1, 1)
  have hθ0_real : (θFn 0).im = 0 := by
    have h := θFn_conj 0; simp only [map_zero] at h
    have him := congrArg Complex.im h; simp only [Complex.conj_im] at him; linarith
  have hθ0_pos : 0 < (θFn 0).re := by
    rw [θFn_eq_tsum_cos]
    have hsum : Summable (fun k : ℕ => 2 * Real.exp (-Real.pi * ((k : ℝ) + 1 / 2) ^ 2)) := by
      have hgeom : Summable (fun k : ℕ => 2 * (1 / 20 : ℝ) ^ k) :=
        (summable_geometric_of_lt_one (r := (1 / 20 : ℝ)) (by norm_num) (by norm_num)).mul_left 2
      refine Summable.of_nonneg_of_le (fun _ => by positivity) (fun k => ?_) hgeom
      have harg : -Real.pi * ((k : ℝ) + 1 / 2) ^ 2 ≤ -Real.pi * (k : ℝ) := by
        have hk : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
        nlinarith [Real.pi_pos, sq_nonneg (k : ℝ)]
      calc 2 * Real.exp (-Real.pi * ((k : ℝ) + 1 / 2) ^ 2)
          ≤ 2 * Real.exp (-Real.pi * (k : ℝ)) := mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr harg) (by norm_num)
        _ = 2 * (Real.exp (-Real.pi)) ^ k := by rw [mul_comm (-Real.pi), Real.exp_nat_mul]
        _ ≤ 2 * (1 / 20 : ℝ) ^ k := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Real.exp_pos _).le exp_neg_pi_lt.le k) (by norm_num)
    have hre : (∑' k : ℕ, 2 * Complex.exp (-Real.pi * ((k : ℂ) + 1 / 2) ^ 2) *
        Complex.cos ((2 * (k : ℂ) + 1) * Real.pi * 0)).re =
        ∑' k : ℕ, 2 * Real.exp (-Real.pi * ((k : ℝ) + 1 / 2) ^ 2) := by
      have hterm : (fun k : ℕ => 2 * Complex.exp (-Real.pi * ((k : ℂ) + 1 / 2) ^ 2) *
          Complex.cos ((2 * (k : ℂ) + 1) * Real.pi * 0)) =
          (fun k : ℕ => ((2 * Real.exp (-Real.pi * ((k : ℝ) + 1 / 2) ^ 2) : ℝ) : ℂ)) := by
        ext k; simp only [mul_zero, Complex.cos_zero, mul_one]; push_cast; rfl
      rw [hterm, ← Complex.ofReal_tsum, Complex.ofReal_re]
    rw [hre]
    have h0_pos : 0 < 2 * Real.exp (-Real.pi * (((0 : ℕ) : ℝ) + 1 / 2) ^ 2) := by positivity
    exact lt_of_lt_of_le h0_pos (Summable.le_tsum hsum 0 fun k _ => by positivity)
  -- Show (deriv (deriv θFn) 0).re ≤ -π^2 * (θFn 0).re via real 2nd derivative of θFn(x)
  let cTerm : ℕ → ℝ → ℝ := fun k x => 2 * Real.exp (-Real.pi * ((k : ℝ) + 1 / 2) ^ 2) * Real.cos ((2 * (k : ℝ) + 1) * Real.pi * x)
  let cTerm1 : ℕ → ℝ → ℝ := fun k x => -2 * Real.exp (-Real.pi * ((k : ℝ) + 1 / 2) ^ 2) * ((2 * (k : ℝ) + 1) * Real.pi) * Real.sin ((2 * (k : ℝ) + 1) * Real.pi * x)
  let cTerm2 : ℕ → ℝ → ℝ := fun k x => -2 * Real.exp (-Real.pi * ((k : ℝ) + 1 / 2) ^ 2) * ((2 * (k : ℝ) + 1) * Real.pi) ^ 2 * Real.cos ((2 * (k : ℝ) + 1) * Real.pi * x)
  have hu2_sum : Summable (fun k : ℕ => 2 * Real.exp (-Real.pi * ((k : ℝ) + 1 / 2) ^ 2) * ((2 * (k : ℝ) + 1) * Real.pi) ^ 2) := by
    have hgeom : Summable (fun k : ℕ => 2 * Real.pi ^ 2 * (9 / 20 : ℝ) ^ k) :=
      (summable_geometric_of_lt_one (r := (9 / 20 : ℝ)) (by norm_num) (by norm_num)).mul_left _
    refine Summable.of_nonneg_of_le (fun _ => by positivity) (fun k => ?_) hgeom
    have h2k : (2 * (k : ℝ) + 1) ^ 2 ≤ (9 : ℝ) ^ k := by
      induction k with
      | zero => norm_num
      | succ j ih =>
        push_cast at ih ⊢; rw [pow_succ (9 : ℝ) j]
        have hj : (0 : ℝ) ≤ (j : ℝ) := Nat.cast_nonneg j
        have hstep : (2 * ((j : ℝ) + 1) + 1) ^ 2 ≤ 9 * (2 * (j : ℝ) + 1) ^ 2 := by nlinarith
        nlinarith
    have harg : -Real.pi * ((k : ℝ) + 1 / 2) ^ 2 ≤ -Real.pi * (k : ℝ) := by
      have hk : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
      nlinarith [Real.pi_pos, sq_nonneg (k : ℝ)]
    have hexp : Real.exp (-Real.pi * ((k : ℝ) + 1 / 2) ^ 2) ≤ (1 / 20 : ℝ) ^ k := by
      calc Real.exp (-Real.pi * ((k : ℝ) + 1 / 2) ^ 2) ≤ Real.exp (-Real.pi * (k : ℝ)) := Real.exp_le_exp.mpr harg
        _ = (Real.exp (-Real.pi)) ^ k := by rw [mul_comm (-Real.pi), Real.exp_nat_mul]
        _ ≤ (1 / 20 : ℝ) ^ k := pow_le_pow_left₀ (Real.exp_pos _).le exp_neg_pi_lt.le k
    calc 2 * Real.exp (-Real.pi * ((k : ℝ) + 1 / 2) ^ 2) * ((2 * (k : ℝ) + 1) * Real.pi) ^ 2
        = 2 * Real.pi ^ 2 * ((2 * (k : ℝ) + 1) ^ 2 * Real.exp (-Real.pi * ((k : ℝ) + 1 / 2) ^ 2)) := by ring
      _ ≤ 2 * Real.pi ^ 2 * ((9 : ℝ) ^ k * (1 / 20 : ℝ) ^ k) := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          exact mul_le_mul h2k hexp (Real.exp_pos _).le (by positivity)
      _ = 2 * Real.pi ^ 2 * (9 / 20 : ℝ) ^ k := by rw [← mul_pow]; norm_num
  have hu1_sum : Summable (fun k : ℕ => 2 * Real.exp (-Real.pi * ((k : ℝ) + 1 / 2) ^ 2) * ((2 * (k : ℝ) + 1) * Real.pi)) := by
    refine Summable.of_nonneg_of_le (fun _ => by positivity) (fun k => ?_) hu2_sum
    have h1 : (1 : ℝ) ≤ (2 * (k : ℝ) + 1) * Real.pi := by nlinarith [Real.pi_gt_three]
    have hpos : (0 : ℝ) < 2 * Real.exp (-Real.pi * ((k : ℝ) + 1 / 2) ^ 2) := by positivity
    exact mul_le_mul_of_nonneg_left (by nlinarith : (2 * (k : ℝ) + 1) * Real.pi ≤ ((2 * (k : ℝ) + 1) * Real.pi) ^ 2) hpos.le
  have hθ_real_eq : ∀ x : ℝ, (θFn (x : ℂ)).re = ∑' k : ℕ, cTerm k x := by
    intro x
    rw [θFn_eq_tsum_cos]
    have hterm : (fun k : ℕ => 2 * Complex.exp (-Real.pi * ((k : ℂ) + 1 / 2) ^ 2) *
        Complex.cos ((2 * (k : ℂ) + 1) * Real.pi * (x : ℂ))) =
        (fun k : ℕ => ((cTerm k x : ℝ) : ℂ)) := by
      ext k; dsimp [cTerm]
      rw [show (2 * (k : ℂ) + 1) * Real.pi * (x : ℂ) = (((2 * (k : ℝ) + 1) * Real.pi * x : ℝ) : ℂ) by push_cast; ring,
        ← Complex.ofReal_cos, show -(Real.pi : ℂ) * ((k : ℂ) + 1 / 2) ^ 2 = ((-Real.pi * ((k : ℝ) + 1 / 2) ^ 2 : ℝ) : ℂ) by push_cast; ring,
        ← Complex.ofReal_exp]
      push_cast; ring
    rw [hterm, ← Complex.ofReal_tsum, Complex.ofReal_re]
  have hd1_real : ∀ x : ℝ, HasDerivAt (fun t : ℝ => (θFn (t : ℂ)).re) (∑' k : ℕ, cTerm1 k x) x := by
    intro x
    have h := hasDerivAt_tsum_of_isPreconnected (t := Set.univ) hu1_sum isOpen_univ isPreconnected_univ
      (fun k t _ => by
        have hlin : HasDerivAt (fun u : ℝ => (2 * (k : ℝ) + 1) * Real.pi * u) ((2 * (k : ℝ) + 1) * Real.pi) t := by
          simpa using (hasDerivAt_id t).const_mul ((2 * (k : ℝ) + 1) * Real.pi)
        have h0 := (hlin.cos).const_mul (2 * Real.exp (-Real.pi * ((k : ℝ) + 1 / 2) ^ 2))
        have heq : 2 * Real.exp (-Real.pi * ((k : ℝ) + 1 / 2) ^ 2) *
            (-Real.sin ((2 * (k : ℝ) + 1) * Real.pi * t) * ((2 * (k : ℝ) + 1) * Real.pi)) =
            -2 * Real.exp (-Real.pi * ((k : ℝ) + 1 / 2) ^ 2) * ((2 * (k : ℝ) + 1) * Real.pi) *
              Real.sin ((2 * (k : ℝ) + 1) * Real.pi * t) := by ring
        rwa [heq] at h0)
      (fun k t _ => by
        rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_mul, abs_neg, abs_of_pos (by norm_num),
          abs_of_pos (Real.exp_pos _), abs_of_pos (by positivity)]
        exact mul_le_of_le_one_right (by positivity) (Real.abs_sin_le_one _))
      (Set.mem_univ (0 : ℝ))
      (by
        refine Summable.of_nonneg_of_le (fun _ => by simp; positivity) (fun k => ?_) hu1_sum
        simp only [mul_zero, Real.cos_zero, mul_one]
        have h1 : (1 : ℝ) ≤ (2 * (k : ℝ) + 1) * Real.pi := by nlinarith [Real.pi_gt_three]
        have hpos : (0 : ℝ) < 2 * Real.exp (-Real.pi * ((k : ℝ) + 1 / 2) ^ 2) := by positivity
        nlinarith)
      (Set.mem_univ x)
    have hfun : (fun t : ℝ => (θFn (t : ℂ)).re) = (fun t : ℝ => ∑' k : ℕ, cTerm k t) := funext hθ_real_eq
    rw [hfun]; exact h
  have hd2_real : HasDerivAt (fun t : ℝ => ∑' k : ℕ, cTerm1 k t) (∑' k : ℕ, cTerm2 k 0) 0 := by
    exact hasDerivAt_tsum_of_isPreconnected (t := Set.univ) hu2_sum isOpen_univ isPreconnected_univ
      (fun k t _ => by
        have hlin : HasDerivAt (fun u : ℝ => (2 * (k : ℝ) + 1) * Real.pi * u) ((2 * (k : ℝ) + 1) * Real.pi) t := by
          simpa using (hasDerivAt_id t).const_mul ((2 * (k : ℝ) + 1) * Real.pi)
        have h0 := (hlin.sin).const_mul (-2 * Real.exp (-Real.pi * ((k : ℝ) + 1 / 2) ^ 2) * ((2 * (k : ℝ) + 1) * Real.pi))
        have heq : -2 * Real.exp (-Real.pi * ((k : ℝ) + 1 / 2) ^ 2) * ((2 * (k : ℝ) + 1) * Real.pi) *
            (Real.cos ((2 * (k : ℝ) + 1) * Real.pi * t) * ((2 * (k : ℝ) + 1) * Real.pi)) =
            -2 * Real.exp (-Real.pi * ((k : ℝ) + 1 / 2) ^ 2) * ((2 * (k : ℝ) + 1) * Real.pi) ^ 2 *
              Real.cos ((2 * (k : ℝ) + 1) * Real.pi * t) := by ring
        rwa [heq] at h0)
      (fun k t _ => by
        dsimp only [cTerm2]
        rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_mul, abs_neg, abs_of_pos (by norm_num),
          abs_of_pos (Real.exp_pos _), abs_of_pos (by positivity)]
        exact mul_le_of_le_one_right (by positivity) (Real.abs_cos_le_one _))
      (Set.mem_univ (0 : ℝ))
      (by simp [cTerm1])
      (Set.mem_univ 0)
  have hθ2_re : (deriv (deriv θFn) 0).re = ∑' k : ℕ, cTerm2 k 0 := by
    have h1 : ∀ x : ℝ, (deriv θFn (x : ℂ)).re = ∑' k : ℕ, cTerm1 k x := by
      intro x
      have hd_c : HasDerivAt (fun t : ℝ => θFn (t : ℂ)) (deriv θFn (x : ℂ)) x := by
        simpa using (differentiable_θFn (x : ℂ)).hasDerivAt.comp_ofReal
      have hd_r : HasDerivAt (fun t : ℝ => (θFn (t : ℂ)).re) (deriv θFn (x : ℂ)).re x := by
        exact Complex.reCLM.hasFDerivAt.comp_hasDerivAt x hd_c
      exact hd_r.unique (hd1_real x)
    have hd_c2 : HasDerivAt (fun t : ℝ => deriv θFn (t : ℂ)) (deriv (deriv θFn) 0) 0 := by
      simpa using (differentiable_θFn.deriv 0).hasDerivAt.comp_ofReal
    have hd_r2 : HasDerivAt (fun t : ℝ => (deriv θFn (t : ℂ)).re) (deriv (deriv θFn) 0).re 0 :=
      Complex.reCLM.hasFDerivAt.comp_hasDerivAt 0 hd_c2
    have hfun : (fun t : ℝ => (deriv θFn (t : ℂ)).re) = (fun t : ℝ => ∑' k : ℕ, cTerm1 k t) := funext h1
    rw [hfun] at hd_r2
    exact hd_r2.unique hd2_real
  have hθ2_le : (deriv (deriv θFn) 0).re ≤ -Real.pi ^ 2 * (θFn 0).re := by
    rw [hθ2_re, show (0 : ℂ) = ((0 : ℝ) : ℂ) by simp, hθ_real_eq 0, ← tsum_mul_left]
    have hsum0 : Summable (fun k : ℕ => cTerm k 0) := by
      refine Summable.of_nonneg_of_le (fun _ => by dsimp [cTerm]; simp; positivity) (fun k => ?_) hu1_sum
      dsimp [cTerm]; simp only [mul_zero, Real.cos_zero, mul_one]
      have h1 : (1 : ℝ) ≤ (2 * (k : ℝ) + 1) * Real.pi := by nlinarith [Real.pi_gt_three]
      nlinarith [Real.exp_pos (-Real.pi * ((k : ℝ) + 1 / 2) ^ 2)]
    have hsum2 : Summable (fun k : ℕ => cTerm2 k 0) := by
      have : (fun k : ℕ => cTerm2 k 0) = (fun k : ℕ => -(2 * Real.exp (-Real.pi * ((k : ℝ) + 1 / 2) ^ 2) * ((2 * (k : ℝ) + 1) * Real.pi) ^ 2)) := by
        ext k; dsimp [cTerm2]; simp
      rw [this]; exact hu2_sum.neg
    refine Summable.tsum_le_tsum (fun k => ?_) hsum2 (hsum0.mul_left _)
    dsimp [cTerm, cTerm2]; simp only [mul_zero, Real.cos_zero, mul_one]
    have hk : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
    have h1 : (1 : ℝ) ≤ (2 * (k : ℝ) + 1) ^ 2 := by nlinarith
    have hmul := mul_le_mul_of_nonneg_left h1 (by positivity : (0 : ℝ) ≤ 2 * Real.exp (-Real.pi * ((k : ℝ) + 1 / 2) ^ 2) * Real.pi ^ 2)
    have heq : 2 * Real.exp (-Real.pi * ((k : ℝ) + 1 / 2) ^ 2) * ((2 * (k : ℝ) + 1) * Real.pi) ^ 2 =
        2 * Real.exp (-Real.pi * ((k : ℝ) + 1 / 2) ^ 2) * Real.pi ^ 2 * (2 * (k : ℝ) + 1) ^ 2 := by ring
    linarith
  have hP0_re : (PFn 0).re = -(1 / 4 : ℝ) * (Real.pi + (deriv (deriv θFn) 0).re / (θFn 0).re) := by
    have hθ2_im : (deriv (deriv θFn) 0).im = 0 := by
      have hd1 : ∀ w, starRingEnd ℂ (deriv θFn w) = deriv θFn (starRingEnd ℂ w) :=
        deriv_conj_eq differentiable_θFn θFn_conj
      have hd2 := deriv_conj_eq differentiable_θFn.deriv hd1 0
      simp only [map_zero] at hd2
      have him := congrArg Complex.im hd2; simp only [Complex.conj_im] at him; linarith
    have hθ0_eq : θFn 0 = ((θFn 0).re : ℂ) := Complex.ext rfl (by simp [hθ0_real])
    have hθ2_eq : deriv (deriv θFn) 0 = ((deriv (deriv θFn) 0).re : ℂ) := Complex.ext rfl (by simp [hθ2_im])
    dsimp [PFn]
    rw [deriv_θFn_zero, zero_pow (by norm_num), sub_zero, hθ0_eq, hθ2_eq]
    have hne : ((θFn 0).re : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hθ0_pos.ne'
    have hsimp : ((deriv (deriv θFn) 0).re : ℂ) * ((θFn 0).re : ℂ) / ((θFn 0).re : ℂ) ^ 2 =
        (((deriv (deriv θFn) 0).re / (θFn 0).re : ℝ) : ℂ) := by
      push_cast; field_simp [hne]
    rw [hsimp]
    have hcast : -(1 / 4 : ℂ) * ((Real.pi : ℂ) + (((deriv (deriv θFn) 0).re / (θFn 0).re : ℝ) : ℂ)) =
        ((-(1 / 4 : ℝ) * (Real.pi + (deriv (deriv θFn) 0).re / (θFn 0).re) : ℝ) : ℂ) := by push_cast; ring
    rw [hcast, Complex.ofReal_re]
    simp only [Complex.ofReal_re]
  rw [hP0_re]
  have hdiv_le : (deriv (deriv θFn) 0).re / (θFn 0).re ≤ -Real.pi ^ 2 := by
    rw [div_le_iff₀ hθ0_pos]; linarith
  have hpi3 : (3 : ℝ) < Real.pi := Real.pi_gt_three
  nlinarith

private lemma PFn_ode : ∀ z : ℂ, θFn z ≠ 0 →
    (deriv PFn z) ^ 2 = 16 * PFn z ^ 3 - 16 * PFn 0 ^ 2 * PFn z := by
  obtain ⟨r₀, c₂, Q, hr₀_pos, hr₀_le, hQ_diff, hP_eq, htend0⟩ := PFn_laurent_at_half
  let F : ℂ → ℂ := fun z => (deriv PFn z) ^ 2 - 16 * PFn z ^ 3 + 20 * c₂ * PFn z
  let isPole : ℂ → Prop := fun z => ∃ a b₀ : ℤ, z = (a : ℂ) + (b₀ : ℂ) * Complex.I + 1 / 2
  classical
  let F_ext : ℂ → ℂ := fun z => if isPole z then 0 else F z
  have hF_shift : ∀ (a b₀ : ℤ) (z : ℂ), F_ext ((a : ℂ) + (b₀ : ℂ) * Complex.I + z) = F_ext z := by
    intro a b₀ z
    dsimp [F_ext]
    have hp_iff : isPole ((a : ℂ) + (b₀ : ℂ) * Complex.I + z) ↔ isPole z := by
      constructor
      · rintro ⟨a', b', h⟩
        refine ⟨a' - a, b' - b₀, ?_⟩; push_cast; linear_combination h
      · rintro ⟨a', b', h⟩
        refine ⟨a + a', b₀ + b', ?_⟩; push_cast; linear_combination h
    by_cases hp : isPole z
    · rw [if_pos (hp_iff.mpr hp), if_pos hp]
    · rw [if_neg (mt hp_iff.mp hp), if_neg hp]
      have hθz : θFn z ≠ 0 := θFn_ne_zero_of_not_half_lattice fun a' b' h => hp ⟨a', b', h⟩
      have hP_s : PFn ((a : ℂ) + (b₀ : ℂ) * Complex.I + z) = PFn z := PFn_shift a b₀ z hθz
      have hdP_s : deriv PFn ((a : ℂ) + (b₀ : ℂ) * Complex.I + z) = deriv PFn z := by
        have hopen : IsOpen {w : ℂ | θFn w ≠ 0} :=
          differentiable_θFn.continuous.isOpen_preimage _ isOpen_ne
        have hev : (fun w => PFn ((a : ℂ) + (b₀ : ℂ) * Complex.I + w)) =ᶠ[nhds z] PFn := by
          filter_upwards [hopen.mem_nhds hθz] with w hw
          exact PFn_shift a b₀ w hw
        have hd1 : HasDerivAt (fun w => PFn ((a : ℂ) + (b₀ : ℂ) * Complex.I + w))
            (deriv PFn ((a : ℂ) + (b₀ : ℂ) * Complex.I + z)) z := by
          have hθs : θFn ((a : ℂ) + (b₀ : ℂ) * Complex.I + z) ≠ 0 := by
            rw [θFn_shift]; exact mul_ne_zero (mul_ne_zero (zpow_ne_zero a (by norm_num)) (Complex.exp_ne_zero _)) hθz
          have hc := (PFn_diff_of_ne hθs).hasDerivAt.comp z ((hasDerivAt_id z).const_add _)
          rw [mul_one] at hc; exact hc
        exact (hd1.congr_of_eventuallyEq hev.symm).unique (PFn_diff_of_ne hθz).hasDerivAt
      dsimp [F]; rw [hP_s, hdP_s]
  have hF_ext_diff : Differentiable ℂ F_ext := by
    intro z
    by_cases hp : isPole z
    · obtain ⟨a, b₀, rfl⟩ := hp
      -- By periodicity, F_ext((a + b₀*I + 1/2) + t) = F_ext(1/2 + t)
      have hdiff_half : DifferentiableAt ℂ F_ext (1 / 2 : ℂ) := by
        have hF_punct : ∀ t ∈ ball (0 : ℂ) r₀, t ≠ 0 → F_ext (1 / 2 + t) = F (1 / 2 + t) := by
          intro t ht ht0
          dsimp [F_ext]
          rw [if_neg]
          rintro ⟨a', b', h⟩
          have ht4 : ‖t‖ < 1 / 4 := lt_of_lt_of_le (by simpa [Metric.mem_ball] using ht) hr₀_le
          have hsub : t = (a' : ℂ) + (b' : ℂ) * Complex.I := by linear_combination h
          have hnorm_sq : ‖t‖ ^ 2 = (a' : ℝ) ^ 2 + (b' : ℝ) ^ 2 := by
            rw [hsub, Complex.sq_norm, Complex.normSq_apply]; simp [sq]
          have hlt1 : (a' : ℝ) ^ 2 + (b' : ℝ) ^ 2 < 1 := by nlinarith [norm_nonneg t]
          have ha0 : a' = 0 := by
            by_contra ha
            have ha_sq : (1 : ℤ) ≤ a' ^ 2 := by
              have : a' ≤ -1 ∨ 1 ≤ a' := by omega
              rcases this with h | h <;> nlinarith
            have : (1 : ℝ) ≤ (a' : ℝ) ^ 2 := by exact_mod_cast ha_sq
            nlinarith [sq_nonneg (b' : ℝ)]
          have hb0 : b' = 0 := by
            by_contra hb
            have hb_sq : (1 : ℤ) ≤ b' ^ 2 := by
              have : b' ≤ -1 ∨ 1 ≤ b' := by omega
              rcases this with h | h <;> nlinarith
            have : (1 : ℝ) ≤ (b' : ℝ) ^ 2 := by exact_mod_cast hb_sq
            nlinarith [sq_nonneg (a' : ℝ)]
          rw [ha0, hb0, Int.cast_zero, zero_mul, add_zero] at hsub; exact ht0 hsub
        have hlim : Filter.Tendsto F_ext (nhdsWithin (1 / 2 : ℂ) {(1 / 2 : ℂ)}ᶜ) (nhds 0) := by
          have hcomp : Filter.Tendsto (fun z : ℂ => z - 1 / 2)
              (nhdsWithin (1 / 2 : ℂ) {(1 / 2 : ℂ)}ᶜ) (nhdsWithin (0 : ℂ) {(0 : ℂ)}ᶜ) := by
            refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
            · have h0 : ContinuousAt (fun z : ℂ => z - 1 / 2) (1 / 2) := by fun_prop
              have h0' : Filter.Tendsto (fun z : ℂ => z - 1 / 2) (nhds (1 / 2 : ℂ)) (nhds 0) := by
                simpa [sub_self] using h0.tendsto
              exact h0'.mono_left nhdsWithin_le_nhds
            · filter_upwards [self_mem_nhdsWithin] with w hw
              exact sub_ne_zero.mpr hw
          have ht := htend0.comp hcomp
          refine ht.congr' ?_
          filter_upwards [nhdsWithin_le_nhds (isOpen_ball.mem_nhds (Metric.mem_ball_self (x := (1 / 2 : ℂ)) hr₀_pos)),
            self_mem_nhdsWithin] with w hw hne
          have hsub_mem : w - 1 / 2 ∈ ball (0 : ℂ) r₀ := by simpa [Metric.mem_ball, dist_eq_norm] using hw
          have h1 := hF_punct (w - 1 / 2) hsub_mem (sub_ne_zero.mpr hne)
          simp only [Function.comp_def, add_sub_cancel] at h1 ⊢
          exact h1.symm
        obtain ⟨r₃, hr₃_pos, hr₃_bd⟩ := Metric.tendsto_nhdsWithin_nhds.mp hlim 1 zero_lt_one
        set r₄ : ℝ := min r₀ r₃
        have hr₄_pos : 0 < r₄ := lt_min hr₀_pos hr₃_pos
        have hd_punct : DifferentiableOn ℂ F_ext (ball (1 / 2 : ℂ) r₄ \ {1 / 2}) := by
          intro w ⟨hw, hne⟩
          have hw_sub : w - 1 / 2 ∈ ball (0 : ℂ) r₀ := by
            have := Metric.ball_subset_ball (min_le_left _ _) hw
            simpa [Metric.mem_ball, dist_eq_norm] using this
          have hw_ne0 : w - 1 / 2 ≠ 0 := sub_ne_zero.mpr hne
          have hθw : θFn w ≠ 0 := by
            have h1 := hF_punct (w - 1 / 2) hw_sub hw_ne0
            -- actually prove directly via not_half_lattice
            refine θFn_ne_zero_of_not_half_lattice fun a' b' h => ?_
            have ht4 : ‖w - 1 / 2‖ < 1 / 4 := lt_of_lt_of_le (by simpa [Metric.mem_ball] using hw_sub) hr₀_le
            have hsub : w - 1 / 2 = (a' : ℂ) + (b' : ℂ) * Complex.I := by linear_combination h
            have hnorm_sq : ‖w - 1 / 2‖ ^ 2 = (a' : ℝ) ^ 2 + (b' : ℝ) ^ 2 := by
              rw [hsub, Complex.sq_norm, Complex.normSq_apply]; simp [sq]
            have hlt1 : (a' : ℝ) ^ 2 + (b' : ℝ) ^ 2 < 1 := by nlinarith [norm_nonneg (w - 1 / 2)]
            have ha0 : a' = 0 := by
              by_contra ha
              have ha_sq : (1 : ℤ) ≤ a' ^ 2 := by
                have : a' ≤ -1 ∨ 1 ≤ a' := by omega
                rcases this with h | h <;> nlinarith
              have : (1 : ℝ) ≤ (a' : ℝ) ^ 2 := by exact_mod_cast ha_sq
              nlinarith [sq_nonneg (b' : ℝ)]
            have hb0 : b' = 0 := by
              by_contra hb
              have hb_sq : (1 : ℤ) ≤ b' ^ 2 := by
                have : b' ≤ -1 ∨ 1 ≤ b' := by omega
                rcases this with h | h <;> nlinarith
              have : (1 : ℝ) ≤ (b' : ℝ) ^ 2 := by exact_mod_cast hb_sq
              nlinarith [sq_nonneg (a' : ℝ)]
            rw [ha0, hb0, Int.cast_zero, zero_mul, add_zero] at hsub; exact hw_ne0 hsub
          have hP_da : DifferentiableOn ℂ PFn {u : ℂ | θFn u ≠ 0} :=
            fun u hu => (PFn_diff_of_ne hu).differentiableWithinAt
          have hopen : IsOpen {u : ℂ | θFn u ≠ 0} :=
            differentiable_θFn.continuous.isOpen_preimage _ isOpen_ne
          have hdP_da : DifferentiableAt ℂ (deriv PFn) w :=
            (hP_da.deriv hopen).differentiableAt (hopen.mem_nhds hθw)
          have hF_da : DifferentiableAt ℂ F w := by
            dsimp [F]
            exact ((hdP_da.pow 2).sub ((differentiableAt_const 16).mul ((PFn_diff_of_ne hθw).pow 3))).add
              ((differentiableAt_const _).mul (PFn_diff_of_ne hθw))
          have hev : F_ext =ᶠ[nhds w] F := by
            filter_upwards [(isOpen_ball.inter isOpen_ne).mem_nhds ⟨hw, hne⟩] with u ⟨hu, hune⟩
            have hu_sub : u - 1 / 2 ∈ ball (0 : ℂ) r₀ := by
              have := Metric.ball_subset_ball (min_le_left _ _) hu
              simpa [Metric.mem_ball, dist_eq_norm] using this
            have := hF_punct (u - 1 / 2) hu_sub (sub_ne_zero.mpr hune)
            simpa only [add_sub_cancel] using this
          exact (hF_da.congr_of_eventuallyEq hev).differentiableWithinAt
        have hbdd : BddAbove (norm ∘ F_ext '' (ball (1 / 2 : ℂ) r₄ \ {1 / 2})) := by
          refine ⟨1, ?_⟩
          rintro _ ⟨w, ⟨hw, hne⟩, rfl⟩
          have hw3 : dist w (1 / 2) < r₃ := lt_of_lt_of_le (Metric.mem_ball.mp hw) (min_le_right _ _)
          have := hr₃_bd hne hw3
          simpa [dist_zero_right] using this.le
        have hrem := Complex.differentiableOn_update_limUnder_of_bddAbove
          (isOpen_ball.mem_nhds (Metric.mem_ball_self hr₄_pos)) hd_punct hbdd
        have hlim_eq : limUnder (nhdsWithin (1 / 2 : ℂ) {(1 / 2 : ℂ)}ᶜ) F_ext = 0 := hlim.limUnder_eq
        have hF_half : F_ext (1 / 2 : ℂ) = 0 := by
          dsimp [F_ext]; rw [if_pos ⟨0, 0, by simp⟩]
        have hupd_eq : Function.update F_ext (1 / 2 : ℂ) (limUnder (nhdsWithin (1 / 2 : ℂ) {(1 / 2 : ℂ)}ᶜ) F_ext) = F_ext := by
          rw [hlim_eq, ← hF_half, Function.update_eq_self]
        rw [hupd_eq] at hrem
        exact hrem.differentiableAt (isOpen_ball.mem_nhds (Metric.mem_ball_self hr₄_pos))
      have hfun : F_ext = fun w => F_ext (w - ((a : ℂ) + (b₀ : ℂ) * Complex.I)) := by
        ext w
        have := hF_shift a b₀ (w - ((a : ℂ) + (b₀ : ℂ) * Complex.I))
        simpa [add_sub_cancel] using this
      rw [hfun]
      have hsub_d : DifferentiableAt ℂ (fun w : ℂ => w - ((a : ℂ) + (b₀ : ℂ) * Complex.I))
          ((a : ℂ) + (b₀ : ℂ) * Complex.I + 1 / 2) :=
        differentiableAt_id.sub (differentiableAt_const _)
      have harg : (a : ℂ) + (b₀ : ℂ) * Complex.I + 1 / 2 - ((a : ℂ) + (b₀ : ℂ) * Complex.I) = 1 / 2 := by ring
      have hdiff_at : DifferentiableAt ℂ F_ext
          ((a : ℂ) + (b₀ : ℂ) * Complex.I + 1 / 2 - ((a : ℂ) + (b₀ : ℂ) * Complex.I)) := by
        rwa [harg]
      exact hdiff_at.comp ((a : ℂ) + (b₀ : ℂ) * Complex.I + 1 / 2) hsub_d
    · have hθz : θFn z ≠ 0 := θFn_ne_zero_of_not_half_lattice fun a b₀ h => hp ⟨a, b₀, h⟩
      have hopen : IsOpen {u : ℂ | θFn u ≠ 0} :=
        differentiable_θFn.continuous.isOpen_preimage _ isOpen_ne
      have hP_da : DifferentiableOn ℂ PFn {u : ℂ | θFn u ≠ 0} :=
        fun u hu => (PFn_diff_of_ne hu).differentiableWithinAt
      have hdP_da : DifferentiableAt ℂ (deriv PFn) z :=
        (hP_da.deriv hopen).differentiableAt (hopen.mem_nhds hθz)
      have hF_da : DifferentiableAt ℂ F z := by
        dsimp [F]
        exact ((hdP_da.pow 2).sub ((differentiableAt_const 16).mul ((PFn_diff_of_ne hθz).pow 3))).add
          ((differentiableAt_const _).mul (PFn_diff_of_ne hθz))
      have hev : F_ext =ᶠ[nhds z] F := by
        filter_upwards [hopen.mem_nhds hθz] with u hu
        dsimp [F_ext]; rw [if_neg]
        rintro ⟨a, b₀, rfl⟩
        apply hu
        rw [θFn_shift, θFn_half_zero, mul_zero]
      exact hF_da.congr_of_eventuallyEq hev
  have hF_bdd : Bornology.IsBounded (Set.range F_ext) := by
    have hcomp : IsCompact (closedBall (0 : ℂ) 1) := isCompact_closedBall 0 1
    obtain ⟨C, hC⟩ := hcomp.exists_bound_of_continuousOn hF_ext_diff.continuous.continuousOn
    rw [Metric.isBounded_iff_subset_closedBall 0]
    refine ⟨max C 0, ?_⟩
    rintro _ ⟨z, rfl⟩
    set a : ℤ := ⌊z.re + 1 / 2⌋
    set b₀ : ℤ := ⌊z.im + 1 / 2⌋
    set w : ℂ := z - ((a : ℂ) + (b₀ : ℂ) * Complex.I)
    have hz_eq : z = (a : ℂ) + (b₀ : ℂ) * Complex.I + w := by dsimp [w]; ring
    have hw_re : |w.re| ≤ 1 / 2 := by
      have : w.re = z.re - (a : ℝ) := by dsimp [w]; simp
      rw [this, abs_le]
      constructor <;> linarith [Int.floor_le (z.re + 1 / 2), Int.lt_floor_add_one (z.re + 1 / 2)]
    have hw_im : |w.im| ≤ 1 / 2 := by
      have : w.im = z.im - (b₀ : ℝ) := by dsimp [w]; simp
      rw [this, abs_le]
      constructor <;> linarith [Int.floor_le (z.im + 1 / 2), Int.lt_floor_add_one (z.im + 1 / 2)]
    have hw_mem : w ∈ closedBall (0 : ℂ) 1 := by
      rw [Metric.mem_closedBall, dist_zero_right]
      have hsq : ‖w‖ ^ 2 ≤ 1 := by
        rw [Complex.sq_norm, Complex.normSq_apply]
        have h1 : w.re ^ 2 ≤ 1 / 4 := by rw [← sq_abs]; exact le_trans (pow_le_pow_left₀ (abs_nonneg _) hw_re 2) (by norm_num)
        have h2 : w.im ^ 2 ≤ 1 / 4 := by rw [← sq_abs]; exact le_trans (pow_le_pow_left₀ (abs_nonneg _) hw_im 2) (by norm_num)
        nlinarith
      nlinarith [norm_nonneg w]
    rw [hz_eq, hF_shift, Metric.mem_closedBall, dist_zero_right]
    exact le_trans (hC w hw_mem) (le_max_left _ _)
  have hF_ext_zero : ∀ z : ℂ, F_ext z = 0 := by
    intro z
    have h1 := Complex.liouville_theorem_aux hF_ext_diff hF_bdd z (1 / 2 : ℂ)
    have h2 : F_ext (1 / 2 : ℂ) = 0 := by dsimp [F_ext]; rw [if_pos ⟨0, 0, by simp⟩]
    rw [h1, h2]
  have hF_zero : ∀ z : ℂ, θFn z ≠ 0 → F z = 0 := by
    intro z hθ
    have h1 := hF_ext_zero z
    dsimp [F_ext] at h1
    rw [if_neg] at h1
    · exact h1
    · rintro ⟨a, b₀, rfl⟩; apply hθ; rw [θFn_shift, θFn_half_zero, mul_zero]
  -- Evaluate at z = 0 to identify 20 * c₂ = 16 * PFn 0 ^ 2
  have hθ0_ne : θFn 0 ≠ 0 := θFn_ne_zero_of_norm_lt_half (by simp)
  have hdP0 : deriv PFn 0 = 0 := by
    have hd : HasDerivAt (fun z => PFn (-z)) (-deriv PFn 0) 0 := by
      have h1 : HasDerivAt PFn (deriv PFn 0) (-0) := by simpa using (PFn_diff_of_ne hθ0_ne).hasDerivAt
      have hc := HasDerivAt.comp (0 : ℂ) h1 (hasDerivAt_id (0 : ℂ)).neg
      rw [mul_neg_one] at hc; exact hc
    have hfun : (fun z => PFn (-z)) = PFn := funext PFn_neg
    rw [hfun] at hd
    have heq := hd.unique (PFn_diff_of_ne hθ0_ne).hasDerivAt
    exact (mul_eq_zero.mp (by linear_combination -heq : 2 * deriv PFn 0 = 0)).resolve_left (by norm_num)
  have hP0_ne : PFn 0 ≠ 0 := by
    intro h0; have := PFn_zero_re_pos.1; rw [h0, Complex.zero_re] at this; linarith
  have hc2_eq : 20 * c₂ = 16 * PFn 0 ^ 2 := by
    have h0 := hF_zero 0 hθ0_ne
    dsimp [F] at h0
    rw [hdP0, zero_pow (by norm_num), zero_sub] at h0
    have hfac : (20 * c₂ - 16 * PFn 0 ^ 2) * PFn 0 = 0 := by linear_combination h0
    exact sub_eq_zero.mp ((mul_eq_zero.mp hfac).resolve_right hP0_ne)
  intro z hθ
  have hz := hF_zero z hθ
  dsimp [F] at hz
  rw [hc2_eq] at hz
  linear_combination hz

private lemma PFn_zero_eq_omega_sq :
    PFn 0 = ((∫ t in Set.Ioo (0 : ℝ) 1, 1 / Real.sqrt (1 - t ^ 4) : ℝ) : ℂ) ^ 2 := by
  let p : ℝ → ℝ := fun x => (PFn (x : ℂ)).re
  have hP_real : ∀ x : ℝ, PFn (x : ℂ) = (p x : ℂ) := by
    intro x
    apply Complex.ext
    · rfl
    · have h := PFn_conj (x : ℂ)
      simp only [Complex.conj_ofReal] at h
      have him := congrArg Complex.im h; simp only [Complex.conj_im] at him
      simp only [Complex.ofReal_im]; linarith
  have hθ_real_ne : ∀ x : ℝ, 0 ≤ x → x < 1 / 2 → θFn (x : ℂ) ≠ 0 := by
    intro x hx0 hx1
    apply θFn_ne_zero_of_norm_lt_half
    rw [Complex.norm_real, Real.norm_of_nonneg hx0]; exact hx1
  have hp_diff : ∀ x : ℝ, 0 ≤ x → x < 1 / 2 →
      HasDerivAt p (deriv PFn (x : ℂ)).re x ∧ deriv PFn (x : ℂ) = ((deriv p x : ℝ) : ℂ) := by
    intro x hx0 hx1
    have hd_c : HasDerivAt (fun t : ℝ => PFn (t : ℂ)) (deriv PFn (x : ℂ)) x := by
      simpa using (PFn_diff_of_ne (hθ_real_ne x hx0 hx1)).hasDerivAt.comp_ofReal
    have hd_r : HasDerivAt p (deriv PFn (x : ℂ)).re x :=
      Complex.reCLM.hasFDerivAt.comp_hasDerivAt x hd_c
    have hd_c' : HasDerivAt (fun t : ℝ => (p t : ℂ)) ((deriv p x : ℝ) : ℂ) x :=
      hd_r.ofReal_comp.congr_deriv (by rw [hd_r.deriv])
    have hfun : (fun t : ℝ => PFn (t : ℂ)) = (fun t : ℝ => (p t : ℂ)) := funext hP_real
    rw [hfun] at hd_c
    exact ⟨hd_r, hd_c.unique hd_c'⟩
  have hp_ode : ∀ x : ℝ, 0 ≤ x → x < 1 / 2 →
      (deriv p x) ^ 2 = 16 * p x * (p x ^ 2 - p 0 ^ 2) := by
    intro x hx0 hx1
    have h1 := PFn_ode (x : ℂ) (hθ_real_ne x hx0 hx1)
    rw [(hp_diff x hx0 hx1).2, hP_real x, show (0 : ℂ) = ((0 : ℝ) : ℂ) by simp, hP_real 0] at h1
    have h2 : ((deriv p x) ^ 2 : ℝ) = 16 * p x ^ 3 - 16 * p 0 ^ 2 * p x := by
      have := congrArg Complex.re h1
      norm_cast at this
    linarith
  have hp0_pos : 0 < p 0 := PFn_zero_re_pos.1
  have hp_cont : ContinuousOn p (Set.Ico 0 (1 / 2)) :=
    fun x hx => ((hp_diff x hx.1 hx.2).1.continuousAt).continuousWithinAt
  have hp_deriv_cont : ContinuousOn (deriv p) (Set.Ico 0 (1 / 2)) := by
    intro x hx
    have hθ_open : IsOpen {z : ℂ | θFn z ≠ 0} :=
      differentiable_θFn.continuous.isOpen_preimage _ isOpen_ne
    have hP_do : DifferentiableOn ℂ PFn {z : ℂ | θFn z ≠ 0} :=
      fun z hz => (PFn_diff_of_ne hz).differentiableWithinAt
    have hdP_cont : ContinuousAt (deriv PFn) (x : ℂ) :=
      ((hP_do.deriv hθ_open).differentiableAt (hθ_open.mem_nhds (hθ_real_ne x hx.1 hx.2))).continuousAt
    have hc : ContinuousAt (fun t : ℝ => (deriv PFn (t : ℂ)).re) x :=
      Complex.continuous_re.continuousAt.comp (hdP_cont.comp Complex.continuous_ofReal.continuousAt)
    have hev : (fun t : ℝ => (deriv PFn (t : ℂ)).re) =ᶠ[nhdsWithin x (Set.Ico 0 (1 / 2))] deriv p := by
      filter_upwards [self_mem_nhdsWithin] with t ht
      exact (hp_diff t ht.1 ht.2).1.deriv.symm
    exact (hc.continuousWithinAt).congr_of_eventuallyEq hev.symm (hp_diff x hx.1 hx.2).1.deriv
  obtain ⟨r₀, _, Q, hr₀_pos, hr₀_le, hQ_diff, hP_eq, _⟩ := PFn_laurent_at_half
  have hQ_cont0 : ContinuousAt Q 0 :=
    (hQ_diff.differentiableAt (isOpen_ball.mem_nhds (Metric.mem_ball_self hr₀_pos))).continuousAt
  have hp_tend_top : Filter.Tendsto p (nhdsWithin (1 / 2 : ℝ) (Set.Iio (1 / 2))) Filter.atTop := by
    have h1 : Filter.Tendsto (fun x : ℝ => (1 / (4 * (x - 1 / 2) ^ 2) : ℝ) + (Q ((x - 1 / 2 : ℝ) : ℂ)).re)
        (nhdsWithin (1 / 2 : ℝ) (Set.Iio (1 / 2))) Filter.atTop := by
      have hinv : Filter.Tendsto (fun x : ℝ => (1 / (4 * (x - 1 / 2) ^ 2) : ℝ))
          (nhdsWithin (1 / 2 : ℝ) (Set.Iio (1 / 2))) Filter.atTop := by
        have hsq : Filter.Tendsto (fun x : ℝ => (x - 1 / 2) ^ 2)
            (nhdsWithin (1 / 2 : ℝ) (Set.Iio (1 / 2))) (nhdsWithin 0 (Set.Ioi 0)) := by
          refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
          · have h0 : ContinuousAt (fun x : ℝ => (x - 1 / 2) ^ 2) (1 / 2) := by fun_prop
            have h0' : Filter.Tendsto (fun x : ℝ => (x - 1 / 2) ^ 2) (nhds (1 / 2 : ℝ)) (nhds 0) := by
              simpa [sub_self] using h0.tendsto
            exact h0'.mono_left nhdsWithin_le_nhds
          · filter_upwards [self_mem_nhdsWithin] with x hx
            have hx' : x < 1 / 2 := hx
            exact sq_pos_of_ne_zero (sub_ne_zero.mpr (ne_of_lt hx'))
        have hinv0 : Filter.Tendsto (fun x : ℝ => ((x - 1 / 2) ^ 2)⁻¹)
            (nhdsWithin (1 / 2 : ℝ) (Set.Iio (1 / 2))) Filter.atTop :=
          tendsto_inv_nhdsGT_zero.comp hsq
        have hmul := Filter.Tendsto.const_mul_atTop (by norm_num : (0 : ℝ) < 1 / 4) hinv0
        refine hmul.congr fun x => by rw [one_div, ← mul_inv, ← one_div]
      have hq : Filter.Tendsto (fun x : ℝ => (Q ((x - 1 / 2 : ℝ) : ℂ)).re)
          (nhdsWithin (1 / 2 : ℝ) (Set.Iio (1 / 2))) (nhds (Q 0).re) := by
        have hsub : Filter.Tendsto (fun x : ℝ => ((x - 1 / 2 : ℝ) : ℂ)) (nhds (1 / 2 : ℝ)) (nhds (0 : ℂ)) := by
          have h0 : ContinuousAt (fun x : ℝ => ((x - 1 / 2 : ℝ) : ℂ)) (1 / 2) := by fun_prop
          simpa [sub_self] using h0.tendsto
        exact (Complex.continuous_re.continuousAt.tendsto.comp (hQ_cont0.tendsto.comp hsub)).mono_left nhdsWithin_le_nhds
      exact Filter.Tendsto.atTop_add hinv hq
    refine h1.congr' ?_
    filter_upwards [nhdsWithin_le_nhds ((isOpen_Ioo (a := 1 / 2 - r₀) (b := 1 / 2 + r₀)).mem_nhds (x := (1 / 2 : ℝ)) ⟨by linarith, by linarith⟩),
      self_mem_nhdsWithin] with x hx hlt
    have hmem : ((x - 1 / 2 : ℝ) : ℂ) ∈ ball (0 : ℂ) r₀ := by
      rw [Metric.mem_ball, dist_zero_right, Complex.norm_real, Real.norm_eq_abs, abs_lt]
      exact ⟨by linarith [hx.1], by linarith [hx.2]⟩
    have hne0 : ((x - 1 / 2 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (sub_ne_zero.mpr (ne_of_lt hlt))
    have heq := hP_eq ((x - 1 / 2 : ℝ) : ℂ) hmem hne0
    have harg : (1 / 2 : ℂ) + ((x - 1 / 2 : ℝ) : ℂ) = (x : ℂ) := by push_cast; ring
    rw [harg] at heq
    dsimp [p]; rw [heq]
    have hcast : (1 : ℂ) / (4 * ((x - 1 / 2 : ℝ) : ℂ) ^ 2) = (((1 / (4 * (x - 1 / 2) ^ 2) : ℝ) : ℂ)) := by push_cast; ring
    rw [hcast, Complex.add_re, Complex.ofReal_re]
  -- Second derivative at 0: deriv (deriv p) 0 = 16 * p 0 ^ 2 > 0
  have hdp_pos_near0 : ∀ᶠ x : ℝ in nhdsWithin (0 : ℝ) (Set.Ioi 0), 0 < deriv p x := by
    have hP_ne_ball : ∀ z ∈ ball (0 : ℂ) (1 / 2), θFn z ≠ 0 := fun z hz =>
      θFn_ne_zero_of_norm_lt_half (by simpa [Metric.mem_ball] using hz)
    have hP_do : DifferentiableOn ℂ PFn (ball 0 (1 / 2)) :=
      fun z hz => (PFn_diff_of_ne (hP_ne_ball z hz)).differentiableWithinAt
    have hdP_ne_ident : ∃ z ∈ ball (0 : ℂ) (1 / 2), deriv PFn z ≠ 0 := by
      by_contra hall; push Not at hall
      have hconst : ∀ x ∈ ball (0 : ℂ) (1 / 2), ∀ y ∈ ball (0 : ℂ) (1 / 2), PFn x = PFn y :=
        fun x hx y hy => (convex_ball (0 : ℂ) (1 / 2)).is_const_of_fderivWithin_eq_zero hP_do
          (fun z hz => by
            rw [fderivWithin_of_isOpen isOpen_ball hz]
            have := (hP_do.differentiableAt (isOpen_ball.mem_nhds hz)).hasDerivAt.hasFDerivAt.fderiv
            rw [this, hall z hz]; ext; simp) hx hy
      obtain ⟨x, ⟨hx_p, hx_pos⟩, hx_lt⟩ := ((hp_tend_top.eventually (Filter.eventually_gt_atTop (p 0))).and
        (nhdsWithin_le_nhds ((isOpen_Ioi (a := (0 : ℝ))).mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))) |>.and
        self_mem_nhdsWithin).exists
      have hx_pos' : 0 < x := hx_pos
      have hx_lt' : x < 1 / 2 := hx_lt
      have hmem : (x : ℂ) ∈ ball (0 : ℂ) (1 / 2) := by
        rw [Metric.mem_ball, dist_zero_right, Complex.norm_real, Real.norm_of_nonneg hx_pos'.le]
        exact hx_lt'
      have heq := hconst (x : ℂ) hmem 0 (Metric.mem_ball_self (by norm_num))
      have hre := congrArg Complex.re heq
      change p x = p 0 at hre
      linarith [hx_p]
    have hode2_all : ∀ z ∈ ball (0 : ℂ) (1 / 2), deriv (deriv PFn) z = 8 * (3 * PFn z ^ 2 - PFn 0 ^ 2) := by
      have hprod_zero : ∀ z ∈ ball (0 : ℂ) (1 / 2),
          deriv PFn z * (deriv (deriv PFn) z - 8 * (3 * PFn z ^ 2 - PFn 0 ^ 2)) = 0 := by
        intro z hz
        have hev : (fun w => (deriv PFn w) ^ 2) =ᶠ[nhds z] (fun w => 16 * PFn w ^ 3 - 16 * PFn 0 ^ 2 * PFn w) := by
          filter_upwards [isOpen_ball.mem_nhds hz] with w hw
          exact PFn_ode w (hP_ne_ball w hw)
        have hd1 : HasDerivAt (fun w => (deriv PFn w) ^ 2) (2 * deriv PFn z * deriv (deriv PFn) z) z := by
          have h0 := ((hP_do.deriv isOpen_ball).differentiableAt (isOpen_ball.mem_nhds hz)).hasDerivAt.pow 2
          have heq : ((2 : ℕ) : ℂ) * deriv PFn z ^ (2 - 1) * deriv (deriv PFn) z =
              2 * deriv PFn z * deriv (deriv PFn) z := by push_cast; ring
          rwa [heq] at h0
        have hd2 : HasDerivAt (fun w => 16 * PFn w ^ 3 - 16 * PFn 0 ^ 2 * PFn w)
            (16 * (3 * PFn z ^ 2 - PFn 0 ^ 2) * deriv PFn z) z := by
          have hp_d := (hP_do.differentiableAt (isOpen_ball.mem_nhds hz)).hasDerivAt
          have h0 := ((hp_d.pow 3).const_mul 16).sub (hp_d.const_mul (16 * PFn 0 ^ 2))
          have heq : 16 * (((3 : ℕ) : ℂ) * PFn z ^ (3 - 1) * deriv PFn z) - 16 * PFn 0 ^ 2 * deriv PFn z =
              16 * (3 * PFn z ^ 2 - PFn 0 ^ 2) * deriv PFn z := by push_cast; ring
          rwa [heq] at h0
        have heq := (hd1.congr_of_eventuallyEq hev.symm).unique hd2
        have h2 : 2 * (deriv PFn z * (deriv (deriv PFn) z - 8 * (3 * PFn z ^ 2 - PFn 0 ^ 2))) = 0 := by
          linear_combination heq
        exact (mul_eq_zero.mp h2).resolve_left (by norm_num)
      obtain ⟨z₀, hz₀_mem, hz₀_ne⟩ := hdP_ne_ident
      have hev_eq : (deriv (deriv PFn)) =ᶠ[nhds z₀] (fun z => 8 * (3 * PFn z ^ 2 - PFn 0 ^ 2)) := by
        filter_upwards [((hP_do.deriv isOpen_ball).continuousOn.isOpen_inter_preimage isOpen_ball isOpen_ne).mem_nhds ⟨hz₀_mem, hz₀_ne⟩] with z ⟨hz_b, hz_ne⟩
        exact sub_eq_zero.mp ((mul_eq_zero.mp (hprod_zero z hz_b)).resolve_left hz_ne)
      have han1 : AnalyticOnNhd ℂ (deriv (deriv PFn)) (ball 0 (1 / 2)) :=
        ((hP_do.deriv isOpen_ball).deriv isOpen_ball).analyticOnNhd isOpen_ball
      have han2 : AnalyticOnNhd ℂ (fun z => 8 * (3 * PFn z ^ 2 - PFn 0 ^ 2)) (ball 0 (1 / 2)) :=
        (((differentiableOn_const 8).mul (((differentiableOn_const 3).mul (hP_do.pow 2)).sub (differentiableOn_const _)))).analyticOnNhd isOpen_ball
      have heqOn := han1.eqOn_of_preconnected_of_eventuallyEq han2 (convex_ball (0 : ℂ) (1 / 2)).isPreconnected hz₀_mem hev_eq
      intro z hz; exact heqOn hz
    have hd2_0 : HasDerivAt (deriv p) (16 * p 0 ^ 2) 0 := by
      have hd_c2 : HasDerivAt (fun t : ℝ => deriv PFn (t : ℂ)) (deriv (deriv PFn) 0) 0 := by
        simpa using ((hP_do.deriv isOpen_ball).differentiableAt (isOpen_ball.mem_nhds (Metric.mem_ball_self (by norm_num)))).hasDerivAt.comp_ofReal
      have hd_r2 : HasDerivAt (fun t : ℝ => (deriv PFn (t : ℂ)).re) (deriv (deriv PFn) 0).re 0 :=
        Complex.reCLM.hasFDerivAt.comp_hasDerivAt 0 hd_c2
      have hval : (deriv (deriv PFn) 0).re = 16 * p 0 ^ 2 := by
        rw [hode2_all 0 (Metric.mem_ball_self (by norm_num)), show (0 : ℂ) = ((0 : ℝ) : ℂ) by simp, hP_real 0]
        have hcast : (8 : ℂ) * (3 * (p 0 : ℂ) ^ 2 - (p 0 : ℂ) ^ 2) = (((16 * p 0 ^ 2 : ℝ) : ℂ)) := by push_cast; ring
        rw [hcast, Complex.ofReal_re]
      rw [hval] at hd_r2
      have hev : (fun t : ℝ => (deriv PFn (t : ℂ)).re) =ᶠ[nhds (0 : ℝ)] deriv p := by
        filter_upwards [(isOpen_Ioo (a := -(1 / 2 : ℝ)) (b := 1 / 2)).mem_nhds ⟨by norm_num, by norm_num⟩] with t ht
        have ht_b : (t : ℂ) ∈ ball (0 : ℂ) (1 / 2) := by
          rw [Metric.mem_ball, dist_zero_right, Complex.norm_real, Real.norm_eq_abs, abs_lt]; exact ht
        have hd_ct : HasDerivAt (fun u : ℝ => PFn (u : ℂ)) (deriv PFn (t : ℂ)) t := by
          simpa using (hP_do.differentiableAt (isOpen_ball.mem_nhds ht_b)).hasDerivAt.comp_ofReal
        exact (Complex.reCLM.hasFDerivAt.comp_hasDerivAt t hd_ct).deriv.symm
      exact hd_r2.congr_of_eventuallyEq hev.symm
    have hdp0 : deriv p 0 = 0 := by
      have hp0_d : HasDerivAt p (deriv p 0) 0 := by
        have h0 := (hp_diff 0 le_rfl (by norm_num)).1
        rwa [← h0.deriv] at h0
      have hd : HasDerivAt (fun t : ℝ => p (-t)) (-deriv p 0) 0 := by
        have h1 : HasDerivAt p (deriv p 0) (-0) := by simpa using hp0_d
        have hc := HasDerivAt.comp (0 : ℝ) h1 (hasDerivAt_id (0 : ℝ)).neg
        rw [mul_neg_one] at hc; exact hc
      have hfun : (fun t : ℝ => p (-t)) = p := by
        ext t; dsimp [p]; rw [Complex.ofReal_neg, PFn_neg]
      rw [hfun] at hd
      have heq := hd.unique hp0_d
      linarith
    have hslope := hasDerivAt_iff_tendsto_slope_zero.mp hd2_0
    have hpos : ∀ᶠ t : ℝ in nhdsWithin (0 : ℝ) (Set.Ioi 0), 0 < t⁻¹ * (deriv p t - deriv p 0) := by
      have hmono := hslope.mono_left (nhdsWithin_mono 0 (fun t (ht : 0 < t) => ne_of_gt ht))
      exact (hmono.eventually (lt_mem_nhds (by positivity : (0 : ℝ) < 16 * p 0 ^ 2))).mono fun t ht => by
        simpa [smul_eq_mul] using ht
    filter_upwards [hpos, self_mem_nhdsWithin] with t ht ht0
    rw [hdp0, sub_zero] at ht
    have hmul := mul_lt_mul_of_pos_left ht ht0
    rwa [mul_zero, ← mul_assoc, mul_inv_cancel₀ ht0.ne', one_mul] at hmul
  -- Show ∀ x ∈ (0, 1/2), 0 < deriv p x ∧ p 0 < p x
  have hp_pos_inc : ∀ x : ℝ, 0 < x → x < 1 / 2 → 0 < deriv p x ∧ p 0 < p x := by
    have hno_zero : ∀ x : ℝ, 0 < x → x < 1 / 2 → 0 < deriv p x := by
      by_contra h
      push Not at h
      obtain ⟨x₁, hx₁0, hx₁_lt, hle0⟩ := h
      let S : Set ℝ := {x ∈ Set.Ioc 0 x₁ | deriv p x ≤ 0}
      have hSne : S.Nonempty := ⟨x₁, ⟨hx₁0, le_rfl⟩, hle0⟩
      have hSbdd : BddBelow S := ⟨0, fun x hx => hx.1.1.le⟩
      set x₀ : ℝ := sInf S
      obtain ⟨δ, hδ_pos, hδ⟩ := Metric.mem_nhdsWithin_iff.mp hdp_pos_near0
      have hx₀_ge : min δ x₁ ≤ x₀ := by
        refine le_csInf hSne fun x hx => ?_
        by_contra hlt
        push Not at hlt
        have hx_pos : 0 < x := hx.1.1
        have hx_lt_δ : x < δ := lt_of_lt_of_le hlt (min_le_left _ _)
        have hpos_x : 0 < deriv p x :=
          hδ ⟨by simpa [Metric.mem_ball, Real.dist_eq, abs_of_pos hx_pos] using hx_lt_δ, hx_pos⟩
        linarith [hx.2]
      have hx₀_pos : 0 < x₀ := lt_of_lt_of_le (lt_min hδ_pos hx₁0) hx₀_ge
      have hx₀_le : x₀ ≤ x₁ := csInf_le hSbdd ⟨⟨hx₁0, le_rfl⟩, hle0⟩
      have hx₀_lt : x₀ < 1 / 2 := lt_of_le_of_lt hx₀_le hx₁_lt
      have hpos_before : ∀ x ∈ Set.Ioo 0 x₀, 0 < deriv p x := by
        intro x hx
        by_contra hle; push Not at hle
        have hmem : x ∈ S := ⟨⟨hx.1, le_trans hx.2.le hx₀_le⟩, hle⟩
        linarith [csInf_le hSbdd hmem, hx.2]
      have hdp_x₀_le : deriv p x₀ ≤ 0 := by
        have hS_eq : S = {x ∈ Set.Icc (min δ x₁) x₁ | deriv p x ≤ 0} := by
          ext x; constructor
          · intro hx; exact ⟨⟨le_trans hx₀_ge (csInf_le hSbdd hx), hx.1.2⟩, hx.2⟩
          · intro hx; exact ⟨⟨lt_of_lt_of_le (lt_min hδ_pos hx₁0) hx.1.1, hx.1.2⟩, hx.2⟩
        have hSclosed : IsClosed S := by
          rw [hS_eq]
          have hc : ContinuousOn (deriv p) (Set.Icc (min δ x₁) x₁) :=
            hp_deriv_cont.mono fun x hx => ⟨le_trans (lt_min hδ_pos hx₁0).le hx.1, lt_of_le_of_lt hx.2 hx₁_lt⟩
          exact hc.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic
        exact (hSclosed.csInf_mem hSne hSbdd).2
      have hdp_x₀_ge : 0 ≤ deriv p x₀ := by
        have ht : Filter.Tendsto (deriv p) (nhdsWithin x₀ (Set.Ioo 0 x₀)) (nhds (deriv p x₀)) :=
          (hp_deriv_cont x₀ ⟨hx₀_pos.le, hx₀_lt⟩).mono_left (nhdsWithin_mono x₀ fun x hx => ⟨hx.1.le, lt_trans hx.2 hx₀_lt⟩)
        have hne_bot : (nhdsWithin x₀ (Set.Ioo 0 x₀)).NeBot :=
          mem_closure_iff_nhdsWithin_neBot.mp (by rw [closure_Ioo hx₀_pos.ne]; exact ⟨hx₀_pos.le, le_rfl⟩)
        exact ge_of_tendsto ht (Filter.eventually_of_mem self_mem_nhdsWithin fun x hx => (hpos_before x hx).le)
      have hdp_x₀_zero : deriv p x₀ = 0 := le_antisymm hdp_x₀_le hdp_x₀_ge
      have hp_strict : p 0 < p x₀ := by
        have hsm := strictMonoOn_of_deriv_pos (convex_Icc 0 x₀)
          (hp_cont.mono fun x hx => ⟨hx.1, lt_of_le_of_lt hx.2 hx₀_lt⟩)
          (fun x hx => by rw [interior_Icc] at hx; exact hpos_before x hx)
        exact hsm ⟨le_rfl, hx₀_pos.le⟩ ⟨hx₀_pos.le, le_rfl⟩ hx₀_pos
      have hode_x₀ := hp_ode x₀ hx₀_pos.le hx₀_lt
      rw [hdp_x₀_zero, zero_pow (by norm_num)] at hode_x₀
      have hpx_pos : 0 < p x₀ := lt_trans hp0_pos hp_strict
      have hsq_pos : 0 < p x₀ ^ 2 - p 0 ^ 2 := by nlinarith
      nlinarith
    intro x hx0 hx1
    refine ⟨hno_zero x hx0 hx1, ?_⟩
    have hsm := strictMonoOn_of_deriv_pos (convex_Icc 0 x)
      (hp_cont.mono fun t ht => ⟨ht.1, lt_of_le_of_lt ht.2 hx1⟩)
      (fun t ht => by rw [interior_Icc] at ht; exact hno_zero t ht.1 (lt_trans ht.2 hx1))
    exact hsm ⟨le_rfl, hx0.le⟩ ⟨hx0.le, le_rfl⟩ hx0
  -- Change of variables: t(x) = sqrt(p 0 / p x) on (0, 1/2)
  let tFn : ℝ → ℝ := fun x => Real.sqrt (p 0 / p x)
  have ht_deriv : ∀ x : ℝ, 0 < x → x < 1 / 2 →
      HasDerivAt tFn (-(2 * Real.sqrt (p 0) * Real.sqrt (1 - tFn x ^ 4))) x := by
    intro x hx0 hx1
    obtain ⟨hdp_pos, hp_gt⟩ := hp_pos_inc x hx0 hx1
    have hpx_pos : 0 < p x := lt_trans hp0_pos hp_gt
    have hp_d : HasDerivAt p (deriv p x) x := by
      have := (hp_diff x hx0.le hx1).1; rwa [← this.deriv] at this
    have hdiv_d : HasDerivAt (fun u => p 0 / p u) (-(p 0 * deriv p x / p x ^ 2)) x := by
      have h0 := (hasDerivAt_const x (p 0)).div hp_d hpx_pos.ne'
      have heq : (0 * p x - p 0 * deriv p x) / p x ^ 2 = -(p 0 * deriv p x / p x ^ 2) := by ring
      rwa [heq] at h0
    have hsqrt_d : HasDerivAt tFn (-(p 0 * deriv p x / p x ^ 2) / (2 * Real.sqrt (p 0 / p x))) x := by
      have hpos : p 0 / p x ≠ 0 := (div_pos hp0_pos hpx_pos).ne'
      exact hdiv_d.sqrt hpos
    have hder_eq : -(p 0 * deriv p x / p x ^ 2) / (2 * Real.sqrt (p 0 / p x)) =
        -(2 * Real.sqrt (p 0) * Real.sqrt (1 - tFn x ^ 4)) := by
      have hode_x := hp_ode x hx0.le hx1
      have hdp_eq : deriv p x = 4 * Real.sqrt (p x * (p x ^ 2 - p 0 ^ 2)) := by
        have hsq : (deriv p x) ^ 2 = (4 * Real.sqrt (p x * (p x ^ 2 - p 0 ^ 2))) ^ 2 := by
          rw [mul_pow, Real.sq_sqrt (by nlinarith)]; linarith
        nlinarith [Real.sqrt_nonneg (p x * (p x ^ 2 - p 0 ^ 2))]
      have ht4 : tFn x ^ 4 = p 0 ^ 2 / p x ^ 2 := by
        dsimp [tFn]
        rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, Real.sq_sqrt (div_pos hp0_pos hpx_pos).le, div_pow]
      have h1mt4 : 1 - tFn x ^ 4 = (p x ^ 2 - p 0 ^ 2) / p x ^ 2 := by
        rw [ht4]; field_simp [hpx_pos.ne']
      rw [h1mt4, hdp_eq, Real.sqrt_div (by nlinarith : 0 ≤ p x ^ 2 - p 0 ^ 2), Real.sqrt_sq hpx_pos.le,
        Real.sqrt_div hp0_pos.le, Real.sqrt_mul hpx_pos.le]
      have hsq_p0 : Real.sqrt (p 0) ≠ 0 := (Real.sqrt_pos.mpr hp0_pos).ne'
      have hsq_px : Real.sqrt (p x) ≠ 0 := (Real.sqrt_pos.mpr hpx_pos).ne'
      have hsq_sq : Real.sqrt (p 0) ^ 2 = p 0 := Real.sq_sqrt hp0_pos.le
      have hsq_px_sq : Real.sqrt (p x) ^ 2 = p x := Real.sq_sqrt hpx_pos.le
      field_simp [hpx_pos.ne', hsq_p0, hsq_px]
      rw [hsq_sq, hsq_px_sq]; ring
    rwa [hder_eq] at hsqrt_d
  -- Integral identity on [ε, 1/2 - ε] for 0 < ε < 1/4
  have hint_eps : ∀ ε : ℝ, 0 < ε → ε < 1 / 4 →
      ∫ u in tFn (1 / 2 - ε)..tFn ε, (1 / Real.sqrt (1 - u ^ 4)) =
        2 * Real.sqrt (p 0) * (1 / 2 - 2 * ε) := by
    intro ε hε0 hε4
    have hle : ε ≤ 1 / 2 - ε := by linarith
    have hcomp := intervalIntegral.integral_comp_mul_deriv'
      (g := fun u : ℝ => 1 / Real.sqrt (1 - u ^ 4))
      (f := tFn) (f' := fun x => -(2 * Real.sqrt (p 0) * Real.sqrt (1 - tFn x ^ 4)))
      (a := ε) (b := 1 / 2 - ε)
      (fun x hx => by
        rw [Set.uIcc_of_le hle] at hx
        exact ht_deriv x (by linarith [hx.1]) (by linarith [hx.2]))
      (by
        rw [Set.uIcc_of_le hle]
        have ht_cont : ContinuousOn tFn (Set.Icc ε (1 / 2 - ε)) := by
          refine ContinuousOn.sqrt (continuousOn_const.div (hp_cont.mono fun x hx => ⟨by linarith [hx.1], by linarith [hx.2]⟩) ?_)
          intro x hx; exact (lt_trans hp0_pos (hp_pos_inc x (by linarith [hx.1]) (by linarith [hx.2])).2).ne'
        exact (continuousOn_const.mul ((continuousOn_const.sub (ht_cont.pow 4)).sqrt)).neg)
      (by
        have ht_img : ∀ x ∈ Set.uIcc ε (1 / 2 - ε), 0 < tFn x ∧ tFn x < 1 := by
          intro x hx
          rw [Set.uIcc_of_le hle] at hx
          have hgt := (hp_pos_inc x (by linarith [hx.1]) (by linarith [hx.2])).2
          have hpx_pos : 0 < p x := lt_trans hp0_pos hgt
          dsimp [tFn]
          exact ⟨Real.sqrt_pos.mpr (div_pos hp0_pos hpx_pos),
            (Real.sqrt_lt' (by norm_num)).mpr (by rw [one_pow, div_lt_one hpx_pos]; exact hgt)⟩
        refine ContinuousOn.div continuousOn_const (Continuous.continuousOn (by fun_prop)) ?_
        rintro _ ⟨x, hx, rfl⟩
        obtain ⟨hu0, hu1⟩ := ht_img x hx
        have h1 : tFn x ^ 4 < 1 := by
          have : tFn x ^ 2 < 1 := by nlinarith
          rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul]; nlinarith [sq_nonneg (tFn x)]
        exact (Real.sqrt_pos.mpr (by linarith)).ne')
    have hlhs : ∫ x in ε..1 / 2 - ε,
        (1 / Real.sqrt (1 - tFn x ^ 4)) * (-(2 * Real.sqrt (p 0) * Real.sqrt (1 - tFn x ^ 4))) =
        -(2 * Real.sqrt (p 0) * (1 / 2 - 2 * ε)) := by
      have hcongr : Set.EqOn
          (fun x => (1 / Real.sqrt (1 - tFn x ^ 4)) * (-(2 * Real.sqrt (p 0) * Real.sqrt (1 - tFn x ^ 4))))
          (fun _ => -(2 * Real.sqrt (p 0))) (Set.uIcc ε (1 / 2 - ε)) := by
        intro x hx
        rw [Set.uIcc_of_le hle] at hx
        have hgt := (hp_pos_inc x (by linarith [hx.1]) (by linarith [hx.2])).2
        have hpx_pos : 0 < p x := lt_trans hp0_pos hgt
        have ht1 : tFn x < 1 := (Real.sqrt_lt' (by norm_num)).mpr (by rw [one_pow, div_lt_one hpx_pos]; exact hgt)
        have ht0 : 0 < tFn x := Real.sqrt_pos.mpr (div_pos hp0_pos hpx_pos)
        have hpos : 0 < 1 - tFn x ^ 4 := by
          have : tFn x ^ 2 < 1 := by nlinarith
          rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul]; nlinarith [sq_nonneg (tFn x)]
        have hne : Real.sqrt (1 - tFn x ^ 4) ≠ 0 := (Real.sqrt_pos.mpr hpos).ne'
        field_simp [hne]
      rw [intervalIntegral.integral_congr hcongr, intervalIntegral.integral_const, smul_eq_mul]
      ring
    dsimp only [Function.comp_def] at hcomp
    rw [hlhs, intervalIntegral.integral_symm (tFn (1 / 2 - ε)) (tFn ε)] at hcomp
    linarith
  -- Let ε → 0⁺
  have hlim_rhs : Filter.Tendsto (fun ε : ℝ => 2 * Real.sqrt (p 0) * (1 / 2 - 2 * ε))
      (nhdsWithin (0 : ℝ) (Set.Ioi 0)) (nhds (Real.sqrt (p 0))) := by
    have h : ContinuousAt (fun ε : ℝ => 2 * Real.sqrt (p 0) * (1 / 2 - 2 * ε)) 0 := by fun_prop
    have hval : 2 * Real.sqrt (p 0) * (1 / 2 - 2 * 0) = Real.sqrt (p 0) := by ring
    have h0 := h.tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ)))
    rwa [hval] at h0
  have hint_lem : IntervalIntegrable (fun u : ℝ => 1 / Real.sqrt (1 - u ^ 4)) volume 0 1 := by
    have hg : IntervalIntegrable (fun u : ℝ => (1 - u) ^ (-(1 : ℝ) / 2)) volume 0 1 := by
      simpa [sub_zero, sub_self] using
        ((intervalIntegral.intervalIntegrable_rpow' (a := (0 : ℝ)) (b := (1 : ℝ)) (by norm_num : (-1 : ℝ) < -(1 : ℝ) / 2)).comp_sub_left 1).symm
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one] at hg ⊢
    have hcont : ContinuousOn (fun t : ℝ => 1 / Real.sqrt (1 - t ^ 4)) (Set.Ioo (0 : ℝ) 1) := by
      refine ContinuousOn.div continuousOn_const (Continuous.continuousOn (by fun_prop)) fun t ht => ?_
      have : t ^ 2 < 1 := by nlinarith [ht.1, ht.2]
      exact (Real.sqrt_pos.mpr (by nlinarith [sq_nonneg t, ht.1, ht.2])).ne'
    have hIoo : IntegrableOn (fun t : ℝ => 1 / Real.sqrt (1 - t ^ 4)) (Set.Ioo (0 : ℝ) 1) volume := by
      refine (hg.mono_set Set.Ioo_subset_Ioc_self).mono' (hcont.aestronglyMeasurable measurableSet_Ioo) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
      have ht2 : t ^ 2 < 1 := by nlinarith [ht.1, ht.2]
      have ht4 : t ^ 4 < 1 := by nlinarith [sq_nonneg t, ht.1, ht.2]
      have h1mt : 0 < 1 - t := by linarith [ht.2]
      have hle : 1 - t ≤ 1 - t ^ 4 := by nlinarith [sq_nonneg t, ht.1, ht.2]
      have hdiv : 1 / Real.sqrt (1 - t ^ 4) ≤ 1 / Real.sqrt (1 - t) :=
        one_div_le_one_div_of_le (Real.sqrt_pos.mpr h1mt) (Real.sqrt_le_sqrt hle)
      have hrpow : 1 / Real.sqrt (1 - t) = (1 - t) ^ (-(1 : ℝ) / 2) := by
        rw [show -(1 : ℝ) / 2 = -(1 / 2 : ℝ) by ring, Real.rpow_neg h1mt.le, ← Real.sqrt_eq_rpow, ← one_div]
      rw [Real.norm_eq_abs, abs_of_pos (div_pos zero_lt_one (Real.sqrt_pos.mpr (by linarith))), ← hrpow]
      exact hdiv
    exact (integrableOn_Ioc_iff_integrableOn_Ioo).mpr hIoo
  have hlim_lhs : Filter.Tendsto (fun ε : ℝ => ∫ u in tFn (1 / 2 - ε)..tFn ε, (1 / Real.sqrt (1 - u ^ 4)))
      (nhdsWithin (0 : ℝ) (Set.Ioi 0))
      (nhds (∫ u in (0 : ℝ)..1, 1 / Real.sqrt (1 - u ^ 4))) := by
    let F_int : ℝ → ℝ := fun y => ∫ u in (0 : ℝ)..y, 1 / Real.sqrt (1 - u ^ 4)
    have hF_cont : ContinuousOn F_int (Set.Icc 0 1) := by
      have h := intervalIntegral.continuousOn_primitive_interval' hint_lem Set.left_mem_uIcc
      rwa [Set.uIcc_of_le zero_le_one] at h
    have ht_zero : Filter.Tendsto (fun ε : ℝ => tFn ε) (nhdsWithin (0 : ℝ) (Set.Ioi 0)) (nhdsWithin 1 (Set.Icc 0 1)) := by
      refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
      · have hc : ContinuousAt tFn 0 := by
          have hp0_c : ContinuousAt p 0 := (hp_diff 0 le_rfl (by norm_num)).1.continuousAt
          exact (continuousAt_const.div hp0_c hp0_pos.ne').sqrt
        simpa [tFn, div_self hp0_pos.ne'] using hc.tendsto.mono_left nhdsWithin_le_nhds
      · filter_upwards [nhdsWithin_le_nhds (isOpen_Iio.mem_nhds (by norm_num : (0 : ℝ) < 1 / 4)),
          self_mem_nhdsWithin] with ε hε4 hε0
        have hε4' : ε < 1 / 4 := hε4
        have hε0' : 0 < ε := hε0
        have hgt := (hp_pos_inc ε hε0' (by linarith)).2
        exact ⟨Real.sqrt_nonneg _, (Real.sqrt_le_one.mpr ((div_le_one (lt_trans hp0_pos hgt)).mpr hgt.le))⟩
    have ht_half : Filter.Tendsto (fun ε : ℝ => tFn (1 / 2 - ε)) (nhdsWithin (0 : ℝ) (Set.Ioi 0)) (nhdsWithin 0 (Set.Icc 0 1)) := by
      refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
      · have hsub : Filter.Tendsto (fun ε : ℝ => 1 / 2 - ε) (nhdsWithin (0 : ℝ) (Set.Ioi 0))
            (nhdsWithin (1 / 2 : ℝ) (Set.Iio (1 / 2))) := by
          refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
          · have h0 : ContinuousAt (fun ε : ℝ => 1 / 2 - ε) 0 := by fun_prop
            have h0' : Filter.Tendsto (fun ε : ℝ => 1 / 2 - ε) (nhds 0) (nhds (1 / 2)) := by
              simpa [sub_zero] using h0.tendsto
            exact h0'.mono_left nhdsWithin_le_nhds
          · filter_upwards [self_mem_nhdsWithin] with ε hε0
            have hε0' : 0 < ε := hε0
            show 1 / 2 - ε < 1 / 2; linarith
        have hdiv : Filter.Tendsto (fun x : ℝ => p 0 / p x) (nhdsWithin (1 / 2 : ℝ) (Set.Iio (1 / 2))) (nhds 0) :=
          tendsto_const_nhds.div_atTop hp_tend_top
        have hsq : Filter.Tendsto tFn (nhdsWithin (1 / 2 : ℝ) (Set.Iio (1 / 2))) (nhds 0) := by
          have h0 : Filter.Tendsto Real.sqrt (nhds (0 : ℝ)) (nhds (0 : ℝ)) := by
            simpa [Real.sqrt_zero] using (Real.continuous_sqrt.continuousAt (x := (0 : ℝ))).tendsto
          exact h0.comp hdiv
        exact hsq.comp hsub
      · filter_upwards [nhdsWithin_le_nhds (isOpen_Iio.mem_nhds (by norm_num : (0 : ℝ) < 1 / 4)),
          self_mem_nhdsWithin] with ε hε4 hε0
        have hε4' : ε < 1 / 4 := hε4
        have hε0' : 0 < ε := hε0
        have hgt := (hp_pos_inc (1 / 2 - ε) (by linarith) (by linarith)).2
        exact ⟨Real.sqrt_nonneg _, (Real.sqrt_le_one.mpr ((div_le_one (lt_trans hp0_pos hgt)).mpr hgt.le))⟩
    have hsub_lim : Filter.Tendsto (fun ε : ℝ => F_int (tFn ε) - F_int (tFn (1 / 2 - ε)))
        (nhdsWithin (0 : ℝ) (Set.Ioi 0)) (nhds (F_int 1 - F_int 0)) :=
      ((hF_cont 1 ⟨zero_le_one, le_rfl⟩).tendsto.comp ht_zero).sub ((hF_cont 0 ⟨le_rfl, zero_le_one⟩).tendsto.comp ht_half)
    have hF0 : F_int 0 = 0 := intervalIntegral.integral_same
    rw [hF0, sub_zero] at hsub_lim
    refine hsub_lim.congr' ?_
    filter_upwards [nhdsWithin_le_nhds (isOpen_Iio.mem_nhds (by norm_num : (0 : ℝ) < 1 / 4)),
      self_mem_nhdsWithin] with ε hε4 hε0
    have hε4' : ε < 1 / 4 := hε4
    have hε0' : 0 < ε := hε0
    have hgt1 := (hp_pos_inc ε hε0' (by linarith)).2
    have hgt2 := (hp_pos_inc (1 / 2 - ε) (by linarith) (by linarith)).2
    have hm1 : tFn ε ∈ Set.uIcc (0 : ℝ) 1 := by
      rw [Set.uIcc_of_le zero_le_one]
      exact ⟨Real.sqrt_nonneg _, Real.sqrt_le_one.mpr ((div_le_one (lt_trans hp0_pos hgt1)).mpr hgt1.le)⟩
    have hm2 : tFn (1 / 2 - ε) ∈ Set.uIcc (0 : ℝ) 1 := by
      rw [Set.uIcc_of_le zero_le_one]
      exact ⟨Real.sqrt_nonneg _, Real.sqrt_le_one.mpr ((div_le_one (lt_trans hp0_pos hgt2)).mpr hgt2.le)⟩
    have hi1 := hint_lem.mono_set (Set.uIcc_subset_uIcc Set.left_mem_uIcc hm2)
    have hi2 := hint_lem.mono_set (Set.uIcc_subset_uIcc hm2 hm1)
    have hadd := intervalIntegral.integral_add_adjacent_intervals hi1 hi2
    dsimp [F_int]; linarith
  have hlim_eq : ∫ u in (0 : ℝ)..1, 1 / Real.sqrt (1 - u ^ 4) = Real.sqrt (p 0) := by
    have hev : (fun ε : ℝ => ∫ u in tFn (1 / 2 - ε)..tFn ε, (1 / Real.sqrt (1 - u ^ 4))) =ᶠ[nhdsWithin (0 : ℝ) (Set.Ioi 0)]
        (fun ε : ℝ => 2 * Real.sqrt (p 0) * (1 / 2 - 2 * ε)) := by
      filter_upwards [nhdsWithin_le_nhds (isOpen_Iio.mem_nhds (by norm_num : (0 : ℝ) < 1 / 4)),
        self_mem_nhdsWithin] with ε hε4 hε0
      exact hint_eps ε hε0 hε4
    exact tendsto_nhds_unique (hlim_lhs.congr' hev) hlim_rhs
  have hω_eq : (∫ t in Set.Ioo (0 : ℝ) 1, 1 / Real.sqrt (1 - t ^ 4)) = Real.sqrt (p 0) := by
    rw [← MeasureTheory.integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le zero_le_one]
    exact hlim_eq
  rw [hω_eq, show (0 : ℂ) = ((0 : ℝ) : ℂ) by simp, hP_real 0]
  exact_mod_cast (Real.sq_sqrt hp0_pos.le).symm

private lemma omega_le_four_thirds :
    (∫ t in Set.Ioo (0 : ℝ) 1, 1 / Real.sqrt (1 - t ^ 4)) ≤ 4 / 3 := by
  have hint1 : IntegrableOn (fun t : ℝ => (1 / 2 : ℝ) * (1 - t) ^ (-(1 : ℝ) / 2)) (Set.Ioo (0 : ℝ) 1) volume := by
    have h := ((intervalIntegral.intervalIntegrable_rpow' (a := (0 : ℝ)) (b := (1 : ℝ)) (by norm_num : (-1 : ℝ) < -(1 : ℝ) / 2)).comp_sub_left 1).symm
    have hIoc : IntegrableOn (fun t : ℝ => (1 - t) ^ (-(1 : ℝ) / 2)) (Set.Ioc (0 : ℝ) 1) volume :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mp (by simpa [sub_zero, sub_self] using h)
    exact (hIoc.mono_set Set.Ioo_subset_Ioc_self).const_mul (1 / 2)
  have hint2 : IntegrableOn (fun t : ℝ => (1 / 2 : ℝ) * (1 - t) ^ ((1 : ℝ) / 2)) (Set.Ioo (0 : ℝ) 1) volume := by
    have h := ((intervalIntegral.intervalIntegrable_rpow' (a := (0 : ℝ)) (b := (1 : ℝ)) (by norm_num : (-1 : ℝ) < (1 : ℝ) / 2)).comp_sub_left 1).symm
    have hIoc : IntegrableOn (fun t : ℝ => (1 - t) ^ ((1 : ℝ) / 2)) (Set.Ioc (0 : ℝ) 1) volume :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mp (by simpa [sub_zero, sub_self] using h)
    exact (hIoc.mono_set Set.Ioo_subset_Ioc_self).const_mul (1 / 2)
  have hpoint : ∀ t ∈ Set.Ioo (0 : ℝ) 1,
      1 / Real.sqrt (1 - t ^ 4) ≤ (1 / 2 : ℝ) * (1 - t) ^ (-(1 : ℝ) / 2) + (1 / 2 : ℝ) * (1 - t) ^ ((1 : ℝ) / 2) := by
    intro t ht
    have ht0 : 0 < t := ht.1; have ht1 : t < 1 := ht.2
    have h1mt : 0 < 1 - t := by linarith
    have ht2 : t ^ 2 < 1 := by nlinarith
    have h1mt4 : 0 < 1 - t ^ 4 := by
      have ht4 : t ^ 4 < 1 := by rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul]; nlinarith [sq_nonneg t]
      linarith
    have hpoly : 4 ≤ (2 - t) ^ 2 * (1 + t + t ^ 2 + t ^ 3) := by
      have hid : (2 - t) ^ 2 * (1 + t + t ^ 2 + t ^ 3) - 4 = t ^ 2 * (1 - t) * (1 + 2 * t - t ^ 2) := by ring
      have hpos : 0 < 1 + 2 * t - t ^ 2 := by nlinarith
      have hprod : 0 ≤ t ^ 2 * (1 - t) * (1 + 2 * t - t ^ 2) := by positivity
      linarith
    have hsq : (1 / Real.sqrt (1 - t ^ 4)) ^ 2 ≤ ((2 - t) / (2 * Real.sqrt (1 - t))) ^ 2 := by
      rw [div_pow, one_pow, Real.sq_sqrt h1mt4.le, div_pow, mul_pow, Real.sq_sqrt h1mt.le,
        div_le_div_iff₀ h1mt4 (by positivity)]
      have hfac : 1 - t ^ 4 = (1 - t) * (1 + t + t ^ 2 + t ^ 3) := by ring
      rw [hfac]; nlinarith
    have hle : 1 / Real.sqrt (1 - t ^ 4) ≤ (2 - t) / (2 * Real.sqrt (1 - t)) := by
      nlinarith [div_pos zero_lt_one (Real.sqrt_pos.mpr h1mt4),
        div_pos (by linarith : 0 < 2 - t) (mul_pos two_pos (Real.sqrt_pos.mpr h1mt))]
    have hrhs_eq : (2 - t) / (2 * Real.sqrt (1 - t)) =
        (1 / 2 : ℝ) * (1 - t) ^ (-(1 : ℝ) / 2) + (1 / 2 : ℝ) * (1 - t) ^ ((1 : ℝ) / 2) := by
      rw [show -(1 : ℝ) / 2 = -(1 / 2 : ℝ) by ring, Real.rpow_neg h1mt.le, ← Real.sqrt_eq_rpow]
      have hne : Real.sqrt (1 - t) ≠ 0 := (Real.sqrt_pos.mpr h1mt).ne'
      have hsq1 : Real.sqrt (1 - t) ^ 2 = 1 - t := Real.sq_sqrt h1mt.le
      field_simp [hne]; nlinarith [hsq1]
    rwa [← hrhs_eq]
  have hlem_int : IntegrableOn (fun t : ℝ => 1 / Real.sqrt (1 - t ^ 4)) (Set.Ioo (0 : ℝ) 1) volume := by
    have hcont : ContinuousOn (fun t : ℝ => 1 / Real.sqrt (1 - t ^ 4)) (Set.Ioo (0 : ℝ) 1) := by
      refine ContinuousOn.div continuousOn_const (Continuous.continuousOn (by fun_prop)) fun t ht => ?_
      have : t ^ 2 < 1 := by nlinarith [ht.1, ht.2]
      have ht4 : t ^ 4 < 1 := by rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul]; nlinarith [sq_nonneg t]
      exact (Real.sqrt_pos.mpr (by linarith)).ne'
    refine (hint1.add hint2).mono' (hcont.aestronglyMeasurable measurableSet_Ioo) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    have h1mt4 : 0 < 1 - t ^ 4 := by
      have : t ^ 2 < 1 := by nlinarith [ht.1, ht.2]
      have ht4 : t ^ 4 < 1 := by rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul]; nlinarith [sq_nonneg t]
      linarith
    change ‖1 / Real.sqrt (1 - t ^ 4)‖ ≤ (1 / 2 : ℝ) * (1 - t) ^ (-(1 : ℝ) / 2) + (1 / 2 : ℝ) * (1 - t) ^ ((1 : ℝ) / 2)
    rw [Real.norm_eq_abs, abs_of_pos (div_pos zero_lt_one (Real.sqrt_pos.mpr h1mt4))]
    exact hpoint t ht
  have hmono : (∫ t in Set.Ioo (0 : ℝ) 1, 1 / Real.sqrt (1 - t ^ 4)) ≤
      ∫ t in Set.Ioo (0 : ℝ) 1, ((1 / 2 : ℝ) * (1 - t) ^ (-(1 : ℝ) / 2) + (1 / 2 : ℝ) * (1 - t) ^ ((1 : ℝ) / 2)) :=
    MeasureTheory.setIntegral_mono_on hlem_int (hint1.add hint2) measurableSet_Ioo hpoint
  have hval1 : (∫ t in Set.Ioo (0 : ℝ) 1, (1 / 2 : ℝ) * (1 - t) ^ (-(1 : ℝ) / 2)) = 1 := by
    rw [MeasureTheory.integral_const_mul, ← MeasureTheory.integral_Ioc_eq_integral_Ioo,
      ← intervalIntegral.integral_of_le zero_le_one]
    have hsub : (∫ t in (0 : ℝ)..1, (1 - t) ^ (-(1 : ℝ) / 2)) = ∫ x in (0 : ℝ)..1, x ^ (-(1 : ℝ) / 2) := by
      simpa [sub_zero, sub_self] using
        (intervalIntegral.integral_comp_sub_left (fun x : ℝ => x ^ (-(1 : ℝ) / 2)) (1 : ℝ) (a := 0) (b := 1))
    rw [hsub, integral_rpow (Or.inl (by norm_num))]; norm_num
  have hval2 : (∫ t in Set.Ioo (0 : ℝ) 1, (1 / 2 : ℝ) * (1 - t) ^ ((1 : ℝ) / 2)) = 1 / 3 := by
    rw [MeasureTheory.integral_const_mul, ← MeasureTheory.integral_Ioc_eq_integral_Ioo,
      ← intervalIntegral.integral_of_le zero_le_one]
    have hsub : (∫ t in (0 : ℝ)..1, (1 - t) ^ ((1 : ℝ) / 2)) = ∫ x in (0 : ℝ)..1, x ^ ((1 : ℝ) / 2) := by
      simpa [sub_zero, sub_self] using
        (intervalIntegral.integral_comp_sub_left (fun x : ℝ => x ^ ((1 : ℝ) / 2)) (1 : ℝ) (a := 0) (b := 1))
    rw [hsub, integral_rpow (Or.inl (by norm_num))]; norm_num
  rw [MeasureTheory.integral_add hint1 hint2, hval1, hval2] at hmono
  linarith

end OMA.P_Constant7b_c7b_upper_bound_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1_H3

theorem OMA.solution :
    OMA.R_Constant7b_c7b_upper_bound_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1.H3 := by
  open Real Complex Metric
    OMA.P_Constant7b_c7b_upper_bound_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1_H3 in
  dsimp only [OMA.R_Constant7b_c7b_upper_bound_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1.H3]
  set ω : ℝ := ∫ t in Set.Ioo (0 : ℝ) 1, 1 / Real.sqrt (1 - t ^ 4)
  set E₀ : ℂ → ℂ := fun z => Complex.exp (Real.pi * z ^ 2) * θFn z ^ 2
  set E₁ : ℂ → ℂ := fun z =>
    -(1 / (4 * (ω : ℂ) ^ 2)) * Complex.exp (Real.pi * z ^ 2) *
      (Real.pi * θFn z ^ 2 + (deriv (deriv θFn) z * θFn z - deriv θFn z ^ 2))
  set E₂ : ℂ → ℂ := fun z =>
    (1 / (2 * (ω : ℂ))) * Complex.exp (Real.pi * z ^ 2) *
      ((Real.pi / 2 + Real.pi * z) * θFn z ^ 2 + deriv θFn z * θFn z)
  set wp : ℂ → ℂ := fun z => E₁ z / E₀ z
  set zeta : ℂ → ℂ := fun z => E₂ z / E₀ z
  have hP0_eq : PFn 0 = (ω : ℂ) ^ 2 := PFn_zero_eq_omega_sq
  have hω_pos : 0 < ω := by
    have hre : (PFn 0).re = ω ^ 2 := by
      have h1 := congrArg Complex.re hP0_eq
      rw [show (ω : ℂ) ^ 2 = ((ω ^ 2 : ℝ) : ℂ) by push_cast; ring, Complex.ofReal_re] at h1
      exact h1
    have hpos_sq : 0 < ω ^ 2 := by linarith [PFn_zero_re_pos.1]
    have hnn : 0 ≤ ω := MeasureTheory.setIntegral_nonneg measurableSet_Ioo fun t _ => by positivity
    nlinarith
  have hω_ne : (ω : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hω_pos.ne'
  have hwp_eq_P : ∀ z : ℂ, θFn z ≠ 0 → wp z = PFn z / (ω : ℂ) ^ 2 := by
    intro z hθ
    dsimp [wp, E₁, E₀, PFn]
    have hexp : Complex.exp (Real.pi * z ^ 2) ≠ 0 := Complex.exp_ne_zero _
    field_simp [hexp, hθ, hω_ne]
  have hzeta_eq : ∀ z : ℂ, θFn z ≠ 0 →
      zeta z = (1 / (2 * (ω : ℂ))) * (Real.pi / 2 + Real.pi * z + deriv θFn z / θFn z) := by
    intro z hθ
    dsimp [zeta, E₂, E₀]
    have hexp : Complex.exp (Real.pi * z ^ 2) ≠ 0 := Complex.exp_ne_zero _
    field_simp [hexp, hθ, hω_ne]
  have hθ0_ne : θFn 0 ≠ 0 := θFn_ne_zero_of_norm_lt_half (by simp)
  have hwp0 : wp 0 = 1 := by
    rw [hwp_eq_P 0 hθ0_ne, hP0_eq, div_self (pow_ne_zero 2 hω_ne)]
  have hwp_do : DifferentiableOn ℂ wp (ball 0 (1 / 4)) := by
    intro h hh
    have hh4 : ‖h‖ < 1 / 4 := by simpa [Metric.mem_ball] using hh
    have hev : wp =ᶠ[nhds h] (fun z => PFn z / (ω : ℂ) ^ 2) := by
      filter_upwards [isOpen_ball.mem_nhds hh] with z hz
      exact hwp_eq_P z (θFn_ne_zero_of_norm_lt_half (lt_trans (by simpa [Metric.mem_ball] using hz) (by norm_num)))
    exact (((PFn_diff_of_ne (θFn_ne_zero_of_norm_lt_half (by linarith))).div_const ((ω : ℂ) ^ 2)).congr_of_eventuallyEq hev).differentiableWithinAt
  have hode_ball : ∀ h : ℂ, ‖h‖ < 1 / 4 →
      deriv zeta h = -(2 * (ω : ℂ)) * wp h ∧
      (deriv wp h / (2 * (ω : ℂ))) ^ 2 = 4 * wp h ^ 3 - 4 * wp h ∧
      deriv (deriv wp) h = 8 * (ω : ℂ) ^ 2 * (3 * wp h ^ 2 - 1) := by
    -- First establish deriv zeta and (deriv wp / (2*ω))^2 on ball 0 (1/4)
    have h12 : ∀ h : ℂ, ‖h‖ < 1 / 4 →
        deriv zeta h = -(2 * (ω : ℂ)) * wp h ∧
        (deriv wp h / (2 * (ω : ℂ))) ^ 2 = 4 * wp h ^ 3 - 4 * wp h := by
      intro h hh
      have hθh : θFn h ≠ 0 := θFn_ne_zero_of_norm_lt_half (by linarith)
      have hopen : IsOpen (ball (0 : ℂ) (1 / 4)) := isOpen_ball
      have hh_mem : h ∈ ball (0 : ℂ) (1 / 4) := by simpa [Metric.mem_ball] using hh
      constructor
      · have hev : zeta =ᶠ[nhds h]
            (fun z => (1 / (2 * (ω : ℂ))) * (Real.pi / 2 + Real.pi * z + deriv θFn z / θFn z)) := by
          filter_upwards [hopen.mem_nhds hh_mem] with z hz
          exact hzeta_eq z (θFn_ne_zero_of_norm_lt_half (lt_trans (by simpa [Metric.mem_ball] using hz) (by norm_num)))
        have hd : HasDerivAt (fun z => (1 / (2 * (ω : ℂ))) * (Real.pi / 2 + Real.pi * z + deriv θFn z / θFn z))
            (-(2 * (ω : ℂ)) * wp h) h := by
          have hd1 : HasDerivAt (fun z : ℂ => (Real.pi : ℂ) / 2 + (Real.pi : ℂ) * z) (Real.pi : ℂ) h := by
            simpa using ((hasDerivAt_id h).const_mul (Real.pi : ℂ)).const_add ((Real.pi : ℂ) / 2)
          have hd2 := (differentiable_θFn.deriv h).hasDerivAt.div (differentiable_θFn h).hasDerivAt hθh
          have h0 := (hd1.add hd2).const_mul (1 / (2 * (ω : ℂ)))
          have heq : 1 / (2 * (ω : ℂ)) * ((Real.pi : ℂ) +
              (deriv (deriv θFn) h * θFn h - deriv θFn h * deriv θFn h) / θFn h ^ 2) =
              -(2 * (ω : ℂ)) * wp h := by
            rw [hwp_eq_P h hθh]; dsimp [PFn]; field_simp [hω_ne, hθh]; ring
          rwa [heq] at h0
        exact (hd.congr_of_eventuallyEq hev).deriv
      · have hev : wp =ᶠ[nhds h] (fun z => PFn z / (ω : ℂ) ^ 2) := by
          filter_upwards [hopen.mem_nhds hh_mem] with z hz
          exact hwp_eq_P z (θFn_ne_zero_of_norm_lt_half (lt_trans (by simpa [Metric.mem_ball] using hz) (by norm_num)))
        have hdwp : deriv wp h = deriv PFn h / (ω : ℂ) ^ 2 :=
          ((PFn_diff_of_ne hθh).hasDerivAt.div_const ((ω : ℂ) ^ 2)).congr_of_eventuallyEq hev |>.deriv
        rw [hdwp, hwp_eq_P h hθh]
        have hodeP := PFn_ode h hθh
        rw [hP0_eq] at hodeP
        field_simp [hω_ne]
        linear_combination hodeP
    -- Prove deriv (deriv wp) = 8 * ω^2 * (3 * wp^2 - 1) on ball 0 (1/4) by differentiating the ODE
    have hprod_zero : ∀ h ∈ ball (0 : ℂ) (1 / 4),
        deriv wp h * (deriv (deriv wp) h - 8 * (ω : ℂ) ^ 2 * (3 * wp h ^ 2 - 1)) = 0 := by
      intro h hh
      have hev : (fun z => (deriv wp z) ^ 2) =ᶠ[nhds h] (fun z => 16 * (ω : ℂ) ^ 2 * (wp z ^ 3 - wp z)) := by
        filter_upwards [isOpen_ball.mem_nhds hh] with z hz
        have h2 := (h12 z (by simpa [Metric.mem_ball] using hz)).2
        have h2ω : (2 * (ω : ℂ)) ^ 2 ≠ 0 := pow_ne_zero 2 (mul_ne_zero (by norm_num) hω_ne)
        rw [div_pow] at h2
        have h3 := (div_eq_iff h2ω).mp h2
        linear_combination h3
      have hd1 : HasDerivAt (fun z => (deriv wp z) ^ 2) (2 * deriv wp h * deriv (deriv wp) h) h := by
        have h0 := ((hwp_do.deriv isOpen_ball).differentiableAt (isOpen_ball.mem_nhds hh)).hasDerivAt.pow 2
        have heq : ((2 : ℕ) : ℂ) * deriv wp h ^ (2 - 1) * deriv (deriv wp) h =
            2 * deriv wp h * deriv (deriv wp) h := by push_cast; ring
        rwa [heq] at h0
      have hd2 : HasDerivAt (fun z => 16 * (ω : ℂ) ^ 2 * (wp z ^ 3 - wp z))
          (16 * (ω : ℂ) ^ 2 * (3 * wp h ^ 2 - 1) * deriv wp h) h := by
        have hwd := (hwp_do.differentiableAt (isOpen_ball.mem_nhds hh)).hasDerivAt
        have h0 := ((hwd.pow 3).sub hwd).const_mul (16 * (ω : ℂ) ^ 2)
        have heq : 16 * (ω : ℂ) ^ 2 * (((3 : ℕ) : ℂ) * wp h ^ (3 - 1) * deriv wp h - deriv wp h) =
            16 * (ω : ℂ) ^ 2 * (3 * wp h ^ 2 - 1) * deriv wp h := by push_cast; ring
        rwa [heq] at h0
      have heq := (hd1.congr_of_eventuallyEq hev.symm).unique hd2
      have h2 : 2 * (deriv wp h * (deriv (deriv wp) h - 8 * (ω : ℂ) ^ 2 * (3 * wp h ^ 2 - 1))) = 0 := by
        linear_combination heq
      exact (mul_eq_zero.mp h2).resolve_left (by norm_num)
    have hdwp_ne_ident : ∃ h ∈ ball (0 : ℂ) (1 / 4), deriv wp h ≠ 0 := by
      by_contra hall; push Not at hall
      have hconst : ∀ x ∈ ball (0 : ℂ) (1 / 4), ∀ y ∈ ball (0 : ℂ) (1 / 4), wp x = wp y :=
        fun x hx y hy => (convex_ball (0 : ℂ) (1 / 4)).is_const_of_fderivWithin_eq_zero hwp_do
          (fun z hz => by
            rw [fderivWithin_of_isOpen isOpen_ball hz,
              (hwp_do.differentiableAt (isOpen_ball.mem_nhds hz)).hasDerivAt.hasFDerivAt.fderiv, hall z hz]
            ext; simp) hx hy
      -- Use PFn_laurent_at_half: PFn is not constant on ball 0 (1/4), wait: wp(z) = wp(0) = 1 on ball 0 (1/4)
      -- implies PFn(z) = ω^2 on ball 0 (1/4), hence by identity theorem on C \ poles, contradicting PFn → ∞ at 1/2!
      have hP_const_ball : ∀ z ∈ ball (0 : ℂ) (1 / 4), PFn z = (ω : ℂ) ^ 2 := by
        intro z hz
        have h1 := hconst z hz 0 (Metric.mem_ball_self (by norm_num))
        rw [hwp0, hwp_eq_P z (θFn_ne_zero_of_norm_lt_half (lt_trans (by simpa [Metric.mem_ball] using hz) (by norm_num)))] at h1
        exact (div_eq_one_iff_eq (pow_ne_zero 2 hω_ne)).mp h1
      -- Extend PFn = ω^2 to (0, 1/2) by identity theorem on {z | |z.im| < 1/4 ∧ -1/4 < z.re ∧ z.re < 1/2}
      let U : Set ℂ := {z : ℂ | |z.im| < 1 / 4 ∧ -(1 / 4 : ℝ) < z.re ∧ z.re < 1 / 2}
      have hU_open : IsOpen U :=
        ((_root_.continuous_abs.comp Complex.continuous_im).isOpen_preimage _ isOpen_Iio).inter
          ((Complex.continuous_re.isOpen_preimage _ isOpen_Ioi).inter
            (Complex.continuous_re.isOpen_preimage _ isOpen_Iio))
      have hU_conv : Convex ℝ U := by
        intro x hx y hy a b ha hb hab
        have hpos : 0 < a ∨ 0 < b := by by_contra h; push Not at h; linarith
        refine ⟨?_, ?_, ?_⟩
        · simp only [Complex.add_im, Complex.real_smul, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
            zero_mul, add_zero]
          have h1 := abs_add_le (a * x.im) (b * y.im)
          rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb] at h1
          rcases hpos with ha' | hb' <;> nlinarith [hx.1, hy.1]
        · simp only [Complex.add_re, Complex.real_smul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
            zero_mul, sub_zero]
          rcases hpos with ha' | hb' <;> nlinarith [hx.2.1, hy.2.1]
        · simp only [Complex.add_re, Complex.real_smul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
            zero_mul, sub_zero]
          rcases hpos with ha' | hb' <;> nlinarith [hx.2.2, hy.2.2]
      have hU_ne : ∀ z ∈ U, θFn z ≠ 0 := by
        intro z hz
        refine θFn_ne_zero_of_not_half_lattice fun a b₀ h => ?_
        have hre : z.re = (a : ℝ) + 1 / 2 := by have := congrArg Complex.re h; simpa using this
        have him : z.im = (b₀ : ℝ) := by have := congrArg Complex.im h; simpa using this
        have hb0 : b₀ = 0 := by
          have : |(b₀ : ℝ)| < 1 / 4 := by rw [← him]; exact hz.1
          have h1 : (-1 : ℤ) < b₀ := by exact_mod_cast (by linarith [(abs_lt.mp this).1] : (-1 : ℝ) < b₀)
          have h2 : b₀ < 1 := by exact_mod_cast (by linarith [(abs_lt.mp this).2] : (b₀ : ℝ) < 1)
          omega
        have ha1 : (a : ℝ) < 0 := by linarith [hz.2.2]
        have ha2 : (-1 : ℝ) < (a : ℝ) := by linarith [hz.2.1]
        have ha1' : a < 0 := by exact_mod_cast ha1
        have ha2' : -1 < a := by exact_mod_cast ha2
        omega
      have hP_an : AnalyticOnNhd ℂ PFn U :=
        DifferentiableOn.analyticOnNhd (fun z hz => (PFn_diff_of_ne (hU_ne z hz)).differentiableWithinAt) hU_open
      have hU0 : (0 : ℂ) ∈ U := by simp [U]
      have hev0 : PFn =ᶠ[nhds (0 : ℂ)] (fun _ => (ω : ℂ) ^ 2) := by
        filter_upwards [isOpen_ball.mem_nhds (Metric.mem_ball_self (by norm_num : (0 : ℝ) < 1 / 4))] with z hz
        exact hP_const_ball z hz
      have hU_eq := hP_an.eqOn_of_preconnected_of_eventuallyEq analyticOnNhd_const hU_conv.isPreconnected hU0 hev0
      obtain ⟨r₀, _, Q, hr₀_pos, hr₀_le, hQ_diff, hP_eq, _⟩ := PFn_laurent_at_half
      have hQ_cont0 : ContinuousAt Q 0 :=
        (hQ_diff.differentiableAt (isOpen_ball.mem_nhds (Metric.mem_ball_self hr₀_pos))).continuousAt
      obtain ⟨δ, hδ_pos, hδ⟩ := Metric.continuousAt_iff.mp hQ_cont0 1 zero_lt_one
      set t : ℝ := min (min (r₀ / 2) (δ / 2)) (1 / (4 * (‖Q 0‖ + ω ^ 2 + 2)))
      have ht_pos : 0 < t := lt_min (lt_min (by positivity) (by positivity)) (by positivity)
      have ht_le_r0 : t < r₀ := by
        have : t ≤ r₀ / 2 := le_trans (min_le_left _ _) (min_le_left _ _)
        linarith
      have ht_le_δ : t < δ := by
        have : t ≤ δ / 2 := le_trans (min_le_left _ _) (min_le_right _ _)
        linarith
      have hz_U : ((1 / 2 - t : ℝ) : ℂ) ∈ U := by
        dsimp [U]; simp only [Complex.ofReal_im, abs_zero, Complex.ofReal_re]
        exact ⟨by norm_num, by linarith, by linarith⟩
      have h1 := hU_eq hz_U
      have h2 := hP_eq ((-t : ℝ) : ℂ) (by
        rw [Metric.mem_ball, dist_zero_right, Complex.norm_real, Real.norm_eq_abs, abs_neg, abs_of_pos ht_pos]
        exact ht_le_r0) (Complex.ofReal_ne_zero.mpr (neg_ne_zero.mpr ht_pos.ne'))
      have harg : (1 / 2 : ℂ) + ((-t : ℝ) : ℂ) = ((1 / 2 - t : ℝ) : ℂ) := by push_cast; ring
      rw [harg, h1] at h2
      have hQ_bd : ‖Q ((-t : ℝ) : ℂ)‖ ≤ ‖Q 0‖ + 1 := by
        have hd := hδ (by
          rw [dist_zero_right, Complex.norm_real, Real.norm_eq_abs, abs_neg, abs_of_pos ht_pos]
          exact ht_le_δ)
        have htri := norm_sub_norm_le (Q ((-t : ℝ) : ℂ)) (Q 0)
        rw [dist_eq_norm] at hd; linarith
      have hinv_eq : (1 : ℂ) / (4 * ((-t : ℝ) : ℂ) ^ 2) = (ω : ℂ) ^ 2 - Q ((-t : ℝ) : ℂ) := by
        linear_combination -h2
      have hinv_norm : ‖(1 : ℂ) / (4 * ((-t : ℝ) : ℂ) ^ 2)‖ = 1 / (4 * t ^ 2) := by
        rw [norm_div, norm_one, norm_mul, Complex.norm_ofNat, norm_pow, Complex.norm_real,
          Real.norm_eq_abs, abs_neg, abs_of_pos ht_pos]
      have hnorm_le : 1 / (4 * t ^ 2) ≤ ω ^ 2 + ‖Q 0‖ + 1 := by
        rw [← hinv_norm, hinv_eq]
        have := norm_sub_le ((ω : ℂ) ^ 2) (Q ((-t : ℝ) : ℂ))
        rw [norm_pow, Complex.norm_real, Real.norm_of_nonneg hω_pos.le] at this
        linarith
      have ht_small : t ≤ 1 / (4 * (‖Q 0‖ + ω ^ 2 + 2)) := min_le_right _ _
      have ht_lt1 : t < 1 := by
        have : 1 / (4 * (‖Q 0‖ + ω ^ 2 + 2)) < 1 := by
          rw [div_lt_one (by positivity)]; linarith [norm_nonneg (Q 0), sq_nonneg ω]
        linarith
      have h4t2 : 4 * t ^ 2 < 4 * t := by nlinarith
      have h4t_le : 4 * t ≤ 1 / (‖Q 0‖ + ω ^ 2 + 2) := by
        have hpos : (0 : ℝ) < ‖Q 0‖ + ω ^ 2 + 2 := by positivity
        rw [le_div_iff₀ hpos]
        have := (le_div_iff₀ (by positivity : (0 : ℝ) < 4 * (‖Q 0‖ + ω ^ 2 + 2))).mp ht_small
        linarith
      have hbig : ‖Q 0‖ + ω ^ 2 + 2 ≤ 1 / (4 * t ^ 2) := by
        rw [le_div_iff₀ (by positivity : (0 : ℝ) < 4 * t ^ 2)]
        have hpos : (0 : ℝ) < ‖Q 0‖ + ω ^ 2 + 2 := by positivity
        have h1' : 4 * t * (‖Q 0‖ + ω ^ 2 + 2) ≤ 1 := (le_div_iff₀ hpos).mp h4t_le
        nlinarith
      linarith
    have hode2_ball : ∀ h ∈ ball (0 : ℂ) (1 / 4), deriv (deriv wp) h = 8 * (ω : ℂ) ^ 2 * (3 * wp h ^ 2 - 1) := by
      obtain ⟨h₀, hh₀_mem, hh₀_ne⟩ := hdwp_ne_ident
      have hev_eq : deriv (deriv wp) =ᶠ[nhds h₀] (fun z => 8 * (ω : ℂ) ^ 2 * (3 * wp z ^ 2 - 1)) := by
        filter_upwards [((hwp_do.deriv isOpen_ball).continuousOn.isOpen_inter_preimage isOpen_ball isOpen_ne).mem_nhds
          ⟨hh₀_mem, hh₀_ne⟩] with z ⟨hz_b, hz_ne⟩
        exact sub_eq_zero.mp ((mul_eq_zero.mp (hprod_zero z hz_b)).resolve_left hz_ne)
      have han1 : AnalyticOnNhd ℂ (deriv (deriv wp)) (ball 0 (1 / 4)) :=
        ((hwp_do.deriv isOpen_ball).deriv isOpen_ball).analyticOnNhd isOpen_ball
      have han2 : AnalyticOnNhd ℂ (fun z => 8 * (ω : ℂ) ^ 2 * (3 * wp z ^ 2 - 1)) (ball 0 (1 / 4)) :=
        ((differentiableOn_const _).mul (((differentiableOn_const 3).mul (hwp_do.pow 2)).sub (differentiableOn_const 1))).analyticOnNhd isOpen_ball
      exact han1.eqOn_of_preconnected_of_eventuallyEq han2 (convex_ball (0 : ℂ) (1 / 4)).isPreconnected hh₀_mem hev_eq
    intro h hh
    exact ⟨(h12 h hh).1, (h12 h hh).2, hode2_ball h (by simpa [Metric.mem_ball] using hh)⟩
  change wp 0 = 1 ∧
    (∀ h : ℂ, ‖h‖ < 1 / 4 →
      deriv zeta h = -(2 * (ω : ℂ)) * wp h ∧
      (deriv wp h / (2 * (ω : ℂ))) ^ 2 = 4 * wp h ^ 3 - 4 * wp h ∧
      deriv (deriv wp) h = 8 * (ω : ℂ) ^ 2 * (3 * wp h ^ 2 - 1)) ∧
    (∀ h : ℂ, ‖h‖ ≤ 1 / 24 → ‖deriv wp h / (8 * (ω : ℂ))‖ ≤ 1 / 8)
  refine ⟨hwp0, hode_ball, ?_⟩
  -- ODE bootstrap on closedBall 0 (1/24) using ω ≤ 4/3!
  intro h hh
  have hω_le : ω ≤ 4 / 3 := omega_le_four_thirds
  have hdwp0 : deriv wp 0 = 0 := by
    have h1 := (hode_ball 0 (by norm_num)).2.1
    rw [hwp0] at h1
    have h2 : (deriv wp 0 / (2 * (ω : ℂ))) ^ 2 = 0 := by rw [h1]; ring
    exact (div_eq_zero_iff.mp (sq_eq_zero_iff.mp h2)).resolve_right (mul_ne_zero (by norm_num) hω_ne)
  by_cases hh0 : h = 0
  · subst hh0; rw [hdwp0, zero_div, norm_zero]; norm_num
  · set R : ℝ := ‖h‖
    have hR_pos : 0 < R := norm_pos_iff.mpr hh0
    have hR_le : R ≤ 1 / 24 := hh
    set u : ℂ := h / (R : ℂ)
    have hu_norm : ‖u‖ = 1 := by
      dsimp [u]; rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hR_pos.le, div_self hR_pos.ne']
    have hu_mul : (R : ℂ) * u = h := by
      dsimp [u]; exact mul_div_cancel₀ h (Complex.ofReal_ne_zero.mpr hR_pos.ne')
    -- Show ∀ t ∈ [0, R], ‖wp (t * u) - 1‖ ≤ 33 / 1000 via connectedness / supremum contradiction
    have hboot : ∀ t : ℝ, 0 ≤ t → t ≤ R → ‖wp ((t : ℂ) * u) - 1‖ ≤ 33 / 1000 := by
      have hcont_t : ContinuousOn (fun t : ℝ => ‖wp ((t : ℂ) * u) - 1‖) (Set.Icc 0 R) := by
        refine ContinuousOn.norm ((ContinuousOn.comp hwp_do.continuousOn
          (Continuous.continuousOn (by fun_prop)) fun t ht => ?_).sub continuousOn_const)
        rw [Metric.mem_ball, dist_zero_right, norm_mul, Complex.norm_real, Real.norm_of_nonneg ht.1, hu_norm, mul_one]
        linarith [ht.2]
      by_contra hbad
      push Not at hbad
      obtain ⟨t₁, ht₁0, ht₁R, ht₁_gt⟩ := hbad
      let S : Set ℝ := {t ∈ Set.Icc 0 R | 33 / 1000 ≤ ‖wp ((t : ℂ) * u) - 1‖}
      have hSne : S.Nonempty := ⟨t₁, ⟨ht₁0, ht₁R⟩, ht₁_gt.le⟩
      have hSclosed : IsClosed S := hcont_t.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici
      have hSbdd : BddBelow S := ⟨0, fun t ht => ht.1.1⟩
      set t₀ : ℝ := sInf S
      have ht₀_mem : t₀ ∈ S := hSclosed.csInf_mem hSne hSbdd
      have ht₀_pos : 0 < t₀ := by
        by_contra h0
        have ht₀_eq : t₀ = 0 := le_antisymm (not_lt.mp h0) ht₀_mem.1.1
        have hge := ht₀_mem.2
        rw [ht₀_eq, Complex.ofReal_zero, zero_mul, hwp0, sub_self, norm_zero] at hge
        norm_num at hge
      have hle_on : ∀ s : ℝ, 0 ≤ s → s ≤ t₀ → ‖wp ((s : ℂ) * u) - 1‖ ≤ 33 / 1000 := by
        intro s hs0 hst₀
        by_cases hlt : s < t₀
        · by_contra hgt; push Not at hgt
          have hmem : s ∈ S := ⟨⟨hs0, le_trans hlt.le ht₀_mem.1.2⟩, hgt.le⟩
          linarith [csInf_le hSbdd hmem]
        · have hs_eq : s = t₀ := le_antisymm hst₀ (not_lt.mp hlt)
          rw [hs_eq]
          -- By continuity from the left on [0, t₀), ‖wp(t₀ * u) - 1‖ ≤ 33/1000
          have htend : Filter.Tendsto (fun y : ℝ => ‖wp ((y : ℂ) * u) - 1‖)
              (nhdsWithin t₀ (Set.Ico 0 t₀)) (nhds ‖wp ((t₀ : ℂ) * u) - 1‖) :=
            (hcont_t t₀ ht₀_mem.1).mono_left (nhdsWithin_mono t₀ fun y hy => ⟨hy.1, le_trans hy.2.le ht₀_mem.1.2⟩)
          have hne_bot : (nhdsWithin t₀ (Set.Ico 0 t₀)).NeBot :=
            mem_closure_iff_nhdsWithin_neBot.mp (by rw [closure_Ico ht₀_pos.ne]; exact ⟨ht₀_pos.le, le_rfl⟩)
          exact le_of_tendsto htend (Filter.eventually_of_mem self_mem_nhdsWithin fun y hy => by
            by_contra hgt; push Not at hgt
            linarith [csInf_le hSbdd ⟨⟨hy.1, le_trans hy.2.le ht₀_mem.1.2⟩, hgt.le⟩, hy.2])
      -- Bound ‖deriv wp (s * u)‖ ≤ 8 * ω^2 * (221/100) * s for s ∈ [0, t₀]
      have hdwp_le : ∀ s : ℝ, 0 ≤ s → s ≤ t₀ → ‖deriv wp ((s : ℂ) * u)‖ ≤ 8 * ω ^ 2 * (221 / 100) * s := by
        intro s hs0 hst₀
        have hconv : Convex ℝ (Set.Icc (0 : ℝ) s) := convex_Icc 0 s
        have hmvt := hconv.norm_image_sub_le_of_norm_hasDerivWithin_le
          (f := fun y : ℝ => deriv wp ((y : ℂ) * u))
          (f' := fun y : ℝ => u * deriv (deriv wp) ((y : ℂ) * u))
          (C := 8 * ω ^ 2 * (221 / 100))
          (fun y hy => by
            have hy4 : ‖(y : ℂ) * u‖ < 1 / 4 := by
              rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hy.1, hu_norm, mul_one]
              linarith [hy.2, hst₀, ht₀_mem.1.2]
            have hd1 := ((hwp_do.deriv isOpen_ball).differentiableAt
              (isOpen_ball.mem_nhds (by rw [Metric.mem_ball, dist_zero_right]; exact hy4))).hasDerivAt
            have hd2 : HasDerivAt (fun x : ℝ => (x : ℂ) * u) u y := by
              simpa using ((hasDerivAt_id y).ofReal_comp).mul_const u
            have hdc := hd1.scomp y hd2
            dsimp only [Function.comp_def] at hdc
            rw [smul_eq_mul] at hdc
            exact hdc.hasDerivWithinAt)
          (fun y hy => by
            have hy4 : ‖(y : ℂ) * u‖ < 1 / 4 := by
              rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hy.1, hu_norm, mul_one]
              linarith [hy.2, hst₀, ht₀_mem.1.2]
            rw [norm_mul, hu_norm, one_mul, (hode_ball _ hy4).2.2, norm_mul, norm_mul,
              Complex.norm_ofNat, norm_pow, Complex.norm_real, Real.norm_of_nonneg hω_pos.le]
            set d : ℂ := wp ((y : ℂ) * u) - 1
            have hd_le : ‖d‖ ≤ 33 / 1000 := hle_on y hy.1 (le_trans hy.2 hst₀)
            have h3_eq : 3 * wp ((y : ℂ) * u) ^ 2 - 1 = 2 + 6 * d + 3 * d ^ 2 := by dsimp [d]; ring
            have h3_le : ‖3 * wp ((y : ℂ) * u) ^ 2 - 1‖ ≤ 221 / 100 := by
              rw [h3_eq]
              calc ‖2 + 6 * d + 3 * d ^ 2‖
                  ≤ ‖(2 : ℂ) + 6 * d‖ + ‖3 * d ^ 2‖ := norm_add_le _ _
                _ ≤ (‖(2 : ℂ)‖ + ‖6 * d‖) + ‖3 * d ^ 2‖ := add_le_add (norm_add_le _ _) le_rfl
                _ = 2 + 6 * ‖d‖ + 3 * ‖d‖ ^ 2 := by simp [norm_pow]
                _ ≤ 2 + 6 * (33 / 1000) + 3 * (33 / 1000) ^ 2 := by nlinarith [norm_nonneg d]
                _ ≤ 221 / 100 := by norm_num
            exact mul_le_mul_of_nonneg_left h3_le (by positivity))
          ⟨le_rfl, hs0⟩ ⟨hs0, le_rfl⟩
        simpa [hdwp0, Real.norm_of_nonneg hs0] using hmvt
      -- Integrate deriv wp along [0, t₀] using FTC to get ‖wp(t₀ * u) - 1‖ ≤ 8 * ω^2 * (221/100) * t₀^2 / 2 < 33/1000!
      have hftc : wp ((t₀ : ℂ) * u) - 1 = ∫ s in (0 : ℝ)..t₀, u * deriv wp ((s : ℂ) * u) := by
        have hcont_d : ContinuousOn (fun s : ℝ => u * deriv wp ((s : ℂ) * u)) (Set.uIcc 0 t₀) := by
          rw [Set.uIcc_of_le ht₀_pos.le]
          refine continuousOn_const.mul ((hwp_do.deriv isOpen_ball).continuousOn.comp
            (Continuous.continuousOn (by fun_prop)) fun s hs => ?_)
          rw [Metric.mem_ball, dist_zero_right, norm_mul, Complex.norm_real, Real.norm_of_nonneg hs.1, hu_norm, mul_one]
          linarith [hs.2, ht₀_mem.1.2]
        have h := intervalIntegral.integral_eq_sub_of_hasDerivAt
          (f := fun s : ℝ => wp ((s : ℂ) * u))
          (f' := fun s : ℝ => u * deriv wp ((s : ℂ) * u))
          (fun s hs => by
            rw [Set.uIcc_of_le ht₀_pos.le] at hs
            have hs4 : ‖(s : ℂ) * u‖ < 1 / 4 := by
              rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hs.1, hu_norm, mul_one]
              linarith [hs.2, ht₀_mem.1.2]
            have hd1 := (hwp_do.differentiableAt
              (isOpen_ball.mem_nhds (by rw [Metric.mem_ball, dist_zero_right]; exact hs4))).hasDerivAt
            have hd2 : HasDerivAt (fun x : ℝ => (x : ℂ) * u) u s := by
              simpa using ((hasDerivAt_id s).ofReal_comp).mul_const u
            have hdc := hd1.scomp s hd2
            dsimp only [Function.comp_def] at hdc
            rwa [smul_eq_mul] at hdc)
          hcont_d.intervalIntegrable
        simpa [hwp0] using h.symm
      have hnorm_lt : ‖wp ((t₀ : ℂ) * u) - 1‖ < 33 / 1000 := by
        rw [hftc]
        have h1 : ‖∫ s in (0 : ℝ)..t₀, u * deriv wp ((s : ℂ) * u)‖ ≤
            ∫ s in (0 : ℝ)..t₀, ‖u * deriv wp ((s : ℂ) * u)‖ :=
          intervalIntegral.norm_integral_le_integral_norm ht₀_pos.le
        have h2 : ∫ s in (0 : ℝ)..t₀, ‖u * deriv wp ((s : ℂ) * u)‖ ≤
            ∫ s in (0 : ℝ)..t₀, (8 * ω ^ 2 * (221 / 100) * s) := by
          refine intervalIntegral.integral_mono_on ht₀_pos.le ?_ (Continuous.intervalIntegrable (by fun_prop) _ _) fun s hs => ?_
          · refine (ContinuousOn.norm (continuousOn_const.mul ((hwp_do.deriv isOpen_ball).continuousOn.comp
              (Continuous.continuousOn (by fun_prop)) fun x hx => ?_))).intervalIntegrable_of_Icc ht₀_pos.le
            rw [Metric.mem_ball, dist_zero_right, norm_mul, Complex.norm_real, Real.norm_of_nonneg hx.1, hu_norm, mul_one]
            linarith [hx.2, ht₀_mem.1.2]
          · rw [norm_mul, hu_norm, one_mul]
            exact hdwp_le s hs.1 hs.2
        have h3 : ∫ s in (0 : ℝ)..t₀, (8 * ω ^ 2 * (221 / 100) * s) =
            8 * ω ^ 2 * (221 / 100) * (t₀ ^ 2 / 2) := by
          rw [intervalIntegral.integral_const_mul, integral_id]; ring
        have ht₀_24 : t₀ ≤ 1 / 24 := le_trans ht₀_mem.1.2 hR_le
        have ht₀_sq : t₀ ^ 2 ≤ (1 / 24 : ℝ) ^ 2 := pow_le_pow_left₀ ht₀_pos.le ht₀_24 2
        have hω_sq : ω ^ 2 ≤ (4 / 3 : ℝ) ^ 2 := pow_le_pow_left₀ hω_pos.le hω_le 2
        have h4 : 8 * ω ^ 2 * (221 / 100) * (t₀ ^ 2 / 2) ≤
            8 * (4 / 3 : ℝ) ^ 2 * (221 / 100) * ((1 / 24 : ℝ) ^ 2 / 2) := by
          have := mul_le_mul hω_sq ht₀_sq (by positivity) (by positivity)
          nlinarith
        have h5 : 8 * (4 / 3 : ℝ) ^ 2 * (221 / 100) * ((1 / 24 : ℝ) ^ 2 / 2) < 33 / 1000 := by norm_num
        linarith
      linarith [ht₀_mem.2]
    -- Now one final MVT on [0, R] gives ‖deriv wp h‖ ≤ 8 * ω^2 * (221/100) * R ≤ ω!
    have hmvt := (convex_Icc (0 : ℝ) R).norm_image_sub_le_of_norm_hasDerivWithin_le
      (f := fun y : ℝ => deriv wp ((y : ℂ) * u))
      (f' := fun y : ℝ => u * deriv (deriv wp) ((y : ℂ) * u))
      (C := 8 * ω ^ 2 * (221 / 100))
      (fun y hy => by
        have hy4 : ‖(y : ℂ) * u‖ < 1 / 4 := by
          rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hy.1, hu_norm, mul_one]; linarith [hy.2]
        have hd1 := ((hwp_do.deriv isOpen_ball).differentiableAt
          (isOpen_ball.mem_nhds (by rw [Metric.mem_ball, dist_zero_right]; exact hy4))).hasDerivAt
        have hd2 : HasDerivAt (fun x : ℝ => (x : ℂ) * u) u y := by
          simpa using ((hasDerivAt_id y).ofReal_comp).mul_const u
        have hdc := hd1.scomp y hd2
        dsimp only [Function.comp_def] at hdc
        rw [smul_eq_mul] at hdc
        exact hdc.hasDerivWithinAt)
      (fun y hy => by
        have hy4 : ‖(y : ℂ) * u‖ < 1 / 4 := by
          rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hy.1, hu_norm, mul_one]; linarith [hy.2]
        rw [norm_mul, hu_norm, one_mul, (hode_ball _ hy4).2.2, norm_mul, norm_mul,
          Complex.norm_ofNat, norm_pow, Complex.norm_real, Real.norm_of_nonneg hω_pos.le]
        set d : ℂ := wp ((y : ℂ) * u) - 1
        have hd_le : ‖d‖ ≤ 33 / 1000 := hboot y hy.1 hy.2
        have h3_eq : 3 * wp ((y : ℂ) * u) ^ 2 - 1 = 2 + 6 * d + 3 * d ^ 2 := by dsimp [d]; ring
        have h3_le : ‖3 * wp ((y : ℂ) * u) ^ 2 - 1‖ ≤ 221 / 100 := by
          rw [h3_eq]
          calc ‖2 + 6 * d + 3 * d ^ 2‖ ≤ ‖(2 : ℂ) + 6 * d‖ + ‖3 * d ^ 2‖ := norm_add_le _ _
            _ ≤ (‖(2 : ℂ)‖ + ‖6 * d‖) + ‖3 * d ^ 2‖ := add_le_add (norm_add_le _ _) le_rfl
            _ = 2 + 6 * ‖d‖ + 3 * ‖d‖ ^ 2 := by simp [norm_pow]
            _ ≤ 2 + 6 * (33 / 1000) + 3 * (33 / 1000) ^ 2 := by nlinarith [norm_nonneg d]
            _ ≤ 221 / 100 := by norm_num
        exact mul_le_mul_of_nonneg_left h3_le (by positivity))
      ⟨le_rfl, hR_pos.le⟩ ⟨hR_pos.le, le_rfl⟩
    simp only [Complex.ofReal_zero, zero_mul, hdwp0, sub_zero, hu_mul, Real.norm_of_nonneg hR_pos.le] at hmvt
    rw [norm_div, norm_mul, Complex.norm_ofNat, Complex.norm_real, Real.norm_of_nonneg hω_pos.le,
      div_le_iff₀ (by positivity)]
    have hprod : 8 * ω ^ 2 * (221 / 100) * R ≤ 8 * ω * (4 / 3) * (221 / 100) * (1 / 24) := by
      have h1 : ω * R ≤ (4 / 3) * (1 / 24) := mul_le_mul hω_le hR_le hR_pos.le (by norm_num)
      nlinarith [hω_pos]
    have hnum : (4 / 3 : ℝ) * (221 / 100) * (1 / 24) ≤ 1 / 8 := by norm_num
    nlinarith [hω_pos]

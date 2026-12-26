import OMAReductions.R_mo_375198_R1_H3_R1_H1_R1_H1_R1_H1_R1
import Mathlib

-- Credit: @bigdegenenergy

/-!
Proof of mo-375198.R1.H3.R1.H1.R1.H1.R1.H1.R1.H2:
Merging a connected finite family of coherently oriented triangles along a dual
spanning tree produces a single oriented polygon quotient Quot (R partner).
-/

namespace OMA.P_mo_375198_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2

open Set Topology Complex

noncomputable section

abbrev D := Metric.closedBall (0 : ℂ) 1

def z (t : ℝ) : D := ⟨t.fourierChar, t.fourierChar.2.le⟩

def R {n : ℕ} (partner : Fin n → Fin n) (u v : D) : Prop :=
  ∃ (i : Fin n) (t : Icc (0 : ℝ) 1),
    u = z ((i.val + t.val) / n) ∧ v = z (((partner i).val + 1 - t.val) / n)

/-! ### Elementary circle and disk primitives -/

private lemma z_val (t : ℝ) : (z t : ℂ) = Complex.exp ((2 * Real.pi * t : ℝ) * Complex.I) := by
  simp [z, Real.fourierChar_apply]

private lemma z_norm (t : ℝ) : ‖(z t : ℂ)‖ = 1 :=
  mem_sphere_zero_iff_norm.mp (Real.fourierChar t).2

private lemma z_add_int (t : ℝ) (k : ℤ) : z (t + k) = z t := by
  apply Subtype.ext
  rw [z_val, z_val]
  have h : ((2 * Real.pi * (t + k) : ℝ) : ℂ) * Complex.I =
      ((2 * Real.pi * t : ℝ) : ℂ) * Complex.I + k * (2 * Real.pi * Complex.I) := by
    push_cast; ring
  rw [h, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]

private lemma z_eq_iff (s t : ℝ) : z s = z t ↔ ∃ k : ℤ, s = t + k := by
  constructor
  · intro h
    have h1 : Complex.exp ((2 * Real.pi * s : ℝ) * Complex.I) =
        Complex.exp ((2 * Real.pi * t : ℝ) * Complex.I) := by
      simpa [z_val] using congrArg Subtype.val h
    rw [Complex.exp_eq_exp_iff_exists_int] at h1
    rcases h1 with ⟨k, hk⟩
    refine ⟨k, ?_⟩
    have h2 : (2 * Real.pi * s : ℂ) = (2 * Real.pi * t : ℂ) + k * (2 * Real.pi) := by
      apply mul_right_cancel₀ Complex.I_ne_zero
      calc (2 * Real.pi * s : ℂ) * Complex.I = ((2 * Real.pi * s : ℝ) : ℂ) * Complex.I := by push_cast; ring
        _ = ((2 * Real.pi * t : ℝ) : ℂ) * Complex.I + k * (2 * Real.pi * Complex.I) := hk
        _ = ((2 * Real.pi * t : ℂ) + k * (2 * Real.pi)) * Complex.I := by push_cast; ring
    have h3 : (2 * Real.pi * s : ℝ) = 2 * Real.pi * t + k * (2 * Real.pi) := by exact_mod_cast h2
    have hpi : (0 : ℝ) < 2 * Real.pi := by positivity
    nlinarith
  · rintro ⟨k, rfl⟩; exact z_add_int t k

private lemma fourierChar_eq_iff (s t : ℝ) :
    Real.fourierChar s = Real.fourierChar t ↔ ∃ k : ℤ, s = t + k := by
  constructor
  · intro h
    have hz : z s = z t := Subtype.ext (congrArg (fun u : Circle => (u : ℂ)) h)
    exact (z_eq_iff s t).mp hz
  · rintro ⟨k, rfl⟩
    exact Subtype.ext (congrArg (fun w : D => (w : ℂ)) (z_add_int t k))

private lemma fourierChar_arg_div (u : Circle) :
    Real.fourierChar (Complex.arg (u : ℂ) / (2 * Real.pi)) = u := by
  apply Subtype.ext
  rw [Real.fourierChar_apply]
  have h1 : (2 * Real.pi * (Complex.arg (u : ℂ) / (2 * Real.pi)) : ℝ) = Complex.arg (u : ℂ) := by
    field_simp [Real.pi_ne_zero]
  rw [h1]
  have hnorm : ‖(u : ℂ)‖ = 1 := mem_sphere_zero_iff_norm.mp u.2
  have h := Complex.norm_mul_exp_arg_mul_I (u : ℂ)
  rw [hnorm, Complex.ofReal_one, one_mul] at h
  exact h

private lemma re_sq_add_im_sq_le_one (w : D) : w.1.re ^ 2 + w.1.im ^ 2 ≤ 1 := by
  have hw : ‖w.1‖ ≤ 1 := mem_closedBall_zero_iff.mp w.2
  have hns : Complex.normSq w.1 ≤ 1 := by
    rw [Complex.normSq_eq_norm_sq]; nlinarith [norm_nonneg w.1]
  simpa [Complex.normSq_apply, sq] using hns

private lemma z_re (t : ℝ) : (z t : ℂ).re = Real.cos (2 * Real.pi * t) := by
  rw [z_val, Complex.exp_ofReal_mul_I_re]

private lemma z_im (t : ℝ) : (z t : ℂ).im = Real.sin (2 * Real.pi * t) := by
  rw [z_val, Complex.exp_ofReal_mul_I_im]

private def diskHomeoRot (c : ℝ) : D ≃ₜ D where
  toFun w := ⟨(Real.fourierChar c : ℂ) * w.1, by
    rw [mem_closedBall_zero_iff, norm_mul, mem_sphere_zero_iff_norm.mp (Real.fourierChar c).2, one_mul]
    exact mem_closedBall_zero_iff.mp w.2⟩
  invFun w := ⟨(Real.fourierChar (-c) : ℂ) * w.1, by
    rw [mem_closedBall_zero_iff, norm_mul, mem_sphere_zero_iff_norm.mp (Real.fourierChar (-c)).2, one_mul]
    exact mem_closedBall_zero_iff.mp w.2⟩
  left_inv w := by
    apply Subtype.ext
    change (Real.fourierChar (-c) : ℂ) * ((Real.fourierChar c : ℂ) * w.1) = w.1
    rw [← mul_assoc]
    have hmul : (Real.fourierChar (-c) : ℂ) * (Real.fourierChar c : ℂ) = 1 := by
      rw [Real.fourierChar_apply, Real.fourierChar_apply, ← Complex.exp_add]
      have : ((2 * Real.pi * -c : ℝ) : ℂ) * Complex.I + ((2 * Real.pi * c : ℝ) : ℂ) * Complex.I = 0 := by
        push_cast; ring
      rw [this, Complex.exp_zero]
    rw [hmul, one_mul]
  right_inv w := by
    apply Subtype.ext
    change (Real.fourierChar c : ℂ) * ((Real.fourierChar (-c) : ℂ) * w.1) = w.1
    rw [← mul_assoc]
    have hmul : (Real.fourierChar c : ℂ) * (Real.fourierChar (-c) : ℂ) = 1 := by
      rw [Real.fourierChar_apply, Real.fourierChar_apply, ← Complex.exp_add]
      have : ((2 * Real.pi * c : ℝ) : ℂ) * Complex.I + ((2 * Real.pi * -c : ℝ) : ℂ) * Complex.I = 0 := by
        push_cast; ring
      rw [this, Complex.exp_zero]
    rw [hmul, one_mul]
  continuous_toFun := Continuous.subtype_mk (continuous_const.mul continuous_subtype_val) _
  continuous_invFun := Continuous.subtype_mk (continuous_const.mul continuous_subtype_val) _

private lemma diskHomeoRot_z (c t : ℝ) : diskHomeoRot c (z t) = z (t + c) := by
  apply Subtype.ext
  change (Real.fourierChar c : ℂ) * (z t : ℂ) = (z (t + c) : ℂ)
  rw [Real.fourierChar_apply, z_val, z_val, ← Complex.exp_add]
  congr 1; push_cast; ring

private lemma unit_div_norm_mem_circle {w : ℂ} (hw : w ≠ 0) :
    w / (‖w‖ : ℂ) ∈ Submonoid.unitSphere ℂ := by
  show w / (‖w‖ : ℂ) ∈ Metric.sphere (0 : ℂ) 1
  rw [mem_sphere_zero_iff_norm, norm_div, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg w)]
  exact div_self (norm_ne_zero_iff.mpr hw)

private def mkUnitCircle {w : ℂ} (hw : w ≠ 0) : Circle :=
  ⟨w / (‖w‖ : ℂ), unit_div_norm_mem_circle hw⟩

private def radialFun (g : Circle → Circle) (w : D) : D :=
  ⟨if h : w.1 = 0 then 0 else (‖w.1‖ : ℂ) * (g (mkUnitCircle h) : ℂ), by
    rw [mem_closedBall_zero_iff]
    split_ifs with h
    · simp
    · rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg w.1)]
      have hg : ‖(g (mkUnitCircle h) : ℂ)‖ = 1 := mem_sphere_zero_iff_norm.mp (g _).2
      rw [hg, mul_one]
      exact mem_closedBall_zero_iff.mp w.2⟩

private lemma norm_radialFun (g : Circle → Circle) (w : D) : ‖(radialFun g w : ℂ)‖ = ‖w.1‖ := by
  change ‖if h : w.1 = 0 then (0 : ℂ) else (‖w.1‖ : ℂ) * (g (mkUnitCircle h) : ℂ)‖ = ‖w.1‖
  split_ifs with h
  · simp [h]
  · rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg w.1)]
    have hg : ‖(g (mkUnitCircle h) : ℂ)‖ = 1 := mem_sphere_zero_iff_norm.mp (g _).2
    rw [hg, mul_one]

private lemma continuous_radialFun {g : Circle → Circle} (hg : Continuous g) : Continuous (radialFun g) := by
  refine Continuous.subtype_mk ?_ _
  rw [continuous_iff_continuousAt]
  intro w
  by_cases hw : w.1 = 0
  · rw [Metric.continuousAt_iff]
    intro ε hε
    refine ⟨ε, hε, fun u hu => ?_⟩
    rw [dist_eq_norm]
    have h0 : (radialFun g w : ℂ) = 0 := by change (if h : w.1 = 0 then _ else _) = 0; rw [dif_pos hw]
    change ‖(radialFun g u : ℂ) - (radialFun g w : ℂ)‖ < ε
    rw [h0, sub_zero, norm_radialFun]
    have hdist : ‖u.1‖ = dist u w := by
      rw [Subtype.dist_eq, dist_eq_norm, hw, sub_zero]
    rw [hdist]
    exact hu
  · let U : Set D := {u : D | u.1 ≠ 0}
    have hU : IsOpen U := isOpen_ne.preimage continuous_subtype_val
    have hunit : Continuous (fun u : U => mkUnitCircle u.2) := by
      refine Continuous.subtype_mk ?_ _
      refine Continuous.div (continuous_subtype_val.comp continuous_subtype_val) ?_ ?_
      · exact Complex.continuous_ofReal.comp (continuous_norm.comp (continuous_subtype_val.comp continuous_subtype_val))
      · intro u; exact_mod_cast norm_ne_zero_iff.mpr u.2
    have hcontU : Continuous (fun u : U => (radialFun g u.1 : ℂ)) := by
      have heq : (fun u : U => (radialFun g u.1 : ℂ)) =
          fun u : U => (‖u.1.1‖ : ℂ) * (g (mkUnitCircle u.2) : ℂ) := by
        ext u
        change (if h : u.1.1 = 0 then (0 : ℂ) else (‖u.1.1‖ : ℂ) * (g (mkUnitCircle h) : ℂ)) = _
        rw [dif_neg u.2]
      rw [heq]
      exact (Complex.continuous_ofReal.comp (continuous_norm.comp (continuous_subtype_val.comp continuous_subtype_val))).mul
        (continuous_subtype_val.comp (hg.comp hunit))
    have hcontOn : ContinuousOn (fun u : D => (radialFun g u : ℂ)) U :=
      continuousOn_iff_continuous_domRestrict.mpr hcontU
    exact hcontOn.continuousAt (hU.mem_nhds hw)

private lemma radialFun_comp (g₂ g₁ : Circle → Circle) (w : D) :
    radialFun g₂ (radialFun g₁ w) = radialFun (g₂ ∘ g₁) w := by
  apply Subtype.ext
  by_cases hw : w.1 = 0
  · change (if h : (radialFun g₁ w : ℂ) = 0 then (0 : ℂ) else _) =
      (if h : w.1 = 0 then (0 : ℂ) else _)
    have h0 : (radialFun g₁ w : ℂ) = 0 := by
      change (if h : w.1 = 0 then (0 : ℂ) else _) = 0; rw [dif_pos hw]
    rw [dif_pos h0, dif_pos hw]
  · have hne : (radialFun g₁ w : ℂ) ≠ 0 := by
      rw [← norm_ne_zero_iff, norm_radialFun]; exact norm_ne_zero_iff.mpr hw
    have hnorm : ‖(radialFun g₁ w : ℂ)‖ = ‖w.1‖ := norm_radialFun g₁ w
    have hdiv : mkUnitCircle hne = g₁ (mkUnitCircle hw) := by
      apply Subtype.ext
      change (radialFun g₁ w : ℂ) / (‖(radialFun g₁ w : ℂ)‖ : ℂ) = (g₁ (mkUnitCircle hw) : ℂ)
      rw [hnorm]
      have hval : (radialFun g₁ w : ℂ) = (‖w.1‖ : ℂ) * (g₁ (mkUnitCircle hw) : ℂ) := by
        change (if h : w.1 = 0 then (0 : ℂ) else _) = _; rw [dif_neg hw]
      rw [hval]
      have hnr : (‖w.1‖ : ℂ) ≠ 0 := by exact_mod_cast norm_ne_zero_iff.mpr hw
      field_simp [hnr]
    change (if h : (radialFun g₁ w : ℂ) = 0 then (0 : ℂ) else (‖(radialFun g₁ w : ℂ)‖ : ℂ) * (g₂ (mkUnitCircle h) : ℂ)) =
      (if h : w.1 = 0 then (0 : ℂ) else (‖w.1‖ : ℂ) * ((g₂ ∘ g₁) (mkUnitCircle h) : ℂ))
    rw [dif_neg hne, dif_neg hw, hnorm, hdiv]
    rfl

private lemma radialFun_id (w : D) : radialFun id w = w := by
  apply Subtype.ext
  change (if h : w.1 = 0 then (0 : ℂ) else (‖w.1‖ : ℂ) * (id (mkUnitCircle h) : ℂ)) = w.1
  split_ifs with hw
  · exact hw.symm
  · change (‖w.1‖ : ℂ) * (w.1 / (‖w.1‖ : ℂ)) = w.1
    have hnr : (‖w.1‖ : ℂ) ≠ 0 := by exact_mod_cast norm_ne_zero_iff.mpr hw
    field_simp [hnr]

private def radialExt (g : Circle ≃ₜ Circle) : D ≃ₜ D where
  toFun := radialFun g
  invFun := radialFun g.symm
  left_inv w := by
    rw [radialFun_comp]
    have h : (g.symm ∘ g : Circle → Circle) = id := funext g.symm_apply_apply
    rw [h, radialFun_id]
  right_inv w := by
    rw [radialFun_comp]
    have h : (g ∘ g.symm : Circle → Circle) = id := funext g.apply_symm_apply
    rw [h, radialFun_id]
  continuous_toFun := continuous_radialFun g.continuous
  continuous_invFun := continuous_radialFun g.symm.continuous

private lemma radialExt_z (g : Circle ≃ₜ Circle) (t : ℝ) :
    radialExt g (z t) = ⟨(g (Real.fourierChar t) : ℂ), (g (Real.fourierChar t)).2.le⟩ := by
  apply Subtype.ext
  have hne : (z t : ℂ) ≠ 0 := by
    rw [← norm_ne_zero_iff, z_norm]; norm_num
  change (if h : (z t : ℂ) = 0 then (0 : ℂ) else (‖(z t : ℂ)‖ : ℂ) * (g (mkUnitCircle h) : ℂ)) =
    (g (Real.fourierChar t) : ℂ)
  rw [dif_neg hne, z_norm, Complex.ofReal_one, one_mul]
  congr 1; congr 1
  apply Subtype.ext
  change (z t : ℂ) / (‖(z t : ℂ)‖ : ℂ) = (Real.fourierChar t : ℂ)
  rw [z_norm, Complex.ofReal_one, div_one]; rfl

private lemma lift_add_int {h : ℝ → ℝ} (hper : ∀ t, h (t + 1) = h t + 1) (t : ℝ) (k : ℤ) :
    h (t + k) = h t + k := by
  induction k with
  | zero => simp
  | succ n ih =>
    have h1 : t + ((n : ℤ) + 1 : ℤ) = (t + (n : ℤ)) + 1 := by push_cast; ring
    change h (t + ((n : ℤ) + 1 : ℤ)) = h t + ((n : ℤ) + 1 : ℤ)
    rw [h1, hper, ih]; push_cast; ring
  | pred n ih =>
    have h1 : h (t + (-(n : ℤ) - 1 : ℤ) + 1) = h (t + (-(n : ℤ) - 1 : ℤ)) + 1 := hper _
    have h2 : t + (-(n : ℤ) - 1 : ℤ) + 1 = t + (-(n : ℤ) : ℤ) := by push_cast; ring
    rw [h2] at h1
    change h (t + (-(n : ℤ) - 1 : ℤ)) = h t + (-(n : ℤ) - 1 : ℤ)
    have ih' : h (t + (-(n : ℤ) : ℤ)) = h t + (-(n : ℤ) : ℤ) := ih
    push_cast at h1 ih' ⊢
    linarith

private def circleMapOfLift (h : ℝ → ℝ) (u : Circle) : Circle :=
  Real.fourierChar (h (Complex.arg (u : ℂ) / (2 * Real.pi)))

private lemma circleMapOfLift_fourierChar {h : ℝ → ℝ} (hper : ∀ t, h (t + 1) = h t + 1) (t : ℝ) :
    circleMapOfLift h (Real.fourierChar t) = Real.fourierChar (h t) := by
  dsimp [circleMapOfLift]
  have harg := fourierChar_arg_div (Real.fourierChar t)
  obtain ⟨k, hk⟩ := (fourierChar_eq_iff _ _).mp harg
  rw [hk, lift_add_int hper t k]
  exact (fourierChar_eq_iff _ _).mpr ⟨k, rfl⟩

private lemma continuous_circleMapOfLift {h : ℝ → ℝ} (hcont : Continuous h)
    (hper : ∀ t, h (t + 1) = h t + 1) : Continuous (circleMapOfLift h) := by
  rw [continuous_iff_continuousAt]
  intro u₀
  let t₀ : ℝ := Complex.arg (u₀ : ℂ) / (2 * Real.pi)
  have ht₀ : Real.fourierChar t₀ = u₀ := fourierChar_arg_div u₀
  let τ : Circle → ℝ := fun u => t₀ + Complex.arg ((u * u₀⁻¹ : Circle) : ℂ) / (2 * Real.pi)
  have hτ_eq : ∀ u : Circle, Real.fourierChar (τ u) = u := by
    intro u
    change Real.fourierChar (t₀ + Complex.arg ((u * u₀⁻¹ : Circle) : ℂ) / (2 * Real.pi)) = u
    rw [AddChar.map_add_eq_mul, ht₀, fourierChar_arg_div (u * u₀⁻¹)]
    rw [mul_comm u u₀⁻¹, mul_inv_cancel_left]
  have hfun : circleMapOfLift h = fun u => Real.fourierChar (h (τ u)) := by
    funext u
    have h1 := circleMapOfLift_fourierChar hper (τ u)
    rw [hτ_eq u] at h1
    exact h1
  rw [hfun]
  have hτ_cont : ContinuousAt τ u₀ := by
    refine continuousAt_const.add (ContinuousAt.div_const ?_ _)
    let gmul : Circle → ℂ := fun u => ((u * u₀⁻¹ : Circle) : ℂ)
    have hmul : ContinuousAt gmul u₀ :=
      (continuous_subtype_val.comp (continuous_id.mul continuous_const)).continuousAt
    have hval : gmul u₀ = 1 := by simp [gmul]
    have hslit : gmul u₀ ∈ Complex.slitPlane := by
      rw [hval]; exact Complex.one_mem_slitPlane
    exact (Complex.continuousAt_arg hslit).comp hmul
  exact (Real.continuous_fourierChar.continuousAt.comp (hcont.continuousAt.comp hτ_cont))

private def pwl2 (a b : ℝ) (t : ℝ) : ℝ :=
  (⌊t⌋ : ℝ) +
    if Int.fract t ≤ a then (b / a) * Int.fract t
    else b + ((1 - b) / (1 - a)) * (Int.fract t - a)

private lemma pwl2_add_one (a b t : ℝ) : pwl2 a b (t + 1) = pwl2 a b t + 1 := by
  simp only [pwl2, Int.floor_add_one, Int.fract_add_one, Int.cast_add, Int.cast_one]
  ring

private lemma pwl2_eq_left {a b : ℝ} (ha1 : a < 1) {t : ℝ} (ht0 : 0 ≤ t) (hta : t ≤ a) :
    pwl2 a b t = (b / a) * t := by
  have ht1 : t < 1 := lt_of_le_of_lt hta ha1
  have hfl : ⌊t⌋ = 0 := Int.floor_eq_zero_iff.mpr ⟨ht0, ht1⟩
  have hfr : Int.fract t = t := by rw [Int.fract, hfl]; simp
  simp [pwl2, hfl, hfr, hta]

private lemma pwl2_eq_right {a b : ℝ} (ha0 : 0 < a) (ha1 : a < 1) {t : ℝ} (hta : a ≤ t) (ht1 : t ≤ 1) :
    pwl2 a b t = b + ((1 - b) / (1 - a)) * (t - a) := by
  rcases eq_or_lt_of_le ht1 with rfl | hlt
  · have h1 : pwl2 a b 1 = pwl2 a b (0 + 1) := by ring_nf
    rw [h1, pwl2_add_one, pwl2_eq_left ha1 le_rfl ha0.le]
    have hne : (1 - a : ℝ) ≠ 0 := by linarith
    field_simp [hne]; ring
  · have ht0 : 0 ≤ t := le_trans ha0.le hta
    have hfl : ⌊t⌋ = 0 := Int.floor_eq_zero_iff.mpr ⟨ht0, hlt⟩
    have hfr : Int.fract t = t := by rw [Int.fract, hfl]; simp
    simp only [pwl2, hfl, Int.cast_zero, zero_add, hfr]
    by_cases hle : t ≤ a
    · have hteq : t = a := le_antisymm hle hta
      rw [if_pos hle, hteq]
      field_simp [ha0.ne']; ring
    · rw [if_neg hle]

private lemma pwl2_comp_inv {a b : ℝ} (ha0 : 0 < a) (ha1 : a < 1) (hb0 : 0 < b) (hb1 : b < 1) (t : ℝ) :
    pwl2 b a (pwl2 a b t) = t := by
  have h0 : 0 ≤ Int.fract t := Int.fract_nonneg t
  have h1 : Int.fract t < 1 := Int.fract_lt_one t
  have hsplit : t = Int.fract t + (⌊t⌋ : ℤ) := by rw [Int.fract]; ring
  rw [hsplit, lift_add_int (pwl2_add_one a b), lift_add_int (pwl2_add_one b a)]
  congr 1
  by_cases hle : Int.fract t ≤ a
  · rw [pwl2_eq_left ha1 h0 hle]
    have hr0 : 0 ≤ (b / a) * Int.fract t := by positivity
    have hrb : (b / a) * Int.fract t ≤ b := by
      have := mul_le_mul_of_nonneg_left hle (div_nonneg hb0.le ha0.le)
      rwa [div_mul_cancel₀ _ ha0.ne'] at this
    rw [pwl2_eq_left hb1 hr0 hrb]
    field_simp [ha0.ne', hb0.ne']
  · have hlt : a < Int.fract t := lt_of_not_ge hle
    rw [pwl2_eq_right ha0 ha1 hlt.le h1.le]
    have hrb : b ≤ b + ((1 - b) / (1 - a)) * (Int.fract t - a) := by
      have : 0 ≤ ((1 - b) / (1 - a)) * (Int.fract t - a) := by
        apply mul_nonneg (div_nonneg (by linarith) (by linarith)) (by linarith)
      linarith
    have hr1 : b + ((1 - b) / (1 - a)) * (Int.fract t - a) ≤ 1 := by
      have h1a : 0 < 1 - a := by linarith
      have hsub : Int.fract t - a ≤ 1 - a := by linarith
      have := mul_le_mul_of_nonneg_left hsub (div_nonneg (by linarith : 0 ≤ 1 - b) h1a.le)
      rw [div_mul_cancel₀ _ h1a.ne'] at this
      linarith
    rw [pwl2_eq_right hb0 hb1 hrb hr1]
    have h1a : (1 - a : ℝ) ≠ 0 := by linarith
    have h1b : (1 - b : ℝ) ≠ 0 := by linarith
    field_simp [h1a, h1b]; ring

private lemma continuous_pwl2 {a b : ℝ} (ha0 : 0 < a) (ha1 : a < 1) : Continuous (pwl2 a b) := by
  rw [continuous_iff_continuousAt]
  intro t₀
  let k : ℤ := ⌊t₀⌋
  have h1 : ∀ t ∈ Icc (k : ℝ) ((k : ℝ) + a), pwl2 a b t = (k : ℝ) + (b / a) * (t - k) := by
    intro t ht
    have hrew : t = (t - k) + (k : ℤ) := by ring
    rw [hrew, lift_add_int (pwl2_add_one a b), pwl2_eq_left ha1 (by linarith [ht.1]) (by linarith [ht.2])]
    ring
  have h2 : ∀ t ∈ Icc ((k : ℝ) + a) ((k : ℝ) + 1),
      pwl2 a b t = (k : ℝ) + b + ((1 - b) / (1 - a)) * (t - k - a) := by
    intro t ht
    have hrew : t = (t - k) + (k : ℤ) := by ring
    rw [hrew, lift_add_int (pwl2_add_one a b),
      pwl2_eq_right ha0 ha1 (by linarith [ht.1]) (by linarith [ht.2])]
    ring
  have h0 : ∀ t ∈ Icc ((k : ℝ) - 1 + a) (k : ℝ),
      pwl2 a b t = ((k - 1 : ℤ) : ℝ) + b + ((1 - b) / (1 - a)) * (t - (k - 1 : ℤ) - a) := by
    intro t ht
    have hrew : t = (t - (k - 1 : ℤ)) + (k - 1 : ℤ) := by ring
    rw [hrew, lift_add_int (pwl2_add_one a b),
      pwl2_eq_right ha0 ha1 (by push_cast; linarith [ht.1]) (by push_cast; linarith [ht.2])]
    push_cast; ring
  have hc1 : ContinuousOn (pwl2 a b) (Icc (k : ℝ) ((k : ℝ) + a)) :=
    (by fun_prop : Continuous (fun t : ℝ => (k : ℝ) + (b / a) * (t - k))).continuousOn.congr h1
  have hc2 : ContinuousOn (pwl2 a b) (Icc ((k : ℝ) + a) ((k : ℝ) + 1)) :=
    (by fun_prop : Continuous (fun t : ℝ => (k : ℝ) + b + ((1 - b) / (1 - a)) * (t - k - a))).continuousOn.congr h2
  have hc0 : ContinuousOn (pwl2 a b) (Icc ((k : ℝ) - 1 + a) (k : ℝ)) :=
    (by fun_prop : Continuous (fun t : ℝ => ((k - 1 : ℤ) : ℝ) + b + ((1 - b) / (1 - a)) * (t - (k - 1 : ℤ) - a))).continuousOn.congr h0
  have h12 : ContinuousOn (pwl2 a b) (Icc (k : ℝ) ((k : ℝ) + 1)) := by
    have hunion : Icc (k : ℝ) ((k : ℝ) + 1) = Icc (k : ℝ) ((k : ℝ) + a) ∪ Icc ((k : ℝ) + a) ((k : ℝ) + 1) :=
      (Icc_union_Icc_eq_Icc (by linarith) (by linarith)).symm
    rw [hunion]
    exact hc1.union_of_isClosed hc2 isClosed_Icc isClosed_Icc
  have h01 : ContinuousOn (pwl2 a b) (Icc ((k : ℝ) - 1 + a) ((k : ℝ) + a)) := by
    have hunion : Icc ((k : ℝ) - 1 + a) ((k : ℝ) + a) =
        Icc ((k : ℝ) - 1 + a) (k : ℝ) ∪ Icc (k : ℝ) ((k : ℝ) + a) :=
      (Icc_union_Icc_eq_Icc (by linarith) (by linarith)).symm
    rw [hunion]
    exact hc0.union_of_isClosed hc1 isClosed_Icc isClosed_Icc
  by_cases hlt : t₀ < (k : ℝ) + a
  · exact h01.continuousAt (Icc_mem_nhds (by have := Int.floor_le t₀; linarith) hlt)
  · have hge : (k : ℝ) + a ≤ t₀ := le_of_not_gt hlt
    exact h12.continuousAt (Icc_mem_nhds (by linarith) (Int.lt_floor_add_one t₀))

private def circleHomeoPwl2 {a b : ℝ} (ha0 : 0 < a) (ha1 : a < 1) (hb0 : 0 < b) (hb1 : b < 1) :
    Circle ≃ₜ Circle where
  toFun := circleMapOfLift (pwl2 a b)
  invFun := circleMapOfLift (pwl2 b a)
  left_inv u := by
    have hu : Real.fourierChar (Complex.arg (u : ℂ) / (2 * Real.pi)) = u := fourierChar_arg_div u
    rw [← hu, circleMapOfLift_fourierChar (pwl2_add_one a b),
      circleMapOfLift_fourierChar (pwl2_add_one b a), pwl2_comp_inv ha0 ha1 hb0 hb1]
  right_inv u := by
    have hu : Real.fourierChar (Complex.arg (u : ℂ) / (2 * Real.pi)) = u := fourierChar_arg_div u
    rw [← hu, circleMapOfLift_fourierChar (pwl2_add_one b a),
      circleMapOfLift_fourierChar (pwl2_add_one a b), pwl2_comp_inv hb0 hb1 ha0 ha1]
  continuous_toFun := continuous_circleMapOfLift (continuous_pwl2 ha0 ha1) (pwl2_add_one a b)
  continuous_invFun := continuous_circleMapOfLift (continuous_pwl2 hb0 hb1) (pwl2_add_one b a)

private def diskHomeoPwl2 {a b : ℝ} (ha0 : 0 < a) (ha1 : a < 1) (hb0 : 0 < b) (hb1 : b < 1) : D ≃ₜ D :=
  radialExt (circleHomeoPwl2 ha0 ha1 hb0 hb1)

private lemma diskHomeoPwl2_z {a b : ℝ} (ha0 : 0 < a) (ha1 : a < 1) (hb0 : 0 < b) (hb1 : b < 1) (t : ℝ) :
    diskHomeoPwl2 ha0 ha1 hb0 hb1 (z t) = z (pwl2 a b t) := by
  dsimp [diskHomeoPwl2]
  rw [radialExt_z]
  apply Subtype.ext
  change (circleMapOfLift (pwl2 a b) (Real.fourierChar t) : ℂ) = (Real.fourierChar (pwl2 a b t) : ℂ)
  rw [circleMapOfLift_fourierChar (pwl2_add_one a b)]

/-! ### Half-disk homeomorphisms -/

private def Dpos : Set D := {w : D | 0 ≤ w.1.im}
private def Dneg : Set D := {w : D | w.1.im ≤ 0}

private lemma isClosed_Dpos : IsClosed Dpos :=
  isClosed_le continuous_const (Complex.continuous_im.comp continuous_subtype_val)

private lemma isClosed_Dneg : IsClosed Dneg :=
  isClosed_le (Complex.continuous_im.comp continuous_subtype_val) continuous_const

private lemma continuous_complex_mk {X : Type*} [TopologicalSpace X] {f g : X → ℝ}
    (hf : Continuous f) (hg : Continuous g) : Continuous (fun x => (⟨f x, g x⟩ : ℂ)) := by
  have heq : (fun x => (⟨f x, g x⟩ : ℂ)) = fun x => (f x : ℂ) + (g x : ℂ) * Complex.I := by
    funext x; apply Complex.ext <;> simp
  rw [heq]
  fun_prop

private def toHalfDiskFun (w : D) : Dpos :=
  let x := w.1.re
  let y := w.1.im
  let L := Real.sqrt (1 - x ^ 2)
  let w' : ℂ := ⟨x, (y + L) / 2⟩
  have h1 : x ^ 2 + y ^ 2 ≤ 1 := re_sq_add_im_sq_le_one w
  have hL_nonneg : 0 ≤ L := Real.sqrt_nonneg _
  have hL2 : L ^ 2 = 1 - x ^ 2 := Real.sq_sqrt (by nlinarith)
  have hy_abs : |y| ≤ L := by
    have : y ^ 2 ≤ L ^ 2 := by linarith
    nlinarith [sq_abs y, abs_nonneg y]
  have hy_lo : -L ≤ y := (abs_le.mp hy_abs).1
  have hy_hi : y ≤ L := (abs_le.mp hy_abs).2
  have hw'_mem : w' ∈ D := by
    rw [mem_closedBall_zero_iff]
    have hns : Complex.normSq w' ≤ 1 := by
      simp only [w', Complex.normSq_apply, ← sq]; nlinarith
    rw [Complex.normSq_eq_norm_sq] at hns
    nlinarith [norm_nonneg w']
  ⟨⟨w', hw'_mem⟩, by change 0 ≤ (y + L) / 2; linarith⟩

private def fromHalfDiskFun (u : Dpos) : D :=
  let x := u.1.1.re
  let y := u.1.1.im
  let L := Real.sqrt (1 - x ^ 2)
  let w : ℂ := ⟨x, 2 * y - L⟩
  have h1 : x ^ 2 + y ^ 2 ≤ 1 := re_sq_add_im_sq_le_one u.1
  have hy0 : 0 ≤ y := u.2
  have hL_nonneg : 0 ≤ L := Real.sqrt_nonneg _
  have hL2 : L ^ 2 = 1 - x ^ 2 := Real.sq_sqrt (by nlinarith)
  have hy_hi : y ≤ L := by nlinarith
  have hw_mem : w ∈ D := by
    rw [mem_closedBall_zero_iff]
    have hns : Complex.normSq w ≤ 1 := by
      simp only [w, Complex.normSq_apply, ← sq]; nlinarith
    rw [Complex.normSq_eq_norm_sq] at hns
    nlinarith [norm_nonneg w]
  ⟨w, hw_mem⟩

private def toHalfDisk : D ≃ₜ Dpos where
  toFun := toHalfDiskFun
  invFun := fromHalfDiskFun
  left_inv w := by
    apply Subtype.ext; apply Complex.ext
    · rfl
    · change 2 * ((w.1.im + Real.sqrt (1 - w.1.re ^ 2)) / 2) - Real.sqrt (1 - w.1.re ^ 2) = w.1.im; ring
  right_inv u := by
    apply Subtype.ext; apply Subtype.ext; apply Complex.ext
    · rfl
    · change ((2 * u.1.1.im - Real.sqrt (1 - u.1.1.re ^ 2)) + Real.sqrt (1 - u.1.1.re ^ 2)) / 2 = u.1.1.im; ring
  continuous_toFun := by
    refine Continuous.subtype_mk (Continuous.subtype_mk ?_ _) _
    exact continuous_complex_mk (Complex.continuous_re.comp continuous_subtype_val) (by fun_prop)
  continuous_invFun := by
    refine Continuous.subtype_mk ?_ _
    exact continuous_complex_mk
      (Complex.continuous_re.comp (continuous_subtype_val.comp continuous_subtype_val)) (by fun_prop)

private def toLowerHalfDiskFun (w : D) : Dneg :=
  let x := w.1.re
  let y := w.1.im
  let L := Real.sqrt (1 - x ^ 2)
  let w' : ℂ := ⟨x, (y - L) / 2⟩
  have h1 : x ^ 2 + y ^ 2 ≤ 1 := re_sq_add_im_sq_le_one w
  have hL_nonneg : 0 ≤ L := Real.sqrt_nonneg _
  have hL2 : L ^ 2 = 1 - x ^ 2 := Real.sq_sqrt (by nlinarith)
  have hy_abs : |y| ≤ L := by
    have : y ^ 2 ≤ L ^ 2 := by linarith
    nlinarith [sq_abs y, abs_nonneg y]
  have hy_lo : -L ≤ y := (abs_le.mp hy_abs).1
  have hy_hi : y ≤ L := (abs_le.mp hy_abs).2
  have hw'_mem : w' ∈ D := by
    rw [mem_closedBall_zero_iff]
    have hns : Complex.normSq w' ≤ 1 := by
      simp only [w', Complex.normSq_apply, ← sq]; nlinarith
    rw [Complex.normSq_eq_norm_sq] at hns
    nlinarith [norm_nonneg w']
  ⟨⟨w', hw'_mem⟩, by change (y - L) / 2 ≤ 0; linarith⟩

private def fromLowerHalfDiskFun (u : Dneg) : D :=
  let x := u.1.1.re
  let y := u.1.1.im
  let L := Real.sqrt (1 - x ^ 2)
  let w : ℂ := ⟨x, 2 * y + L⟩
  have h1 : x ^ 2 + y ^ 2 ≤ 1 := re_sq_add_im_sq_le_one u.1
  have hy0 : y ≤ 0 := u.2
  have hL_nonneg : 0 ≤ L := Real.sqrt_nonneg _
  have hL2 : L ^ 2 = 1 - x ^ 2 := Real.sq_sqrt (by nlinarith)
  have hy_lo : -L ≤ y := by nlinarith
  have hw_mem : w ∈ D := by
    rw [mem_closedBall_zero_iff]
    have hns : Complex.normSq w ≤ 1 := by
      simp only [w, Complex.normSq_apply, ← sq]; nlinarith
    rw [Complex.normSq_eq_norm_sq] at hns
    nlinarith [norm_nonneg w]
  ⟨w, hw_mem⟩

private def toLowerHalfDisk : D ≃ₜ Dneg where
  toFun := toLowerHalfDiskFun
  invFun := fromLowerHalfDiskFun
  left_inv w := by
    apply Subtype.ext; apply Complex.ext
    · rfl
    · change 2 * ((w.1.im - Real.sqrt (1 - w.1.re ^ 2)) / 2) + Real.sqrt (1 - w.1.re ^ 2) = w.1.im; ring
  right_inv u := by
    apply Subtype.ext; apply Subtype.ext; apply Complex.ext
    · rfl
    · change ((2 * u.1.1.im + Real.sqrt (1 - u.1.1.re ^ 2)) - Real.sqrt (1 - u.1.1.re ^ 2)) / 2 = u.1.1.im; ring
  continuous_toFun := by
    refine Continuous.subtype_mk (Continuous.subtype_mk ?_ _) _
    exact continuous_complex_mk (Complex.continuous_re.comp continuous_subtype_val) (by fun_prop)
  continuous_invFun := by
    refine Continuous.subtype_mk ?_ _
    exact continuous_complex_mk
      (Complex.continuous_re.comp (continuous_subtype_val.comp continuous_subtype_val)) (by fun_prop)

private lemma one_sub_cos_sq_eq (θ : ℝ) : 1 - Real.cos θ ^ 2 = Real.sin θ ^ 2 := by
  linarith [Real.sin_sq_add_cos_sq θ]

private lemma toHalfDisk_z_upper {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1 / 2) :
    (toHalfDisk (z t) : D) = z t := by
  have hsin : 0 ≤ Real.sin (2 * Real.pi * t) :=
    Real.sin_nonneg_of_nonneg_of_le_pi (by positivity) (by nlinarith [Real.pi_pos])
  have hL : Real.sqrt (1 - (z t : ℂ).re ^ 2) = (z t : ℂ).im := by
    rw [z_re, z_im, one_sub_cos_sq_eq, Real.sqrt_sq hsin]
  apply Subtype.ext; apply Complex.ext
  · rfl
  · change ((z t : ℂ).im + Real.sqrt (1 - (z t : ℂ).re ^ 2)) / 2 = (z t : ℂ).im
    rw [hL]; ring

private lemma toHalfDisk_z_lower {t : ℝ} (ht0 : 1 / 2 ≤ t) (ht1 : t ≤ 1) :
    ((toHalfDisk (z t) : D) : ℂ) = ⟨(z t : ℂ).re, 0⟩ := by
  have hsin : Real.sin (2 * Real.pi * t) ≤ 0 := by
    have h1 : Real.sin (2 * Real.pi * t) = -Real.sin (2 * Real.pi * t - Real.pi) := by
      rw [Real.sin_sub_pi, neg_neg]
    rw [h1]
    have h2 : 0 ≤ Real.sin (2 * Real.pi * t - Real.pi) :=
      Real.sin_nonneg_of_nonneg_of_le_pi (by nlinarith [Real.pi_pos]) (by nlinarith [Real.pi_pos])
    linarith
  have hL : Real.sqrt (1 - (z t : ℂ).re ^ 2) = -(z t : ℂ).im := by
    rw [z_re, z_im, one_sub_cos_sq_eq, ← neg_sq, Real.sqrt_sq (by linarith)]
  apply Complex.ext
  · rfl
  · change ((z t : ℂ).im + Real.sqrt (1 - (z t : ℂ).re ^ 2)) / 2 = 0
    rw [hL]; ring

private lemma toLowerHalfDisk_z_lower {t : ℝ} (ht0 : 1 / 2 ≤ t) (ht1 : t ≤ 1) :
    (toLowerHalfDisk (z t) : D) = z t := by
  have hsin : Real.sin (2 * Real.pi * t) ≤ 0 := by
    have h1 : Real.sin (2 * Real.pi * t) = -Real.sin (2 * Real.pi * t - Real.pi) := by
      rw [Real.sin_sub_pi, neg_neg]
    rw [h1]
    have h2 : 0 ≤ Real.sin (2 * Real.pi * t - Real.pi) :=
      Real.sin_nonneg_of_nonneg_of_le_pi (by nlinarith [Real.pi_pos]) (by nlinarith [Real.pi_pos])
    linarith
  have hL : Real.sqrt (1 - (z t : ℂ).re ^ 2) = -(z t : ℂ).im := by
    rw [z_re, z_im, one_sub_cos_sq_eq, ← neg_sq, Real.sqrt_sq (by linarith)]
  apply Subtype.ext; apply Complex.ext
  · rfl
  · change ((z t : ℂ).im - Real.sqrt (1 - (z t : ℂ).re ^ 2)) / 2 = (z t : ℂ).im
    rw [hL]; ring

private lemma toLowerHalfDisk_z_upper {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1 / 2) :
    ((toLowerHalfDisk (z t) : D) : ℂ) = ⟨(z t : ℂ).re, 0⟩ := by
  have hsin : 0 ≤ Real.sin (2 * Real.pi * t) :=
    Real.sin_nonneg_of_nonneg_of_le_pi (by positivity) (by nlinarith [Real.pi_pos])
  have hL : Real.sqrt (1 - (z t : ℂ).re ^ 2) = (z t : ℂ).im := by
    rw [z_re, z_im, one_sub_cos_sq_eq, Real.sqrt_sq hsin]
  apply Complex.ext
  · rfl
  · change ((z t : ℂ).im - Real.sqrt (1 - (z t : ℂ).re ^ 2)) / 2 = 0
    rw [hL]; ring

/-! ### Generalized oriented polygon families and merging -/

abbrev HalfEdge {m : ℕ} (k : Fin m → ℕ) := Σ a : Fin m, Fin (k a)

private lemma halfEdge_ext {m : ℕ} {k : Fin m → ℕ} {e₁ e₂ : HalfEdge k}
    (h1 : e₁.1 = e₂.1) (h2 : e₁.2.val = e₂.2.val) : e₁ = e₂ := by
  rcases e₁ with ⟨a₁, i₁⟩; rcases e₂ with ⟨a₂, i₂⟩
  dsimp at h1 h2; subst h1; congr 1; exact Fin.ext h2

private lemma halfEdge_snd_val_eq {m : ℕ} {k : Fin m → ℕ} {e₁ e₂ : HalfEdge k}
    (h : e₁ = e₂) : e₁.2.val = e₂.2.val := by
  subst h; rfl

def PolyRel {m : ℕ} (k : Fin m → ℕ) (glue : HalfEdge k → HalfEdge k)
    (u v : Fin m × D) : Prop :=
  ∃ (a : Fin m) (i : Fin (k a)) (t : Icc (0 : ℝ) 1),
    u = (a, z ((i.val + t.val) / (k a))) ∧
    v = ((glue ⟨a, i⟩).1, z (((glue ⟨a, i⟩).2.val + 1 - t.val) / (k (glue ⟨a, i⟩).1)))

def DualAdj {m : ℕ} (k : Fin m → ℕ) (glue : HalfEdge k → HalfEdge k)
    (x y : Fin m) : Prop :=
  ∃ i : Fin (k x), (glue ⟨x, i⟩).1 = y

private def quotHomeo {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {rX : X → X → Prop} {rY : Y → Y → Prop}
    (f : X → Quot rY) (g : Y → Quot rX)
    (hf : Continuous f) (hg : Continuous g)
    (hfr : ∀ u v, rX u v → f u = f v)
    (hgr : ∀ u v, rY u v → g u = g v)
    (hleft : ∀ x, Quot.lift g hgr (f x) = Quot.mk rX x)
    (hright : ∀ y, Quot.lift f hfr (g y) = Quot.mk rY y) :
    Quot rX ≃ₜ Quot rY where
  toFun := Quot.lift f hfr
  invFun := Quot.lift g hgr
  left_inv q := by induction q using Quot.ind with | _ x => exact hleft x
  right_inv q := by induction q using Quot.ind with | _ y => exact hright y
  continuous_toFun := continuous_quot_lift _ hf
  continuous_invFun := continuous_quot_lift _ hg

/-- Relabel polygons by a permutation σ : Fin m ≃ Fin m. -/
private lemma poly_relabel {m : ℕ} (k : Fin m → ℕ) (hk : ∀ a, 2 ≤ k a)
    (glue : HalfEdge k → HalfEdge k) (hinv : Function.Involutive glue) (hfix : ∀ e, glue e ≠ e)
    (hconn : ∀ a b, Relation.ReflTransGen (DualAdj k glue) a b)
    (σ : Fin m ≃ Fin m) :
    ∃ (k' : Fin m → ℕ) (glue' : HalfEdge k' → HalfEdge k'),
      (∀ a, k' a = k (σ.symm a)) ∧
      (∀ a, 2 ≤ k' a) ∧
      Function.Involutive glue' ∧ (∀ e, glue' e ≠ e) ∧
      (∀ a b, Relation.ReflTransGen (DualAdj k' glue') a b) ∧
      (∀ a (i : Fin (k a)), ∃ i' : Fin (k' (σ a)), (glue' ⟨σ a, i'⟩).1 = σ (glue ⟨a, i⟩).1) ∧
      Nonempty (Quot (PolyRel k glue) ≃ₜ Quot (PolyRel k' glue')) := by
  let k' : Fin m → ℕ := fun a => k (σ.symm a)
  let tr : HalfEdge k → HalfEdge k' := fun ⟨a, i⟩ =>
    ⟨σ a, ⟨i.val, by dsimp [k']; rw [σ.symm_apply_apply]; exact i.isLt⟩⟩
  let trInv : HalfEdge k' → HalfEdge k := fun ⟨a, i⟩ => ⟨σ.symm a, i⟩
  have htr_left : ∀ e, trInv (tr e) = e := fun ⟨a, i⟩ =>
    halfEdge_ext (σ.symm_apply_apply a) rfl
  have htr_right : ∀ e, tr (trInv e) = e := fun ⟨a, i⟩ =>
    halfEdge_ext (σ.apply_symm_apply a) rfl
  let glue' : HalfEdge k' → HalfEdge k' := fun e => tr (glue (trInv e))
  have hinv' : Function.Involutive glue' := by
    intro e; dsimp [glue']; rw [htr_left, hinv, htr_right]
  have hfix' : ∀ e, glue' e ≠ e := by
    intro e he; apply hfix (trInv e)
    have := congrArg trInv he
    simpa [glue', htr_left] using this
  have hconn' : ∀ a b, Relation.ReflTransGen (DualAdj k' glue') a b := by
    intro a b
    have h := hconn (σ.symm a) (σ.symm b)
    suffices ∀ x y, Relation.ReflTransGen (DualAdj k glue) x y →
        Relation.ReflTransGen (DualAdj k' glue') (σ x) (σ y) by
      simpa [σ.apply_symm_apply] using this (σ.symm a) (σ.symm b) h
    intro x y hxy
    induction hxy with
    | refl => exact Relation.ReflTransGen.refl
    | tail _ hstep ih =>
      rcases hstep with ⟨i, hi⟩
      refine ih.tail ⟨(tr ⟨_, i⟩).2, ?_⟩
      have htr1 : trInv (tr ⟨_, i⟩) = ⟨_, i⟩ := htr_left ⟨_, i⟩
      change (tr (glue (trInv (tr ⟨_, i⟩)))).1 = σ _
      rw [htr1]
      change σ (glue ⟨_, i⟩).1 = σ _
      rw [hi]
  have hhom : Nonempty (Quot (PolyRel k glue) ≃ₜ Quot (PolyRel k' glue')) := by
    refine ⟨quotHomeo
      (fun p : Fin m × D => Quot.mk (PolyRel k' glue') (σ p.1, p.2))
      (fun p : Fin m × D => Quot.mk (PolyRel k glue) (σ.symm p.1, p.2))
      (continuous_quot_mk.comp ((continuous_of_discreteTopology.comp continuous_fst).prodMk continuous_snd))
      (continuous_quot_mk.comp ((continuous_of_discreteTopology.comp continuous_fst).prodMk continuous_snd))
      ?_ ?_ ?_ ?_⟩
    · rintro u v ⟨a, i, t, rfl, rfl⟩
      apply Quot.sound
      refine ⟨σ a, (tr ⟨a, i⟩).2, t, ?_, ?_⟩
      · simp only [Prod.mk.injEq, true_and]
        have h1 : k' (σ a) = k a := by dsimp [k']; rw [σ.symm_apply_apply]
        have h2 : (tr ⟨a, i⟩).2.val = i.val := rfl
        rw [h2, h1]
      · simp only [Prod.mk.injEq]
        have htr1 : trInv (tr ⟨a, i⟩) = ⟨a, i⟩ := htr_left ⟨a, i⟩
        have htr_eq : glue' (tr ⟨a, i⟩) = tr (glue ⟨a, i⟩) := by
          change tr (glue (trInv (tr ⟨a, i⟩))) = tr (glue ⟨a, i⟩)
          rw [htr1]
        have h1 : (glue' ⟨σ a, (tr ⟨a, i⟩).2⟩).1 = σ (glue ⟨a, i⟩).1 := by
          change (glue' (tr ⟨a, i⟩)).1 = _; rw [htr_eq]
        have h2 : (glue' ⟨σ a, (tr ⟨a, i⟩).2⟩).2.val = (glue ⟨a, i⟩).2.val := by
          change (glue' (tr ⟨a, i⟩)).2.val = _; rw [htr_eq]
        have h3 : k' (glue' ⟨σ a, (tr ⟨a, i⟩).2⟩).1 = k (glue ⟨a, i⟩).1 := by
          rw [h1]; dsimp [k']; rw [σ.symm_apply_apply]
        exact ⟨h1.symm, by rw [h2, h3]⟩
    · rintro u v ⟨a, i, t, rfl, rfl⟩
      apply Quot.sound
      refine ⟨σ.symm a, i, t, rfl, ?_⟩
      simp only [Prod.mk.injEq]
      have h1 : (glue ⟨σ.symm a, i⟩).1 = σ.symm (glue' ⟨a, i⟩).1 := by
        dsimp [glue', tr, trInv]; exact (σ.symm_apply_apply _).symm
      have h2 : (glue ⟨σ.symm a, i⟩).2.val = (glue' ⟨a, i⟩).2.val := rfl
      have h3 : k (glue ⟨σ.symm a, i⟩).1 = k' (glue' ⟨a, i⟩).1 := by
        rw [h1]
      exact ⟨h1.symm, by rw [h2, h3]⟩
    · intro p; simp [σ.symm_apply_apply]
    · intro p; simp [σ.apply_symm_apply]
  refine ⟨k', glue', fun _ => rfl, fun a => hk (σ.symm a), hinv', hfix', hconn', ?_, hhom⟩
  intro a i
  refine ⟨(tr ⟨a, i⟩).2, ?_⟩
  have htr1 : trInv (tr ⟨a, i⟩) = ⟨a, i⟩ := htr_left ⟨a, i⟩
  change (tr (glue (trInv (tr ⟨a, i⟩)))).1 = σ (glue ⟨a, i⟩).1
  rw [htr1]

/-- Rotate edge indices of one polygon a₀ by r steps so edge r becomes edge 0. -/
private lemma poly_rotate_one {m : ℕ} (k : Fin m → ℕ) (hk : ∀ a, 2 ≤ k a)
    (glue : HalfEdge k → HalfEdge k) (hinv : Function.Involutive glue) (hfix : ∀ e, glue e ≠ e)
    (hconn : ∀ a b, Relation.ReflTransGen (DualAdj k glue) a b)
    (a₀ : Fin m) (r : Fin (k a₀)) :
    ∃ (glue' : HalfEdge k → HalfEdge k),
      Function.Involutive glue' ∧ (∀ e, glue' e ≠ e) ∧
      (∀ a b, Relation.ReflTransGen (DualAdj k glue') a b) ∧
      (glue' ⟨a₀, ⟨0, by have := hk a₀; omega⟩⟩ =
        let e := glue ⟨a₀, r⟩
        ⟨e.1, if h : e.1 = a₀ then
          ⟨(e.2.val + (k e.1 - r.val)) % k e.1, Nat.mod_lt _ (by have := hk e.1; omega)⟩
        else e.2⟩) ∧
      Nonempty (Quot (PolyRel k glue) ≃ₜ Quot (PolyRel k glue')) := by
  have hkpos : ∀ a, 0 < k a := fun a => by have := hk a; omega
  let fwdIdx (a : Fin m) (i : Fin (k a)) : Fin (k a) :=
    if h : a = a₀ then
      ⟨(i.val + (k a - r.val)) % k a, Nat.mod_lt _ (hkpos a)⟩
    else i
  let bwdIdx (a : Fin m) (i : Fin (k a)) : Fin (k a) :=
    if h : a = a₀ then
      ⟨(i.val + r.val) % k a, Nat.mod_lt _ (hkpos a)⟩
    else i
  have hfb : ∀ a i, fwdIdx a (bwdIdx a i) = i := by
    intro a i
    dsimp [fwdIdx, bwdIdx]
    split_ifs with h
    · subst h; apply Fin.ext; dsimp
      have hr : r.val < k a := r.isLt
      have hi : i.val < k a := i.isLt
      have hmod : ((i.val + r.val) % k a + (k a - r.val)) % k a =
          (i.val + r.val + (k a - r.val)) % k a := by
        rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
      rw [hmod, show i.val + r.val + (k a - r.val) = i.val + k a by omega,
        Nat.add_mod_right, Nat.mod_eq_of_lt hi]
    · rfl
  have hbf : ∀ a i, bwdIdx a (fwdIdx a i) = i := by
    intro a i
    dsimp [fwdIdx, bwdIdx]
    split_ifs with h
    · subst h; apply Fin.ext; dsimp
      have hr : r.val < k a := r.isLt
      have hi : i.val < k a := i.isLt
      have hmod : ((i.val + (k a - r.val)) % k a + r.val) % k a =
          (i.val + (k a - r.val) + r.val) % k a := by
        rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
      rw [hmod, show i.val + (k a - r.val) + r.val = i.val + k a by omega,
        Nat.add_mod_right, Nat.mod_eq_of_lt hi]
    · rfl
  let fwdE : HalfEdge k → HalfEdge k := fun ⟨a, i⟩ => ⟨a, fwdIdx a i⟩
  let bwdE : HalfEdge k → HalfEdge k := fun ⟨a, i⟩ => ⟨a, bwdIdx a i⟩
  have he_fb : ∀ e, fwdE (bwdE e) = e := fun ⟨a, i⟩ => halfEdge_ext rfl (congrArg Fin.val (hfb a i))
  have he_bf : ∀ e, bwdE (fwdE e) = e := fun ⟨a, i⟩ => halfEdge_ext rfl (congrArg Fin.val (hbf a i))
  let glue' : HalfEdge k → HalfEdge k := fun e => fwdE (glue (bwdE e))
  have hinv' : Function.Involutive glue' := by
    intro e; dsimp [glue']; rw [he_bf, hinv, he_fb]
  have hfix' : ∀ e, glue' e ≠ e := by
    intro e he; apply hfix (bwdE e)
    have := congrArg bwdE he
    simpa [glue', he_bf] using this
  have hconn' : ∀ a b, Relation.ReflTransGen (DualAdj k glue') a b := by
    intro a b
    induction hconn a b with
    | refl => exact Relation.ReflTransGen.refl
    | tail _ hstep ih =>
      rcases hstep with ⟨i, hi⟩
      refine ih.tail ⟨fwdIdx _ i, ?_⟩
      have he : bwdE (fwdE ⟨_, i⟩) = ⟨_, i⟩ := he_bf ⟨_, i⟩
      change (glue (bwdE (fwdE ⟨_, i⟩))).1 = _
      rw [he]; exact hi
  let rotDisk (a : Fin m) : D ≃ₜ D :=
    if a = a₀ then diskHomeoRot (-(r.val : ℝ) / (k a₀ : ℝ)) else Homeomorph.refl D
  have hrot_z : ∀ (a : Fin m) (i : Fin (k a)) (s : ℝ),
      rotDisk a (z ((i.val + s) / (k a))) = z (((fwdIdx a i).val + s) / (k a)) := by
    intro a i s
    dsimp [rotDisk, fwdIdx]
    split_ifs with h
    · subst h
      rw [diskHomeoRot_z, z_eq_iff]
      have hN : (k a : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (hkpos a).ne'
      set q : ℕ := (i.val + (k a - r.val)) / k a
      have hdiv : k a * q + (i.val + (k a - r.val)) % k a = i.val + (k a - r.val) :=
        Nat.div_add_mod _ _
      refine ⟨(q : ℤ) - 1, ?_⟩
      have hdivR : (k a : ℝ) * (q : ℝ) +
          (((i.val + (k a - r.val)) % k a : ℕ) : ℝ) = (i.val : ℝ) + ((k a : ℝ) - (r.val : ℝ)) := by
        have h1 : ((k a * q + (i.val + (k a - r.val)) % k a : ℕ) : ℝ) =
            ((i.val + (k a - r.val) : ℕ) : ℝ) := by exact_mod_cast hdiv
        rw [Nat.cast_add, Nat.cast_mul, Nat.cast_add, Nat.cast_sub r.isLt.le] at h1
        exact h1
      push_cast
      field_simp [hN]
      linarith
    · rfl
  have hrot_inv_z : ∀ (a : Fin m) (i : Fin (k a)) (s : ℝ),
      (rotDisk a).symm (z ((i.val + s) / (k a))) = z (((bwdIdx a i).val + s) / (k a)) := by
    intro a i s
    have h := hrot_z a (bwdIdx a i) s
    rw [hfb a i] at h
    exact (rotDisk a).symm_apply_eq.mpr h.symm
  have hhom : Nonempty (Quot (PolyRel k glue) ≃ₜ Quot (PolyRel k glue')) := by
    refine ⟨quotHomeo
      (fun p : Fin m × D => Quot.mk (PolyRel k glue') (p.1, rotDisk p.1 p.2))
      (fun p : Fin m × D => Quot.mk (PolyRel k glue) (p.1, (rotDisk p.1).symm p.2))
      (continuous_quot_mk.comp (continuous_fst.prodMk
        (continuous_prod_of_discrete_left.mpr fun a => (rotDisk a).continuous)))
      (continuous_quot_mk.comp (continuous_fst.prodMk
        (continuous_prod_of_discrete_left.mpr fun a => (rotDisk a).symm.continuous)))
      ?_ ?_ ?_ ?_⟩
    · rintro u v ⟨a, i, t, rfl, rfl⟩
      apply Quot.sound
      refine ⟨a, fwdIdx a i, t, ?_, ?_⟩
      · simp only [Prod.mk.injEq, true_and]; exact hrot_z a i t.val
      · simp only [Prod.mk.injEq]
        have hbf1 : bwdE (fwdE ⟨a, i⟩) = ⟨a, i⟩ := he_bf ⟨a, i⟩
        have heq : glue' ⟨a, fwdIdx a i⟩ = fwdE (glue ⟨a, i⟩) := by
          change fwdE (glue (bwdE (fwdE ⟨a, i⟩))) = _; rw [hbf1]
        rw [heq]
        refine ⟨rfl, ?_⟩
        have h := hrot_z (glue ⟨a, i⟩).1 (glue ⟨a, i⟩).2 (1 - t.val)
        simpa [add_sub_assoc] using h
    · rintro u v ⟨a, i, t, rfl, rfl⟩
      apply Quot.sound
      refine ⟨a, bwdIdx a i, t, ?_, ?_⟩
      · simp only [Prod.mk.injEq, true_and]; exact hrot_inv_z a i t.val
      · simp only [Prod.mk.injEq]
        have h1 : (glue' ⟨a, i⟩).1 = (glue ⟨a, bwdIdx a i⟩).1 := rfl
        have h2 : (bwdIdx (glue' ⟨a, i⟩).1 (glue' ⟨a, i⟩).2).val = (glue ⟨a, bwdIdx a i⟩).2.val :=
          halfEdge_snd_val_eq (he_bf (glue (bwdE ⟨a, i⟩)))
        refine ⟨h1, ?_⟩
        have h := hrot_inv_z (glue' ⟨a, i⟩).1 (glue' ⟨a, i⟩).2 (1 - t.val)
        have harg : (((glue' ⟨a, i⟩).2.val : ℝ) + 1 - t.val) / (k (glue' ⟨a, i⟩).1 : ℝ) =
            (((glue' ⟨a, i⟩).2.val : ℝ) + (1 - t.val)) / (k (glue' ⟨a, i⟩).1 : ℝ) := by ring
        rw [harg, h, h2]
        congr 1; ring
    · intro p; simp
    · intro p; simp
  refine ⟨glue', hinv', hfix', hconn', ?_, hhom⟩
  have hb : bwdE ⟨a₀, ⟨0, by have := hk a₀; omega⟩⟩ = ⟨a₀, r⟩ := by
    refine halfEdge_ext rfl ?_
    dsimp [bwdE, bwdIdx]
    rw [if_pos rfl]; dsimp; rw [zero_add, Nat.mod_eq_of_lt r.isLt]
  change fwdE (glue (bwdE ⟨a₀, ⟨0, by have := hk a₀; omega⟩⟩)) = _
  rw [hb]

/-- Merge polygons 0 and 1 in Fin (m + 2) along shared edge ⟨0, 0⟩ ↔ ⟨1, 0⟩. -/
private lemma poly_merge_01 {m : ℕ} (k : Fin (m + 2) → ℕ) (hk : ∀ a, 2 ≤ k a)
    (glue : HalfEdge k → HalfEdge k) (hinv : Function.Involutive glue) (hfix : ∀ e, glue e ≠ e)
    (hconn : ∀ a b, Relation.ReflTransGen (DualAdj k glue) a b)
    (h01 : glue ⟨0, ⟨0, by have := hk 0; omega⟩⟩ = ⟨1, ⟨0, by have := hk 1; omega⟩⟩) :
    ∃ (k' : Fin (m + 1) → ℕ) (glue' : HalfEdge k' → HalfEdge k'),
      (∀ a, 2 ≤ k' a) ∧ Function.Involutive glue' ∧ (∀ e, glue' e ≠ e) ∧
      (∀ a b, Relation.ReflTransGen (DualAdj k' glue') a b) ∧
      Nonempty (Quot (PolyRel k glue) ≃ₜ Quot (PolyRel k' glue')) := by
  have hk0 : 2 ≤ k 0 := hk 0
  have hk1 : 2 ≤ k 1 := hk 1
  let N0 : ℕ := k 0
  let N1 : ℕ := k 1
  let M0 : ℕ := N0 - 1
  let M1 : ℕ := N1 - 1
  let N' : ℕ := M0 + M1
  have hM0 : 1 ≤ M0 := by omega
  have hM1 : 1 ≤ M1 := by omega
  have hN' : 2 ≤ N' := by omega
  let e0 : HalfEdge k := ⟨0, ⟨0, by omega⟩⟩
  let e1 : HalfEdge k := ⟨1, ⟨0, by omega⟩⟩
  have h01' : glue e0 = e1 := h01
  have h10 : glue e1 = e0 := by rw [← h01', hinv]
  let k' : Fin (m + 1) → ℕ := fun a =>
    if a.val = 0 then N' else k ⟨a.val + 1, by omega⟩
  have hk'0 : k' 0 = N' := by simp [k']
  have hk' : ∀ a, 2 ≤ k' a := by
    intro a; dsimp [k']; split_ifs with h
    · exact hN'
    · exact hk ⟨a.val + 1, by omega⟩
  let bwdE : HalfEdge k' → HalfEdge k := fun ⟨a, j⟩ =>
    if ha : a.val = 0 then
      if hj : j.val < M0 then
        ⟨0, ⟨j.val + 1, by omega⟩⟩
      else
        ⟨1, ⟨j.val - M0 + 1, by
          have hjlt : j.val < N' := by
            have := j.isLt; simp only [k', ha, ↓reduceIte] at this; exact this
          omega⟩⟩
    else
      ⟨⟨a.val + 1, by omega⟩, ⟨j.val, by
        have := j.isLt; simp only [k', ha, ↓reduceIte] at this; exact this⟩⟩
  have hbwd_ne0 : ∀ e', bwdE e' ≠ e0 := by
    rintro ⟨a, j⟩ h
    dsimp [bwdE] at h
    by_cases ha : a.val = 0
    · rw [dif_pos ha] at h
      by_cases hj : j.val < M0
      · rw [dif_pos hj] at h; have := halfEdge_snd_val_eq h; simp [e0] at this
      · rw [dif_neg hj] at h; have := congrArg Sigma.fst h; simp [e0] at this
    · rw [dif_neg ha] at h
      have := congrArg (fun e : HalfEdge k => e.1.val) h; dsimp [e0] at this; omega
  have hbwd_ne1 : ∀ e', bwdE e' ≠ e1 := by
    rintro ⟨a, j⟩ h
    dsimp [bwdE] at h
    by_cases ha : a.val = 0
    · rw [dif_pos ha] at h
      by_cases hj : j.val < M0
      · rw [dif_pos hj] at h; have := congrArg Sigma.fst h; simp [e1] at this
      · rw [dif_neg hj] at h; have := halfEdge_snd_val_eq h; simp [e1] at this
    · rw [dif_neg ha] at h
      have hval := congrArg (fun e : HalfEdge k => e.1.val) h
      have h1v : e1.1.val = 1 := by simp [e1]
      rw [h1v] at hval; dsimp at hval; omega
  let fwdE (e : HalfEdge k) (h0 : e ≠ e0) (h1 : e ≠ e1) : HalfEdge k' :=
    if ha0 : e.1.val = 0 then
      ⟨0, ⟨e.2.val - 1, by
        have hfa : e.1 = 0 := Fin.ext ha0
        have hi : e.2.val < N0 := lt_of_lt_of_eq e.2.isLt (congrArg k hfa)
        have hne : e.2.val ≠ 0 := fun hz => h0 (halfEdge_ext hfa hz)
        simp only [k', Fin.val_zero, ↓reduceIte]; omega⟩⟩
    else if ha1 : e.1.val = 1 then
      ⟨0, ⟨M0 + (e.2.val - 1), by
        have hfa : e.1 = 1 := Fin.ext ha1
        have hi : e.2.val < N1 := lt_of_lt_of_eq e.2.isLt (congrArg k hfa)
        have hne : e.2.val ≠ 0 := fun hz => h1 (halfEdge_ext hfa hz)
        simp only [k', Fin.val_zero, ↓reduceIte]; omega⟩⟩
    else
      ⟨⟨e.1.val - 1, by omega⟩, ⟨e.2.val, by
        have hne0 : e.1.val - 1 ≠ 0 := by omega
        simp only [k', hne0, ↓reduceIte]
        have hfa : (⟨e.1.val - 1 + 1, by omega⟩ : Fin (m + 2)) = e.1 := Fin.ext (by dsimp; omega)
        exact lt_of_lt_of_eq e.2.isLt (congrArg k hfa).symm⟩⟩
  have hfwd_congr : ∀ {e e' : HalfEdge k} (he : e = e') h0 h1 h0' h1',
      fwdE e h0 h1 = fwdE e' h0' h1' := by
    rintro e _ rfl _ _ _ _; rfl
  have hfb : ∀ e', fwdE (bwdE e') (hbwd_ne0 e') (hbwd_ne1 e') = e' := by
    rintro ⟨a, j⟩
    by_cases ha : a.val = 0
    · by_cases hj : j.val < M0
      · have hb : bwdE ⟨a, j⟩ = ⟨0, ⟨j.val + 1, by omega⟩⟩ := by
          dsimp [bwdE]; rw [dif_pos ha, dif_pos hj]
        have h0' : (⟨0, ⟨j.val + 1, by omega⟩⟩ : HalfEdge k) ≠ e0 := hb ▸ hbwd_ne0 ⟨a, j⟩
        have h1' : (⟨0, ⟨j.val + 1, by omega⟩⟩ : HalfEdge k) ≠ e1 := hb ▸ hbwd_ne1 ⟨a, j⟩
        rw [hfwd_congr hb (hbwd_ne0 ⟨a, j⟩) (hbwd_ne1 ⟨a, j⟩) h0' h1']
        dsimp [fwdE]
        exact halfEdge_ext (Fin.ext ha.symm) rfl
      · have hjlt : j.val < N' := by
          have := j.isLt; simp only [k', ha, ↓reduceIte] at this; exact this
        have hb : bwdE ⟨a, j⟩ = ⟨1, ⟨j.val - M0 + 1, by omega⟩⟩ := by
          dsimp [bwdE]; rw [dif_pos ha, dif_neg hj]
        have h0' : (⟨1, ⟨j.val - M0 + 1, by omega⟩⟩ : HalfEdge k) ≠ e0 := hb ▸ hbwd_ne0 ⟨a, j⟩
        have h1' : (⟨1, ⟨j.val - M0 + 1, by omega⟩⟩ : HalfEdge k) ≠ e1 := hb ▸ hbwd_ne1 ⟨a, j⟩
        rw [hfwd_congr hb (hbwd_ne0 ⟨a, j⟩) (hbwd_ne1 ⟨a, j⟩) h0' h1']
        dsimp [fwdE]
        exact halfEdge_ext (Fin.ext ha.symm) (by dsimp; omega)
    · have hjlt : j.val < k ⟨a.val + 1, by omega⟩ := by
        have := j.isLt; simp only [k', ha, ↓reduceIte] at this; exact this
      have hb : bwdE ⟨a, j⟩ = ⟨⟨a.val + 1, by omega⟩, ⟨j.val, hjlt⟩⟩ := by
        dsimp [bwdE]; rw [dif_neg ha]
      have h0' : (⟨⟨a.val + 1, by omega⟩, ⟨j.val, hjlt⟩⟩ : HalfEdge k) ≠ e0 := hb ▸ hbwd_ne0 ⟨a, j⟩
      have h1' : (⟨⟨a.val + 1, by omega⟩, ⟨j.val, hjlt⟩⟩ : HalfEdge k) ≠ e1 := hb ▸ hbwd_ne1 ⟨a, j⟩
      rw [hfwd_congr hb (hbwd_ne0 ⟨a, j⟩) (hbwd_ne1 ⟨a, j⟩) h0' h1']
      dsimp [fwdE]
      rw [dif_neg (by omega)]
  have hbf : ∀ e (h0 : e ≠ e0) (h1 : e ≠ e1), bwdE (fwdE e h0 h1) = e := by
    rintro ⟨a, i⟩ h0 h1
    by_cases ha0 : a.val = 0
    · have hfa : a = 0 := Fin.ext ha0
      have hne : i.val ≠ 0 := fun hz => h0 (halfEdge_ext hfa hz)
      have hi : i.val < N0 := lt_of_lt_of_eq i.isLt (congrArg k hfa)
      have hlt : i.val - 1 < M0 := by omega
      have hf : fwdE ⟨a, i⟩ h0 h1 = ⟨0, ⟨i.val - 1, by simp only [k', Fin.val_zero, ↓reduceIte]; omega⟩⟩ := by
        dsimp [fwdE]; rw [dif_pos ha0]
      rw [hf]; dsimp [bwdE]; rw [dif_pos hlt]
      exact halfEdge_ext hfa.symm (by dsimp; omega)
    · by_cases ha1 : a.val = 1
      · have hfa : a = 1 := Fin.ext ha1
        have hne : i.val ≠ 0 := fun hz => h1 (halfEdge_ext hfa hz)
        have hi : i.val < N1 := lt_of_lt_of_eq i.isLt (congrArg k hfa)
        have hnotlt : ¬(M0 + (i.val - 1) < M0) := by omega
        have hf : fwdE ⟨a, i⟩ h0 h1 = ⟨0, ⟨M0 + (i.val - 1), by simp only [k', Fin.val_zero, ↓reduceIte]; omega⟩⟩ := by
          dsimp [fwdE]; rw [dif_neg ha0, dif_pos ha1]
        rw [hf]; dsimp [bwdE]; rw [dif_neg hnotlt]
        exact halfEdge_ext hfa.symm (by dsimp; omega)
      · have hne0 : a.val - 1 ≠ 0 := by omega
        have hfa : (⟨a.val - 1 + 1, by omega⟩ : Fin (m + 2)) = a := Fin.ext (by dsimp; omega)
        have hilt : i.val < k' ⟨a.val - 1, by omega⟩ := by
          simp only [k', hne0, ↓reduceIte]; exact lt_of_lt_of_eq i.isLt (congrArg k hfa).symm
        have hf : fwdE ⟨a, i⟩ h0 h1 = ⟨⟨a.val - 1, by omega⟩, ⟨i.val, hilt⟩⟩ := by
          dsimp [fwdE]; rw [dif_neg ha0, dif_neg ha1]
        rw [hf]; dsimp [bwdE]; rw [dif_neg hne0]
        exact halfEdge_ext (Fin.ext (by dsimp; omega)) rfl
  have hgb_ne0 : ∀ e', glue (bwdE e') ≠ e0 := by
    intro e' h
    have := congrArg glue h; rw [hinv, h01'] at this
    exact hbwd_ne1 e' this
  have hgb_ne1 : ∀ e', glue (bwdE e') ≠ e1 := by
    intro e' h
    have := congrArg glue h; rw [hinv, h10] at this
    exact hbwd_ne0 e' this
  let glue' : HalfEdge k' → HalfEdge k' := fun e' =>
    fwdE (glue (bwdE e')) (hgb_ne0 e') (hgb_ne1 e')
  have hinv' : Function.Involutive glue' := by
    intro e'
    have h1 : glue (bwdE (glue' e')) = bwdE e' := by
      dsimp [glue']; rw [hbf (glue (bwdE e')) (hgb_ne0 e') (hgb_ne1 e'), hinv]
    change fwdE (glue (bwdE (glue' e'))) (hgb_ne0 (glue' e')) (hgb_ne1 (glue' e')) = e'
    exact (hfwd_congr h1 (hgb_ne0 (glue' e')) (hgb_ne1 (glue' e')) (hbwd_ne0 e') (hbwd_ne1 e')).trans (hfb e')
  have hfix' : ∀ e', glue' e' ≠ e' := by
    intro e' h
    have := congrArg bwdE h
    dsimp [glue'] at this; rw [hbf (glue (bwdE e')) (hgb_ne0 e') (hgb_ne1 e')] at this
    exact hfix (bwdE e') this
  -- Dual graph connectedness
  let proj : Fin (m + 2) → Fin (m + 1) := fun a =>
    if a.val ≤ 1 then 0 else ⟨a.val - 1, by omega⟩
  have hproj_fwd : ∀ (e : HalfEdge k) (h0 : e ≠ e0) (h1 : e ≠ e1),
      (fwdE e h0 h1).1 = proj e.1 := by
    rintro ⟨a, i⟩ h0 h1
    dsimp [fwdE, proj]
    split_ifs <;> first | rfl | (apply Fin.ext; dsimp; omega)
  have hconn' : ∀ a b, Relation.ReflTransGen (DualAdj k' glue') a b := by
    have hstep : ∀ x y, Relation.ReflTransGen (DualAdj k glue) x y →
        Relation.ReflTransGen (DualAdj k' glue') (proj x) (proj y) := by
      intro x y hxy
      induction hxy with
      | refl => exact Relation.ReflTransGen.refl
      | @tail b c _ hadj ih =>
        rcases hadj with ⟨i, hi⟩
        by_cases h0 : (⟨b, i⟩ : HalfEdge k) = e0
        · have hx : b = 0 := congrArg Sigma.fst h0
          have hy : c = 1 := by rw [← hi, h0, h01']
          have hpeq : proj b = proj c := by rw [hx, hy]; simp [proj]
          rw [← hpeq]; exact ih
        · by_cases h1 : (⟨b, i⟩ : HalfEdge k) = e1
          · have hx : b = 1 := congrArg Sigma.fst h1
            have hy : c = 0 := by rw [← hi, h1, h10]
            have hpeq : proj b = proj c := by rw [hx, hy]; simp [proj]
            rw [← hpeq]; exact ih
          · let e' := fwdE ⟨b, i⟩ h0 h1
            have h1' : e'.1 = proj b := hproj_fwd ⟨b, i⟩ h0 h1
            have hg0 : glue ⟨b, i⟩ ≠ e0 := fun h => h1 (by rw [← hinv ⟨b, i⟩, h, h01'])
            have hg1 : glue ⟨b, i⟩ ≠ e1 := fun h => h0 (by rw [← hinv ⟨b, i⟩, h, h10])
            have hge' : glue' e' = fwdE (glue ⟨b, i⟩) hg0 hg1 :=
              hfwd_congr (congrArg glue (hbf ⟨b, i⟩ h0 h1)) (hgb_ne0 e') (hgb_ne1 e') hg0 hg1
            have h2' : (glue' e').1 = proj c := by
              rw [hge', hproj_fwd _ hg0 hg1, hi]
            refine ih.tail ⟨⟨e'.2.val, lt_of_lt_of_eq e'.2.isLt (congrArg k' h1')⟩, ?_⟩
            have hsig : (⟨proj b, ⟨e'.2.val, lt_of_lt_of_eq e'.2.isLt (congrArg k' h1')⟩⟩ : HalfEdge k') = e' :=
              halfEdge_ext h1'.symm rfl
            rw [hsig, h2']
    intro a b
    let a0 : Fin (m + 2) := if a.val = 0 then 0 else ⟨a.val + 1, by omega⟩
    let b0 : Fin (m + 2) := if b.val = 0 then 0 else ⟨b.val + 1, by omega⟩
    have ha : proj a0 = a := by
      dsimp [proj, a0]
      by_cases h : a.val = 0
      · rw [if_pos h, if_pos (by simp)]; exact Fin.ext h.symm
      · rw [if_neg h, if_neg (by dsimp; omega)]; exact Fin.ext (by dsimp)
    have hb : proj b0 = b := by
      dsimp [proj, b0]
      by_cases h : b.val = 0
      · rw [if_pos h, if_pos (by simp)]; exact Fin.ext h.symm
      · rw [if_neg h, if_neg (by dsimp; omega)]; exact Fin.ext (by dsimp)
    rw [← ha, ← hb]
    exact hstep a0 b0 (hconn a0 b0)
  -- Topological homeomorphism via half-disks
  have hM0N0_pos : (0 : ℝ) < (M0 : ℝ) / (N0 : ℝ) := by positivity
  have hM0N0_lt1 : (M0 : ℝ) / (N0 : ℝ) < 1 := by
    rw [div_lt_one (by positivity : (0 : ℝ) < N0)]; exact_mod_cast (show M0 < N0 by omega)
  have h1N1_pos : (0 : ℝ) < 1 / (N1 : ℝ) := by positivity
  have h1N1_lt1 : 1 / (N1 : ℝ) < 1 := by
    rw [div_lt_one (by positivity : (0 : ℝ) < N1)]; exact_mod_cast (show 1 < N1 by omega)
  have hM0N'_pos : (0 : ℝ) < (M0 : ℝ) / (N' : ℝ) := by positivity
  have hM0N'_lt1 : (M0 : ℝ) / (N' : ℝ) < 1 := by
    rw [div_lt_one (by positivity : (0 : ℝ) < N')]; exact_mod_cast (show M0 < N' by omega)
  have hhalf_pos : (0 : ℝ) < 1 / 2 := by norm_num
  have hhalf_lt1 : (1 / 2 : ℝ) < 1 := by norm_num
  let φ0 : D ≃ₜ Dpos :=
    (diskHomeoRot (-1 / (N0 : ℝ))).trans
      ((diskHomeoPwl2 hM0N0_pos hM0N0_lt1 hhalf_pos hhalf_lt1).trans toHalfDisk)
  let φ1 : D ≃ₜ Dneg :=
    (diskHomeoPwl2 h1N1_pos h1N1_lt1 hhalf_pos hhalf_lt1).trans toLowerHalfDisk
  let ψ : D ≃ₜ D := diskHomeoPwl2 hhalf_pos hhalf_lt1 hM0N'_pos hM0N'_lt1
  have hN0_ne : (N0 : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hN1_ne : (N1 : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hM0_ne : (M0 : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hM1_ne : (M1 : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hN'_ne : (N' : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hM0_eq : (M0 : ℝ) = (N0 : ℝ) - 1 := by
    have h : (M0 : ℝ) + 1 = (N0 : ℝ) := by exact_mod_cast (show M0 + 1 = N0 by omega)
    linarith
  have hM1_eq : (M1 : ℝ) = (N1 : ℝ) - 1 := by
    have h : (M1 : ℝ) + 1 = (N1 : ℝ) := by exact_mod_cast (show M1 + 1 = N1 by omega)
    linarith
  have hN'_eq : (N' : ℝ) = (M0 : ℝ) + (M1 : ℝ) := by exact_mod_cast (show N' = M0 + M1 by rfl)
  have hφ0_edge : ∀ (s : ℕ) (hs : s < M0) (r : ℝ) (hr0 : 0 ≤ r) (hr1 : r ≤ 1),
      ψ (φ0 (z (((s + 1 : ℕ) + r) / (N0 : ℝ)))).1 = z ((s + r) / (N' : ℝ)) := by
    intro s hs r hr0 hr1
    dsimp [φ0, ψ]
    rw [diskHomeoRot_z]
    have harg1 : (((s + 1 : ℕ) : ℝ) + r) / (N0 : ℝ) + -1 / (N0 : ℝ) = ((s : ℝ) + r) / (N0 : ℝ) := by
      push_cast; ring
    rw [harg1, diskHomeoPwl2_z]
    have hle1 : ((s : ℝ) + r) / (N0 : ℝ) ≤ (M0 : ℝ) / (N0 : ℝ) := by
      apply div_le_div_of_nonneg_right _ (by positivity)
      have : (s : ℝ) + 1 ≤ (M0 : ℝ) := by exact_mod_cast hs
      linarith
    rw [pwl2_eq_left hM0N0_lt1 (by positivity) hle1]
    have hval1 : (1 / 2) / ((M0 : ℝ) / (N0 : ℝ)) * (((s : ℝ) + r) / (N0 : ℝ)) =
        ((s : ℝ) + r) / (2 * (M0 : ℝ)) := by
      field_simp [hN0_ne, hM0_ne]
    rw [hval1]
    have hle2 : ((s : ℝ) + r) / (2 * (M0 : ℝ)) ≤ 1 / 2 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      have : (s : ℝ) + 1 ≤ (M0 : ℝ) := by exact_mod_cast hs
      linarith
    rw [toHalfDisk_z_upper (by positivity) hle2, diskHomeoPwl2_z,
      pwl2_eq_left hhalf_lt1 (by positivity) hle2]
    congr 1; field_simp [hM0_ne, hN'_ne]
  have hφ1_edge : ∀ (s : ℕ) (hs : s < M1) (r : ℝ) (hr0 : 0 ≤ r) (hr1 : r ≤ 1),
      ψ (φ1 (z (((s + 1 : ℕ) + r) / (N1 : ℝ)))).1 = z ((((M0 + s : ℕ) : ℝ) + r) / (N' : ℝ)) := by
    intro s hs r hr0 hr1
    dsimp [φ1, ψ]
    rw [diskHomeoPwl2_z]
    have hge1 : 1 / (N1 : ℝ) ≤ (((s + 1 : ℕ) : ℝ) + r) / (N1 : ℝ) := by
      apply div_le_div_of_nonneg_right _ (by positivity); push_cast; linarith
    have hle1 : (((s + 1 : ℕ) : ℝ) + r) / (N1 : ℝ) ≤ 1 := by
      rw [div_le_one (by positivity : (0 : ℝ) < N1)]
      have : (s : ℝ) + 1 ≤ (M1 : ℝ) := by exact_mod_cast hs
      push_cast; linarith
    rw [pwl2_eq_right h1N1_pos h1N1_lt1 hge1 hle1]
    have hval1 : 1 / 2 + (1 - 1 / 2) / (1 - 1 / (N1 : ℝ)) * ((((s + 1 : ℕ) : ℝ) + r) / (N1 : ℝ) - 1 / (N1 : ℝ)) =
        1 / 2 + ((s : ℝ) + r) / (2 * (M1 : ℝ)) := by
      have h1N1 : 1 - 1 / (N1 : ℝ) = (M1 : ℝ) / (N1 : ℝ) := by
        field_simp [hN1_ne]; linarith
      rw [h1N1]; push_cast; field_simp [hN1_ne, hM1_ne]; ring
    rw [hval1]
    have hge2 : (1 / 2 : ℝ) ≤ 1 / 2 + ((s : ℝ) + r) / (2 * (M1 : ℝ)) := by
      have : 0 ≤ ((s : ℝ) + r) / (2 * (M1 : ℝ)) := by positivity
      linarith
    have hle2 : 1 / 2 + ((s : ℝ) + r) / (2 * (M1 : ℝ)) ≤ 1 := by
      have : ((s : ℝ) + r) / (2 * (M1 : ℝ)) ≤ 1 / 2 := by
        rw [div_le_div_iff₀ (by positivity) (by norm_num)]
        have : (s : ℝ) + 1 ≤ (M1 : ℝ) := by exact_mod_cast hs
        linarith
      linarith
    rw [toLowerHalfDisk_z_lower hge2 hle2, diskHomeoPwl2_z,
      pwl2_eq_right hhalf_pos hhalf_lt1 hge2 hle2]
    congr 1
    have h1M0 : 1 - (M0 : ℝ) / (N' : ℝ) = (M1 : ℝ) / (N' : ℝ) := by
      field_simp [hN'_ne]; linarith
    rw [h1M0]; push_cast; field_simp [hM1_ne, hN'_ne]; ring
  have hφ0_seam : ∀ (t : ℝ) (ht0 : 0 ≤ t) (ht1 : t ≤ 1),
      ((φ0 (z (t / (N0 : ℝ))) : D) : ℂ) = ⟨-Real.cos (Real.pi * t), 0⟩ := by
    intro t ht0 ht1
    dsimp [φ0]
    rw [diskHomeoRot_z]
    have hsh : z (t / (N0 : ℝ) + -1 / (N0 : ℝ)) = z (((M0 : ℝ) + t) / (N0 : ℝ)) := by
      rw [z_eq_iff]; refine ⟨-1, ?_⟩; push_cast; field_simp [hN0_ne]; linarith
    rw [hsh, diskHomeoPwl2_z]
    have hge : (M0 : ℝ) / (N0 : ℝ) ≤ ((M0 : ℝ) + t) / (N0 : ℝ) := by
      apply div_le_div_of_nonneg_right _ (by positivity); linarith
    have hle : ((M0 : ℝ) + t) / (N0 : ℝ) ≤ 1 := by
      rw [div_le_one (by positivity : (0 : ℝ) < N0)]; linarith
    rw [pwl2_eq_right hM0N0_pos hM0N0_lt1 hge hle]
    have hval : 1 / 2 + (1 - 1 / 2) / (1 - (M0 : ℝ) / (N0 : ℝ)) * (((M0 : ℝ) + t) / (N0 : ℝ) - (M0 : ℝ) / (N0 : ℝ)) =
        1 / 2 + t / 2 := by
      have h1 : 1 - (M0 : ℝ) / (N0 : ℝ) = 1 / (N0 : ℝ) := by field_simp [hN0_ne]; linarith
      rw [h1]; field_simp [hN0_ne]; ring
    rw [hval, toHalfDisk_z_lower (by linarith) (by linarith)]
    apply Complex.ext
    · change (z (1 / 2 + t / 2) : ℂ).re = -Real.cos (Real.pi * t)
      rw [z_re, show 2 * Real.pi * (1 / 2 + t / 2) = Real.pi * t + Real.pi by ring, Real.cos_add_pi]
    · rfl
  have hφ1_seam : ∀ (t : ℝ) (ht0 : 0 ≤ t) (ht1 : t ≤ 1),
      ((φ1 (z ((1 - t) / (N1 : ℝ))) : D) : ℂ) = ⟨-Real.cos (Real.pi * t), 0⟩ := by
    intro t ht0 ht1
    dsimp [φ1]
    rw [diskHomeoPwl2_z]
    have hle : (1 - t) / (N1 : ℝ) ≤ 1 / (N1 : ℝ) := by
      apply div_le_div_of_nonneg_right _ (by positivity); linarith
    rw [pwl2_eq_left h1N1_lt1 (by apply div_nonneg (by linarith) (by positivity)) hle]
    have hval : (1 / 2) / (1 / (N1 : ℝ)) * ((1 - t) / (N1 : ℝ)) = (1 - t) / 2 := by
      field_simp [hN1_ne]
    rw [hval, toLowerHalfDisk_z_upper (by linarith) (by linarith)]
    apply Complex.ext
    · change (z ((1 - t) / 2) : ℂ).re = -Real.cos (Real.pi * t)
      rw [z_re, show 2 * Real.pi * ((1 - t) / 2) = Real.pi - Real.pi * t by ring, Real.cos_pi_sub]
    · rfl
  let fwdPoint (p : Fin (m + 2) × D) : Fin (m + 1) × D :=
    if p.1.val = 0 then (0, ψ (φ0 p.2).1)
    else if p.1.val = 1 then (0, ψ (φ1 p.2).1)
    else (⟨p.1.val - 1, by omega⟩, p.2)
  have hfwd_edge : ∀ (e : HalfEdge k) (h0 : e ≠ e0) (h1 : e ≠ e1) (r : ℝ) (hr0 : 0 ≤ r) (hr1 : r ≤ 1),
      fwdPoint (e.1, z ((e.2.val + r) / (k e.1))) =
      ((fwdE e h0 h1).1, z (((fwdE e h0 h1).2.val + r) / (k' (fwdE e h0 h1).1))) := by
    rintro ⟨a, i⟩ h0 h1 r hr0 hr1
    by_cases ha0 : a.val = 0
    · have hfa : a = 0 := Fin.ext ha0
      have hne : i.val ≠ 0 := fun hz => h0 (halfEdge_ext hfa hz)
      have hkeq : k a = N0 := by rw [hfa]
      have hs : i.val - 1 < M0 := by have := lt_of_lt_of_eq i.isLt hkeq; omega
      have hieq : (i.val : ℝ) = ((i.val - 1 + 1 : ℕ) : ℝ) := by exact_mod_cast (show i.val = i.val - 1 + 1 by omega)
      have hf1 : fwdE ⟨a, i⟩ h0 h1 = ⟨0, ⟨i.val - 1, by simp only [k', Fin.val_zero, ↓reduceIte]; omega⟩⟩ := by
        dsimp [fwdE]; rw [dif_pos ha0]
      have hfp : fwdPoint (a, z ((i.val + r) / (k a))) = (0, ψ (φ0 (z ((i.val + r) / (k a)))).1) := by
        dsimp [fwdPoint]; rw [if_pos ha0]
      rw [hfp, hf1]
      refine Prod.ext rfl ?_
      simp only [hk'0]
      have harg : ((i.val : ℝ) + r) / (k a : ℝ) = (((i.val - 1 + 1 : ℕ) : ℝ) + r) / (N0 : ℝ) := by
        rw [hieq]
        exact congrArg (fun d : ℝ => (((i.val - 1 + 1 : ℕ) : ℝ) + r) / d)
          (congrArg (Nat.cast : ℕ → ℝ) hkeq)
      rw [harg]
      exact hφ0_edge (i.val - 1) hs r hr0 hr1
    · by_cases ha1 : a.val = 1
      · have hfa : a = 1 := Fin.ext ha1
        have hne : i.val ≠ 0 := fun hz => h1 (halfEdge_ext hfa hz)
        have hkeq : k a = N1 := by rw [hfa]
        have hs : i.val - 1 < M1 := by have := lt_of_lt_of_eq i.isLt hkeq; omega
        have hieq : (i.val : ℝ) = ((i.val - 1 + 1 : ℕ) : ℝ) := by exact_mod_cast (show i.val = i.val - 1 + 1 by omega)
        have hf1 : fwdE ⟨a, i⟩ h0 h1 = ⟨0, ⟨M0 + (i.val - 1), by simp only [k', Fin.val_zero, ↓reduceIte]; omega⟩⟩ := by
          dsimp [fwdE]; rw [dif_neg ha0, dif_pos ha1]
        have hfp : fwdPoint (a, z ((i.val + r) / (k a))) = (0, ψ (φ1 (z ((i.val + r) / (k a)))).1) := by
          dsimp [fwdPoint]; rw [if_neg ha0, if_pos ha1]
        rw [hfp, hf1]
        refine Prod.ext rfl ?_
        simp only [hk'0]
        have harg : ((i.val : ℝ) + r) / (k a : ℝ) = (((i.val - 1 + 1 : ℕ) : ℝ) + r) / (N1 : ℝ) := by
          rw [hieq]
          exact congrArg (fun d : ℝ => (((i.val - 1 + 1 : ℕ) : ℝ) + r) / d)
            (congrArg (Nat.cast : ℕ → ℝ) hkeq)
        rw [harg]
        exact hφ1_edge (i.val - 1) hs r hr0 hr1
      · have hne0 : a.val - 1 ≠ 0 := by omega
        have hfa : (⟨a.val - 1 + 1, by omega⟩ : Fin (m + 2)) = a := Fin.ext (by dsimp; omega)
        have hkeq : k' ⟨a.val - 1, by omega⟩ = k a := by
          simp only [k', hne0, ↓reduceIte]; exact congrArg k hfa
        have hf1 : fwdE ⟨a, i⟩ h0 h1 = ⟨⟨a.val - 1, by omega⟩, ⟨i.val, lt_of_lt_of_eq i.isLt hkeq.symm⟩⟩ := by
          dsimp [fwdE]; rw [dif_neg ha0, dif_neg ha1]
        have hfp : fwdPoint (a, z ((i.val + r) / (k a))) = (⟨a.val - 1, by omega⟩, z ((i.val + r) / (k a))) := by
          dsimp [fwdPoint]; rw [if_neg ha0, if_neg ha1]
        rw [hfp, hf1]
        refine Prod.ext rfl ?_
        dsimp; rw [hkeq]
  let bwdDisk0 (u : D) : Quot (PolyRel k glue) :=
    if h : 0 ≤ u.1.im then Quot.mk _ (0, φ0.symm ⟨u, h⟩)
    else Quot.mk _ (1, φ1.symm ⟨u, le_of_not_ge h⟩)
  have hbwdDisk0_agree : ∀ (u : D) (hu0 : 0 ≤ u.1.im) (hu1 : u.1.im ≤ 0),
      Quot.mk (PolyRel k glue) (0, φ0.symm ⟨u, hu0⟩) =
      Quot.mk (PolyRel k glue) (1, φ1.symm ⟨u, hu1⟩) := by
    intro u hu0 hu1
    have him : u.1.im = 0 := le_antisymm hu1 hu0
    have hre : u.1.re ∈ Icc (-1 : ℝ) 1 := by
      have := re_sq_add_im_sq_le_one u; exact ⟨by nlinarith, by nlinarith⟩
    let t : ℝ := Real.arccos (-u.1.re) / Real.pi
    have ht_mem : t ∈ Icc (0 : ℝ) 1 := by
      constructor
      · exact div_nonneg (Real.arccos_nonneg _) Real.pi_pos.le
      · exact (div_le_one Real.pi_pos).mpr (Real.arccos_le_pi _)
    have hcos : -Real.cos (Real.pi * t) = u.1.re := by
      rw [show Real.pi * t = Real.arccos (-u.1.re) by dsimp [t]; field_simp [Real.pi_ne_zero]]
      rw [Real.cos_arccos (by linarith [hre.2]) (by linarith [hre.1]), neg_neg]
    have hu_eq0 : φ0 (z (t / (N0 : ℝ))) = ⟨u, hu0⟩ := by
      apply Subtype.ext; apply Subtype.ext
      rw [hφ0_seam t ht_mem.1 ht_mem.2, hcos]
      apply Complex.ext
      · rfl
      · exact him.symm
    have hu_eq1 : φ1 (z ((1 - t) / (N1 : ℝ))) = ⟨u, hu1⟩ := by
      apply Subtype.ext; apply Subtype.ext
      rw [hφ1_seam t ht_mem.1 ht_mem.2, hcos]
      apply Complex.ext
      · rfl
      · exact him.symm
    rw [← hu_eq0, ← hu_eq1, φ0.symm_apply_apply, φ1.symm_apply_apply]
    apply Quot.sound
    refine ⟨0, ⟨0, by omega⟩, ⟨t, ht_mem⟩, ?_, ?_⟩
    · simp [N0]
    · rw [h01]; simp [N1]
  have hbwdDisk0_cont : Continuous bwdDisk0 := by
    have hpos : ContinuousOn bwdDisk0 Dpos := by
      rw [continuousOn_iff_continuous_domRestrict]
      have h1 : Continuous (fun u : Dpos => Quot.mk (PolyRel k glue) (0, φ0.symm u)) :=
        continuous_quot_mk.comp (continuous_const.prodMk φ0.symm.continuous)
      exact h1.congr fun u => by
        change Quot.mk (PolyRel k glue) (0, φ0.symm u) = bwdDisk0 u.1
        have hu : 0 ≤ u.1.1.im := u.2
        dsimp [bwdDisk0]; rw [dif_pos hu]
    have hneg : ContinuousOn bwdDisk0 Dneg := by
      rw [continuousOn_iff_continuous_domRestrict]
      have h1 : Continuous (fun u : Dneg => Quot.mk (PolyRel k glue) (1, φ1.symm u)) :=
        continuous_quot_mk.comp (continuous_const.prodMk φ1.symm.continuous)
      exact h1.congr fun u => by
        change Quot.mk (PolyRel k glue) (1, φ1.symm u) = bwdDisk0 u.1
        dsimp [bwdDisk0]
        split_ifs with h
        · exact (hbwdDisk0_agree u.1 h u.2).symm
        · rfl
    have hunion : (Set.univ : Set D) = Dpos ∪ Dneg := by
      ext u; simp [Dpos, Dneg]; exact le_total 0 u.1.im
    rw [← continuousOn_univ, hunion]
    exact hpos.union_of_isClosed hneg isClosed_Dpos isClosed_Dneg
  let bwdMap (p : Fin (m + 1) × D) : Quot (PolyRel k glue) :=
    if p.1.val = 0 then bwdDisk0 (ψ.symm p.2)
    else Quot.mk _ (⟨p.1.val + 1, by omega⟩, p.2)
  have hbf_pt : ∀ p, bwdMap (fwdPoint p) = Quot.mk (PolyRel k glue) p := by
    rintro ⟨a, w⟩
    by_cases ha0 : a.val = 0
    · have hfp : fwdPoint (a, w) = (0, ψ (φ0 w).1) := by dsimp [fwdPoint]; rw [if_pos ha0]
      rw [hfp]; dsimp [bwdMap]; rw [ψ.symm_apply_apply]
      dsimp [bwdDisk0]
      have hpos : 0 ≤ (φ0 w).1.1.im := (φ0 w).2
      rw [dif_pos hpos, show (⟨(φ0 w).1, hpos⟩ : Dpos) = φ0 w from Subtype.ext rfl, φ0.symm_apply_apply]
      congr 1; exact Prod.ext (Fin.ext ha0).symm rfl
    · by_cases ha1 : a.val = 1
      · have hfp : fwdPoint (a, w) = (0, ψ (φ1 w).1) := by dsimp [fwdPoint]; rw [if_neg ha0, if_pos ha1]
        rw [hfp]; dsimp [bwdMap]; rw [ψ.symm_apply_apply]
        dsimp [bwdDisk0]
        split_ifs with h
        · rw [hbwdDisk0_agree (φ1 w).1 h (φ1 w).2,
            show (⟨(φ1 w).1, (φ1 w).2⟩ : Dneg) = φ1 w from Subtype.ext rfl, φ1.symm_apply_apply]
          congr 1; exact Prod.ext (Fin.ext ha1).symm rfl
        · rw [show (⟨(φ1 w).1, le_of_not_ge h⟩ : Dneg) = φ1 w from Subtype.ext rfl, φ1.symm_apply_apply]
          congr 1; exact Prod.ext (Fin.ext ha1).symm rfl
      · have hne0 : a.val - 1 ≠ 0 := by omega
        have hfp : fwdPoint (a, w) = (⟨a.val - 1, by omega⟩, w) := by
          dsimp [fwdPoint]; rw [if_neg ha0, if_neg ha1]
        rw [hfp]; dsimp [bwdMap]; rw [if_neg hne0]
        congr 1; exact Prod.ext (Fin.ext (by dsimp; omega)) rfl
  have hhom : Nonempty (Quot (PolyRel k glue) ≃ₜ Quot (PolyRel k' glue')) := by
    refine ⟨quotHomeo
      (fun p => Quot.mk (PolyRel k' glue') (fwdPoint p))
      bwdMap
      (continuous_quot_mk.comp (continuous_prod_of_discrete_left.mpr fun a => by
        dsimp [fwdPoint]
        split_ifs
        · exact continuous_const.prodMk (ψ.continuous.comp (continuous_subtype_val.comp φ0.continuous))
        · exact continuous_const.prodMk (ψ.continuous.comp (continuous_subtype_val.comp φ1.continuous))
        · exact Continuous.prodMk (continuous_const (y := (⟨a.val - 1, by omega⟩ : Fin (m + 1)))) continuous_id))
      (continuous_prod_of_discrete_left.mpr fun a => by
        dsimp [bwdMap]
        split_ifs
        · exact hbwdDisk0_cont.comp ψ.symm.continuous
        · exact continuous_quot_mk.comp (Continuous.prodMk (continuous_const (y := (⟨a.val + 1, by omega⟩ : Fin (m + 2)))) continuous_id))
      ?_ ?_ ?_ ?_⟩
    · rintro u v ⟨a, i, t, rfl, rfl⟩
      by_cases h0 : (⟨a, i⟩ : HalfEdge k) = e0
      · have ha : a = 0 := congrArg Sigma.fst h0
        have hi : i.val = 0 := halfEdge_snd_val_eq h0
        have hgl : glue ⟨a, i⟩ = e1 := by rw [h0, h01']
        have hka : k a = N0 := by rw [ha]
        have hpt : fwdPoint (a, z ((i.val + t.val) / (k a))) =
            fwdPoint ((glue ⟨a, i⟩).1, z (((glue ⟨a, i⟩).2.val + 1 - t.val) / (k (glue ⟨a, i⟩).1))) := by
          rw [hgl, hi, hka]
          simp only [fwdPoint, ha, e1, Fin.val_zero, Fin.val_one, ↓reduceIte,
            show ¬(1 = 0) by norm_num, Nat.cast_zero, zero_add]
          congr 1; congr 1; apply Subtype.ext
          change ((φ0 (z (t.val / (N0 : ℝ))) : D) : ℂ) = ((φ1 (z ((1 - t.val) / (N1 : ℝ))) : D) : ℂ)
          rw [hφ0_seam t.val t.2.1 t.2.2, hφ1_seam t.val t.2.1 t.2.2]
        rw [hpt]
      · by_cases h1 : (⟨a, i⟩ : HalfEdge k) = e1
        · have ha : a = 1 := congrArg Sigma.fst h1
          have hi : i.val = 0 := halfEdge_snd_val_eq h1
          have hgl : glue ⟨a, i⟩ = e0 := by rw [h1, h10]
          have hka : k a = N1 := by rw [ha]
          have hpt : fwdPoint (a, z ((i.val + t.val) / (k a))) =
              fwdPoint ((glue ⟨a, i⟩).1, z (((glue ⟨a, i⟩).2.val + 1 - t.val) / (k (glue ⟨a, i⟩).1))) := by
            rw [hgl, hi, hka]
            simp only [fwdPoint, ha, e0, Fin.val_zero, Fin.val_one, ↓reduceIte,
              show ¬(1 = 0) by norm_num, Nat.cast_zero, zero_add]
            congr 1; congr 1; apply Subtype.ext
            change ((φ1 (z (t.val / (N1 : ℝ))) : D) : ℂ) = ((φ0 (z ((1 - t.val) / (N0 : ℝ))) : D) : ℂ)
            have h1t : (t.val : ℝ) / (N1 : ℝ) = (1 - (1 - t.val)) / (N1 : ℝ) := by ring
            rw [h1t, hφ1_seam (1 - t.val) (by linarith [t.2.2]) (by linarith [t.2.1]),
              hφ0_seam (1 - t.val) (by linarith [t.2.2]) (by linarith [t.2.1])]
          rw [hpt]
        · have hg0 : glue ⟨a, i⟩ ≠ e0 := fun h => h1 (by rw [← hinv ⟨a, i⟩, h, h01'])
          have hg1 : glue ⟨a, i⟩ ≠ e1 := fun h => h0 (by rw [← hinv ⟨a, i⟩, h, h10])
          rw [hfwd_edge ⟨a, i⟩ h0 h1 t.val t.2.1 t.2.2]
          have hv := hfwd_edge (glue ⟨a, i⟩) hg0 hg1 (1 - t.val) (by linarith [t.2.2]) (by linarith [t.2.1])
          rw [show ((glue ⟨a, i⟩).2.val : ℝ) + (1 - t.val) = (glue ⟨a, i⟩).2.val + 1 - t.val by ring] at hv
          rw [hv]
          apply Quot.sound
          let e' := fwdE ⟨a, i⟩ h0 h1
          have hge' : glue' e' = fwdE (glue ⟨a, i⟩) hg0 hg1 :=
            hfwd_congr (congrArg glue (hbf ⟨a, i⟩ h0 h1)) (hgb_ne0 e') (hgb_ne1 e') hg0 hg1
          have h1' : (glue' e').1 = (fwdE (glue ⟨a, i⟩) hg0 hg1).1 := congrArg Sigma.fst hge'
          have h2' : (glue' e').2.val = (fwdE (glue ⟨a, i⟩) hg0 hg1).2.val := halfEdge_snd_val_eq hge'
          have h3' : k' (glue' e').1 = k' (fwdE (glue ⟨a, i⟩) hg0 hg1).1 := congrArg k' h1'
          refine ⟨e'.1, e'.2, t, rfl, ?_⟩
          exact Prod.ext h1'.symm (by rw [h2', h3', add_sub_assoc])
    · rintro u v ⟨a', j', t, rfl, rfl⟩
      let eb := bwdE ⟨a', j'⟩
      have hfu := hfwd_edge eb (hbwd_ne0 ⟨a', j'⟩) (hbwd_ne1 ⟨a', j'⟩) t.val t.2.1 t.2.2
      rw [hfb ⟨a', j'⟩] at hfu
      have hfv := hfwd_edge (glue eb) (hgb_ne0 ⟨a', j'⟩) (hgb_ne1 ⟨a', j'⟩)
        (1 - t.val) (by linarith [t.2.2]) (by linarith [t.2.1])
      change fwdPoint ((glue eb).1, z (((glue eb).2.val + (1 - t.val)) / (k (glue eb).1))) =
        ((glue' ⟨a', j'⟩).1, z (((glue' ⟨a', j'⟩).2.val + (1 - t.val)) / (k' (glue' ⟨a', j'⟩).1))) at hfv
      rw [← hfu, hbf_pt, show ((glue' ⟨a', j'⟩).2.val : ℝ) + 1 - t.val = (glue' ⟨a', j'⟩).2.val + (1 - t.val) by ring,
        ← hfv, hbf_pt]
      apply Quot.sound
      exact ⟨eb.1, eb.2, t, rfl, by simp [add_sub_assoc]⟩
    · intro p; exact hbf_pt p
    · rintro ⟨a', w⟩
      dsimp [bwdMap]
      by_cases ha' : a'.val = 0
      · rw [if_pos ha']
        dsimp [bwdDisk0]
        split_ifs with h
        · change Quot.mk _ (fwdPoint (0, φ0.symm ⟨ψ.symm w, h⟩)) = _
          simp only [fwdPoint, Fin.val_zero, ↓reduceIte, φ0.apply_symm_apply, ψ.apply_symm_apply]
          congr 1; exact Prod.ext (Fin.ext ha').symm rfl
        · change Quot.mk _ (fwdPoint (1, φ1.symm ⟨ψ.symm w, le_of_not_ge h⟩)) = _
          simp only [fwdPoint, Fin.val_one, show ¬(1 = 0) by norm_num, ↓reduceIte,
            φ1.apply_symm_apply, ψ.apply_symm_apply]
          congr 1; exact Prod.ext (Fin.ext ha').symm rfl
      · rw [if_neg ha']
        change Quot.mk _ (fwdPoint (⟨a'.val + 1, by omega⟩, w)) = _
        have hne0 : a'.val + 1 ≠ 0 := by omega
        have hne1 : a'.val + 1 ≠ 1 := by omega
        simp only [fwdPoint, hne0, hne1, ↓reduceIte]
        rfl
  exact ⟨k', glue', hk', hinv', hfix', hconn', hhom⟩

/-- Find an edge connecting two distinct polygons in a connected family with ≥ 2 polygons. -/
private lemma exists_cross_edge {m : ℕ} (k : Fin (m + 2) → ℕ)
    (glue : HalfEdge k → HalfEdge k)
    (hconn : ∀ a b, Relation.ReflTransGen (DualAdj k glue) a b) :
    ∃ (a : Fin (m + 2)) (i : Fin (k a)), (glue ⟨a, i⟩).1 ≠ a := by
  have h : Relation.ReflTransGen (DualAdj k glue) 0 1 := hconn 0 1
  have h01 : (0 : Fin (m + 2)) ≠ 1 := by simp
  suffices ∀ x y, x ≠ y → Relation.ReflTransGen (DualAdj k glue) x y →
      ∃ (a : Fin (m + 2)) (i : Fin (k a)), (glue ⟨a, i⟩).1 ≠ a from this 0 1 h01 h
  intro x y hxy hpath
  induction hpath with
  | refl => exact (hxy rfl).elim
  | @tail b c hxb hbc ih =>
    by_cases hxb_eq : x = b
    · subst hxb_eq
      rcases hbc with ⟨i, hi⟩
      exact ⟨x, i, by rw [hi]; exact hxy.symm⟩
    · exact ih hxb_eq

/-- Main induction: every connected oriented polygon family merges into a single polygon. -/
lemma poly_family_merge :
    ∀ (m : ℕ) (_ : 0 < m) (k : Fin m → ℕ) (_ : ∀ a, 2 ≤ k a)
      (glue : HalfEdge k → HalfEdge k),
      Function.Involutive glue → (∀ e, glue e ≠ e) →
      (∀ a b, Relation.ReflTransGen (DualAdj k glue) a b) →
      ∃ (n : ℕ) (_ : 0 < n) (partner : Fin n → Fin n),
        Function.Involutive partner ∧ (∀ i, partner i ≠ i) ∧
        Nonempty (Quot (PolyRel k glue) ≃ₜ Quot (R partner)) := by
  intro m
  induction m with
  | zero => intro hm; omega
  | succ m ih =>
    cases m with
    | zero =>
      intro _ k hk glue hinv hfix _
      have hfin0 : ∀ a : Fin (0 + 1), a = 0 := fun a => Fin.ext (by omega)
      let n := k 0
      have hn : 0 < n := by have := hk 0; omega
      let partner : Fin n → Fin n := fun i =>
        ⟨(glue ⟨0, i⟩).2.val, lt_of_lt_of_eq (glue ⟨0, i⟩).2.isLt (congrArg k (hfin0 (glue ⟨0, i⟩).1))⟩
      have he_partner : ∀ i : Fin n, (⟨0, partner i⟩ : HalfEdge k) = glue ⟨0, i⟩ := fun i =>
        halfEdge_ext (hfin0 _).symm rfl
      have hpinv : Function.Involutive partner := by
        intro i
        apply Fin.ext
        have h1 : (⟨0, partner (partner i)⟩ : HalfEdge k) = ⟨0, i⟩ := by
          rw [he_partner (partner i), he_partner i, hinv]
        exact halfEdge_snd_val_eq h1
      have hpfix : ∀ i, partner i ≠ i := by
        intro i hi
        apply hfix ⟨0, i⟩
        rw [← he_partner i, hi]
      have hhom : Nonempty (Quot (PolyRel k glue) ≃ₜ Quot (R partner)) := by
        refine ⟨quotHomeo
          (fun p : Fin (0 + 1) × D => Quot.mk (R partner) p.2)
          (fun w : D => Quot.mk (PolyRel k glue) (0, w))
          (continuous_quot_mk.comp continuous_snd)
          (continuous_quot_mk.comp (Continuous.prodMk continuous_const continuous_id))
          ?_ ?_ ?_ ?_⟩
        · rintro u v ⟨a, i, t, rfl, rfl⟩
          have ha : a = 0 := hfin0 a
          subst ha
          apply Quot.sound
          refine ⟨i, t, rfl, ?_⟩
          have h1 : (glue ⟨0, i⟩).1 = 0 := hfin0 _
          have h2 : (glue ⟨0, i⟩).2.val = (partner i).val := rfl
          have h3 : k (glue ⟨0, i⟩).1 = n := congrArg k h1
          rw [h2, h3]
        · rintro u v ⟨i, t, rfl, rfl⟩
          apply Quot.sound
          refine ⟨0, i, t, rfl, ?_⟩
          have h1 : (glue ⟨0, i⟩).1 = 0 := hfin0 _
          have h2 : (glue ⟨0, i⟩).2.val = (partner i).val := rfl
          have h3 : k (glue ⟨0, i⟩).1 = n := congrArg k h1
          exact Prod.ext h1.symm (by rw [h2, h3])
        · rintro ⟨a, w⟩; rw [hfin0 a]
        · intro w; rfl
      exact ⟨n, hn, partner, hpinv, hpfix, hhom⟩
    | succ m' =>
      intro _ k hk glue hinv hfix hconn
      obtain ⟨a, i, hab⟩ := exists_cross_edge k glue hconn
      let b : Fin (m' + 2) := (glue ⟨a, i⟩).1
      let σ1 : Equiv.Perm (Fin (m' + 2)) := Equiv.swap a 0
      have hσ1a : σ1 a = 0 := Equiv.swap_apply_left a 0
      have hσ1b_ne0 : σ1 b ≠ 0 := by rw [← hσ1a]; exact σ1.injective.ne hab
      let σ : Equiv.Perm (Fin (m' + 2)) := σ1.trans (Equiv.swap (σ1 b) 1)
      have hσa : σ a = 0 := by
        change (Equiv.swap (σ1 b) 1) (σ1 a) = 0
        rw [hσ1a, Equiv.swap_apply_of_ne_of_ne hσ1b_ne0.symm (by simp)]
      have hσb : σ b = 1 := by
        change (Equiv.swap (σ1 b) 1) (σ1 b) = 1
        exact Equiv.swap_apply_left (σ1 b) 1
      obtain ⟨k1, glue1, _, hk1, hinv1, hfix1, hconn1, hgl1_ex, ⟨e_rel⟩⟩ :=
        poly_relabel k hk glue hinv hfix hconn σ
      obtain ⟨i0', hi0'⟩ := hgl1_ex a i
      let i0 : Fin (k1 0) := ⟨i0'.val, lt_of_lt_of_eq i0'.isLt (congrArg k1 hσa)⟩
      have hgl1_0 : (glue1 ⟨0, i0⟩).1 = 1 := by
        have hsig : (⟨0, i0⟩ : HalfEdge k1) = ⟨σ a, i0'⟩ := halfEdge_ext hσa.symm rfl
        rw [hsig, hi0']; exact hσb
      obtain ⟨glue2, hinv2, hfix2, hconn2, hgl2_0, ⟨e_rot0⟩⟩ :=
        poly_rotate_one k1 hk1 glue1 hinv1 hfix1 hconn1 0 i0
      have hgl2_0_fst : (glue2 ⟨0, ⟨0, by have := hk1 0; omega⟩⟩).1 = 1 := by
        rw [hgl2_0]; exact hgl1_0
      let j0 : Fin (k1 1) := ⟨(glue2 ⟨0, ⟨0, by have := hk1 0; omega⟩⟩).2.val,
        lt_of_lt_of_eq (glue2 ⟨0, ⟨0, by have := hk1 0; omega⟩⟩).2.isLt (congrArg k1 hgl2_0_fst)⟩
      have hgl2_0_eq : glue2 ⟨0, ⟨0, by have := hk1 0; omega⟩⟩ = ⟨1, j0⟩ :=
        halfEdge_ext hgl2_0_fst rfl
      obtain ⟨glue3, hinv3, hfix3, hconn3, hgl3_1, ⟨e_rot1⟩⟩ :=
        poly_rotate_one k1 hk1 glue2 hinv2 hfix2 hconn2 1 j0
      have hgl3_01 : glue3 ⟨0, ⟨0, by have := hk1 0; omega⟩⟩ = ⟨1, ⟨0, by have := hk1 1; omega⟩⟩ := by
        have hgl2_10 : glue2 ⟨1, j0⟩ = ⟨0, ⟨0, by have := hk1 0; omega⟩⟩ := by
          rw [← hgl2_0_eq, hinv2]
        have h10 : glue3 ⟨1, ⟨0, by have := hk1 1; omega⟩⟩ = ⟨0, ⟨0, by have := hk1 0; omega⟩⟩ := by
          have h10_fst : (glue3 ⟨1, ⟨0, by have := hk1 1; omega⟩⟩).1 = 0 := by
            rw [hgl3_1]; change (glue2 ⟨1, j0⟩).1 = 0; rw [hgl2_10]
          have h10_snd : (glue3 ⟨1, ⟨0, by have := hk1 1; omega⟩⟩).2.val = 0 := by
            rw [hgl3_1]
            have hne : (glue2 ⟨1, j0⟩).1 ≠ 1 := by rw [hgl2_10]; simp
            change (if h : (glue2 ⟨1, j0⟩).1 = 1 then _ else (glue2 ⟨1, j0⟩).2).val = 0
            rw [dif_neg hne]
            exact halfEdge_snd_val_eq hgl2_10
          exact halfEdge_ext h10_fst h10_snd
        rw [← h10, hinv3]
      obtain ⟨k4, glue4, hk4, hinv4, hfix4, hconn4, ⟨e_merge⟩⟩ :=
        poly_merge_01 k1 hk1 glue3 hinv3 hfix3 hconn3 hgl3_01
      obtain ⟨n, hn, partner, hpinv, hpfix, ⟨e_ih⟩⟩ :=
        ih (Nat.succ_pos m') k4 hk4 glue4 hinv4 hfix4 hconn4
      exact ⟨n, hn, partner, hpinv, hpfix, ⟨(((e_rel.trans e_rot0).trans e_rot1).trans e_merge).trans e_ih⟩⟩

end

end OMA.P_mo_375198_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2

theorem OMA.solution : OMA.R_mo_375198_R1_H3_R1_H1_R1_H1_R1_H1_R1.H2 := by
  intro m hm glue hinv hfix hconn
  let k : Fin m → ℕ := fun _ => 3
  let glue' : OMA.P_mo_375198_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2.HalfEdge k →
      OMA.P_mo_375198_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2.HalfEdge k :=
    fun ⟨a, i⟩ => ⟨(glue (a, i)).1, (glue (a, i)).2⟩
  have hinv' : Function.Involutive glue' := by
    rintro ⟨a, i⟩; dsimp [glue']; have h := hinv (a, i)
    exact Sigma.ext (congrArg Prod.fst h) (heq_of_eq (congrArg Prod.snd h))
  have hfix' : ∀ e, glue' e ≠ e := by
    rintro ⟨a, i⟩ h; apply hfix (a, i)
    exact Prod.ext (congrArg Sigma.fst h) (Fin.ext (by
      have := congrArg (fun e : OMA.P_mo_375198_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2.HalfEdge k => e.2.val) h
      exact this))
  have hconn' : ∀ a b, Relation.ReflTransGen
      (OMA.P_mo_375198_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2.DualAdj k glue') a b := hconn
  obtain ⟨n, hn, partner, hpinv, hpfix, ⟨e⟩⟩ :=
    OMA.P_mo_375198_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2.poly_family_merge m hm k (fun _ => by dsimp [k]; omega)
      glue' hinv' hfix' hconn'
  exact ⟨n, hn, partner, hpinv, hpfix, ⟨e⟩⟩

import OMAReductions.R_mo_375198_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1
import Mathlib

-- Credit: @bigdegenenergy

/-! The two-edge polygon is a sphere. -/

open Set Filter Topology
open scoped ComplexConjugate

noncomputable section

namespace OMA.P_mo_375198_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1

abbrev Disk := Metric.closedBall (0 : ℂ) 1
abbrev Sphere := Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1

def z (t : ℝ) : Disk := ⟨t.fourierChar, t.fourierChar.2.le⟩

def R {n : ℕ} (partner : Fin n → Fin n) (u v : Disk) : Prop :=
  ∃ (i : Fin n) (t : Icc (0 : ℝ) 1),
    u = z ((i.val + t.val) / n) ∧
    v = z (((partner i).val + 1 - t.val) / n)

def radius (x : ℝ) : ℝ := Real.sqrt (1 - x ^ 2)

theorem disk_bound (u : Disk) : (u.val.re)^2 + (u.val.im)^2 ≤ 1 := by
  have h := mem_closedBall_zero_iff.mp u.property
  nlinarith [Complex.sq_norm u.val, Complex.normSq_apply u.val, norm_nonneg u.val]

theorem radius_sq {x : ℝ} (hx : x^2 ≤ 1) : radius x ^ 2 = 1 - x^2 :=
  Real.sq_sqrt (by linarith)

theorem im_bound (u : Disk) : |u.val.im| ≤ radius u.val.re := by
  have h := disk_bound u
  have hr := radius_sq (x := u.val.re) (by nlinarith)
  have hn : 0 ≤ radius u.val.re := Real.sqrt_nonneg _
  nlinarith [sq_abs u.val.im, abs_nonneg u.val.im]

def angle (u : Disk) : ℝ := Real.pi * (u.val.im / radius u.val.re)
def polar (u : Disk) : ℂ := (radius u.val.re : ℂ) * (Circle.exp (angle u) : ℂ)

theorem polar_norm (u : Disk) : ‖polar u‖ = radius u.val.re := by
  simp [polar, Real.sqrt_nonneg, radius, abs_of_nonneg]

theorem polar_cont : Continuous polar := by
  rw [continuous_iff_continuousAt]
  intro u
  have hc : Continuous (fun v : Disk => radius v.val.re) := by
    unfold radius
    fun_prop
  by_cases hz : radius u.val.re = 0
  · have hp : polar u = 0 := norm_eq_zero.mp ((polar_norm u).trans hz)
    rw [ContinuousAt, hp, tendsto_zero_iff_norm_tendsto_zero]
    have ht := hc.tendsto u
    change Tendsto (fun v : Disk => radius v.val.re) (𝓝 u) (𝓝 (radius u.val.re)) at ht
    rw [hz] at ht
    simpa only [polar_norm] using ht
  · have ha : ContinuousAt angle u := by
      unfold angle
      exact continuousAt_const.mul
        ((Complex.continuous_im.comp continuous_subtype_val).continuousAt.div hc.continuousAt hz)
    exact (Complex.continuous_ofReal.continuousAt.comp hc.continuousAt).mul
      (continuous_subtype_val.continuousAt.comp (Circle.exp.continuous.continuousAt.comp ha))

def pack (x : ℝ) (w : ℂ) : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 ![x, w.re, w.im]

theorem pack_apply_zero (x : ℝ) (w : ℂ) : pack x w 0 = x := rfl

theorem pack_inj {x y : ℝ} {w v : ℂ} (h : pack x w = pack y v) : x = y ∧ w = v := by
  refine ⟨congrArg (fun q => q 0) h, Complex.ext ?_ ?_⟩
  · exact congrArg (fun q => q 1) h
  · exact congrArg (fun q => q 2) h

theorem pack_sq (x : ℝ) (w : ℂ) : ‖pack x w‖^2 = x^2 + ‖w‖^2 := by
  rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three, Complex.sq_norm, Complex.normSq_apply]
  change x^2 + w.re^2 + w.im^2 = _
  ring

def globe (u : Disk) : Sphere :=
  ⟨pack u.val.re (polar u), mem_sphere_zero_iff_norm.mpr (by
    have hb := disk_bound u
    have hr := radius_sq (x := u.val.re) (by nlinarith)
    have he : ‖pack u.val.re (polar u)‖^2 = 1 := by
      rw [pack_sq, polar_norm, hr]
      ring
    nlinarith [norm_nonneg (pack u.val.re (polar u))])⟩

theorem globe_cont : Continuous globe := by
  apply Continuous.subtype_mk
  change Continuous (fun u : Disk => WithLp.toLp 2 (![u.val.re, (polar u).re, (polar u).im] : Fin 3 → ℝ))
  apply (PiLp.continuous_toLp 2 (fun _ : Fin 3 => ℝ)).comp
  rw [continuous_pi_iff]
  intro i
  fin_cases i
  · exact Complex.continuous_re.comp continuous_subtype_val
  · exact Complex.continuous_re.comp polar_cont
  · exact Complex.continuous_im.comp polar_cont

theorem normSq_disk (x y : ℝ) : ‖(⟨x,y⟩ : ℂ)‖^2 = x^2 + y^2 := by
  rw [Complex.sq_norm, Complex.normSq_apply]
  ring

theorem globe_surj : Function.Surjective globe := by
  intro q
  let x : ℝ := q.val 0
  let w : ℂ := ⟨q.val 1, q.val 2⟩
  have hp : pack x w = q.val := by
    ext i
    fin_cases i <;> rfl
  have hs := mem_sphere_zero_iff_norm.mp q.property
  have hh := pack_sq x w
  rw [hp, hs] at hh
  have hx : x^2 ≤ 1 := by nlinarith
  have hr := radius_sq hx
  have hrw : radius x = ‖w‖ := by
    nlinarith [Real.sqrt_nonneg (1 - x^2), norm_nonneg w, show 0 ≤ radius x from Real.sqrt_nonneg _]
  let a : ℝ := w.arg / Real.pi
  have ha : |a| ≤ 1 := by
    rw [show a = w.arg / Real.pi from rfl, abs_div, abs_of_pos Real.pi_pos,
      div_le_iff₀ Real.pi_pos, one_mul]
    exact Complex.abs_arg_le_pi w
  let u : Disk := ⟨⟨x, radius x * a⟩, mem_closedBall_zero_iff.mpr (by
    have hr₀ : 0 ≤ radius x := Real.sqrt_nonneg _
    have hprod : |radius x * a| ≤ radius x := by
      rw [abs_mul, abs_of_nonneg hr₀]
      exact mul_le_of_le_one_right hr₀ ha
    have hsq : (radius x * a)^2 ≤ radius x^2 :=
      sq_le_sq.mpr (by simpa only [abs_of_nonneg hr₀] using hprod)
    nlinarith [normSq_disk x (radius x * a), norm_nonneg (⟨x, radius x * a⟩ : ℂ)])⟩
  refine ⟨u, Subtype.ext ?_⟩
  change pack x (polar u) = q.val
  rw [← hp]
  congr 1
  by_cases hz : radius x = 0
  · have hnorm : ‖polar u‖ = 0 := (polar_norm u).trans hz
    rw [norm_eq_zero.mp hnorm]
    exact (norm_eq_zero.mp (hrw.symm.trans hz)).symm
  · have hangle : angle u = w.arg := by
      change Real.pi * (radius x * a / radius x) = w.arg
      dsimp [a]
      field_simp [hz, Real.pi_ne_zero]
    simp only [polar, hangle, Circle.coe_exp]
    change (radius x : ℂ) * Complex.exp (w.arg * Complex.I) = w
    rw [hrw, Complex.norm_mul_exp_arg_mul_I]

theorem conj_z (t : ℝ) : conj (z t).val = (z (-t)).val := by
  change conj (t.fourierChar : ℂ) = ((-t).fourierChar : ℂ)
  exact Circle.starRingEnd_addChar t

theorem z_one_sub (t : ℝ) : z (1 - t) = z (-t) := by
  apply Subtype.ext
  change ((1 - t : ℝ).fourierChar : ℂ) = ((-t).fourierChar : ℂ)
  rw [Real.fourierChar_apply', Real.fourierChar_apply']
  have he : 2 * Real.pi * (1 - t) = 2 * Real.pi * (-t) + 2 * Real.pi := by ring
  rw [he, Circle.exp_add_two_pi]

theorem boundary_pair (p : Fin 2 → Fin 2) (hf : ∀ i, p i ≠ i)
    {u v : Disk} (hu : ‖u.val‖ = 1) (hv : v.val = conj u.val) :
    Quot.mk (R p) u = Quot.mk (R p) v := by
  let c : Circle := ⟨u.val, mem_sphere_zero_iff_norm.mpr hu⟩
  let a : ℝ := u.val.arg / Real.pi
  have ha : -1 ≤ a ∧ a ≤ 1 := by
    have hb := Complex.abs_arg_le_pi u.val
    rw [show a = u.val.arg / Real.pi from rfl, le_div_iff₀ Real.pi_pos,
      div_le_iff₀ Real.pi_pos]
    constructor <;> linarith [(abs_le.mp hb).1, (abs_le.mp hb).2]
  have hzu : z (a / 2) = u := by
    apply Subtype.ext
    change ((a / 2).fourierChar : ℂ) = (c : ℂ)
    rw [Real.fourierChar_apply']
    have he : 2 * Real.pi * (a / 2) = u.val.arg := by
      dsimp [a]
      field_simp [Real.pi_ne_zero]
    rw [he]
    exact congrArg Subtype.val (Circle.exp_arg c)
  have hzv : z (-(a / 2)) = v := Subtype.ext (by rw [← conj_z, hzu, hv])
  have hp0 : p 0 = 1 := by
    have h0 := hf 0
    have hlt := (p 0).isLt
    apply Fin.ext
    change (p 0).val = 1
    have hn : (p 0).val ≠ 0 := fun h => h0 (Fin.ext h)
    omega
  by_cases hs : 0 ≤ a
  · apply Quot.sound
    refine ⟨0, ⟨a, hs, ha.2⟩, ?_, ?_⟩
    · simpa using hzu.symm
    · rw [hp0]
      norm_num only [Fin.val_one, Nat.cast_one]
      change v = z ((2 - a) / 2)
      rw [show (2 - a) / 2 = 1 - a / 2 by ring, z_one_sub, hzv]
  · symm
    apply Quot.sound
    refine ⟨0, ⟨-a, by linarith, by linarith [ha.1]⟩, ?_, ?_⟩
    · simp only [Fin.val_zero, Nat.cast_zero, zero_add]
      change v = z (-a / 2)
      rw [show -a / 2 = -(a / 2) by ring, hzv]
    · rw [hp0]
      norm_num only [Fin.val_one, Nat.cast_one]
      change u = z ((2 - -a) / 2)
      rw [show (2 - -a) / 2 = 1 - -(a / 2) by ring, z_one_sub, neg_neg, hzu]

theorem radius_nonneg (x : ℝ) : 0 ≤ radius x := Real.sqrt_nonneg _

theorem boundary_polar (u : Disk) (hu : ‖u.val‖ = 1) :
    polar u = (radius u.val.re : ℂ) * (-1) := by
  by_cases hz : radius u.val.re = 0
  · rw [polar, hz]
    simp
  have hr := radius_sq (x := u.val.re) (by have := disk_bound u; nlinarith)
  have hi : u.val.im ^ 2 = radius u.val.re ^ 2 := by
    have hc := Complex.sq_norm u.val
    rw [hu, Complex.normSq_apply] at hc
    nlinarith
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp hi with hi | hi
  · have he : angle u = Real.pi := by simp [angle, hi, hz]
    simp [polar, he, Circle.coe_exp, Complex.exp_pi_mul_I]
  · have he : angle u = -Real.pi := by
      simp only [angle, hi, neg_div, div_self hz, mul_neg, mul_one]
    simp [polar, he, Circle.coe_exp]

theorem partner_val (p : Fin 2 → Fin 2) (hf : ∀ i, p i ≠ i) (i : Fin 2) :
    (p i).val + i.val = 1 := by
  have h := (p i).isLt
  have h' := i.isLt
  have hne : (p i).val ≠ i.val := fun hh => hf i (Fin.ext hh)
  omega

theorem globe_respects (p : Fin 2 → Fin 2) (hf : ∀ i, p i ≠ i) :
    ∀ u v, R p u v → globe u = globe v := by
  rintro _ _ ⟨i, t, rfl, rfl⟩
  let a : ℝ := (i.val + t.val) / 2
  have hsum : ((p i).val + 1 - t.val) / (2 : ℝ) = 1 - a := by
    have h := partner_val p hf i
    have hc : ((p i).val : ℝ) + i.val = 1 := by exact_mod_cast h
    dsimp [a]
    linarith
  change globe (z a) = globe (z (((p i).val + 1 - t.val) / 2))
  rw [hsum]
  have hre : (z a).val.re = (z (1 - a)).val.re := by
    rw [z_one_sub, ← conj_z]
    simp
  have hn (b : ℝ) : ‖(z b).val‖ = 1 := (b.fourierChar).norm_coe
  exact Subtype.ext (by
    change pack (z a).val.re (polar (z a)) = pack (z (1 - a)).val.re (polar (z (1 - a)))
    rw [boundary_polar _ (hn a), boundary_polar _ (hn (1 - a)), hre])

theorem angle_bound (u : Disk) (h : 0 < radius u.val.re) : |angle u| ≤ Real.pi := by
  rw [angle, abs_mul, abs_of_pos Real.pi_pos, abs_div, abs_of_pos h]
  exact mul_le_of_le_one_right Real.pi_pos.le ((div_le_one h).mpr (im_bound u))

theorem angle_cases {a b : ℝ} (ha : |a| ≤ Real.pi) (hb : |b| ≤ Real.pi)
    (h : Circle.exp a = Circle.exp b) : a = b ∨ (a = Real.pi ∧ b = -Real.pi) ∨
      (a = -Real.pi ∧ b = Real.pi) := by
  obtain ⟨k, hk⟩ := Circle.exp_eq_exp.mp h
  obtain ⟨ha₁,ha₂⟩ := abs_le.mp ha
  obtain ⟨hb₁,hb₂⟩ := abs_le.mp hb
  have hlow : (-1 : ℝ) ≤ k := by
    by_contra! hh
    nlinarith [mul_pos (sub_pos.mpr hh) Real.pi_pos]
  have hhigh : (k : ℝ) ≤ 1 := by
    by_contra! hh
    nlinarith [mul_pos (sub_pos.mpr hh) Real.pi_pos]
  have hlow' : -1 ≤ k := by exact_mod_cast hlow
  have hhigh' : k ≤ 1 := by exact_mod_cast hhigh
  have hc : k = -1 ∨ k = 0 ∨ k = 1 := by omega
  rcases hc with rfl | rfl | rfl
  · simp only [Int.cast_neg, Int.cast_one, neg_mul, one_mul] at hk
    exact Or.inr (Or.inr ⟨by linarith, by linarith⟩)
  · simp at hk
    exact Or.inl hk
  · simp only [Int.cast_one, one_mul] at hk
    exact Or.inr (Or.inl ⟨by linarith, by linarith⟩)

theorem globe_fiber (p : Fin 2 → Fin 2) (hf : ∀ i, p i ≠ i)
    (u v : Disk) (h : globe u = globe v) : Quot.mk (R p) u = Quot.mk (R p) v := by
  have h' : pack u.val.re (polar u) = pack v.val.re (polar v) := congrArg Subtype.val h
  obtain ⟨hre,hpol⟩ := pack_inj h'
  by_cases hz : radius u.val.re = 0
  · have hzu := im_bound u
    have hzv := im_bound v
    rw [hz] at hzu
    rw [← hre, hz] at hzv
    have he : u = v := Subtype.ext (Complex.ext hre (by
      rw [abs_le] at hzu hzv
      linarith [hzu.1,hzu.2,hzv.1,hzv.2]))
    rw [he]
  have hru : 0 < radius u.val.re := lt_of_le_of_ne (radius_nonneg _) (Ne.symm hz)
  have hrv : 0 < radius v.val.re := hre ▸ hru
  have hexp : Circle.exp (angle u) = Circle.exp (angle v) := by
    apply Subtype.ext
    unfold polar at hpol
    rw [← hre] at hpol
    exact mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr hz) hpol
  have him (w : Disk) (hs : radius w.val.re ≠ 0) :
      angle w * radius w.val.re = Real.pi * w.val.im := by
    rw [angle, mul_assoc, div_mul_cancel₀ _ hs]
  have hu := him u hz
  have hv := him v hrv.ne'
  rw [← hre] at hv
  rcases angle_cases (angle_bound u hru) (angle_bound v hrv) hexp with hangle | he | he
  · rw [hangle] at hu
    have heq : u.val.im = v.val.im := mul_left_cancel₀ Real.pi_ne_zero (hu.symm.trans hv)
    exact congrArg (Quot.mk (R p)) (Subtype.ext (Complex.ext hre heq))
  all_goals
    rw [he.1] at hu
    rw [he.2] at hv
    have hsum : u.val.im = -v.val.im := by nlinarith [Real.pi_pos]
    have hsq : u.val.im ^ 2 = radius u.val.re ^ 2 := by
      first
      | have hpos : u.val.im = radius u.val.re := mul_left_cancel₀ Real.pi_ne_zero hu.symm
        rw [hpos]
      | have hneg : u.val.im = -radius u.val.re := by nlinarith [Real.pi_pos]
        rw [hneg, neg_sq]
    have hr := radius_sq (x := u.val.re) (by have := disk_bound u; nlinarith)
    have hn : ‖u.val‖ = 1 := by
      have hc := Complex.sq_norm u.val
      rw [Complex.normSq_apply] at hc
      nlinarith [norm_nonneg u.val]
    exact boundary_pair p hf hn (Complex.ext hre.symm (by simp; linarith))

theorem sphere_of_two (p : Fin 2 → Fin 2) (hf : ∀ i, p i ≠ i) :
    Nonempty (Quot (R p) ≃ₜ Sphere) := by
  let q : Quot (R p) → Sphere := Quot.lift globe (globe_respects p hf)
  have hinj : Function.Injective q := by
    intro x y h
    induction x using Quot.inductionOn with
    | _ u =>
      induction y using Quot.inductionOn with
      | _ v => exact globe_fiber p hf u v h
  have hsurj : Function.Surjective q := fun y => by
    obtain ⟨u, hu⟩ := globe_surj y
    exact ⟨Quot.mk (R p) u, hu⟩
  have hc : Continuous q := continuous_quot_lift _ globe_cont
  exact ⟨Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective q ⟨hinj, hsurj⟩) hc⟩

end OMA.P_mo_375198_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1

theorem OMA.solution : OMA.R_mo_375198_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1.H1 :=
  OMA.P_mo_375198_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1.sphere_of_two

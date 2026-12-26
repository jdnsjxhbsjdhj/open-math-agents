import OMAReductions.R_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H2_R1_H3_R1
import Mathlib

-- Credit: @drdedge

/-!
# Unfolding the real quadratic theta periods

Choose a coprime integral representative I of each ordinary ideal class.
Write X and Y for the two real embeddings on I divided by the square
root of its absolute norm. The product XY is an integral quadratic form.

Use both (X,Y) and (-X,Y). The integral of the first kernel over the
whole line vanishes for XY negative by reflection. For XY positive,
Gaussian substitution gives the exponential with frequency XY times
the sign of Y. Thus the sum of the two integrals always has frequency
|XY|. The factor in the residue weight cancels the sign of Y.

A totally positive unit of norm one gives translations by a fixed real
period. The integral of the absolute value over the whole line is bounded
by an exponential in |XY|. This permits unfolding over all powers of the
unit and regrouping by principal ideals. Each ideal J for which JI is
principal occurs once per coset of these powers in the unit group.
-/

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/51ac01156a69ba2e5cb313432a12f95982b79de8/proofs/HasseWeil.exists_hasAnalyticContinuation_rat.R1.H2.R1.H1.R1.H1.R1.H3.R1.H2.R1.H1.R1.H2.R1.H2.R1.H1.lean
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/8267da04f4b74732b465dac9e7501dce0d7566bb/proofs/HasseWeil.exists_hasAnalyticContinuation_rat.R1.H2.R1.H1.R1.H1.R1.H3.R1.H2.R1.H1.R1.H2.R1.H2.R1.H3.lean

namespace RealHecke

open Filter NumberField UpperHalfPlane CongruenceSubgroup Matrix.SpecialLinearGroup MeasureTheory
open scoped Classical Topology ModularForm MatrixGroups UpperHalfPlane nonZeroDivisors Manifold
noncomputable section

/-! ## The kernel and its periods -/

abbrev RTPair := ℤ × ℤ

def rtKernel (x y t : ℝ) (τ : ℍ) : ℂ :=
  let X := x * Real.exp t
  let Y := y * Real.exp (-t)
  (↑(Real.sqrt τ.im * (X + Y)) : ℂ) *
    Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (τ : ℂ) * (↑(x * y) : ℂ) -
      (↑(Real.pi * τ.im * (X - Y)^2) : ℂ))

def rtLine (A B : ℝ) (v : RTPair) : ℝ := A * v.1 + B * v.2

def rtShift (h : RTPair) (m : ℕ) (v : RTPair) : RTPair :=
  (h.1 + (m : ℤ) * v.1, h.2 + (m : ℤ) * v.2)

def rtRes {m : ℕ} (h : ZMod m × ZMod m) : RTPair := (h.1.val,h.2.val)

def rtTheta (A B C D : ℝ) (m : ℕ) (h : RTPair) (t : ℝ) (τ : ℍ) : ℂ :=
  ∑' v : RTPair, rtKernel (rtLine A B (rtShift h m v)) (rtLine C D (rtShift h m v)) t τ

def rtPeriod (A B C D T : ℝ) (m : ℕ) (h : RTPair) (τ : ℍ) : ℂ :=
  ∫ t in (0:ℝ)..T, rtTheta A B C D m h t τ

def rtSeries {F : Subfield ℂ} [NumberField F] (χ : Ideal (𝓞 F) → ℂ) (τ : ℍ) : ℂ :=
  ∑' J : Ideal (𝓞 F), χ J * Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (τ : ℂ) *
    (Ideal.absNorm J : ℂ))

/-! ## Integral coordinates and residue classes -/

-- The residue representative and the integral quotient parametrise the lattice.
private def ts_class (n : ℕ) [NeZero n] : ZMod n × ℤ ≃ ℤ :=
  Equiv.ofBijective (fun t : ZMod n × ℤ => (t.1.val : ℤ) + (n : ℤ) * t.2) (by
    constructor
    · rintro ⟨u, x⟩ ⟨v, y⟩ e
      change (u.val : ℤ) + (n : ℤ) * x = (v.val : ℤ) + (n : ℤ) * y at e
      have h : u = v := by
        have hu := (ZMod.intCast_eq_iff n ((u.val : ℤ) + (n : ℤ) * x) u).mpr ⟨x, rfl⟩
        have hv := (ZMod.intCast_eq_iff n ((v.val : ℤ) + (n : ℤ) * y) v).mpr ⟨y, rfl⟩
        rw [e] at hu
        exact hu.symm.trans hv
      subst v
      have hn : (n : ℤ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne n)
      exact Prod.ext rfl (mul_left_cancel₀ hn (add_left_cancel e))
    · intro z
      obtain ⟨x, hx⟩ := (ZMod.intCast_eq_iff n z (z : ZMod n)).mp rfl
      exact ⟨((z : ZMod n), x), hx.symm⟩)

private def ts_pairs (n : ℕ) [NeZero n] : (ZMod n × ZMod n) × RTPair ≃ RTPair :=
  (Equiv.prodProdProdComm (ZMod n) (ZMod n) ℤ ℤ).trans
    ((ts_class n).prodCongr (ts_class n))

section Coordinates
variable {F : Subfield ℂ} [NumberField F] {I : Ideal (𝓞 F)}

def rtCoords (b : Module.Basis (Fin 2) ℤ I) : RTPair ≃ I :=
  (finTwoArrowEquiv ℤ).symm.trans b.equivFun.symm.toEquiv

lemma rt_coords (b : Module.Basis (Fin 2) ℤ I) (p : RTPair) :
    (rtCoords b p : 𝓞 F) = p.1 • (b 0 : 𝓞 F) + p.2 • (b 1 : 𝓞 F) := by
  change (b.equivFun.symm ((finTwoArrowEquiv ℤ).symm p) : 𝓞 F) = _
  rw [Module.Basis.equivFun_symm_apply,Fin.sum_univ_two]
  rfl

lemma rt_coords_scale (b : Module.Basis (Fin 2) ℤ I) (p : RTPair) (d : ℤ) :
    (rtCoords b (d*p.1,d*p.2) : 𝓞 F) = (d : 𝓞 F) * (rtCoords b p : 𝓞 F) := by
  rw [rt_coords,rt_coords]
  simp only [← zsmul_eq_mul, smul_add, smul_smul]

lemma rt_coords_shift (b : Module.Basis (Fin 2) ℤ I) (m : ℕ) (p v : RTPair) :
    (rtCoords b (rtShift p m v) : 𝓞 F) = rtCoords b p + (m : 𝓞 F) * (rtCoords b v : 𝓞 F) := by
  rw [rt_coords,rt_coords,rt_coords]
  simp only [rtShift, add_smul, zsmul_eq_mul, Int.cast_mul, Int.cast_natCast]
  ring

end Coordinates

section ResidueWeights
variable {F : Subfield ℂ} [NumberField F] {I : Ideal (𝓞 F)}

def rtResidue (b : Module.Basis (Fin 2) ℤ I) (W : 𝓞 F → ℂ)
    {m : ℕ} (h : ZMod m × ZMod m) : ℂ :=
  W (rtCoords b (rtRes h))

lemma rt_residue_eval (b : Module.Basis (Fin 2) ℤ I) (W : 𝓞 F → ℂ)
    (m : ℕ) [NeZero m] (hw : ∀ x y : 𝓞 F, (m : 𝓞 F) ∣ x - y → W x = W y)
    (v : RTPair) :
    rtResidue b W ((v.1 : ZMod m), (v.2 : ZMod m)) = W (rtCoords b v) := by
  obtain ⟨u,hu⟩ := (ZMod.intCast_eq_iff m v.1 (v.1 : ZMod m)).mp rfl
  obtain ⟨z,hz⟩ := (ZMod.intCast_eq_iff m v.2 (v.2 : ZMod m)).mp rfl
  let h := ((v.1 : ZMod m), (v.2 : ZMod m))
  have he : v = rtShift (rtRes h) m (u,z) := Prod.ext hu hz
  symm
  apply hw
  refine ⟨(rtCoords b (u,z) : 𝓞 F), ?_⟩
  change (rtCoords b v : 𝓞 F) - (rtCoords b (rtRes h) : 𝓞 F) = _
  conv_lhs => lhs; rw [he,rt_coords_shift]
  exact add_sub_cancel_left _ _

lemma rt_residue_scale (b : Module.Basis (Fin 2) ℤ I) (W : 𝓞 F → ℂ)
    (m : ℕ) [NeZero m] (hw : ∀ x y : 𝓞 F, (m : 𝓞 F) ∣ x - y → W x = W y)
    (d : ℤ) (s : ℂ) (hd : ∀ x, W ((d : 𝓞 F) * x) = s * W x)
    (h : ZMod m × ZMod m) :
    rtResidue b W ((d : ZMod m) * h.1, (d : ZMod m) * h.2) = s * rtResidue b W h := by
  have he := rt_residue_eval b W m hw (d*(rtRes h).1,d*(rtRes h).2)
  rw [rt_coords_scale b (rtRes h) d,hd] at he
  simpa only [rtRes,Int.cast_mul,Int.cast_natCast,ZMod.natCast_zmod_val] using! he

end ResidueWeights

lemma rt_residue_sum {F : Subfield ℂ} [NumberField F] {I : Ideal (𝓞 F)}
    (b : Module.Basis (Fin 2) ℤ I) (W : 𝓞 F → ℂ)
    (m : ℕ) [NeZero m] (hw : ∀ x y : 𝓞 F, (m : 𝓞 F) ∣ x - y → W x = W y)
    (X Y : I → ℝ) (A B C D T : ℝ)
    (hb : ∀ v, rtLine A B v = X (rtCoords b v) ∧ rtLine C D v = Y (rtCoords b v))
    (τ : ℍ) (s : ℝ) :
    let e := (ts_pairs m).trans (rtCoords b)
    (∑ h, ∫ t in (0:ℝ)..T, ∑' v, W (e (h,v)) *
      rtKernel (s * X (e (h,v))) (Y (e (h,v))) t τ) =
      ∑ h : ZMod m × ZMod m, rtResidue b W h * rtPeriod (s*A) (s*B) C D T m (rtRes h) τ := by
  intro e
  refine Finset.sum_congr rfl fun h _ => ?_
  have he (t : ℝ) :
      (∑' v, W (e (h,v)) * rtKernel (s * X (e (h,v))) (Y (e (h,v))) t τ) =
      rtResidue b W h * rtTheta (s*A) (s*B) C D m (rtRes h) t τ := by
    rw [rtTheta,← tsum_mul_left]
    apply tsum_congr
    intro v
    let z := rtShift (rtRes h) m v
    have hc : W (e (h,v)) = rtResidue b W h := by
      apply hw
      change (m : 𝓞 F) ∣ (rtCoords b (rtShift (rtRes h) m v) : 𝓞 F) - (rtCoords b (rtRes h) : 𝓞 F)
      rw [rt_coords_shift, add_sub_cancel_left]
      exact dvd_mul_right _ _
    rw [hc]
    change _ * rtKernel (s * X (rtCoords b z)) (Y (rtCoords b z)) _ _ =
      _ * rtKernel (rtLine (s*A) (s*B) z) (rtLine C D z) _ _
    have hlin : s * rtLine A B z = rtLine (s*A) (s*B) z := by unfold rtLine; ring
    rw [← (hb z).1,← (hb z).2,hlin]
  simp only [he,rtPeriod,intervalIntegral.integral_const_mul]

/-! ## Gaussian substitution and reflection -/

private def rtID (c x y t : ℝ) : ℝ :=
  c * (x * Real.exp t - y * Real.exp (-t))

private def rtIB (c x y t : ℝ) : ℝ :=
  c * (x * Real.exp t + y * Real.exp (-t))

private def rtIG (c x y t : ℝ) : ℝ :=
  Real.exp (-Real.pi * (rtID c x y t) ^ 2) * rtIB c x y t

private lemma rt_ig_subst (c x y a b : ℝ) :
    (∫ t in a..b, rtIG c x y t) =
      ∫ u in rtID c x y a..rtID c x y b, Real.exp (-Real.pi * u^2) := by
  have hd (t : ℝ) : HasDerivAt (rtID c x y) (rtIB c x y t) t := by
    unfold rtID rtIB
    simpa [sub_neg_eq_add] using
      (((Real.hasDerivAt_exp t).const_mul x).sub
        ((hasDerivAt_id' t).neg.exp.const_mul y)).const_mul c
  exact intervalIntegral.integral_comp_mul_deriv
    (f := rtID c x y) (f' := rtIB c x y)
    (g := fun u => Real.exp (-Real.pi * u ^ 2))
    (fun t _ => hd t) (by unfold rtIB; fun_prop) (by fun_prop)

private lemma rt_id_atTop {c x : ℝ} (hc : 0 < c) (hx : 0 < x) (y : ℝ) :
    Tendsto (rtID c x y) atTop atTop := by
  have h0 : Tendsto (fun t : ℝ => -(y * Real.exp (-t))) atTop (𝓝 (-(y * 0))) :=
    ((Real.tendsto_exp_atBot.comp tendsto_neg_atTop_atBot).const_mul y).neg
  unfold rtID
  simpa only [sub_eq_add_neg] using
    ((Real.tendsto_exp_atTop.const_mul_atTop hx).atTop_add h0).const_mul_atTop hc

private lemma rt_ig_pos {c x y : ℝ} (hc : 0 < c) (hx : 0 < x) (hy : 0 < y) :
    Integrable (rtIG c x y) ∧ (∫ t, rtIG c x y t) = 1 := by
  have hbot : Tendsto (fun t : ℝ => rtID c x y (-t)) atTop atBot := by
    have he : (fun t : ℝ => rtID c x y (-t)) = (fun t => -rtID c y x t) := by
      funext t
      simp only [rtID, neg_neg]
      ring
    rw [he]
    exact tendsto_neg_atTop_atBot.comp (rt_id_atTop hc hy x)
  have hlim : Tendsto (fun t : ℝ => ∫ u in -t..t, rtIG c x y u) atTop (𝓝 1) := by
    simp_rw [rt_ig_subst]
    have h := intervalIntegral_tendsto_integral (integrable_exp_neg_mul_sq Real.pi_pos)
      hbot (rt_id_atTop hc hx y)
    rw [integral_gaussian, div_self Real.pi_pos.ne', Real.sqrt_one] at h
    exact h
  have hn (t : ℝ) : ‖rtIG c x y t‖ = rtIG c x y t := by
    rw [Real.norm_eq_abs, abs_of_nonneg]
    unfold rtIG rtIB
    positivity
  have hneg : Tendsto (fun t : ℝ => -t) atTop atBot := tendsto_neg_atTop_atBot
  have hpos : Tendsto (fun t : ℝ => t) atTop atTop := tendsto_id
  have hint : Integrable (rtIG c x y) := by
    have hcont : Continuous (rtIG c x y) := by unfold rtIG rtID rtIB; fun_prop
    refine integrable_of_intervalIntegral_norm_tendsto 1
      (fun _ => hcont.integrableOn_Ioc) hneg hpos ?_
    simp_rw [hn]
    exact hlim
  exact ⟨hint, tendsto_nhds_unique (intervalIntegral_tendsto_integral hint hneg hpos) hlim⟩

private lemma rt_ig_abs {c : ℝ} (hc : 0 < c) (x y t : ℝ) :
    ‖rtIG c x y t‖ ≤ rtIG c |x| |y| t := by
  have hx : |x * Real.exp t| = |x| * Real.exp t := by
    rw [abs_mul, abs_of_pos (Real.exp_pos _)]
  have hy : |y * Real.exp (-t)| = |y| * Real.exp (-t) := by
    rw [abs_mul, abs_of_pos (Real.exp_pos _)]
  have hsq : (rtID c |x| |y| t)^2 ≤ (rtID c x y t)^2 := by
    apply sq_le_sq.mpr
    unfold rtID
    rw [abs_mul, abs_mul c, ← hx, ← hy]
    exact mul_le_mul_of_nonneg_left (abs_abs_sub_abs_le_abs_sub _ _) (abs_nonneg _)
  have hlin : |rtIB c x y t| ≤ rtIB c |x| |y| t := by
    unfold rtIB
    rw [abs_mul, abs_of_pos hc, ← hx, ← hy]
    exact mul_le_mul_of_nonneg_left (abs_add_le _ _) hc.le
  unfold rtIG
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
  exact mul_le_mul (Real.exp_le_exp.mpr
    (mul_le_mul_of_nonpos_left hsq (neg_nonpos.mpr Real.pi_pos.le)))
    hlin (abs_nonneg _) (Real.exp_pos _).le

private lemma rt_ig_zero {x y : ℝ} (h : x * y < 0) (c : ℝ) :
    (∫ t, rtIG c x y t) = 0 := by
  have hxy : 0 < -y / x := by
    rcases mul_neg_iff.mp h with ⟨hx,hy⟩ | ⟨hx,hy⟩
    · exact div_pos (neg_pos.mpr hy) hx
    · exact div_pos_of_neg_of_neg (neg_neg_of_pos hy) hx
  have hx : x ≠ 0 := left_ne_zero_of_mul h.ne
  have hy : y ≠ 0 := right_ne_zero_of_mul h.ne
  let s := Real.log (-y / x)
  have hs : Real.exp s = -y / x := Real.exp_log hxy
  have he (t : ℝ) : rtIG c x y (s-t) = -rtIG c x y t := by
    have h1 : x * Real.exp (s-t) = -(y * Real.exp (-t)) := by
      rw [Real.exp_sub, hs, Real.exp_neg]
      have ht := (Real.exp_pos t).ne'
      field_simp
      <;> ring
    have h2 : y * Real.exp (-(s-t)) = -(x * Real.exp t) := by
      rw [neg_sub, Real.exp_sub, hs]
      field_simp
      <;> ring
    have he1 : rtID c x y (s-t) = rtID c x y t := by
      unfold rtID
      rw [h1,h2]
      ring
    have he2 : rtIB c x y (s-t) = -rtIB c x y t := by
      unfold rtIB
      rw [h1,h2]
      ring
    unfold rtIG
    rw [he1,he2,mul_neg]
  have hh := integral_sub_left_eq_self (rtIG c x y) volume s
  simp_rw [he] at hh
  rw [integral_neg] at hh
  linarith only [hh]

private lemma rt_ig_value {c : ℝ} (hc : 0 < c) {x y : ℝ} (hx : x ≠ 0) (hy : y ≠ 0) :
    (∫ t, rtIG c x y t) = if 0 < x*y then (if 0 < y then 1 else -1) else 0 := by
  by_cases h : 0 < x*y
  · rw [if_pos h]
    rcases mul_pos_iff.mp h with ⟨h1,h2⟩ | ⟨h1,h2⟩
    · rw [if_pos h2]
      exact (rt_ig_pos hc h1 h2).2
    · rw [if_neg (not_lt.mpr h2.le)]
      have hh := (rt_ig_pos hc (neg_pos.mpr h1) (neg_pos.mpr h2)).2
      have he (t : ℝ) : rtIG c (-x) (-y) t = -rtIG c x y t := by
        have hd : rtID c (-x) (-y) t = -rtID c x y t := by unfold rtID; ring
        have hb : rtIB c (-x) (-y) t = -rtIB c x y t := by unfold rtIB; ring
        unfold rtIG
        rw [hd,hb,neg_sq,mul_neg]
      simp_rw [he] at hh
      rw [integral_neg] at hh
      linarith only [hh]
  · rw [if_neg h]
    exact rt_ig_zero (lt_of_le_of_ne (not_lt.mp h) (mul_ne_zero hx hy)) c

/-- The complete orbit integral is an oriented Gaussian integral.
Opposite signs give cancellation under reflection about the turning point. -/
lemma rt_kernel_integral (x y : ℝ) (hx : x ≠ 0) (hy : y ≠ 0) (τ : ℍ) :
    Integrable (fun t : ℝ => rtKernel x y t τ) ∧
    (∫ t : ℝ, rtKernel x y t τ) =
      (if 0 < x*y then (if 0 < y then (1 : ℂ) else -1) *
        Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (τ : ℂ) * (↑(x*y) : ℂ)) else 0) := by
  let c := Real.sqrt τ.im
  have hc : 0 < c := Real.sqrt_pos.mpr τ.im_pos
  let z := 2 * (Real.pi : ℂ) * Complex.I * (τ : ℂ) * (↑(x*y) : ℂ)
  have he (t : ℝ) : rtKernel x y t τ = (rtIG c x y t : ℂ) * Complex.exp z := by
    have he' : -Real.pi * (rtID c x y t)^2 =
        -(Real.pi * τ.im * (x * Real.exp t - y * Real.exp (-t))^2) := by
      unfold rtID c
      rw [mul_pow, Real.sq_sqrt τ.im_pos.le]
      ring
    dsimp only [rtKernel,rtIG]
    rw [he', Complex.ofReal_mul (Real.exp _), Complex.ofReal_exp, Complex.ofReal_neg,
      sub_eq_add_neg, Complex.exp_add]
    unfold rtIB c z
    ring
  have hint : Integrable (rtIG c x y) := by
    have hcont : Continuous (rtIG c x y) := by unfold rtIG rtID rtIB; fun_prop
    refine (rt_ig_pos hc (abs_pos.mpr hx) (abs_pos.mpr hy)).1.mono'
      hcont.aestronglyMeasurable (ae_of_all _ (rt_ig_abs hc x y))
  simp_rw [he]
  constructor
  · exact (hint.ofReal (𝕜 := ℂ)).mul_const _
  · rw [integral_mul_const, integral_complex_ofReal, rt_ig_value hc hx hy]
    by_cases h : 0 < x*y <;> by_cases k : 0 < y <;> simp [h,k,z]

/-! ## An integrable majorant for both signs -/

private lemma rt_phase_real (τ : ℍ) (r : ℝ) :
    (2 * (Real.pi : ℂ) * Complex.I * (τ : ℂ) * (r : ℂ)).re =
      -(2 * Real.pi * τ.im * r) := by
  norm_num [Complex.mul_re, Complex.mul_im, UpperHalfPlane.coe_im] <;> ring

private lemma rt_kernel_majorant (x y t : ℝ) (τ : ℍ) :
    ‖rtKernel x y t τ‖ ≤ rtIG (Real.sqrt τ.im) |x| |y| t *
      ‖Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (τ : ℂ) * (↑|x*y| : ℂ))‖ := by
  have hx : |x * Real.exp t| = |x| * Real.exp t := by
    rw [abs_mul, abs_of_pos (Real.exp_pos _)]
  have hy : |y * Real.exp (-t)| = |y| * Real.exp (-t) := by
    rw [abs_mul, abs_of_pos (Real.exp_pos _)]
  have hb : |Real.sqrt τ.im * (x * Real.exp t + y * Real.exp (-t))| ≤
      rtIB (Real.sqrt τ.im) |x| |y| t := by
    unfold rtIB
    rw [abs_mul, abs_of_nonneg (Real.sqrt_nonneg _), ← hx, ← hy]
    exact mul_le_mul_of_nonneg_left (abs_add_le _ _) (Real.sqrt_nonneg _)
  have hid (X Y : ℝ) : 2 * (X*Y) + (X-Y)^2 = 2 * |X*Y| + (|X|-|Y|)^2 := by
    rw [abs_mul]
    linarith only [sq_abs X, sq_abs Y]
  have hp : x * Real.exp t * (y * Real.exp (-t)) = x*y := by
    rw [mul_mul_mul_comm x (Real.exp t) y, ← Real.exp_add, add_neg_cancel,
      Real.exp_zero, mul_one]
  have he := hid (x * Real.exp t) (y * Real.exp (-t))
  rw [hp] at he
  have harg : -(2 * Real.pi * τ.im * (x*y)) -
      Real.pi * τ.im * (x * Real.exp t - y * Real.exp (-t))^2 =
      -Real.pi * (rtID (Real.sqrt τ.im) |x| |y| t)^2 +
        -(2 * Real.pi * τ.im * |x*y|) := by
    unfold rtID
    rw [← hx, ← hy, mul_pow, Real.sq_sqrt τ.im_pos.le]
    linear_combination -Real.pi * τ.im * he
  dsimp only [rtKernel]
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_exp,
    Complex.sub_re, rt_phase_real, Complex.ofReal_re, harg, Real.exp_add,
    Complex.norm_exp, rt_phase_real, ← mul_assoc, mul_comm |Real.sqrt τ.im * _|]
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hb (Real.exp_pos _).le) (Real.exp_pos _).le

lemma rt_kernel_bound (x y : ℝ) (hx : x ≠ 0) (hy : y ≠ 0) (τ : ℍ) :
    (∫ t : ℝ, ‖rtKernel x y t τ‖) ≤
      ‖Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (τ : ℂ) * (↑|x*y| : ℂ))‖ := by
  let z := Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (τ : ℂ) * (↑|x*y| : ℂ))
  obtain ⟨hG, hval⟩ := rt_ig_pos (Real.sqrt_pos.mpr τ.im_pos)
    (abs_pos.mpr hx) (abs_pos.mpr hy)
  have h := integral_mono (rt_kernel_integral x y hx hy τ).1.norm (hG.mul_const ‖z‖)
    (fun t => rt_kernel_majorant x y t τ)
  rw [integral_mul_const, hval, one_mul] at h
  exact h

/-- Pair the two orientations. Precisely one of them contributes to the orbit integral. -/
lemma rt_line (x y : ℝ) (hx : x ≠ 0) (hy : y ≠ 0) (τ : ℍ) :
    let k := fun t => rtKernel x y t τ + rtKernel (-x) y t τ
    Integrable k ∧ (∫ t : ℝ, k t) = (if 0 < y then (1 : ℂ) else -1) *
      Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (τ : ℂ) * (↑|x*y| : ℂ)) ∧
    (∫ t : ℝ, ‖rtKernel x y t τ‖ + ‖rtKernel (-x) y t τ‖) ≤
      2 * ‖Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (τ : ℂ) * (↑|x*y| : ℂ))‖ := by
  obtain ⟨ha, ea⟩ := rt_kernel_integral x y hx hy τ
  obtain ⟨hb, eb⟩ := rt_kernel_integral (-x) y (neg_ne_zero.mpr hx) hy τ
  dsimp only
  refine ⟨ha.add hb, ?_, ?_⟩
  · rw [integral_add ha hb, ea, eb, neg_mul x y]
    rcases (mul_ne_zero hx hy).lt_or_gt with h | h
    · rw [if_neg (not_lt.mpr h.le), if_pos (neg_pos.mpr h), zero_add, abs_of_neg h]
    · rw [if_pos h, if_neg (not_lt.mpr (neg_nonpos.mpr h.le)), add_zero, abs_of_pos h]
  · rw [integral_add ha.norm hb.norm, two_mul]
    have h := rt_kernel_bound (-x) y (neg_ne_zero.mpr hx) hy τ
    rw [neg_mul x y, abs_neg] at h
    exact add_le_add (rt_kernel_bound x y hx hy τ) h

/-! ## Unfolding a sum over translated intervals -/

lemma rt_tile {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (T : ℝ) (hT : 0 < T) (f : ℝ → E) (hf : Integrable f) :
    HasSum (fun n : ℤ => ∫ t in (0 : ℝ)..T, f (t + (n : ℝ)*T)) (∫ t : ℝ, f t) := by
  have hs := hasSum_integral_iUnion (f := f)
    (s := fun n : ℤ => Set.Ioc (n • T) ((n+1) • T)) (fun _ => measurableSet_Ioc)
    (Set.pairwise_disjoint_Ioc_zsmul T) hf.integrableOn
  rw [iUnion_Ioc_zsmul hT, setIntegral_univ] at hs
  refine hs.congr_fun fun n => ?_
  rw [intervalIntegral.integral_comp_add_right, zero_add, add_comm T,
    intervalIntegral.integral_of_le (le_add_of_nonneg_right hT.le),
    add_smul, one_smul, zsmul_eq_mul]

lemma rt_collect {L κ ρ V : Type} [Fintype ρ] [Countable V]
    (T : ℝ) (hT : 0 < T) (e : ρ × V ≃ L)
    (i : κ × ℤ → L) (hi : Function.Injective i)
    (f : L → ℝ → ℂ) (g : κ → ℝ → ℂ)
    (hf : ∀ x, Continuous (f x)) (h0 : ∀ x ∉ Set.range i, ∀ t, f x t = 0)
    (he : ∀ p n t, f (i (p,n)) t = g p (t + (n:ℝ)*T))
    (hg : ∀ p, Integrable (g p)) (hs : Summable fun p => ∫ t : ℝ, ‖g p t‖) :
    (∑ r, ∫ t in (0:ℝ)..T, ∑' v, f (e (r,v)) t) = ∑' p, ∫ t : ℝ, g p t := by
  let M (x : L) := ∫ t in (0:ℝ)..T, ‖f x t‖
  let F (x : L) := ∫ t in (0:ℝ)..T, f x t
  have hM : Summable M := by
    apply (hi.summable_iff (f := M) (fun x hx => by simp [M,h0 x hx])).mp
    apply (summable_prod_of_nonneg (f := M ∘ i)
      (fun _ => intervalIntegral.integral_nonneg hT.le (fun _ _ => norm_nonneg _))).mpr
    have h (p : κ) : HasSum (fun n => M (i (p,n))) (∫ t : ℝ, ‖g p t‖) := by
      simp only [M,he]
      exact rt_tile T hT (fun t => ‖g p t‖) (hg p).norm
    exact ⟨fun p => (h p).summable, hs.congr (fun p => (h p).tsum_eq.symm)⟩
  have hF : Summable F :=
    hM.of_norm_bounded fun _ => intervalIntegral.norm_integral_le_integral_norm hT.le
  have hrow (r : ρ) : (∫ t in (0:ℝ)..T, ∑' v, f (e (r,v)) t) = ∑' v, F (e (r,v)) := by
    simp only [F,intervalIntegral.integral_of_le hT.le]
    apply Eq.symm
    apply integral_tsum_of_summable_integral_norm
    · intro v
      exact (intervalIntegrable_iff_integrableOn_Ioc_of_le hT.le).mp
        ((hf _).intervalIntegrable 0 T)
    · have h := (e.summable_iff.mpr hM).prod_factor r
      simpa only [Function.comp_apply, M, intervalIntegral.integral_of_le hT.le] using h
  calc
    _ = ∑ r, ∑' v, F (e (r,v)) := Finset.sum_congr rfl fun r _ => hrow r
    _ = ∑' x, F x := by
      have h : Summable (fun x => F (e x)) := e.summable_iff.mpr hF
      rw [← e.tsum_eq F,h.tsum_prod,tsum_fintype]
    _ = ∑' q, F (i q) := by
      symm
      apply hi.tsum_eq
      intro x hx
      by_contra ho
      exact hx (by simp [F,h0 x ho])
    _ = ∑' p, ∫ t : ℝ, g p t := by
      have h : Summable (fun x => F (i x)) := hF.comp_injective hi
      rw [h.tsum_prod]
      apply tsum_congr
      intro p
      simp only [Function.comp_apply,F,he]
      exact (rt_tile T hT (g p) (hg p)).tsum_eq

/-! ## The odd residue weight -/

def rtSign (x : ℝ) : ℂ := if 0 < x then 1 else -1

lemma rt_sign_square (x : ℝ) : rtSign x * rtSign x = 1 := by
  unfold rtSign
  split <;> simp

lemma rt_sign_mul {x y : ℝ} (hx : x ≠ 0) (hy : y ≠ 0) :
    rtSign (x*y) = rtSign x * rtSign y := by
  unfold rtSign
  rcases hx.lt_or_gt with h | h <;> rcases hy.lt_or_gt with k | k
  · simp [mul_pos_of_neg_of_neg h k, not_lt.mpr h.le, not_lt.mpr k.le]
  · simp [not_lt.mpr (mul_neg_of_neg_of_pos h k).le, not_lt.mpr h.le, k]
  · simp [not_lt.mpr (mul_neg_of_pos_of_neg h k).le, h, not_lt.mpr k.le]
  · simp [mul_pos h k, h, k]

section RealWeights

variable {F : Subfield ℂ} [NumberField F] (υ : F →+* ℝ)

def rtWeight (χ : Ideal (𝓞 F) → ℂ) (x : 𝓞 F) : ℂ :=
  rtSign (υ x) * χ (Ideal.span {x})

variable {χ : Ideal (𝓞 F) → ℂ}

lemma rt_weight_mul (hχ0 : χ ⊥ = 0)
    (hχ_mul : ∀ J₁ J₂ : Ideal (𝓞 F), χ (J₁ * J₂) = χ J₁ * χ J₂)
    (x y : 𝓞 F) : rtWeight υ χ (x*y) = rtWeight υ χ x * rtWeight υ χ y := by
  have h0 : rtWeight υ χ 0 = 0 := by
    rw [rtWeight, Ideal.span_singleton_zero, hχ0, mul_zero]
  by_cases hx : x = 0
  · rw [hx, zero_mul, h0, zero_mul]
  by_cases hy : y = 0
  · rw [hy, mul_zero, h0, mul_zero]
  let ρ := υ.comp (algebraMap (𝓞 F) F)
  have hρ : Function.Injective ρ := υ.injective.comp RingOfIntegers.coe_injective
  have hw (a : 𝓞 F) : rtWeight υ χ a = rtSign (ρ a) * χ (Ideal.span {a}) := rfl
  rw [hw, hw, hw, map_mul,
    rt_sign_mul ((map_ne_zero_iff ρ hρ).mpr hx) ((map_ne_zero_iff ρ hρ).mpr hy),
    ← Ideal.span_singleton_mul_span_singleton, hχ_mul]
  ac_rfl

lemma rt_weight_scale (hχ0 : χ ⊥ = 0)
    (hχ_mul : ∀ J₁ J₂ : Ideal (𝓞 F), χ (J₁ * J₂) = χ J₁ * χ J₂)
    (d : ℤ) (x : 𝓞 F) :
    rtWeight υ χ ((d : 𝓞 F) * x) =
      ((if 0 < d then (1 : ℂ) else -1) * χ (Ideal.span {(d : 𝓞 F)})) * rtWeight υ χ x := by
  have hv : υ ((d : 𝓞 F) : F) = (d : ℝ) :=
    map_intCast (υ.comp (algebraMap (𝓞 F) F)) d
  have hs : rtSign (υ ((d : 𝓞 F) : F)) = if 0 < d then (1 : ℂ) else -1 := by
    simp only [rtSign, hv, Int.cast_pos]
  rw [rt_weight_mul υ hχ0 hχ_mul]
  unfold rtWeight
  rw [hs]

lemma rt_weight_congr {𝔣 : Ideal (𝓞 F)} (hχ0 : χ ⊥ = 0)
    (hχ_mul : ∀ J₁ J₂ : Ideal (𝓞 F), χ (J₁ * J₂) = χ J₁ * χ J₂)
    (hχ_supp : ∀ J : Ideal (𝓞 F), ¬ IsCoprime J 𝔣 → χ J = 0)
    (_hχ_root : ∀ J : Ideal (𝓞 F), IsCoprime J 𝔣 → ∃ r : ℕ, 0 < r ∧ (χ J) ^ r = 1)
    (hχ_ray : ∀ a : 𝓞 F, a ≠ 0 → a - 1 ∈ 𝔣 → χ (Ideal.span {a}) = rtSign (υ a))
    (hproper : 𝔣 ≠ ⊤) {x y : 𝓞 F} (hdiff : x - y ∈ 𝔣) :
    rtWeight υ χ x = rtWeight υ χ y := by
  have hle (a b : 𝓞 F) (h : a - b ∈ 𝔣) :
      Ideal.span {a} ⊔ 𝔣 ≤ Ideal.span {b} ⊔ 𝔣 := by
    refine sup_le ?_ le_sup_right
    rw [Ideal.span_singleton_le_iff_mem]
    have hu : a - b ∈ Ideal.span {b} ⊔ 𝔣 := Ideal.mem_sup_right h
    have hv : b ∈ Ideal.span {b} ⊔ 𝔣 := Ideal.mem_sup_left (Ideal.subset_span (Set.mem_singleton _))
    simpa only [sub_add_cancel] using (Ideal.span {b} ⊔ 𝔣).add_mem hu hv
  have hc : IsCoprime (Ideal.span {x}) 𝔣 ↔ IsCoprime (Ideal.span {y}) 𝔣 := by
    have he := le_antisymm (hle x y hdiff) (hle y x (by simpa using 𝔣.neg_mem hdiff))
    rw [Ideal.isCoprime_iff_sup_eq, Ideal.isCoprime_iff_sup_eq, he]
  have hw (a : 𝓞 F) (ha : a - 1 ∈ 𝔣) : rtWeight υ χ a = 1 := by
    have hn : a ≠ 0 := by
      intro h
      rw [h, zero_sub] at ha
      exact hproper (Ideal.eq_top_of_isUnit_mem 𝔣 (by simpa using 𝔣.neg_mem ha) isUnit_one)
    rw [rtWeight, hχ_ray a hn ha, rt_sign_square]
  by_cases hy : IsCoprime (Ideal.span {y}) 𝔣
  · have h1 : (1 : 𝓞 F) ∈ Ideal.span {y} ⊔ 𝔣 := by
      rw [hy.sup_eq]
      exact Submodule.mem_top
    rw [Submodule.mem_sup] at h1
    obtain ⟨u, hu, f, hf, huf⟩ := h1
    rw [Ideal.mem_span_singleton] at hu
    obtain ⟨c, rfl⟩ := hu
    have hyc : y*c - 1 ∈ 𝔣 := by
      rw [show y*c - 1 = -f by linear_combination huf]
      exact 𝔣.neg_mem hf
    have hxc : x*c - 1 ∈ 𝔣 := by
      rw [show x*c - 1 = (x-y)*c + (y*c-1) by ring]
      exact 𝔣.add_mem (𝔣.mul_mem_right c hdiff) hyc
    have h2 := hw (x*c) hxc
    have h3 := hw (y*c) hyc
    rw [rt_weight_mul υ hχ0 hχ_mul] at h2 h3
    have hne : rtWeight υ χ c ≠ 0 := by
      intro h
      rw [h, mul_zero] at h3
      exact zero_ne_one h3
    exact mul_right_cancel₀ hne (h2.trans h3.symm)
  · unfold rtWeight
    rw [hχ_supp _ (mt hc.mp hy), hχ_supp _ hy, mul_zero, mul_zero]

end RealWeights

/-! ## Two signs of the norm form -/

def rtPhase (τ : ℍ) (x : ℝ) : ℂ :=
  Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (τ : ℂ) * (x : ℂ))

lemma rt_translate (x y t a : ℝ) (τ : ℍ) :
    rtKernel (x * Real.exp a) (y * Real.exp (-a)) t τ = rtKernel x y (t+a) τ := by
  have h0 : (x * Real.exp a) * (y * Real.exp (-a)) = x*y := by
    rw [mul_mul_mul_comm, ← Real.exp_add, add_neg_cancel,Real.exp_zero,mul_one]
  have h1 : x * Real.exp a * Real.exp t = x * Real.exp (t+a) := by
    rw [Real.exp_add]; ring
  have h2 : y * Real.exp (-a) * Real.exp (-t) = y * Real.exp (-(t+a)) := by
    rw [neg_add, Real.exp_add]; ring
  simp only [rtKernel,h0,h1,h2]

set_option maxHeartbeats 800000 in
lemma rt_unfold {L κ ρ V : Type} [Fintype ρ] [Countable V]
    (T : ℝ) (hT : 0 < T) (e : ρ × V ≃ L)
    (i : κ × ℤ → L) (hi : Function.Injective i)
    (X Y : L → ℝ) (W : L → ℂ) (τ : ℍ)
    (h0 : ∀ x ∉ Set.range i, W x = 0)
    (hx : ∀ p, X (i (p,0)) ≠ 0) (hy : ∀ p, Y (i (p,0)) ≠ 0)
    (hw : ∀ p n, W (i (p,n)) = W (i (p,0)))
    (hu : ∀ p n, X (i (p,n)) = X (i (p,0)) * Real.exp ((n:ℝ)*T))
    (hv : ∀ p n, Y (i (p,n)) = Y (i (p,0)) * Real.exp (-((n:ℝ)*T)))
    (hs : Summable fun p =>
      ‖W (i (p,0))‖ * ‖rtPhase τ |X (i (p,0)) * Y (i (p,0))|‖) :
    let S (a : ℝ) := ∑ r, ∫ t in (0:ℝ)..T, ∑' v,
      W (e (r,v)) * rtKernel (a * X (e (r,v))) (Y (e (r,v))) t τ
    S 1 + S (-1) =
      ∑' p, W (i (p,0)) * (rtSign (Y (i (p,0))) * rtPhase τ |X (i (p,0)) * Y (i (p,0))|) := by
  let F (a : ℝ) (x : L) (t : ℝ) := W x * rtKernel (a * X x) (Y x) t τ
  let G (a : ℝ) (p : κ) := F a (i (p,0))
  have H (a : ℝ) (ha : |a| = 1) :
      (∑ r, ∫ t in (0:ℝ)..T, ∑' v, F a (e (r,v)) t) = ∑' p, ∫ t : ℝ, G a p t ∧
        Summable (fun p => ∫ t : ℝ, G a p t) := by
    have hax (p : κ) : a * X (i (p,0)) ≠ 0 :=
      mul_ne_zero (abs_pos.mp (by rw [ha]; exact zero_lt_one)) (hx p)
    have hg (p : κ) : Integrable (G a p) :=
      (rt_kernel_integral _ _ (hax p) (hy p) τ).1.const_mul _
    have hm : Summable fun p => ∫ t : ℝ, ‖G a p t‖ := by
      refine hs.of_norm_bounded fun p => ?_
      rw [Real.norm_of_nonneg (integral_nonneg fun _ => norm_nonneg _)]
      simp only [G,F,norm_mul,integral_const_mul]
      refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
      have h := rt_kernel_bound _ _ (hax p) (hy p) τ
      rw [mul_assoc a,abs_mul,ha,one_mul] at h
      exact h
    refine ⟨rt_collect T hT e i hi _ _ ?_ ?_ ?_ hg hm,
      hm.of_norm_bounded (fun _ => norm_integral_le_integral_norm _)⟩
    · intro x
      unfold F rtKernel
      fun_prop
    · intro x h t
      unfold F
      rw [h0 x h,zero_mul]
    · intro p n t
      unfold G F
      rw [hw,hu,hv,← mul_assoc a,rt_translate]
  obtain ⟨hp,hps⟩ := H 1 abs_one
  obtain ⟨hm,hms⟩ := H (-1) (by simp)
  refine (congrArg₂ (· + ·) hp hm).trans ?_
  rw [← hps.tsum_add hms]
  refine tsum_congr fun p => ?_
  simp only [G,F,one_mul,neg_one_mul,integral_const_mul,← mul_add]
  rw [← integral_add (rt_kernel_integral _ _ (hx p) (hy p) τ).1
    (rt_kernel_integral _ _ (neg_ne_zero.mpr (hx p)) (hy p) τ).1]
  exact congrArg (fun w => W (i (p,0))*w) (rt_line _ _ (hx p) (hy p) τ).2.1

/-! ## Generators of a principal ideal -/

abbrev RTGen {F : Subfield ℂ} [NumberField F] (I : Ideal (𝓞 F)) :=
  {J : (Ideal (𝓞 F))⁰ // Submodule.IsPrincipal (J.val * I)}

private lemma rt_unit_orbit {U : Type} [CommGroup U] (ε : U)
    (he : ∀ n : ℤ, ε^n = 1 → n = 0) :
    ∃ e : ((U ⧸ Subgroup.zpowers ε) × ℤ) ≃ U,
      ∀ h n, e (h,n) = ε^n * e (h,0) := by
  let H := U ⧸ Subgroup.zpowers ε
  let q := QuotientGroup.mk' (Subgroup.zpowers ε)
  have hq : q ε = 1 :=
    (QuotientGroup.eq_one_iff (N := Subgroup.zpowers ε) ε).mpr (Subgroup.mem_zpowers ε)
  choose r hr using (show ∀ h : H, ∃ u : U, q u = h from QuotientGroup.mk'_surjective _)
  let f (p : H × ℤ) := ε ^ p.2 * r p.1
  have hproj (h : H) (n : ℤ) : q (f (h,n)) = h := by
    change q (ε^n * r h) = h
    rw [map_mul,map_zpow,hq,one_zpow,one_mul,hr]
  have hf : Function.Bijective f := by
    constructor
    · rintro ⟨h,n⟩ ⟨j,m⟩ hfj
      have hh : h = j := (hproj h n).symm.trans ((congrArg q hfj).trans (hproj j m))
      subst j
      have hp : ε^n = ε^m := mul_right_cancel (show ε^n * r h = ε^m * r h from hfj)
      have hz : n - m = 0 := he _ (by rw [zpow_sub,hp,mul_inv_cancel])
      exact Prod.ext rfl (sub_eq_zero.mp hz)
    · intro u
      have hm : u * (r (q u))⁻¹ ∈ Subgroup.zpowers ε := by
        apply (QuotientGroup.eq_one_iff _).mp
        change q (u * (r (q u))⁻¹) = 1
        rw [map_mul,map_inv,hr,mul_inv_cancel]
      obtain ⟨n,hn⟩ := Subgroup.mem_zpowers_iff.mp hm
      refine ⟨(q u,n),?_⟩
      change ε^n * r (q u) = u
      rw [hn, mul_assoc, inv_mul_cancel,mul_one]
  refine ⟨Equiv.ofBijective f hf,fun h n => ?_⟩
  change ε^n * r h = ε^n * (ε^(0:ℤ) * r h)
  rw [zpow_zero,one_mul]

set_option maxHeartbeats 550000 in
lemma rt_orbit {F : Subfield ℂ} [NumberField F] (I : Ideal (𝓞 F)) (hI : I ≠ 0)
    (ε : (𝓞 F)ˣ) (he : ∀ n : ℤ, ε^n = 1 → n = 0) :
    let H := (𝓞 F)ˣ ⧸ Subgroup.zpowers ε
    ∃ e : (RTGen I × H) × ℤ ≃ {x : I // (x : 𝓞 F) ≠ 0},
      (∀ p, Ideal.span {((e (p,0)).val : 𝓞 F)} = p.1.val.val * I) ∧
      (∀ p n, ((e (p,n)).val : 𝓞 F) = (ε^n).val * ((e (p,0)).val : 𝓞 F)) := by
  let H := (𝓞 F)ˣ ⧸ Subgroup.zpowers ε
  obtain ⟨u,hu⟩ := rt_unit_orbit ε he
  have hgen (J : RTGen I) : ∃ x : 𝓞 F, x ≠ 0 ∧ Ideal.span {x} = J.val.val * I := by
    obtain ⟨x,hx⟩ := (Submodule.isPrincipal_iff _).mp J.property
    change J.val.val * I = Ideal.span {x} at hx
    refine ⟨x,fun h => ?_,hx.symm⟩
    exact mul_ne_zero (nonZeroDivisors.ne_zero J.val.property) hI
      (hx.trans ((Ideal.span_singleton_eq_bot.mpr h).trans Ideal.zero_eq_bot.symm))
  choose a ha hspan using hgen
  have hmem (J : RTGen I) : a J ∈ I := by
    rw [← Ideal.span_singleton_le_iff_mem,hspan]
    exact Ideal.mul_le_right
  let f : (RTGen I × H) × ℤ → {x : I // (x : 𝓞 F) ≠ 0} := fun p =>
    ⟨⟨(u (p.1.2,p.2)).val * a p.1.1, I.mul_mem_left _ (hmem p.1.1)⟩,
      mul_ne_zero (u (p.1.2,p.2)).ne_zero (ha p.1.1)⟩
  have hs (p : (RTGen I × H) × ℤ) :
      Ideal.span {((f p).val : 𝓞 F)} = p.1.1.val.val * I :=
    (Ideal.span_singleton_mul_left_unit (u (p.1.2,p.2)).isUnit (a p.1.1)).trans (hspan _)
  have hf : Function.Bijective f := by
    constructor
    · rintro ⟨⟨J,h⟩,n⟩ ⟨⟨K,k⟩,m⟩ hfk
      have hJK : J = K := by
        apply Subtype.ext
        apply Subtype.ext
        apply mul_right_cancel₀ hI
        exact (hs ((J,h),n)).symm.trans (by rw [hfk]; exact hs ((K,k),m))
      subst K
      have hv : (u (h,n)).val * a J = (u (k,m)).val * a J :=
        congrArg (fun x : {x : I // (x : 𝓞 F) ≠ 0} => (x.val : 𝓞 F)) hfk
      have hup : (h,n) = (k,m) := u.injective (Units.ext (mul_right_cancel₀ (ha J) hv))
      exact congrArg (fun p : H × ℤ => ((J,p.1),p.2)) hup
    · intro y
      let x : 𝓞 F := y.val
      have hd : I ∣ Ideal.span {x} :=
        Ideal.dvd_iff_le.mpr ((Ideal.span_singleton_le_iff_mem _).mpr y.val.property)
      obtain ⟨J,hJ⟩ := hd
      have hJ' : J * I = Ideal.span {x} := (mul_comm J I).trans hJ.symm
      have hj : J ≠ 0 := by
        intro h
        apply y.property
        exact Ideal.span_singleton_eq_bot.mp (hJ'.symm.trans (by rw [h,zero_mul,Ideal.zero_eq_bot]))
      let j : RTGen I := ⟨⟨J,mem_nonZeroDivisors_iff_ne_zero.mpr hj⟩,
        (Submodule.isPrincipal_iff _).mpr ⟨x,hJ'⟩⟩
      obtain ⟨v,hv⟩ := Ideal.span_singleton_eq_span_singleton.mp ((hspan j).trans hJ')
      obtain ⟨⟨k,m⟩,hk⟩ := u.surjective v
      refine ⟨((j,k),m),Subtype.ext (Subtype.ext ?_)⟩
      change (u (k,m)).val * a j = x
      rw [hk,mul_comm]
      exact hv
  refine ⟨Equiv.ofBijective f hf,fun p => hs (p,0),fun p n => ?_⟩
  change (u (p.2,n)).val * a p.1 = (ε^n).val * ((u (p.2,0)).val * a p.1)
  rw [hu p.2 n,Units.val_mul,mul_assoc]

/-! ## Summability of the ideal series -/

private lemma rt_pseries (K : Type) [Field K] [NumberField K] (s : ℝ) (hs : 1 < s) :
    Summable (fun I : Ideal (𝓞 K) => (Ideal.absNorm I : ℝ) ^ (-s)) := by
  let C := fun n : ℕ => (Nat.card {I : Ideal (𝓞 K) // Ideal.absNorm I = n} : ℝ)
  have hC (n : ℕ) : 0 ≤ C n := Nat.cast_nonneg _
  have hlim : Tendsto (fun n : ℕ => (∑ k ∈ Finset.Icc 1 n, C k) / (n : ℝ)) atTop
      (𝓝 (dedekindZeta_residue K)) := by
    refine ((NumberField.Ideal.tendsto_norm_le_div_atTop₀ K).comp
      tendsto_natCast_atTop_atTop).congr fun n => ?_
    simp only [C, Function.comp_apply, Nat.cast_le, ← Nat.cast_sum]
    congr
    rw [← add_left_inj 1, ← Ideal.card_norm_le_eq_card_norm_le_add_one,
      show Finset.Icc 1 n = Finset.Ioc 0 n from Finset.Icc_succ_left_eq_Ioc _ _,
      show 1 = Nat.card {I : Ideal (𝓞 K) // Ideal.absNorm I = 0} by
        simp [Ideal.absNorm_eq_zero_iff],
      Finset.sum_Ioc_add_eq_sum_Icc n.zero_le,
      ← Finset.card_preimage_eq_sum_card_image_eq (fun k _ => Ideal.finite_setOfPred_absNorm_eq k)]
    simp [Set.coe_eq_subtype]
  have hL : LSeriesSummable (fun n => (C n : ℂ)) (s : ℂ) := by
    refine LSeriesSummable_of_sum_norm_bigO_and_nonneg ?_ hC zero_le_one hs
    exact Asymptotics.isBigO_atTop_natCast_rpow_of_tendsto_div_rpow
      (a := dedekindZeta_residue K) (by simpa using hlim)
  unfold LSeriesSummable at hL
  let F := fun I : Ideal (𝓞 K) => (Ideal.absNorm I : ℝ) ^ (-s)
  have hF : Summable F := by
    refine (summable_partition (f := F)
      (s := fun n : ℕ => {I : Ideal (𝓞 K) | Ideal.absNorm I = n})
      (fun I => Real.rpow_nonneg (Nat.cast_nonneg _) _)
      (fun I => ⟨Ideal.absNorm I, rfl, fun _ hn => Eq.symm hn⟩)).2 ⟨?_, ?_⟩
    · intro n
      letI : Finite {I : Ideal (𝓞 K) | Ideal.absNorm I = n} :=
        Ideal.finite_setOfPred_absNorm_eq n
      exact Summable.of_finite
    · refine hL.norm.congr fun n => ?_
      letI : Finite {I : Ideal (𝓞 K) | Ideal.absNorm I = n} :=
        Ideal.finite_setOfPred_absNorm_eq n
      trans (∑' _ : {I : Ideal (𝓞 K) // Ideal.absNorm I = n}, (n : ℝ) ^ (-s))
      · rw [LSeries.norm_term_eq, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hC n),
          Complex.ofReal_re, tsum_const, nsmul_eq_mul, Real.rpow_neg (Nat.cast_nonneg n)]
        by_cases hn : n = 0
        · simp [hn, Real.zero_rpow (show s ≠ 0 from (zero_lt_one.trans hs).ne')]
        · simp only [if_neg hn, div_eq_mul_inv, C]
      · refine tsum_congr fun I => ?_
        change (n : ℝ) ^ (-s) = (Ideal.absNorm I.1 : ℝ) ^ (-s)
        rw [I.2]
  exact hF

section IdealSeries

variable {F : Subfield ℂ} [NumberField F] (χ : Ideal (𝓞 F) → ℂ)

private lemma rt_majorant (h0 : χ ⊥ = 0) (hb : ∀ J, ‖χ J‖ ≤ 1)
    {t : ℝ} (ht : 0 < t) :
    ∃ D : Ideal (𝓞 F) → ℝ, Summable D ∧ ∀ (J : Ideal (𝓞 F)) (z : ℂ), t ≤ z.im →
      ‖χ J * Complex.exp (2 * (Real.pi : ℂ) * Complex.I * z *
        (Ideal.absNorm J : ℂ))‖ ≤ D J := by
  let u := Real.pi * t
  have hu : 0 < u := mul_pos Real.pi_pos ht
  refine ⟨_, (rt_pseries F 2 (by norm_num)).mul_left ((u^2)⁻¹), ?_⟩
  intro J z hz
  change _ ≤ (u^2)⁻¹ * (Ideal.absNorm J : ℝ) ^ (-(2 : ℝ))
  rw [Real.rpow_neg (Nat.cast_nonneg _), Real.rpow_two]
  by_cases hJ : J = ⊥
  · rw [hJ, h0, zero_mul, norm_zero]
    positivity
  let x := (Ideal.absNorm J : ℝ)
  have hx : 0 < x := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (mt Ideal.absNorm_eq_zero_iff.mp hJ))
  have he : (2 * (Real.pi : ℂ) * Complex.I * z * (Ideal.absNorm J : ℂ)).re =
      -(2 * Real.pi * z.im * x) := by
    simp [x, Complex.mul_re, Complex.mul_im] <;> ring
  rw [norm_mul, Complex.norm_exp, he]
  calc
    _ ≤ 1 * Real.exp (-(2 * Real.pi * z.im * x)) :=
      mul_le_mul_of_nonneg_right (hb J) (Real.exp_pos _).le
    _ ≤ Real.exp (-(u*x + u*x)) := by
      rw [one_mul, Real.exp_le_exp, neg_le_neg_iff]
      rw [show u*x + u*x = 2 * Real.pi * t * x by unfold u; ring]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hz (by positivity)) hx.le
    _ ≤ _ := by
      rw [Real.exp_neg, Real.exp_add, ← mul_inv, ← mul_pow]
      have ha : u*x ≤ Real.exp (u*x) := by linarith [Real.add_one_le_exp (u*x)]
      apply inv_anti₀ (by positivity)
      rw [sq]
      exact mul_self_le_mul_self (mul_pos hu hx).le ha

lemma rt_summable (h0 : χ ⊥ = 0) (hb : ∀ J, ‖χ J‖ ≤ 1) (τ : ℍ) :
    Summable (fun J : Ideal (𝓞 F) => χ J * Complex.exp
      (2 * (Real.pi : ℂ) * Complex.I * (τ : ℂ) * (Ideal.absNorm J : ℂ))) := by
  obtain ⟨D,hD,hb'⟩ := rt_majorant χ h0 hb τ.im_pos
  exact hD.of_norm_bounded fun J => hb' J τ le_rfl

end IdealSeries

/-! ## Grouping ideals by their class -/

section Classes
variable {F : Subfield ℂ} [NumberField F]

def rtTerm (χ : Ideal (𝓞 F) → ℂ) (τ : ℍ) (J : Ideal (𝓞 F)) : ℂ :=
  χ J * rtPhase τ (Ideal.absNorm J)

def rtClass (χ : Ideal (𝓞 F) → ℂ) (I : Ideal (𝓞 F)) (τ : ℍ) : ℂ :=
  ∑' J : RTGen I, rtTerm χ τ J.val.val

lemma rt_terms {χ : Ideal (𝓞 F) → ℂ} (h0 : χ ⊥ = 0) (hb : ∀ J, ‖χ J‖ ≤ 1) (τ : ℍ) :
    Summable (rtTerm χ τ) ∧ rtSeries χ τ = ∑' J : (Ideal (𝓞 F))⁰, rtTerm χ τ J.val := by
  have he (J : Ideal (𝓞 F)) : rtTerm χ τ J =
      χ J * Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (τ : ℂ) * (Ideal.absNorm J : ℂ)) := by
    rw [rtTerm,rtPhase,Complex.ofReal_natCast]
  constructor
  · simp only [show rtTerm χ τ = _ from funext he]
    exact rt_summable χ h0 hb τ
  · have hz : Function.support (rtTerm χ τ) ⊆ (↑((Ideal (𝓞 F))⁰) : Set (Ideal (𝓞 F))) := by
      intro I hI
      apply mem_nonZeroDivisors_of_ne_zero
      intro h
      apply hI
      rw [h,Ideal.zero_eq_bot,rtTerm,h0,zero_mul]
    exact (tsum_congr (fun J => (he J).symm)).trans (tsum_subtype_eq_of_support_subset hz).symm

lemma rt_sum_classes {χ : Ideal (𝓞 F) → ℂ} (h0 : χ ⊥ = 0) (hb : ∀ J, ‖χ J‖ ≤ 1)
    {ι : Type} [Fintype ι] (e : ι ≃ ClassGroup (𝓞 F))
    (A : ι → (Ideal (𝓞 F))⁰) (ha : ∀ i, ClassGroup.mk0 (A i) = e i)
    (τ : ℍ) : rtSeries χ τ = ∑ i, rtClass χ (A i).val τ := by
  obtain ⟨hst,he⟩ := rt_terms h0 hb τ
  let f := fun J : (Ideal (𝓞 F))⁰ => rtTerm χ τ J.1
  let S (i : ι) := {J : (Ideal (𝓞 F))⁰ | Submodule.IsPrincipal (J.val*(A i).val)}
  have hs : Summable f := hst.comp_injective Subtype.val_injective
  have hcl (i : ι) (J : (Ideal (𝓞 F))⁰) : J ∈ S i ↔ e i = (ClassGroup.mk0 J)⁻¹ := by
    change Submodule.IsPrincipal (J*A i : (Ideal (𝓞 F))⁰).val ↔ _
    rw [← ClassGroup.mk0_eq_one_iff (J*A i).property,map_mul,ha]
    exact mul_eq_one_iff_inv_eq.trans eq_comm
  have hsum (i : ι) : rtClass χ (A i).val τ = ∑' J, (S i).indicator f J := tsum_subtype (S i) f
  simp only [hsum,he]
  rw [← Summable.tsum_finsetSum (f := fun i => (S i).indicator f) (fun i _ => hs.indicator (S i))]
  refine tsum_congr fun J => ?_
  let j := e.symm (ClassGroup.mk0 J)⁻¹
  have hj : J ∈ S j := (hcl j J).mpr (e.apply_symm_apply _)
  rw [Finset.sum_eq_single_of_mem j (Finset.mem_univ _), Set.indicator_of_mem hj]
  · exact fun i _ hne => Set.indicator_of_notMem
      (fun hi => hne (e.injective (((hcl i J).mp hi).trans ((hcl j J).mp hj).symm))) _

end Classes

/-! ## The two scaled embeddings -/

section EmbeddingCoordinates
variable {F : Subfield ℂ} [NumberField F]

def rtX (u : F →+* ℝ) (I : Ideal (𝓞 F)) (x : I) : ℝ :=
  u ((x : 𝓞 F) : F) / Real.sqrt (Ideal.absNorm I)

lemma rt_x_ne (u : F →+* ℝ) (I : Ideal (𝓞 F)) (hi : I ≠ 0)
    (x : I) (hx : (x : 𝓞 F) ≠ 0) : rtX u I x ≠ 0 := by
  have hd : 0 < (Ideal.absNorm I : ℝ) := Nat.cast_pos.mpr
    (Nat.pos_of_ne_zero (mt Ideal.absNorm_eq_zero_iff.mp hi))
  exact div_ne_zero ((map_ne_zero_iff u u.injective).mpr (fun h => hx (RingOfIntegers.ext h)))
    (Real.sqrt_pos.mpr hd).ne'

lemma rt_x_sign (u : F →+* ℝ) (I : Ideal (𝓞 F)) (hi : I ≠ 0) (x : I) :
    rtSign (rtX u I x) = rtSign (u ((x : 𝓞 F) : F)) := by
  have hd : 0 < (Ideal.absNorm I : ℝ) := Nat.cast_pos.mpr
    (Nat.pos_of_ne_zero (mt Ideal.absNorm_eq_zero_iff.mp hi))
  unfold rtSign rtX
  exact if_congr (by rw [lt_div_iff₀ (Real.sqrt_pos.mpr hd), zero_mul]) rfl rfl

lemma rt_x_norm (u v : F →+* ℝ) (I : Ideal (𝓞 F)) (hi : I ≠ 0)
    (hn : ∀ y : 𝓞 F, (Algebra.norm ℤ y : ℝ) = u y * v y)
    (J : Ideal (𝓞 F)) (x : I) (he : Ideal.span {(x : 𝓞 F)} = J*I) :
    |rtX u I x * rtX v I x| = (Ideal.absNorm J : ℝ) := by
  have hd : 0 < (Ideal.absNorm I : ℝ) := Nat.cast_pos.mpr
    (Nat.pos_of_ne_zero (mt Ideal.absNorm_eq_zero_iff.mp hi))
  have hx : |(Algebra.norm ℤ (x : 𝓞 F) : ℝ)| = (Ideal.absNorm J : ℝ) * (Ideal.absNorm I : ℝ) := by
    rw [← Int.cast_abs,← Nat.cast_natAbs, ← Ideal.absNorm_span_singleton,he,map_mul,Nat.cast_mul]
  rw [rtX,rtX,div_mul_div_comm,← hn, Real.mul_self_sqrt hd.le,abs_div,abs_of_pos hd,hx,
    mul_div_cancel_right₀ _ hd.ne']

lemma rt_exp_zpow (n : ℤ) (T : ℝ) : Real.exp ((n:ℝ)*T) = Real.exp T ^ n := by
  cases n with
  | ofNat k => rw [Int.ofNat_eq_natCast,Int.cast_natCast,Real.exp_nat_mul,zpow_natCast]
  | negSucc k =>
    rw [show Int.negSucc k = -((k+1 : ℕ) : ℤ) by omega,Int.cast_neg,Int.cast_natCast,neg_mul,Real.exp_neg,Real.exp_nat_mul,
      zpow_neg,zpow_natCast]

lemma rt_x_shift (u : F →+* ℝ) (I : Ideal (𝓞 F)) (x y : I)
    (ε : (𝓞 F)ˣ) (n : ℤ) (T : ℝ) (hε : u (ε : F) = Real.exp T)
    (he : (y : 𝓞 F) = (ε^n).val * (x : 𝓞 F)) :
    rtX u I y = rtX u I x * Real.exp ((n:ℝ)*T) := by
  unfold rtX
  rw [he]
  change u (((ε^n : (𝓞 F)ˣ) : F) * ((x : 𝓞 F) : F)) / _ = _
  rw [NumberField.Units.coe_zpow,map_mul,map_zpow₀,hε,rt_exp_zpow]
  ring

end EmbeddingCoordinates

section IdealTerms
variable {F : Subfield ℂ} [NumberField F] {χ : Ideal (𝓞 F) → ℂ} {I : Ideal (𝓞 F)}

lemma rt_term_at (u v : F →+* ℝ) (hi : I ≠ 0)
    (hm : ∀ J L, χ (J * L) = χ J * χ L)
    (hn : ∀ y : 𝓞 F, (Algebra.norm ℤ y : ℝ) = u y * v y)
    (J : Ideal (𝓞 F)) (x : I) (he : Ideal.span {(x : 𝓞 F)} = J*I) (τ : ℍ) :
    rtWeight v χ x * (rtSign (rtX v I x) * rtPhase τ |rtX u I x * rtX v I x|) =
      χ I * rtTerm χ τ J := by
  rw [rtWeight,he,hm,rt_x_norm u v I hi hn J x he,rt_x_sign v I hi x,rtTerm]
  rw [show ∀ s a b c : ℂ, s * (a*b) * (s*c) = s*s * (b*(a*c)) from by intros; ring,
      rt_sign_square,one_mul]

lemma rt_finite_terms (χ : Ideal (𝓞 F) → ℂ) (h0 : χ ⊥ = 0) (hb : ∀ J, ‖χ J‖ ≤ 1)
    (I : Ideal (𝓞 F)) (H : Type) [Finite H] (τ : ℍ) :
    let f := fun p : RTGen I × H => χ I * rtTerm χ τ p.1.val.val
    Summable f ∧ (∑' p, f p) = (Nat.card H : ℂ) * χ I * rtClass χ I τ := by
  intro f
  letI : Fintype H := Fintype.ofFinite H
  have ht : Summable (fun J : RTGen I => rtTerm χ τ J.val.val) :=
    (rt_terms h0 hb τ).1.comp_injective
      (Subtype.val_injective.comp Subtype.val_injective)
  have hs : Summable (fun p : RTGen I × H => ‖f p‖) := by
    rw [summable_prod_of_nonneg (fun _ => norm_nonneg _)]
    refine ⟨fun _ => summable_of_ne_finset_zero (s := Finset.univ) (by simp),?_⟩
    have he (J : RTGen I) : (∑' h : H, ‖f (J,h)‖) =
        (Fintype.card H : ℝ) * ‖χ I * rtTerm χ τ J.val.val‖ := by
      rw [tsum_fintype]
      simp only [f,Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
    exact (((ht.mul_left (χ I)).norm).mul_left _).congr fun J => (he J).symm
  refine ⟨hs.of_norm,?_⟩
  rw [(show Summable f from hs.of_norm).tsum_prod,rtClass, ← tsum_mul_left]
  refine tsum_congr fun J => ?_
  rw [tsum_fintype,Nat.card_eq_fintype_card]
  simp only [f,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,mul_assoc]

end IdealTerms

/-! ## Unfolding one ideal class -/

set_option maxHeartbeats 1000000 in
lemma rt_class_unfold {F : Subfield ℂ} [NumberField F]
    {χ : Ideal (𝓞 F) → ℂ} (h0 : χ ⊥ = 0) (hb : ∀ J, ‖χ J‖ ≤ 1)
    (hm : ∀ J L, χ (J * L) = χ J * χ L)
    (u v : F →+* ℝ) (hn : ∀ y : 𝓞 F, (Algebra.norm ℤ y : ℝ) = u y * v y)
    (I : Ideal (𝓞 F)) (hI : I ≠ 0)
    (ε : (𝓞 F)ˣ) (he : ∀ n : ℤ, ε^n = 1 → n = 0) [Finite ((𝓞 F)ˣ ⧸ Subgroup.zpowers ε)]
    (T : ℝ) (hT : 0 < T) (hu : u (ε : F) = Real.exp T) (hv : v (ε : F) = Real.exp (-T))
    {ρ V : Type} [Fintype ρ] [Countable V] (e : ρ × V ≃ I) (τ : ℍ) :
    let S (a : ℝ) := ∑ r, ∫ t in (0:ℝ)..T, ∑' j, rtWeight v χ (e (r,j)) *
      rtKernel (a * rtX u I (e (r,j))) (rtX v I (e (r,j))) t τ
    S 1 + S (-1) = (Nat.card ((𝓞 F)ˣ ⧸ Subgroup.zpowers ε) : ℂ) * χ I * rtClass χ I τ := by
  let H := (𝓞 F)ˣ ⧸ Subgroup.zpowers ε
  let κ := RTGen I × H
  obtain ⟨o,ho,hshift⟩ := rt_orbit I hI ε he
  let j (p : κ × ℤ) : I := (o p).val
  let W (x : I) := rtWeight v χ x
  have hj : Function.Injective j := Subtype.val_injective.comp o.injective
  have hz (x : I) (hx : x ∉ Set.range j) : W x = 0 := by
    have h : (x : 𝓞 F) = 0 := by
      by_contra h
      exact hx ⟨o.symm ⟨x,h⟩, congrArg Subtype.val (o.apply_symm_apply _)⟩
    unfold W
    rw [h,rtWeight,Ideal.span_singleton_zero,h0,mul_zero]
  have hx (p : κ) : rtX u I (j (p,0)) ≠ 0 := rt_x_ne u I hI _ (o (p,0)).property
  have hy (p : κ) : rtX v I (j (p,0)) ≠ 0 := rt_x_ne v I hI _ (o (p,0)).property
  have ht (p : κ) (n : ℤ) : rtX u I (j (p,n)) = rtX u I (j (p,0)) * Real.exp ((n:ℝ)*T) :=
    rt_x_shift u I _ _ ε n T hu (hshift p n)
  have hk (p : κ) (n : ℤ) : rtX v I (j (p,n)) = rtX v I (j (p,0)) * Real.exp (-((n:ℝ)*T)) := by
    rw [← mul_neg]
    exact rt_x_shift v I _ _ ε n (-T) hv (hshift p n)
  have hw (p : κ) (n : ℤ) : W (j (p,n)) = W (j (p,0)) := by
    have hsign : rtSign (rtX v I (j (p,n))) = rtSign (rtX v I (j (p,0))) := by
      rw [hk]
      exact if_congr (mul_pos_iff_of_pos_right (Real.exp_pos _)) rfl rfl
    rw [rt_x_sign v I hI,rt_x_sign v I hI] at hsign
    have hq : Ideal.span {(j (p,n) : 𝓞 F)} = Ideal.span {(j (p,0) : 𝓞 F)} := by
      have h : (j (p,n) : 𝓞 F) = (ε^n).val * (j (p,0) : 𝓞 F) := hshift p n
      rw [h, ← Ideal.span_singleton_mul_span_singleton, Ideal.span_singleton_eq_top.mpr
        (ε^n).isUnit, ← Ideal.one_eq_top, one_mul]
    unfold W rtWeight
    rw [hsign,hq]
  have ha (p : κ) : W (j (p,0)) * (rtSign (rtX v I (j (p,0))) *
      rtPhase τ |rtX u I (j (p,0)) * rtX v I (j (p,0))|) =
      χ I * rtTerm χ τ p.1.val.val := rt_term_at u v hI hm hn _ _ (ho p) τ
  obtain ⟨hs,hs'⟩ := rt_finite_terms χ h0 hb I H τ
  have hnorm (x : ℝ) : ‖rtSign x‖ = 1 := by unfold rtSign; split <;> simp
  refine (rt_unfold T hT e j hj _ _ W τ hz hx hy hw ht hk ?_).trans ((tsum_congr ha).trans hs')
  exact hs.norm.congr fun p => by rw [← ha p,norm_mul,norm_mul,hnorm,one_mul]

/-! ## Real quadratic fields -/

private lemma qc_quad_pair (F : Subfield ℂ) [NumberField F] (σ : F ≃ₐ[ℚ] F)
    (h2 : Module.finrank ℚ F = 2) (hs : σ ≠ 1) :
    F.subtype.toRatAlgHom ≠ F.subtype.toRatAlgHom.comp σ.toAlgHom ∧
      (Finset.univ : Finset (F →ₐ[ℚ] ℂ)) =
        {F.subtype.toRatAlgHom, F.subtype.toRatAlgHom.comp σ.toAlgHom} := by
  have hne : F.subtype.toRatAlgHom ≠ F.subtype.toRatAlgHom.comp σ.toAlgHom := by
    intro he
    apply hs
    apply AlgEquiv.ext
    intro x
    apply F.subtype_injective
    exact DFunLike.congr_fun he.symm x
  refine ⟨hne, (Finset.eq_of_subset_of_card_le (Finset.subset_univ _) ?_).symm⟩
  exact le_of_eq (by rw [Finset.card_univ, AlgHom.card, h2, Finset.card_pair hne])

lemma qc_quad_norm (F : Subfield ℂ) [NumberField F] (σ : F ≃ₐ[ℚ] F)
    (h2 : Module.finrank ℚ F = 2) (hs : σ ≠ 1) (x : 𝓞 F) :
    (Algebra.norm ℤ x : ℂ) = ((x : F) : ℂ) * (σ (x : F) : ℂ) := by
  obtain ⟨hne, hpair⟩ := qc_quad_pair F σ h2 hs
  have hn := Algebra.norm_eq_prod_embeddings ℚ ℂ (x : F)
  rw [← Algebra.coe_norm_int, map_intCast, hpair, Finset.prod_pair hne] at hn
  exact hn

lemma qc_quad_emb (F : Subfield ℂ) [NumberField F] (σ : F ≃ₐ[ℚ] F)
    (h2 : Module.finrank ℚ F = 2) (hs : σ ≠ 1) (τ : F →+* ℂ) :
    (∀ x : F, τ x = (x : ℂ)) ∨ ∀ x : F, τ x = (σ x : ℂ) := by
  have ht := Finset.mem_univ τ.toRatAlgHom
  rw [(qc_quad_pair F σ h2 hs).2, Finset.mem_insert, Finset.mem_singleton] at ht
  exact ht.imp (fun h x => DFunLike.congr_fun h x) (fun h x => DFunLike.congr_fun h x)

lemma qc_real_places (F : Subfield ℂ) [NumberField F] (σ : F ≃ₐ[ℚ] F)
    (h2 : Module.finrank ℚ F = 2) (hs : σ ≠ 1)
    (h : ∀ x : F, starRingEnd ℂ (x : ℂ) = (x : ℂ)) :
    ∃ τ υ : F →+* ℝ, τ ≠ υ ∧ (∀ x : F, (τ x : ℂ) = (x : ℂ)) ∧
      (∀ x : F, (υ x : ℂ) = (σ x : ℂ)) ∧ ∀ ρ : F →+* ℝ, ρ = τ ∨ ρ = υ := by
  let τ : F →+* ℝ :=
    { toFun := fun x => (x : ℂ).re
      map_zero' := rfl
      map_one' := rfl
      map_add' := fun _ _ => rfl
      map_mul' := fun x y => by
        change ((x : ℂ) * (y : ℂ)).re = _
        rw [Complex.mul_re,Complex.conj_eq_iff_im.mp (h x), zero_mul, sub_zero] }
  let υ := τ.comp σ.toRingEquiv.toRingHom
  have ht (x : F) : (τ x : ℂ) = (x : ℂ) := Complex.conj_eq_iff_re.mp (h x)
  have hu (x : F) : (υ x : ℂ) = (σ x : ℂ) := ht (σ x)
  refine ⟨τ,υ,?_,ht,hu,fun ρ => ?_⟩
  · intro he
    exact hs (AlgEquiv.ext fun x => F.subtype_injective ((hu x).symm.trans (by rw [← he,ht]; rfl)))
  · rcases qc_quad_emb F σ h2 hs (Complex.ofRealHom.comp ρ) with hi | hi
    · exact Or.inl (RingHom.ext fun x => Complex.ofReal_injective ((hi x).trans (ht x).symm))
    · exact Or.inr (RingHom.ext fun x => Complex.ofReal_injective ((hi x).trans (hu x).symm))

lemma qc_real_norm (F : Subfield ℂ) [NumberField F] (σ : F ≃ₐ[ℚ] F)
    (h2 : Module.finrank ℚ F = 2) (hs : σ ≠ 1) (τ υ : F →+* ℝ)
    (ht : ∀ x : F, (τ x : ℂ) = (x : ℂ)) (hu : ∀ x : F, (υ x : ℂ) = (σ x : ℂ))
    (x : 𝓞 F) : (Algebra.norm ℤ x : ℝ) = τ x * υ x := by
  apply Complex.ofReal_injective
  rw [Complex.ofReal_intCast,Complex.ofReal_mul,ht,hu]
  exact qc_quad_norm F σ h2 hs x

/-! ## Writing the norm in a basis of the ideal -/

set_option maxHeartbeats 1200000 in
private lemma rt_integer_basis (F : Subfield ℂ) [NumberField F]
    (hrank : Module.finrank ℚ F = 2) :
    ∃ (b : Module.Basis (Fin 2) ℤ (𝓞 F)) (s t : ℤ),
      NumberField.discr F = s ^ 2 + 4 * t ∧
      ∀ x y : ℤ, Algebra.norm ℤ (x • b 0 + y • b 1) = x ^ 2 + s * x * y - t * y ^ 2 := by
  let b0 := NumberField.RingOfIntegers.basis F
  have hcard : Fintype.card (Module.Free.ChooseBasisIndex ℤ (𝓞 F)) = 2 := by
    rw [← Module.finrank_eq_card_chooseBasisIndex, NumberField.RingOfIntegers.rank, hrank]
  let e : Module.Free.ChooseBasisIndex ℤ (𝓞 F) ≃ Fin 2 := Fintype.equivFinOfCardEq hcard
  let B : Module.Basis (Fin 2) ℤ (𝓞 F) := b0.reindex e
  let r0 : ℤ := B.repr 1 0
  let r1 : ℤ := B.repr 1 1
  have h1_eq : (1 : 𝓞 F) = r0 • B 0 + r1 • B 1 := by
    have hsum := (B.sum_repr 1).symm
    rwa [Fin.sum_univ_two] at hsum
  have hgcd : Int.gcd r0 r1 = 1 := by
    set g : ℕ := Int.gcd r0 r1
    obtain ⟨q0, hq0⟩ := Int.gcd_dvd_left r0 r1
    obtain ⟨q1, hq1⟩ := Int.gcd_dvd_right r0 r1
    let y : 𝓞 F := q0 • B 0 + q1 • B 1
    have h1y : (g : 𝓞 F) * y = 1 := by
      have hsmul : (g : ℤ) • y = 1 := by
        calc
          (g : ℤ) • y = ((g : ℤ) * q0) • B 0 + ((g : ℤ) * q1) • B 1 := by
            simp only [y, smul_add, smul_smul]
          _ = r0 • B 0 + r1 • B 1 := by rw [← hq0, ← hq1]
          _ = 1 := h1_eq.symm
      simpa [zsmul_eq_mul] using hsmul
    have hg_ne : g ≠ 0 := by
      intro h0
      rw [h0, Nat.cast_zero, zero_mul] at h1y
      exact zero_ne_one h1y
    have h1_coe : ((g : ℤ) : F) * (y : F) = 1 := by exact_mod_cast h1y
    have hy_eq : (y : F) = ((g : ℤ) : F)⁻¹ := eq_inv_of_mul_eq_one_right h1_coe
    have hint_inv : IsIntegral ℤ (((g : ℚ)⁻¹ : ℚ)) := by
      have hy_int : IsIntegral ℤ (y : F) := y.2
      rw [hy_eq] at hy_int
      have hmap : algebraMap ℚ F ((g : ℚ)⁻¹) = ((g : ℤ) : F)⁻¹ := by simp [map_inv₀]
      rw [← hmap] at hy_int
      exact (isIntegral_algebraMap_iff (algebraMap ℚ F).injective).mp hy_int
    obtain ⟨k, hk⟩ := IsIntegrallyClosed.isIntegral_iff.mp hint_inv
    have hgk : (g : ℤ) * k = 1 := by
      have hq : ((g : ℤ) : ℚ) * (k : ℚ) = 1 := by
        change (k : ℚ) = (g : ℚ)⁻¹ at hk
        rw [hk, Int.cast_natCast, mul_inv_cancel₀ (Nat.cast_ne_zero.mpr hg_ne)]
      exact_mod_cast hq
    exact Nat.dvd_one.mp (Int.ofNat_dvd.mp ⟨k, hgk.symm⟩)
  have hbez : r0 * Int.gcdA r0 r1 + r1 * Int.gcdB r0 r1 = 1 := by
    have h := Int.gcd_eq_gcd_ab r0 r1
    rw [hgcd, Nat.cast_one] at h
    exact h.symm
  let u : ℤ := -(Int.gcdB r0 r1)
  let v : ℤ := Int.gcdA r0 r1
  have hdet : r0 * v - r1 * u = 1 := by dsimp only [u, v]; linear_combination hbez
  let P : Matrix (Fin 2) (Fin 2) ℤ := !![r0, u; r1, v]
  have hPdet : P.det = 1 := by rw [Matrix.det_fin_two]; simpa [P, mul_comm u r1] using hdet
  let b : Module.Basis (Fin 2) ℤ (𝓞 F) :=
    B.map (Matrix.toLinearEquiv B P (by rw [hPdet]; exact isUnit_one))
  have hb0 : b 0 = 1 := by
    change Matrix.toLin B B P (B 0) = 1
    rw [Matrix.toLin_self, Fin.sum_univ_two]
    exact h1_eq.symm
  let s : ℤ := b.repr ((b 1) ^ 2) 1
  let t : ℤ := b.repr ((b 1) ^ 2) 0
  have hω2 : (b 1) ^ 2 = s • b 1 + t • 1 := by
    have hsum := (b.sum_repr ((b 1) ^ 2)).symm
    rw [Fin.sum_univ_two, hb0, add_comm] at hsum
    exact hsum
  have hentry (x y : ℤ) :
      Algebra.leftMulMatrix b (x • b 0 + y • b 1) = !![x, t * y; y, x + s * y] := by
    let z := x • b 0 + y • b 1
    have hz0 : z * b 0 = x • b 0 + y • b 1 := by
      change z * b 0 = z
      rw [hb0, mul_one]
    have hz1 : z * b 1 = (t * y) • b 0 + (x + s * y) • b 1 := by
      dsimp only [z]
      rw [add_mul, smul_mul_assoc, smul_mul_assoc, hb0, one_mul, ← sq, hω2]
      simp only [zsmul_eq_mul, Int.cast_add, Int.cast_mul]
      ring
    change Algebra.leftMulMatrix b z = _
    ext i j
    simp only [Algebra.leftMulMatrix_apply, Algebra.coe_lmul_eq_mul, LinearMap.toMatrix_apply,
      LinearMap.mul_apply']
    fin_cases i <;> fin_cases j <;> simp
    all_goals
      first | rw [hz0] | rw [hz1]
      rw [map_add, map_smul, map_smul, b.repr_self, b.repr_self]
      simp [Finsupp.single_apply]
  have hnorm : ∀ x y : ℤ, Algebra.norm ℤ (x • b 0 + y • b 1) = x ^ 2 + s * x * y - t * y ^ 2 := by
    intro x y
    rw [Algebra.norm_eq_matrix_det b, hentry, Matrix.det_fin_two_of]
    ring
  have hdiscr : NumberField.discr F = s ^ 2 + 4 * t := by
    have htr (x y : ℤ) : Algebra.trace ℤ (𝓞 F) (x • b 0 + y • b 1) = x + (x + s * y) := by
      rw [Algebra.trace_eq_matrix_trace b, hentry, Matrix.trace_fin_two_of]
    have htr1 : Algebra.trace ℤ (𝓞 F) 1 = 2 := by
      simpa [hb0] using htr 1 0
    have htrω : Algebra.trace ℤ (𝓞 F) (b 1) = s := by
      simpa using htr 0 1
    have htrω2 : Algebra.trace ℤ (𝓞 F) (b 1 * b 1) = s ^ 2 + 2 * t := by
      rw [← sq, hω2, map_add, map_smul, map_smul, htr1, htrω]
      simp only [smul_eq_mul]
      ring
    rw [← NumberField.discr_eq_discr F b, Algebra.discr_def, Matrix.det_fin_two]
    simp only [Algebra.traceMatrix_apply, Algebra.traceForm_apply, hb0, one_mul,
      mul_one, htr1, htrω, htrω2]
    ring
  exact ⟨b, s, t, hdiscr, hnorm⟩

lemma rt_discr_pos (F : Subfield ℂ) [NumberField F] (σ : F ≃ₐ[ℚ] F)
    (hrank : Module.finrank ℚ F = 2)
    (hreal : ∀ x : F, starRingEnd ℂ (x : ℂ) = (x : ℂ)) (hs : σ ≠ 1) :
    0 < NumberField.discr F := by
  have htot : IsTotallyReal F := by
    refine ⟨fun w => ⟨w.embedding, ?_, InfinitePlace.mk_embedding w⟩⟩
    apply ComplexEmbedding.isReal_iff.mpr
    apply RingHom.ext
    intro x
    rw [ComplexEmbedding.conjugate_coe_eq]
    rcases qc_quad_emb F σ hrank hs w.embedding with h | h
    · rw [h, hreal]
    · rw [h, hreal]
  have h := NumberField.sign_discr F
  rw [nrComplexPlaces_eq_zero_iff.mpr htot, pow_zero] at h
  exact Int.sign_eq_one_iff_pos.mp h

set_option maxHeartbeats 1300000 in
lemma rt_basis (F : Subfield ℂ) [NumberField F] (σ : F ≃ₐ[ℚ] F)
    (hrank : Module.finrank ℚ F = 2)
    (hreal : ∀ x : F, starRingEnd ℂ (x : ℂ) = (x : ℂ)) (hs : σ ≠ 1)
    (I : Ideal (𝓞 F)) (hI : I ≠ ⊥) :
    ∃ (B : Module.Basis (Fin 2) ℤ I) (a b c : ℤ),
      b ^ 2 - 4 * a * c = NumberField.discr F ∧ 0 < NumberField.discr F ∧
      ∀ u v : ℤ, Algebra.norm ℤ (u • (B 0 : 𝓞 F) + v • (B 1 : 𝓞 F)) =
        (Ideal.absNorm I : ℤ) * (a * u ^ 2 + b * u * v + c * v ^ 2) := by
  obtain ⟨b, s, t, hdiscr, hnorm⟩ := rt_integer_basis F hrank
  obtain ⟨_, _, B, _⟩ := Ideal.exists_smith_normal_form b I hI
  let e0 : 𝓞 F := B 0
  let e1 : 𝓞 F := B 1
  let N := Ideal.absNorm I
  have hN : 0 < N := Nat.pos_of_ne_zero (mt Ideal.absNorm_eq_zero_iff.mp hI)
  have hnorm_formula : ∀ (x : 𝓞 F),
      Algebra.norm ℤ x = (b.repr x 0) ^ 2 + s * (b.repr x 0) * (b.repr x 1) - t * (b.repr x 1) ^ 2 := by
    intro x
    have hx : x = (b.repr x 0) • b 0 + (b.repr x 1) • b 1 := by
      have := (b.sum_repr x).symm; rwa [Fin.sum_univ_two] at this
    conv_lhs => rw [hx]
    exact hnorm _ _
  have h0 : (N : ℤ) ∣ Algebra.norm ℤ e0 := Ideal.absNorm_dvd_norm_of_mem (B 0).2
  have h1 : (N : ℤ) ∣ Algebra.norm ℤ e1 := Ideal.absNorm_dvd_norm_of_mem (B 1).2
  have h01 : (N : ℤ) ∣ Algebra.norm ℤ (e0 + e1) :=
    Ideal.absNorm_dvd_norm_of_mem (I.add_mem (B 0).2 (B 1).2)
  have hm : (N : ℤ) ∣ Algebra.norm ℤ (e0 + e1) - Algebra.norm ℤ e0 - Algebra.norm ℤ e1 :=
    dvd_sub (dvd_sub h01 h0) h1
  obtain ⟨a, ha_mul⟩ := h0
  obtain ⟨c, hc_mul⟩ := h1
  obtain ⟨bc, hbc_mul⟩ := hm
  refine ⟨B, a, bc, c, ?_, rt_discr_pos F σ hrank hreal hs, ?_⟩
  · have hdet_abs : (b.det ((↑) ∘ B)).natAbs = N := Ideal.natAbs_det_basis_change b I B
    have hdet_sq : (b.det ((↑) ∘ B)) ^ 2 = (N : ℤ) ^ 2 := by
      rw [← Int.natAbs_sq, hdet_abs]
    have hdet_expl : b.det ((↑) ∘ B) =
        b.repr e0 0 * b.repr e1 1 - b.repr e1 0 * b.repr e0 1 := by
      rw [Module.Basis.det_apply, Matrix.det_fin_two]
      simp [Module.Basis.toMatrix_apply, e0, e1]
    have hdisc_mul : (N : ℤ) ^ 2 * (bc ^ 2 - 4 * a * c) =
        (b.det ((↑) ∘ B)) ^ 2 * (s ^ 2 + 4 * t) := by
      have h1 : (N : ℤ) ^ 2 * (bc ^ 2 - 4 * a * c) =
          ((N : ℤ) * bc) ^ 2 - 4 * ((N : ℤ) * a) * ((N : ℤ) * c) := by ring
      rw [h1, ← hbc_mul, ← ha_mul, ← hc_mul, hdet_expl,
        hnorm_formula (e0 + e1), hnorm_formula e0, hnorm_formula e1]
      simp only [map_add, Finsupp.coe_add, Pi.add_apply]
      ring
    rw [hdet_sq, ← hdiscr] at hdisc_mul
    have hNA2_ne : (N : ℤ) ^ 2 ≠ 0 := pow_ne_zero 2 (Nat.cast_ne_zero.mpr hN.ne')
    have hdisc_eq : bc ^ 2 - 4 * a * c = discr F := mul_left_cancel₀ hNA2_ne hdisc_mul
    exact hdisc_eq
  · intro u v
    change Algebra.norm ℤ (u • e0 + v • e1) =
      (N : ℤ) * (a * u ^ 2 + bc * u * v + c * v ^ 2)
    symm
    have hlin : (N : ℤ) * (a * u ^ 2 + bc * u * v + c * v ^ 2) =
        ((N : ℤ) * a) * u ^ 2 + ((N : ℤ) * bc) * u * v + ((N : ℤ) * c) * v ^ 2 := by
      ring
    rw [hlin, ← ha_mul, ← hbc_mul, ← hc_mul, hnorm_formula (u • e0 + v • e1),
      hnorm_formula (e0 + e1), hnorm_formula e0, hnorm_formula e1]
    simp only [map_add, map_zsmul, Finsupp.coe_add, Finsupp.coe_smul, Pi.add_apply, Pi.smul_apply,
      smul_eq_mul]
    ring

set_option maxHeartbeats 700000 in
lemma rt_basis_lines (F : Subfield ℂ) [NumberField F] (σ : F ≃ₐ[ℚ] F)
    (hrank : Module.finrank ℚ F = 2)
    (hreal : ∀ x : F, starRingEnd ℂ (x : ℂ) = (x : ℂ)) (hs : σ ≠ 1)
    (I : Ideal (𝓞 F)) (hI : I ≠ ⊥) (basis : Module.Basis (Fin 2) ℤ I) (a b c : ℤ)
    (hnorm : ∀ u v : ℤ, Algebra.norm ℤ (u • (basis 0 : 𝓞 F) + v • (basis 1 : 𝓞 F)) =
      (Ideal.absNorm I : ℤ) * (a * u ^ 2 + b * u * v + c * v ^ 2)) :
    ∃ A B C D : ℝ,
      (∀ x y : ℝ, (A*x+B*y)*(C*x+D*y) = (a : ℝ)*x^2 + b*x*y + c*y^2) ∧
      (∀ u v : ℤ,
        let z := u • (basis 0 : 𝓞 F) + v • (basis 1 : 𝓞 F)
        A*u+B*v = ((z : F) : ℂ).re / Real.sqrt (Ideal.absNorm I) ∧
        C*u+D*v = (σ (z : F) : ℂ).re / Real.sqrt (Ideal.absNorm I)) := by
  obtain ⟨τ,υ,_,ht,hu,_⟩ := qc_real_places F σ hrank hs hreal
  let f := τ.comp (algebraMap (𝓞 F) F)
  let g := υ.comp (algebraMap (𝓞 F) F)
  have hfg (z : 𝓞 F) : f z * g z = (Algebra.norm ℤ z : ℝ) :=
    (qc_real_norm F σ hrank hs τ υ ht hu z).symm
  let e0 : 𝓞 F := basis 0
  let e1 : 𝓞 F := basis 1
  let r := Real.sqrt (Ideal.absNorm I)
  let A := f e0 / r
  let B := f e1 / r
  let C := g e0 / r
  let D := g e1 / r
  have hlin (j : 𝓞 F →+* ℝ) (u v : ℤ) :
      j e0 / r * u + j e1 / r * v = j (u • e0 + v • e1) / r := by
    simp only [zsmul_eq_mul, map_add, map_mul, map_intCast]
    ring
  refine ⟨A,B,C,D,?_,?_⟩
  · have hn : 0 < (Ideal.absNorm I : ℝ) :=
      Nat.cast_pos.mpr (Nat.pos_of_ne_zero (mt Ideal.absNorm_eq_zero_iff.mp hI))
    have hr : r*r = (Ideal.absNorm I : ℝ) := Real.mul_self_sqrt hn.le
    have hq (u v : ℤ) :
        (A*u+B*v)*(C*u+D*v) = (a : ℝ)*(u:ℝ)^2 + b*u*v + c*(v:ℝ)^2 := by
      unfold A B C D
      rw [hlin f, hlin g, div_mul_div_comm, hr, hfg]
      unfold e0 e1
      rw [hnorm]
      push_cast
      exact mul_div_cancel_left₀ _ hn.ne'
    have h10 := hq 1 0
    have h01 := hq 0 1
    have h11 := hq 1 1
    norm_num at h10 h01 h11
    intro x y
    calc
      _ = (A*C)*x^2 + ((A+B)*(C+D) - A*C - B*D)*x*y + (B*D)*y^2 := by ring
      _ = _ := by rw [h10, h01, h11]; ring
  · intro u v z
    have hf : f z = ((z : F) : ℂ).re := by
      simpa only [Complex.ofReal_re] using! congrArg Complex.re (ht (z : F))
    have hg : g z = (σ (z : F) : ℂ).re := by
      simpa only [Complex.ofReal_re] using! congrArg Complex.re (hu (z : F))
    rw [← hf, ← hg]
    exact ⟨hlin f u v, hlin g u v⟩

/-! ## A totally positive unit of infinite order -/

private lemma rt_unit_abs (F : Subfield ℂ) [NumberField F] (σ : F ≃ₐ[ℚ] F)
    (hrank : Module.finrank ℚ F = 2) (hs : σ ≠ 1) (τ υ : F →+* ℝ)
    (ht : ∀ x : F, (τ x : ℂ) = (x : ℂ)) (hu : ∀ x : F, (υ x : ℂ) = (σ x : ℂ))
    (u : (𝓞 F)ˣ) : |τ (u : F)| * |υ (u : F)| = 1 := by
  rw [← abs_mul]
  change |τ (u.val : F) * υ (u.val : F)| = 1
  rw [← qc_real_norm F σ hrank hs τ υ ht hu]
  rcases Int.isUnit_eq_one_or (u.isUnit.map (Algebra.norm ℤ)) with h | h <;>
    rw [h] <;> norm_num

private lemma rt_unit_finite (F : Subfield ℂ) [NumberField F] (σ : F ≃ₐ[ℚ] F)
    (hrank : Module.finrank ℚ F = 2) (hs : σ ≠ 1) (τ υ : F →+* ℝ)
    (ht : ∀ x : F, (τ x : ℂ) = (x : ℂ)) (hu : ∀ x : F, (υ x : ℂ) = (σ x : ℂ))
    (ε : (𝓞 F)ˣ) (he : 1 < τ (ε : F)) : Finite ((𝓞 F)ˣ ⧸ Subgroup.zpowers ε) := by
  let S : Set (𝓞 F)ˣ := {u | 1 ≤ |τ (u : F)| ∧ |τ (u : F)| ≤ τ (ε : F)}
  have hS : S.Finite := by
    refine Set.Finite.of_finite_image ?_ (NumberField.Units.coe_injective F).injOn
    refine (Embeddings.finite_of_norm_le F ℂ (τ (ε : F))).subset ?_
    rintro _ ⟨u,⟨h1,h2⟩,rfl⟩
    refine ⟨u.val.isIntegral_coe,fun φ => ?_⟩
    rcases qc_quad_emb F σ hrank hs φ with h | h
    · rw [h,← ht,Complex.norm_real,Real.norm_eq_abs]
      exact h2
    · rw [h,← hu,Complex.norm_real,Real.norm_eq_abs]
      exact le_trans (le_mul_of_one_le_left (abs_nonneg _) h1)
        ((rt_unit_abs F σ hrank hs τ υ ht hu u).le.trans he.le)
  letI : Finite S := hS.to_subtype
  let q := QuotientGroup.mk' (Subgroup.zpowers ε)
  refine Finite.of_surjective (fun u : S => q u.val) ?_
  intro y
  obtain ⟨u,rfl⟩ := QuotientGroup.mk'_surjective (Subgroup.zpowers ε) y
  have hp : 0 < τ (ε : F) := zero_lt_one.trans he
  have hx : 0 < |τ (u : F)| := abs_pos.mpr
    ((map_ne_zero_iff τ τ.injective).mpr (NumberField.Units.coe_ne_zero u))
  obtain ⟨n,hlo,hhi⟩ := exists_mem_Ico_zpow hx he
  have hm : u * ε^(-n) ∈ S := by
    have hpos : 0 < τ (ε : F)^n := zpow_pos hp _
    have hval : |τ ((u * ε ^ (-n) : (𝓞 F)ˣ) : F)| = |τ (u : F)| / τ (ε : F)^n := by
      rw [NumberField.Units.coe_mul, NumberField.Units.coe_zpow, map_mul, map_zpow₀,
        abs_mul, abs_zpow, abs_of_pos hp, zpow_neg, div_eq_mul_inv]
    change 1 ≤ |τ ((u * ε ^ (-n) : (𝓞 F)ˣ) : F)| ∧
      |τ ((u * ε ^ (-n) : (𝓞 F)ˣ) : F)| ≤ τ (ε : F)
    rw [hval, one_le_div hpos, div_le_iff₀ hpos, mul_comm (τ (ε : F))]
    rw [zpow_add_one₀ hp.ne'] at hhi
    exact ⟨hlo,hhi.le⟩
  have hq : q ε = 1 := (QuotientGroup.eq_one_iff _).mpr (Subgroup.mem_zpowers ε)
  refine ⟨⟨u * ε^(-n),hm⟩,?_⟩
  change q (u * ε^(-n)) = q u
  rw [map_mul,map_zpow,hq,one_zpow]
  exact mul_one (q u)

lemma rt_unit (F : Subfield ℂ) [NumberField F] (σ : F ≃ₐ[ℚ] F)
    (hrank : Module.finrank ℚ F = 2)
    (hreal : ∀ x : F, starRingEnd ℂ (x : ℂ) = x) (hs : σ ≠ 1) :
    ∃ ε : (𝓞 F)ˣ, 1 < (((ε.val : F) : ℂ).re) ∧ 0 < (σ (ε.val : F) : ℂ).re ∧
      Algebra.norm ℤ ε.val = 1 ∧ (∀ n : ℤ, ε^n = 1 → n = 0) ∧
      Finite ((𝓞 F)ˣ ⧸ Subgroup.zpowers ε) := by
  obtain ⟨τ,υ,hne,ht,hu,_⟩ := qc_real_places F σ hrank hs hreal
  let φ (ρ : F →+* ℝ) := InfinitePlace.mk (Complex.ofRealHom.comp ρ)
  have hd : φ υ ≠ φ τ := by
    intro he
    apply hne.symm
    apply RingHom.ext
    intro x
    apply Complex.ofReal_injective
    rcases InfinitePlace.mk_eq_iff.mp he with hh | hh
    · exact DFunLike.congr_fun hh x
    · simpa only [ComplexEmbedding.conjugate_coe_eq, RingHom.comp_apply,
        Complex.ofRealHom_eq_coe, Complex.conj_ofReal] using DFunLike.congr_fun hh x
  obtain ⟨u,h⟩ := NumberField.Units.dirichletUnitTheorem.exists_unit F (φ τ)
  have hv : |υ (u : F)| < 1 := by
    have h' := (Real.log_neg_iff (NumberField.Units.pos_at_place u (φ υ))).mp (h _ hd)
    change ‖(↑(υ (u : F)) : ℂ)‖ < 1 at h'
    rwa [Complex.norm_real,Real.norm_eq_abs] at h'
  let ε := u ^ 2
  have hnorm : Algebra.norm ℤ ε.val = 1 := by
    change Algebra.norm ℤ (u ^ 2).val = 1
    rw [Units.val_pow_eq_pow_val, map_pow]
    rcases Int.isUnit_eq_one_or (u.isUnit.map (Algebra.norm ℤ)) with hh | hh <;>
      rw [hh] <;> norm_num
  have hυ : 0 < υ (ε : F) ∧ υ (ε : F) < 1 := by
    change 0 < υ ((u ^ 2 : (𝓞 F)ˣ) : F) ∧ υ ((u ^ 2 : (𝓞 F)ˣ) : F) < 1
    rw [NumberField.Units.coe_pow, map_pow]
    exact ⟨sq_pos_of_ne_zero ((map_ne_zero_iff υ υ.injective).mpr
      (NumberField.Units.coe_ne_zero u)), (sq_lt_one_iff_abs_lt_one _).mpr hv⟩
  have hτ : 1 < τ (ε : F) := by
    have hm : τ (ε : F) * υ (ε : F) = 1 := by
      have h' := (qc_real_norm F σ hrank hs τ υ ht hu ε.val).symm
      rw [hnorm,Int.cast_one] at h'
      exact h'
    exact (mul_lt_mul_iff_left₀ hυ.1).mp (by rw [one_mul, hm]; exact hυ.2)
  refine ⟨ε,?_,?_,hnorm,?_,rt_unit_finite F σ hrank hs τ υ ht hu ε hτ⟩
  · rw [← ht, Complex.ofReal_re]
    exact hτ
  · rw [← hu, Complex.ofReal_re]
    exact hυ.1
  · intro n hn
    apply (zpow_eq_one_iff_right₀ (zero_le_one.trans hτ.le) hτ.ne').mp
    rw [← map_zpow₀, ← NumberField.Units.coe_zpow, hn, NumberField.Units.coe_one, map_one]

/-! ## Representatives away from the modulus -/

set_option maxHeartbeats 1800000 in
private lemma exists_coprime_class_rep {F : Subfield ℂ} [NumberField F]
    {𝔣 : Ideal (𝓞 F)} (h𝔣 : 𝔣 ≠ ⊥) (hproper : 𝔣 ≠ ⊤) (cl : ClassGroup (𝓞 F)) :
    ∃ (A : Ideal (𝓞 F)) (hA : A ≠ ⊥), IsCoprime A 𝔣 ∧
      ClassGroup.mk0 ⟨A, mem_nonZeroDivisors_of_ne_zero hA⟩ = cl := by
  obtain ⟨B0, hB0⟩ := ClassGroup.mk0_surjective cl⁻¹
  set B : Ideal (𝓞 F) := B0.1
  have hB_ne : B ≠ ⊥ := nonZeroDivisors.coe_ne_zero B0
  have hB𝔣_ne : B * 𝔣 ≠ ⊥ := mul_ne_zero hB_ne h𝔣
  let facs := UniqueFactorizationMonoid.normalizedFactors (B * 𝔣)
  let s : Finset (Ideal (𝓞 F)) := facs.toFinset
  by_cases hs : s.Nonempty
  · have hprime : ∀ P ∈ s, Prime P := fun P hP =>
      UniqueFactorizationMonoid.prime_of_normalized_factor P (Multiset.mem_toFinset.mp hP)
    let e : Ideal (𝓞 F) → ℕ := fun P => Multiset.count P (UniqueFactorizationMonoid.normalizedFactors B)
    have hx_ex : ∀ P : s, ∃ x : 𝓞 F, x ∈ P.1 ^ e P.1 ∧ x ∉ P.1 ^ (e P.1 + 1) := by
      intro P
      have hP := hprime P.1 P.2
      exact Ideal.exists_mem_pow_notMem_pow_succ P.1 hP.ne_zero (mt Ideal.isUnit_iff.mpr hP.not_unit) (e P.1)
    choose x hx_mem hx_nmem using hx_ex
    obtain ⟨y, hy⟩ := IsDedekindDomain.exists_forall_sub_mem_ideal (id : Ideal (𝓞 F) → Ideal (𝓞 F))
      (fun P => e P + 1) hprime (fun _ _ _ _ hne => hne) x
    have hy_ne : y ≠ 0 := by
      intro h0
      obtain ⟨P, hPs⟩ := hs
      have hsub := hy P hPs
      rw [h0, zero_sub] at hsub
      exact hx_nmem ⟨P, hPs⟩ (by simpa using (P ^ (e P + 1)).neg_mem hsub)
    have hy_in_pow : ∀ P ∈ s, y ∈ P ^ e P := by
      intro P hPs
      have hsub := hy P hPs
      have hle : P ^ (e P + 1) ≤ P ^ e P := Ideal.pow_le_pow_right (Nat.le_succ _)
      have h1 : y = (y - x ⟨P, hPs⟩) + x ⟨P, hPs⟩ := by ring
      rw [h1]
      exact (P ^ e P).add_mem (hle hsub) (hx_mem ⟨P, hPs⟩)
    have hy_not_in_succ : ∀ P ∈ s, y ∉ P ^ (e P + 1) := by
      intro P hPs hym
      have hsub := hy P hPs
      have h1 : x ⟨P, hPs⟩ = y - (y - x ⟨P, hPs⟩) := by ring
      apply hx_nmem ⟨P, hPs⟩
      rw [h1]
      exact (P ^ (e P + 1)).sub_mem hym hsub
    have hB_dvd_y : B ∣ Ideal.span {y} := by
      rw [Ideal.dvd_iff_le, Ideal.span_singleton_le_iff_mem]
      have hB_eq : B = (UniqueFactorizationMonoid.normalizedFactors B).prod :=
        (Ideal.prod_normalizedFactors_eq_self hB_ne).symm
      rw [hB_eq]
      -- Each prime factor P of B belongs to s, and y ∈ P ^ e P
      have hsub_fac : ∀ P ∈ (UniqueFactorizationMonoid.normalizedFactors B).toFinset, P ∈ s := by
        intro P hPB
        rw [Multiset.mem_toFinset] at hPB ⊢
        have hP_prime : Prime P := UniqueFactorizationMonoid.prime_of_normalized_factor P hPB
        have hP_dvd : P ∣ B * 𝔣 := dvd_mul_of_dvd_left (UniqueFactorizationMonoid.dvd_of_mem_normalizedFactors hPB) 𝔣
        obtain ⟨Q, hQ_mem, hQ_assoc⟩ := UniqueFactorizationMonoid.exists_mem_normalizedFactors_of_dvd hB𝔣_ne hP_prime.irreducible hP_dvd
        rwa [associated_iff_eq.mp hQ_assoc]
      have hprod_eq : (UniqueFactorizationMonoid.normalizedFactors B).prod =
          ∏ P ∈ (UniqueFactorizationMonoid.normalizedFactors B).toFinset, P ^ e P := by
        rw [← Finset.prod_multiset_count]
      rw [hprod_eq]
      -- In a Dedekind domain, pairwise coprime prime powers have product = inf
      have hcop : Set.Pairwise ((UniqueFactorizationMonoid.normalizedFactors B).toFinset : Set (Ideal (𝓞 F)))
          (fun P Q => IsCoprime (P ^ e P) (Q ^ e Q)) := by
        intro P hP Q hQ hPQ
        have hP' := hprime P (hsub_fac P hP)
        have hQ' := hprime Q (hsub_fac Q hQ)
        have hPm : P.IsMaximal := (Ideal.isPrime_of_prime hP').isMaximal hP'.ne_zero
        have hQm : Q.IsMaximal := (Ideal.isPrime_of_prime hQ').isMaximal hQ'.ne_zero
        exact (Ideal.isCoprime_iff_sup_eq.mpr (hPm.coprime_of_ne hQm hPQ)).pow
      rw [Ideal.prod_eq_iInf_of_pairwise_isCoprime (J := fun P => P ^ e P) hcop]
      simp only [Submodule.mem_iInf]
      intro P hP
      exact hy_in_pow P (hsub_fac P hP)
    obtain ⟨A, hA_eq⟩ := hB_dvd_y
    have hA_ne : A ≠ ⊥ := by
      intro h0
      rw [h0, Ideal.mul_bot] at hA_eq
      exact hy_ne (Ideal.span_singleton_eq_bot.mp hA_eq)
    have hA_cop : IsCoprime A 𝔣 := by
      rw [Ideal.isCoprime_iff_sup_eq]
      by_contra hne_top
      obtain ⟨P, hP_max, hle⟩ := Ideal.exists_le_maximal (A ⊔ 𝔣) hne_top
      have hP_le_A : A ≤ P := le_trans le_sup_left hle
      have hP_le_𝔣 : 𝔣 ≤ P := le_trans le_sup_right hle
      have hP_ne : P ≠ ⊥ := fun h0 => h𝔣 (le_bot_iff.mp (h0 ▸ hP_le_𝔣))
      have hP_prime : Prime P := (Ideal.prime_iff_isPrime hP_ne).mpr hP_max.isPrime
      have hP_dvd_𝔣 : P ∣ 𝔣 := Ideal.dvd_iff_le.mpr hP_le_𝔣
      have hP_dvd_A : P ∣ A := Ideal.dvd_iff_le.mpr hP_le_A
      have hP_dvd_B𝔣 : P ∣ B * 𝔣 := dvd_mul_of_dvd_right hP_dvd_𝔣 B
      obtain ⟨Q, hQ_mem, hQ_assoc⟩ := UniqueFactorizationMonoid.exists_mem_normalizedFactors_of_dvd
        hB𝔣_ne hP_prime.irreducible hP_dvd_B𝔣
      have hP_in_s : P ∈ s := by
        rw [Multiset.mem_toFinset]
        rwa [associated_iff_eq.mp hQ_assoc]
      have hPe_dvd_B : P ^ e P ∣ B := by
        have hd : P ^ e P ∣ (UniqueFactorizationMonoid.normalizedFactors B).prod := by
          dsimp only [e]
          rw [Multiset.pow_count]
          exact Multiset.prod_dvd_prod_of_le (Multiset.filter_le _ _)
        rwa [Ideal.prod_normalizedFactors_eq_self hB_ne] at hd
      have hPe1_dvd_y : P ^ (e P + 1) ∣ Ideal.span {y} := by
        rw [hA_eq, pow_succ]
        exact mul_dvd_mul hPe_dvd_B hP_dvd_A
      have hy_in_succ : y ∈ P ^ (e P + 1) :=
        (Ideal.span_singleton_le_iff_mem _).mp (Ideal.dvd_iff_le.mp hPe1_dvd_y)
      exact hy_not_in_succ P hP_in_s hy_in_succ
    have hcl : ClassGroup.mk0 ⟨A, mem_nonZeroDivisors_of_ne_zero hA_ne⟩ = cl := by
      have hinv : ClassGroup.mk0 ⟨A, mem_nonZeroDivisors_of_ne_zero hA_ne⟩ = (ClassGroup.mk0 B0)⁻¹ := by
        rw [ClassGroup.mk0_eq_mk0_inv_iff]
        exact ⟨y, hy_ne, by rw [mul_comm]; exact hA_eq.symm⟩
      rw [hinv, hB0, inv_inv]
    exact ⟨A, hA_ne, hA_cop, hcl⟩
  · -- s is empty, so B * 𝔣 is a unit, hence B = ⊤ and 𝔣 = ⊤
    have hfacs_empty : facs = 0 := Multiset.toFinset_eq_empty.mp (Finset.not_nonempty_iff_eq_empty.mp hs)
    have hB𝔣_top : B * 𝔣 = ⊤ := by
      rw [← Ideal.prod_normalizedFactors_eq_self hB𝔣_ne]
      change facs.prod = ⊤
      rw [hfacs_empty, Multiset.prod_zero, Ideal.one_eq_top]
    exact (hproper (eq_top_iff.mpr (hB𝔣_top.ge.trans Ideal.mul_le_right))).elim

/-! ## Combining the two forms in each class -/

structure RTDatum (m : ℕ) (Δ : ℤ) (ψ : ℤ → ℂ) where
  a : ℤ
  b : ℤ
  c : ℤ
  A : ℝ
  B : ℝ
  C : ℝ
  D : ℝ
  T : ℝ
  w : ZMod m × ZMod m → ℂ
  disc : b^2 - 4*a*c = Δ
  pos : 0 < Δ
  period : 0 < T
  form : ∀ x y : ℝ, (A*x + B*y)*(C*x + D*y) = (a:ℝ)*x^2 + b*x*y + c*y^2
  scale : ∀ d : ℤ, d ≠ 0 → Int.gcd d m = 1 → ∀ h : ZMod m × ZMod m,
    w ((d : ZMod m)*h.1,(d : ZMod m)*h.2) = ψ d * w h

namespace RTDatum
variable {m : ℕ} {Δ : ℤ} {ψ : ℤ → ℂ} (P : RTDatum m Δ ψ)

def value (h : ZMod m × ZMod m) : ℍ → ℂ :=
  rtPeriod P.A P.B P.C P.D P.T m (rtRes h)

def series [NeZero m] (τ : ℍ) : ℂ := ∑ h : ZMod m × ZMod m, P.w h * P.value h τ

def neg : RTDatum m Δ ψ where
  a := -P.a
  b := -P.b
  c := -P.c
  A := -P.A
  B := -P.B
  C := P.C
  D := P.D
  T := P.T
  w := P.w
  disc := (show (-P.b)^2 - 4*(-P.a)*(-P.c) = P.b^2 - 4*P.a*P.c by ring).trans P.disc
  pos := P.pos
  period := P.period
  form x y := by
    push_cast
    linear_combination -P.form x y
  scale := P.scale

def smul (s : ℂ) : RTDatum m Δ ψ :=
  { P with w := fun h => s * P.w h
           scale := fun d hd hc h => by rw [P.scale d hd hc]; ring }

lemma smul_series [NeZero m] (s : ℂ) (τ : ℍ) : (P.smul s).series τ = s * P.series τ := by
  unfold series
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun h _ => mul_assoc s (P.w h) (P.value h τ)

end RTDatum

def rtCentral {F : Subfield ℂ} [NumberField F] (χ : Ideal (𝓞 F) → ℂ) (d : ℤ) : ℂ :=
  (if 0 < d then 1 else -1) * χ (Ideal.span {(d : 𝓞 F)})

set_option maxHeartbeats 1200000 in
lemma rt_atom (F : Subfield ℂ) [NumberField F] (σ : F ≃ₐ[ℚ] F)
    (hrank : Module.finrank ℚ F = 2) (hreal : ∀ x : F, starRingEnd ℂ (x : ℂ) = (x : ℂ))
    (hs : σ ≠ 1) (u v : F →+* ℝ)
    (hn : ∀ y : 𝓞 F, (Algebra.norm ℤ y : ℝ) = u y * v y)
    (ut : ∀ x : F, (u x : ℂ) = (x : ℂ)) (vt : ∀ x : F, (v x : ℂ) = (σ x : ℂ))
    (ε : (𝓞 F)ˣ) (he : ∀ n : ℤ, ε^n = 1 → n = 0) [Finite ((𝓞 F)ˣ ⧸ Subgroup.zpowers ε)]
    (T : ℝ) (hT : 0 < T) (hu : u (ε : F) = Real.exp T) (hv : v (ε : F) = Real.exp (-T))
    (χ : Ideal (𝓞 F) → ℂ) (h0 : χ ⊥ = 0) (hb : ∀ J, ‖χ J‖ ≤ 1)
    (hm : ∀ J L, χ (J * L) = χ J * χ L) (m : ℕ) [NeZero m]
    (hw : ∀ x y : 𝓞 F, (m : 𝓞 F) ∣ x - y → rtWeight v χ x = rtWeight v χ y)
    (I : Ideal (𝓞 F)) (hi : I ≠ 0) (hc : χ I ≠ 0) :
    ∃ P : RTDatum m (discr F) (rtCentral χ), ∀ τ, rtClass χ I τ = P.series τ + P.neg.series τ := by
  obtain ⟨b,a,q,c,hd,hp,hq⟩ := rt_basis F σ hrank hreal hs I hi
  obtain ⟨A,B,C,D,hac,hxy⟩ := rt_basis_lines F σ hrank hreal hs I hi b a q c hq
  have hlin (p : RTPair) :
      rtLine A B p = rtX u I (rtCoords b p) ∧ rtLine C D p = rtX v I (rtCoords b p) := by
    have ht (x : F) : (x : ℂ).re = u x := by rw [← ut,Complex.ofReal_re]
    have ht' (x : F) : (σ x : ℂ).re = v x := by rw [← vt,Complex.ofReal_re]
    unfold rtX
    rw [rt_coords]
    have h := hxy p.1 p.2
    dsimp only at h
    rw [ht, ht'] at h
    exact h
  let W := rtWeight v χ
  let P : RTDatum m (discr F) (rtCentral χ) :=
    ⟨a,q,c,A,B,C,D,T,rtResidue b W,hd,hp,hT,hac,fun d _ _ =>
      rt_residue_scale b W m hw d _ (rt_weight_scale v h0 hm d)⟩
  let r := (Nat.card ((𝓞 F)ˣ ⧸ Subgroup.zpowers ε) : ℂ) * χ I
  have hr : r ≠ 0 := mul_ne_zero (Nat.cast_ne_zero.mpr Nat.card_pos.ne') hc
  refine ⟨P.smul r⁻¹,fun τ => ?_⟩
  have hs' := rt_class_unfold h0 hb hm u v hn I hi ε he T hT hu hv
    ((ts_pairs m).trans (rtCoords b)) τ
  have hres := rt_residue_sum b W m hw (rtX u I) (rtX v I) A B C D T hlin τ
  have heq : P.series τ + P.neg.series τ = r * rtClass χ I τ := by
    have ha := hres 1
    have hb' := hres (-1)
    simp only [one_mul] at ha
    simp only [neg_one_mul] at hb'
    refine (congrArg₂ (· + ·) ha.symm hb'.symm).trans ?_
    simpa only [one_mul,neg_one_mul] using! hs'
  change _ = (P.smul r⁻¹).series τ + (P.neg.smul r⁻¹).series τ
  rw [RTDatum.smul_series, RTDatum.smul_series, ← mul_add,heq,inv_mul_cancel_left₀ hr]

set_option maxHeartbeats 1400000 in
theorem rt_finish : OMA.R_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H2_R1_H3_R1.H1 := by
  intro F _ σ 𝔣 χ hrank hreal hs σO hf _ _ h0 hm hsupp hroot _ hray m
  letI : NeZero m := ⟨mt Ideal.absNorm_eq_zero_iff.mp hf⟩
  have hproper : 𝔣 ≠ ⊤ := by
    intro h
    obtain ⟨r,hr,he⟩ := hroot ⊥ (by rw [Ideal.isCoprime_iff_sup_eq,h,sup_top_eq])
    rw [h0,zero_pow hr.ne'] at he
    exact zero_ne_one he
  have hb (J : Ideal (𝓞 F)) : ‖χ J‖ ≤ 1 := by
    by_cases hc : IsCoprime J 𝔣
    · obtain ⟨r,hr,he⟩ := hroot J hc
      exact (Complex.norm_eq_one_of_pow_eq_one he hr.ne').le
    · rw [hsupp J hc,norm_zero]
      exact zero_le_one
  obtain ⟨u,v,_,ut,vt,_⟩ := qc_real_places F σ hrank hs hreal
  have hn := qc_real_norm F σ hrank hs u v ut vt
  obtain ⟨ε,hε,_,h1,he,hfin⟩ := rt_unit F σ hrank hreal hs
  letI : Finite ((𝓞 F)ˣ ⧸ Subgroup.zpowers ε) := hfin
  have hu' : 1 < u (ε : F) := by
    rw [← Complex.ofReal_re (u (ε : F)),ut]
    exact hε
  let T := Real.log (u (ε : F))
  have hT : 0 < T := Real.log_pos hu'
  have hu : u (ε : F) = Real.exp T := (Real.exp_log (zero_lt_one.trans hu')).symm
  have hv : v (ε : F) = Real.exp (-T) := by
    have hp : u (ε : F) * v (ε : F) = 1 := (hn ε.val).symm.trans (by rw [h1,Int.cast_one])
    rw [Real.exp_neg,← hu]
    exact (inv_eq_of_mul_eq_one_right hp).symm
  have hr (a : 𝓞 F) (ha : a ≠ 0) (hc : a-1 ∈ 𝔣) :
      χ (Ideal.span {a}) = rtSign (v a) := by
    have hv' : ((σO a : F) : ℂ).re = v a := by
      change (σ (a : F) : ℂ).re = _
      rw [← vt,Complex.ofReal_re]
    rw [hray a ha hc,hv']; rfl
  have hw (x y : 𝓞 F) (hd : (m : 𝓞 F) ∣ x-y) : rtWeight v χ x = rtWeight v χ y :=
    rt_weight_congr v h0 hm hsupp hroot hr hproper
      (Ideal.mem_of_dvd _ hd (Ideal.absNorm_mem 𝔣))
  let G := ClassGroup (𝓞 F)
  letI : Fintype G := Fintype.ofFinite G
  have hrep (i : G) : ∃ I : (Ideal (𝓞 F))⁰, IsCoprime I.val 𝔣 ∧ ClassGroup.mk0 I = i := by
    obtain ⟨I,hI,hc,hcl⟩ := exists_coprime_class_rep hf hproper i
    exact ⟨⟨I,mem_nonZeroDivisors_of_ne_zero hI⟩,hc,hcl⟩
  choose I hc hcl using hrep
  have hχ (i : G) : χ (I i).val ≠ 0 := by
    obtain ⟨r,hr',he'⟩ := hroot _ (hc i)
    intro h
    rw [h,zero_pow hr'.ne'] at he'
    exact zero_ne_one he'
  choose P hP using fun i : G => rt_atom F σ hrank hreal hs u v hn ut vt ε he T hT hu hv
    χ h0 hb hm m hw (I i).val (nonZeroDivisors.ne_zero (I i).property) (hχ i)
  let k := Fintype.card (G × Bool)
  let e : G × Bool ≃ Fin k := Fintype.equivFin _
  let R (p : G × Bool) := if p.2 then (P p.1).neg else P p.1
  let Q := R ∘ e.symm
  refine ⟨k,fun i => (Q i).a,fun i => (Q i).b,fun i => (Q i).c,fun i => (Q i).A,
    fun i => (Q i).B,fun i => (Q i).C,fun i => (Q i).D,fun i => (Q i).T,fun i => (Q i).w,
    fun i => (Q i).value,fun i => ⟨(Q i).disc,(Q i).pos,(Q i).period,(Q i).form⟩,
    fun i => (Q i).scale,fun _ _ _ => rfl,fun τ => ?_⟩
  change rtSeries χ τ = ∑ i, (Q i).series τ
  rw [rt_sum_classes h0 hb (Equiv.refl G) I hcl τ,
    show (∑ i, (Q i).series τ) = ∑ p, (R p).series τ from
      Equiv.sum_comp e.symm (fun p => (R p).series τ),Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [hP i, Fintype.sum_bool]
  exact add_comm _ _

end

end RealHecke

theorem OMA.solution : OMA.R_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H2_R1_H3_R1.H1 := RealHecke.rt_finish

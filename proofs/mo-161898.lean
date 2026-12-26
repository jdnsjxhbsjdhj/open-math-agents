import OMAStatements.S_mo_161898
import Mathlib

open OMA.S_mo_161898

theorem OMA.solution : type_of% @OMA.S_mo_161898.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- (1) Leibniz rule for dbar
    intro f g fx fy gx gy
    unfold dbarOp; ring
  · -- (2) dbar f = 0 for complex-differentiable f
    intro f z hf
    have h1 : HasDerivAt (fun x : ℝ => z + (x : ℂ)) (1 : ℂ) 0 := by
      have hc : HasDerivAt (fun x : ℝ => (x : ℂ)) (1 : ℂ) 0 :=
        Complex.ofRealCLM.hasDerivAt
      simpa using (hasDerivAt_const (0 : ℝ) z).fun_add hc
    have h2 : HasDerivAt (fun y : ℝ => z + (y : ℂ) * Complex.I) Complex.I 0 := by
      have hc : HasDerivAt (fun y : ℝ => (y : ℂ)) (1 : ℂ) 0 :=
        Complex.ofRealCLM.hasDerivAt
      simpa using (hasDerivAt_const (0 : ℝ) z).fun_add (hc.mul_const Complex.I)
    have hf0 : HasDerivAt f (deriv f z) (z + ((0 : ℝ) : ℂ)) := by
      simpa using hf.hasDerivAt
    have hf0' : HasDerivAt f (deriv f z) (z + ((0 : ℝ) : ℂ) * Complex.I) := by
      simpa using hf.hasDerivAt
    have hdx : deriv (fun x : ℝ => f (z + (x : ℂ))) 0 = deriv f z := by
      have h := (hf0.scomp (0 : ℝ) h1).deriv
      change deriv (fun x : ℝ => f (z + (x : ℂ))) 0 = (1 : ℂ) • deriv f z at h
      simpa using h
    have hdy : deriv (fun y : ℝ => f (z + (y : ℂ) * Complex.I)) 0 = Complex.I * deriv f z := by
      have h := (hf0'.scomp (0 : ℝ) h2).deriv
      change deriv (fun y : ℝ => f (z + (y : ℂ) * Complex.I)) 0 = Complex.I • deriv f z at h
      simpa using h
    rw [hdx, hdy]
    unfold dbarOp
    have hI : Complex.I * (Complex.I * deriv f z) = -deriv f z := by
      rw [← mul_assoc, Complex.I_mul_I, neg_one_mul]
    rw [hI]; ring
  · -- (3) 4 * d (dbar u) = u_xx + u_yy when u_xy = u_yx
    intro uxx uxy uyx uyy hcomm
    subst hcomm
    unfold dOp dbarOp
    push_cast
    linear_combination (-(1 : ℂ)) * uyy * Complex.I_sq
  · -- (4) Chain rule for dbar under holomorphic map
    intro ux uy phix phiy hcr
    unfold dbarOp
    rw [hcr]
    apply Complex.ext <;> simp [Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im] <;> ring
  · -- (5) 1D subharmonic (convex) maximum principle
    intro a b u hab hconv x hx
    by_cases heq : a = b
    · subst heq
      have hxa : x = a := le_antisymm hx.2 hx.1
      subst hxa; exact le_max_left _ _
    · have hlt : a < b := lt_of_le_of_ne hab heq
      set t : ℝ := (x - a) / (b - a)
      have hba : 0 < b - a := sub_pos.mpr hlt
      have ht0 : 0 ≤ t := div_nonneg (sub_nonneg.mpr hx.1) hba.le
      have ht1 : 0 ≤ 1 - t := by
        have : t ≤ 1 := (div_le_one hba).mpr (by linarith [hx.2])
        linarith
      have hx_comb : (1 - t) • a + t • b = x := by
        simp only [smul_eq_mul, t]
        field_simp [hba.ne']; ring
      have hcv := hconv.2 ⟨le_rfl, hab⟩ ⟨hab, le_rfl⟩ ht1 ht0 (by ring)
      rw [hx_comb] at hcv
      simp only [smul_eq_mul] at hcv
      have hma : u a ≤ max (u a) (u b) := le_max_left _ _
      have hmb : u b ≤ max (u a) (u b) := le_max_right _ _
      nlinarith
  · -- (6) Delta(x^2 + y^2) = 4
    intro x y
    have h1 : ∀ s : ℝ, deriv (fun t : ℝ => t ^ 2 + y ^ 2) s = 2 * s := fun s => by
      have := ((hasDerivAt_pow 2 s).fun_add (hasDerivAt_const s (y ^ 2))).deriv
      simp [this]
    have h2 : ∀ s : ℝ, deriv (fun t : ℝ => x ^ 2 + t ^ 2) s = 2 * s := fun s => by
      have := ((hasDerivAt_const s (x ^ 2)).fun_add (hasDerivAt_pow 2 s)).deriv
      simp [this]
    simp_rw [h1, h2]
    have hd1 : deriv (fun s : ℝ => 2 * s) x = 2 := by
      simp
    have hd2 : deriv (fun s : ℝ => 2 * s) y = 2 := by
      simp
    rw [hd1, hd2]; norm_num
  · -- (7) Uniform 1D estimate for u' = theta
    intro a b M u theta hab hM h x hx
    have hbd : ∀ z ∈ Set.Icc a x, ‖deriv u z‖ ≤ M := fun z hz => by
      have hzx := h z ⟨hz.1, le_trans hz.2 hx.2⟩
      rw [hzx.1.deriv, Real.norm_eq_abs]; exact hzx.2
    have hmv := Convex.norm_image_sub_le_of_norm_deriv_le
      (fun z hz => (h z ⟨hz.1, le_trans hz.2 hx.2⟩).1.differentiableAt)
      hbd (convex_Icc a x) ⟨le_rfl, hx.1⟩ ⟨hx.1, le_rfl⟩
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hx.1)] at hmv
    exact le_trans hmv (mul_le_mul_of_nonneg_left (by linarith [hx.2]) hM)

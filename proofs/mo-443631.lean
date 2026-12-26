import OMAStatements.S_mo_443631
import Mathlib

open Complex OMA.S_mo_443631 ContinuousAlternatingMap

namespace Aux443631

/-! ### The group -/

noncomputable def act (a b c : GaussianInt) : V ≃ₜ V where
  toFun z := ![z 0 + a, z 1 + b, z 2 + (starRingEnd ℂ) a * z 0 - (starRingEnd ℂ) b * z 1 + c]
  invFun z := ![z 0 - a, z 1 - b, z 2 - (starRingEnd ℂ) a * (z 0 - a) + (starRingEnd ℂ) b * (z 1 - b) - c]
  left_inv z := by ext i; fin_cases i <;> simp <;> ring
  right_inv z := by ext i; fin_cases i <;> simp <;> ring
  continuous_toFun := by
    refine continuous_pi fun i => ?_
    fin_cases i <;> simp <;> fun_prop
  continuous_invFun := by
    refine continuous_pi fun i => ?_
    fin_cases i <;> simp <;> fun_prop

theorem act_apply (a b c : GaussianInt) (z : V) :
    act a b c z = ![z 0 + a, z 1 + b, z 2 + (starRingEnd ℂ) a * z 0 - (starRingEnd ℂ) b * z 1 + c] := rfl

theorem conj_coe (a : GaussianInt) : (starRingEnd ℂ) (a : ℂ) = ((star a : GaussianInt) : ℂ) := by
  exact (GaussianInt.toComplex_star a).symm

noncomputable def G : Subgroup (V ≃ₜ V) where
  carrier := {g | ∃ a b c, g = act a b c}
  one_mem' := ⟨0, 0, 0, by
    ext z i; rw [act_apply]; fin_cases i <;> simp⟩
  mul_mem' := by
    rintro _ _ ⟨a, b, c, rfl⟩ ⟨a', b', c', rfl⟩
    refine ⟨a + a', b + b', c + c' + star a * a' - star b * b', ?_⟩
    ext z i
    change act a b c (act a' b' c' z) i = _
    rw [act_apply, act_apply, act_apply]
    fin_cases i
    · simp; ring
    · simp; ring
    · simp only [Fin.reduceFinMk, Matrix.cons_val, map_add, map_neg, map_mul, map_sub, conj_coe, star_add, star_neg]; push_cast; ring
  inv_mem' := by
    rintro _ ⟨a, b, c, rfl⟩
    refine ⟨-a, -b, -c + star a * a - star b * b, ?_⟩
    ext z i
    change (act a b c).symm z i = _
    rw [act_apply]
    change (![z 0 - a, z 1 - b, z 2 - (starRingEnd ℂ) a * (z 0 - a) + (starRingEnd ℂ) b * (z 1 - b) - c] : V) i = _
    fin_cases i
    · simp; ring
    · simp; ring
    · simp only [Fin.reduceFinMk, Matrix.cons_val, map_add, map_neg, map_mul, map_sub, conj_coe, star_add, star_neg]; push_cast; ring

/-- the derivative of act -/
noncomputable def dact (a b : GaussianInt) : V →L[ℂ] V :=
  ContinuousLinearMap.pi ![ContinuousLinearMap.proj 0, ContinuousLinearMap.proj 1,
    ContinuousLinearMap.proj 2 + (starRingEnd ℂ) (a : ℂ) • ContinuousLinearMap.proj 0
      - (starRingEnd ℂ) (b : ℂ) • ContinuousLinearMap.proj 1]

theorem hasFDerivAt_act (a b c : GaussianInt) (z : V) : HasFDerivAt (act a b c : V → V) (dact a b) z := by
  have h : (act a b c : V → V) = fun z => dact a b z + ![(a : ℂ), b, c] := by
    ext z i; rw [act_apply]; fin_cases i <;> simp [dact]
  rw [h]
  exact (dact a b).hasFDerivAt.add_const _

theorem fderiv_act (a b c : GaussianInt) (z v : V) : fderiv ℝ (act a b c : V → V) z v = dact a b v := by
  rw [((hasFDerivAt_act a b c z).restrictScalars ℝ).fderiv]; rfl

theorem gauss_finite (R : ℝ) : {a : GaussianInt | ‖(a : ℂ)‖ ≤ R}.Finite := by
  refine Set.Finite.subset (s := (fun p : ℤ × ℤ => (⟨p.1, p.2⟩ : GaussianInt)) '' (Set.Icc (-⌈R⌉) ⌈R⌉ ×ˢ Set.Icc (-⌈R⌉) ⌈R⌉))
    (((Set.finite_Icc _ _).prod (Set.finite_Icc _ _)).image _) ?_
  intro a ha
  have h1 : |(a.re : ℝ)| ≤ R := by
    have := (Complex.abs_re_le_norm (a : ℂ)).trans ha
    simpa [GaussianInt.toComplex_def'] using this
  have h2 : |(a.im : ℝ)| ≤ R := by
    have := (Complex.abs_im_le_norm (a : ℂ)).trans ha
    simpa [GaussianInt.toComplex_def'] using this
  have h3 := Int.le_ceil R
  rw [abs_le] at h1 h2
  refine ⟨(a.re, a.im), ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩, rfl⟩ <;>
  · have : (0:ℝ) ≤ 1 := zero_le_one
    simp only
    first
    | (have h : ((-⌈R⌉ : ℤ) : ℝ) ≤ (a.re : ℝ) := by push_cast; linarith
       exact_mod_cast h)
    | (have h : (a.re : ℝ) ≤ (⌈R⌉ : ℝ) := by linarith
       exact_mod_cast h)
    | (have h : ((-⌈R⌉ : ℤ) : ℝ) ≤ (a.im : ℝ) := by push_cast; linarith
       exact_mod_cast h)
    | (have h : (a.im : ℝ) ≤ (⌈R⌉ : ℝ) := by linarith
       exact_mod_cast h)

theorem gauss_round (w : ℂ) : ∃ a : GaussianInt, ‖w + a‖ ≤ 1 := by
  refine ⟨⟨-round w.re, -round w.im⟩, ?_⟩
  have h1 := abs_sub_round w.re
  have h2 := abs_sub_round w.im
  refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
  have e1 : (w + ((⟨-round w.re, -round w.im⟩ : GaussianInt) : ℂ)).re = w.re - round w.re := by
    simp [GaussianInt.toComplex_def']; ring
  have e2 : (w + ((⟨-round w.re, -round w.im⟩ : GaussianInt) : ℂ)).im = w.im - round w.im := by
    simp [GaussianInt.toComplex_def']; ring
  rw [e1, e2]; linarith

theorem deck : IsCocompactDeckGroup G where
  holomorphic := by
    rintro _ ⟨a, b, c, rfl⟩ z
    exact (hasFDerivAt_act a b c z).differentiableAt
  free := by
    rintro _ ⟨a, b, c, rfl⟩ z h
    have h0 := congrFun h 0
    have h1 := congrFun h 1
    have h2 := congrFun h 2
    rw [act_apply] at h0 h1 h2
    simp at h0 h1
    subst h0; subst h1
    simp at h2
    subst h2
    ext z i; rw [act_apply]; fin_cases i <;> simp
  properlyDiscontinuous := by
    intro K hK
    obtain ⟨R, hR⟩ := hK.isBounded.exists_norm_le
    let S := {a : GaussianInt | ‖(a : ℂ)‖ ≤ 2 * R}
    let T := {a : GaussianInt | ‖(a : ℂ)‖ ≤ 2 * R + 2 * R * R + 2 * R * R}
    refine Set.Finite.subset (((gauss_finite (2 * R)).prod ((gauss_finite (2 * R)).prod
      (gauss_finite (2 * R + 2 * R * R + 2 * R * R)))).image
      (fun p : GaussianInt × GaussianInt × GaussianInt => act p.1 p.2.1 p.2.2)) ?_
    rintro _ ⟨⟨a, b, c, rfl⟩, _, ⟨z, hz, rfl⟩, hz'⟩
    have n1 : ∀ i, ‖z i‖ ≤ R := fun i => (norm_le_pi_norm z i).trans (hR z hz)
    have n2 : ∀ i, ‖act a b c z i‖ ≤ R := fun i => (norm_le_pi_norm _ i).trans (hR _ hz')
    have R0 : 0 ≤ R := (norm_nonneg _).trans (n1 0)
    have ha : ‖(a : ℂ)‖ ≤ 2 * R := by
      have : (a : ℂ) = act a b c z 0 - z 0 := by rw [act_apply]; simp
      rw [this]; linarith [norm_sub_le (act a b c z 0) (z 0), n1 0, n2 0]
    have hb : ‖(b : ℂ)‖ ≤ 2 * R := by
      have : (b : ℂ) = act a b c z 1 - z 1 := by rw [act_apply]; simp
      rw [this]; linarith [norm_sub_le (act a b c z 1) (z 1), n1 1, n2 1]
    have hc : ‖(c : ℂ)‖ ≤ 2 * R + 2 * R * R + 2 * R * R := by
      have : (c : ℂ) = act a b c z 2 - z 2 - (starRingEnd ℂ) a * z 0 + (starRingEnd ℂ) b * z 1 := by
        rw [act_apply]; simp; ring
      rw [this]
      have m1 : ‖(starRingEnd ℂ) (a : ℂ) * z 0‖ ≤ 2 * R * R := by
        rw [norm_mul, RCLike.norm_conj]; exact mul_le_mul ha (n1 0) (norm_nonneg _) (by linarith)
      have m2 : ‖(starRingEnd ℂ) (b : ℂ) * z 1‖ ≤ 2 * R * R := by
        rw [norm_mul, RCLike.norm_conj]; exact mul_le_mul hb (n1 1) (norm_nonneg _) (by linarith)
      have k1 := norm_add_le (act a b c z 2 - z 2 - (starRingEnd ℂ) a * z 0) ((starRingEnd ℂ) b * z 1)
      have k2 := norm_sub_le (act a b c z 2 - z 2) ((starRingEnd ℂ) a * z 0)
      have k3 := norm_sub_le (act a b c z 2) (z 2)
      linarith [n1 2, n2 2]
    exact ⟨(a, b, c), ⟨ha, hb, hc⟩, rfl⟩
  cocompact := by
    refine ⟨Metric.closedBall 0 1, isCompact_closedBall _ _, fun z => ?_⟩
    obtain ⟨a, ha⟩ := gauss_round (z 0)
    obtain ⟨b, hb⟩ := gauss_round (z 1)
    obtain ⟨c, hc⟩ := gauss_round (z 2 + (starRingEnd ℂ) a * z 0 - (starRingEnd ℂ) b * z 1)
    refine ⟨act a b c, ⟨a, b, c, rfl⟩, ?_⟩
    rw [mem_closedBall_zero_iff, pi_norm_le_iff_of_nonneg zero_le_one]
    intro i
    rw [act_apply]
    fin_cases i
    · simpa using ha
    · simpa using hb
    · simpa using hc

/-! ### Forms -/

/-- a real covector wedge an n-form -/
noncomputable def wd {n : ℕ} (a : V →L[ℝ] ℝ) (b : V [⋀^Fin n]→L[ℝ] ℝ) : V [⋀^Fin (n + 1)]→L[ℝ] ℝ :=
  alternatizeUncurryFin (a.smulRight b)

noncomputable def one (a : V →L[ℝ] ℝ) : V [⋀^Fin 1]→L[ℝ] ℝ := ContinuousAlternatingMap.ofSubsingleton ℝ V ℝ (0 : Fin 1) a

theorem one_apply (a : V →L[ℝ] ℝ) (v : Fin 1 → V) : one a v = a (v 0) := by
  simp [one]

theorem wd_apply {n : ℕ} (a : V →L[ℝ] ℝ) (b : V [⋀^Fin n]→L[ℝ] ℝ) (v : Fin (n + 1) → V) :
    wd a b v = ∑ i : Fin (n + 1), (-1 : ℤ) ^ (i : ℕ) • (a (v i) * b (i.removeNth v)) := by
  rw [wd, alternatizeUncurryFin_apply]; rfl

theorem smooth_one {a : V → V →L[ℝ] ℝ} (h : ContDiff ℝ (⊤ : ℕ∞) a) : ContDiff ℝ (⊤ : ℕ∞) fun z => one (a z) := by
  have e : (fun z => one (a z)) = fun z => (ContinuousAlternatingMap.ofSubsingletonLIE (𝕜 := ℝ) (E := V) (F := ℝ) (0 : Fin 1)) (a z) := rfl
  rw [e]
  exact (ContinuousAlternatingMap.ofSubsingletonLIE (𝕜 := ℝ) (E := V) (F := ℝ) (0 : Fin 1)).contDiff.comp h

theorem smooth_wd {n : ℕ} {a : V → V →L[ℝ] ℝ} {b : V → V [⋀^Fin n]→L[ℝ] ℝ} (ha : ContDiff ℝ (⊤ : ℕ∞) a)
    (hb : ContDiff ℝ (⊤ : ℕ∞) b) : ContDiff ℝ (⊤ : ℕ∞) fun z => wd (a z) (b z) := by
  have e : (fun z => wd (a z) (b z)) = fun z => alternatizeUncurryFinCLM ℝ V ℝ ((a z).smulRight (b z)) := rfl
  rw [e]
  exact (alternatizeUncurryFinCLM ℝ V ℝ).contDiff.comp (ha.smulRight hb)

/-- z ↦ dz3 - conj(z1) dz1 + conj(z2) dz2 -/
noncomputable def th (z : V) : V →L[ℂ] ℂ :=
  ContinuousLinearMap.proj 2 - (starRingEnd ℂ) (z 0) • ContinuousLinearMap.proj 0 + (starRingEnd ℂ) (z 1) • ContinuousLinearMap.proj 1

theorem th_apply (z v : V) : th z v = v 2 - (starRingEnd ℂ) (z 0) * v 0 + (starRingEnd ℂ) (z 1) * v 1 := rfl

noncomputable def cx (j : Fin 3) (z : V) : V →L[ℂ] ℂ := ![ContinuousLinearMap.proj 0, ContinuousLinearMap.proj 1, th z] j

noncomputable def X (j : Fin 3) (z : V) : V →L[ℝ] ℝ := reCLM.comp ((cx j z).restrictScalars ℝ)
noncomputable def Y (j : Fin 3) (z : V) : V →L[ℝ] ℝ := imCLM.comp ((cx j z).restrictScalars ℝ)

theorem X_apply (j : Fin 3) (z v : V) : X j z v = (cx j z v).re := rfl
theorem Y_apply (j : Fin 3) (z v : V) : Y j z v = (cx j z v).im := rfl

theorem smooth_cx (j : Fin 3) : ContDiff ℝ (⊤ : ℕ∞) (cx j) := by
  have c : ∀ i : Fin 3, ContDiff ℝ (⊤ : ℕ∞) fun z : V => (starRingEnd ℂ) (z i) := fun i =>
    Complex.conjCLE.contDiff.comp (contDiff_apply ℝ ℂ i)
  fin_cases j
  · exact contDiff_const
  · exact contDiff_const
  · exact (contDiff_const.sub ((c 0).smul contDiff_const)).add ((c 1).smul contDiff_const)

theorem smooth_X (j : Fin 3) : ContDiff ℝ (⊤ : ℕ∞) (X j) := by
  have h := (ContinuousLinearMap.restrictScalarsL ℂ V ℂ ℝ ℝ).contDiff (n := (⊤ : ℕ∞)) |>.comp (smooth_cx j)
  exact contDiff_const.clm_comp h

theorem smooth_Y (j : Fin 3) : ContDiff ℝ (⊤ : ℕ∞) (Y j) := by
  have h := (ContinuousLinearMap.restrictScalarsL ℂ V ℂ ℝ ℝ).contDiff (n := (⊤ : ℕ∞)) |>.comp (smooth_cx j)
  exact contDiff_const.clm_comp h

theorem cx_inv (a b c : GaussianInt) (j : Fin 3) (z v : V) : cx j (act a b c z) (dact a b v) = cx j z v := by
  fin_cases j
  · simp [cx, dact]
  · simp [cx, dact]
  · simp [cx, th_apply, dact, act_apply]; ring

/-- the metric form -/
noncomputable def w : Form 2 := fun z =>
  wd (X 0 z) (one (Y 0 z)) + wd (X 1 z) (one (Y 1 z)) + wd (X 2 z) (one (Y 2 z))

theorem wd2_apply (a b : V →L[ℝ] ℝ) (v0 v1 : V) : wd a (one b) ![v0, v1] = a v0 * b v1 - a v1 * b v0 := by
  rw [wd_apply, Fin.sum_univ_two]
  simp [one_apply, Fin.removeNth, Fin.succAbove]
  ring

theorem w_apply (z v0 v1 : V) : w z ![v0, v1] = X 0 z v0 * Y 0 z v1 - X 0 z v1 * Y 0 z v0
    + (X 1 z v0 * Y 1 z v1 - X 1 z v1 * Y 1 z v0) + (X 2 z v0 * Y 2 z v1 - X 2 z v1 * Y 2 z v0) := by
  change (wd (X 0 z) (one (Y 0 z)) + wd (X 1 z) (one (Y 1 z)) + wd (X 2 z) (one (Y 2 z))) _ = _
  rw [ContinuousAlternatingMap.add_apply, ContinuousAlternatingMap.add_apply, wd2_apply, wd2_apply, wd2_apply]

theorem ext2 {a b : V [⋀^Fin 2]→L[ℝ] ℝ} (h : ∀ v0 v1, a ![v0, v1] = b ![v0, v1]) : a = b := by
  ext v
  have : v = ![v 0, v 1] := by ext i; fin_cases i <;> rfl
  rw [this]; exact h _ _

theorem X_inv (a b c : GaussianInt) (j : Fin 3) (z v : V) : X j (act a b c z) (dact a b v) = X j z v := by
  rw [X_apply, X_apply, cx_inv]
theorem Y_inv (a b c : GaussianInt) (j : Fin 3) (z v : V) : Y j (act a b c z) (dact a b v) = Y j z v := by
  rw [Y_apply, Y_apply, cx_inv]

theorem comp2 (f : V [⋀^Fin 2]→L[ℝ] ℝ) (L : V →L[ℝ] V) (v0 v1 : V) :
    f.compContinuousLinearMap L ![v0, v1] = f ![L v0, L v1] := by
  change f (L ∘ ![v0, v1]) = _
  congr 1; ext i; fin_cases i <;> rfl

theorem w_form : IsFormOn G w := by
  refine ⟨((smooth_wd (smooth_X 0) (smooth_one (smooth_Y 0))).add (smooth_wd (smooth_X 1) (smooth_one (smooth_Y 1)))).add
    (smooth_wd (smooth_X 2) (smooth_one (smooth_Y 2))), ?_⟩
  rintro _ ⟨a, b, c, rfl⟩ z
  refine ext2 fun v0 v1 => ?_
  rw [comp2, w_apply, w_apply, fderiv_act, fderiv_act]
  simp only [X_inv, Y_inv]

theorem X_I (j : Fin 3) (z v : V) : X j z (I • v) = - Y j z v := by
  rw [X_apply, Y_apply, map_smul]; simp
theorem Y_I (j : Fin 3) (z v : V) : Y j z (I • v) = X j z v := by
  rw [X_apply, Y_apply, map_smul]; simp

theorem w_herm : IsHermitian G w := by
  refine ⟨w_form, fun z v0 v1 => ?_, fun z v hv => ?_⟩
  · rw [w_apply, w_apply]; simp only [X_I, Y_I]; ring
  · rw [w_apply]; simp only [X_I, Y_I]
    have key : ∀ j, 0 ≤ X j z v ^ 2 + Y j z v ^ 2 := fun j => by positivity
    have nz : ∀ j, X j z v ^ 2 + Y j z v ^ 2 = 0 → cx j z v = 0 := fun j h => by
      have h1 : X j z v = 0 := by nlinarith [sq_nonneg (X j z v), sq_nonneg (Y j z v)]
      have h2 : Y j z v = 0 := by nlinarith [sq_nonneg (X j z v), sq_nonneg (Y j z v)]
      exact Complex.ext h1 h2
    by_contra hcon
    have s : X 0 z v ^ 2 + Y 0 z v ^ 2 + (X 1 z v ^ 2 + Y 1 z v ^ 2) + (X 2 z v ^ 2 + Y 2 z v ^ 2) ≤ 0 := by
      nlinarith
    have c0 : v 0 = 0 := nz 0 (by linarith [key 0, key 1, key 2])
    have c1 : v 1 = 0 := nz 1 (by linarith [key 0, key 1, key 2])
    have c2 : th z v = 0 := nz 2 (by linarith [key 0, key 1, key 2])
    rw [th_apply, c0, c1] at c2
    simp at c2
    exact hv (by ext i; fin_cases i <;> simp [c0, c1, c2])

/-! ### The square of the metric form is closed -/

/-- the wedge of four covectors -/
noncomputable def w4 (a b c d : V →L[ℝ] ℝ) : V [⋀^Fin 4]→L[ℝ] ℝ := wd a (wd b (wd c (one d)))

/-- 4 by 4 determinant -/
def det4 (a b c d : Fin 4 → ℝ) : ℝ :=
  (a 0 * b 1 - a 1 * b 0) * (c 2 * d 3 - c 3 * d 2) - (a 0 * b 2 - a 2 * b 0) * (c 1 * d 3 - c 3 * d 1)
  + (a 0 * b 3 - a 3 * b 0) * (c 1 * d 2 - c 2 * d 1) + (a 1 * b 2 - a 2 * b 1) * (c 0 * d 3 - c 3 * d 0)
  - (a 1 * b 3 - a 3 * b 1) * (c 0 * d 2 - c 2 * d 0) + (a 2 * b 3 - a 3 * b 2) * (c 0 * d 1 - c 1 * d 0)

theorem wd3_apply (a : V →L[ℝ] ℝ) (b : V [⋀^Fin 2]→L[ℝ] ℝ) (v0 v1 v2 : V) :
    wd a b ![v0, v1, v2] = a v0 * b ![v1, v2] - a v1 * b ![v0, v2] + a v2 * b ![v0, v1] := by
  rw [wd_apply, Fin.sum_univ_three]
  have e0 : (Fin.removeNth 0 ![v0, v1, v2] : Fin 2 → V) = ![v1, v2] := by ext i; fin_cases i <;> rfl
  have e1 : (Fin.removeNth 1 ![v0, v1, v2] : Fin 2 → V) = ![v0, v2] := by ext i; fin_cases i <;> rfl
  have e2 : (Fin.removeNth 2 ![v0, v1, v2] : Fin 2 → V) = ![v0, v1] := by ext i; fin_cases i <;> rfl
  rw [e0, e1, e2]; simp; ring

theorem wd4_apply (a : V →L[ℝ] ℝ) (b : V [⋀^Fin 3]→L[ℝ] ℝ) (v : Fin 4 → V) :
    wd a b v = a (v 0) * b ![v 1, v 2, v 3] - a (v 1) * b ![v 0, v 2, v 3] + a (v 2) * b ![v 0, v 1, v 3]
      - a (v 3) * b ![v 0, v 1, v 2] := by
  rw [wd_apply, Fin.sum_univ_four]
  have e0 : (Fin.removeNth 0 v : Fin 3 → V) = ![v 1, v 2, v 3] := by ext i; fin_cases i <;> rfl
  have e1 : (Fin.removeNth 1 v : Fin 3 → V) = ![v 0, v 2, v 3] := by ext i; fin_cases i <;> rfl
  have e2 : (Fin.removeNth 2 v : Fin 3 → V) = ![v 0, v 1, v 3] := by ext i; fin_cases i <;> rfl
  have e3 : (Fin.removeNth 3 v : Fin 3 → V) = ![v 0, v 1, v 2] := by ext i; fin_cases i <;> rfl
  rw [e0, e1, e2, e3]; simp [pow_succ]; ring

theorem w4_apply (a b c d : V →L[ℝ] ℝ) (v : Fin 4 → V) :
    w4 a b c d v = det4 (fun i => a (v i)) (fun i => b (v i)) (fun i => c (v i)) (fun i => d (v i)) := by
  rw [w4, wd4_apply]
  simp only [wd3_apply, wd2_apply, det4]
  ring

noncomputable def W : Form 4 := fun z =>
  (2 : ℝ) • (w4 (X 0 z) (Y 0 z) (X 1 z) (Y 1 z) + w4 (X 0 z) (Y 0 z) (X 2 z) (Y 2 z) + w4 (X 1 z) (Y 1 z) (X 2 z) (Y 2 z))

theorem W_apply (z : V) (v : Fin 4 → V) : W z v = 2 * (
    det4 (fun i => X 0 z (v i)) (fun i => Y 0 z (v i)) (fun i => X 1 z (v i)) (fun i => Y 1 z (v i))
    + det4 (fun i => X 0 z (v i)) (fun i => Y 0 z (v i)) (fun i => X 2 z (v i)) (fun i => Y 2 z (v i))
    + det4 (fun i => X 1 z (v i)) (fun i => Y 1 z (v i)) (fun i => X 2 z (v i)) (fun i => Y 2 z (v i))) := by
  change (2:ℝ) * ((w4 _ _ _ _ + w4 _ _ _ _ + w4 _ _ _ _) v) = _
  rw [ContinuousAlternatingMap.add_apply, ContinuousAlternatingMap.add_apply, w4_apply, w4_apply, w4_apply]

theorem W_square : IsSquare w W := by
  intro z v0 v1 v2 v3
  rw [W_apply]
  simp only [w_apply, det4]
  simp only [Matrix.cons_val]
  ring

theorem smooth_w4 {a b c d : V → V →L[ℝ] ℝ} (ha : ContDiff ℝ (⊤ : ℕ∞) a) (hb : ContDiff ℝ (⊤ : ℕ∞) b)
    (hc : ContDiff ℝ (⊤ : ℕ∞) c) (hd : ContDiff ℝ (⊤ : ℕ∞) d) : ContDiff ℝ (⊤ : ℕ∞) fun z => w4 (a z) (b z) (c z) (d z) :=
  smooth_wd ha (smooth_wd hb (smooth_wd hc (smooth_one hd)))

theorem W_smooth : ContDiff ℝ (⊤ : ℕ∞) W :=
  ContDiff.const_smul (2:ℝ) (((smooth_w4 (smooth_X 0) (smooth_Y 0) (smooth_X 1) (smooth_Y 1)).add
    (smooth_w4 (smooth_X 0) (smooth_Y 0) (smooth_X 2) (smooth_Y 2))).add
    (smooth_w4 (smooth_X 1) (smooth_Y 1) (smooth_X 2) (smooth_Y 2)))

/-- derivative of the third covector -/
noncomputable def D (u v : V) : ℂ := - (starRingEnd ℂ) (u 0) * v 0 + (starRingEnd ℂ) (u 1) * v 1

theorem th_line (z u v : V) (t : ℝ) : cx 2 (z + t • u) v = cx 2 z v + t * D u v := by
  change th _ v = th _ v + _
  simp [th_apply, D]; ring

theorem X2_line (z u v : V) (t : ℝ) : X 2 (z + t • u) v = X 2 z v + t * (D u v).re := by
  rw [X_apply, X_apply, th_line]; simp
theorem Y2_line (z u v : V) (t : ℝ) : Y 2 (z + t • u) v = Y 2 z v + t * (D u v).im := by
  rw [Y_apply, Y_apply, th_line]; simp

theorem det4_deriv (a b c d c' d' : Fin 4 → ℝ) :
    HasDerivAt (fun t : ℝ => det4 a b (fun i => c i + t * c' i) (fun i => d i + t * d' i)) (det4 a b c' d + det4 a b c d') 0 := by
  have e : (fun t : ℝ => det4 a b (fun i => c i + t * c' i) (fun i => d i + t * d' i)) =
      fun t => det4 a b c d + t * (det4 a b c' d + det4 a b c d') + t ^ 2 * det4 a b c' d' := by
    funext t; simp only [det4]; ring
  rw [e]
  have h := (((hasDerivAt_id (0:ℝ)).mul_const (det4 a b c' d + det4 a b c d')).const_add (det4 a b c d)).add
    ((hasDerivAt_pow 2 (0:ℝ)).mul_const (det4 a b c' d'))
  refine h.congr_deriv ?_
  simp

theorem fderiv_eval {n : ℕ} {a : Form n} (h : ContDiff ℝ (⊤ : ℕ∞) a) (z u : V) (v : Fin n → V) (r : ℝ)
    (hr : HasDerivAt (fun t : ℝ => a (z + t • u) v) r 0) : fderiv ℝ (fun x => a x v) z u = r := by
  have h1 : HasFDerivAt (fun x => a x v) (fderiv ℝ (fun x => a x v) z) z := by
    have h0 := ((ContinuousAlternatingMap.apply ℝ V ℝ v).hasFDerivAt).comp z ((h.differentiable (by simp)) z).hasFDerivAt
    exact h0.differentiableAt.hasFDerivAt
  have h2 : HasDerivAt (fun t : ℝ => z + t • u) u 0 := by
    simpa using ((hasDerivAt_id (0:ℝ)).smul_const u).const_add z
  have h3 : HasDerivAt (fun t : ℝ => a (z + t • u) v) (fderiv ℝ (fun x => a x v) z u) 0 := by
    refine HasFDerivAt.comp_hasDerivAt (f := fun t : ℝ => z + t • u) (l := fun x => a x v) (0:ℝ) ?_ h2
    simpa using h1
  exact h3.unique hr

theorem fderiv_W (z u : V) (v : Fin 4 → V) : fderiv ℝ (fun x => W x v) z u = 2 * (
    (det4 (fun i => X 0 z (v i)) (fun i => Y 0 z (v i)) (fun i => (D u (v i)).re) (fun i => Y 2 z (v i))
      + det4 (fun i => X 0 z (v i)) (fun i => Y 0 z (v i)) (fun i => X 2 z (v i)) (fun i => (D u (v i)).im))
    + (det4 (fun i => X 1 z (v i)) (fun i => Y 1 z (v i)) (fun i => (D u (v i)).re) (fun i => Y 2 z (v i))
      + det4 (fun i => X 1 z (v i)) (fun i => Y 1 z (v i)) (fun i => X 2 z (v i)) (fun i => (D u (v i)).im))) := by
  refine fderiv_eval W_smooth z u v _ ?_
  simp only [W_apply, X2_line, Y2_line]
  have h := (((hasDerivAt_const (0:ℝ) (det4 (fun i => X 0 z (v i)) (fun i => Y 0 z (v i)) (fun i => X 1 z (v i)) (fun i => Y 1 z (v i)))).add
    (det4_deriv (fun i => X 0 z (v i)) (fun i => Y 0 z (v i)) (fun i => X 2 z (v i)) (fun i => Y 2 z (v i))
      (fun i => (D u (v i)).re) (fun i => (D u (v i)).im))).add
    (det4_deriv (fun i => X 1 z (v i)) (fun i => Y 1 z (v i)) (fun i => X 2 z (v i)) (fun i => Y 2 z (v i))
      (fun i => (D u (v i)).re) (fun i => (D u (v i)).im))).const_mul 2
  refine h.congr_deriv ?_
  simp

theorem D_re (u v : V) (z : V) : (D u v).re = -(X 0 z u * X 0 z v + Y 0 z u * Y 0 z v) + (X 1 z u * X 1 z v + Y 1 z u * Y 1 z v) := by
  simp [D, X_apply, Y_apply, cx]
theorem D_im (u v : V) (z : V) : (D u v).im = -(X 0 z u * Y 0 z v - Y 0 z u * X 0 z v) + (X 1 z u * Y 1 z v - Y 1 z u * X 1 z v) := by
  simp [D, X_apply, Y_apply, cx]; ring

set_option maxHeartbeats 4000000 in
theorem W_closed (z : V) : extDeriv W z = 0 := by
  ext v
  rw [extDeriv_apply (W_smooth.differentiable (by simp)).differentiableAt, Fin.sum_univ_five]
  simp only [fderiv_W]
  simp only [D_re _ _ z, D_im _ _ z, det4]
  simp [Fin.removeNth, Fin.succAbove]
  ring

/-! ### The exact form that is not dd^c-exact -/

noncomputable def al : Form 1 := fun z => one (Y 2 z)

noncomputable def et : Form 2 := fun z => (-2 : ℝ) • wd (X 0 z) (one (Y 0 z)) + (2 : ℝ) • wd (X 1 z) (one (Y 1 z))

theorem et_apply (z v0 v1 : V) : et z ![v0, v1] = -2 * (X 0 z v0 * Y 0 z v1 - X 0 z v1 * Y 0 z v0)
    + 2 * (X 1 z v0 * Y 1 z v1 - X 1 z v1 * Y 1 z v0) := by
  change (-2:ℝ) * (wd _ _ _) + (2:ℝ) * (wd _ _ _) = _
  rw [wd2_apply, wd2_apply]

theorem et_form : IsFormOn G et := by
  refine ⟨(ContDiff.const_smul (-2:ℝ) (smooth_wd (smooth_X 0) (smooth_one (smooth_Y 0)))).add
    (ContDiff.const_smul (2:ℝ) (smooth_wd (smooth_X 1) (smooth_one (smooth_Y 1)))), ?_⟩
  rintro _ ⟨a, b, c, rfl⟩ z
  refine ext2 fun v0 v1 => ?_
  rw [comp2, et_apply, et_apply, fderiv_act, fderiv_act]
  simp only [X_inv, Y_inv]

theorem al_smooth : ContDiff ℝ (⊤ : ℕ∞) al := smooth_one (smooth_Y 2)

theorem al_form : IsFormOn G al := by
  refine ⟨al_smooth, ?_⟩
  rintro _ ⟨a, b, c, rfl⟩ z
  ext v
  change one (Y 2 (act a b c z)) (fderiv ℝ (act a b c : V → V) z ∘ v) = one (Y 2 z) v
  rw [one_apply, one_apply, Function.comp, fderiv_act, Y_inv]

theorem d_one (a : Form 1) (h : ContDiff ℝ (⊤ : ℕ∞) a) (z v0 v1 : V) :
    extDeriv a z ![v0, v1] = fderiv ℝ (fun x => a x ![v1]) z v0 - fderiv ℝ (fun x => a x ![v0]) z v1 := by
  rw [extDeriv_apply (h.differentiable (by simp)).differentiableAt, Fin.sum_univ_two]
  have e0 : (Fin.removeNth 0 ![v0, v1] : Fin 1 → V) = ![v1] := by ext i; fin_cases i; rfl
  have e1 : (Fin.removeNth 1 ![v0, v1] : Fin 1 → V) = ![v0] := by ext i; fin_cases i; rfl
  rw [e0, e1]; simp only [Fin.val_zero, Fin.val_one, pow_zero, pow_one, one_smul, neg_smul, Matrix.cons_val_zero, Matrix.cons_val_one]; ring

theorem d_al (z : V) : extDeriv al z = et z := by
  refine ext2 fun v0 v1 => ?_
  have k : ∀ u v : V, fderiv ℝ (fun x => al x ![v]) z u = (D u v).im := fun u v => by
    refine fderiv_eval al_smooth z u ![v] _ ?_
    have e : (fun t : ℝ => al (z + t • u) ![v]) = fun t => Y 2 z v + t * (D u v).im := by
      funext t
      change one _ _ = _
      rw [one_apply]; exact Y2_line z u v t
    rw [e]
    simpa using ((hasDerivAt_id (0:ℝ)).mul_const (D u v).im).const_add (Y 2 z v)
  rw [d_one al al_smooth, k, k, et_apply, D_im v0 v1 z, D_im v1 v0 z]
  ring

theorem second_deriv_nonpos {g g' : ℝ → ℝ} {c : ℝ} (h : ∀ t, HasDerivAt g (g' t) t) (h' : HasDerivAt g' c 0)
    (hm : ∀ t, g t ≤ g 0) : c ≤ 0 := by
  by_contra hc
  push Not at hc
  have e1 : deriv g = g' := funext fun t => (h t).deriv
  have e0 : g' 0 = 0 := by
    rw [← e1]; exact IsLocalMax.deriv_eq_zero (Filter.Eventually.of_forall hm)
  have m : IsLocalMin g 0 := isLocalMin_of_deriv_deriv_pos (by rw [e1, h'.deriv]; exact hc) (by rw [e1]; exact e0)
    (h 0).continuousAt
  have hz : g' =ᶠ[nhds 0] fun _ => 0 := by
    have : g =ᶠ[nhds 0] fun _ => g 0 := m.mono fun t ht => le_antisymm (hm t) ht
    have := this.deriv
    rw [e1] at this
    simpa using this
  have := hz.hasDerivAt_iff.1 h'
  exact hc.ne' (this.unique (hasDerivAt_const _ _))

theorem not_ddc : ¬ DDcLemmaOneOne G := by
  intro H
  obtain ⟨u, hu, hinv, hd⟩ := H et et_form (fun z v0 v1 => by
    rw [et_apply, et_apply]; simp only [X_I, Y_I]; ring) ⟨al, al_form, d_al⟩
  obtain ⟨K, hK, hK'⟩ := deck.cocompact
  obtain ⟨p0, hp0, _⟩ : ∃ g ∈ G, g (0 : V) ∈ K := hK' 0
  obtain ⟨p, _, hp⟩ := hK.exists_isMaxOn ⟨_, ‹_›⟩ hu.continuous.continuousOn
  have hmax : ∀ z, u z ≤ u p := fun z => by
    obtain ⟨g, hg, hz⟩ := hK' z
    rw [← hinv g hg z]; exact hp hz
  have hdu : ContDiff ℝ (⊤ : ℕ∞) (fderiv ℝ u) := hu.fderiv_right (by simp)
  have hdc : ContDiff ℝ (⊤ : ℕ∞) (dc u) := by
    refine smooth_one ?_
    exact (hdu.clm_comp contDiff_const).neg
  -- second derivatives
  have key : ∀ v : V, fderiv ℝ (fderiv ℝ u) p v v ≤ 0 := fun v => by
    have line : ∀ t : ℝ, HasDerivAt (fun t : ℝ => p + t • v) v t := fun t => by
      simpa using ((hasDerivAt_id t).smul_const v).const_add p
    refine second_deriv_nonpos (g := fun t => u (p + t • v)) (g' := fun t => fderiv ℝ u (p + t • v) v) (fun t => ?_) ?_
      (fun t => by simpa using hmax _)
    · exact ((hu.differentiable (by simp)).differentiableAt.hasFDerivAt).comp_hasDerivAt t (line t)
    · have h1 : HasFDerivAt (fderiv ℝ u) (fderiv ℝ (fderiv ℝ u) p) (p + (0:ℝ) • v) := by
        simpa using ((hdu.differentiable (by simp)).differentiableAt (x := p)).hasFDerivAt
      have h2 := h1.comp_hasDerivAt (0:ℝ) (line 0)
      exact ((ContinuousLinearMap.apply ℝ ℝ v).hasFDerivAt).comp_hasDerivAt (0:ℝ) h2
  have dcv : ∀ a b : V, fderiv ℝ (fun x => dc u x ![b]) p a = - fderiv ℝ (fderiv ℝ u) p a (I • b) := fun a b => by
    refine fderiv_eval hdc p a ![b] _ ?_
    have line : HasDerivAt (fun t : ℝ => p + t • a) a 0 := by
      simpa using ((hasDerivAt_id (0:ℝ)).smul_const a).const_add p
    have h1 : HasFDerivAt (fderiv ℝ u) (fderiv ℝ (fderiv ℝ u) p) (p + (0:ℝ) • a) := by
      simpa using ((hdu.differentiable (by simp)).differentiableAt (x := p)).hasFDerivAt
    have h2 := h1.comp_hasDerivAt (0:ℝ) line
    have h3 := (((ContinuousLinearMap.apply ℝ ℝ (I • b)).hasFDerivAt).comp_hasDerivAt (0:ℝ) h2).neg
    refine h3.congr_of_eventuallyEq (Filter.Eventually.of_forall fun t => ?_)
    change one _ _ = _
    rw [one_apply]; rfl
  let e1 : V := ![0, 1, 0]
  have h := congrArg (fun f => f ![e1, I • e1]) (hd p)
  rw [d_one _ hdc, dcv, dcv, et_apply] at h
  simp only [X_I, Y_I] at h
  have r0 : X 0 p e1 = 0 := by simp [X_apply, cx, e1]
  have r1 : Y 0 p e1 = 0 := by simp [Y_apply, cx, e1]
  have r2 : X 1 p e1 = 1 := by simp [X_apply, cx, e1]
  have r3 : Y 1 p e1 = 0 := by simp [Y_apply, cx, e1]
  have r4 : I • I • e1 = - e1 := by rw [smul_smul, I_mul_I, neg_one_smul]
  rw [r0, r1, r2, r3, r4, map_neg] at h
  have k1 := key e1
  have k2 := key (I • e1)
  norm_num at h
  linarith

end Aux443631

theorem OMA.solution : type_of% @OMA.S_mo_443631.main :=
  ⟨Aux443631.G, Aux443631.deck, ⟨Aux443631.w, Aux443631.w_herm, Aux443631.W, Aux443631.W_square, Aux443631.W_smooth,
    Aux443631.W_closed⟩, Aux443631.not_ddc⟩

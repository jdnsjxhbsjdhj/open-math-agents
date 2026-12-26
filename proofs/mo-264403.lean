import OMAStatements.S_mo_264403
import Mathlib.Analysis.Calculus.BumpFunction.Basic
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.Calculus.Taylor
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Geometry.Manifold.ContMDiff.Atlas
import Mathlib.Geometry.Manifold.MFDeriv.Basic
import Mathlib.Geometry.Manifold.VectorBundle.Tangent
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.InfiniteSum.Order

/-!
# Disproof of MathOverflow 264403

We disprove the conjecture in the super-quadratic curvature decay regime `k > 2` by constructing an
explicit `k > 2`, a smooth connected second-countable complete noncompact `2`-dimensional Riemannian
manifold `(M, g)` diffeomorphic to `ℝ²` with basepoint `o`, global sectional curvature bound
`|K| ≤ 1 / (1 + r^k)` (with `K ≡ 0` outside a compact ball), and a sequence of points `p_n → ∞`
strictly before the cut locus of `o` (so `r = dist o` is `C^∞` near each `p_n`) carrying unit
level-set tangent vector fields `X_n ⊥ grad r` with `Hess(r)(X_n, X_n)(p_n) = -(n + 1)` while
`r(p_n) → +∞`. Thus for every `m > 0`, `C ∈ ℝ`, and `R₀ ∈ ℝ`,
`|Hess(r)(X_n, X_n)(p_n) - 1 / r(p_n)| = n + 1 + 1 / r(p_n) > C / r(p_n)^m` for large `n`.

The metric glues a smooth nearly flat polar cap (matching a constant-curvature spherical germ at
`o` to an Euler-Cauchy radial profile `f'' = -(5/16) f / (N + r)²` flattened to a cylinder and
perturbed along a smooth Fermi collar) to the isometric pullback of a flat periodic Euclidean
supergraph `{(X, Y) : Y ≥ Φ(X)}` containing infinitely many disjoint smooth concave dips of
decaying peak curvature `c_n = Φ''(x_n) → 0⁺`, evaluated at pre-focal heights
`u_n = 1 / c_n - 1 / (n + 1) → +∞` where `Hess(r)(X_n, X_n) = -c_n / (1 - u_n c_n) = -(n + 1)`.
-/

namespace OMA.Disproof_mo_264403

open Set Filter Topology OMA.S_mo_264403
open scoped ContDiff

noncomputable section

/-! ### Smooth 1D bump `psi(t) = exp(-3 / (1 - t^2))` for `|t| < 1` -/

noncomputable def psi (t : ℝ) : ℝ :=
  expNegInvGlue ((1 - t ^ 2) / 3)

lemma contDiff_psi : ContDiff ℝ ∞ psi :=
  expNegInvGlue.contDiff.comp (by fun_prop)

lemma psi_of_one_le_abs {t : ℝ} (ht : 1 ≤ |t|) : psi t = 0 := by
  unfold psi
  apply expNegInvGlue.zero_of_nonpos
  have : 1 ≤ t ^ 2 := by nlinarith [sq_abs t]
  linarith

lemma psi_of_abs_lt_one {t : ℝ} (ht : |t| < 1) :
    psi t = Real.exp (-3 / (1 - t ^ 2)) := by
  unfold psi expNegInvGlue
  have hsq : t ^ 2 < 1 := by nlinarith [sq_abs t, abs_nonneg t]
  have hpos : ¬ ((1 - t ^ 2) / 3 ≤ 0) := by linarith
  rw [if_neg hpos]
  congr 1
  field_simp

lemma psi_nonneg (t : ℝ) : 0 ≤ psi t := by
  by_cases h : |t| < 1
  · rw [psi_of_abs_lt_one h]; exact (Real.exp_pos _).le
  · rw [psi_of_one_le_abs (le_of_not_gt h)]

lemma psi_zero : psi 0 = Real.exp (-3) := by
  rw [psi_of_abs_lt_one (by norm_num)]; norm_num

lemma hasDerivAt_psi_near_zero {t : ℝ} (ht : |t| < 1) :
    HasDerivAt psi (Real.exp (-3 / (1 - t ^ 2)) * (-6 * t / (1 - t ^ 2) ^ 2)) t := by
  have h1 : 0 < 1 - t ^ 2 := by nlinarith [sq_abs t, abs_nonneg t]
  have hne : 1 - t ^ 2 ≠ 0 := h1.ne'
  have hd : HasDerivAt (fun s : ℝ => 1 - s ^ 2) (0 - 2 * t ^ (2 - 1)) t :=
    (hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_pow 2 t)
  have hinner : HasDerivAt (fun s : ℝ => -3 / (1 - s ^ 2)) (-6 * t / (1 - t ^ 2) ^ 2) t := by
    have hq : HasDerivAt (fun s : ℝ => -3 / (1 - s ^ 2))
        ((0 * (1 - t ^ 2) - (-3) * (0 - 2 * t ^ (2 - 1))) / (1 - t ^ 2) ^ 2) t :=
      (hasDerivAt_const t (-3 : ℝ)).div hd hne
    convert hq using 1; ring
  refine hinner.exp.congr_of_eventuallyEq ?_
  filter_upwards [(continuous_abs.isOpen_preimage _ isOpen_Iio).mem_nhds ht] with s hs
  exact psi_of_abs_lt_one hs

lemma deriv_psi_zero : deriv psi 0 = 0 := by
  simpa using (hasDerivAt_psi_near_zero (t := 0) (by norm_num)).deriv

lemma deriv2_psi_zero : deriv (deriv psi) 0 = -6 * Real.exp (-3) := by
  let g : ℝ → ℝ := fun s => Real.exp (-3 / (1 - s ^ 2)) * (-6 * s / (1 - s ^ 2) ^ 2)
  have heq : deriv psi =ᶠ[𝓝 (0 : ℝ)] g := by
    filter_upwards [(continuous_abs.isOpen_preimage _ isOpen_Iio).mem_nhds
      (show |(0 : ℝ)| < 1 by norm_num)] with s hs
    exact (hasDerivAt_psi_near_zero hs).deriv
  have hg1 : HasDerivAt (fun s : ℝ => Real.exp (-3 / (1 - s ^ 2))) 0 0 := by
    have h0 : HasDerivAt psi 0 0 := by
      simpa using hasDerivAt_psi_near_zero (t := 0) (by norm_num)
    refine h0.congr_of_eventuallyEq ?_
    filter_upwards [(continuous_abs.isOpen_preimage _ isOpen_Iio).mem_nhds
      (show |(0 : ℝ)| < 1 by norm_num)] with s hs
    exact (psi_of_abs_lt_one hs).symm
  have hg2 : HasDerivAt (fun s : ℝ => -6 * s / (1 - s ^ 2) ^ 2) (-6) 0 := by
    have hn : HasDerivAt (fun s : ℝ => -6 * s) (-6 * 1) 0 :=
      (hasDerivAt_id (0 : ℝ)).const_mul (-6 : ℝ)
    have h0 : HasDerivAt (fun s : ℝ => 1 - s ^ 2) (0 - 2 * (0 : ℝ) ^ (2 - 1)) 0 :=
      (hasDerivAt_const (0 : ℝ) (1 : ℝ)).sub (hasDerivAt_pow 2 (0 : ℝ))
    have hd : HasDerivAt (fun s : ℝ => (1 - s ^ 2) ^ 2)
        ((2 : ℕ) * (1 - (0 : ℝ) ^ 2) ^ (2 - 1) * (0 - 2 * (0 : ℝ) ^ (2 - 1))) 0 := h0.pow 2
    have hq : HasDerivAt (fun s : ℝ => -6 * s / (1 - s ^ 2) ^ 2) _ 0 :=
      hn.div hd (by norm_num)
    convert hq using 1; norm_num
  have hmul : HasDerivAt g (-6 * Real.exp (-3)) 0 := by
    have hm : HasDerivAt g _ 0 := hg1.mul hg2
    convert hm using 1; norm_num; ring
  exact (hmul.congr_of_eventuallyEq heq).deriv

lemma exp_aux_ineq {z : ℝ} (hz : 0 < z) : 1 - Real.exp (-z) < 3 * z / (z + 3) := by
  have hz3 : 0 < z + 3 := by linarith
  suffices h : Real.exp z * (3 - 2 * z) < z + 3 by
    have h1 : 3 - 2 * z < (z + 3) * Real.exp (-z) := by
      have := mul_lt_mul_of_pos_right h (Real.exp_pos (-z))
      rwa [mul_right_comm, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul] at this
    rw [lt_div_iff₀ hz3]; linarith
  by_cases hbig : (3 : ℝ) / 2 ≤ z
  · have : Real.exp z * (3 - 2 * z) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos z).le (by linarith)
    linarith
  · replace hbig : z < 3 / 2 := lt_of_not_ge hbig
    let f : ℝ → ℝ := fun u => u + 3 - Real.exp u * (3 - 2 * u)
    have hf : ∀ u ∈ Icc 0 z, HasDerivAt f (1 - Real.exp u * (1 - 2 * u)) u := by
      intro u _
      have h1 : HasDerivAt (fun s : ℝ => s + 3) 1 u := (hasDerivAt_id u).add_const 3
      have hlin : HasDerivAt (fun s : ℝ => 3 - 2 * s) (0 - 2 * 1) u :=
        (hasDerivAt_const u (3 : ℝ)).sub ((hasDerivAt_id u).const_mul (2 : ℝ))
      have hprod : HasDerivAt (fun s : ℝ => Real.exp s * (3 - 2 * s)) _ u :=
        (Real.hasDerivAt_exp u).mul hlin
      have hsub : HasDerivAt f _ u := h1.sub hprod
      convert hsub using 1; ring
    have hpos : ∀ u ∈ Ioo 0 z, 0 < 1 - Real.exp u * (1 - 2 * u) := by
      intro u hu
      by_cases hu2 : (1 : ℝ) / 2 ≤ u
      · have : Real.exp u * (1 - 2 * u) ≤ 0 :=
          mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos u).le (by linarith)
        linarith
      · replace hu2 : u < 1 / 2 := lt_of_not_ge hu2
        have h1u : 0 < 1 - u := by linarith
        have hexp : 1 - u ≤ Real.exp (-u) := by linarith [Real.add_one_le_exp (-u)]
        have hexp2 : Real.exp u * (1 - u) ≤ 1 := by
          have := mul_le_mul_of_nonneg_left hexp (Real.exp_pos u).le
          rwa [← Real.exp_add, add_neg_cancel, Real.exp_zero] at this
        have h12 : 0 < 1 - 2 * u := by linarith
        have : Real.exp u * (1 - 2 * u) * (1 - u) < 1 * (1 - u) := by
          calc Real.exp u * (1 - 2 * u) * (1 - u)
              = (Real.exp u * (1 - u)) * (1 - 2 * u) := by ring
            _ ≤ 1 * (1 - 2 * u) := mul_le_mul_of_nonneg_right hexp2 h12.le
            _ < 1 * (1 - u) := by linarith [hu.1]
        exact sub_pos.mpr (lt_of_mul_lt_mul_right this h1u.le)
    obtain ⟨c, hc, hmv⟩ := exists_hasDerivAt_eq_slope f (fun u => 1 - Real.exp u * (1 - 2 * u))
      hz (fun u hu => (hf u hu).continuousAt.continuousWithinAt)
      (fun u hu => hf u (Ioo_subset_Icc_self hu))
    have hfc : 0 < (f z - f 0) / (z - 0) := hmv ▸ hpos c hc
    have hfz : 0 < f z - f 0 := (div_pos_iff_of_pos_right (sub_pos.mpr hz)).mp hfc
    have hf0 : f 0 = 0 := by simp [f]
    dsimp [f] at hfz hf0; linarith

lemma psi_zero_sub_lt {t : ℝ} (ht : t ≠ 0) :
    psi 0 - psi t < 3 * Real.exp (-3) * t ^ 2 := by
  rw [psi_zero]
  by_cases h : |t| < 1
  · rw [psi_of_abs_lt_one h]
    have ht2 : 0 < t ^ 2 := sq_pos_of_ne_zero ht
    have h1 : 0 < 1 - t ^ 2 := by nlinarith [sq_abs t, abs_nonneg t]
    set z : ℝ := 3 * t ^ 2 / (1 - t ^ 2)
    have hz : 0 < z := div_pos (by linarith) h1
    have heq : -3 / (1 - t ^ 2) = -3 + (-z) := by simp [z]; field_simp; ring
    rw [heq, Real.exp_add]
    have hsub : Real.exp (-3) - Real.exp (-3) * Real.exp (-z) =
        Real.exp (-3) * (1 - Real.exp (-z)) := by ring
    rw [hsub]
    have hzt : 3 * z / (z + 3) = 3 * t ^ 2 := by
      have hz3 : z + 3 = 3 / (1 - t ^ 2) := by simp [z]; field_simp; ring
      rw [hz3]; simp [z]; field_simp
    have := mul_lt_mul_of_pos_left (exp_aux_ineq hz) (Real.exp_pos (-3))
    rw [hzt] at this; linarith
  · rw [psi_of_one_le_abs (le_of_not_gt h), sub_zero]
    have : 1 ≤ t ^ 2 := by nlinarith [sq_abs t, le_of_not_gt h]
    nlinarith [Real.exp_pos (-3)]

lemma iteratedDeriv_psi_bound (j : ℕ) : ∃ M : ℝ, 0 ≤ M ∧ ∀ t : ℝ, |iteratedDeriv j psi t| ≤ M := by
  have hcont : Continuous (iteratedDeriv j psi) :=
    contDiff_psi.continuous_iteratedDeriv j (WithTop.coe_le_coe.mpr le_top)
  obtain ⟨M, hM⟩ := (isCompact_Icc (a := (-2 : ℝ)) (b := 2)).exists_bound_of_continuousOn
    hcont.continuousOn
  refine ⟨max M 0, le_max_right _ _, fun t => ?_⟩
  by_cases ht : |t| ≤ 2
  · have h1 : |t| ≤ 2 := ht
    have h2 : |iteratedDeriv j psi t| ≤ M := by
      simpa [Real.norm_eq_abs] using hM t (abs_le.mp h1)
    exact h2.trans (le_max_left _ _)
  · replace ht : 2 < |t| := lt_of_not_ge ht
    have hzero : psi =ᶠ[𝓝 t] 0 := by
      filter_upwards [(continuous_abs.isOpen_preimage _ isOpen_Ioi).mem_nhds
        (show (1 : ℝ) < |t| by linarith)] with s hs
      exact psi_of_one_le_abs (le_of_lt hs)
    have hiz : iteratedDeriv j psi t = 0 := by
      rw [hzero.iteratedDeriv_eq]; change iteratedDeriv j (fun _ : ℝ => (0 : ℝ)) t = 0; simp
    rw [hiz, abs_zero]; exact le_max_right _ _

/-! ### Sequence of disjoint focusing dips `Phi eps` -/

noncomputable def xPos (n : ℕ) : ℝ := 1 / ((n : ℝ) + 10)
noncomputable def wRad (n : ℕ) : ℝ := 1 / (4 * ((n : ℝ) + 10) ^ 2)
noncomputable def aAmp (n : ℕ) : ℝ := Real.exp (-(((n : ℝ) + 10) ^ 2))

lemma xPos_pos (n : ℕ) : 0 < xPos n := by unfold xPos; positivity
lemma wRad_pos (n : ℕ) : 0 < wRad n := by unfold wRad; positivity
lemma aAmp_pos (n : ℕ) : 0 < aAmp n := Real.exp_pos _

lemma dip_disjoint {m n : ℕ} (hmn : m ≠ n) {X : ℝ}
    (hm : |X - xPos m| < (3 / 2 : ℝ) * wRad m) :
    (3 / 2 : ℝ) * wRad n ≤ |X - xPos n| := by
  wlog hlt : m < n generalizing m n
  · have hgt : n < m := Nat.lt_of_le_of_ne (le_of_not_gt hlt) hmn.symm
    by_contra hcon
    exact not_le_of_gt hm (this hmn.symm (lt_of_not_ge hcon) hgt)
  have hm1 : (m : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast hlt
  have hm0 : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
  have hmp : (0 : ℝ) < (m : ℝ) + 10 := by linarith
  have hgap : (3 / 2 : ℝ) * wRad m + (3 / 2 : ℝ) * wRad n < xPos m - xPos n := by
    have hwn : wRad n ≤ wRad m := by
      unfold wRad
      exact one_div_le_one_div_of_le (by positivity) (by nlinarith)
    have hxn : xPos n ≤ 1 / ((m : ℝ) + 11) := by
      unfold xPos
      exact one_div_le_one_div_of_le (by linarith) (by linarith)
    have hsub : xPos m - 1 / ((m : ℝ) + 11) = 1 / (((m : ℝ) + 10) * ((m : ℝ) + 11)) := by
      unfold xPos; field_simp; ring
    have h3 : 3 * wRad m < 1 / (((m : ℝ) + 10) * ((m : ℝ) + 11)) := by
      unfold wRad
      rw [show (3 : ℝ) * (1 / (4 * ((m : ℝ) + 10) ^ 2)) = 3 / (4 * ((m : ℝ) + 10) ^ 2) by ring,
        div_lt_div_iff₀ (by positivity) (by positivity)]
      nlinarith
    linarith
  have habs := abs_lt.mp hm
  exact le_abs.mpr (Or.inl (by linarith))

lemma dip_supp_subset {n : ℕ} {X : ℝ} (h : |X - xPos n| ≤ wRad n) :
    X ∈ Ioo (0 : ℝ) (1 / 4 : ℝ) := by
  have hm : (10 : ℝ) ≤ (n : ℝ) + 10 := by linarith [Nat.cast_nonneg (α := ℝ) n]
  have hw : wRad n ≤ xPos n / 40 := by
    unfold wRad xPos
    have heq : 1 / ((n : ℝ) + 10) / 40 = 1 / (40 * ((n : ℝ) + 10)) := by
      rw [div_div, mul_comm]
    rw [heq]
    exact one_div_le_one_div_of_le (by positivity) (by nlinarith)
  have hx : xPos n ≤ 1 / 10 := by
    unfold xPos; exact one_div_le_one_div_of_le (by norm_num) hm
  have hxp := xPos_pos n
  have habs := abs_le.mp h
  exact ⟨by linarith, by linarith⟩

noncomputable def dipTerm (n : ℕ) (X : ℝ) : ℝ :=
  aAmp n * psi ((X - xPos n) / wRad n)

lemma contDiff_dipTerm (n : ℕ) : ContDiff ℝ ∞ (dipTerm n) := by
  unfold dipTerm
  exact contDiff_const.mul (contDiff_psi.comp (by fun_prop))

lemma dipTerm_eq_zero {n : ℕ} {X : ℝ} (h : wRad n ≤ |X - xPos n|) : dipTerm n X = 0 := by
  unfold dipTerm
  rw [psi_of_one_le_abs, mul_zero]
  rw [abs_div, abs_of_pos (wRad_pos n), one_le_div (wRad_pos n)]
  exact h

lemma iteratedDeriv_affine (j : ℕ) (f : ℝ → ℝ) (hf : ContDiff ℝ ∞ f) (a b X : ℝ) :
    iteratedDeriv j (fun y => f (a * y + b)) X = a ^ j * iteratedDeriv j f (a * X + b) := by
  induction j generalizing X with
  | zero => simp
  | succ j ih =>
    rw [iteratedDeriv_succ]
    have heq : iteratedDeriv j (fun y => f (a * y + b)) =
        fun y => a ^ j * iteratedDeriv j f (a * y + b) := funext ih
    rw [heq]
    have hfd : DifferentiableAt ℝ (iteratedDeriv j f) (a * X + b) :=
      (hf.differentiable_iteratedDeriv j (by exact_mod_cast (WithTop.coe_lt_top j))) (a * X + b)
    have hlin : HasDerivAt (fun y : ℝ => a * y + b) (a * 1) X :=
      ((hasDerivAt_id X).const_mul a).add_const b
    have hcomp : HasDerivAt (fun y => a ^ j * iteratedDeriv j f (a * y + b)) _ X :=
      (hfd.hasDerivAt.comp X hlin).const_mul (a ^ j)
    rw [hcomp.deriv, ← iteratedDeriv_succ]; ring

lemma iteratedDeriv_dipTerm (j n : ℕ) (X : ℝ) :
    iteratedDeriv j (dipTerm n) X =
      aAmp n * (wRad n)⁻¹ ^ j * iteratedDeriv j psi ((X - xPos n) / wRad n) := by
  unfold dipTerm
  rw [iteratedDeriv_const_mul_field]
  have hcomp : (fun y : ℝ => psi ((y - xPos n) / wRad n)) =
      fun y : ℝ => psi ((wRad n)⁻¹ * y + (-xPos n * (wRad n)⁻¹)) := by
    ext y; congr 1; ring
  rw [hcomp, iteratedDeriv_affine j psi contDiff_psi]
  have harg : (wRad n)⁻¹ * X + -xPos n * (wRad n)⁻¹ = (X - xPos n) / wRad n := by ring
  rw [harg]; ring

lemma summable_dipWeight (j : ℕ) : Summable (fun n : ℕ => aAmp n * (wRad n)⁻¹ ^ j) := by
  have hpow : ∀ n : ℕ, aAmp n * (wRad n)⁻¹ ^ j ≤
      (4 : ℝ) ^ j * (Nat.factorial (2 * j) : ℝ) * ((Real.exp (-1)) ^ n) := by
    intro n
    set m : ℝ := (n : ℝ) + 10
    have hm : 10 ≤ m := by dsimp [m]; linarith [Nat.cast_nonneg (α := ℝ) n]
    have hmp : 0 < m := by linarith
    have hw : (wRad n)⁻¹ = 4 * m ^ 2 := by unfold wRad; dsimp [m]; rw [one_div, inv_inv]
    rw [hw, mul_pow, ← pow_mul]
    have hfac : m ^ (2 * j) ≤ (Nat.factorial (2 * j) : ℝ) * Real.exp m := by
      have := Real.pow_div_factorial_le_exp m hmp.le (2 * j)
      rw [div_le_iff₀ (Nat.cast_pos.mpr (Nat.factorial_pos _))] at this; linarith
    have hexp : Real.exp (-(m ^ 2)) * Real.exp m ≤ (Real.exp (-1)) ^ n := by
      rw [← Real.exp_add, ← Real.exp_nat_mul]
      apply Real.exp_le_exp.mpr
      dsimp [m]; nlinarith [Nat.cast_nonneg (α := ℝ) n]
    have h4 : (0 : ℝ) ≤ (4 : ℝ) ^ j := by positivity
    calc aAmp n * ((4 : ℝ) ^ j * m ^ (2 * j))
        = (4 : ℝ) ^ j * (Real.exp (-(m ^ 2)) * m ^ (2 * j)) := by unfold aAmp; dsimp [m]; ring
      _ ≤ (4 : ℝ) ^ j * (Real.exp (-(m ^ 2)) * ((Nat.factorial (2 * j) : ℝ) * Real.exp m)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hfac (Real.exp_pos _).le) h4
      _ = (4 : ℝ) ^ j * (Nat.factorial (2 * j) : ℝ) * (Real.exp (-(m ^ 2)) * Real.exp m) := by ring
      _ ≤ (4 : ℝ) ^ j * (Nat.factorial (2 * j) : ℝ) * ((Real.exp (-1)) ^ n) :=
          mul_le_mul_of_nonneg_left hexp (by positivity)
  refine Summable.of_nonneg_of_le (fun n => mul_nonneg (aAmp_pos n).le
    (pow_nonneg (inv_pos.mpr (wRad_pos n)).le j)) hpow ?_
  refine (summable_geometric_of_lt_one (Real.exp_pos _).le ?_).mul_left _
  exact Real.exp_lt_one_iff.mpr (by norm_num)

noncomputable def dipSum (X : ℝ) : ℝ := ∑' n : ℕ, dipTerm n X

lemma norm_iteratedDeriv_dipTerm_le (j : ℕ) {M : ℝ} (hM : ∀ t, |iteratedDeriv j psi t| ≤ M)
    (n : ℕ) (X : ℝ) :
    ‖iteratedDeriv j (dipTerm n) X‖ ≤ M * (aAmp n * (wRad n)⁻¹ ^ j) := by
  have hw0 : 0 ≤ aAmp n * (wRad n)⁻¹ ^ j :=
    mul_nonneg (aAmp_pos n).le (pow_nonneg (inv_pos.mpr (wRad_pos n)).le j)
  rw [Real.norm_eq_abs, iteratedDeriv_dipTerm, abs_mul, abs_of_nonneg hw0, mul_comm M]
  exact mul_le_mul_of_nonneg_left (hM _) hw0

lemma hasDerivAt_iterated_dipSum :
    ∀ j : ℕ, (∀ X, iteratedDeriv j dipSum X = ∑' n : ℕ, iteratedDeriv j (dipTerm n) X) ∧
      ∀ X, HasDerivAt (iteratedDeriv j dipSum)
        (∑' n : ℕ, iteratedDeriv (j + 1) (dipTerm n) X) X := by
  have hstep : ∀ j X, HasDerivAt (fun y => ∑' n : ℕ, iteratedDeriv j (dipTerm n) y)
      (∑' n : ℕ, iteratedDeriv (j + 1) (dipTerm n) X) X := by
    intro j X
    obtain ⟨M1, _, hM1⟩ := iteratedDeriv_psi_bound (j + 1)
    obtain ⟨M0, _, hM0⟩ := iteratedDeriv_psi_bound j
    have hBs : Summable (fun n => M1 * (aAmp n * (wRad n)⁻¹ ^ (j + 1))) :=
      (summable_dipWeight (j + 1)).mul_left M1
    have hsum0 : Summable (fun n => iteratedDeriv j (dipTerm n) X) :=
      ((summable_dipWeight j).mul_left M0).of_norm_bounded
        (fun n => norm_iteratedDeriv_dipTerm_le j hM0 n X)
    have hd : ∀ n (y : ℝ), HasDerivAt (iteratedDeriv j (dipTerm n))
        (iteratedDeriv (j + 1) (dipTerm n) y) y := by
      intro n y
      rw [iteratedDeriv_succ]
      exact ((contDiff_dipTerm n).differentiable_iteratedDeriv j
        (by exact_mod_cast (WithTop.coe_lt_top j)) y).hasDerivAt
    exact hasDerivAt_tsum hBs hd (fun n y => norm_iteratedDeriv_dipTerm_le (j + 1) hM1 n y) hsum0 X
  intro j
  induction j with
  | zero =>
    refine ⟨fun X => by simp [dipSum], fun X => ?_⟩
    exact (hstep 0 X).congr_of_eventuallyEq (Eventually.of_forall fun y => by simp [dipSum])
  | succ j ih =>
    have heq : ∀ X, iteratedDeriv (j + 1) dipSum X =
        ∑' n : ℕ, iteratedDeriv (j + 1) (dipTerm n) X := fun X => by
      rw [iteratedDeriv_succ]; exact (ih.2 X).deriv
    refine ⟨heq, fun X => ?_⟩
    exact (hstep (j + 1) X).congr_of_eventuallyEq (Eventually.of_forall fun y => heq y)

lemma contDiff_dipSum : ContDiff ℝ ∞ dipSum :=
  contDiff_infty.mpr fun _ =>
    contDiff_of_differentiable_iteratedDeriv fun k _ X =>
      ((hasDerivAt_iterated_dipSum k).2 X).differentiableAt

lemma dipSum_bound_C2 : ∃ B : ℝ, 0 < B ∧
    ∀ X : ℝ, |dipSum X| ≤ B ∧ |deriv dipSum X| ≤ B ∧ |deriv (deriv dipSum) X| ≤ B := by
  have hb : ∀ j : ℕ, ∃ Bj : ℝ, 0 ≤ Bj ∧ ∀ X, |iteratedDeriv j dipSum X| ≤ Bj := by
    intro j
    obtain ⟨M, hM0, hM⟩ := iteratedDeriv_psi_bound j
    have hs := (summable_dipWeight j).mul_left M
    refine ⟨∑' n, M * (aAmp n * (wRad n)⁻¹ ^ j),
      tsum_nonneg fun n => mul_nonneg hM0 (mul_nonneg (aAmp_pos n).le
        (pow_nonneg (inv_pos.mpr (wRad_pos n)).le j)), fun X => ?_⟩
    rw [(hasDerivAt_iterated_dipSum j).1 X, ← Real.norm_eq_abs]
    have hle := fun n => norm_iteratedDeriv_dipTerm_le j hM n X
    have hsn : Summable (fun n => ‖iteratedDeriv j (dipTerm n) X‖) :=
      hs.of_nonneg_of_le (fun _ => norm_nonneg _) hle
    exact (norm_tsum_le_tsum_norm hsn).trans (hsn.tsum_le_tsum hle hs)
  obtain ⟨B0, hB0, h0⟩ := hb 0
  obtain ⟨B1, hB1, h1⟩ := hb 1
  obtain ⟨B2, hB2, h2⟩ := hb 2
  refine ⟨B0 + B1 + B2 + 1, by linarith, fun X => ?_⟩
  have e0 := h0 X; rw [iteratedDeriv_zero] at e0
  have e1 := h1 X; rw [iteratedDeriv_one] at e1
  have e2 := h2 X; rw [iteratedDeriv_succ, iteratedDeriv_one] at e2
  exact ⟨by linarith, by linarith, by linarith⟩

lemma dipSum_nonneg (X : ℝ) : 0 ≤ dipSum X :=
  tsum_nonneg fun n => mul_nonneg (aAmp_pos n).le (psi_nonneg _)

lemma dipSum_eq_zero_outside {X : ℝ} (hX : X ∉ Ioo (0 : ℝ) (1 / 4 : ℝ)) : dipSum X = 0 := by
  unfold dipSum
  have hz : ∀ n, dipTerm n X = 0 := fun n => dipTerm_eq_zero <| by
    by_contra h
    exact hX (dip_supp_subset (lt_of_not_ge h).le)
  simp [hz]

lemma dipSum_eq_single_near (n : ℕ) {X : ℝ} (hX : |X - xPos n| < (3 / 2 : ℝ) * wRad n) :
    dipSum X = dipTerm n X := by
  unfold dipSum
  refine tsum_eq_single n fun m hmn => dipTerm_eq_zero ?_
  have := dip_disjoint hmn.symm hX
  linarith [wRad_pos m]

noncomputable def Phi (eps X : ℝ) : ℝ := -eps * dipSum X

noncomputable def curvDip (eps : ℝ) (n : ℕ) : ℝ :=
  6 * Real.exp (-3) * eps * aAmp n / (wRad n) ^ 2

lemma contDiff_Phi (eps : ℝ) : ContDiff ℝ ∞ (Phi eps) :=
  contDiff_const.mul contDiff_dipSum

lemma Phi_nonpos {eps : ℝ} (heps : 0 < eps) (X : ℝ) : Phi eps X ≤ 0 :=
  mul_nonpos_of_nonpos_of_nonneg (by linarith) (dipSum_nonneg X)

lemma Phi_eq_zero_outside (eps : ℝ) {X : ℝ} (hX : X ∉ Ioo (0 : ℝ) (1 / 4 : ℝ)) :
    Phi eps X = 0 := by
  simp [Phi, dipSum_eq_zero_outside hX]

lemma Phi_at_xPos (eps : ℝ) (n : ℕ) : Phi eps (xPos n) = -eps * aAmp n * Real.exp (-3) := by
  unfold Phi
  rw [dipSum_eq_single_near n (by simp; linarith [wRad_pos n])]
  simp [dipTerm, psi_zero]; ring

lemma deriv_Phi_at_xPos (eps : ℝ) (n : ℕ) : deriv (Phi eps) (xPos n) = 0 := by
  have heq : Phi eps =ᶠ[𝓝 (xPos n)] fun X => -eps * dipTerm n X := by
    filter_upwards [Metric.ball_mem_nhds (xPos n)
      (show (0 : ℝ) < (3 / 2 : ℝ) * wRad n by linarith [wRad_pos n])] with X hX
    rw [Metric.mem_ball, Real.dist_eq] at hX
    simp [Phi, dipSum_eq_single_near n hX]
  rw [heq.deriv_eq, deriv_const_mul_field]
  have h1 := iteratedDeriv_dipTerm 1 n (xPos n)
  rw [iteratedDeriv_one, iteratedDeriv_one] at h1
  simp [h1, deriv_psi_zero]

lemma deriv2_Phi_at_xPos (eps : ℝ) (n : ℕ) :
    deriv (deriv (Phi eps)) (xPos n) = curvDip eps n := by
  have heq : Phi eps =ᶠ[𝓝 (xPos n)] fun X => -eps * dipTerm n X := by
    filter_upwards [Metric.ball_mem_nhds (xPos n)
      (show (0 : ℝ) < (3 / 2 : ℝ) * wRad n by linarith [wRad_pos n])] with X hX
    rw [Metric.mem_ball, Real.dist_eq] at hX
    simp [Phi, dipSum_eq_single_near n hX]
  have hi : iteratedDeriv 2 (Phi eps) (xPos n) =
      iteratedDeriv 2 (fun X => -eps * dipTerm n X) (xPos n) := heq.iteratedDeriv_eq 2
  have h2 : ∀ f : ℝ → ℝ, iteratedDeriv 2 f (xPos n) = deriv (deriv f) (xPos n) := fun f => by
    rw [iteratedDeriv_succ, iteratedDeriv_one]
  rw [← h2, hi, iteratedDeriv_const_mul_field, iteratedDeriv_dipTerm,
    sub_self, zero_div, iteratedDeriv_succ, iteratedDeriv_one, deriv2_psi_zero]
  have hwne : wRad n ≠ 0 := (wRad_pos n).ne'
  unfold curvDip; field_simp

lemma curvDip_pos {eps : ℝ} (heps : 0 < eps) (n : ℕ) : 0 < curvDip eps n := by
  unfold curvDip
  exact div_pos (mul_pos (mul_pos (mul_pos (by norm_num) (Real.exp_pos _)) heps) (aAmp_pos n))
    (sq_pos_of_pos (wRad_pos n))

lemma tendsto_curvDip_zero (eps : ℝ) : Tendsto (curvDip eps) atTop (𝓝 0) := by
  have hs : Summable (curvDip eps) := by
    have heq : curvDip eps = fun n => (6 * Real.exp (-3) * eps) * (aAmp n * (wRad n)⁻¹ ^ 2) := by
      ext n; unfold curvDip; field_simp
    rw [heq]; exact (summable_dipWeight 2).mul_left _
  exact hs.tendsto_atTop_zero

lemma Phi_sub_lt_parabola {eps : ℝ} (heps : 0 < eps) (n : ℕ) {X : ℝ} (hX : X ≠ xPos n) :
    Phi eps X - Phi eps (xPos n) < (curvDip eps n / 2) * (X - xPos n) ^ 2 := by
  have ha := aAmp_pos n
  have hw := wRad_pos n
  by_cases hnear : |X - xPos n| < wRad n
  · have hval : Phi eps X = -eps * aAmp n * psi ((X - xPos n) / wRad n) := by
      unfold Phi
      rw [dipSum_eq_single_near n (by linarith)]
      unfold dipTerm; ring
    rw [hval, Phi_at_xPos]
    set t : ℝ := (X - xPos n) / wRad n
    have ht : t ≠ 0 := div_ne_zero (sub_ne_zero.mpr hX) hw.ne'
    have hpsi := mul_lt_mul_of_pos_left (psi_zero_sub_lt ht) (mul_pos heps ha)
    rw [psi_zero] at hpsi
    have hrhs : (curvDip eps n / 2) * (X - xPos n) ^ 2 =
        eps * aAmp n * (3 * Real.exp (-3) * t ^ 2) := by
      have hwne : wRad n ≠ 0 := hw.ne'
      simp only [curvDip, t]; field_simp; ring
    rw [hrhs]; linarith
  · replace hnear : wRad n ≤ |X - xPos n| := le_of_not_gt hnear
    have hsq : wRad n ^ 2 ≤ (X - xPos n) ^ 2 := by nlinarith [sq_abs (X - xPos n)]
    have h0 : Phi eps X ≤ 0 := Phi_nonpos heps X
    rw [Phi_at_xPos]
    have h1 : (curvDip eps n / 2) * wRad n ^ 2 = 3 * Real.exp (-3) * eps * aAmp n := by
      have hwne : wRad n ≠ 0 := hw.ne'
      unfold curvDip; field_simp; ring
    have h2 : (curvDip eps n / 2) * wRad n ^ 2 ≤ (curvDip eps n / 2) * (X - xPos n) ^ 2 :=
      mul_le_mul_of_nonneg_left hsq (by linarith [curvDip_pos heps n])
    have he3 : 0 < eps * aAmp n * Real.exp (-3) := mul_pos (mul_pos heps ha) (Real.exp_pos _)
    linarith

lemma distSq_strict_min {eps : ℝ} (heps : 0 < eps) (n : ℕ) {u : ℝ}
    (hu0 : 0 < u) (hu1 : u < 1 / curvDip eps n) {X : ℝ} (hX : X ≠ xPos n) :
    u ^ 2 < (xPos n - X) ^ 2 + (Phi eps (xPos n) + u - Phi eps X) ^ 2 := by
  have hc := curvDip_pos heps n
  have hlt : u * curvDip eps n < 1 := (lt_div_iff₀ hc).mp hu1
  suffices 0 < (X - xPos n) ^ 2 + (Phi eps X - Phi eps (xPos n)) ^ 2 -
      2 * u * (Phi eps X - Phi eps (xPos n)) by linarith
  have hdx : 0 < (X - xPos n) ^ 2 := sq_pos_of_ne_zero (sub_ne_zero.mpr hX)
  have hdy : 0 ≤ (Phi eps X - Phi eps (xPos n)) ^ 2 := sq_nonneg _
  by_cases hsign : Phi eps X - Phi eps (xPos n) ≤ 0
  · have : 0 ≤ -2 * u * (Phi eps X - Phi eps (xPos n)) :=
      mul_nonneg_of_nonpos_of_nonpos (by linarith) hsign
    linarith
  · replace hsign : 0 < Phi eps X - Phi eps (xPos n) := lt_of_not_ge hsign
    have hpar := Phi_sub_lt_parabola heps n hX
    have hmul : 2 * u * (Phi eps X - Phi eps (xPos n)) < (X - xPos n) ^ 2 := by
      calc 2 * u * (Phi eps X - Phi eps (xPos n))
          < 2 * u * ((curvDip eps n / 2) * (X - xPos n) ^ 2) :=
            mul_lt_mul_of_pos_left hpar (by linarith)
        _ = (u * curvDip eps n) * (X - xPos n) ^ 2 := by ring
        _ < 1 * (X - xPos n) ^ 2 := mul_lt_mul_of_pos_right hlt hdx
        _ = (X - xPos n) ^ 2 := one_mul _
    linarith

/-! ### Euclidean distance to the graph of `Phi eps`: smoothness and Hessian `-(n + 1)` -/

noncomputable def graphDist (eps : ℝ) (P : ℝ × ℝ) : ℝ :=
  ⨅ X : ℝ, Real.sqrt ((P.1 - X) ^ 2 + (P.2 - Phi eps X) ^ 2)

lemma graphDist_bddBelow (eps : ℝ) (P : ℝ × ℝ) :
    BddBelow (range fun X : ℝ => Real.sqrt ((P.1 - X) ^ 2 + (P.2 - Phi eps X) ^ 2)) :=
  ⟨0, by rintro _ ⟨X, rfl⟩; exact Real.sqrt_nonneg _⟩

lemma graphDist_attained (eps : ℝ) (P : ℝ × ℝ) :
    ∃ X : ℝ, Real.sqrt ((P.1 - X) ^ 2 + (P.2 - Phi eps X) ^ 2) = graphDist eps P := by
  let d : ℝ → ℝ := fun X => Real.sqrt ((P.1 - X) ^ 2 + (P.2 - Phi eps X) ^ 2)
  set R : ℝ := d P.1 + 1
  have hd_cont : Continuous d := by
    have := (contDiff_Phi eps).continuous
    fun_prop
  have hP1 : P.1 ∈ Icc (P.1 - R) (P.1 + R) := by
    have h0 : 0 ≤ d P.1 := Real.sqrt_nonneg _
    exact ⟨by linarith, by linarith⟩
  obtain ⟨X₀, _, hX₀min⟩ := isCompact_Icc.exists_isMinOn ⟨P.1, hP1⟩ hd_cont.continuousOn
  refine ⟨X₀, le_antisymm ?_ (ciInf_le (graphDist_bddBelow eps P) X₀)⟩
  refine le_ciInf fun X => ?_
  by_cases hX : X ∈ Icc (P.1 - R) (P.1 + R)
  · exact hX₀min hX
  · have hle1 : d X₀ ≤ d P.1 := hX₀min hP1
    have hR : R < |P.1 - X| := by
      rw [mem_Icc, not_and_or] at hX
      rcases hX with h | h
      · exact lt_abs.mpr (Or.inl (by linarith))
      · exact lt_abs.mpr (Or.inr (by linarith))
    have hge : |P.1 - X| ≤ d X := by
      dsimp [d]
      rw [← Real.sqrt_sq_eq_abs]
      exact Real.sqrt_le_sqrt (by nlinarith [sq_nonneg (P.2 - Phi eps X)])
    have hRd : d P.1 + 1 = R := rfl
    linarith

lemma implicit_minimizer {eps : ℝ} (heps : 0 < eps) (n : ℕ)
    (hc : curvDip eps n < 1 / 10) :
    let u := 1 / curvDip eps n - 1 / ((n : ℝ) + 1)
    let P₀ : ℝ × ℝ := (xPos n, Phi eps (xPos n) + u)
    let jac := 1 - u * curvDip eps n
    9 < u ∧ 0 < jac ∧
    ∃ Xstar : ℝ × ℝ → ℝ,
      ContDiffAt ℝ ∞ Xstar P₀ ∧
      Xstar P₀ = xPos n ∧
      deriv (fun x => Xstar (x, P₀.2)) P₀.1 = 1 / jac ∧
      (∀ᶠ P in 𝓝 P₀, (Xstar P - P.1) + (Phi eps (Xstar P) - P.2) * deriv (Phi eps) (Xstar P) = 0) ∧
      (graphDist eps =ᶠ[𝓝 P₀]
        fun P => Real.sqrt ((P.1 - Xstar P) ^ 2 + (P.2 - Phi eps (Xstar P)) ^ 2)) := by
  intro u P₀ jac
  have hcp : 0 < curvDip eps n := curvDip_pos heps n
  have hn1 : (1 : ℝ) ≤ (n : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) n]
  have hn1p : (0 : ℝ) < (n : ℝ) + 1 := by linarith
  have hinv : 10 < 1 / curvDip eps n := by rw [lt_div_iff₀ hcp]; linarith
  have h1n : 1 / ((n : ℝ) + 1) ≤ 1 := div_le_one_of_le₀ hn1 hn1p.le
  have hu9 : 9 < u := by dsimp [u]; linarith
  have hu0 : 0 < u := by linarith
  have hu1 : u < 1 / curvDip eps n := by
    dsimp [u]; linarith [div_pos (zero_lt_one' ℝ) hn1p]
  have hjac_val : jac = curvDip eps n / ((n : ℝ) + 1) := by
    dsimp [jac, u]; field_simp; ring
  have hjac_pos : 0 < jac := by rw [hjac_val]; positivity
  have hjac_ne : jac ≠ 0 := hjac_pos.ne'
  let Φ : ℝ → ℝ := Phi eps
  let Φ' : ℝ → ℝ := deriv Φ
  have hΦ : ContDiff ℝ ∞ Φ := contDiff_Phi eps
  have hΦ' : ContDiff ℝ ∞ Φ' := (contDiff_infty_iff_deriv.mp hΦ).2
  let F : (ℝ × ℝ) × ℝ → ℝ := fun q => (q.2 - q.1.1) + (Φ q.2 - q.1.2) * Φ' q.2
  have hF_smooth : ContDiff ℝ ∞ F := by dsimp [F]; fun_prop
  have hFP0 : F (P₀, xPos n) = 0 := by
    dsimp [F, P₀, Φ, Φ']; rw [deriv_Phi_at_xPos]; ring
  have hFX : HasDerivAt (fun X => F (P₀, X)) jac (xPos n) := by
    have h1 : HasDerivAt (fun X => X - P₀.1) 1 (xPos n) := (hasDerivAt_id _).sub_const _
    have h2 : HasDerivAt (fun X => Φ X - P₀.2) 0 (xPos n) := by
      have := (hΦ.differentiable (by simp) (xPos n)).hasDerivAt.sub_const P₀.2
      rwa [show deriv Φ (xPos n) = 0 from deriv_Phi_at_xPos eps n] at this
    have h3 : HasDerivAt Φ' (curvDip eps n) (xPos n) := by
      have := (hΦ'.differentiable (by simp) (xPos n)).hasDerivAt
      rwa [show deriv Φ' (xPos n) = curvDip eps n from deriv2_Phi_at_xPos eps n] at this
    have hmul : HasDerivAt (fun X => (Φ X - P₀.2) * Φ' X)
        (0 * Φ' (xPos n) + (Φ (xPos n) - P₀.2) * curvDip eps n) (xPos n) := h2.mul h3
    have hval : Φ (xPos n) - P₀.2 = -u := by dsimp [P₀, Φ]; ring
    have hsum : HasDerivAt (fun X => F (P₀, X)) _ (xPos n) := h1.add hmul
    convert hsum using 1; rw [hval]; dsimp [jac]; ring
  have hdF_P1 : HasDerivAt (fun x => F ((x, P₀.2), xPos n)) (-1) P₀.1 := by
    have heq : (fun x : ℝ => F ((x, P₀.2), xPos n)) = fun x => xPos n - x := by
      ext x; dsimp [F, Φ', Φ]; rw [deriv_Phi_at_xPos]; ring
    rw [heq]
    have hs : HasDerivAt (fun x : ℝ => xPos n - x) (0 - 1) P₀.1 :=
      (hasDerivAt_const P₀.1 (xPos n)).sub (hasDerivAt_id P₀.1)
    convert hs using 1; norm_num
  have hdF_P2 : HasDerivAt (fun y => F ((P₀.1, y), xPos n)) 0 P₀.2 := by
    have heq : (fun y : ℝ => F ((P₀.1, y), xPos n)) = fun _ => xPos n - P₀.1 := by
      ext y; dsimp [F, Φ', Φ]; rw [deriv_Phi_at_xPos]; ring
    rw [heq]; exact hasDerivAt_const P₀.2 _
  have hdF_apply : ∀ v : (ℝ × ℝ) × ℝ,
      fderiv ℝ F (P₀, xPos n) v = -v.1.1 + jac * v.2 := by
    intro v
    have hfd : DifferentiableAt ℝ F (P₀, xPos n) :=
      hF_smooth.contDiffAt.differentiableAt (by simp)
    have e1 : fderiv ℝ F (P₀, xPos n) ((1, 0), 0) = -1 := by
      have hc : HasDerivAt (fun x : ℝ => ((x, P₀.2), xPos n)) (((1, 0), 0) : (ℝ × ℝ) × ℝ) P₀.1 :=
        ((hasDerivAt_id P₀.1).prodMk (hasDerivAt_const P₀.1 P₀.2)).prodMk
          (hasDerivAt_const P₀.1 (xPos n))
      have hfd1 : HasFDerivAt F (fderiv ℝ F (P₀, xPos n)) ((P₀.1, P₀.2), xPos n) := hfd.hasFDerivAt
      exact (HasFDerivAt.comp_hasDerivAt (f := fun x : ℝ => ((x, P₀.2), xPos n)) P₀.1 hfd1 hc).unique
        hdF_P1
    have e2 : fderiv ℝ F (P₀, xPos n) ((0, 1), 0) = 0 := by
      have hc : HasDerivAt (fun y : ℝ => ((P₀.1, y), xPos n)) (((0, 1), 0) : (ℝ × ℝ) × ℝ) P₀.2 :=
        ((hasDerivAt_const P₀.2 P₀.1).prodMk (hasDerivAt_id P₀.2)).prodMk
          (hasDerivAt_const P₀.2 (xPos n))
      have hfd2 : HasFDerivAt F (fderiv ℝ F (P₀, xPos n)) ((P₀.1, P₀.2), xPos n) := hfd.hasFDerivAt
      exact (HasFDerivAt.comp_hasDerivAt (f := fun y : ℝ => ((P₀.1, y), xPos n)) P₀.2 hfd2 hc).unique
        hdF_P2
    have e3 : fderiv ℝ F (P₀, xPos n) ((0, 0), 1) = jac := by
      have hc : HasDerivAt (fun X : ℝ => (P₀, X)) ((0, 0), 1) (xPos n) :=
        (hasDerivAt_const (xPos n) P₀).prodMk (hasDerivAt_id (xPos n))
      exact (HasFDerivAt.comp_hasDerivAt (x := xPos n) hfd.hasFDerivAt hc).unique hFX
    have hsplit : v = v.1.1 • (((1, 0), 0) : (ℝ × ℝ) × ℝ) +
        v.1.2 • (((0, 1), 0) : (ℝ × ℝ) × ℝ) + v.2 • (((0, 0), 1) : (ℝ × ℝ) × ℝ) := by
      ext <;> simp
    conv_lhs => rw [hsplit]
    rw [map_add, map_add, map_smul, map_smul, map_smul, e1, e2, e3]
    simp; ring
  let G : (ℝ × ℝ) × ℝ → (ℝ × ℝ) × ℝ := fun q => (q.1, F q)
  have hG_smooth : ContDiff ℝ ∞ G := contDiff_fst.prodMk hF_smooth
  let dG_equiv : ((ℝ × ℝ) × ℝ) ≃L[ℝ] ((ℝ × ℝ) × ℝ) :=
    { toLinearEquiv :=
        { toFun := fun v => (v.1, -v.1.1 + jac * v.2)
          map_add' := fun v w => Prod.ext (by ext <;> simp) (by dsimp; ring)
          map_smul' := fun c v => Prod.ext (by ext <;> simp) (by dsimp; ring)
          invFun := fun w => (w.1, (w.2 + w.1.1) / jac)
          left_inv := fun v => by ext <;> simp [hjac_ne]
          right_inv := fun w => by ext <;> simp [mul_div_cancel₀ _ hjac_ne] }
      continuous_toFun := by fun_prop
      continuous_invFun := by fun_prop }
  have hdG_fderiv : HasFDerivAt G (dG_equiv : ((ℝ × ℝ) × ℝ) →L[ℝ] ((ℝ × ℝ) × ℝ))
      (P₀, xPos n) := by
    have h1 : HasFDerivAt (fun q : (ℝ × ℝ) × ℝ => q.1)
        (ContinuousLinearMap.fst ℝ (ℝ × ℝ) ℝ) (P₀, xPos n) := hasFDerivAt_fst
    have h2 := (hF_smooth.contDiffAt (x := (P₀, xPos n)).differentiableAt (by simp)).hasFDerivAt
    have h12 : HasFDerivAt G ((ContinuousLinearMap.fst ℝ (ℝ × ℝ) ℝ).prod
        (fderiv ℝ F (P₀, xPos n))) (P₀, xPos n) := h1.prodMk h2
    convert h12 using 1
    apply ContinuousLinearMap.ext; intro ⟨⟨v1, v2⟩, v3⟩
    ext <;> simp [dG_equiv, hdF_apply]
  have hne0 : (∞ : WithTop ℕ∞) ≠ 0 := by simp
  have hdG_strict := hG_smooth.contDiffAt.hasStrictFDerivAt' hdG_fderiv hne0
  let e := hdG_strict.toOpenPartialHomeomorph G
  have hmem_src : (P₀, xPos n) ∈ e.source := hdG_strict.mem_toOpenPartialHomeomorph_source
  have he_map : G (P₀, xPos n) = (P₀, 0) := by simp [G, hFP0]
  have hmem_tgt : (P₀, (0 : ℝ)) ∈ e.target := by
    rw [← he_map]; exact hdG_strict.image_mem_toOpenPartialHomeomorph_target
  let invG := hG_smooth.contDiffAt.localInverse hdG_fderiv hne0
  have hinvG_eq : invG = e.symm := hdG_strict.localInverse_def
  have he_inv_smooth : ContDiffAt ℝ ∞ invG (P₀, 0) := by
    rw [← he_map]; exact hG_smooth.contDiffAt.to_localInverse hdG_fderiv hne0
  let Xstar : ℝ × ℝ → ℝ := fun P => (invG (P, 0)).2
  have hpair_smooth : ContDiff ℝ ∞ (fun Q : ℝ × ℝ => (Q, (0 : ℝ))) :=
    contDiff_id.prodMk contDiff_const
  have hXstar_smooth : ContDiffAt ℝ ∞ Xstar P₀ :=
    contDiffAt_snd.comp P₀ (he_inv_smooth.comp P₀ hpair_smooth.contDiffAt)
  have hXstar_P0 : Xstar P₀ = xPos n := by
    dsimp [Xstar, invG]
    rw [← he_map, hG_smooth.contDiffAt.localInverse_apply_image hdG_fderiv hne0]
  obtain ⟨δ, hδ0, hδ_src⟩ := Metric.isOpen_iff.mp e.open_source (P₀, xPos n) hmem_src
  have huniq_local : ∀ P X, dist P P₀ < δ → |X - xPos n| < δ → F (P, X) = 0 → X = Xstar P := by
    intro P X hP hX hF0
    have hq_src : (P, X) ∈ e.source := hδ_src <| by
      rw [Metric.mem_ball, Prod.dist_eq]
      exact max_lt hP (by simpa [Real.dist_eq] using hX)
    have hli : e.symm (G (P, X)) = (P, X) := e.left_inv hq_src
    have hGX : G (P, X) = (P, 0) := by simp [G, hF0]
    rw [hGX, ← hinvG_eq] at hli
    exact (congr_arg Prod.snd hli).symm
  have hFX_zero : ∀ᶠ P in 𝓝 P₀, F (P, Xstar P) = 0 := by
    have htgt_ev : ∀ᶠ P in 𝓝 P₀, (P, (0 : ℝ)) ∈ e.target :=
      hpair_smooth.continuous.continuousAt.preimage_mem_nhds (e.open_target.mem_nhds hmem_tgt)
    filter_upwards [htgt_ev] with P htgt
    have hri : G (e.symm (P, 0)) = (P, 0) := e.right_inv htgt
    rw [← hinvG_eq] at hri
    have h1 : (invG (P, 0)).1 = P := congr_arg Prod.fst hri
    have h2 : F (invG (P, 0)) = 0 := congr_arg Prod.snd hri
    have hpair : invG (P, 0) = (P, Xstar P) := Prod.ext h1 rfl
    rwa [hpair] at h2
  -- Derivative of x ↦ Xstar (x, P₀.2) at P₀.1
  let inX : ℝ → ℝ × ℝ := fun x => (x, P₀.2)
  have hinX : ContDiff ℝ ∞ inX := contDiff_id.prodMk contDiff_const
  let xs : ℝ → ℝ := fun x => Xstar (x, P₀.2)
  have hxs_smooth : ContDiffAt ℝ ∞ xs P₀.1 :=
    ContDiffAt.comp (g := Xstar) (f := inX) P₀.1 hXstar_smooth hinX.contDiffAt
  have hxs_d : deriv xs P₀.1 = 1 / jac := by
    have hzero : (F ∘ fun x => (inX x, xs x)) =ᶠ[𝓝 P₀.1] 0 :=
      hinX.continuous.continuousAt.eventually hFX_zero
    have hc : HasDerivAt (fun x : ℝ => (inX x, xs x))
        (((1, 0), deriv xs P₀.1) : (ℝ × ℝ) × ℝ) P₀.1 :=
      ((hasDerivAt_id P₀.1).prodMk (hasDerivAt_const P₀.1 P₀.2)).prodMk
        (hxs_smooth.differentiableAt (by simp)).hasDerivAt
    have hfd : HasFDerivAt F (fderiv ℝ F (P₀, xPos n)) (inX P₀.1, xs P₀.1) := by
      have hp : (inX P₀.1, xs P₀.1) = (P₀, xPos n) := Prod.ext rfl hXstar_P0
      rw [hp]; exact (hF_smooth.contDiffAt.differentiableAt (by simp)).hasFDerivAt
    have hcomp := HasFDerivAt.comp_hasDerivAt (x := P₀.1) hfd hc
    rw [hdF_apply] at hcomp
    have h0 : -1 + jac * deriv xs P₀.1 = 0 := by
      have hd := hcomp.deriv
      rw [hzero.deriv_eq] at hd
      simpa using hd.symm
    rw [eq_div_iff hjac_ne]; linarith
  -- Global minimizers lie within δ of xPos n for P near P₀ (extracted for fast elaboration)
  have hmin_near : ∀ᶠ P in 𝓝 P₀, ∀ X : ℝ,
      Real.sqrt ((P.1 - X) ^ 2 + (P.2 - Φ X) ^ 2) = graphDist eps P →
      |X - xPos n| < δ := by
    clear hxs_d hxs_smooth xs hinX inX hFX_zero huniq_local hδ_src hXstar_P0 hXstar_smooth
      hpair_smooth Xstar he_inv_smooth hinvG_eq invG hmem_tgt he_map hmem_src e hdG_strict
      hne0 hdG_fderiv dG_equiv hG_smooth G hdF_apply hdF_P2 hdF_P1 hFX hFP0 hF_smooth F hΦ' Φ'
      hjac_ne hjac_pos hjac_val h1n hinv hn1p hn1 hcp hc
    set R : ℝ := u + 3
    have hRp : 0 < R := by dsimp [R]; linarith
    have hK_compact : IsCompact {X : ℝ | X ∈ Icc (P₀.1 - R) (P₀.1 + R) ∧ δ ≤ |X - xPos n|} :=
      isCompact_Icc.inter_right (isClosed_le continuous_const
        (continuous_abs.comp (continuous_id.sub continuous_const)))
    let dsq : ℝ × ℝ → ℝ → ℝ := fun P X => (P.1 - X) ^ 2 + (P.2 - Φ X) ^ 2
    have hgap : ∃ η : ℝ, 0 < η ∧ ∀ X ∈ Icc (P₀.1 - R) (P₀.1 + R), δ ≤ |X - xPos n| →
        u ^ 2 + η ≤ dsq P₀ X := by
      by_cases hne : {X : ℝ | X ∈ Icc (P₀.1 - R) (P₀.1 + R) ∧ δ ≤ |X - xPos n|}.Nonempty
      · have hcont : Continuous (dsq P₀) := by dsimp [dsq]; have := hΦ.continuous; fun_prop
        obtain ⟨Xm, hXm, hXmin⟩ := hK_compact.exists_isMinOn hne hcont.continuousOn
        have hne_x : Xm ≠ xPos n := fun heq => by
          have h2 : δ ≤ |Xm - xPos n| := hXm.2
          rw [heq, sub_self, abs_zero] at h2; linarith
        have hstrict : u ^ 2 < dsq P₀ Xm := distSq_strict_min heps n hu0 hu1 hne_x
        refine ⟨dsq P₀ Xm - u ^ 2, sub_pos.mpr hstrict, fun X hXI hXδ => ?_⟩
        have hm := hXmin ⟨hXI, hXδ⟩; dsimp [dsq] at hm ⊢; linarith
      · exact ⟨1, zero_lt_one, fun X hXI hXδ => False.elim (hne ⟨X, hXI, hXδ⟩)⟩
    obtain ⟨η, hη0, hη⟩ := hgap
    obtain ⟨MΦ, hMΦ⟩ := (isCompact_Icc (a := P₀.1 - R) (b := P₀.1 + R)).exists_bound_of_continuousOn
      hΦ.continuous.continuousOn
    set M1 : ℝ := max MΦ 1
    have hM1p : 0 ≤ M1 := (zero_le_one' ℝ).trans (le_max_right MΦ 1)
    set L : ℝ := 4 * (|P₀.1| + |P₀.2| + R + M1 + 2)
    have hLp : 0 < L := by positivity
    set ε₁ : ℝ := min (1 / 2) (η / (4 * L))
    have hε1 : 0 < ε₁ := lt_min (by norm_num) (div_pos hη0 (by positivity))
    have hε1_half : ε₁ ≤ 1 / 2 := min_le_left _ _
    filter_upwards [Metric.ball_mem_nhds P₀ hε1] with P hP X hXeq
    rw [Metric.mem_ball, Prod.dist_eq] at hP
    have hP1 : |P.1 - P₀.1| < ε₁ := by simpa [Real.dist_eq] using (le_max_left _ _).trans_lt hP
    have hP2 : |P.2 - P₀.2| < ε₁ := by simpa [Real.dist_eq] using (le_max_right _ _).trans_lt hP
    have hdiff : ∀ Z ∈ Icc (P₀.1 - R) (P₀.1 + R), |dsq P Z - dsq P₀ Z| < η / 3 := by
      intro Z hZI
      have hΦb0 : |Φ Z| ≤ MΦ := by simpa [Real.norm_eq_abs] using hMΦ Z hZI
      have hΦb : |Φ Z| ≤ M1 := hΦb0.trans (le_max_left MΦ 1)
      have hZ1 : |P₀.1 - Z| ≤ R := abs_le.mpr ⟨by linarith [hZI.2], by linarith [hZI.1]⟩
      have hZ2 : |P₀.2 - Φ Z| ≤ |P₀.2| + M1 := (abs_sub _ _).trans (by linarith)
      have halg : dsq P Z - dsq P₀ Z =
          (P.1 - P₀.1) * (P.1 - P₀.1 + 2 * (P₀.1 - Z)) +
          (P.2 - P₀.2) * (P.2 - P₀.2 + 2 * (P₀.2 - Φ Z)) := by dsimp [dsq]; ring
      have hb1 : |P.1 - P₀.1 + 2 * (P₀.1 - Z)| ≤ 1 + 2 * R := by
        refine (abs_add_le _ _).trans ?_
        have : |2 * (P₀.1 - Z)| = 2 * |P₀.1 - Z| := by rw [abs_mul]; norm_num
        linarith
      have hb2 : |P.2 - P₀.2 + 2 * (P₀.2 - Φ Z)| ≤ 1 + 2 * (|P₀.2| + M1) := by
        refine (abs_add_le _ _).trans ?_
        have : |2 * (P₀.2 - Φ Z)| = 2 * |P₀.2 - Φ Z| := by rw [abs_mul]; norm_num
        linarith
      have m1 : |(P.1 - P₀.1) * (P.1 - P₀.1 + 2 * (P₀.1 - Z))| ≤ ε₁ * (1 + 2 * R) := by
        rw [abs_mul]; exact mul_le_mul hP1.le hb1 (abs_nonneg _) hε1.le
      have m2 : |(P.2 - P₀.2) * (P.2 - P₀.2 + 2 * (P₀.2 - Φ Z))| ≤
          ε₁ * (1 + 2 * (|P₀.2| + M1)) := by
        rw [abs_mul]; exact mul_le_mul hP2.le hb2 (abs_nonneg _) hε1.le
      have hLge : (1 + 2 * R) + (1 + 2 * (|P₀.2| + M1)) ≤ L := by
        dsimp [L]; linarith [abs_nonneg P₀.1, abs_nonneg P₀.2]
      have htot : |dsq P Z - dsq P₀ Z| ≤ ε₁ * L := by
        calc |dsq P Z - dsq P₀ Z|
            ≤ |(P.1 - P₀.1) * (P.1 - P₀.1 + 2 * (P₀.1 - Z))| +
                |(P.2 - P₀.2) * (P.2 - P₀.2 + 2 * (P₀.2 - Φ Z))| := by
              rw [halg]; exact abs_add_le _ _
          _ ≤ ε₁ * ((1 + 2 * R) + (1 + 2 * (|P₀.2| + M1))) := by linarith
          _ ≤ ε₁ * L := mul_le_mul_of_nonneg_left hLge hε1.le
      have hεL : ε₁ * L ≤ η / 4 := by
        have := mul_le_mul_of_nonneg_right (min_le_right (1 / 2 : ℝ) (η / (4 * L))) hLp.le
        rwa [div_mul_eq_mul_div, mul_div_mul_right _ _ hLp.ne'] at this
      linarith
    have hx_in : xPos n ∈ Icc (P₀.1 - R) (P₀.1 + R) := by
      dsimp [P₀]; exact ⟨by linarith, by linarith⟩
    have hdx0 : dsq P₀ (xPos n) = u ^ 2 := by dsimp [dsq, P₀, Φ]; ring
    have hdxP : dsq P (xPos n) < u ^ 2 + η / 3 := by
      have := (abs_lt.mp (hdiff (xPos n) hx_in)).2; linarith
    have hsq_u1 : Real.sqrt (dsq P (xPos n)) < u + 1 := by
      have a1 : |P.1 - xPos n| < 1 / 2 := by dsimp [P₀] at hP1; linarith
      have a2 : |P.2 - Φ (xPos n)| < u + 1 / 2 := by
        have : P.2 - Φ (xPos n) = (P.2 - P₀.2) + u := by dsimp [P₀, Φ]; ring
        rw [this]
        refine (abs_add_le _ _).trans_lt ?_
        rw [abs_of_pos hu0]; linarith
      refine (Real.sqrt_lt' (by linarith)).mpr ?_
      dsimp [dsq]
      nlinarith [sq_abs (P.1 - xPos n), abs_nonneg (P.1 - xPos n),
        sq_abs (P.2 - Φ (xPos n)), abs_nonneg (P.2 - Φ (xPos n))]
    have hgd_le : graphDist eps P ≤ Real.sqrt (dsq P (xPos n)) :=
      ciInf_le (graphDist_bddBelow eps P) (xPos n)
    have hX_in : X ∈ Icc (P₀.1 - R) (P₀.1 + R) := by
      have h1 : |P.1 - X| ≤ graphDist eps P := by
        rw [← hXeq, ← Real.sqrt_sq_eq_abs]
        exact Real.sqrt_le_sqrt (by nlinarith [sq_nonneg (P.2 - Φ X)])
      have h3 : |P₀.1 - X| < u + 2 := by
        have : P₀.1 - X = (P₀.1 - P.1) + (P.1 - X) := by ring
        rw [this]
        refine (abs_add_le _ _).trans_lt ?_
        rw [abs_sub_comm P₀.1 P.1]; linarith
      have := abs_lt.mp h3; dsimp [R]; exact ⟨by linarith, by linarith⟩
    by_contra hfar
    replace hfar : δ ≤ |X - xPos n| := le_of_not_gt hfar
    have hlo : u ^ 2 + η ≤ dsq P₀ X := hη X hX_in hfar
    have hclose := (abs_lt.mp (hdiff X hX_in)).1
    have : Real.sqrt (dsq P (xPos n)) < Real.sqrt (dsq P X) :=
      Real.sqrt_lt_sqrt (by dsimp [dsq]; positivity) (by linarith)
    linarith
  have heq_gd : graphDist eps =ᶠ[𝓝 P₀]
      fun P => Real.sqrt ((P.1 - Xstar P) ^ 2 + (P.2 - Φ (Xstar P)) ^ 2) := by
    filter_upwards [hmin_near, Metric.ball_mem_nhds P₀ hδ0] with P hmn hPδ
    obtain ⟨Xm, hXm⟩ := graphDist_attained eps P
    have hXm_δ : |Xm - xPos n| < δ := hmn Xm hXm
    have hmin_sq : IsLocalMin (fun X => (P.1 - X) ^ 2 + (P.2 - Φ X) ^ 2) Xm :=
      Eventually.of_forall fun X => by
        have hle : Real.sqrt ((P.1 - Xm) ^ 2 + (P.2 - Φ Xm) ^ 2) ≤
            Real.sqrt ((P.1 - X) ^ 2 + (P.2 - Φ X) ^ 2) := by
          rw [hXm]; exact ciInf_le (graphDist_bddBelow eps P) X
        have := mul_self_le_mul_self (Real.sqrt_nonneg _) hle
        rwa [Real.mul_self_sqrt (by positivity), Real.mul_self_sqrt (by positivity)] at this
    have hd_sq : HasDerivAt (fun X => (P.1 - X) ^ 2 + (P.2 - Φ X) ^ 2) (2 * F (P, Xm)) Xm := by
      have s1 : HasDerivAt (fun X => (P.1 - X) ^ 2)
          ((2 : ℕ) * (P.1 - Xm) ^ (2 - 1) * (0 - 1)) Xm :=
        ((hasDerivAt_const Xm P.1).sub (hasDerivAt_id Xm)).pow 2
      have hΦd : HasDerivAt Φ (Φ' Xm) Xm := (hΦ.differentiable (by simp) Xm).hasDerivAt
      have s2 : HasDerivAt (fun X => (P.2 - Φ X) ^ 2)
          ((2 : ℕ) * (P.2 - Φ Xm) ^ (2 - 1) * (0 - Φ' Xm)) Xm :=
        ((hasDerivAt_const Xm P.2).sub hΦd).pow 2
      have s12 : HasDerivAt (fun X => (P.1 - X) ^ 2 + (P.2 - Φ X) ^ 2) _ Xm := s1.add s2
      convert s12 using 1; dsimp [F]; ring
    have hF0 : F (P, Xm) = 0 := by linarith [hmin_sq.hasDerivAt_eq_zero hd_sq]
    rw [← hXm, huniq_local P Xm (Metric.mem_ball.mp hPδ) hXm_δ hF0]
  exact ⟨hu9, hjac_pos, Xstar, hXstar_smooth, hXstar_P0, hxs_d, hFX_zero, heq_gd⟩

lemma graphDist_smooth_and_hessian {eps : ℝ} (heps : 0 < eps) (n : ℕ)
    (hc : curvDip eps n < 1 / 10) :
    let u := 1 / curvDip eps n - 1 / ((n : ℝ) + 1)
    let P₀ : ℝ × ℝ := (xPos n, Phi eps (xPos n) + u)
    9 < u ∧
    graphDist eps P₀ = u ∧
    ContDiffAt ℝ ∞ (graphDist eps) P₀ ∧
    deriv (fun x => graphDist eps (x, P₀.2)) P₀.1 = 0 ∧
    deriv (fun y => graphDist eps (P₀.1, y)) P₀.2 = 1 ∧
    deriv (deriv (fun x => graphDist eps (x, P₀.2))) P₀.1 = -((n : ℝ) + 1) := by
  intro u P₀
  obtain ⟨hu9, hjac_pos, Xstar, hXstar_smooth, hXstar_P0, hxs_d, hFX_zero, heq_gd⟩ :=
    implicit_minimizer heps n hc
  set jac : ℝ := 1 - u * curvDip eps n
  have hcp : 0 < curvDip eps n := curvDip_pos heps n
  have hn1p : (0 : ℝ) < (n : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) n]
  have hu0 : 0 < u := by linarith
  have hjac_ne : jac ≠ 0 := hjac_pos.ne'
  have hjac_val : jac = curvDip eps n / ((n : ℝ) + 1) := by
    dsimp [jac, u]; field_simp; ring
  let Φ : ℝ → ℝ := Phi eps
  let Φ' : ℝ → ℝ := deriv Φ
  have hΦ : ContDiff ℝ ∞ Φ := contDiff_Phi eps
  have hgd_P0 : graphDist eps P₀ = u := by
    have h0 : graphDist eps P₀ = Real.sqrt ((P₀.1 - Xstar P₀) ^ 2 + (P₀.2 - Φ (Xstar P₀)) ^ 2) :=
      heq_gd.self_of_nhds
    rw [h0, hXstar_P0]
    have hsq : (P₀.1 - xPos n) ^ 2 + (P₀.2 - Φ (xPos n)) ^ 2 = u ^ 2 := by
      dsimp [P₀, Φ]; ring
    rw [hsq, Real.sqrt_sq hu0.le]
  have hsq_pos : (P₀.1 - Xstar P₀) ^ 2 + (P₀.2 - Φ (Xstar P₀)) ^ 2 ≠ 0 := by
    rw [hXstar_P0]
    have hsq : (P₀.1 - xPos n) ^ 2 + (P₀.2 - Φ (xPos n)) ^ 2 = u ^ 2 := by
      dsimp [P₀, Φ]; ring
    rw [hsq]; positivity
  have hinner_smooth : ContDiffAt ℝ ∞
      (fun P : ℝ × ℝ => (P.1 - Xstar P) ^ 2 + (P.2 - Φ (Xstar P)) ^ 2) P₀ := by
    have h1 : ContDiffAt ℝ ∞ (fun P : ℝ × ℝ => P.1 - Xstar P) P₀ :=
      contDiffAt_fst.sub hXstar_smooth
    have h2 : ContDiffAt ℝ ∞ (fun P : ℝ × ℝ => P.2 - Φ (Xstar P)) P₀ :=
      contDiffAt_snd.sub (hΦ.contDiffAt.comp P₀ hXstar_smooth)
    exact (h1.pow 2).add (h2.pow 2)
  have hgd_smooth : ContDiffAt ℝ ∞ (graphDist eps) P₀ :=
    (hinner_smooth.sqrt hsq_pos).congr_of_eventuallyEq heq_gd
  let inX : ℝ → ℝ × ℝ := fun x => (x, P₀.2)
  let inY : ℝ → ℝ × ℝ := fun y => (P₀.1, y)
  have hinX : ContDiff ℝ ∞ inX := contDiff_id.prodMk contDiff_const
  have hinY : ContDiff ℝ ∞ inY := contDiff_const.prodMk contDiff_id
  let xs : ℝ → ℝ := fun x => Xstar (x, P₀.2)
  have hxs_smooth : ContDiffAt ℝ ∞ xs P₀.1 :=
    ContDiffAt.comp (g := Xstar) (f := inX) P₀.1 hXstar_smooth hinX.contDiffAt
  let gx : ℝ → ℝ := fun x => graphDist eps (x, P₀.2)
  let rx : ℝ → ℝ := fun x => Real.sqrt ((x - xs x) ^ 2 + (P₀.2 - Φ (xs x)) ^ 2)
  have hgx_eq : gx =ᶠ[𝓝 P₀.1] rx := hinX.continuous.continuousAt.eventually heq_gd
  have hgx_smooth : ContDiffAt ℝ ∞ gx P₀.1 :=
    ContDiffAt.comp (g := graphDist eps) (f := inX) P₀.1 hgd_smooth hinX.contDiffAt
  have hrx_pos : ∀ᶠ x in 𝓝 P₀.1, 0 < rx x := by
    have hc0 : ContinuousAt rx P₀.1 := hgx_smooth.continuousAt.congr hgx_eq
    have h0 : 0 < rx P₀.1 := by
      have he : gx P₀.1 = rx P₀.1 := hgx_eq.self_of_nhds
      rw [← he]; change 0 < graphDist eps P₀; rw [hgd_P0]; exact hu0
    exact hc0.eventually (isOpen_Ioi.mem_nhds h0)
  have hgx_deriv_ev : deriv gx =ᶠ[𝓝 P₀.1] fun x => (x - xs x) / rx x := by
    have hF_ev : ∀ᶠ x in 𝓝 P₀.1, (xs x - x) + (Φ (xs x) - P₀.2) * Φ' (xs x) = 0 :=
      hinX.continuous.continuousAt.eventually hFX_zero
    have hxs_diff : ∀ᶠ x in 𝓝 P₀.1, DifferentiableAt ℝ xs x :=
      ((hxs_smooth.of_le (by simp : (1 : WithTop ℕ∞) ≤ ∞)).eventually (by simp)).mono
        fun x hx => hx.differentiableAt one_ne_zero
    have hgx_nhds_ev : ∀ᶠ x in 𝓝 P₀.1, gx =ᶠ[𝓝 x] rx := eventually_eventually_nhds.mpr hgx_eq
    filter_upwards [hgx_nhds_ev, hrx_pos, hF_ev, hxs_diff] with x (hgx_nhds : gx =ᶠ[𝓝 x] rx) hrp hFx hxd
    rw [hgx_nhds.deriv_eq]
    have hsq_p : (x - xs x) ^ 2 + (P₀.2 - Φ (xs x)) ^ 2 ≠ 0 := fun hz => by
      have : rx x = 0 := by simp [rx, hz]
      linarith
    have d1 : HasDerivAt (fun s => (s - xs s) ^ 2)
        ((2 : ℕ) * (x - xs x) ^ (2 - 1) * (1 - deriv xs x)) x :=
      ((hasDerivAt_id x).sub hxd.hasDerivAt).pow 2
    have hΦx : HasDerivAt (fun s => Φ (xs s)) (Φ' (xs x) * deriv xs x) x :=
      ((hΦ.differentiable (by simp) (xs x)).hasDerivAt).comp x hxd.hasDerivAt
    have d2 : HasDerivAt (fun s => (P₀.2 - Φ (xs s)) ^ 2)
        ((2 : ℕ) * (P₀.2 - Φ (xs x)) ^ (2 - 1) * (0 - Φ' (xs x) * deriv xs x)) x :=
      ((hasDerivAt_const x P₀.2).sub hΦx).pow 2
    have d12 : HasDerivAt (fun s => (s - xs s) ^ 2 + (P₀.2 - Φ (xs s)) ^ 2) _ x := d1.add d2
    have dsum : HasDerivAt (fun s => (s - xs s) ^ 2 + (P₀.2 - Φ (xs s)) ^ 2)
        (2 * (x - xs x)) x := by
      convert d12 using 1
      push_cast; dsimp [P₀, u] at hFx ⊢; linear_combination -2 * (deriv xs x) * hFx
    have dsqrt := dsum.sqrt hsq_p
    have hdd : deriv rx x = 2 * (x - xs x) / (2 * rx x) := dsqrt.deriv
    rw [hdd]; have hrne : rx x ≠ 0 := hrp.ne'; field_simp
  have hdx0 : deriv gx P₀.1 = 0 := by
    have he : deriv gx P₀.1 = (P₀.1 - xs P₀.1) / rx P₀.1 := hgx_deriv_ev.self_of_nhds
    have hxs0 : xs P₀.1 = P₀.1 := hXstar_P0
    rw [he, hxs0, sub_self, zero_div]
  have hd2x0 : deriv (deriv gx) P₀.1 = -((n : ℝ) + 1) := by
    rw [hgx_deriv_ev.deriv_eq]
    have hxd0 : HasDerivAt xs (1 / jac) P₀.1 := by
      have := (hxs_smooth.differentiableAt (by simp)).hasDerivAt
      rwa [hxs_d] at this
    have hnum : HasDerivAt (fun x => x - xs x) (1 - 1 / jac) P₀.1 :=
      (hasDerivAt_id P₀.1).sub hxd0
    have hden : HasDerivAt rx 0 P₀.1 := by
      have hg0 : HasDerivAt gx 0 P₀.1 := by
        have := (hgx_smooth.differentiableAt (by simp)).hasDerivAt
        rwa [hdx0] at this
      exact hg0.congr_of_eventuallyEq hgx_eq.symm
    have hr0 : rx P₀.1 = u := (hgx_eq.self_of_nhds : gx P₀.1 = rx P₀.1).symm.trans hgd_P0
    have hnum0 : P₀.1 - xs P₀.1 = 0 := sub_eq_zero.mpr hXstar_P0.symm
    have hq : HasDerivAt (fun x => (x - xs x) / rx x)
        (((1 - 1 / jac) * rx P₀.1 - (P₀.1 - xs P₀.1) * 0) / rx P₀.1 ^ 2) P₀.1 :=
      hnum.div hden (by rw [hr0]; exact hu0.ne')
    rw [hq.deriv, hnum0, hr0]
    have hune : u ≠ 0 := hu0.ne'
    have hcpne : curvDip eps n ≠ 0 := hcp.ne'
    have hn1ne : (n : ℝ) + 1 ≠ 0 := hn1p.ne'
    have h1j : 1 - 1 / jac = -(u * curvDip eps n) / jac := by
      have : jac - 1 = -(u * curvDip eps n) := by dsimp [jac]; ring
      field_simp; linarith
    rw [h1j, hjac_val]; field_simp; ring
  have hdy0 : deriv (fun y => graphDist eps (P₀.1, y)) P₀.2 = 1 := by
    let ys : ℝ → ℝ := fun y => Xstar (P₀.1, y)
    have hys_smooth : ContDiffAt ℝ ∞ ys P₀.2 :=
      ContDiffAt.comp (g := Xstar) (f := inY) P₀.2 hXstar_smooth hinY.contDiffAt
    have hgy_eq : (fun y => graphDist eps (P₀.1, y)) =ᶠ[𝓝 P₀.2]
        fun y => Real.sqrt ((P₀.1 - ys y) ^ 2 + (y - Φ (ys y)) ^ 2) :=
      hinY.continuous.continuousAt.eventually heq_gd
    rw [hgy_eq.deriv_eq]
    have hys0 : ys P₀.2 = xPos n := hXstar_P0
    have d1 : HasDerivAt (fun y => (P₀.1 - ys y) ^ 2) 0 P₀.2 := by
      have s1 : HasDerivAt (fun y => (P₀.1 - ys y) ^ 2)
          ((2 : ℕ) * (P₀.1 - ys P₀.2) ^ (2 - 1) * (0 - deriv ys P₀.2)) P₀.2 :=
        ((hasDerivAt_const P₀.2 P₀.1).sub
          (hys_smooth.differentiableAt (by simp)).hasDerivAt).pow 2
      convert s1 using 1; dsimp [P₀]; rw [hys0]; ring
    have d2 : HasDerivAt (fun y => (y - Φ (ys y)) ^ 2) (2 * u) P₀.2 := by
      have hΦy : HasDerivAt (fun y => Φ (ys y)) 0 P₀.2 := by
        have := ((hΦ.differentiable (by simp) (ys P₀.2)).hasDerivAt).comp P₀.2
          (hys_smooth.differentiableAt (by simp)).hasDerivAt
        rw [hys0, show deriv Φ (xPos n) = 0 from deriv_Phi_at_xPos eps n, zero_mul] at this
        exact this
      have s2 : HasDerivAt (fun y => (y - Φ (ys y)) ^ 2)
          ((2 : ℕ) * (P₀.2 - Φ (ys P₀.2)) ^ (2 - 1) * (1 - 0)) P₀.2 :=
        ((hasDerivAt_id P₀.2).sub hΦy).pow 2
      convert s2 using 1
      have hval : P₀.2 - Φ (ys P₀.2) = u := by rw [hys0]; dsimp [P₀, Φ]; ring
      rw [hval]; push_cast; ring
    have hsq_p : (P₀.1 - ys P₀.2) ^ 2 + (P₀.2 - Φ (ys P₀.2)) ^ 2 = u ^ 2 := by
      rw [hys0]; dsimp [P₀, Φ]; ring
    have d12 : HasDerivAt (fun y => (P₀.1 - ys y) ^ 2 + (y - Φ (ys y)) ^ 2) (0 + 2 * u) P₀.2 :=
      d1.add d2
    have dsq := d12.sqrt (by rw [hsq_p]; positivity)
    have hdd : deriv (fun y => Real.sqrt ((P₀.1 - ys y) ^ 2 + (y - Φ (ys y)) ^ 2)) P₀.2 =
        (0 + 2 * u) / (2 * Real.sqrt ((P₀.1 - ys P₀.2) ^ 2 + (P₀.2 - Φ (ys P₀.2)) ^ 2)) :=
      dsq.deriv
    rw [hdd, hsq_p, Real.sqrt_sq hu0.le, zero_add, div_self (by positivity)]
  exact ⟨hu9, hgd_P0, hgd_smooth, hdx0, hdy0, hd2x0⟩

/-- Generalization to any `C^∞` nonpositive `Ψ` agreeing with `Phi eps` on `(-1, 1)` (such as the
periodic extension `PhiPer`): near `P₀`, the distance to `graph(Ψ)` coincides with a smooth function
with the exact same value `u`, gradient `(0, 1)`, and second `x`-derivative `-(n + 1)`! -/
noncomputable def graphDistFun (Ψ : ℝ → ℝ) (P : ℝ × ℝ) : ℝ :=
  ⨅ X : ℝ, Real.sqrt ((P.1 - X) ^ 2 + (P.2 - Ψ X) ^ 2)

/-- Triangle-inequality perturbation bound for squared distance in `ℝ²`. -/
private lemma distSq_perturb_lower {u a1 a2 b1 b2 ε : ℝ}
    (hu : 9 < u) (hε_pos : 0 < ε) (hε1 : ε ≤ 1 / 4) (hε2 : 2 * ε ≤ 1 / (128 * (u + 4)))
    (hb1 : |b1| < ε) (hb2 : |b2| < ε) (hlo : u ^ 2 + 1 / 16 ≤ a1 ^ 2 + a2 ^ 2) :
    u ^ 2 + 1 / 64 ≤ (a1 + b1) ^ 2 + (a2 + b2) ^ 2 := by
  have hnb : Real.sqrt (b1 ^ 2 + b2 ^ 2) ≤ 2 * ε :=
    Real.sqrt_le_iff.mpr ⟨by linarith, by
      nlinarith [sq_abs b1, sq_abs b2, abs_nonneg b1, abs_nonneg b2]⟩
  have htri : Real.sqrt (a1 ^ 2 + a2 ^ 2) ≤
      Real.sqrt ((a1 + b1) ^ 2 + (a2 + b2) ^ 2) + Real.sqrt (b1 ^ 2 + b2 ^ 2) := by
    set c1 := a1 + b1; set c2 := a2 + b2
    rw [show a1 = c1 - b1 by dsimp [c1]; ring, show a2 = c2 - b2 by dsimp [c2]; ring]
    refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
    have hcs : -c1 * b1 - c2 * b2 ≤
        Real.sqrt (c1 ^ 2 + c2 ^ 2) * Real.sqrt (b1 ^ 2 + b2 ^ 2) := by
      by_cases hneg : -c1 * b1 - c2 * b2 ≤ 0
      · exact hneg.trans (by positivity)
      · rw [← Real.sqrt_mul (by positivity)]
        exact Real.le_sqrt_of_sq_le (by nlinarith [sq_nonneg (c1 * b2 - c2 * b1)])
    nlinarith [Real.sq_sqrt (show 0 ≤ c1 ^ 2 + c2 ^ 2 by positivity),
      Real.sq_sqrt (show 0 ≤ b1 ^ 2 + b2 ^ 2 by positivity)]
  have hdiff : Real.sqrt (u ^ 2 + 1 / 64) + 1 / (128 * (u + 4)) ≤
      Real.sqrt (u ^ 2 + 1 / 16) := by
    have ha : Real.sqrt (u ^ 2 + 1 / 16) ≤ u + 1 :=
      Real.sqrt_le_iff.mpr ⟨by linarith, by nlinarith⟩
    have hb : Real.sqrt (u ^ 2 + 1 / 64) ≤ u + 1 :=
      Real.sqrt_le_iff.mpr ⟨by linarith, by nlinarith⟩
    have hprod : (Real.sqrt (u ^ 2 + 1 / 16) - Real.sqrt (u ^ 2 + 1 / 64)) *
        (Real.sqrt (u ^ 2 + 1 / 16) + Real.sqrt (u ^ 2 + 1 / 64)) = 3 / 64 := by
      nlinarith [Real.sq_sqrt (show 0 ≤ u ^ 2 + 1 / 16 by positivity),
        Real.sq_sqrt (show 0 ≤ u ^ 2 + 1 / 64 by positivity)]
    have hstep : 1 / (128 * (u + 4)) * (2 * (u + 1)) ≤ 3 / 64 := by
      rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
    have hsub_nn : 0 ≤ Real.sqrt (u ^ 2 + 1 / 16) - Real.sqrt (u ^ 2 + 1 / 64) :=
      sub_nonneg.mpr (Real.sqrt_le_sqrt (by linarith))
    nlinarith
  have hge_a : Real.sqrt (u ^ 2 + 1 / 16) ≤ Real.sqrt (a1 ^ 2 + a2 ^ 2) :=
    Real.sqrt_le_sqrt hlo
  have hle : Real.sqrt (u ^ 2 + 1 / 64) ≤ Real.sqrt ((a1 + b1) ^ 2 + (a2 + b2) ^ 2) := by
    linarith
  have hsq := mul_self_le_mul_self (Real.sqrt_nonneg _) hle
  rwa [Real.mul_self_sqrt (by positivity), Real.mul_self_sqrt (by positivity)] at hsq

lemma graphDistFun_eq_graphDist_near {eps : ℝ} (heps : 0 < eps) {Ψ : ℝ → ℝ}
    (hΨ_np : ∀ X, Ψ X ≤ 0)
    (hΨ_eq : ∀ X ∈ Ioo (-1 : ℝ) 1, Ψ X = Phi eps X)
    (n : ℕ) (hc : curvDip eps n < 1 / 10) :
    let u := 1 / curvDip eps n - 1 / ((n : ℝ) + 1)
    let P₀ : ℝ × ℝ := (xPos n, Phi eps (xPos n) + u)
    graphDistFun Ψ =ᶠ[𝓝 P₀] graphDist eps := by
  intro u P₀
  -- Any global minimizer X for Ψ (or Phi eps) at P near P₀ lies in (-1, 1), where Ψ = Phi eps!
  have hcp := curvDip_pos heps n
  have hn1 : (1 : ℝ) ≤ (n : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) n]
  have hu0 : 0 < u := by
    have : 10 < 1 / curvDip eps n := by rw [lt_div_iff₀ hcp]; linarith
    have : 1 / ((n : ℝ) + 1) ≤ 1 := div_le_one_of_le₀ hn1 (by linarith)
    dsimp [u]; linarith
  have hu1 : u < 1 / curvDip eps n := by
    dsimp [u]; linarith [div_pos (zero_lt_one' ℝ) (show (0 : ℝ) < (n : ℝ) + 1 by linarith)]
  have hsub : ∀ X, X ≠ xPos n → Ψ X - Phi eps (xPos n) < (curvDip eps n / 2) * (X - xPos n) ^ 2 := by
    intro X hX
    by_cases hI : X ∈ Ioo (-1 : ℝ) 1
    · rw [hΨ_eq X hI]; exact Phi_sub_lt_parabola heps n hX
    · have hw : wRad n ≤ |X - xPos n| := by
        by_contra hlt
        have hs := dip_supp_subset (lt_of_not_ge hlt).le
        exact hI ⟨by linarith [hs.1], by linarith [hs.2]⟩
      have hsq : wRad n ^ 2 ≤ (X - xPos n) ^ 2 := by nlinarith [sq_abs (X - xPos n), wRad_pos n]
      have h0 : Ψ X ≤ 0 := hΨ_np X
      rw [Phi_at_xPos]
      have h1 : (curvDip eps n / 2) * wRad n ^ 2 = 3 * Real.exp (-3) * eps * aAmp n := by
        have hwne : wRad n ≠ 0 := (wRad_pos n).ne'; unfold curvDip; field_simp; ring
      have h2 := mul_le_mul_of_nonneg_left hsq (by linarith [hcp] : 0 ≤ curvDip eps n / 2)
      have he3 : 0 < eps * aAmp n * Real.exp (-3) :=
        mul_pos (mul_pos heps (aAmp_pos n)) (Real.exp_pos _)
      linarith
  have hstrict_out : ∀ (χ : ℝ → ℝ), (∀ X, χ X ≤ 0) → ∀ X, |X| ≥ 1 / 2 →
      u ^ 2 + 1 / 16 ≤ (P₀.1 - X) ^ 2 + (P₀.2 - χ X) ^ 2 := by
    intro χ hχ_np X hX
    have hx_b : 0 < xPos n ∧ xPos n ≤ 1 / 10 :=
      ⟨xPos_pos n, by
        unfold xPos
        exact one_div_le_one_div_of_le (by norm_num) (by linarith [Nat.cast_nonneg (α := ℝ) n])⟩
    have hdx : (2 / 5 : ℝ) ≤ |X - xPos n| := by
      rcases le_abs.mp hX with h | h
      · exact le_abs.mpr (Or.inl (by linarith))
      · exact le_abs.mpr (Or.inr (by linarith))
    have hdx2 : (4 / 25 : ℝ) ≤ (X - xPos n) ^ 2 := by nlinarith [sq_abs (X - xPos n)]
    have h0 : χ X ≤ 0 := hχ_np X
    have he3 : -Phi eps (xPos n) = eps * aAmp n * Real.exp (-3) := by rw [Phi_at_xPos]; ring
    have hmul : 2 * u * (χ X - Phi eps (xPos n)) ≤ (X - xPos n) ^ 2 / 2 := by
      by_cases hs : χ X - Phi eps (xPos n) ≤ 0
      · nlinarith
      · have hlt : u * curvDip eps n < 1 := (lt_div_iff₀ hcp).mp hu1
        have hw1 : (curvDip eps n / 2) * wRad n ^ 2 = 3 * Real.exp (-3) * eps * aAmp n := by
          have hwne : wRad n ≠ 0 := (wRad_pos n).ne'; unfold curvDip; field_simp; ring
        have hsmall : 2 * u * (-Phi eps (xPos n)) ≤ wRad n ^ 2 := by
          rw [he3]
          have h6 : eps * aAmp n * Real.exp (-3) = (1 / 6) * curvDip eps n * wRad n ^ 2 := by
            linarith
          calc 2 * u * (eps * aAmp n * Real.exp (-3))
              = (1 / 3) * (u * curvDip eps n) * wRad n ^ 2 := by rw [h6]; ring
            _ ≤ (1 / 3) * 1 * wRad n ^ 2 :=
                mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hlt.le (by norm_num))
                  (sq_nonneg _)
            _ ≤ wRad n ^ 2 := by nlinarith [sq_nonneg (wRad n)]
        have hw_tiny : wRad n ^ 2 ≤ (1 / 400 : ℝ) ^ 2 := by
          have : wRad n ≤ 1 / 400 := by
            unfold wRad; exact one_div_le_one_div_of_le (by norm_num)
              (by nlinarith [Nat.cast_nonneg (α := ℝ) n])
          nlinarith [wRad_pos n]
        nlinarith
    have hexp : (P₀.1 - X) ^ 2 + (P₀.2 - χ X) ^ 2 =
        u ^ 2 + (X - xPos n) ^ 2 + (χ X - Phi eps (xPos n)) ^ 2 -
          2 * u * (χ X - Phi eps (xPos n)) := by dsimp [P₀]; ring
    rw [hexp]; linarith [sq_nonneg (χ X - Phi eps (xPos n))]
  set ε : ℝ := min (1 / 4) (1 / (256 * (u + 4)))
  have hε : 0 < ε := lt_min (by norm_num) (by positivity)
  filter_upwards [Metric.ball_mem_nhds P₀ hε] with P hP
  rw [Metric.mem_ball, Prod.dist_eq] at hP
  have hP1 : |P.1 - P₀.1| < ε := by simpa [Real.dist_eq] using (le_max_left _ _).trans_lt hP
  have hP2 : |P.2 - P₀.2| < ε := by simpa [Real.dist_eq] using (le_max_right _ _).trans_lt hP
  have hx_val : (P.1 - xPos n) ^ 2 + (P.2 - Phi eps (xPos n)) ^ 2 < u ^ 2 + 1 / 64 := by
    have he1 : P.1 - xPos n = P.1 - P₀.1 := rfl
    have he2 : P.2 - Phi eps (xPos n) = u + (P.2 - P₀.2) := by dsimp [P₀]; ring
    rw [he1, he2]
    have b1 : (P.1 - P₀.1) ^ 2 ≤ ε ^ 2 := by nlinarith [sq_abs (P.1 - P₀.1), abs_nonneg (P.1 - P₀.1)]
    have b2 : (P.2 - P₀.2) ^ 2 ≤ ε ^ 2 := by nlinarith [sq_abs (P.2 - P₀.2), abs_nonneg (P.2 - P₀.2)]
    have b3 : 2 * u * (P.2 - P₀.2) ≤ 2 * u * ε := by nlinarith [(abs_lt.mp hP2).2]
    have hε1 : ε ≤ 1 / 4 := min_le_left _ _
    have hε2 : ε * (u + 4) ≤ 1 / 256 := by
      have := mul_le_mul_of_nonneg_right (min_le_right (1 / 4 : ℝ) (1 / (256 * (u + 4))))
        (show (0 : ℝ) ≤ u + 4 by linarith)
      have hne : u + 4 ≠ 0 := by linarith
      field_simp at this ⊢; linarith
    nlinarith
  have hu9 : 9 < u := by
    have h1 : 10 < 1 / curvDip eps n := by rw [lt_div_iff₀ hcp]; linarith
    have h2 : 1 / ((n : ℝ) + 1) ≤ 1 := div_le_one_of_le₀ hn1 (by linarith)
    dsimp [u]; linarith
  have hout : ∀ (χ : ℝ → ℝ),
      (∀ X, |X| ≥ 1 / 2 → u ^ 2 + 1 / 16 ≤ (P₀.1 - X) ^ 2 + (P₀.2 - χ X) ^ 2) →
      ∀ X, |X| ≥ 1 / 2 →
        Real.sqrt ((P.1 - xPos n) ^ 2 + (P.2 - Phi eps (xPos n)) ^ 2) ≤
          Real.sqrt ((P.1 - X) ^ 2 + (P.2 - χ X) ^ 2) := by
    intro χ hχ_out X hX
    apply Real.sqrt_le_sqrt
    refine hx_val.le.trans ?_
    rw [show P.1 - X = (P₀.1 - X) + (P.1 - P₀.1) by ring,
      show P.2 - χ X = (P₀.2 - χ X) + (P.2 - P₀.2) by ring]
    have h2ε : 2 * ε ≤ 1 / (128 * (u + 4)) := by
      have hmr : ε ≤ 1 / (256 * (u + 4)) := min_le_right _ _
      have heq : 2 * (1 / (256 * (u + 4))) = 1 / (128 * (u + 4)) := by
        have : u + 4 ≠ 0 := by linarith
        field_simp; ring
      linarith
    exact distSq_perturb_lower hu9 hε (min_le_left _ _) h2ε hP1 hP2 (hχ_out X hX)
  have hx_in : xPos n ∈ Ioo (-1 : ℝ) 1 :=
    ⟨by linarith [xPos_pos n], by
      have : xPos n ≤ 1 / 10 := by
        unfold xPos; exact one_div_le_one_div_of_le (by norm_num)
          (by linarith [Nat.cast_nonneg (α := ℝ) n])
      linarith⟩
  have hbbΨ : BddBelow (range fun X : ℝ => Real.sqrt ((P.1 - X) ^ 2 + (P.2 - Ψ X) ^ 2)) :=
    ⟨0, by rintro _ ⟨X, rfl⟩; exact Real.sqrt_nonneg _⟩
  apply le_antisymm
  · refine le_ciInf fun X => ?_
    by_cases hX : |X| < 1 / 2
    · have hI : X ∈ Ioo (-1 : ℝ) 1 := ⟨by linarith [(abs_lt.mp hX).1], by linarith [(abs_lt.mp hX).2]⟩
      rw [← hΨ_eq X hI]; exact ciInf_le hbbΨ X
    · refine (ciInf_le hbbΨ (xPos n)).trans ?_
      rw [hΨ_eq (xPos n) hx_in]
      exact hout (Phi eps) (hstrict_out (Phi eps) (Phi_nonpos heps)) X (le_of_not_gt hX)
  · refine le_ciInf fun X => ?_
    by_cases hX : |X| < 1 / 2
    · have hI : X ∈ Ioo (-1 : ℝ) 1 := ⟨by linarith [(abs_lt.mp hX).1], by linarith [(abs_lt.mp hX).2]⟩
      rw [hΨ_eq X hI]; exact ciInf_le (graphDist_bddBelow eps P) X
    · exact (ciInf_le (graphDist_bddBelow eps P) (xPos n)).trans
        (hout Ψ (hstrict_out Ψ hΨ_np) X (le_of_not_gt hX))

/-! ### Part A: Smooth radial cap profile `f0` and collar perturbation `fCap` -/

noncomputable def stdStep (t : ℝ) : ℝ :=
  expNegInvGlue t / (expNegInvGlue t + expNegInvGlue (1 - t))

lemma stdStep_denom_pos (t : ℝ) : 0 < expNegInvGlue t + expNegInvGlue (1 - t) := by
  by_cases ht : 0 < t
  · exact add_pos_of_pos_of_nonneg (expNegInvGlue.pos_of_pos ht) (expNegInvGlue.nonneg _)
  · exact add_pos_of_nonneg_of_pos (expNegInvGlue.nonneg _) (expNegInvGlue.pos_of_pos (by linarith))

lemma contDiff_stdStep : ContDiff ℝ ∞ stdStep := by
  unfold stdStep
  refine expNegInvGlue.contDiff.div
    (expNegInvGlue.contDiff.add (expNegInvGlue.contDiff.comp (by fun_prop)))
    fun t => (stdStep_denom_pos t).ne'

lemma stdStep_of_nonpos {t : ℝ} (ht : t ≤ 0) : stdStep t = 0 := by
  simp [stdStep, expNegInvGlue.zero_of_nonpos ht]

lemma stdStep_of_one_le {t : ℝ} (ht : 1 ≤ t) : stdStep t = 1 := by
  have h0 : expNegInvGlue (1 - t) = 0 := expNegInvGlue.zero_of_nonpos (by linarith)
  have hp : 0 < expNegInvGlue t := expNegInvGlue.pos_of_pos (by linarith)
  simp [stdStep, h0, div_self hp.ne']

lemma stdStep_mem_Icc (t : ℝ) : stdStep t ∈ Icc (0 : ℝ) 1 := by
  have hd := stdStep_denom_pos t
  have h1 : 0 ≤ expNegInvGlue t := expNegInvGlue.nonneg t
  have h2 : 0 ≤ expNegInvGlue (1 - t) := expNegInvGlue.nonneg (1 - t)
  exact ⟨div_nonneg h1 hd.le, div_le_one_of_le₀ (by linarith) hd.le⟩

lemma stdStep_C2_bound : ∃ S : ℝ, 1 ≤ S ∧
    ∀ t : ℝ, |deriv stdStep t| ≤ S ∧ |deriv (deriv stdStep) t| ≤ S := by
  have hc1 : Continuous (deriv stdStep) := (contDiff_infty_iff_deriv.mp contDiff_stdStep).2.continuous
  have hc2 : Continuous (deriv (deriv stdStep)) :=
    (contDiff_infty_iff_deriv.mp (contDiff_infty_iff_deriv.mp contDiff_stdStep).2).2.continuous
  obtain ⟨M1, hM1⟩ := (isCompact_Icc (a := (-1 : ℝ)) (b := 2)).exists_bound_of_continuousOn
    hc1.continuousOn
  obtain ⟨M2, hM2⟩ := (isCompact_Icc (a := (-1 : ℝ)) (b := 2)).exists_bound_of_continuousOn
    hc2.continuousOn
  refine ⟨max 1 (max M1 M2), le_max_left _ _, fun t => ?_⟩
  by_cases ht : t ∈ Icc (-1 : ℝ) 2
  · have b1 : |deriv stdStep t| ≤ M1 := by simpa [Real.norm_eq_abs] using hM1 t ht
    have b2 : |deriv (deriv stdStep) t| ≤ M2 := by simpa [Real.norm_eq_abs] using hM2 t ht
    exact ⟨b1.trans ((le_max_left _ _).trans (le_max_right _ _)),
      b2.trans ((le_max_right _ _).trans (le_max_right _ _))⟩
  · have hconst : ∃ c : ℝ, stdStep =ᶠ[𝓝 t] fun _ => c := by
      rw [mem_Icc, not_and_or] at ht
      rcases ht with h | h
      · refine ⟨0, ?_⟩
        filter_upwards [isOpen_Iio.mem_nhds (show t < 0 by linarith)] with s hs
        exact stdStep_of_nonpos hs.le
      · refine ⟨1, ?_⟩
        filter_upwards [isOpen_Ioi.mem_nhds (show 1 < t by linarith)] with s hs
        exact stdStep_of_one_le hs.le
    obtain ⟨c, hc⟩ := hconst
    have d1 : deriv stdStep t = 0 := by rw [hc.deriv_eq]; simp
    have d2 : deriv (deriv stdStep) t = 0 := by
      have : deriv stdStep =ᶠ[𝓝 t] fun _ => 0 :=
        (eventually_eventually_nhds.mpr hc).mono fun s (hs : stdStep =ᶠ[𝓝 s] fun _ => c) => by
          rw [hs.deriv_eq]; simp
      rw [this.deriv_eq]; simp
    rw [d1, d2, abs_zero]
    have : (0 : ℝ) ≤ max 1 (max M1 M2) := (zero_le_one' ℝ).trans (le_max_left _ _)
    exact ⟨this, this⟩

/-! Logarithmic smooth step on `[0, 1]` satisfying `(1 - t) * deriv logStep t ≤ 1 / 4`. -/

noncomputable def logWeight (t : ℝ) : ℝ :=
  stdStep (100 * t) * stdStep (100 * (1 - t)) / (1 - t + 1 / 1000)

lemma contDiff_logWeight : ContDiff ℝ ∞ logWeight := by
  have h1 : ContDiff ℝ ∞ (fun t : ℝ => stdStep (100 * t) * stdStep (100 * (1 - t))) :=
    (contDiff_stdStep.comp (by fun_prop)).mul (contDiff_stdStep.comp (by fun_prop))
  rw [contDiff_iff_contDiffAt]
  intro t
  by_cases ht : t < 1 + 1 / 2000
  · refine (h1.contDiffAt.div (by fun_prop) (by linarith))
  · have hzero : logWeight =ᶠ[𝓝 t] fun _ => 0 := by
      filter_upwards [isOpen_Ioi.mem_nhds (show (1 : ℝ) < t by linarith)] with s hs
      unfold logWeight
      have h0 : stdStep (100 * (1 - s)) = 0 := stdStep_of_nonpos (by change 1 < s at hs; linarith)
      rw [h0, mul_zero, zero_div]
    exact contDiffAt_const.congr_of_eventuallyEq hzero

lemma logWeight_nonneg (t : ℝ) : 0 ≤ logWeight t := by
  by_cases ht : t ≤ 1
  · unfold logWeight
    exact div_nonneg (mul_nonneg (stdStep_mem_Icc _).1 (stdStep_mem_Icc _).1) (by linarith)
  · unfold logWeight
    have h0 : stdStep (100 * (1 - t)) = 0 := stdStep_of_nonpos (by linarith)
    rw [h0, mul_zero, zero_div]

lemma logWeight_eq_zero_left {t : ℝ} (ht : t ≤ 0) : logWeight t = 0 := by
  unfold logWeight
  have h0 : stdStep (100 * t) = 0 := stdStep_of_nonpos (by linarith)
  rw [h0, zero_mul, zero_div]

lemma logWeight_eq_zero_right {t : ℝ} (ht : 1 ≤ t) : logWeight t = 0 := by
  unfold logWeight
  have h0 : stdStep (100 * (1 - t)) = 0 := stdStep_of_nonpos (by linarith)
  rw [h0, mul_zero, zero_div]

lemma one_sub_mul_logWeight_le (t : ℝ) : (1 - t) * logWeight t ≤ 1 := by
  by_cases ht : t ≤ 1
  · unfold logWeight
    have hnum : stdStep (100 * t) * stdStep (100 * (1 - t)) ≤ 1 :=
      mul_le_one₀ (stdStep_mem_Icc _).2 (stdStep_mem_Icc _).1 (stdStep_mem_Icc _).2
    have hden : 0 < 1 - t + 1 / 1000 := by linarith
    calc (1 - t) * (stdStep (100 * t) * stdStep (100 * (1 - t)) / (1 - t + 1 / 1000))
        = stdStep (100 * t) * stdStep (100 * (1 - t)) * ((1 - t) / (1 - t + 1 / 1000)) := by ring
      _ ≤ 1 * 1 := mul_le_mul hnum (div_le_one_of_le₀ (by linarith) hden.le)
          (div_nonneg (by linarith) hden.le) zero_le_one
      _ = 1 := one_mul 1
  · rw [logWeight_eq_zero_right (by linarith), mul_zero]; exact zero_le_one

lemma four_le_integral_logWeight : 4 ≤ ∫ t in (0 : ℝ)..1, logWeight t := by
  have hint : ∀ a b : ℝ, IntervalIntegrable logWeight MeasureTheory.volume a b :=
    fun a b => contDiff_logWeight.continuous.intervalIntegrable a b
  have hge : ∫ t in (1 / 100 : ℝ)..(99 / 100 : ℝ), logWeight t ≤
      ∫ t in (0 : ℝ)..1, logWeight t :=
    intervalIntegral.integral_mono_interval (by norm_num) (by norm_num) (by norm_num)
      (Eventually.of_forall logWeight_nonneg) (hint 0 1)
  have heq : ∫ t in (1 / 100 : ℝ)..(99 / 100 : ℝ), logWeight t =
      Real.log (991 / 11 : ℝ) := by
    have hcongr : EqOn logWeight (fun t => (1001 / 1000 - t)⁻¹) (uIcc (1 / 100) (99 / 100)) := by
      intro t ht
      rw [uIcc_of_le (by norm_num)] at ht
      unfold logWeight
      rw [stdStep_of_one_le (by linarith [ht.1]), stdStep_of_one_le (by linarith [ht.2])]
      ring
    rw [intervalIntegral.integral_congr hcongr]
    have hd : ∀ t ∈ uIcc (1 / 100 : ℝ) (99 / 100 : ℝ),
        HasDerivAt (fun s : ℝ => -Real.log (1001 / 1000 - s)) (1001 / 1000 - t)⁻¹ t := by
      intro t ht
      rw [uIcc_of_le (by norm_num)] at ht
      have hp : (0 : ℝ) < 1001 / 1000 - t := by linarith [ht.2]
      have hl : HasDerivAt (fun s : ℝ => 1001 / 1000 - s) (0 - 1) t :=
        (hasDerivAt_const t (1001 / 1000 : ℝ)).sub (hasDerivAt_id t)
      have hneg : HasDerivAt (fun s : ℝ => -Real.log (1001 / 1000 - s))
          (-((0 - 1) / (1001 / 1000 - t))) t := (hl.log hp.ne').neg
      convert hneg using 1; ring
    have hi : IntervalIntegrable (fun t : ℝ => (1001 / 1000 - t)⁻¹) MeasureTheory.volume
        (1 / 100) (99 / 100) := by
      apply ContinuousOn.intervalIntegrable
      have hc : ContinuousOn (fun t : ℝ => (1001 / 1000 - t)⁻¹) (Icc (1 / 100) (99 / 100)) :=
        (continuousOn_const.sub continuousOn_id).inv₀ fun s hs => by dsimp; linarith [hs.2]
      rwa [uIcc_of_le (by norm_num)]
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hi]
    have hsub : -Real.log (1001 / 1000 - 99 / 100) - -Real.log (1001 / 1000 - 1 / 100) =
        Real.log (991 / 1000) - Real.log (11 / 1000) := by
      rw [show (1001 : ℝ) / 1000 - 99 / 100 = 11 / 1000 by norm_num,
        show (1001 : ℝ) / 1000 - 1 / 100 = 991 / 1000 by norm_num]; ring
    rw [hsub, ← Real.log_div (by norm_num) (by norm_num)]; norm_num
  have hlog : (4 : ℝ) ≤ Real.log (991 / 11 : ℝ) := by
    rw [Real.le_log_iff_exp_le (by norm_num)]
    have he : Real.exp 1 < 3 := lt_trans Real.exp_one_lt_d9 (by norm_num)
    have he4 : Real.exp 4 = (Real.exp 1) ^ 4 := by
      rw [← Real.exp_nat_mul]; norm_num
    rw [he4]
    have hp := pow_lt_pow_left₀ he (Real.exp_pos 1).le (by omega : 4 ≠ 0)
    linarith [show (3 : ℝ) ^ 4 < 991 / 11 by norm_num]
  linarith

noncomputable def logStep (t : ℝ) : ℝ :=
  (∫ s in (0 : ℝ)..t, logWeight s) / (∫ s in (0 : ℝ)..1, logWeight s)

lemma hasDerivAt_logStep (t : ℝ) :
    HasDerivAt logStep (logWeight t / ∫ s in (0 : ℝ)..1, logWeight s) t :=
  (intervalIntegral.integral_hasDerivAt_right
    (contDiff_logWeight.continuous.intervalIntegrable 0 t)
    (contDiff_logWeight.continuous.stronglyMeasurableAtFilter MeasureTheory.volume (𝓝 t))
    contDiff_logWeight.continuous.continuousAt).div_const _

lemma contDiff_logStep : ContDiff ℝ ∞ logStep := by
  rw [contDiff_infty_iff_deriv]
  refine ⟨fun t => (hasDerivAt_logStep t).differentiableAt, ?_⟩
  rw [show deriv logStep = fun t => logWeight t / ∫ s in (0 : ℝ)..1, logWeight s from
    funext fun t => (hasDerivAt_logStep t).deriv]
  exact contDiff_logWeight.div_const _

lemma logStep_of_nonpos {t : ℝ} (ht : t ≤ 0) : logStep t = 0 := by
  unfold logStep
  have hz : ∫ s in (0 : ℝ)..t, logWeight s = 0 := by
    rw [intervalIntegral.integral_symm]
    have : EqOn logWeight 0 (uIcc t 0) := fun s hs => by
      rw [uIcc_of_le ht] at hs; exact logWeight_eq_zero_left hs.2
    rw [intervalIntegral.integral_congr this]; simp
  rw [hz, zero_div]

lemma logStep_of_one_le {t : ℝ} (ht : 1 ≤ t) : logStep t = 1 := by
  unfold logStep
  have hZ : 0 < ∫ s in (0 : ℝ)..1, logWeight s := by linarith [four_le_integral_logWeight]
  have hsplit : (∫ s in (0 : ℝ)..t, logWeight s) =
      (∫ s in (0 : ℝ)..1, logWeight s) + ∫ s in (1 : ℝ)..t, logWeight s :=
    (intervalIntegral.integral_add_adjacent_intervals
      (contDiff_logWeight.continuous.intervalIntegrable 0 1)
      (contDiff_logWeight.continuous.intervalIntegrable 1 t)).symm
  have hz : ∫ s in (1 : ℝ)..t, logWeight s = 0 := by
    have : EqOn logWeight 0 (uIcc 1 t) := fun s hs => by
      rw [uIcc_of_le ht] at hs; exact logWeight_eq_zero_right hs.1
    rw [intervalIntegral.integral_congr this]; simp
  rw [hsplit, hz, add_zero, div_self hZ.ne']

lemma logStep_mem_Icc (t : ℝ) : logStep t ∈ Icc (0 : ℝ) 1 := by
  by_cases h0 : t ≤ 0
  · rw [logStep_of_nonpos h0]; exact ⟨le_rfl, zero_le_one⟩
  · by_cases h1 : 1 ≤ t
    · rw [logStep_of_one_le h1]; exact ⟨zero_le_one, le_rfl⟩
    · have hZ : 0 < ∫ s in (0 : ℝ)..1, logWeight s := by linarith [four_le_integral_logWeight]
      have hnn : 0 ≤ ∫ s in (0 : ℝ)..t, logWeight s :=
        intervalIntegral.integral_nonneg (by linarith) fun s _ => logWeight_nonneg s
      have hle : (∫ s in (0 : ℝ)..t, logWeight s) ≤ ∫ s in (0 : ℝ)..1, logWeight s :=
        intervalIntegral.integral_mono_interval le_rfl (by linarith) (by linarith)
          (Eventually.of_forall logWeight_nonneg)
          (contDiff_logWeight.continuous.intervalIntegrable 0 1)
      exact ⟨div_nonneg hnn hZ.le, div_le_one_of_le₀ hle hZ.le⟩

lemma one_sub_mul_deriv_logStep_le (t : ℝ) :
    (1 - t) * deriv logStep t ≤ 1 / 4 := by
  rw [(hasDerivAt_logStep t).deriv]
  have hZ := four_le_integral_logWeight
  have hZp : 0 < ∫ s in (0 : ℝ)..1, logWeight s := by linarith
  calc (1 - t) * (logWeight t / ∫ s in (0 : ℝ)..1, logWeight s)
      = ((1 - t) * logWeight t) / ∫ s in (0 : ℝ)..1, logWeight s := by ring
    _ ≤ 1 / ∫ s in (0 : ℝ)..1, logWeight s :=
        div_le_div_of_nonneg_right (one_sub_mul_logWeight_le t) hZp.le
    _ ≤ 1 / 4 := one_div_le_one_div_of_le (by norm_num) hZ

/-! Euler-Cauchy exact profile `f2(r) = sqrt(N + r) * (C1 sin(L/4) + C2 cos(L/4))`. -/

/-- Trigonometric positivity on `(π/2, θ₁]` for the Euler–Cauchy mode. -/
private lemma euler_cauchy_trig_pos {C1 C2 θ θ₁ : ℝ}
    (hC1 : 0 < C1) (hC2 : 0 < C2) (hA1 : 0 < C1 / 4 + C2 / 2)
    (hθ_lo : Real.pi / 2 < θ) (hθ_le : θ ≤ θ₁) (hθ1_hi : θ₁ < Real.pi)
    (htrig : (C1 / 4 + C2 / 2) * Real.cos θ₁ + (C1 / 2 - C2 / 4) * Real.sin θ₁ = 0) :
    0 < C1 * Real.sin θ + C2 * Real.cos θ := by
  set A1 := C1 / 4 + C2 / 2
  set B1 := C1 / 2 - C2 / 4
  have hsp : 0 < Real.sin θ := Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  have hsp1 : 0 < Real.sin θ₁ := Real.sin_pos_of_pos_of_lt_pi (by linarith) hθ1_hi
  have hge : 0 ≤ A1 * Real.cos θ + B1 * Real.sin θ := by
    have hsub := Real.sin_sub θ₁ θ
    have hsnn : 0 ≤ Real.sin (θ₁ - θ) :=
      Real.sin_nonneg_of_mem_Icc ⟨by linarith, by linarith⟩
    have h1 : -Real.cos θ / Real.sin θ ≤ -Real.cos θ₁ / Real.sin θ₁ := by
      rw [div_le_div_iff₀ hsp hsp1]; linarith
    have h2 : -Real.cos θ₁ / Real.sin θ₁ = B1 / A1 := by
      rw [div_eq_div_iff hsp1.ne' hA1.ne']; linarith
    rw [h2, div_le_div_iff₀ hsp hA1] at h1
    linarith
  have hid : A1 * (C1 * Real.sin θ + C2 * Real.cos θ) =
      C2 * (A1 * Real.cos θ + B1 * Real.sin θ) + ((C1 ^ 2 + C2 ^ 2) / 4) * Real.sin θ := by
    dsimp [A1, B1]; ring
  have hmul : 0 < A1 * (C1 * Real.sin θ + C2 * Real.cos θ) := by
    rw [hid]
    have t1 : 0 ≤ C2 * (A1 * Real.cos θ + B1 * Real.sin θ) := mul_nonneg hC2.le hge
    have t2 : 0 < ((C1 ^ 2 + C2 ^ 2) / 4) * Real.sin θ := mul_pos (by positivity) hsp
    linarith
  exact pos_of_mul_pos_right hmul hA1.le

/-- Trigonometric positivity on `[1/2, 1)` (slightly negative phase) for the Euler–Cauchy mode. -/
private lemma euler_cauchy_neg_phase_pos {N r C1 C2 θ : ℝ}
    (hN : 30 ≤ N) (hr_lo : 1 / 2 ≤ r) (hr_lt : r < 1)
    (hC1_hi : C1 ≤ 4 * Real.sqrt (N + 1))
    (hC2_lo : (9 / 10 : ℝ) / Real.sqrt (N + 1) ≤ C2)
    (hθ_eq : θ = Real.log ((N + r) / (N + 1)) / 4) :
    0 < C1 * Real.sin θ + C2 * Real.cos θ := by
  have hnr : 0 < N + r := by linarith
  have hN1 : 0 < N + 1 := by linarith
  have hθ_neg : θ < 0 := by
    rw [hθ_eq]
    exact div_neg_of_neg_of_pos (Real.log_neg (div_pos hnr hN1)
      ((div_lt_one hN1).mpr (by linarith))) (by norm_num)
  have hθ_lo : -(1 / (8 * (N + 1 / 2))) ≤ θ := by
    have h2 : Real.log ((N + 1) / (N + r)) ≤ (1 - r) / (N + r) := by
      have := Real.log_le_sub_one_of_pos (div_pos hN1 hnr)
      have hs : (N + 1) / (N + r) - 1 = (1 - r) / (N + r) := by field_simp; ring
      linarith
    have h4 : (1 - r) / (N + r) ≤ (1 / 2) / (N + 1 / 2) := by
      rw [div_le_div_iff₀ hnr (by linarith)]; nlinarith
    have h5 : (1 / 2 : ℝ) / (N + 1 / 2) / 4 = 1 / (8 * (N + 1 / 2)) := by
      have : N + 1 / 2 ≠ 0 := by linarith
      field_simp; ring
    have h1 : θ = -(Real.log ((N + 1) / (N + r)) / 4) := by
      rw [hθ_eq, ← neg_div, ← Real.log_inv, inv_div]
    rw [h1]; linarith
  have hsin_bd : C1 * (-Real.sin θ) ≤ (3 / 5) * C2 := by
    rw [← Real.sin_neg]
    have hsl : Real.sin (-θ) ≤ 1 / (8 * (N + 1 / 2)) :=
      (Real.sin_lt (by linarith)).le.trans (by linarith)
    have hsp : 0 ≤ Real.sin (-θ) := (Real.sin_pos_of_pos_of_lt_pi (by linarith) (by
      have : 1 / (8 * (N + 1 / 2)) ≤ 1 := div_le_one_of_le₀ (by linarith) (by linarith)
      linarith [Real.pi_gt_three])).le
    have hm1 : C1 * Real.sin (-θ) ≤ (4 * Real.sqrt (N + 1)) * (1 / (8 * (N + 1 / 2))) :=
      mul_le_mul hC1_hi hsl hsp (by positivity)
    have hm2 : (4 * Real.sqrt (N + 1)) * (1 / (8 * (N + 1 / 2))) ≤
        (27 / 50 : ℝ) / Real.sqrt (N + 1) := by
      have heq : (4 * Real.sqrt (N + 1)) * (1 / (8 * (N + 1 / 2))) =
          Real.sqrt (N + 1) / (2 * N + 1) := by
        have : 2 * N + 1 ≠ 0 := by linarith
        field_simp; ring
      rw [heq, div_le_div_iff₀ (by linarith) (Real.sqrt_pos.mpr hN1)]
      nlinarith [Real.mul_self_sqrt hN1.le]
    have hm3 : (27 / 50 : ℝ) / Real.sqrt (N + 1) ≤ (3 / 5) * C2 := by
      calc (27 / 50 : ℝ) / Real.sqrt (N + 1)
          = (3 / 5) * ((9 / 10) / Real.sqrt (N + 1)) := by ring
        _ ≤ (3 / 5) * C2 := mul_le_mul_of_nonneg_left hC2_lo (by norm_num)
    linarith
  have hcos_lo : (3 / 4 : ℝ) ≤ Real.cos θ := by
    have hc2 := Real.cos_two_mul (-θ / 2)
    have hs2 := Real.sin_sq_add_cos_sq (-θ / 2)
    rw [show 2 * (-θ / 2) = -θ by ring, Real.cos_neg] at hc2
    have hsl : Real.sin (-θ / 2) ≤ -θ / 2 := (Real.sin_lt (by linarith)).le
    have hsnn : 0 ≤ Real.sin (-θ / 2) := (Real.sin_pos_of_pos_of_lt_pi (by linarith) (by
      have : 1 / (8 * (N + 1 / 2)) ≤ 1 := div_le_one_of_le₀ (by linarith) (by linarith)
      linarith [Real.pi_gt_three])).le
    have hθ_small : -θ ≤ 1 / 2 := by
      have : 1 / (8 * (N + 1 / 2)) ≤ 1 / 2 :=
        one_div_le_one_div_of_le two_pos (by linarith)
      linarith
    nlinarith
  have hC2_pos : 0 < C2 := lt_of_lt_of_le (by positivity) hC2_lo
  nlinarith

private lemma nine_tenths_le_mul_sin {N : ℝ} (hN : 30 ≤ N) :
    (9 / 10 : ℝ) ≤ N * Real.sin (1 / N) := by
  have hNp : 0 < N := by linarith
  have hpos : 0 < 1 / N := one_div_pos.mpr hNp
  have hsg := Real.sin_gt_sub_cube hpos
  have h2 : (1 / N) ^ 2 ≤ 1 / 10 := by
    rw [one_div_pow]; exact one_div_le_one_div_of_le (by norm_num) (by nlinarith)
  have h3 : (1 / N) ^ 3 ≤ (1 / 10) * (1 / N) := by rw [pow_succ']; nlinarith
  have hm := mul_le_mul_of_nonneg_left (show (9 / 10) * (1 / N) ≤ Real.sin (1 / N) by linarith) hNp.le
  have hs : N * ((9 / 10) * (1 / N)) = 9 / 10 := by have := hNp.ne'; field_simp
  linarith

private lemma euler_cauchy_f2_pos {N R1 C1 C2 θ₁ : ℝ}
    (hN : 30 ≤ N) (hθ1_lo : Real.pi / 2 < θ₁) (hθ1_hi : θ₁ < Real.pi)
    (hC2 : 0 < C2) (hC1 : 0 < C1)
    (hC1_hi : C1 ≤ 4 * Real.sqrt (N + 1))
    (hC2_lo : (9 / 10 : ℝ) / Real.sqrt (N + 1) ≤ C2)
    (htrig : (C1 / 4 + C2 / 2) * Real.cos θ₁ + (C1 / 2 - C2 / 4) * Real.sin θ₁ = 0)
    (hL_hi : ∀ r ∈ Icc (1 / 2 : ℝ) R1, Real.log ((N + r) / (N + 1)) / 4 ≤ θ₁) :
    ∀ r ∈ Icc (1 / 2 : ℝ) R1,
      0 < Real.sqrt (N + r) *
        (C1 * Real.sin (Real.log ((N + r) / (N + 1)) / 4) +
          C2 * Real.cos (Real.log ((N + r) / (N + 1)) / 4)) := by
  intro r hr
  have hnr : 0 < N + r := by linarith [hr.1]
  have hN1 : 0 < N + 1 := by linarith
  refine mul_pos (Real.sqrt_pos.mpr hnr) ?_
  set θ := Real.log ((N + r) / (N + 1)) / 4
  have hhi : θ ≤ θ₁ := hL_hi r hr
  by_cases hr1 : 1 ≤ r
  · have hlo : 0 ≤ θ := div_nonneg (Real.log_nonneg ((one_le_div hN1).mpr (by linarith))) (by norm_num)
    by_cases h0 : θ = 0
    · rw [h0, Real.sin_zero, Real.cos_zero]; linarith
    · have hsp : 0 < Real.sin θ :=
        Real.sin_pos_of_pos_of_lt_pi (lt_of_le_of_ne hlo (Ne.symm h0)) (by linarith)
      by_cases hc : 0 ≤ Real.cos θ
      · nlinarith [mul_pos hC1 hsp, mul_nonneg hC2.le hc]
      · have hgt : Real.pi / 2 < θ := by
          by_contra hle; exact hc (Real.cos_nonneg_of_mem_Icc ⟨by linarith, le_of_not_gt hle⟩)
        exact euler_cauchy_trig_pos hC1 hC2 (by linarith) hgt hhi hθ1_hi htrig
  · exact euler_cauchy_neg_phase_pos hN hr.1 (lt_of_not_ge hr1) hC1_hi hC2_lo rfl

private lemma euler_cauchy_bounds {N R1 C1 C2 θ₁ : ℝ}
    (hN : 30 ≤ N) (hθ1_lo : Real.pi / 2 < θ₁) (hC1_pos : 2 * Real.sqrt (N + 1) ≤ C1)
    (hR1_ge : 10 ≤ R1)
    (hLR1 : Real.log ((N + R1) / (N + 1)) / 4 = θ₁)
    {f2 g1 : ℝ → ℝ}
    (hf2_def : ∀ r, f2 r = Real.sqrt (N + r) *
      (C1 * Real.sin (Real.log ((N + r) / (N + 1)) / 4) +
        C2 * Real.cos (Real.log ((N + r) / (N + 1)) / 4)))
    (hf2_hd : ∀ r > 0, HasDerivAt f2 (g1 r) r)
    (hf2_d1 : ∀ r > 0, deriv f2 r = g1 r)
    (hf2_d2 : ∀ r > 0, deriv (deriv f2) r = -(5 / 16) * f2 r / (N + r) ^ 2)
    (hf2_1_le : f2 1 ≤ 1) (hd1_le : deriv f2 1 ≤ 1) (hdR1 : deriv f2 R1 = 0)
    (hf2_pos : ∀ r ∈ Icc (1 / 2 : ℝ) R1, 0 < f2 r) :
    (∀ r ∈ Icc (1 / 2 : ℝ) R1, 0 ≤ deriv f2 r) ∧
    (∀ r ∈ Icc (1 / 2 : ℝ) (3 / 2 : ℝ), f2 r ≤ 2) ∧
    10 ≤ f2 R1 ∧
    (∀ r ∈ Icc (R1 - 1) R1, f2 r ≤ f2 R1 ∧ f2 R1 ≤ (11 / 10 : ℝ) * f2 r) := by
  have hN1 : 0 < N + 1 := by linarith
  have hg1_diff : ∀ s > 0, HasDerivAt (deriv f2) (deriv (deriv f2) s) s := fun s hs => by
    have hc : ContDiffAt ℝ ∞ f2 s := by
      rw [show f2 = _ from funext hf2_def]
      have hnu : (N + s) ≠ 0 := by linarith
      have hdiv : (N + s) / (N + 1) ≠ 0 := (div_pos (by linarith) hN1).ne'
      have hL : ContDiffAt ℝ ∞ (fun u => Real.log ((N + u) / (N + 1)) / 4) s :=
        ((Real.contDiffAt_log.mpr hdiv).comp s
          ((contDiffAt_const.add contDiffAt_id).div_const (N + 1))).div_const 4
      exact ((contDiffAt_const.add contDiffAt_id).sqrt hnu).mul
        ((contDiffAt_const.mul (Real.contDiff_sin.contDiffAt.comp s hL)).add
          (contDiffAt_const.mul (Real.contDiff_cos.contDiffAt.comp s hL)))
    have hfd : ContDiffAt ℝ ∞ (fderiv ℝ f2) s := hc.fderiv_right (m := ∞) (by simp)
    have hd : ContDiffAt ℝ ∞ (deriv f2) s := hfd.clm_apply contDiffAt_const
    exact (hd.differentiableAt (by simp)).hasDerivAt
  have hd_nn : ∀ r ∈ Icc (1 / 2 : ℝ) R1, 0 ≤ deriv f2 r := fun r hr => by
    rcases eq_or_lt_of_le hr.2 with rfl | hlt
    · simp [hdR1]
    · obtain ⟨c, hc, hmv⟩ := exists_hasDerivAt_eq_slope (deriv f2) (deriv (deriv f2)) hlt
        (fun s hs => (hg1_diff s (by linarith [hr.1, hs.1])).continuousAt.continuousWithinAt)
        (fun s hs => hg1_diff s (by linarith [hr.1, hs.1]))
      have hcn : deriv (deriv f2) c < 0 := by
        rw [hf2_d2 c (by linarith [hr.1, hc.1])]
        have := hf2_pos c ⟨by linarith [hr.1, hc.1], hc.2.le⟩
        exact div_neg_of_neg_of_pos (by linarith) (sq_pos_of_pos (by linarith [hr.1, hc.1]))
      rw [hdR1, zero_sub, eq_div_iff (sub_ne_zero.mpr hlt.ne')] at hmv
      linarith [mul_neg_of_neg_of_pos hcn (sub_pos.mpr hlt)]
  have hmono : ∀ a b, a ∈ Icc (1 / 2 : ℝ) R1 → b ∈ Icc (1 / 2 : ℝ) R1 → a ≤ b → f2 a ≤ f2 b := by
    intro a b ha hb hab
    rcases eq_or_lt_of_le hab with rfl | hlt
    · exact le_rfl
    · obtain ⟨c, hc, hmv⟩ := exists_hasDerivAt_eq_slope f2 (deriv f2) hlt
        (fun s hs => (hf2_hd s (by linarith [ha.1, hs.1])).continuousAt.continuousWithinAt)
        (fun s hs => hf2_d1 s (by linarith [ha.1, hs.1]) ▸ hf2_hd s (by linarith [ha.1, hs.1]))
      have hcnn := hd_nn c ⟨by linarith [ha.1, hc.1], hc.2.le.trans hb.2⟩
      rw [eq_div_iff (sub_ne_zero.mpr hlt.ne')] at hmv
      linarith [mul_nonneg hcnn (sub_nonneg.mpr hlt.le)]
  have hle2 : ∀ r ∈ Icc (1 / 2 : ℝ) (3 / 2 : ℝ), f2 r ≤ 2 := fun r hr => by
    refine (hmono r (3 / 2) ⟨hr.1, by linarith [hr.2]⟩ ⟨by norm_num, by linarith⟩ hr.2).trans ?_
    have hds : ∀ s ∈ Ioo (1 : ℝ) (3 / 2 : ℝ), deriv f2 s ≤ 1 := fun s hs => by
      obtain ⟨c, hc, hmv⟩ := exists_hasDerivAt_eq_slope (deriv f2) (deriv (deriv f2)) hs.1
        (fun u hu => (hg1_diff u (by linarith [hu.1])).continuousAt.continuousWithinAt)
        (fun u hu => hg1_diff u (by linarith [hu.1]))
      have hcn : deriv (deriv f2) c ≤ 0 := by
        rw [hf2_d2 c (by linarith [hc.1])]
        have := hf2_pos c ⟨by linarith [hc.1], by linarith [hc.2, hs.2]⟩
        exact div_nonpos_of_nonpos_of_nonneg (by linarith) (sq_nonneg _)
      rw [eq_div_iff (sub_ne_zero.mpr hs.1.ne')] at hmv
      linarith [mul_nonpos_of_nonpos_of_nonneg hcn (sub_nonneg.mpr hs.1.le)]
    obtain ⟨c, hc, hmv⟩ := exists_hasDerivAt_eq_slope f2 (deriv f2) (show (1 : ℝ) < 3 / 2 by norm_num)
      (fun s hs => (hf2_hd s (by linarith [hs.1])).continuousAt.continuousWithinAt)
      (fun s hs => hf2_d1 s (by linarith [hs.1]) ▸ hf2_hd s (by linarith [hs.1]))
    have := hds c hc; rw [eq_div_iff (by norm_num)] at hmv; linarith
  have hR1_10 : 10 ≤ f2 R1 := by
    set rs : ℝ := (N + 1) * Real.exp (2 * Real.pi) - N
    have hrs_lo : 1 ≤ rs := by
      have : (1 : ℝ) ≤ Real.exp (2 * Real.pi) := Real.one_le_exp (mul_nonneg zero_le_two Real.pi_pos.le)
      dsimp [rs]; nlinarith
    have hrs_hi : rs ≤ R1 := by
      have h1 : Real.log ((N + R1) / (N + 1)) = 4 * θ₁ := by linarith
      have hexp0 := Real.exp_log (div_pos (show 0 < N + R1 by linarith) hN1)
      rw [h1] at hexp0
      have hexp : N + R1 = (N + 1) * Real.exp (4 * θ₁) := (div_eq_iff hN1.ne').mp hexp0.symm |>.trans (mul_comm _ _)
      have hle_e := Real.exp_le_exp.mpr (show 2 * Real.pi ≤ 4 * θ₁ by linarith)
      dsimp [rs]; nlinarith
    have hLrs : Real.log ((N + rs) / (N + 1)) / 4 = Real.pi / 2 := by
      dsimp [rs]
      rw [show N + ((N + 1) * Real.exp (2 * Real.pi) - N) = (N + 1) * Real.exp (2 * Real.pi) by ring,
        mul_div_cancel_left₀ _ hN1.ne', Real.log_exp]; ring
    have hfrs : 10 ≤ f2 rs := by
      rw [hf2_def rs, hLrs, Real.sin_pi_div_two, Real.cos_pi_div_two, mul_one, mul_zero, add_zero]
      have hsge : Real.sqrt (N + 1) ≤ Real.sqrt (N + rs) := Real.sqrt_le_sqrt (by linarith)
      have hsq : Real.sqrt (N + 1) * (2 * Real.sqrt (N + 1)) = 2 * (N + 1) := by
        rw [← mul_assoc, mul_comm (Real.sqrt _) 2, mul_assoc, Real.mul_self_sqrt hN1.le]
      linarith [mul_le_mul hsge hC1_pos (mul_nonneg zero_le_two (Real.sqrt_nonneg _)) (Real.sqrt_nonneg _)]
    exact hfrs.trans (hmono rs R1 ⟨by linarith, hrs_hi⟩ ⟨by linarith, le_rfl⟩ hrs_hi)
  refine ⟨hd_nn, hle2, hR1_10, fun r hr => ⟨hmono r R1 ⟨by linarith [hr.1], hr.2⟩ ⟨by linarith, le_rfl⟩ hr.2, ?_⟩⟩
  rcases eq_or_lt_of_le hr.2 with rfl | hlt
  · linarith
  · have hd_hi : ∀ s ∈ Ioo r R1, deriv f2 s ≤ f2 R1 / 20 := fun s hs => by
      obtain ⟨c, hc, hmv⟩ := exists_hasDerivAt_eq_slope (deriv f2) (deriv (deriv f2)) hs.2
        (fun u hu => (hg1_diff u (by linarith [hr.1, hs.1, hu.1])).continuousAt.continuousWithinAt)
        (fun u hu => hg1_diff u (by linarith [hr.1, hs.1, hu.1]))
      have hfc : f2 c ≤ f2 R1 := hmono c R1 ⟨by linarith [hr.1, hs.1, hc.1], hc.2.le⟩ ⟨by linarith, le_rfl⟩ hc.2.le
      have hnc : 20 ≤ N + c := by linarith [hr.1, hs.1, hc.1]
      have hdd : -deriv (deriv f2) c ≤ f2 R1 / 20 := by
        rw [hf2_d2 c (by linarith [hr.1, hs.1, hc.1])]
        have hpos : 0 < f2 R1 := by linarith
        have hfcp := hf2_pos c ⟨by linarith [hr.1, hs.1, hc.1], hc.2.le⟩
        calc -(-(5 / 16) * f2 c / (N + c) ^ 2) = (5 / 16) * f2 c / (N + c) ^ 2 := by ring
          _ ≤ f2 R1 / 20 ^ 2 := div_le_div₀ hpos.le (by linarith) (by norm_num) (pow_le_pow_left₀ (by norm_num) hnc 2)
          _ ≤ f2 R1 / 20 := div_le_div_of_nonneg_left hpos.le (by norm_num) (by norm_num)
      rw [hdR1, zero_sub, eq_div_iff (sub_ne_zero.mpr hs.2.ne')] at hmv
      have hds_eq : deriv f2 s = (-deriv (deriv f2) c) * (R1 - s) := by linarith
      rw [hds_eq]
      exact (mul_le_mul hdd (show R1 - s ≤ 1 by linarith [hr.1, hs.1]) (sub_nonneg.mpr hs.2.le) (by linarith)).trans (by linarith)
    obtain ⟨c, hc, hmv⟩ := exists_hasDerivAt_eq_slope f2 (deriv f2) hlt
      (fun s hs => (hf2_hd s (by linarith [hr.1, hs.1])).continuousAt.continuousWithinAt)
      (fun s hs => hf2_d1 s (by linarith [hr.1, hs.1]) ▸ hf2_hd s (by linarith [hr.1, hs.1]))
    have hdc := hd_hi c hc
    rw [eq_div_iff (sub_ne_zero.mpr hlt.ne')] at hmv
    have hm1 := mul_le_mul hdc (show R1 - r ≤ 1 by linarith [hr.1]) (sub_nonneg.mpr hlt.le) (show 0 ≤ f2 R1 / 20 by linarith)
    linarith

lemma euler_cauchy_profile (N : ℝ) (hN : 30 ≤ N) :
    ∃ (f2 : ℝ → ℝ) (R1 : ℝ),
      ContDiffOn ℝ ∞ f2 (Ioi (0 : ℝ)) ∧
      f2 1 = N * Real.sin (1 / N) ∧
      deriv f2 1 = deriv (fun r => N * Real.sin (r / N)) 1 ∧
      (∀ r > 0, deriv (deriv f2) r = -(5 / 16) * f2 r / (N + r) ^ 2) ∧
      10 ≤ R1 ∧
      deriv f2 R1 = 0 ∧
      (∀ r ∈ Icc (1 / 2 : ℝ) R1, 0 < f2 r) ∧
      (∀ r ∈ Icc (1 / 2 : ℝ) R1, 0 ≤ deriv f2 r) ∧
      (∀ r ∈ Icc (1 / 2 : ℝ) (3 / 2 : ℝ), f2 r ≤ 2) ∧
      10 ≤ f2 R1 ∧
      (∀ r ∈ Icc (R1 - 1) R1, f2 r ≤ f2 R1 ∧ f2 R1 ≤ (11 / 10 : ℝ) * f2 r) := by
  let f1 : ℝ → ℝ := fun r => N * Real.sin (r / N)
  let C2 : ℝ := f1 1 / Real.sqrt (N + 1)
  let C1 : ℝ := 4 * (Real.cos (1 / N) * Real.sqrt (N + 1) - C2 / 2)
  let L : ℝ → ℝ := fun r => Real.log ((N + r) / (N + 1)) / 4
  let f2 : ℝ → ℝ := fun r => Real.sqrt (N + r) * (C1 * Real.sin (L r) + C2 * Real.cos (L r))
  have hNp : 0 < N := by linarith
  have hN1 : 0 < N + 1 := by linarith
  have hsN1 : 0 < Real.sqrt (N + 1) := Real.sqrt_pos.mpr hN1
  have hL_smooth : ContDiffOn ℝ ∞ L (Ioi 0) := fun r (hr : 0 < r) => by
    refine ((ContDiffAt.log ?_ ?_).div_const 4).contDiffWithinAt
    · fun_prop
    · exact (div_pos (by linarith) hN1).ne'
  have hf2_smooth : ContDiffOn ℝ ∞ f2 (Ioi 0) := fun r (hr : 0 < r) => by
    have hnr : N + r ≠ 0 := by linarith
    have hsq : ContDiffWithinAt ℝ ∞ (fun s : ℝ => Real.sqrt (N + s)) (Ioi 0) r :=
      ((contDiffAt_const.add contDiffAt_id).sqrt hnr).contDiffWithinAt
    have hsi : ContDiffWithinAt ℝ ∞ (fun s => Real.sin (L s)) (Ioi 0) r :=
      Real.contDiff_sin.contDiffAt.comp_contDiffWithinAt r (hL_smooth r hr)
    have hco : ContDiffWithinAt ℝ ∞ (fun s => Real.cos (L s)) (Ioi 0) r :=
      Real.contDiff_cos.contDiffAt.comp_contDiffWithinAt r (hL_smooth r hr)
    exact hsq.mul ((contDiffWithinAt_const.mul hsi).add (contDiffWithinAt_const.mul hco))
  have hL_deriv : ∀ r > 0, HasDerivAt L (1 / (4 * (N + r))) r := by
    intro r hr
    have hnr : 0 < N + r := by linarith
    have hd : HasDerivAt (fun s : ℝ => (N + s) / (N + 1)) ((0 + 1) / (N + 1)) r :=
      ((hasDerivAt_const r N).add (hasDerivAt_id r)).div_const (N + 1)
    have hl : HasDerivAt L (((0 + 1) / (N + 1)) / ((N + r) / (N + 1)) / 4) r :=
      (hd.log (div_pos hnr hN1).ne').div_const 4
    convert hl using 1
    have h1 : N + 1 ≠ 0 := hN1.ne'
    have h2 : N + r ≠ 0 := hnr.ne'
    field_simp; norm_num
  let g1 : ℝ → ℝ := fun r =>
    ((C1 / 4 + C2 / 2) * Real.cos (L r) + (C1 / 2 - C2 / 4) * Real.sin (L r)) / Real.sqrt (N + r)
  have hf2_hd : ∀ r > 0, HasDerivAt f2 (g1 r) r := by
    intro r hr
    have hnr : 0 < N + r := by linarith
    have hsnr : Real.sqrt (N + r) ≠ 0 := (Real.sqrt_pos.mpr hnr).ne'
    have hnr_ne : N + r ≠ 0 := hnr.ne'
    have hsq : HasDerivAt (fun s => Real.sqrt (N + s)) ((0 + 1) / (2 * Real.sqrt (N + r))) r :=
      ((hasDerivAt_const r N).add (hasDerivAt_id r)).sqrt hnr_ne
    have hsi : HasDerivAt (fun s => C1 * Real.sin (L s))
        (C1 * (Real.cos (L r) * (1 / (4 * (N + r))))) r := (hL_deriv r hr).sin.const_mul C1
    have hco : HasDerivAt (fun s => C2 * Real.cos (L s))
        (C2 * (-Real.sin (L r) * (1 / (4 * (N + r))))) r := (hL_deriv r hr).cos.const_mul C2
    have hprod : HasDerivAt f2 _ r := hsq.mul (hsi.add hco)
    convert hprod using 1
    dsimp [g1]
    have hsq2 : Real.sqrt (N + r) ^ 2 = N + r := Real.sq_sqrt hnr.le
    field_simp; rw [hsq2]; ring
  have hf2_d1 : ∀ r > 0, deriv f2 r = g1 r := fun r hr => (hf2_hd r hr).deriv
  have hf2_d2 : ∀ r > 0, deriv (deriv f2) r = -(5 / 16) * f2 r / (N + r) ^ 2 := by
    intro r hr
    have hnr : 0 < N + r := by linarith
    have hsnr : Real.sqrt (N + r) ≠ 0 := (Real.sqrt_pos.mpr hnr).ne'
    have hnr_ne : N + r ≠ 0 := hnr.ne'
    have heq : deriv f2 =ᶠ[𝓝 r] g1 := by
      filter_upwards [isOpen_Ioi.mem_nhds hr] with s hs; exact hf2_d1 s hs
    rw [heq.deriv_eq]
    have hsq : HasDerivAt (fun s => Real.sqrt (N + s)) ((0 + 1) / (2 * Real.sqrt (N + r))) r :=
      ((hasDerivAt_const r N).add (hasDerivAt_id r)).sqrt hnr_ne
    have hco : HasDerivAt (fun s => (C1 / 4 + C2 / 2) * Real.cos (L s))
        ((C1 / 4 + C2 / 2) * (-Real.sin (L r) * (1 / (4 * (N + r))))) r :=
      (hL_deriv r hr).cos.const_mul (C1 / 4 + C2 / 2)
    have hsi : HasDerivAt (fun s => (C1 / 2 - C2 / 4) * Real.sin (L s))
        ((C1 / 2 - C2 / 4) * (Real.cos (L r) * (1 / (4 * (N + r))))) r :=
      (hL_deriv r hr).sin.const_mul (C1 / 2 - C2 / 4)
    have hq : HasDerivAt g1 _ r := (hco.add hsi).div hsq hsnr
    rw [hq.deriv]; dsimp [f2]
    have hsq2 : Real.sqrt (N + r) ^ 2 = N + r := Real.sq_sqrt hnr.le
    have hsq4 : Real.sqrt (N + r) ^ 4 = (N + r) ^ 2 := by
      rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, hsq2]
    field_simp; norm_num; rw [hsq4, hsq2]; ring
  have hL1 : L 1 = 0 := by simp [L, div_self hN1.ne']
  have hf2_1 : f2 1 = f1 1 := by
    simp [f2, hL1, C2, mul_div_cancel₀ _ hsN1.ne']
  have hf1_d1 : deriv f1 1 = Real.cos (1 / N) := by
    have hd : HasDerivAt f1 (N * (Real.cos (1 / N) * (1 / N))) 1 :=
      ((hasDerivAt_id (1 : ℝ)).div_const N).sin.const_mul N
    rw [hd.deriv]; field_simp
  have hf2_d1_1 : deriv f2 1 = deriv f1 1 := by
    rw [hf2_d1 1 zero_lt_one, hf1_d1]
    dsimp [g1]; rw [hL1, Real.cos_zero, Real.sin_zero]
    dsimp [C1]; field_simp; ring
  -- Bounds on C1, C2 to locate the first zero R1 of deriv f2 cleanly!
  have hsin1 : 1 / (2 * N) ≤ Real.sin (1 / N) ∧ Real.sin (1 / N) ≤ 1 / N := by
    have hpos : 0 < 1 / N := by positivity
    have hle1 : 1 / N ≤ 1 := div_le_one_of_le₀ (by linarith) hNp.le
    refine ⟨?_, (Real.sin_lt hpos).le⟩
    have hsg := Real.sin_gt_sub_cube hpos
    have hcube : (1 / N) ^ 3 ≤ (1 / 2) * (1 / N) := by
      have : (1 / N) ^ 2 ≤ 1 / 2 := by
        rw [one_div_pow]; exact one_div_le_one_div_of_le (by norm_num) (by nlinarith)
      nlinarith
    have : 1 / (2 * N) = (1 / 2) * (1 / N) := by ring
    linarith
  have hf1_1_bounds : 1 / 2 ≤ f1 1 ∧ f1 1 ≤ 1 := by
    dsimp [f1]
    have hNne : N ≠ 0 := hNp.ne'
    refine ⟨?_, ?_⟩
    · have := mul_le_mul_of_nonneg_left hsin1.1 hNp.le
      have hs : N * (1 / (2 * N)) = 1 / 2 := by field_simp
      linarith
    · have := mul_le_mul_of_nonneg_left hsin1.2 hNp.le
      have hs : N * (1 / N) = 1 := by field_simp
      linarith
  have hcos1_ineq : 1 - (1 / N) ^ 2 / 2 ≤ Real.cos (1 / N) := by
    have hc2 := Real.cos_two_mul (1 / (2 * N))
    have hs2 := Real.sin_sq_add_cos_sq (1 / (2 * N))
    rw [show 2 * (1 / (2 * N)) = 1 / N by ring] at hc2
    have hsl : Real.sin (1 / (2 * N)) ^ 2 ≤ (1 / (2 * N)) ^ 2 := by
      have h1 : Real.sin (1 / (2 * N)) ≤ 1 / (2 * N) := (Real.sin_lt (by positivity)).le
      have h2 : 0 ≤ Real.sin (1 / (2 * N)) := (Real.sin_pos_of_pos_of_lt_pi (by positivity) (by
        have : 1 / (2 * N) ≤ 1 := div_le_one_of_le₀ (by linarith) (by linarith)
        linarith [Real.pi_gt_three])).le
      nlinarith
    have h4 : (1 / (2 * N)) ^ 2 = (1 / N) ^ 2 / 4 := by ring
    linarith
  have hcos1 : 1 / 2 ≤ Real.cos (1 / N) ∧ Real.cos (1 / N) ≤ 1 := by
    refine ⟨?_, Real.cos_le_one _⟩
    have h2 : (1 / N) ^ 2 ≤ 1 := by
      rw [one_div_pow]; exact div_le_one_of_le₀ (show (1 : ℝ) ≤ N ^ 2 by nlinarith) (by positivity)
    linarith
  have hC2_pos : 0 < C2 := div_pos (by linarith) hsN1
  have hC2_le : C2 ≤ 1 / Real.sqrt (N + 1) := div_le_div_of_nonneg_right hf1_1_bounds.2 hsN1.le
  have hC1_pos : 2 * Real.sqrt (N + 1) ≤ C1 := by
    have hcs : C2 ≤ (1 / 2) * Real.sqrt (N + 1) := by
      refine hC2_le.trans ?_
      rw [div_le_iff₀ hsN1]
      nlinarith [Real.mul_self_sqrt hN1.le]
    have hc1 : (1 - (1 / N) ^ 2 / 2) * Real.sqrt (N + 1) ≤ Real.cos (1 / N) * Real.sqrt (N + 1) :=
      mul_le_mul_of_nonneg_right hcos1_ineq hsN1.le
    have hN2 : (1 / N) ^ 2 ≤ 1 / 900 := by
      rw [one_div_pow]; exact one_div_le_one_div_of_le (by norm_num) (by nlinarith)
    have hc1' : (1 - 1 / 1800) * Real.sqrt (N + 1) ≤ Real.cos (1 / N) * Real.sqrt (N + 1) :=
      (mul_le_mul_of_nonneg_right (by linarith) hsN1.le).trans hc1
    dsimp [C1]; linarith
  -- Write C1 sin θ + C2 cos θ and find exact θ₁ ∈ (π/2, π) where (C1/4 + C2/2) cos θ₁ + (C1/2 - C2/4) sin θ₁ = 0!
  set A1 : ℝ := C1 / 4 + C2 / 2
  set B1 : ℝ := C1 / 2 - C2 / 4
  have hA1 : 0 < A1 := by dsimp [A1]; linarith
  have hB1 : 0 < B1 := by
    dsimp [B1]
    have : C2 ≤ Real.sqrt (N + 1) := by
      refine hC2_le.trans ?_
      rw [div_le_iff₀ hsN1, Real.mul_self_sqrt hN1.le]; linarith
    linarith
  set θ₁ : ℝ := Real.pi - Real.arctan (A1 / B1)
  have hat_pos : 0 < Real.arctan (A1 / B1) := Real.arctan_pos.mpr (div_pos hA1 hB1)
  have hat_lt : Real.arctan (A1 / B1) < Real.pi / 2 := Real.arctan_lt_pi_div_two _
  have hθ1_lo : Real.pi / 2 < θ₁ := by dsimp [θ₁]; linarith
  have hθ1_hi : θ₁ < Real.pi := by dsimp [θ₁]; linarith
  have htrig_zero : A1 * Real.cos θ₁ + B1 * Real.sin θ₁ = 0 := by
    dsimp [θ₁]
    rw [Real.cos_pi_sub, Real.sin_pi_sub, Real.cos_arctan, Real.sin_arctan]
    have hBne : B1 ≠ 0 := hB1.ne'
    have hsne : Real.sqrt (1 + (A1 / B1) ^ 2) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
    field_simp; ring
  set R1 : ℝ := (N + 1) * Real.exp (4 * θ₁) - N
  have hexp_ge : 10 ≤ Real.exp (4 * θ₁) := by
    have h4 : (6 : ℝ) ≤ 4 * θ₁ := by linarith [Real.pi_gt_three]
    have he1 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
    have he6 : (2 : ℝ) ^ 6 ≤ Real.exp 6 := by
      rw [show Real.exp 6 = (Real.exp 1) ^ 6 by rw [← Real.exp_nat_mul]; norm_num]
      exact pow_le_pow_left₀ (by norm_num) he1 6
    linarith [Real.exp_le_exp.mpr h4, show (10 : ℝ) ≤ 2 ^ 6 by norm_num]
  have hR1_ge : 10 ≤ R1 := by dsimp [R1]; nlinarith
  have hNR1 : N + R1 = (N + 1) * Real.exp (4 * θ₁) := by dsimp [R1]; ring
  have hLR1 : L R1 = θ₁ := by
    dsimp [L]; rw [hNR1, mul_div_cancel_left₀ _ hN1.ne', Real.log_exp]; ring
  have hdR1 : deriv f2 R1 = 0 := by
    rw [hf2_d1 R1 (by linarith)]; dsimp [g1]; rw [hLR1]
    change (A1 * Real.cos θ₁ + B1 * Real.sin θ₁) / _ = 0
    rw [htrig_zero, zero_div]
  -- Positivity of f2 on [1/2, R1]
  have hC1_pos' : 0 < C1 := by linarith
  have hC1_hi' : C1 ≤ 4 * Real.sqrt (N + 1) := by
    have hm := mul_le_mul_of_nonneg_right hcos1.2 hsN1.le
    rw [one_mul] at hm; dsimp only [C1]; linarith [hC2_pos]
  have hC2_lo' : (9 / 10 : ℝ) / Real.sqrt (N + 1) ≤ C2 :=
    div_le_div_of_nonneg_right (nine_tenths_le_mul_sin hN) hsN1.le
  have hf2_pos : ∀ r ∈ Icc (1 / 2 : ℝ) R1, 0 < f2 r :=
    euler_cauchy_f2_pos hN hθ1_lo hθ1_hi hC2_pos hC1_pos' hC1_hi' hC2_lo' htrig_zero (fun r hr => by
      rw [← hLR1]; dsimp only [L]
      exact div_le_div_of_nonneg_right (Real.log_le_log (div_pos (by linarith [hr.1]) hN1)
        (div_le_div_of_nonneg_right (by linarith [hr.2]) hN1.le)) (by norm_num))
  have hg1_hd : ∀ s > 0, HasDerivAt (deriv f2) (deriv (deriv f2) s) s := fun s hpos => by
    have heq : deriv f2 =ᶠ[𝓝 s] g1 := by
      filter_upwards [isOpen_Ioi.mem_nhds hpos] with u hu; exact hf2_d1 u hu
    have hLds := (hL_deriv s hpos).differentiableAt
    have hns : N + s ≠ 0 := by linarith
    have hsqd : DifferentiableAt ℝ (fun u => Real.sqrt (N + u)) s :=
      ((differentiableAt_const N).add differentiableAt_id).sqrt hns
    exact (((hLds.cos.const_mul _).add (hLds.sin.const_mul _)).div hsqd
      (Real.sqrt_pos.mpr (by linarith)).ne').congr_of_eventuallyEq heq |>.hasDerivAt
  have hd_nonneg : ∀ r ∈ Icc (1 / 2 : ℝ) R1, 0 ≤ deriv f2 r := by
    intro r hr
    by_cases hrr : r = R1
    · rw [hrr, hdR1]
    · have hlt : r < R1 := lt_of_le_of_ne hr.2 hrr
      obtain ⟨c, hc, hmv⟩ := exists_hasDerivAt_eq_slope (deriv f2) (deriv (deriv f2)) hlt
        (fun s hs => (hg1_hd s (by linarith [hr.1, hs.1])).continuousAt.continuousWithinAt)
        (fun s hs => hg1_hd s (by linarith [hr.1, hs.1]))
      have hc_neg : deriv (deriv f2) c < 0 := by
        rw [hf2_d2 c (by linarith [hr.1, hc.1])]
        have hfp : 0 < f2 c := hf2_pos c ⟨by linarith [hr.1, hc.1], hc.2.le⟩
        exact div_neg_of_neg_of_pos (by linarith) (sq_pos_of_pos (by linarith [hr.1, hc.1]))
      rw [eq_div_iff (sub_ne_zero.mpr hlt.ne')] at hmv
      have hRr : 0 < R1 - r := sub_pos.mpr hlt
      have hprod : deriv (deriv f2) c * (R1 - r) < 0 := mul_neg_of_neg_of_pos hc_neg hRr
      linarith
  obtain ⟨_, hf2_le2, hf2_R1_ge, hf2_ratio⟩ :=
    euler_cauchy_bounds hN hθ1_lo hC1_pos hR1_ge hLR1 (fun _ => rfl) hf2_hd hf2_d1 hf2_d2
      (by change f2 1 ≤ 1; rw [hf2_1]; exact hf1_1_bounds.2) (by rw [hf2_d1_1, hf1_d1]; exact hcos1.2) hdR1 hf2_pos
  exact ⟨f2, R1, hf2_smooth, hf2_1, hf2_d1_1, hf2_d2,
    hR1_ge, hdR1, hf2_pos, hd_nonneg, hf2_le2, hf2_R1_ge, hf2_ratio⟩

/-- Curvature bound on the `[1/2, 3/2]` smooth blend between `f₁` and `f₂`. -/
private lemma blend_curv_bound {S N0 : ℝ} {f1 f2 f0 : ℝ → ℝ}
    (hS1 : 1 ≤ S)
    (hSb : ∀ t, |deriv stdStep t| ≤ S ∧ |deriv (deriv stdStep) t| ≤ S)
    (hN0_def : N0 = 30 + 30 * S)
    (hf1_smooth : ContDiff ℝ ∞ f1)
    (hf2_smooth : ContDiffOn ℝ ∞ f2 (Ioi 0))
    (hf1_lo_fn : ∀ r ∈ Icc (1 / 2 : ℝ) (3 / 2 : ℝ), 1 / 4 ≤ f1 r)
    (hf2_1 : f2 1 = f1 1)
    (hf2_d1_1 : deriv f2 1 = deriv f1 1)
    (hdd_diff : ∀ s ∈ Icc (1 / 2 : ℝ) (3 / 2 : ℝ),
      |deriv (deriv f1) s| ≤ 2 / N0 ^ 2 ∧ |deriv (deriv f2) s| ≤ 2 / N0 ^ 2)
    {r : ℝ} (hr : r ∈ Icc (1 / 2 : ℝ) (3 / 2 : ℝ))
    (heq : f0 =ᶠ[𝓝 r] fun s => (1 - stdStep (s - 1 / 2)) * f1 s + stdStep (s - 1 / 2) * f2 s) :
    |deriv (deriv f0) r| ≤ 1 / 50 ∧ 1 / 5 ≤ f0 r := by
  have hN0p : 0 < N0 := by linarith
  have hrp : 0 < r := by linarith [hr.1]
  have hdf2_s : ContDiffOn ℝ ∞ (deriv f2) (Ioi 0) :=
    hf2_smooth.deriv_of_isOpen isOpen_Ioi le_rfl
  have hdf1_s : ContDiff ℝ ∞ (deriv f1) := (contDiff_infty_iff_deriv.mp hf1_smooth).2
  let df : ℝ → ℝ := fun s => f2 s - f1 s
  have hdf_c2 : ContDiffOn ℝ ∞ df (Ioi 0) := hf2_smooth.sub hf1_smooth.contDiffOn
  have hdf1 : df 1 = 0 := sub_eq_zero.mpr hf2_1
  have hddf_eq : ∀ s > 0, deriv df s = deriv f2 s - deriv f1 s := fun s hs =>
    deriv_sub ((hf2_smooth.contDiffAt (isOpen_Ioi.mem_nhds hs)).differentiableAt (by simp))
      (hf1_smooth.differentiable (by simp) s)
  have hdddf_eq : ∀ s > 0, deriv (deriv df) s = deriv (deriv f2) s - deriv (deriv f1) s := by
    intro s hs
    have he : deriv df =ᶠ[𝓝 s] fun u => deriv f2 u - deriv f1 u := by
      filter_upwards [isOpen_Ioi.mem_nhds hs] with u hu; exact hddf_eq u hu
    rw [he.deriv_eq]
    exact deriv_sub ((hdf2_s.contDiffAt (isOpen_Ioi.mem_nhds hs)).differentiableAt (by simp))
      (hdf1_s.differentiable (by simp) s)
  have hddf1 : deriv df 1 = 0 := by rw [hddf_eq 1 zero_lt_one, sub_eq_zero]; exact hf2_d1_1
  have hsum24 : 2 / N0 ^ 2 + 2 / N0 ^ 2 = 4 / N0 ^ 2 := by ring
  have hddf_diff : ∀ u ∈ Icc (1 / 2 : ℝ) (3 / 2 : ℝ), DifferentiableAt ℝ (deriv df) u := by
    intro u hu
    have hup : 0 < u := by linarith [hu.1]
    refine (((hdf2_s.sub hdf1_s.contDiffOn).contDiffAt
      (isOpen_Ioi.mem_nhds hup)).differentiableAt (by simp)).congr_of_eventuallyEq ?_
    filter_upwards [isOpen_Ioi.mem_nhds hup] with v hv; exact hddf_eq v hv
  have hddf_bd : ∀ s ∈ Icc (1 / 2 : ℝ) (3 / 2 : ℝ), |deriv df s| ≤ 4 / N0 ^ 2 := by
    intro s hs
    have hmvt := Convex.norm_image_sub_le_of_norm_deriv_le (s := Icc (1 / 2 : ℝ) (3 / 2 : ℝ))
      (fun u hu => hddf_diff u hu)
      (fun u hu => by
        rw [Real.norm_eq_abs, hdddf_eq u (by linarith [hu.1])]
        have ⟨b1, b2⟩ := hdd_diff u hu
        exact (abs_sub _ _).trans (by linarith))
      (convex_Icc _ _) (by norm_num : (1 : ℝ) ∈ Icc (1 / 2) (3 / 2)) hs
    rw [hddf1, sub_zero, Real.norm_eq_abs, Real.norm_eq_abs] at hmvt
    have hdist : |s - 1| ≤ 1 := abs_le.mpr ⟨by linarith [hs.1], by linarith [hs.2]⟩
    exact hmvt.trans ((mul_le_mul_of_nonneg_left hdist (by positivity)).trans (mul_one _).le)
  have hdf_bd : |df r| ≤ 4 / N0 ^ 2 := by
    have hmvt := Convex.norm_image_sub_le_of_norm_deriv_le (s := Icc (1 / 2 : ℝ) (3 / 2 : ℝ))
      (fun u hu => (hdf_c2.contDiffAt (isOpen_Ioi.mem_nhds
        (show (0 : ℝ) < u by linarith [hu.1]))).differentiableAt (by simp))
      (fun u hu => by rw [Real.norm_eq_abs]; exact hddf_bd u hu)
      (convex_Icc _ _) (by norm_num : (1 : ℝ) ∈ Icc (1 / 2) (3 / 2)) hr
    rw [hdf1, sub_zero, Real.norm_eq_abs, Real.norm_eq_abs] at hmvt
    have hdist : |r - 1| ≤ 1 := abs_le.mpr ⟨by linarith [hr.1], by linarith [hr.2]⟩
    exact hmvt.trans ((mul_le_mul_of_nonneg_left hdist (by positivity)).trans (mul_one _).le)
  let st : ℝ → ℝ := fun s => stdStep (s - 1 / 2)
  have hst : ContDiff ℝ ∞ st := contDiff_stdStep.comp (by fun_prop)
  have hst1 : ∀ s, deriv st s = deriv stdStep (s - 1 / 2) := fun s =>
    deriv_comp_sub_const stdStep (1 / 2) s
  have hst2 : deriv (deriv st) r = deriv (deriv stdStep) (r - 1 / 2) := by
    rw [show deriv st = fun s => deriv stdStep (s - 1 / 2) from funext hst1]
    exact deriv_comp_sub_const (deriv stdStep) (1 / 2) r
  have hmid_d2 : deriv (deriv f0) r =
      deriv (deriv f1) r + stdStep (r - 1 / 2) * deriv (deriv df) r +
      2 * deriv stdStep (r - 1 / 2) * deriv df r +
      deriv (deriv stdStep) (r - 1 / 2) * df r := by
    have hmid_eq : f0 =ᶠ[𝓝 r] fun s => f1 s + st s * df s := by
      filter_upwards [heq] with s hs; rw [hs]; dsimp [st, df]; ring
    have h2e := hmid_eq.iteratedDeriv_eq 2
    rw [iteratedDeriv_succ, iteratedDeriv_one, iteratedDeriv_succ, iteratedDeriv_one] at h2e
    rw [h2e]
    have hd1_ev : deriv (fun s => f1 s + st s * df s) =ᶠ[𝓝 r]
        fun s => deriv f1 s + (deriv st s * df s + st s * deriv df s) := by
      filter_upwards [isOpen_Ioi.mem_nhds hrp] with s (hs : 0 < s)
      have hdfd := (hdf_c2.contDiffAt (isOpen_Ioi.mem_nhds hs)).differentiableAt (by simp)
      exact ((hf1_smooth.differentiable (by simp) s).hasDerivAt.add
        ((hst.differentiable (by simp) s).hasDerivAt.mul hdfd.hasDerivAt)).deriv
    rw [hd1_ev.deriv_eq]
    have hdfd := (hdf_c2.contDiffAt (isOpen_Ioi.mem_nhds hrp)).differentiableAt (by simp)
    have a1 := (hdf1_s.differentiable (by simp) r).hasDerivAt
    have a2 := ((contDiff_infty_iff_deriv.mp hst).2.differentiable (by simp) r).hasDerivAt.mul
      hdfd.hasDerivAt
    have a3 := (hst.differentiable (by simp) r).hasDerivAt.mul (hddf_diff r hr).hasDerivAt
    have hsum_d : HasDerivAt (fun s => deriv f1 s + (deriv st s * df s + st s * deriv df s)) _ r :=
      a1.add (a2.add a3)
    rw [hsum_d.deriv, hst1 r, hst2]; dsimp [st]; ring
  refine ⟨?_, ?_⟩
  · have ⟨b1, b2⟩ := hdd_diff r hr
    have bdf2 : |deriv (deriv df) r| ≤ 4 / N0 ^ 2 := by
      rw [hdddf_eq r hrp]; exact (abs_sub _ _).trans (by linarith)
    have ⟨es1, es2⟩ := hSb (r - 1 / 2)
    have es0 := stdStep_mem_Icc (r - 1 / 2)
    have t2 : |stdStep (r - 1 / 2) * deriv (deriv df) r| ≤ 4 / N0 ^ 2 := by
      rw [abs_mul, abs_of_nonneg es0.1]
      exact (mul_le_mul es0.2 bdf2 (abs_nonneg _) zero_le_one).trans (by linarith)
    have t3 : |2 * deriv stdStep (r - 1 / 2) * deriv df r| ≤ 8 * S / N0 ^ 2 := by
      rw [mul_assoc, abs_mul, abs_mul, show |(2 : ℝ)| = 2 by norm_num]
      have := mul_le_mul es1 (hddf_bd r hr) (abs_nonneg _) (by linarith)
      linarith [show 2 * (S * (4 / N0 ^ 2)) = 8 * S / N0 ^ 2 by ring]
    have t4 : |deriv (deriv stdStep) (r - 1 / 2) * df r| ≤ 4 * S / N0 ^ 2 := by
      rw [abs_mul]
      have := mul_le_mul es2 hdf_bd (abs_nonneg _) (by linarith)
      linarith [show S * (4 / N0 ^ 2) = 4 * S / N0 ^ 2 by ring]
    have hsum : |deriv (deriv f0) r| ≤ (6 + 12 * S) / N0 ^ 2 := by
      rw [hmid_d2]
      have p1 := abs_add_le (deriv (deriv f1) r + stdStep (r - 1 / 2) * deriv (deriv df) r +
        2 * deriv stdStep (r - 1 / 2) * deriv df r) (deriv (deriv stdStep) (r - 1 / 2) * df r)
      have p2 := abs_add_le (deriv (deriv f1) r + stdStep (r - 1 / 2) * deriv (deriv df) r)
        (2 * deriv stdStep (r - 1 / 2) * deriv df r)
      have p3 := abs_add_le (deriv (deriv f1) r) (stdStep (r - 1 / 2) * deriv (deriv df) r)
      have hring : 2 / N0 ^ 2 + 4 / N0 ^ 2 + 8 * S / N0 ^ 2 + 4 * S / N0 ^ 2 =
          (6 + 12 * S) / N0 ^ 2 := by ring
      linarith
    refine hsum.trans ?_
    rw [div_le_div_iff₀ (by positivity) (by norm_num), hN0_def]; nlinarith
  · have heqr : f0 r = (1 - stdStep (r - 1 / 2)) * f1 r + stdStep (r - 1 / 2) * f2 r :=
      heq.self_of_nhds
    rw [heqr, show (1 - stdStep (r - 1 / 2)) * f1 r + stdStep (r - 1 / 2) * f2 r =
      f1 r + stdStep (r - 1 / 2) * df r by dsimp [df]; ring]
    have herr : |stdStep (r - 1 / 2) * df r| ≤ 1 / 200 := by
      rw [abs_mul, abs_of_nonneg (stdStep_mem_Icc _).1]
      refine (mul_le_mul (stdStep_mem_Icc _).2 hdf_bd (abs_nonneg _) zero_le_one).trans ?_
      rw [one_mul, div_le_div_iff₀ (by positivity) (by norm_num), hN0_def]; nlinarith
    linarith [hf1_lo_fn r hr, (abs_le.mp herr).1]

/-- Curvature bound on the `[R1 - 1, R1]` logarithmic-cutoff transition to a cylinder. -/
private lemma logStep_curv_transition {N0 R1 r f0r : ℝ} {f2 : ℝ → ℝ}
    (hN0 : 30 ≤ N0) (hR1 : 10 ≤ R1) (hr : r ∈ Icc (R1 - 1) R1)
    (hdf2 : ContDiffOn ℝ ∞ (deriv f2) (Ioi 0))
    (hf2_d2 : ∀ s > 0, deriv (deriv f2) s = -(5 / 16) * f2 s / (N0 + s) ^ 2)
    (hdR1 : deriv f2 R1 = 0)
    (hf2_pos : ∀ s ∈ Icc (1 / 2 : ℝ) R1, 0 < f2 s)
    (hf2_R1 : 0 < f2 R1)
    (hf2_ratio : ∀ s ∈ Icc (R1 - 1) R1, f2 s ≤ f2 R1 ∧ f2 R1 ≤ (11 / 10) * f2 s)
    (hf0_lo : f2 (R1 - 1) ≤ f0r) :
    |(1 - logStep (r - (R1 - 1))) * deriv (deriv f2) r -
        deriv logStep (r - (R1 - 1)) * deriv f2 r| / f0r ≤
      (1 / 2 : ℝ) / (N0 + (R1 - 1)) ^ 2 := by
  have hNR1m : 0 < N0 + (R1 - 1) := by linarith
  set t : ℝ := r - (R1 - 1)
  have ht : t ∈ Icc (0 : ℝ) 1 := ⟨sub_nonneg.mpr hr.1, by dsimp [t]; linarith [hr.2]⟩
  set M2 : ℝ := (5 / 16) * f2 R1 / (N0 + (R1 - 1)) ^ 2
  have hM2_nn : 0 ≤ M2 := div_nonneg (by linarith) (sq_nonneg _)
  have hM : ∀ s ∈ Icc (R1 - 1) R1, |deriv (deriv f2) s| ≤ M2 := by
    intro s hs
    have hsp : (0 : ℝ) < s := by linarith [hs.1]
    have hns : (0 : ℝ) < N0 + s := by linarith [hs.1]
    rw [hf2_d2 s hsp, abs_div, abs_mul, abs_neg, abs_of_pos (by norm_num),
      abs_of_pos (hf2_pos s ⟨by linarith [hs.1], hs.2⟩), abs_of_pos (sq_pos_of_pos hns)]
    exact div_le_div₀ (by linarith)
      (mul_le_mul_of_nonneg_left (hf2_ratio s hs).1 (by norm_num))
      (sq_pos_of_pos hNR1m) (by nlinarith [hs.1])
  have hdf2_r : |deriv f2 r| ≤ (1 - t) * M2 := by
    have hmvt := Convex.norm_image_sub_le_of_norm_deriv_le (s := Icc (R1 - 1) R1)
      (fun u hu => (hdf2.contDiffAt
        (isOpen_Ioi.mem_nhds (show (0 : ℝ) < u by linarith [hu.1]))).differentiableAt (by simp))
      (fun u hu => by rw [Real.norm_eq_abs]; exact hM u hu)
      (convex_Icc _ _) ⟨by linarith, le_rfl⟩ hr
    rw [hdR1, sub_zero, Real.norm_eq_abs, Real.norm_eq_abs,
      show r - R1 = -(1 - t) by dsimp [t]; ring, abs_neg,
      abs_of_nonneg (sub_nonneg.mpr ht.2)] at hmvt
    simpa [mul_comm] using hmvt
  have hdls_nn : 0 ≤ deriv logStep t := by
    rw [(hasDerivAt_logStep t).deriv]
    exact div_nonneg (logWeight_nonneg t) (by linarith [four_le_integral_logWeight])
  have hls := logStep_mem_Icc t
  have hd2_le : |(1 - logStep t) * deriv (deriv f2) r - deriv logStep t * deriv f2 r| ≤
      (5 / 4) * M2 := by
    refine (abs_sub _ _).trans ?_
    have a1 : |(1 - logStep t) * deriv (deriv f2) r| ≤ M2 := by
      rw [abs_mul, abs_of_nonneg (sub_nonneg.mpr hls.2)]
      exact (mul_le_mul (by linarith [hls.1]) (hM r hr) (abs_nonneg _) zero_le_one).trans
        (one_mul M2).le
    have a2 : |deriv logStep t * deriv f2 r| ≤ (1 / 4) * M2 := by
      rw [abs_mul, abs_of_nonneg hdls_nn]
      calc deriv logStep t * |deriv f2 r|
          ≤ deriv logStep t * ((1 - t) * M2) := mul_le_mul_of_nonneg_left hdf2_r hdls_nn
        _ = ((1 - t) * deriv logStep t) * M2 := by ring
        _ ≤ (1 / 4) * M2 := mul_le_mul_of_nonneg_right (one_sub_mul_deriv_logStep_le t) hM2_nn
    linarith
  have hf2_lo : 0 < f2 (R1 - 1) := hf2_pos (R1 - 1) ⟨by linarith, by linarith⟩
  have hrat : f2 R1 / f2 (R1 - 1) ≤ 11 / 10 :=
    (div_le_iff₀ hf2_lo).mpr (hf2_ratio (R1 - 1) ⟨le_rfl, by linarith⟩).2
  calc |(1 - logStep t) * deriv (deriv f2) r - deriv logStep t * deriv f2 r| / f0r
      ≤ ((5 / 4) * M2) / f2 (R1 - 1) := div_le_div₀ (by positivity) hd2_le hf2_lo hf0_lo
    _ = (25 / 64) * (f2 R1 / f2 (R1 - 1)) / (N0 + (R1 - 1)) ^ 2 := by dsimp [M2]; ring
    _ ≤ (1 / 2) / (N0 + (R1 - 1)) ^ 2 :=
        div_le_div_of_nonneg_right (by linarith) (sq_nonneg _)

private lemma half_div_sq_le_nine_tenths {N0 R1 r kExp : ℝ}
    (hN0 : 30 ≤ N0) (hR1 : 10 ≤ R1) (hr_lo : R1 - 1 ≤ r) (hr_hi : r ≤ R1) (hrb : r ^ (kExp - 2) ≤ 6 / 5) :
    (1 / 2 : ℝ) / (N0 + (R1 - 1)) ^ 2 ≤ (9 / 10 : ℝ) / (1 + r ^ kExp) := by
  have hrp : 0 < r := by linarith
  have h1rk : 0 < 1 + r ^ kExp := add_pos_of_pos_of_nonneg zero_lt_one (Real.rpow_nonneg hrp.le _)
  rw [div_le_div_iff₀ (sq_pos_of_pos (by linarith)) h1rk]
  have hsp : r ^ kExp = r ^ 2 * r ^ (kExp - 2) := by
    rw [← Real.rpow_two, ← Real.rpow_add hrp]; congr 1; ring
  have hrk : r ^ kExp ≤ (6 / 5) * r ^ 2 := by rw [hsp]; nlinarith [sq_nonneg r]
  nlinarith [sq_nonneg r, sq_nonneg (r - (R1 - 1))]

/-- Collar ramp `zeta` and curvature perturbation stability. -/
private lemma exists_collar_zeta {kExp R0 b0 : ℝ} {f0 : ℝ → ℝ}
    (hkExp : 2 < kExp) (hR0 : 14 ≤ R0) (hb0 : 5 ≤ b0)
    (hf0_pos : ∀ r ∈ Ioc (0 : ℝ) (R0 + 1), 0 < f0 r)
    (hf0_const : ∀ r ≥ R0 - 4, f0 r = b0)
    (hf0_curv : ∀ r ∈ Ioc (0 : ℝ) R0, |deriv (deriv f0) r| / f0 r ≤ (9 / 10 : ℝ) / (1 + r ^ kExp)) :
    ∃ (δ_cap : ℝ) (zeta : ℝ → ℝ),
      0 < δ_cap ∧ δ_cap ≤ 1 / 1000 ∧ ContDiff ℝ ∞ zeta ∧
      (∀ r ≤ R0 - 3, zeta r = 0) ∧ (∀ r ≥ R0 - 1, zeta r = r - R0) ∧
      (∀ (κ : ℝ → ℝ), (∀ θ, |κ θ| ≤ δ_cap) →
        (∀ r ∈ Ioc (0 : ℝ) (R0 + 1), ∀ θ, 0 < f0 r - b0 * κ θ * zeta r) ∧
        (∀ r ∈ Ioc (0 : ℝ) R0, ∀ θ,
          |deriv (deriv (fun s => f0 s - b0 * κ θ * zeta s)) r| /
            (f0 r - b0 * κ θ * zeta r) ≤ 1 / (1 + r ^ kExp))) := by
  have hb0p : 0 < b0 := by linarith
  have hR0p : 0 < R0 := by linarith
  let zeta : ℝ → ℝ := fun r => stdStep ((r - (R0 - 3)) / 2) * (r - R0)
  have hzeta_smooth : ContDiff ℝ ∞ zeta :=
    (contDiff_stdStep.comp ((contDiff_id.sub contDiff_const).div_const 2)).mul
      (contDiff_id.sub contDiff_const)
  have hzeta_left : ∀ r ≤ R0 - 3, zeta r = 0 := fun r hr => by
    dsimp [zeta]; rw [stdStep_of_nonpos (by linarith), zero_mul]
  have hzeta_right : ∀ r ≥ R0 - 1, zeta r = r - R0 := fun r hr => by
    dsimp [zeta]; rw [stdStep_of_one_le (by linarith), one_mul]
  have hzeta_abs : ∀ r ≤ R0 + 1, |zeta r| ≤ 3 := fun r hr => by
    by_cases hl : r ≤ R0 - 3
    · rw [hzeta_left r hl, abs_zero]; norm_num
    · dsimp [zeta]; have hs := stdStep_mem_Icc ((r - (R0 - 3)) / 2)
      rw [abs_mul, abs_of_nonneg hs.1]
      have hrb : |r - R0| ≤ 3 := abs_le.mpr ⟨by linarith, by linarith⟩
      exact (mul_le_mul hs.2 hrb (abs_nonneg _) zero_le_one).trans (by norm_num)
  have hzeta_d2 : Continuous (deriv (deriv zeta)) :=
    (contDiff_infty_iff_deriv.mp (contDiff_infty_iff_deriv.mp hzeta_smooth).2).2.continuous
  obtain ⟨Mz, hMz⟩ := (isCompact_Icc (a := R0 - 3) (b := R0 + 1)).exists_bound_of_continuousOn
    hzeta_d2.continuousOn
  set Mz1 : ℝ := max Mz 1
  have hMz1p : 0 < Mz1 := lt_of_lt_of_le zero_lt_one (le_max_right _ _ )
  have h1Rk : 0 < 1 + R0 ^ kExp := add_pos_of_pos_of_nonneg zero_lt_one (Real.rpow_nonneg hR0p.le _)
  set δ_cap : ℝ := min (1 / 1000) (1 / (20 * Mz1 * (1 + R0 ^ kExp)))
  have hδ_pos : 0 < δ_cap := lt_min (by norm_num) (one_div_pos.mpr (by positivity))
  have hδ_le : δ_cap ≤ 1 / 1000 := min_le_left _ _
  refine ⟨δ_cap, zeta, hδ_pos, hδ_le, hzeta_smooth, hzeta_left, hzeta_right, fun κ hκ => ⟨?_, ?_⟩⟩
  · intro r hr θ
    by_cases hl : r ≤ R0 - 3
    · rw [hzeta_left r hl, mul_zero, sub_zero]; exact hf0_pos r hr
    · rw [hf0_const r (by linarith)]
      have hb : |κ θ * zeta r| ≤ 3 / 1000 := by
        rw [abs_mul]
        exact (mul_le_mul ((hκ θ).trans hδ_le) (hzeta_abs r hr.2) (abs_nonneg _) (by norm_num)).trans
          (by norm_num)
      linarith [mul_le_mul_of_nonneg_left (abs_le.mp hb).2 hb0p.le]
  · intro r hr θ
    have h1rk : 0 < 1 + r ^ kExp := add_pos_of_pos_of_nonneg zero_lt_one (Real.rpow_nonneg hr.1.le _)
    by_cases hl : r < R0 - 3
    · have heq : (fun s => f0 s - b0 * κ θ * zeta s) =ᶠ[𝓝 r] f0 := by
        filter_upwards [isOpen_Iio.mem_nhds hl] with s (hs : s < R0 - 3)
        rw [hzeta_left s hs.le, mul_zero, sub_zero]
      have h2e := heq.iteratedDeriv_eq 2
      rw [iteratedDeriv_succ, iteratedDeriv_one, iteratedDeriv_succ, iteratedDeriv_one] at h2e
      have heqr : f0 r - b0 * κ θ * zeta r = f0 r := heq.self_of_nhds
      rw [h2e, heqr]
      exact (hf0_curv r hr).trans (div_le_div_of_nonneg_right (by norm_num) h1rk.le)
    · have hr_lo : R0 - 3 ≤ r := le_of_not_gt hl
      have heq : (fun s => f0 s - b0 * κ θ * zeta s) =ᶠ[𝓝 r] fun s => b0 - b0 * κ θ * zeta s := by
        filter_upwards [isOpen_Ioi.mem_nhds (show R0 - 4 < r by linarith)] with s (hs : R0 - 4 < s)
        rw [hf0_const s (by linarith)]
      have h2e := heq.iteratedDeriv_eq 2
      rw [iteratedDeriv_succ, iteratedDeriv_one, iteratedDeriv_succ, iteratedDeriv_one] at h2e
      have hd2 : deriv (deriv (fun s => b0 - b0 * κ θ * zeta s)) r =
          -(b0 * κ θ) * deriv (deriv zeta) r := by
        have hd1 : deriv (fun s => b0 - b0 * κ θ * zeta s) =
            fun s => -(b0 * κ θ) * deriv zeta s := funext fun s => by
          have hd : HasDerivAt (fun u => b0 - b0 * κ θ * zeta u) (0 - b0 * κ θ * deriv zeta s) s :=
            (hasDerivAt_const s b0).sub
              (((hzeta_smooth.differentiable (by simp) s).hasDerivAt).const_mul (b0 * κ θ))
          rw [hd.deriv]; ring
        rw [hd1, deriv_const_mul_field]
      rw [h2e, hd2, hf0_const r (by linarith)]
      have hzb0 : |deriv (deriv zeta) r| ≤ Mz := by
        simpa [Real.norm_eq_abs] using hMz r ⟨hr_lo, by linarith [hr.2]⟩
      have hzb : |deriv (deriv zeta) r| ≤ Mz1 := hzb0.trans (le_max_left _ _)
      have hden_lo : (1 / 2) * b0 ≤ b0 - b0 * κ θ * zeta r := by
        have hb : |κ θ * zeta r| ≤ 3 / 1000 := by
          rw [abs_mul]
          exact (mul_le_mul ((hκ θ).trans hδ_le) (hzeta_abs r (by linarith [hr.2]))
            (abs_nonneg _) (by norm_num)).trans (by norm_num)
        linarith [mul_le_mul_of_nonneg_left (abs_le.mp hb).2 hb0p.le]
      have hnum_hi : |-(b0 * κ θ) * deriv (deriv zeta) r| ≤ b0 * δ_cap * Mz1 := by
        rw [abs_mul, abs_neg, abs_mul, abs_of_pos hb0p, mul_assoc, mul_assoc]
        exact mul_le_mul_of_nonneg_left (mul_le_mul (hκ θ) hzb (abs_nonneg _) hδ_pos.le) hb0p.le
      have hrk_mono : 1 + r ^ kExp ≤ 1 + R0 ^ kExp :=
        add_le_add_right (Real.rpow_le_rpow hr.1.le hr.2 (lt_trans zero_lt_two hkExp).le) 1
      calc |-(b0 * κ θ) * deriv (deriv zeta) r| / (b0 - b0 * κ θ * zeta r)
          ≤ (b0 * δ_cap * Mz1) / ((1 / 2) * b0) :=
            div_le_div₀ (by positivity) hnum_hi (by linarith) hden_lo
        _ = 2 * δ_cap * Mz1 := by have := hb0p.ne'; field_simp
        _ ≤ 1 / (1 + R0 ^ kExp) := by
            have hd : δ_cap ≤ 1 / (20 * Mz1 * (1 + R0 ^ kExp)) := min_le_right _ _
            have hm := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hd two_pos.le) hMz1p.le
            have hsimp : 2 * (1 / (20 * Mz1 * (1 + R0 ^ kExp))) * Mz1 =
                (1 / 10) / (1 + R0 ^ kExp) := by have := hMz1p.ne'; field_simp; ring
            rw [hsimp] at hm
            exact hm.trans (div_le_div_of_nonneg_right (by norm_num) h1Rk.le)
        _ ≤ 1 / (1 + r ^ kExp) := one_div_le_one_div_of_le h1rk hrk_mono

theorem exists_cap_profile :
    ∃ (kExp R0 b0 N0 δ_cap : ℝ) (f0 zeta : ℝ → ℝ),
      2 < kExp ∧ 14 ≤ R0 ∧ 5 ≤ b0 ∧ 30 ≤ N0 ∧ 0 < δ_cap ∧ δ_cap ≤ 1 / 1000 ∧
      ContDiff ℝ ∞ f0 ∧ ContDiff ℝ ∞ zeta ∧
      (∀ r ≤ (1 / 2 : ℝ), f0 r = N0 * Real.sin (r / N0)) ∧
      (∀ r ∈ Ioc (0 : ℝ) (R0 + 1), 0 < f0 r) ∧
      (∀ r ≥ R0 - 4, f0 r = b0) ∧
      (∀ r ≤ R0 - 3, zeta r = 0) ∧
      (∀ r ≥ R0 - 1, zeta r = r - R0) ∧
      (∀ (κ : ℝ → ℝ), (∀ θ, |κ θ| ≤ δ_cap) →
        (∀ r ∈ Ioc (0 : ℝ) (R0 + 1), ∀ θ, 0 < f0 r - b0 * κ θ * zeta r) ∧
        (∀ r ∈ Ioc (0 : ℝ) R0, ∀ θ,
          |deriv (deriv (fun s => f0 s - b0 * κ θ * zeta s)) r| /
            (f0 r - b0 * κ θ * zeta r) ≤ 1 / (1 + r ^ kExp))) := by
  obtain ⟨S, hS1, hSb⟩ := stdStep_C2_bound
  set N0 : ℝ := 30 + 30 * S
  have hN0 : 30 ≤ N0 := by dsimp [N0]; linarith
  have hN0p : 0 < N0 := by linarith
  let f1 : ℝ → ℝ := fun r => N0 * Real.sin (r / N0)
  have hf1_smooth : ContDiff ℝ ∞ f1 := by dsimp [f1]; fun_prop
  have hf1_d1 : ∀ r, deriv f1 r = Real.cos (r / N0) := fun r => by
    have hd : HasDerivAt f1 (N0 * (Real.cos (r / N0) * (1 / N0))) r :=
      ((hasDerivAt_id r).div_const N0).sin.const_mul N0
    rw [hd.deriv]; field_simp
  have hf1_d2 : ∀ r, deriv (deriv f1) r = -(1 / N0) * Real.sin (r / N0) := fun r => by
    rw [show deriv f1 = fun s => Real.cos (s / N0) from funext hf1_d1]
    have hd : HasDerivAt (fun s : ℝ => Real.cos (s / N0)) (-Real.sin (r / N0) * (1 / N0)) r :=
      ((hasDerivAt_id r).div_const N0).cos
    rw [hd.deriv]; ring
  obtain ⟨f2, R1, hf2_smooth, hf2_1, hf2_d1_1, hf2_d2,
    hR1_ge, hdR1, hf2_pos, hf2_d1_nn, hf2_le2, hf2_R1_ge, hf2_ratio⟩ := euler_cauchy_profile N0 hN0
  set R0 : ℝ := R1 + 4
  have hR0_ge : 14 ≤ R0 := by dsimp [R0]; linarith
  have hlogR0 : 0 < Real.log (R0 + 1) := Real.log_pos (by linarith)
  set kExp : ℝ := 2 + 1 / (10 * (1 + Real.log (R0 + 1)))
  have hkExp : 2 < kExp := by dsimp [kExp]; linarith [show 0 < 1 / (10 * (1 + Real.log (R0 + 1))) by positivity]
  -- Smoothly extend f2 to ℝ (we only use f2 on (1/4, ∞))
  let f2_mid : ℝ → ℝ := fun r =>
    (1 - stdStep (r - 1 / 2)) * f1 r + stdStep (r - 1 / 2) * f2 r
  let f0 : ℝ → ℝ := fun r =>
    if r ≤ R1 - 1 then f2_mid r
    else f2 (R1 - 1) + ∫ s in (R1 - 1)..r, (1 - logStep (s - (R1 - 1))) * deriv f2 s
  have hf0_left : ∀ r < R1 - 1 / 2, r ≤ R1 - 1 → f0 r = f2_mid r := fun r _ hr => if_pos hr
  have hf2_mid_eq_f1 : ∀ r ≤ (1 / 2 : ℝ), f2_mid r = f1 r := fun r hr => by
    dsimp [f2_mid]; rw [stdStep_of_nonpos (by linarith)]; ring
  have hf2_mid_eq_f2 : ∀ r ≥ (3 / 2 : ℝ), f2_mid r = f2 r := fun r hr => by
    dsimp [f2_mid]; rw [stdStep_of_one_le (by linarith)]; ring
  -- f0 agrees with f2 on (3/2, R1 - 1) and even via the integral on (3/2, R1)!
  let f2_tail : ℝ → ℝ := fun r =>
    f2 (R1 - 1) + ∫ s in (R1 - 1)..r, (1 - logStep (s - (R1 - 1))) * deriv f2 s
  have hderiv_f2_smooth : ContDiffOn ℝ ∞ (deriv f2) (Ioi 0) :=
    hf2_smooth.deriv_of_isOpen isOpen_Ioi le_rfl
  have htail_cont : ContinuousOn (fun s => (1 - logStep (s - (R1 - 1))) * deriv f2 s) (Ioi 0) :=
    (continuousOn_const.sub (contDiff_logStep.continuous.comp
      (continuous_id.sub continuous_const)).continuousOn).mul hderiv_f2_smooth.continuousOn
  have hint_tail : ∀ a b, 0 < a → 0 < b →
      IntervalIntegrable (fun s => (1 - logStep (s - (R1 - 1))) * deriv f2 s)
        MeasureTheory.volume a b := by
    intro a b ha hb
    refine ContinuousOn.intervalIntegrable (htail_cont.mono fun s hs => ?_)
    change 0 < s
    rcases le_total a b with h | h
    · rw [uIcc_of_le h] at hs; linarith [hs.1]
    · rw [uIcc_of_ge h] at hs; linarith [hs.1]
  have htail_eq_f2 : ∀ r ∈ Ioo (3 / 2 : ℝ) (R1 - 1), f2_tail r = f2 r := by
    intro r hr
    dsimp [f2_tail]
    have hcongr : EqOn (fun s => (1 - logStep (s - (R1 - 1))) * deriv f2 s) (deriv f2)
        (uIcc (R1 - 1) r) := by
      intro s hs; rw [uIcc_of_ge hr.2.le] at hs; dsimp only
      have hsle : s - (R1 - 1) ≤ 0 := sub_nonpos.mpr hs.2
      rw [logStep_of_nonpos hsle, sub_zero, one_mul]
    rw [intervalIntegral.integral_congr hcongr]
    have hd : ∀ s ∈ uIcc (R1 - 1) r, HasDerivAt f2 (deriv f2 s) s := fun s hs => by
      rw [uIcc_of_ge hr.2.le] at hs
      have hsp : 0 < s := lt_of_lt_of_le (lt_trans (by norm_num) hr.1) hs.1
      exact (hf2_smooth.contDiffAt (isOpen_Ioi.mem_nhds hsp)).differentiableAt
        (by simp) |>.hasDerivAt
    have hi : IntervalIntegrable (deriv f2) MeasureTheory.volume (R1 - 1) r :=
      ContinuousOn.intervalIntegrable (hderiv_f2_smooth.continuousOn.mono fun s hs => by
        rw [uIcc_of_ge hr.2.le] at hs; change 0 < s
        exact lt_of_lt_of_le (lt_trans (by norm_num) hr.1) hs.1)
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hi]; ring
  have hf0_eq_tail : ∀ r > (3 / 2 : ℝ), f0 r = f2_tail r := by
    intro r hr
    dsimp [f0]
    split_ifs with h
    · rcases eq_or_lt_of_le h with rfl | hlt
      · simp [f2_tail, hf2_mid_eq_f2 (R1 - 1) (by linarith)]
      · rw [hf2_mid_eq_f2 r hr.le, htail_eq_f2 r ⟨hr, hlt⟩]
    · rfl
  have hf0_smooth : ContDiff ℝ ∞ f0 := by
    rw [contDiff_iff_contDiffAt]
    intro r
    by_cases h1 : r < 1 / 2
    · refine hf1_smooth.contDiffAt.congr_of_eventuallyEq ?_
      filter_upwards [isOpen_Iio.mem_nhds h1] with s (hs : s < 1 / 2)
      dsimp [f0]; rw [if_pos (by linarith), hf2_mid_eq_f1 s hs.le]
    · by_cases h2 : r < 2
      · have hmid : ContDiffAt ℝ ∞ f2_mid r := by
          have hs : ContDiffAt ℝ ∞ (fun x => stdStep (x - 1 / 2)) r :=
            contDiff_stdStep.contDiffAt.comp r (by fun_prop)
          have hf2r : ContDiffAt ℝ ∞ f2 r :=
            hf2_smooth.contDiffAt (isOpen_Ioi.mem_nhds
              (show (0 : ℝ) < r by linarith [le_of_not_gt h1]))
          exact ((contDiffAt_const.sub hs).mul hf1_smooth.contDiffAt).add (hs.mul hf2r)
        refine hmid.congr_of_eventuallyEq ?_
        filter_upwards [isOpen_Iio.mem_nhds h2] with s (hs : s < 2)
        dsimp [f0]; exact if_pos (by linarith)
      · have hr2 : 2 ≤ r := le_of_not_gt h2
        have htail_d : ∀ x > (3 / 2 : ℝ), HasDerivAt f2_tail
            ((1 - logStep (x - (R1 - 1))) * deriv f2 x) x := fun x hx => by
          have hxp : (0 : ℝ) < x := by linarith
          have hca : ContinuousAt (fun s => (1 - logStep (s - (R1 - 1))) * deriv f2 s) x :=
            htail_cont.continuousAt (isOpen_Ioi.mem_nhds hxp)
          have hmeas := htail_cont.stronglyMeasurableAtFilter
            (μ := MeasureTheory.volume) isOpen_Ioi x hxp
          simpa [f2_tail] using (intervalIntegral.integral_hasDerivAt_right
            (hint_tail (R1 - 1) x (by linarith) hxp) hmeas hca).const_add (f2 (R1 - 1))
        have htail_on : ContDiffOn ℝ ∞ f2_tail (Ioi (3 / 2 : ℝ)) := by
          rw [contDiffOn_infty_iff_deriv_of_isOpen isOpen_Ioi]
          refine ⟨fun x (hx : 3 / 2 < x) => (htail_d x hx).differentiableAt.differentiableWithinAt, ?_⟩
          have hdeq : EqOn (deriv f2_tail) (fun s => (1 - logStep (s - (R1 - 1))) * deriv f2 s)
              (Ioi (3 / 2 : ℝ)) := fun x hx => (htail_d x hx).deriv
          refine ContDiffOn.congr ?_ hdeq
          exact (contDiffOn_const.sub (contDiff_logStep.comp (by fun_prop)).contDiffOn).mul
            (hderiv_f2_smooth.mono fun x (hx : 3 / 2 < x) => by change 0 < x; linarith)
        have hr32 : (3 / 2 : ℝ) < r := by linarith
        refine (htail_on.contDiffAt (isOpen_Ioi.mem_nhds hr32)).congr_of_eventuallyEq ?_
        filter_upwards [isOpen_Ioi.mem_nhds hr32] with s hs
        exact hf0_eq_tail s hs
  set b0 : ℝ := f2_tail R1
  have hf0_const : ∀ r ≥ R1, f0 r = b0 := by
    intro r hr
    rw [hf0_eq_tail r (by linarith)]
    dsimp [b0, f2_tail]
    have hsplit := (intervalIntegral.integral_add_adjacent_intervals
      (hint_tail (R1 - 1) R1 (by linarith) (by linarith))
      (hint_tail R1 r (by linarith) (by linarith))).symm
    have hz : ∫ s in R1..r, (1 - logStep (s - (R1 - 1))) * deriv f2 s = 0 := by
      have hzero : EqOn (fun s => (1 - logStep (s - (R1 - 1))) * deriv f2 s) (fun _ => 0)
          (uIcc R1 r) := by
        intro s hs; rw [uIcc_of_le hr] at hs; dsimp only
        have hsge : 1 ≤ s - (R1 - 1) := by linarith [hs.1]
        rw [logStep_of_one_le hsge, sub_self, zero_mul]
      rw [intervalIntegral.integral_congr hzero]; simp
    rw [hsplit, hz, add_zero]
  -- Bounds on b0 and positivity of f0
  have htail_bounds : ∀ r ∈ Icc (R1 - 1) R1, f2 (R1 - 1) ≤ f2_tail r ∧ f2_tail r ≤ f2 R1 := by
    intro r hr
    have hlo : 0 ≤ ∫ s in (R1 - 1)..r, (1 - logStep (s - (R1 - 1))) * deriv f2 s :=
      intervalIntegral.integral_nonneg hr.1 fun s (hs : s ∈ Icc (R1 - 1) r) =>
        mul_nonneg (by linarith [(logStep_mem_Icc (s - (R1 - 1))).2])
          (hf2_d1_nn s ⟨by linarith [hs.1], hs.2.trans hr.2⟩)
    have hi2 : IntervalIntegrable (deriv f2) MeasureTheory.volume (R1 - 1) r :=
      ContinuousOn.intervalIntegrable (hderiv_f2_smooth.continuousOn.mono fun s hs => by
        rw [uIcc_of_le hr.1] at hs; change 0 < s; linarith [hs.1])
    have hhi : (∫ s in (R1 - 1)..r, (1 - logStep (s - (R1 - 1))) * deriv f2 s) ≤
        f2 r - f2 (R1 - 1) := by
      have hm := intervalIntegral.integral_mono_on hr.1
        (hint_tail (R1 - 1) r (by linarith) (by linarith [hr.1])) hi2
        fun s (hs : s ∈ Icc (R1 - 1) r) => by
          have hds := hf2_d1_nn s ⟨by linarith [hs.1], hs.2.trans hr.2⟩
          have hls := (logStep_mem_Icc (s - (R1 - 1))).1
          nlinarith
      have hftc : ∫ s in (R1 - 1)..r, deriv f2 s = f2 r - f2 (R1 - 1) :=
        intervalIntegral.integral_eq_sub_of_hasDerivAt
          (fun s hs => by
            rw [uIcc_of_le hr.1] at hs
            exact (hf2_smooth.contDiffAt (isOpen_Ioi.mem_nhds
              (show (0 : ℝ) < s by linarith [hs.1]))).differentiableAt (by simp) |>.hasDerivAt) hi2
      linarith
    have hfr_le := (hf2_ratio r hr).1
    dsimp [f2_tail]; exact ⟨by linarith, by linarith⟩
  have hb0_ge : 5 ≤ b0 := by
    have h1 := (htail_bounds R1 ⟨by linarith, le_rfl⟩).1
    have h2 := (hf2_ratio (R1 - 1) ⟨le_rfl, by linarith⟩).2
    dsimp [b0] at *; linarith
  have hf1_pos : ∀ r ∈ Ioc (0 : ℝ) (3 / 2 : ℝ), 0 < f1 r := fun r hr =>
    mul_pos hN0p (Real.sin_pos_of_pos_of_lt_pi (div_pos hr.1 hN0p)
      (by have : r / N0 ≤ 1 := div_le_one_of_le₀ (by linarith [hr.2]) hN0p.le
          linarith [Real.pi_gt_three]))
  have hf0_pos : ∀ r ∈ Ioc (0 : ℝ) (R0 + 1), 0 < f0 r := by
    intro r hr
    by_cases h1 : r ≤ 1 / 2
    · dsimp [f0]; rw [if_pos (by linarith), hf2_mid_eq_f1 r h1]
      exact hf1_pos r ⟨hr.1, by linarith⟩
    · by_cases h2 : r ≤ 3 / 2
      · dsimp [f0]; rw [if_pos (by linarith)]; dsimp [f2_mid]
        have hs := stdStep_mem_Icc (r - 1 / 2)
        have p1 := hf1_pos r ⟨hr.1, h2⟩
        have p2 := hf2_pos r ⟨by linarith, by linarith⟩
        rcases eq_or_lt_of_le hs.1 with he | hgt
        · rw [← he]; linarith
        · nlinarith [mul_nonneg (show 0 ≤ 1 - stdStep (r - 1 / 2) by linarith [hs.2]) p1.le,
            mul_pos hgt p2]
      · by_cases h3 : r < R1 - 1
        · dsimp [f0]; rw [if_pos h3.le, hf2_mid_eq_f2 r (by linarith)]
          exact hf2_pos r ⟨by linarith, by linarith⟩
        · by_cases h4 : r ≤ R1
          · rw [hf0_eq_tail r (by linarith)]
            linarith [(htail_bounds r ⟨by linarith, h4⟩).1,
              hf2_pos (R1 - 1) ⟨by linarith, by linarith⟩]
          · rw [hf0_const r (by linarith)]; linarith
  -- Curvature upper bound |f0''(r)| / f0(r) ≤ (4/5) / (1 + r ^ kExp) on (0, R0]!
  have hrpow_key : ∀ r ∈ Icc (1 : ℝ) R0, r ^ (kExp - 2) ≤ 6 / 5 := by
    intro r hr
    rw [Real.rpow_def_of_pos (by linarith [hr.1])]
    have hle : Real.log r * (kExp - 2) ≤ 1 / 10 := by
      have hlr : Real.log r ≤ Real.log (R0 + 1) :=
        Real.log_le_log (by linarith [hr.1]) (by linarith [hr.2])
      have hnn : 0 ≤ Real.log r := Real.log_nonneg hr.1
      dsimp [kExp]
      rw [add_sub_cancel_left, mul_one_div, div_le_div_iff₀ (by positivity) (by norm_num)]
      linarith
    refine (Real.exp_le_exp.mpr hle).trans ?_
    have : Real.exp (1 / 10 : ℝ) ≤ 1 / (1 - 1 / 10) := by
      have h1 : 1 - 1 / 10 ≤ Real.exp (-(1 / 10 : ℝ)) := by
        linarith [Real.add_one_le_exp (-(1 / 10 : ℝ))]
      rw [le_div_iff₀ (by norm_num)]
      have := mul_le_mul_of_nonneg_left h1 (Real.exp_pos (1 / 10)).le
      rwa [← Real.exp_add, add_neg_cancel, Real.exp_zero] at this
    linarith
  have hf0_curv : ∀ r ∈ Ioc (0 : ℝ) R0,
      |deriv (deriv f0) r| / f0 r ≤ (9 / 10 : ℝ) / (1 + r ^ kExp) := by
    clear htail_eq_f2 hb0_ge hlogR0
    intro r hr
    have hR0_def : R0 = R1 + 4 := rfl
    have hr_pos : 0 < r := hr.1
    have hr_leR0 : r ≤ R0 := hr.2
    by_cases h1 : r < 1 / 2
    · have heq : f0 =ᶠ[𝓝 r] f1 := by
        filter_upwards [isOpen_Iio.mem_nhds h1] with s (hs : s < 1 / 2)
        dsimp [f0]; rw [if_pos (by linarith), hf2_mid_eq_f1 s hs.le]
      have hd2 : deriv (deriv f0) r = -(1 / (N0 ^ 2)) * f1 r := by
        have h2 : iteratedDeriv 2 f0 r = iteratedDeriv 2 f1 r := heq.iteratedDeriv_eq 2
        rw [iteratedDeriv_succ, iteratedDeriv_one, iteratedDeriv_succ, iteratedDeriv_one] at h2
        rw [h2, hf1_d2 r]; dsimp [f1]; field_simp
      rw [heq.self_of_nhds, hd2, abs_mul, abs_of_pos (hf1_pos r ⟨hr.1, by linarith⟩),
        mul_div_cancel_right₀ _ (hf1_pos r ⟨hr.1, by linarith⟩).ne', abs_neg,
        abs_of_pos (by positivity)]
      have hrk : r ^ kExp ≤ 1 := Real.rpow_le_one hr.1.le (by linarith) (by linarith)
      calc 1 / N0 ^ 2 ≤ 1 / 900 := one_div_le_one_div_of_le (by norm_num) (by nlinarith)
        _ ≤ (9 / 10) / 2 := by norm_num
        _ ≤ (9 / 10) / (1 + r ^ kExp) :=
            div_le_div_of_nonneg_left (by norm_num) (by positivity) (by linarith)
    · by_cases h2 : r ≤ 3 / 2
      · have hr_lo : 1 / 2 ≤ r := le_of_not_gt h1
        have heq : f0 =ᶠ[𝓝 r] f2_mid := by
          filter_upwards [isOpen_Iio.mem_nhds (show r < 2 by linarith)] with s (hs : s < 2)
          dsimp [f0]; exact if_pos (by linarith)
        have hdd_diff : ∀ s ∈ Icc (1 / 2 : ℝ) (3 / 2 : ℝ),
            |deriv (deriv f1) s| ≤ 2 / N0 ^ 2 ∧ |deriv (deriv f2) s| ≤ 2 / N0 ^ 2 := by
          intro s hs
          have hsp : 0 < s := by linarith [hs.1]
          have b1 : |deriv (deriv f1) s| ≤ 2 / N0 ^ 2 := by
            have hsin_p : 0 < Real.sin (s / N0) :=
              Real.sin_pos_of_pos_of_lt_pi (div_pos hsp hN0p)
                (by have : s / N0 ≤ 1 := div_le_one_of_le₀ (by linarith [hs.2]) hN0p.le
                    linarith [Real.pi_gt_three])
            rw [hf1_d2 s, abs_mul, abs_neg, abs_of_pos (by positivity), abs_of_pos hsin_p]
            have hss : Real.sin (s / N0) ≤ 2 / N0 :=
              (Real.sin_lt (div_pos hsp hN0p)).le.trans
                (div_le_div_of_nonneg_right (by linarith [hs.2]) hN0p.le)
            exact (mul_le_mul_of_nonneg_left hss (by positivity)).trans (by ring_nf; rfl)
          have b2 : |deriv (deriv f2) s| ≤ 2 / N0 ^ 2 := by
            rw [hf2_d2 s hsp, abs_div, abs_mul, abs_neg,
              abs_of_pos (by norm_num), abs_of_pos (hf2_pos s ⟨hs.1, by linarith [hs.2]⟩),
              abs_of_pos (sq_pos_of_pos (by linarith))]
            have hfs : f2 s ≤ 2 := hf2_le2 s hs
            exact (div_le_div_of_nonneg_right (by linarith) (by positivity)).trans
              (div_le_div_of_nonneg_left (by norm_num) (by positivity) (by nlinarith))
          exact ⟨b1, b2⟩
        have hf1_lo_fn : ∀ s ∈ Icc (1 / 2 : ℝ) (3 / 2 : ℝ), 1 / 4 ≤ f1 s := by
          intro s hs
          dsimp [f1]
          have hpos : 0 < s / N0 := div_pos (by linarith [hs.1]) hN0p
          have hsg := Real.sin_gt_sub_cube hpos
          have h2le : (s / N0) ^ 2 ≤ 1 / 2 := by
            rw [div_pow, div_le_div_iff₀ (by positivity) two_pos]
            nlinarith [hs.1, hs.2]
          have hcube : (s / N0) ^ 3 ≤ (1 / 2) * (s / N0) := by nlinarith
          have hsr : (1 / 2) * (s / N0) ≤ Real.sin (s / N0) := by linarith
          have hmul := mul_le_mul_of_nonneg_left hsr hN0p.le
          have hsimp : N0 * ((1 / 2) * (s / N0)) = s / 2 := by field_simp
          linarith [hs.1]
        obtain ⟨hd2_small, hf0_lo⟩ := blend_curv_bound hS1 hSb rfl hf1_smooth hf2_smooth
          hf1_lo_fn hf2_1 hf2_d1_1 hdd_diff ⟨hr_lo, h2⟩ heq
        have hrk : 1 + r ^ kExp ≤ 5 := by
          by_cases hr1 : r ≤ 1
          · linarith [Real.rpow_le_one hr.1.le hr1 (show (0 : ℝ) ≤ kExp by linarith)]
          · have hsplit : r ^ kExp = r ^ (2 : ℝ) * r ^ (kExp - 2) := by
              rw [← Real.rpow_add hr.1]; ring_nf
            rw [hsplit, Real.rpow_two]
            have hrb := hrpow_key r ⟨by linarith, hr.2⟩
            nlinarith
        calc |deriv (deriv f0) r| / f0 r
            ≤ (1 / 50) / (1 / 5) :=
              div_le_div₀ (by norm_num) hd2_small (by norm_num) hf0_lo
          _ = 1 / 10 := by norm_num
          _ ≤ (9 / 10) / 5 := by norm_num
          _ ≤ (9 / 10) / (1 + r ^ kExp) :=
              div_le_div_of_nonneg_left (by norm_num) (by positivity) hrk
      · -- Region r ∈ (3/2, R0]: f0 = f2_tail!
        have hr32 : 3 / 2 < r := lt_of_not_ge h2
        have htail_d2 : deriv (deriv f0) r =
            (1 - logStep (r - (R1 - 1))) * deriv (deriv f2) r -
              deriv logStep (r - (R1 - 1)) * deriv f2 r := by
          have heq : f0 =ᶠ[𝓝 r] f2_tail := by
            filter_upwards [isOpen_Ioi.mem_nhds hr32] with s hs; exact hf0_eq_tail s hs
          have hdeq : deriv f0 =ᶠ[𝓝 r] fun s => (1 - logStep (s - (R1 - 1))) * deriv f2 s := by
            filter_upwards [eventually_eventually_nhds.mpr heq, isOpen_Ioi.mem_nhds hr32]
              with s (hs : f0 =ᶠ[𝓝 s] f2_tail) (hs32 : 3 / 2 < s)
            rw [hs.deriv_eq]
            have hsp : (0 : ℝ) < s := by linarith
            have hca := htail_cont.continuousAt (isOpen_Ioi.mem_nhds hsp)
            have hmeas := htail_cont.stronglyMeasurableAtFilter
              (μ := MeasureTheory.volume) isOpen_Ioi s hsp
            simpa [f2_tail] using ((intervalIntegral.integral_hasDerivAt_right
              (hint_tail (R1 - 1) s (by linarith) hsp) hmeas hca).const_add (f2 (R1 - 1))).deriv
          rw [hdeq.deriv_eq]
          have dls : HasDerivAt (fun s => logStep (s - (R1 - 1)))
              (deriv logStep (r - (R1 - 1)) * 1) r :=
            HasDerivAt.comp (h₂ := logStep) (h := fun s => s - (R1 - 1)) r
              ((contDiff_logStep.differentiable (by simp) (r - (R1 - 1))).hasDerivAt)
              ((hasDerivAt_id r).sub_const (R1 - 1))
          have d1 : HasDerivAt (fun s => 1 - logStep (s - (R1 - 1)))
              (0 - deriv logStep (r - (R1 - 1)) * 1) r :=
            (hasDerivAt_const r (1 : ℝ)).sub dls
          have d2 := ((hderiv_f2_smooth.contDiffAt
            (isOpen_Ioi.mem_nhds hr.1)).differentiableAt (by simp)).hasDerivAt
          have dp : HasDerivAt (fun s => (1 - logStep (s - (R1 - 1))) * deriv f2 s) _ r := d1.mul d2
          rw [dp.deriv]; ring
        have hcommon : ∀ s ∈ Icc (3 / 2 : ℝ) R1,
            (5 / 16 : ℝ) / (N0 + s) ^ 2 ≤ (2 / 5 : ℝ) / (1 + s ^ kExp) := by
          intro s hs
          have hsp_pos : (0 : ℝ) < s := by linarith [hs.1]
          have h1sk : (0 : ℝ) < 1 + s ^ kExp := by positivity
          rw [div_le_div_iff₀ (sq_pos_of_pos (by linarith)) h1sk]
          have hsp : s ^ kExp = s ^ 2 * s ^ (kExp - 2) := by
            rw [← Real.rpow_two, ← Real.rpow_add hsp_pos]; ring_nf
          have hrb := hrpow_key s ⟨by linarith [hs.1], by linarith [hs.2]⟩
          have hs2 : s ^ kExp ≤ (6 / 5) * s ^ 2 := by rw [hsp]; nlinarith [sq_nonneg s]
          nlinarith [sq_nonneg s, hN0]
        by_cases h3 : r ≤ R1 - 1
        · rw [htail_d2, logStep_of_nonpos (by linarith)]
          have hdls : deriv logStep (r - (R1 - 1)) = 0 := by
            rw [(hasDerivAt_logStep _).deriv, logWeight_eq_zero_left (by linarith), zero_div]
          have hf0r : f0 r = f2 r := by
            dsimp [f0]; rw [if_pos h3, hf2_mid_eq_f2 r hr32.le]
          have hfp := hf2_pos r ⟨by linarith, by linarith⟩
          have hcanc : (5 / 16 : ℝ) * f2 r / (N0 + r) ^ 2 / f2 r = (5 / 16) / (N0 + r) ^ 2 := by
            have := hfp.ne'; field_simp
          have h1rk : (0 : ℝ) < 1 + r ^ kExp := by positivity
          rw [hdls, hf0r, hf2_d2 r hr.1, sub_zero, one_mul, zero_mul, sub_zero,
            abs_div, abs_mul, abs_neg, abs_of_pos (by norm_num), abs_of_pos hfp,
            abs_of_pos (sq_pos_of_pos (by linarith)), hcanc]
          exact (hcommon r ⟨hr32.le, by linarith⟩).trans
            (div_le_div_of_nonneg_right (by norm_num) h1rk.le)
        · by_cases h4 : r ≤ R1
          · have hr_lo : R1 - 1 ≤ r := (lt_of_not_ge h3).le
            rw [htail_d2]
            have hf0r_lo : f2 (R1 - 1) ≤ f0 r := by
              rw [hf0_eq_tail r hr32]; exact (htail_bounds r ⟨hr_lo, h4⟩).1
            have hstep1 := logStep_curv_transition hN0 hR1_ge ⟨hr_lo, h4⟩ hderiv_f2_smooth
              hf2_d2 hdR1 hf2_pos (by linarith [hf2_R1_ge]) hf2_ratio hf0r_lo
            refine hstep1.trans ?_
            exact half_div_sq_le_nine_tenths hN0 hR1_ge hr_lo h4 (hrpow_key r ⟨by linarith, hr.2⟩)
          · -- r > R1: f0 is constant b0, deriv2 = 0!
            have hd0 : deriv (deriv f0) r = 0 := by
              have heq : f0 =ᶠ[𝓝 r] fun _ => b0 := by
                filter_upwards [isOpen_Ioi.mem_nhds (lt_of_not_ge h4)] with s hs
                exact hf0_const s hs.le
              have h2e : iteratedDeriv 2 f0 r = iteratedDeriv 2 (fun _ : ℝ => b0) r :=
                heq.iteratedDeriv_eq 2
              rw [iteratedDeriv_succ, iteratedDeriv_one, iteratedDeriv_succ, iteratedDeriv_one] at h2e
              rw [h2e]; simp
            rw [hd0, abs_zero, zero_div]; positivity
  -- Collar ramp zeta(r) = stdStep((r - (R0 - 3)) / 2) * (r - R0)
  obtain ⟨δ_cap, zeta, hδ_pos, hδ_le, hzeta_smooth, hzeta_left, hzeta_right, hκ_all⟩ :=
    exists_collar_zeta hkExp hR0_ge hb0_ge hf0_pos
      (fun r hr => hf0_const r (by dsimp [R0] at hr; linarith)) hf0_curv
  exact ⟨kExp, R0, b0, N0, δ_cap, f0, zeta, hkExp, hR0_ge, hb0_ge, hN0, hδ_pos, hδ_le,
    hf0_smooth, hzeta_smooth,
    fun r hr => by dsimp [f0]; rw [if_pos (by linarith), hf2_mid_eq_f1 r hr],
    hf0_pos, fun r hr => hf0_const r (by dsimp [R0] at hr; linarith),
    hzeta_left, hzeta_right, hκ_all⟩

noncomputable def periodize (P : ℝ) (Φ : ℝ → ℝ) (X : ℝ) : ℝ :=
  Φ (X - P * (⌊(X + 1) / P⌋ : ℝ))

lemma periodize_add_period {P : ℝ} (hP : 0 < P) (Φ : ℝ → ℝ) (X : ℝ) :
    periodize P Φ (X + P) = periodize P Φ X := by
  unfold periodize
  have h1 : (X + P + 1) / P = (X + 1) / P + 1 := by field_simp; ring
  rw [h1, Int.floor_add_one, Int.cast_add, Int.cast_one]
  congr 1; ring

lemma periodize_add_int_mul {P : ℝ} (hP : 0 < P) (Φ : ℝ → ℝ) (X : ℝ) (k : ℤ) :
    periodize P Φ (X + (k : ℝ) * P) = periodize P Φ X := by
  unfold periodize
  have h1 : (X + (k : ℝ) * P + 1) / P = (X + 1) / P + (k : ℝ) := by field_simp; ring
  rw [h1, Int.floor_add_intCast, Int.cast_add]
  congr 1; ring

lemma periodize_eq_self {P : ℝ} (hP : 4 ≤ P) (Φ : ℝ → ℝ) {X : ℝ}
    (hX : X ∈ Ico (-1 : ℝ) (P - 1)) : periodize P Φ X = Φ X := by
  unfold periodize
  have hfl : ⌊(X + 1) / P⌋ = 0 :=
    Int.floor_eq_iff.mpr ⟨by simp; exact div_nonneg (by linarith [hX.1]) (by linarith),
      by simp; rw [div_lt_one (by linarith)]; linarith [hX.2]⟩
  simp [hfl]

lemma periodize_nonpos (P : ℝ) {Φ : ℝ → ℝ} (hΦ : ∀ X, Φ X ≤ 0) (X : ℝ) :
    periodize P Φ X ≤ 0 := hΦ _

lemma periodize_contDiff {P : ℝ} (hP : 4 ≤ P) {Φ : ℝ → ℝ} (hΦ : ContDiff ℝ ∞ Φ)
    (hsupp : ∀ X, X ∉ Ioo (0 : ℝ) (1 / 4 : ℝ) → Φ X = 0) :
    ContDiff ℝ ∞ (periodize P Φ) := by
  have hPp : 0 < P := by linarith
  rw [contDiff_iff_contDiffAt]
  intro X
  set k : ℤ := ⌊(X + 1) / P⌋
  set Y : ℝ := X - (k : ℝ) * P
  have hY_lo : -1 ≤ Y := by
    have := Int.floor_le ((X + 1) / P)
    rw [le_div_iff₀ hPp] at this; dsimp [Y, k]; linarith
  have hY_hi : Y < P - 1 := by
    have := Int.lt_floor_add_one ((X + 1) / P)
    rw [div_lt_iff₀ hPp] at this; dsimp [Y, k]; linarith
  by_cases hmid : -1 / 2 < Y ∧ Y < P - 3 / 2
  · have hfn : ContDiffAt ℝ ∞ (fun Z => Φ (Z - (k : ℝ) * P)) X :=
      hΦ.contDiffAt.comp X (by fun_prop)
    refine hfn.congr_of_eventuallyEq ?_
    filter_upwards [Metric.ball_mem_nhds X (show (0 : ℝ) < 1 / 4 by norm_num)] with Z hZ
    rw [Metric.mem_ball, Real.dist_eq] at hZ
    have hZeq : Z = (Z - (k : ℝ) * P) + (k : ℝ) * P := by ring
    conv_lhs => rw [hZeq]
    rw [periodize_add_int_mul hPp]
    have habs := abs_lt.mp hZ
    exact periodize_eq_self hP Φ ⟨by dsimp [Y] at hmid; linarith, by dsimp [Y] at hmid; linarith⟩
  · -- Y is near -1 or P - 1, so periodize P Φ vanishes on ball(X, 1/4)!
    refine contDiffAt_const (c := (0 : ℝ)) |>.congr_of_eventuallyEq ?_
    filter_upwards [Metric.ball_mem_nhds X (show (0 : ℝ) < 1 / 4 by norm_num)] with Z hZ
    rw [Metric.mem_ball, Real.dist_eq] at hZ
    have habs := abs_lt.mp hZ
    unfold periodize
    apply hsupp
    set m : ℤ := ⌊(Z + 1) / P⌋
    set W : ℝ := Z - P * (m : ℝ)
    have hW_lo : -1 ≤ W := by
      have := Int.floor_le ((Z + 1) / P); rw [le_div_iff₀ hPp] at this; dsimp [W, m]; linarith
    have hW_hi : W < P - 1 := by
      have := Int.lt_floor_add_one ((Z + 1) / P); rw [div_lt_iff₀ hPp] at this; dsimp [W, m]; linarith
    -- W - Y = (Z - X) + (k - m) * P, with |Z - X| < 1/4 and Y ∈ [-1, -1/2] ∪ [P - 3/2, P - 1)
    intro hWin
    have hdiff : (m - k : ℤ) * P = (Z - X) - (W - Y) := by
      push_cast; dsimp [W, Y]; ring
    by_cases hmk : m = k
    · have : W - Y = Z - X := by
        dsimp [W, Y]; rw [hmk]; ring
      rw [not_and_or] at hmid
      rcases hmid with h1 | h2 <;> linarith [hWin.1, hWin.2]
    · by_cases hlt : m < k
      · have h1 : (1 : ℝ) ≤ (k - m : ℤ) := by exact_mod_cast (by omega : (1 : ℤ) ≤ k - m)
        have hP_le : P ≤ (k - m : ℤ) * P := by nlinarith
        have heq : ((k - m : ℤ) : ℝ) * P = (W - Y) - (Z - X) := by push_cast; dsimp [W, Y]; ring
        -- W < 1/4, Y ≥ -1 => W - Y < 5/4, |Z - X| < 1/4 => (k - m)*P < 3/2 < 4 ≤ P!
        linarith [hWin.2]
      · have hgt : k < m := lt_of_le_of_ne (le_of_not_gt hlt) (Ne.symm hmk)
        have h1 : (1 : ℝ) ≤ (m - k : ℤ) := by exact_mod_cast (by omega : (1 : ℤ) ≤ m - k)
        have hP_le : P ≤ (m - k : ℤ) * P := by nlinarith
        -- m ≥ k + 1: if m ≥ k + 2 then (m-k)*P ≥ 2P, impossible since W - Y > -P; so m = k + 1
        -- then Y = W + P - (Z - X) > 0 + P - 1/4 = P - 1/4 > P - 1, contradiction!
        linarith [hWin.1]

lemma periodize_C2_bound {P : ℝ} (hP : 4 ≤ P) {Φ : ℝ → ℝ} (hΦ : ContDiff ℝ ∞ Φ)
    (hsupp : ∀ X, X ∉ Ioo (0 : ℝ) (1 / 4 : ℝ) → Φ X = 0) {δ : ℝ} (hδ : 0 ≤ δ)
    (hb : ∀ X, |Φ X| ≤ δ ∧ |deriv Φ X| ≤ δ ∧ |deriv (deriv Φ) X| ≤ δ) (X : ℝ) :
    |periodize P Φ X| ≤ δ ∧ |deriv (periodize P Φ) X| ≤ δ ∧
      |deriv (deriv (periodize P Φ)) X| ≤ δ := by
  have hPp : 0 < P := by linarith
  set k : ℤ := ⌊(X + 1) / P⌋
  set Y : ℝ := X - (k : ℝ) * P
  have hY_lo : -1 ≤ Y := by
    have := Int.floor_le ((X + 1) / P); rw [le_div_iff₀ hPp] at this; dsimp [Y, k]; linarith
  have hY_hi : Y < P - 1 := by
    have := Int.lt_floor_add_one ((X + 1) / P); rw [div_lt_iff₀ hPp] at this; dsimp [Y, k]; linarith
  by_cases hmid : -1 / 2 < Y ∧ Y < P - 3 / 2
  · have heq : periodize P Φ =ᶠ[𝓝 X] fun Z => Φ (Z - (k : ℝ) * P) := by
      filter_upwards [Metric.ball_mem_nhds X (show (0 : ℝ) < 1 / 4 by norm_num)] with Z hZ
      rw [Metric.mem_ball, Real.dist_eq] at hZ
      have habs := abs_lt.mp hZ
      conv_lhs => rw [show Z = (Z - (k : ℝ) * P) + (k : ℝ) * P by ring]
      rw [periodize_add_int_mul hPp]
      exact periodize_eq_self hP Φ ⟨by dsimp [Y] at hmid; linarith, by dsimp [Y] at hmid; linarith⟩
    have e0 : periodize P Φ X = Φ Y := heq.self_of_nhds
    have hd1 : ∀ Z, deriv (fun W => Φ (W - (k : ℝ) * P)) Z = deriv Φ (Z - (k : ℝ) * P) := fun Z =>
      (((hΦ.differentiable (by simp) _).hasDerivAt.comp Z
        ((hasDerivAt_id Z).sub_const _)).deriv).trans (mul_one _)
    have e1 : deriv (periodize P Φ) X = deriv Φ Y := by rw [heq.deriv_eq, hd1]
    have e2 : deriv (deriv (periodize P Φ)) X = deriv (deriv Φ) Y := by
      have h2 : iteratedDeriv 2 (periodize P Φ) X =
          iteratedDeriv 2 (fun Z => Φ (Z - (k : ℝ) * P)) X := heq.iteratedDeriv_eq 2
      rw [iteratedDeriv_succ, iteratedDeriv_one, iteratedDeriv_succ, iteratedDeriv_one] at h2
      rw [h2, show deriv (fun W => Φ (W - (k : ℝ) * P)) = fun W => deriv Φ (W - (k : ℝ) * P)
        from funext hd1]
      exact ((((contDiff_infty_iff_deriv.mp hΦ).2.differentiable (by simp) _).hasDerivAt.comp X
        ((hasDerivAt_id X).sub_const _)).deriv).trans (by dsimp [Y]; ring)
    rw [e0, e1, e2]; exact hb Y
  · have heq : periodize P Φ =ᶠ[𝓝 X] fun _ => 0 := by
      filter_upwards [Metric.ball_mem_nhds X (show (0 : ℝ) < 1 / 4 by norm_num)] with Z hZ
      rw [Metric.mem_ball, Real.dist_eq] at hZ
      have habs := abs_lt.mp hZ
      unfold periodize; apply hsupp
      set m : ℤ := ⌊(Z + 1) / P⌋
      set W : ℝ := Z - P * (m : ℝ)
      have hW_lo : -1 ≤ W := by
        have := Int.floor_le ((Z + 1) / P); rw [le_div_iff₀ hPp] at this; dsimp [W, m]; linarith
      have hW_hi : W < P - 1 := by
        have := Int.lt_floor_add_one ((Z + 1) / P); rw [div_lt_iff₀ hPp] at this; dsimp [W, m]; linarith
      intro hWin
      by_cases hmk : m = k
      · have : W - Y = Z - X := by dsimp [W, Y]; rw [hmk]; ring
        rw [not_and_or] at hmid
        rcases hmid with h1 | h2 <;> linarith [hWin.1, hWin.2]
      · by_cases hlt : m < k
        · have h1 : (1 : ℝ) ≤ (k - m : ℤ) := by exact_mod_cast (by omega : (1 : ℤ) ≤ k - m)
          have heq2 : ((k - m : ℤ) : ℝ) * P = (W - Y) - (Z - X) := by push_cast; dsimp [W, Y]; ring
          nlinarith [hWin.2]
        · have h1 : (1 : ℝ) ≤ (m - k : ℤ) := by
            have : k < m := lt_of_le_of_ne (le_of_not_gt hlt) (Ne.symm hmk)
            exact_mod_cast (by omega : (1 : ℤ) ≤ m - k)
          have heq2 : ((m - k : ℤ) : ℝ) * P = (Z - X) - (W - Y) := by push_cast; dsimp [W, Y]; ring
          nlinarith [hWin.1]
    have e0 : periodize P Φ X = 0 := heq.self_of_nhds
    have e1 : deriv (periodize P Φ) X = 0 := by rw [heq.deriv_eq]; simp
    have e2 : deriv (deriv (periodize P Φ)) X = 0 := by
      have h2 := heq.iteratedDeriv_eq 2
      rw [iteratedDeriv_succ, iteratedDeriv_one, iteratedDeriv_succ, iteratedDeriv_one] at h2
      rw [h2]; simp
    rw [e0, e1, e2, abs_zero]; exact ⟨hδ, hδ, hδ⟩

/-! Global smooth inverse of a strictly increasing `C^∞` function `σ : ℝ → ℝ` with `σ' ≥ 1`. -/

lemma exists_smooth_inv (σ : ℝ → ℝ) (hσ : ContDiff ℝ ∞ σ) (hd : ∀ x, 1 ≤ deriv σ x) :
    ∃ τ : ℝ → ℝ, ContDiff ℝ ∞ τ ∧
      (∀ x, τ (σ x) = x) ∧ (∀ s, σ (τ s) = s) ∧
      (∀ s, HasDerivAt τ (1 / deriv σ (τ s)) s) := by
  have hdiff : Differentiable ℝ σ := hσ.differentiable (by simp)
  have hmono : StrictMono σ := strictMono_of_deriv_pos fun x => lt_of_lt_of_le zero_lt_one (hd x)
  have hsurj : Function.Surjective σ := by
    intro s
    have hge : ∀ x ≥ (0 : ℝ), σ 0 + x ≤ σ x := fun x hx => by
      by_cases hx0 : x = 0
      · subst hx0; linarith
      · obtain ⟨c, _, hmv⟩ := exists_hasDerivAt_eq_slope σ (deriv σ)
          (lt_of_le_of_ne hx (Ne.symm hx0)) hdiff.continuous.continuousOn
          (fun u _ => (hdiff u).hasDerivAt)
        have hdc := hd c
        rw [sub_zero, eq_div_iff (show x ≠ 0 from hx0)] at hmv
        nlinarith
    have hle : ∀ x ≤ (0 : ℝ), σ x ≤ σ 0 + x := fun x hx => by
      by_cases hx0 : x = 0
      · subst hx0; linarith
      · have hlt : x < 0 := lt_of_le_of_ne hx hx0
        obtain ⟨c, _, hmv⟩ := exists_hasDerivAt_eq_slope σ (deriv σ)
          hlt hdiff.continuous.continuousOn (fun u _ => (hdiff u).hasDerivAt)
        have hdc := hd c
        rw [zero_sub, eq_div_iff (neg_ne_zero.mpr hlt.ne)] at hmv
        nlinarith
    set a : ℝ := min 0 (s - σ 0 - 1)
    set b : ℝ := max 0 (s - σ 0 + 1)
    have ha : σ a ≤ s := (hle a (min_le_left _ _)).trans (by linarith [min_le_right 0 (s - σ 0 - 1)])
    have hb : s ≤ σ b := (by linarith [le_max_right 0 (s - σ 0 + 1)] : s ≤ σ 0 + b).trans
      (hge b (le_max_left _ _))
    have hab : a ≤ b := (min_le_left _ _).trans (le_max_left _ _)
    obtain ⟨x, _, hx⟩ := intermediate_value_Icc hab hdiff.continuous.continuousOn ⟨ha, hb⟩
    exact ⟨x, hx⟩
  let e : ℝ ≃o ℝ := hmono.orderIsoOfSurjective σ hsurj
  refine ⟨e.symm, ?_, e.left_inv, e.right_inv, ?_⟩
  · rw [contDiff_iff_contDiffAt]
    intro s
    set x := e.symm s
    have hd_pos : 0 < deriv σ x := lt_of_lt_of_le zero_lt_one (hd x)
    let eL : ℝ ≃L[ℝ] ℝ :=
      ContinuousLinearEquiv.unitsEquivAut ℝ (Units.mk0 (deriv σ x) hd_pos.ne')
    have hfd : HasFDerivAt σ eL.toContinuousLinearMap x :=
      ((hdiff x).hasDerivAt.hasFDerivAt).congr_fderiv
        (ContinuousLinearMap.ext fun v => by
          simp [eL, ContinuousLinearEquiv.unitsEquivAut_apply])
    have hne0 : (∞ : WithTop ℕ∞) ≠ 0 := by simp
    have hinv_cd : ContDiffAt ℝ ∞ (hσ.contDiffAt.localInverse hfd hne0) (σ x) :=
      hσ.contDiffAt.to_localInverse hfd hne0
    have hsx : σ x = s := e.right_inv s
    rw [hsx] at hinv_cd
    refine hinv_cd.congr_of_eventuallyEq ?_
    have hstr := hσ.contDiffAt.hasStrictFDerivAt' hfd hne0
    have htgt : s ∈ (hstr.toOpenPartialHomeomorph σ).target := by
      rw [← hsx]; exact hstr.image_mem_toOpenPartialHomeomorph_target
    filter_upwards [(hstr.toOpenPartialHomeomorph σ).open_target.mem_nhds htgt] with t ht
    have hri : σ (hσ.contDiffAt.localInverse hfd hne0 t) = t :=
      (hstr.toOpenPartialHomeomorph σ).right_inv ht
    exact hmono.injective (by rw [show σ (e.symm t) = t from e.right_inv t, hri])
  · intro s
    set x := e.symm s
    have hd_pos : 0 < deriv σ x := lt_of_lt_of_le zero_lt_one (hd x)
    have hcont : ContinuousAt e.symm s := e.toHomeomorph.symm.continuous.continuousAt
    have hda : HasDerivAt σ (deriv σ x) (e.symm s) := (hdiff x).hasDerivAt
    have hinv := HasDerivAt.of_local_left_inverse hcont hda hd_pos.ne'
      (Eventually.of_forall e.right_inv)
    rwa [← one_div] at hinv

lemma quad_form_near_id {a b c d : ℝ}
    (ha : |a| ≤ 1 / 20) (hb : |1 - b| ≤ 1 / 20)
    (hc1 : 4 / 5 ≤ c) (hc2 : c ≤ 11 / 10) (hd : |d| ≤ 1 / 500) :
    1 / 2 ≤ c * b - a * d ∧
    ∀ du ds : ℝ,
      (1 / 4) * (du ^ 2 + ds ^ 2) ≤ (du * a + ds * c) ^ 2 + (du * b + ds * d) ^ 2 ∧
      (du * a + ds * c) ^ 2 + (du * b + ds * d) ^ 2 ≤ 4 * (du ^ 2 + ds ^ 2) := by
  have hab := abs_le.mp ha
  have hbb := abs_le.mp hb
  have hdb := abs_le.mp hd
  refine ⟨by nlinarith, fun du ds => ?_⟩
  have ha2 : a ^ 2 ≤ 1 / 400 := by nlinarith
  have hb2 : (19 / 20 : ℝ) ^ 2 ≤ b ^ 2 ∧ b ^ 2 ≤ (21 / 20 : ℝ) ^ 2 := ⟨by nlinarith, by nlinarith⟩
  have hc2' : (4 / 5 : ℝ) ^ 2 ≤ c ^ 2 ∧ c ^ 2 ≤ (11 / 10 : ℝ) ^ 2 := ⟨by nlinarith, by nlinarith⟩
  have hd2 : d ^ 2 ≤ 1 / 250000 := by nlinarith
  have hacbd : |a * c + b * d| ≤ 1 / 10 := by
    refine (abs_add_le _ _).trans ?_
    have p1 : |a * c| ≤ (1 / 20) * (11 / 10) := by
      rw [abs_mul]; exact mul_le_mul ha (abs_le.mpr ⟨by linarith, hc2⟩) (abs_nonneg _) (by norm_num)
    have p2 : |b * d| ≤ (21 / 20) * (1 / 500) := by
      rw [abs_mul]; exact mul_le_mul (abs_le.mpr ⟨by linarith, by linarith⟩) hd (abs_nonneg _) (by norm_num)
    linarith
  have h2 : 2 * |du * ds| ≤ du ^ 2 + ds ^ 2 := by
    rw [abs_mul]; nlinarith [sq_nonneg (|du| - |ds|), sq_abs du, sq_abs ds]
  have hcross : |2 * (a * c + b * d) * (du * ds)| ≤ (1 / 10) * (du ^ 2 + ds ^ 2) := by
    calc |2 * (a * c + b * d) * (du * ds)|
        = |a * c + b * d| * (2 * |du * ds|) := by
          rw [mul_assoc, abs_mul, abs_mul, show |(2 : ℝ)| = 2 by norm_num]; ring
      _ ≤ (1 / 10) * (du ^ 2 + ds ^ 2) :=
          mul_le_mul hacbd h2 (by positivity) (by norm_num)
  have hexp : (du * a + ds * c) ^ 2 + (du * b + ds * d) ^ 2 =
      (a ^ 2 + b ^ 2) * du ^ 2 + (c ^ 2 + d ^ 2) * ds ^ 2 + 2 * (a * c + b * d) * (du * ds) := by
    ring
  rw [hexp]
  have hcr := abs_le.mp hcross
  exact ⟨by nlinarith [sq_nonneg du, sq_nonneg ds], by nlinarith [sq_nonneg du, sq_nonneg ds]⟩

/-- Global bijection `[0, ∞) × ℝ ↔ {P | PhiPer P.1 ≤ P.2}` for the collar-to-vertical map `H`. -/
private lemma outer_map_bijective
    (PhiPer arcS invX : ℝ → ℝ) (H : ℝ × ℝ → ℝ × ℝ)
    (hleft : ∀ X, invX (arcS X) = X)
    (hH : ContDiff ℝ ∞ H)
    (hH0 : ∀ s, H (0, s) = (invX s, PhiPer (invX s)))
    (hH_gt1 : ∀ u > (1 : ℝ), ∀ s, H (u, s) = (invX s, PhiPer (invX s) + u))
    (hHs1 : ∀ u > (-1 / 2 : ℝ), ∀ s,
      4 / 5 ≤ (fderiv ℝ H (u, s) (0, 1)).1 ∧ (fderiv ℝ H (u, s) (0, 1)).1 ≤ 6 / 5)
    (hH_det : ∀ u > (-1 / 2 : ℝ), ∀ s,
      1 / 2 ≤ (fderiv ℝ H (u, s) (0, 1)).1 * (fderiv ℝ H (u, s) (1, 0)).2 -
        (fderiv ℝ H (u, s) (1, 0)).1 * (fderiv ℝ H (u, s) (0, 1)).2) :
    ∀ P : ℝ × ℝ, PhiPer P.1 ≤ P.2 →
      ∃ us : ℝ × ℝ, 0 ≤ us.1 ∧ H us = P ∧
        ∀ us' : ℝ × ℝ, 0 ≤ us'.1 → H us' = P → us' = us := by
  have hs_inv : ∀ u > (-1 / 2 : ℝ), ∃ σu : ℝ → ℝ,
      (∀ s, σu ((H (u, s)).1) = s) ∧ (∀ X, (H (u, σu X)).1 = X) := by
    intro u hu
    let h1 : ℝ → ℝ := fun s => (H (u, s)).1
    have hh1 : ContDiff ℝ ∞ h1 :=
      contDiff_fst.comp (hH.comp (contDiff_const.prodMk contDiff_id))
    have hh1_d : ∀ s, 4 / 5 ≤ deriv h1 s := fun s => by
      have hc : HasDerivAt (fun t : ℝ => (u, t)) ((0, 1) : ℝ × ℝ) s :=
        (hasDerivAt_const s u).prodMk (hasDerivAt_id s)
      have hco : HasDerivAt (fun t => H (u, t)) (fderiv ℝ H (u, s) (0, 1)) s :=
        ((hH.differentiable (by simp) (u, s)).hasFDerivAt).comp_hasDerivAt s hc
      have h1d : HasDerivAt h1 ((fderiv ℝ H (u, s) (0, 1)).1) s := hco.fst
      rw [h1d.deriv]; exact (hHs1 u hu s).1
    obtain ⟨τ, _, hl, hr, _⟩ := exists_smooth_inv (fun s => 2 * h1 s)
      (contDiff_const.mul hh1) (fun s => by rw [deriv_const_mul_field]; linarith [hh1_d s])
    exact ⟨fun X => τ (2 * X), fun s => hl s, fun X => by linarith [hr (2 * X)]⟩
  intro P hP
  let sStar : ℝ → ℝ := fun u =>
    if hu : -1 / 2 < u then (hs_inv u hu).choose P.1 else 0
  have hsStar_eq : ∀ u > (-1 / 2 : ℝ), (H (u, sStar u)).1 = P.1 := fun u hu => by
    dsimp [sStar]; rw [dif_pos hu]; exact (hs_inv u hu).choose_spec.2 P.1
  have hsStar_uniq : ∀ u > (-1 / 2 : ℝ), ∀ s, (H (u, s)).1 = P.1 → s = sStar u :=
    fun u hu s hs => by
      dsimp [sStar]; rw [dif_pos hu, ← hs]; exact ((hs_inv u hu).choose_spec.1 s).symm
  let g : ℝ → ℝ := fun u => (H (u, sStar u)).2
  have hg_deriv : ∀ u > (-1 / 2 : ℝ), ∃ d : ℝ, 1 / 3 ≤ d ∧ HasDerivAt g d u := by
    intro u hu
    set s := sStar u
    set Hu := fderiv ℝ H (u, s) (1, 0)
    set Hs := fderiv ℝ H (u, s) (0, 1)
    have hHs1_b := hHs1 u hu s
    have hHs1_ne : Hs.1 ≠ 0 := by linarith [hHs1_b.1]
    let K : ℝ × ℝ → ℝ × ℝ := fun q => (q.1, (H q).1)
    have hK : ContDiff ℝ ∞ K := contDiff_fst.prodMk (contDiff_fst.comp hH)
    let dK : (ℝ × ℝ) ≃L[ℝ] (ℝ × ℝ) :=
      { toLinearEquiv :=
          { toFun := fun w => (w.1, w.1 * Hu.1 + w.2 * Hs.1)
            map_add' := fun a b => Prod.ext rfl (by dsimp; ring)
            map_smul' := fun c a => Prod.ext rfl (by dsimp; ring)
            invFun := fun z => (z.1, (z.2 - z.1 * Hu.1) / Hs.1)
            left_inv := fun w => by ext <;> simp [hHs1_ne]
            right_inv := fun z => by ext <;> simp [div_mul_cancel₀ _ hHs1_ne] }
        continuous_toFun := by fun_prop
        continuous_invFun := by fun_prop }
    have hfdH := (hH.differentiable (by simp) (u, s)).hasFDerivAt
    have hdK : HasFDerivAt K dK.toContinuousLinearMap (u, s) := by
      refine (hasFDerivAt_fst.prodMk (hasFDerivAt_fst.comp (u, s) hfdH)).congr_fderiv ?_
      apply ContinuousLinearMap.ext; intro ⟨w1, w2⟩
      apply Prod.ext
      · simp [dK]
      · have hsp : ((w1, w2) : ℝ × ℝ) = w1 • (1, 0) + w2 • (0, 1) := by ext <;> simp
        change (fderiv ℝ H (u, s) (w1, w2)).1 = w1 * Hu.1 + w2 * Hs.1
        rw [hsp, map_add, map_smul, map_smul]
        simp [Hu, Hs]
    have hne0 : (∞ : WithTop ℕ∞) ≠ 0 := by simp
    have hstr := hK.contDiffAt.hasStrictFDerivAt' hdK hne0
    have hinv_fd : HasFDerivAt (hstr.localInverse K dK (u, s))
        dK.symm.toContinuousLinearMap (K (u, s)) := hstr.to_localInverse.hasFDerivAt
    have hKus : K (u, s) = (u, P.1) := Prod.ext rfl (hsStar_eq u hu)
    have htgt : (u, P.1) ∈ (hstr.toOpenPartialHomeomorph K).target := by
      rw [← hKus]; exact hstr.image_mem_toOpenPartialHomeomorph_target
    have hsStar_ev : sStar =ᶠ[𝓝 u] fun v => (hstr.localInverse K dK (u, s) (v, P.1)).2 := by
      have hopen : ∀ᶠ v in 𝓝 u, (v, P.1) ∈ (hstr.toOpenPartialHomeomorph K).target :=
        (continuous_id.prodMk continuous_const).continuousAt.preimage_mem_nhds
          ((hstr.toOpenPartialHomeomorph K).open_target.mem_nhds htgt)
      filter_upwards [hopen, isOpen_Ioi.mem_nhds hu] with v hv (hvu : -1 / 2 < v)
      have hri := (hstr.toOpenPartialHomeomorph K).right_inv hv
      have h1 : ((hstr.toOpenPartialHomeomorph K).symm (v, P.1)).1 = v := congr_arg Prod.fst hri
      have h2 : (H ((hstr.toOpenPartialHomeomorph K).symm (v, P.1))).1 = P.1 :=
        congr_arg Prod.snd hri
      have hp : (hstr.toOpenPartialHomeomorph K).symm (v, P.1) =
          (v, ((hstr.toOpenPartialHomeomorph K).symm (v, P.1)).2) := Prod.ext h1 rfl
      rw [hp] at h2
      exact (hsStar_uniq v hvu _ h2).symm
    have hsStar_hd : HasDerivAt sStar (-Hu.1 / Hs.1) u := by
      rw [hKus] at hinv_fd
      have hc : HasDerivAt (fun v : ℝ => (v, P.1)) ((1, 0) : ℝ × ℝ) u :=
        (hasDerivAt_id u).prodMk (hasDerivAt_const u P.1)
      have h1 := (hasFDerivAt_snd.comp (u, P.1) hinv_fd).comp_hasDerivAt u hc
      have h2 : (dK.symm (1, 0)).2 = -Hu.1 / Hs.1 := by
        change ((0 : ℝ) - 1 * Hu.1) / Hs.1 = -Hu.1 / Hs.1; ring
      exact (h1.congr_deriv h2).congr_of_eventuallyEq hsStar_ev
    set det := Hs.1 * Hu.2 - Hu.1 * Hs.2
    have hdet : 1 / 2 ≤ det := hH_det u hu s
    have hg_hd : HasDerivAt g (det / Hs.1) u := by
      have hpair : HasDerivAt (fun v : ℝ => (v, sStar v)) ((1, -Hu.1 / Hs.1) : ℝ × ℝ) u :=
        (hasDerivAt_id u).prodMk hsStar_hd
      have h1 := (hasFDerivAt_snd.comp (u, s) hfdH).comp_hasDerivAt u hpair
      have hsp : ((1, -Hu.1 / Hs.1) : ℝ × ℝ) =
          (1 : ℝ) • (1, 0) + (-Hu.1 / Hs.1) • (0, 1) := by ext <;> simp
      have hval : (fderiv ℝ H (u, s) (1, -Hu.1 / Hs.1)).2 = det / Hs.1 := by
        rw [hsp, map_add, map_smul, map_smul]
        change 1 * Hu.2 + (-Hu.1 / Hs.1) * Hs.2 = det / Hs.1
        dsimp [det]; field_simp; ring
      exact h1.congr_deriv hval
    have hge : 1 / 3 ≤ det / Hs.1 := by
      rw [le_div_iff₀ (by linarith [hHs1_b.1])]; linarith [hHs1_b.2]
    exact ⟨det / Hs.1, hge, hg_hd⟩
  have hg_mono : StrictMonoOn g (Ici 0) := by
    intro a (_ : 0 ≤ a) b (_ : 0 ≤ b) hab
    obtain ⟨c, hc, hmv⟩ := exists_hasDerivAt_eq_slope g (deriv g) hab
      (fun v hv => (hg_deriv v (by linarith [hv.1])).choose_spec.2.continuousAt.continuousWithinAt)
      (fun v hv => by
        obtain ⟨d, _, hdd⟩ := hg_deriv v (by linarith [hv.1])
        rwa [hdd.deriv])
    obtain ⟨d, hd, hdd⟩ := hg_deriv c (by linarith [hc.1])
    rw [hdd.deriv, eq_div_iff (sub_ne_zero.mpr hab.ne')] at hmv
    nlinarith [sub_pos.mpr hab]
  have hg0 : g 0 = PhiPer P.1 := by
    have hs0 : sStar 0 = arcS P.1 :=
      (hsStar_uniq 0 (by norm_num) (arcS P.1) (by rw [hH0, hleft])).symm
    dsimp [g]; rw [hs0, hH0, hleft]
  set U : ℝ := max 2 (P.2 - PhiPer P.1 + 2)
  have hU : 1 < U := by linarith [le_max_left (2 : ℝ) (P.2 - PhiPer P.1 + 2)]
  have hgU : P.2 ≤ g U := by
    have hsU : sStar U = arcS P.1 :=
      (hsStar_uniq U (by linarith) (arcS P.1) (by rw [hH_gt1 U hU, hleft])).symm
    dsimp [g]; rw [hsU, hH_gt1 U hU, hleft]
    linarith [le_max_right (2 : ℝ) (P.2 - PhiPer P.1 + 2)]
  have hg_cont : ContinuousOn g (Icc 0 U) := fun v hv =>
    (hg_deriv v (by linarith [hv.1])).choose_spec.2.continuousAt.continuousWithinAt
  obtain ⟨u₀, hu₀, hgu₀⟩ :=
    intermediate_value_Icc (by linarith) hg_cont ⟨by rw [hg0]; exact hP, hgU⟩
  refine ⟨(u₀, sStar u₀), hu₀.1, Prod.ext (hsStar_eq u₀ (by linarith [hu₀.1])) hgu₀, ?_⟩
  intro ⟨u', s'⟩ hu' hH'
  dsimp at hu'
  have hs' : s' = sStar u' := hsStar_uniq u' (by linarith) s' (congr_arg Prod.fst hH')
  have hgu' : g u' = P.2 := by dsimp [g]; rw [← hs']; exact congr_arg Prod.snd hH'
  have hu'eq : u' = u₀ := hg_mono.injOn hu' hu₀.1 (hgu'.trans hgu₀.symm)
  subst hu'eq; rw [hs']

/-- Collar sign bounds for `H(u, s) = (x - ξ u sinA, Φ(x) + u - ξ u (1 - cosA))`. -/
private lemma outer_sign_bounds {PhiPer : ℝ → ℝ} {δ₀ : ℝ}
    (hPP : ContDiff ℝ ∞ PhiPer) (hδ0_pos : 0 < δ₀) (hδ0_small : δ₀ ≤ 1 / 1000)
    (hdPP : ∀ x, |deriv PhiPer x| ≤ δ₀)
    {x sA cA u xiu : ℝ} (hsA : |sA| ≤ δ₀) (hcA1 : 0 ≤ 1 - cA) (hcA2 : 1 - cA ≤ δ₀)
    (_hcA3 : 9 / 10 ≤ cA) :
    (0 ≤ u → 0 ≤ xiu → xiu ≤ u →
      let P : ℝ × ℝ := (x - xiu * sA, PhiPer x + u - xiu * (1 - cA))
      PhiPer P.1 ≤ P.2 ∧ (P.2 = PhiPer P.1 ↔ u = 0) ∧ (1 / 2) * u ≤ P.2 - PhiPer P.1) ∧
    (u < 0 → xiu = u →
      let P : ℝ × ℝ := (x - xiu * sA, PhiPer x + u - xiu * (1 - cA))
      P.2 < PhiPer P.1) := by
  have hlip : |PhiPer x - PhiPer (x - xiu * sA)| ≤ δ₀ * (|xiu| * δ₀) := by
    have hmvt := Convex.norm_image_sub_le_of_norm_deriv_le (s := univ) (f := PhiPer)
      (fun y _ => hPP.differentiable (by simp) y)
      (fun y _ => by rw [Real.norm_eq_abs]; exact hdPP y)
      convex_univ (mem_univ (x - xiu * sA)) (mem_univ x)
    rw [Real.norm_eq_abs, Real.norm_eq_abs,
      show x - (x - xiu * sA) = xiu * sA by ring, abs_mul] at hmvt
    exact hmvt.trans (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left hsA (abs_nonneg _)) hδ0_pos.le)
  refine ⟨fun hu hxi0 hxiu => ?_, fun hu hxi => ?_⟩
  · intro P
    rw [abs_of_nonneg hxi0] at hlip
    have h1 : |PhiPer x - PhiPer (x - xiu * sA)| ≤ u * (1 / 1000) := by
      have hd2 : δ₀ * δ₀ ≤ 1 / 1000 := by nlinarith
      exact hlip.trans (by nlinarith)
    have h2 : xiu * (1 - cA) ≤ u * (1 / 1000) := (mul_le_mul hxiu hcA2 hcA1 hu).trans (by nlinarith)
    have hlo : (1 / 2) * u ≤ P.2 - PhiPer P.1 := by
      dsimp [P]; linarith [(abs_le.mp h1).1]
    exact ⟨by linarith, ⟨fun he => by linarith, fun h0 => by
      have hx0 : xiu = 0 := le_antisymm (hxiu.trans h0.le) hxi0
      simp [P, h0, hx0]⟩, hlo⟩
  · intro P
    rw [hxi, abs_of_neg hu] at hlip
    have hd2 : δ₀ * δ₀ ≤ 1 / 1000 := by nlinarith
    have h1 : |PhiPer x - PhiPer (x - u * sA)| ≤ (-u) * (1 / 1000) :=
      hlip.trans (by nlinarith)
    dsimp [P]; rw [hxi]; nlinarith [(abs_le.mp h1).2]

theorem exists_outer_diffeo (L δ_cap : ℝ) (hL : 15 ≤ L) (hδ_pos : 0 < δ_cap)
    (hδ_le : δ_cap ≤ 1 / 1000)
    (stdStep : ℝ → ℝ) (hStep : ContDiff ℝ ∞ stdStep)
    (hStep0 : ∀ t ≤ 0, stdStep t = 0) (hStep1 : ∀ t ≥ 1, stdStep t = 1)
    (hStepI : ∀ t, stdStep t ∈ Icc (0 : ℝ) 1)
    (hStepD : ∃ S : ℝ, 1 ≤ S ∧ ∀ t, |deriv stdStep t| ≤ S)
    (dipSum : ℝ → ℝ) (hDip : ContDiff ℝ ∞ dipSum)
    (hDip_nn : ∀ X, 0 ≤ dipSum X)
    (hDip_supp : ∀ X, X ∉ Ioo (0 : ℝ) (1 / 4 : ℝ) → dipSum X = 0)
    (hDip_bd : ∃ B : ℝ, 0 < B ∧
      ∀ X, |dipSum X| ≤ B ∧ |deriv dipSum X| ≤ B ∧ |deriv (deriv dipSum) X| ≤ B) :
    ∃ (eps LX : ℝ) (PhiPer arcS invX kappaS : ℝ → ℝ) (H : ℝ × ℝ → ℝ × ℝ),
      0 < eps ∧ 10 ≤ LX ∧
      ContDiff ℝ ∞ PhiPer ∧
      (∀ X, PhiPer (X + 2 * LX) = PhiPer X) ∧
      (∀ X, PhiPer X ≤ 0) ∧
      (∀ X ∈ Ioo (-1 : ℝ) 1, PhiPer X = -eps * dipSum X) ∧
      (∀ X, |PhiPer X| ≤ δ_cap ∧ |deriv PhiPer X| ≤ δ_cap) ∧
      ContDiff ℝ ∞ arcS ∧ ContDiff ℝ ∞ invX ∧
      (∀ X, invX (arcS X) = X) ∧ (∀ s, arcS (invX s) = s) ∧
      (∀ s, invX (s + 2 * L) = invX s + 2 * LX) ∧
      ContDiff ℝ ∞ kappaS ∧
      (∀ s, kappaS (s + 2 * L) = kappaS s) ∧
      (∀ s, |kappaS s| ≤ δ_cap) ∧
      ContDiff ℝ ∞ H ∧
      (∀ u s, H (u, s + 2 * L) = ((H (u, s)).1 + 2 * LX, (H (u, s)).2)) ∧
      (∀ s, H (0, s) = (invX s, PhiPer (invX s))) ∧
      (∀ u > (1 : ℝ), ∀ s, H (u, s) = (invX s, PhiPer (invX s) + u)) ∧
      (∀ u < (1 / 2 : ℝ), ∀ s,
        let Hu := fderiv ℝ H (u, s) (1, 0)
        let Hs := fderiv ℝ H (u, s) (0, 1)
        Hu.1 ^ 2 + Hu.2 ^ 2 = 1 ∧
        Hu.1 * Hs.1 + Hu.2 * Hs.2 = 0 ∧
        Hs.1 ^ 2 + Hs.2 ^ 2 = (1 - u * kappaS s) ^ 2) ∧
      (∀ u > (-1 / 2 : ℝ), ∀ s,
        let Hu := fderiv ℝ H (u, s) (1, 0)
        let Hs := fderiv ℝ H (u, s) (0, 1)
        1 / 2 ≤ Hs.1 * Hu.2 - Hu.1 * Hs.2 ∧
        (∀ du ds : ℝ,
          (1 / 4) * (du ^ 2 + ds ^ 2) ≤ (du * Hu.1 + ds * Hs.1) ^ 2 + (du * Hu.2 + ds * Hs.2) ^ 2 ∧
          (du * Hu.1 + ds * Hs.1) ^ 2 + (du * Hu.2 + ds * Hs.2) ^ 2 ≤ 4 * (du ^ 2 + ds ^ 2))) ∧
      (∀ u ≥ (0 : ℝ), ∀ s, PhiPer (H (u, s)).1 ≤ (H (u, s)).2 ∧
        ((H (u, s)).2 = PhiPer (H (u, s)).1 ↔ u = 0) ∧
        (1 / 2) * u ≤ (H (u, s)).2 - PhiPer (H (u, s)).1) ∧
      (∀ u ∈ Ioo (-1 / 2 : ℝ) 0, ∀ s, (H (u, s)).2 < PhiPer (H (u, s)).1) ∧
      (∀ P : ℝ × ℝ, PhiPer P.1 ≤ P.2 →
        ∃ us : ℝ × ℝ, 0 ≤ us.1 ∧ H us = P ∧
          ∀ us' : ℝ × ℝ, 0 ≤ us'.1 → H us' = P → us' = us) := by
  obtain ⟨S, hS1, hSd⟩ := hStepD
  obtain ⟨B, hBp, hBb⟩ := hDip_bd
  set δ₀ : ℝ := min δ_cap (1 / (100 * (S + 1)))
  have hδ0_pos : 0 < δ₀ := lt_min hδ_pos (by positivity)
  have hδ0_cap : δ₀ ≤ δ_cap := min_le_left _ _
  have hδ0_small : δ₀ ≤ 1 / 1000 := hδ0_cap.trans hδ_le
  have hδ0_S : δ₀ * (2 * S + 2) ≤ 1 / 20 := by
    have := mul_le_mul_of_nonneg_right (min_le_right δ_cap (1 / (100 * (S + 1))))
      (show (0 : ℝ) ≤ 2 * S + 2 by linarith)
    have hsimp : 1 / (100 * (S + 1)) * (2 * S + 2) = 1 / 50 := by
      have : S + 1 ≠ 0 := by linarith
      field_simp; ring
    linarith
  set eps : ℝ := δ₀ / B
  have heps : 0 < eps := div_pos hδ0_pos hBp
  let Φ : ℝ → ℝ := fun X => -eps * dipSum X
  have hΦ : ContDiff ℝ ∞ Φ := contDiff_const.mul hDip
  have hΦ_supp : ∀ X, X ∉ Ioo (0 : ℝ) (1 / 4 : ℝ) → Φ X = 0 := fun X hX => by
    simp [Φ, hDip_supp X hX]
  have hΦ_bd : ∀ X, |Φ X| ≤ δ₀ ∧ |deriv Φ X| ≤ δ₀ ∧ |deriv (deriv Φ) X| ≤ δ₀ := by
    intro X
    obtain ⟨b0, b1, b2⟩ := hBb X
    have heB : eps * B = δ₀ := div_mul_cancel₀ δ₀ hBp.ne'
    have d1 : deriv Φ X = -eps * deriv dipSum X := by simp [Φ, deriv_const_mul_field]
    have d2 : deriv (deriv Φ) X = -eps * deriv (deriv dipSum) X := by
      rw [show deriv Φ = fun Y => -eps * deriv dipSum Y from
        funext fun Y => by simp [Φ, deriv_const_mul_field], deriv_const_mul_field]
    refine ⟨?_, ?_, ?_⟩
    · dsimp [Φ]; rw [abs_mul, abs_neg, abs_of_pos heps]
      exact (mul_le_mul_of_nonneg_left b0 heps.le).trans_eq heB
    · rw [d1, abs_mul, abs_neg, abs_of_pos heps]
      exact (mul_le_mul_of_nonneg_left b1 heps.le).trans_eq heB
    · rw [d2, abs_mul, abs_neg, abs_of_pos heps]
      exact (mul_le_mul_of_nonneg_left b2 heps.le).trans_eq heB
  -- Excess arc length Δ = ∫_0^1 (sqrt(1 + Φ'(t)^2) - 1) dt ∈ [0, δ₀]
  have hΦ'_cont : Continuous (deriv Φ) := (contDiff_infty_iff_deriv.mp hΦ).2.continuous
  set Δ : ℝ := ∫ t in (0 : ℝ)..1, (Real.sqrt (1 + (deriv Φ t) ^ 2) - 1)
  have hΔ_bounds : 0 ≤ Δ ∧ Δ ≤ 1 := by
    have hnn : ∀ t, 0 ≤ Real.sqrt (1 + (deriv Φ t) ^ 2) - 1 := fun t => by
      have : (1 : ℝ) ≤ Real.sqrt (1 + (deriv Φ t) ^ 2) :=
        Real.le_sqrt_of_sq_le (by nlinarith [sq_nonneg (deriv Φ t)])
      linarith
    have hhi : ∀ t, Real.sqrt (1 + (deriv Φ t) ^ 2) - 1 ≤ 1 := fun t => by
      have h1 : |deriv Φ t| ≤ 1 := (hΦ_bd t).2.1.trans (by linarith)
      have h2 : Real.sqrt (1 + (deriv Φ t) ^ 2) ≤ 2 :=
        Real.sqrt_le_iff.mpr ⟨by norm_num, by nlinarith [sq_abs (deriv Φ t), abs_nonneg (deriv Φ t)]⟩
      linarith
    refine ⟨intervalIntegral.integral_nonneg zero_le_one fun t _ => hnn t, ?_⟩
    have hi : IntervalIntegrable (fun t => Real.sqrt (1 + (deriv Φ t) ^ 2) - 1)
        MeasureTheory.volume 0 1 := Continuous.intervalIntegrable (by fun_prop) 0 1
    calc Δ ≤ ∫ _ in (0 : ℝ)..1, (1 : ℝ) :=
          intervalIntegral.integral_mono_on zero_le_one hi intervalIntegrable_const fun t _ => hhi t
      _ = 1 := by simp
  set LX : ℝ := L - Δ / 2
  have hLX : 10 ≤ LX := by dsimp [LX]; linarith [hΔ_bounds.2]
  have hP4 : 4 ≤ 2 * LX := by linarith
  let PhiPer : ℝ → ℝ := periodize (2 * LX) Φ
  have hPP : ContDiff ℝ ∞ PhiPer := periodize_contDiff hP4 hΦ hΦ_supp
  have hPP_per : ∀ X, PhiPer (X + 2 * LX) = PhiPer X :=
    periodize_add_period (by linarith) Φ
  have hPP_np : ∀ X, PhiPer X ≤ 0 :=
    periodize_nonpos (2 * LX) fun X => mul_nonpos_of_nonpos_of_nonneg (by linarith) (hDip_nn X)
  have hPP_eq : ∀ X ∈ Ico (-1 : ℝ) (2 * LX - 1), PhiPer X = Φ X :=
    fun X hX => periodize_eq_self hP4 Φ hX
  have hPP_bd : ∀ X, |PhiPer X| ≤ δ₀ ∧ |deriv PhiPer X| ≤ δ₀ ∧ |deriv (deriv PhiPer) X| ≤ δ₀ :=
    periodize_C2_bound hP4 hΦ hΦ_supp hδ0_pos.le hΦ_bd
  -- Arc-length function arcS and inverse invX
  let spd : ℝ → ℝ := fun t => Real.sqrt (1 + (deriv PhiPer t) ^ 2)
  have hPP' : ContDiff ℝ ∞ (deriv PhiPer) := (contDiff_infty_iff_deriv.mp hPP).2
  have hPP'' : ContDiff ℝ ∞ (deriv (deriv PhiPer)) := (contDiff_infty_iff_deriv.mp hPP').2
  have hspd : ContDiff ℝ ∞ spd := by
    rw [contDiff_iff_contDiffAt]; intro t
    exact ((contDiffAt_const.add (hPP'.contDiffAt.pow 2)).sqrt (by positivity))
  have hspd_per : Function.Periodic spd (2 * LX) := fun t => by
    have hd_per : deriv PhiPer (t + 2 * LX) = deriv PhiPer t := by
      have : HasDerivAt (fun x => PhiPer (x + 2 * LX)) (deriv PhiPer (t + 2 * LX) * 1) t :=
        ((hPP.differentiable (by simp) _).hasDerivAt).comp t ((hasDerivAt_id t).add_const _)
      rw [show (fun x => PhiPer (x + 2 * LX)) = PhiPer from funext hPP_per] at this
      simpa using this.deriv.symm
    simp [spd, hd_per]
  let arcS : ℝ → ℝ := fun X => ∫ t in (0 : ℝ)..X, spd t
  have harcS_hd : ∀ X, HasDerivAt arcS (spd X) X := fun X =>
    intervalIntegral.integral_hasDerivAt_right
      (hspd.continuous.intervalIntegrable 0 X)
      (hspd.continuous.stronglyMeasurableAtFilter MeasureTheory.volume (𝓝 X))
      hspd.continuous.continuousAt
  have harcS : ContDiff ℝ ∞ arcS := by
    rw [contDiff_infty_iff_deriv]
    refine ⟨fun X => (harcS_hd X).differentiableAt, ?_⟩
    rwa [show deriv arcS = spd from funext fun X => (harcS_hd X).deriv]
  have hspd_ge1 : ∀ X, 1 ≤ spd X := fun X =>
    Real.le_sqrt_of_sq_le (by nlinarith [sq_nonneg (deriv PhiPer X)])
  have harcS_period_val : ∫ t in (0 : ℝ)..(2 * LX), spd t = 2 * L := by
    have hsplit : (∫ t in (0 : ℝ)..(2 * LX), (spd t - 1)) =
        (∫ t in (0 : ℝ)..1, (spd t - 1)) + ∫ t in (1 : ℝ)..(2 * LX), (spd t - 1) :=
      (intervalIntegral.integral_add_adjacent_intervals
        ((hspd.continuous.sub continuous_const).intervalIntegrable 0 1)
        ((hspd.continuous.sub continuous_const).intervalIntegrable 1 (2 * LX))).symm
    have h1 : (∫ t in (0 : ℝ)..1, (spd t - 1)) = Δ := by
      refine intervalIntegral.integral_congr fun t ht => ?_
      rw [uIcc_of_le zero_le_one] at ht
      have heq : PhiPer =ᶠ[𝓝 t] Φ := by
        filter_upwards [isOpen_Ioo.mem_nhds (show t ∈ Ioo (-1 : ℝ) (2 * LX - 1) from
          ⟨by linarith [ht.1], by linarith [ht.2]⟩)] with s hs
        exact hPP_eq s ⟨hs.1.le, hs.2⟩
      simp [spd, heq.deriv_eq]
    have h2 : (∫ t in (1 : ℝ)..(2 * LX), (spd t - 1)) = 0 := by
      rw [intervalIntegral.integral_of_le (by linarith)]
      have hae : ∀ᵐ t ∂(MeasureTheory.volume.restrict (Ioc 1 (2 * LX))), spd t - 1 = 0 := by
        rw [MeasureTheory.ae_restrict_iff' measurableSet_Ioc]
        have hne_pt : ∀ᵐ t ∂MeasureTheory.volume, t ≠ 2 * LX := by simp [MeasureTheory.ae_iff]
        filter_upwards [hne_pt] with t hne ht
        have hlt : t < 2 * LX := lt_of_le_of_ne ht.2 hne
        have heq : PhiPer =ᶠ[𝓝 t] fun _ => 0 := by
          by_cases htr : t < 2 * LX - 1
          · filter_upwards [isOpen_Ioo.mem_nhds ⟨show (1 / 2 : ℝ) < t by linarith [ht.1], htr⟩]
              with s hs
            rw [hPP_eq s ⟨by linarith [hs.1], hs.2⟩]
            exact hΦ_supp s fun h => by linarith [h.2, hs.1]
          · filter_upwards [isOpen_Ioo.mem_nhds ⟨show 2 * LX - 3 / 2 < t by linarith, hlt⟩]
              with s hs
            by_cases hs1 : s < 2 * LX - 1
            · rw [hPP_eq s ⟨by linarith [hs.1], hs1⟩]
              exact hΦ_supp s fun h => by linarith [h.2, hs.1]
            · conv_lhs => rw [show s = (s - 2 * LX) + 2 * LX by ring]
              rw [hPP_per, hPP_eq (s - 2 * LX) ⟨by linarith, by linarith [hs.2]⟩]
              exact hΦ_supp (s - 2 * LX) fun h => by linarith [h.1, hs.2]
        have hdt : deriv PhiPer t = 0 := by rw [heq.deriv_eq]; simp
        simp [spd, hdt]
      exact MeasureTheory.integral_eq_zero_of_ae hae
    have hsub : (∫ t in (0 : ℝ)..(2 * LX), (spd t - 1)) =
        (∫ t in (0 : ℝ)..(2 * LX), spd t) - ∫ _ in (0 : ℝ)..(2 * LX), (1 : ℝ) :=
      intervalIntegral.integral_sub (hspd.continuous.intervalIntegrable 0 (2 * LX))
        intervalIntegrable_const
    simp only [intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_one] at hsub
    dsimp [LX] at *; linarith
  have harcS_per : ∀ X, arcS (X + 2 * LX) = arcS X + 2 * L := by
    intro X
    dsimp [arcS]
    have h1 : (∫ t in (0 : ℝ)..(X + 2 * LX), spd t) =
        (∫ t in (0 : ℝ)..(2 * LX), spd t) + ∫ t in (2 * LX)..(X + 2 * LX), spd t :=
      (intervalIntegral.integral_add_adjacent_intervals
        (hspd.continuous.intervalIntegrable 0 (2 * LX))
        (hspd.continuous.intervalIntegrable (2 * LX) (X + 2 * LX))).symm
    have h2 : ∫ t in (2 * LX)..(X + 2 * LX), spd t = ∫ t in (0 : ℝ)..X, spd t := by
      have := hspd_per.intervalIntegral_add_eq 0 X
      have hc := intervalIntegral.integral_comp_add_right spd (2 * LX) (a := 0) (b := X)
      simp only [zero_add] at hc
      rw [← hc]; exact intervalIntegral.integral_congr fun t _ => hspd_per t
    rw [h1, harcS_period_val, h2]; ring
  obtain ⟨invX, hinvX, hleft, hright, hinvX_hd⟩ :=
    exists_smooth_inv arcS harcS (fun X => by rw [(harcS_hd X).deriv]; exact hspd_ge1 X)
  have hinvX_per : ∀ s, invX (s + 2 * L) = invX s + 2 * LX := fun s => by
    have : arcS (invX s + 2 * LX) = s + 2 * L := by rw [harcS_per, hright]
    rw [← this, hleft]
  -- Unit tangent (cosA, sinA), unit normal (-sinA, cosA), and curvature kappaS
  let cosA : ℝ → ℝ := fun s => 1 / spd (invX s)
  let sinA : ℝ → ℝ := fun s => deriv PhiPer (invX s) / spd (invX s)
  let kappaS : ℝ → ℝ := fun s => deriv (deriv PhiPer) (invX s) / (spd (invX s)) ^ 3
  have hspd_pos : ∀ s, 0 < spd (invX s) := fun s => lt_of_lt_of_le zero_lt_one (hspd_ge1 _)
  have hcosA : ContDiff ℝ ∞ cosA :=
    contDiff_const.div (hspd.comp hinvX) fun s => (hspd_pos s).ne'
  have hsinA : ContDiff ℝ ∞ sinA :=
    (hPP'.comp hinvX).div (hspd.comp hinvX) fun s => (hspd_pos s).ne'
  have hkappaS : ContDiff ℝ ∞ kappaS :=
    (hPP''.comp hinvX).div ((hspd.comp hinvX).pow 3) fun s => (pow_pos (hspd_pos s) 3).ne'
  have hdPP_per : ∀ X, deriv PhiPer (X + 2 * LX) = deriv PhiPer X := fun X => by
    have hd : HasDerivAt (fun Y => PhiPer (Y + 2 * LX)) (deriv PhiPer (X + 2 * LX) * 1) X :=
      ((hPP.differentiable (by simp) _).hasDerivAt).comp X ((hasDerivAt_id X).add_const (2 * LX))
    have h := hd.deriv
    rw [show (fun Y => PhiPer (Y + 2 * LX)) = PhiPer from funext hPP_per, mul_one] at h
    exact h.symm
  have hddPP_per : ∀ X, deriv (deriv PhiPer) (X + 2 * LX) = deriv (deriv PhiPer) X := fun X => by
    have hd : HasDerivAt (fun Y => deriv PhiPer (Y + 2 * LX))
        (deriv (deriv PhiPer) (X + 2 * LX) * 1) X :=
      ((hPP'.differentiable (by simp) _).hasDerivAt).comp X ((hasDerivAt_id X).add_const (2 * LX))
    have h := hd.deriv
    rw [show (fun Y => deriv PhiPer (Y + 2 * LX)) = deriv PhiPer from funext hdPP_per, mul_one] at h
    exact h.symm
  have hkappaS_per : ∀ s, kappaS (s + 2 * L) = kappaS s := fun s => by
    simp only [kappaS, hinvX_per, hddPP_per, hspd_per _]
  have hcosA_per : ∀ s, cosA (s + 2 * L) = cosA s := fun s => by
    simp only [cosA, hinvX_per, hspd_per _]
  have hsinA_per : ∀ s, sinA (s + 2 * L) = sinA s := fun s => by
    simp only [sinA, hinvX_per, hdPP_per, hspd_per _]
  have hkappaS_bd : ∀ s, |kappaS s| ≤ δ₀ := fun s => by
    dsimp [kappaS]
    rw [abs_div, abs_of_pos (pow_pos (hspd_pos s) 3)]
    have h1 : (1 : ℝ) ≤ (spd (invX s)) ^ 3 := one_le_pow₀ (hspd_ge1 _)
    exact (div_le_self (abs_nonneg _) h1).trans (hPP_bd _).2.2
  have hunit_A : ∀ s, (cosA s) ^ 2 + (sinA s) ^ 2 = 1 := fun s => by
    dsimp [cosA, sinA]
    have hsq : (spd (invX s)) ^ 2 = 1 + (deriv PhiPer (invX s)) ^ 2 :=
      Real.sq_sqrt (by positivity)
    have hne : spd (invX s) ≠ 0 := (hspd_pos s).ne'
    field_simp; linarith
  -- Exact Frenet derivatives: invX' = cosA, (PhiPer ∘ invX)' = sinA, cosA' = -kappaS*sinA, sinA' = kappaS*cosA
  have hd_invX : ∀ s, HasDerivAt invX (cosA s) s := fun s => by
    have h := hinvX_hd s; rwa [(harcS_hd (invX s)).deriv] at h
  have hd_yS : ∀ s, HasDerivAt (fun t => PhiPer (invX t)) (sinA s) s := fun s => by
    have hc : HasDerivAt (fun t => PhiPer (invX t)) (deriv PhiPer (invX s) * cosA s) s :=
      ((hPP.differentiable (by simp) (invX s)).hasDerivAt).comp s (hd_invX s)
    convert hc using 1; simp only [sinA, cosA]; ring
  have hd_spdS : ∀ s, HasDerivAt (fun t => spd (invX t))
      (deriv PhiPer (invX s) * deriv (deriv PhiPer) (invX s) / (spd (invX s)) ^ 2) s := fun s => by
    have h1 : HasDerivAt (fun t => deriv PhiPer (invX t))
        (deriv (deriv PhiPer) (invX s) * cosA s) s :=
      ((hPP'.differentiable (by simp) (invX s)).hasDerivAt).comp s (hd_invX s)
    have h2 : HasDerivAt (fun t => 1 + (deriv PhiPer (invX t)) ^ 2)
        (0 + (2 : ℕ) * (deriv PhiPer (invX s)) ^ (2 - 1) *
          (deriv (deriv PhiPer) (invX s) * cosA s)) s :=
      (hasDerivAt_const s (1 : ℝ)).add (h1.pow 2)
    have h3 : HasDerivAt (fun t => spd (invX t)) _ s := h2.sqrt (by positivity)
    convert h3 using 1
    change _ = _ / (2 * spd (invX s))
    simp only [cosA]
    have hne : spd (invX s) ≠ 0 := (hspd_pos s).ne'
    push_cast; field_simp; ring
  have hd_cosA : ∀ s, HasDerivAt cosA (-kappaS s * sinA s) s := fun s => by
    have hq : HasDerivAt cosA _ s := (hasDerivAt_const s (1 : ℝ)).div (hd_spdS s) (hspd_pos s).ne'
    convert hq using 1
    simp only [kappaS, sinA]
    have hne : spd (invX s) ≠ 0 := (hspd_pos s).ne'
    field_simp; ring
  have hd_sinA : ∀ s, HasDerivAt sinA (kappaS s * cosA s) s := fun s => by
    have h1 : HasDerivAt (fun t => deriv PhiPer (invX t))
        (deriv (deriv PhiPer) (invX s) * cosA s) s :=
      ((hPP'.differentiable (by simp) (invX s)).hasDerivAt).comp s (hd_invX s)
    have hq : HasDerivAt sinA _ s := h1.div (hd_spdS s) (hspd_pos s).ne'
    convert hq using 1
    simp only [kappaS, cosA]
    have hne : spd (invX s) ≠ 0 := (hspd_pos s).ne'
    have hsq : (spd (invX s)) ^ 2 = 1 + (deriv PhiPer (invX s)) ^ 2 :=
      Real.sq_sqrt (by positivity)
    field_simp; rw [hsq]; ring
  -- Outer map H(u, s) with blending function beta(u) = 1 - stdStep(2 * u - 1)
  let beta : ℝ → ℝ := fun u => 1 - stdStep (2 * u - 1)
  have hbeta : ContDiff ℝ ∞ beta := contDiff_const.sub (hStep.comp (by fun_prop))
  have hbeta_left : ∀ u ≤ (1 / 2 : ℝ), beta u = 1 := fun u hu => by
    dsimp [beta]; rw [hStep0 _ (by linarith), sub_zero]
  have hbeta_right : ∀ u ≥ (1 : ℝ), beta u = 0 := fun u hu => by
    dsimp [beta]; rw [hStep1 _ (by linarith), sub_self]
  have hbeta_Icc : ∀ u, beta u ∈ Icc (0 : ℝ) 1 := fun u => by
    have h := hStepI (2 * u - 1); exact ⟨by dsimp [beta]; linarith [h.2], by dsimp [beta]; linarith [h.1]⟩
  have hbeta_d : ∀ u, |deriv beta u| ≤ 2 * S := fun u => by
    have hlin : HasDerivAt (fun v : ℝ => 2 * v - 1) (2 * 1) u :=
      ((hasDerivAt_id u).const_mul 2).sub_const 1
    have hd : HasDerivAt beta (0 - deriv stdStep (2 * u - 1) * (2 * 1)) u :=
      (hasDerivAt_const u (1 : ℝ)).sub
        (((hStep.differentiable (by simp) _).hasDerivAt).comp u hlin)
    rw [hd.deriv, show 0 - deriv stdStep (2 * u - 1) * (2 * 1) =
      -(2 * deriv stdStep (2 * u - 1)) by ring, abs_neg, abs_mul,
      show |(2 : ℝ)| = 2 by norm_num]
    linarith [hSd (2 * u - 1)]
  let xi : ℝ → ℝ := fun u => beta u * u
  have hxi : ContDiff ℝ ∞ xi := hbeta.mul contDiff_id
  have hxi_bd : ∀ u > (-1 / 2 : ℝ), |xi u| ≤ 1 ∧ |deriv xi u| ≤ 2 * S + 1 := by
    intro u hu
    have hb := hbeta_Icc u
    have b0 : |xi u| ≤ 1 := by
      by_cases h1 : 1 ≤ u
      · simp [xi, hbeta_right u h1]
      · dsimp [xi]; rw [abs_mul, abs_of_nonneg hb.1]
        have : |u| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
        exact (mul_le_mul hb.2 this (abs_nonneg _) zero_le_one).trans (by norm_num)
    have b1 : |deriv xi u| ≤ 2 * S + 1 := by
      by_cases h1 : 1 < u
      · have heq : xi =ᶠ[𝓝 u] fun _ => 0 := by
          filter_upwards [isOpen_Ioi.mem_nhds h1] with v hv
          simp [xi, hbeta_right v hv.le]
        rw [heq.deriv_eq]; simp; linarith
      · have hd : HasDerivAt xi (deriv beta u * u + beta u * 1) u :=
          ((hbeta.differentiable (by simp) u).hasDerivAt).mul (hasDerivAt_id u)
        rw [hd.deriv]
        have hu1 : |u| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
        refine (abs_add_le _ _).trans ?_
        rw [abs_mul, mul_one, abs_of_nonneg hb.1]
        have := mul_le_mul (hbeta_d u) hu1 (abs_nonneg _) (by linarith)
        linarith [hb.2]
    exact ⟨b0, b1⟩
  let H : ℝ × ℝ → ℝ × ℝ := fun p =>
    (invX p.2 - xi p.1 * sinA p.2,
     PhiPer (invX p.2) + p.1 - xi p.1 * (1 - cosA p.2))
  have hH : ContDiff ℝ ∞ H := by
    refine ContDiff.prodMk ?_ ?_
    · exact (hinvX.comp contDiff_snd).sub ((hxi.comp contDiff_fst).mul (hsinA.comp contDiff_snd))
    · exact (((hPP.comp hinvX).comp contDiff_snd).add contDiff_fst).sub
        ((hxi.comp contDiff_fst).mul (contDiff_const.sub (hcosA.comp contDiff_snd)))
  have hH_per : ∀ u s, H (u, s + 2 * L) = ((H (u, s)).1 + 2 * LX, (H (u, s)).2) := by
    intro u s; refine Prod.ext (by simp [H, hinvX_per, hsinA_per]; ring) (by simp [H, hinvX_per, hPP_per, hcosA_per])
  have hH_zero : ∀ s, H (0, s) = (invX s, PhiPer (invX s)) := fun s => by simp [H, xi]
  have hH_gt1 : ∀ u > (1 : ℝ), ∀ s, H (u, s) = (invX s, PhiPer (invX s) + u) := fun u hu s => by
    simp [H, xi, hbeta_right u hu.le]
  -- Exact partial derivatives Hu and Hs for all (u, s)!
  have hHu : ∀ u s, fderiv ℝ H (u, s) (1, 0) =
      (-deriv xi u * sinA s, 1 - deriv xi u * (1 - cosA s)) := by
    intro u s
    have hc : HasDerivAt (fun t : ℝ => (t, s)) ((1, 0) : ℝ × ℝ) u :=
      (hasDerivAt_id u).prodMk (hasDerivAt_const u s)
    have hco : HasDerivAt (fun t => H (t, s)) (fderiv ℝ H (u, s) (1, 0)) u :=
      ((hH.differentiable (by simp) (u, s)).hasFDerivAt).comp_hasDerivAt u hc
    have hxid := (hxi.differentiable (by simp) u).hasDerivAt
    have hd1 : HasDerivAt (fun t => (H (t, s)).1) (-deriv xi u * sinA s) u := by
      have h0 : HasDerivAt (fun t => (H (t, s)).1) _ u :=
        (hasDerivAt_const u (invX s)).sub (hxid.mul_const (sinA s))
      convert h0 using 1; ring
    have hd2 : HasDerivAt (fun t => (H (t, s)).2) (1 - deriv xi u * (1 - cosA s)) u := by
      have h0 : HasDerivAt (fun t => (H (t, s)).2) _ u :=
        ((hasDerivAt_const u (PhiPer (invX s))).add (hasDerivAt_id u)).sub
          (hxid.mul_const (1 - cosA s))
      convert h0 using 1; ring
    exact hco.unique (hd1.prodMk hd2)
  have hHs : ∀ u s, fderiv ℝ H (u, s) (0, 1) =
      ((1 - xi u * kappaS s) * cosA s, (1 - xi u * kappaS s) * sinA s) := by
    intro u s
    have hc : HasDerivAt (fun t : ℝ => (u, t)) ((0, 1) : ℝ × ℝ) s :=
      (hasDerivAt_const s u).prodMk (hasDerivAt_id s)
    have hco : HasDerivAt (fun t => H (u, t)) (fderiv ℝ H (u, s) (0, 1)) s :=
      ((hH.differentiable (by simp) (u, s)).hasFDerivAt).comp_hasDerivAt s hc
    have hd1 : HasDerivAt (fun t => (H (u, t)).1) ((1 - xi u * kappaS s) * cosA s) s := by
      have h0 : HasDerivAt (fun t => (H (u, t)).1) _ s :=
        (hd_invX s).sub ((hd_sinA s).const_mul (xi u))
      convert h0 using 1; ring
    have hd2 : HasDerivAt (fun t => (H (u, t)).2) ((1 - xi u * kappaS s) * sinA s) s := by
      have hdc : HasDerivAt (fun t => 1 - cosA t) (0 - (-kappaS s * sinA s)) s :=
        (hasDerivAt_const s (1 : ℝ)).sub (hd_cosA s)
      have h0 : HasDerivAt (fun t => (H (u, t)).2) _ s :=
        ((hd_yS s).add_const u).sub (hdc.const_mul (xi u))
      convert h0 using 1; ring
    exact hco.unique (hd1.prodMk hd2)
  -- Collar pullback metric for u < 1/2: exact Fermi coordinates!
  have hH_collar : ∀ u < (1 / 2 : ℝ), ∀ s,
      let Hu := fderiv ℝ H (u, s) (1, 0)
      let Hs := fderiv ℝ H (u, s) (0, 1)
      Hu.1 ^ 2 + Hu.2 ^ 2 = 1 ∧
      Hu.1 * Hs.1 + Hu.2 * Hs.2 = 0 ∧
      Hs.1 ^ 2 + Hs.2 ^ 2 = (1 - u * kappaS s) ^ 2 := by
    intro u hu s
    have hxi_u : xi u = u := by simp [xi, hbeta_left u hu.le]
    have hdxi_u : deriv xi u = 1 := by
      have heq : xi =ᶠ[𝓝 u] id := by
        filter_upwards [isOpen_Iio.mem_nhds hu] with v hv; simp [xi, hbeta_left v hv.le]
      rw [heq.deriv_eq]; simp
    have huA := hunit_A s
    dsimp only
    rw [hHu, hHs, hxi_u, hdxi_u]
    refine ⟨?_, ?_, ?_⟩
    · linear_combination huA
    · ring
    · linear_combination (1 - u * kappaS s) ^ 2 * huA
  -- Small angle bounds: |sinA s| ≤ δ₀, 0 ≤ 1 - cosA s ≤ δ₀, 9/10 ≤ cosA s ≤ 1
  have hsinA_bd : ∀ s, |sinA s| ≤ δ₀ := fun s => by
    dsimp [sinA]; rw [abs_div, abs_of_pos (hspd_pos s)]
    exact (div_le_self (abs_nonneg _) (hspd_ge1 _)).trans (hPP_bd _).2.1
  have hcosA_bd : ∀ s, 0 ≤ 1 - cosA s ∧ 1 - cosA s ≤ δ₀ ∧ 9 / 10 ≤ cosA s := fun s => by
    have hc_le1 : cosA s ≤ 1 := div_le_one_of_le₀ (hspd_ge1 _) (hspd_pos s).le
    have hspd_le : spd (invX s) ≤ 1 + δ₀ := by
      dsimp [spd]; apply Real.sqrt_le_iff.mpr
      refine ⟨by linarith, ?_⟩
      have hb := (hPP_bd (invX s)).2.1
      nlinarith [sq_abs (deriv PhiPer (invX s)), abs_nonneg (deriv PhiPer (invX s))]
    have hc_lo : 1 - δ₀ ≤ cosA s := by
      dsimp [cosA]; rw [le_div_iff₀ (hspd_pos s)]
      nlinarith [mul_le_mul_of_nonneg_left hspd_le (show (0 : ℝ) ≤ 1 - δ₀ by linarith)]
    exact ⟨by linarith, by linarith, by linarith⟩
  -- Global Jacobian & quadratic-form bounds for all u > -1/2!
  have hH_jac : ∀ u > (-1 / 2 : ℝ), ∀ s,
      let Hu := fderiv ℝ H (u, s) (1, 0)
      let Hs := fderiv ℝ H (u, s) (0, 1)
      1 / 2 ≤ Hs.1 * Hu.2 - Hu.1 * Hs.2 ∧
      (∀ du ds : ℝ,
        (1 / 4) * (du ^ 2 + ds ^ 2) ≤ (du * Hu.1 + ds * Hs.1) ^ 2 + (du * Hu.2 + ds * Hs.2) ^ 2 ∧
        (du * Hu.1 + ds * Hs.1) ^ 2 + (du * Hu.2 + ds * Hs.2) ^ 2 ≤ 4 * (du ^ 2 + ds ^ 2)) := by
    clear hH_collar hH_gt1 hH_zero hH_per hH hd_sinA hd_cosA hd_spdS hd_yS hd_invX hunit_A
      hsinA_per hcosA_per hkappaS_per hddPP_per hdPP_per hkappaS hsinA hcosA hinvX_per hinvX_hd
      hright hleft hinvX harcS_per harcS_period_val harcS harcS_hd hspd_per hspd hPP'' hPP'
      hPP_eq hPP_np hPP_per hPP hΔ_bounds hΦ'_cont hΦ_bd hΦ_supp hΦ hbeta_d hbeta_right hbeta_left
    intro u hu s
    obtain ⟨hxi0, hxi1⟩ := hxi_bd u hu
    have hsb := hsinA_bd s
    have ⟨hc0, hc1, hc9⟩ := hcosA_bd s
    have hkb := hkappaS_bd s
    -- |Hu - (0, 1)| ≤ 1/20, |1 - xi*kappaS - 1| ≤ 1/1000, so |Hs - (1, 0)| ≤ 1/10!
    have hHu1 : |(-deriv xi u * sinA s)| ≤ 1 / 20 := by
      rw [abs_mul, abs_neg]
      calc |deriv xi u| * |sinA s| ≤ (2 * S + 1) * δ₀ :=
            mul_le_mul hxi1 hsb (abs_nonneg _) (by linarith)
        _ ≤ 1 / 20 := by linarith
    have hHu2 : |deriv xi u * (1 - cosA s)| ≤ 1 / 20 := by
      rw [abs_mul, abs_of_nonneg hc0]
      calc |deriv xi u| * (1 - cosA s) ≤ (2 * S + 1) * δ₀ :=
            mul_le_mul hxi1 hc1 hc0 (by linarith)
        _ ≤ 1 / 20 := by linarith
    have hxik : |xi u * kappaS s| ≤ 1 / 1000 := by
      rw [abs_mul]
      exact (mul_le_mul hxi0 hkb (abs_nonneg _) zero_le_one).trans (by linarith)
    have hfac : 99 / 100 ≤ 1 - xi u * kappaS s ∧ 1 - xi u * kappaS s ≤ 101 / 100 :=
      ⟨by linarith [(abs_le.mp hxik).2], by linarith [(abs_le.mp hxik).1]⟩
    dsimp only; rw [hHu, hHs]
    have hu1_b := abs_le.mp hHu1
    have hu2_b := abs_le.mp hHu2
    have hsb' := abs_le.mp hsb
    have hHs1_lo : 4 / 5 ≤ (1 - xi u * kappaS s) * cosA s := by nlinarith
    have hHs1_hi : (1 - xi u * kappaS s) * cosA s ≤ 11 / 10 := by nlinarith
    have hHs2_bd : |(1 - xi u * kappaS s) * sinA s| ≤ 1 / 500 := by
      rw [abs_mul, abs_of_pos (by linarith)]
      calc (1 - xi u * kappaS s) * |sinA s| ≤ (101 / 100) * (1 / 1000) :=
            mul_le_mul hfac.2 (hsb.trans hδ0_small) (abs_nonneg _) (by norm_num)
        _ ≤ 1 / 500 := by norm_num
    exact quad_form_near_id hHu1 (by simpa using hHu2) hHs1_lo hHs1_hi hHs2_bd
  have hH_above : ∀ u ≥ (0 : ℝ), ∀ s, PhiPer (H (u, s)).1 ≤ (H (u, s)).2 ∧
      ((H (u, s)).2 = PhiPer (H (u, s)).1 ↔ u = 0) ∧
      (1 / 2) * u ≤ (H (u, s)).2 - PhiPer (H (u, s)).1 := fun u hu s =>
    (outer_sign_bounds hPP hδ0_pos hδ0_small (fun x => (hPP_bd x).2.1)
      (hsinA_bd s) (hcosA_bd s).1 (hcosA_bd s).2.1 (hcosA_bd s).2.2).1 hu
      (mul_nonneg (hbeta_Icc u).1 hu) (mul_le_of_le_one_left hu (hbeta_Icc u).2)
  have hH_below : ∀ u ∈ Ioo (-1 / 2 : ℝ) 0, ∀ s, (H (u, s)).2 < PhiPer (H (u, s)).1 :=
    fun u hu s =>
      (outer_sign_bounds hPP hδ0_pos hδ0_small (fun x => (hPP_bd x).2.1)
        (hsinA_bd s) (hcosA_bd s).1 (hcosA_bd s).2.1 (hcosA_bd s).2.2).2 hu.2
        (by dsimp [xi]; rw [hbeta_left u (by linarith [hu.2]), one_mul])
  have hHs1_all : ∀ u > (-1 / 2 : ℝ), ∀ s,
      4 / 5 ≤ (fderiv ℝ H (u, s) (0, 1)).1 ∧ (fderiv ℝ H (u, s) (0, 1)).1 ≤ 6 / 5 := by
    intro u hu s
    rw [hHs]
    have hxik : |xi u * kappaS s| ≤ 1 / 1000 := by
      rw [abs_mul]
      exact (mul_le_mul (hxi_bd u hu).1 (hkappaS_bd s) (abs_nonneg _) zero_le_one).trans
        (by linarith [hδ0_small])
    have h1 := (abs_le.mp hxik).1
    have h2 := (abs_le.mp hxik).2
    have hc9 := (hcosA_bd s).2.2
    have hc1 := (hcosA_bd s).1
    exact ⟨by nlinarith, by nlinarith⟩
  have hH_bij : ∀ P : ℝ × ℝ, PhiPer P.1 ≤ P.2 →
      ∃ us : ℝ × ℝ, 0 ≤ us.1 ∧ H us = P ∧
        ∀ us' : ℝ × ℝ, 0 ≤ us'.1 → H us' = P → us' = us :=
    outer_map_bijective PhiPer arcS invX H hleft hH hH_zero hH_gt1 hHs1_all
      (fun u hu s => (hH_jac u hu s).1)
  refine ⟨eps, LX, PhiPer, arcS, invX, kappaS, H,
    heps, hLX, hPP, hPP_per, hPP_np,
    fun X hX => hPP_eq X ⟨hX.1.le, by linarith [hX.2]⟩,
    fun X => ⟨(hPP_bd X).1.trans hδ0_cap, (hPP_bd X).2.1.trans hδ0_cap⟩,
    harcS, hinvX, hleft, hright, hinvX_per,
    hkappaS, hkappaS_per, fun s => (hkappaS_bd s).trans hδ0_cap,
    hH, hH_per, hH_zero, hH_gt1, hH_collar, hH_jac, hH_above, hH_below, hH_bij⟩

noncomputable def mk2 (a b : ℝ) : Euc 2 :=
  (WithLp.equiv 2 (Fin 2 → ℝ)).symm ![a, b]

@[simp] lemma mk2_zero (a b : ℝ) : mk2 a b 0 = a := rfl
@[simp] lemma mk2_one (a b : ℝ) : mk2 a b 1 = b := rfl

lemma euc2_ext {u v : Euc 2} (h0 : u 0 = v 0) (h1 : u 1 = v 1) : u = v := by
  ext i; fin_cases i <;> assumption

@[simp] lemma mk2_add (a1 b1 a2 b2 : ℝ) :
    mk2 (a1 + a2) (b1 + b2) = mk2 a1 b1 + mk2 a2 b2 :=
  euc2_ext rfl rfl

@[simp] lemma mk2_smul (c a b : ℝ) :
    mk2 (c * a) (c * b) = c • mk2 a b :=
  euc2_ext rfl rfl

lemma mk2_eta (v : Euc 2) : mk2 (v 0) (v 1) = v :=
  euc2_ext rfl rfl

lemma contDiff_coord (i : Fin 2) : ContDiff ℝ ∞ (fun p : Euc 2 => p i) :=
  (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff

lemma contDiff_mk2 {α : Type*} [NormedAddCommGroup α] [NormedSpace ℝ α]
    {n : WithTop ℕ∞} {f g : α → ℝ} (hf : ContDiff ℝ n f) (hg : ContDiff ℝ n g) :
    ContDiff ℝ n (fun x => mk2 (f x) (g x)) := by
  have heq : (fun x => mk2 (f x) (g x)) =
      fun x => f x • EuclideanSpace.single 0 (1 : ℝ) + g x • EuclideanSpace.single 1 (1 : ℝ) := by
    ext x i; fin_cases i <;> simp [mk2]
  rw [heq]
  exact (hf.smul contDiff_const).add (hg.smul contDiff_const)

lemma contDiffAt_mk2 {α : Type*} [NormedAddCommGroup α] [NormedSpace ℝ α]
    {n : WithTop ℕ∞} {f g : α → ℝ} {x₀ : α}
    (hf : ContDiffAt ℝ n f x₀) (hg : ContDiffAt ℝ n g x₀) :
    ContDiffAt ℝ n (fun x => mk2 (f x) (g x)) x₀ := by
  have heq : (fun x => mk2 (f x) (g x)) =
      fun x => f x • EuclideanSpace.single 0 (1 : ℝ) + g x • EuclideanSpace.single 1 (1 : ℝ) := by
    ext x i; fin_cases i <;> simp [mk2]
  rw [heq]
  exact (hf.smul contDiffAt_const).add (hg.smul contDiffAt_const)

lemma norm_sq_euc2 (v : Euc 2) : ‖v‖ ^ 2 = v 0 ^ 2 + v 1 ^ 2 := by
  rw [EuclideanSpace.norm_eq, Real.sq_sqrt (by positivity), Fin.sum_univ_two]
  simp [Real.norm_eq_abs, sq_abs]

lemma inner_euc2 (u v : Euc 2) : @inner ℝ (Euc 2) _ u v = u 0 * v 0 + u 1 * v 1 := by
  simp [PiLp.inner_apply, Fin.sum_univ_two, mul_comm]

lemma fderiv_euc2_apply (f : Euc 2 → ℝ) (p v : Euc 2) :
    fderiv ℝ f p v =
      v 0 * fderiv ℝ f p (mk2 1 0) + v 1 * fderiv ℝ f p (mk2 0 1) := by
  have hv : v = v 0 • mk2 1 0 + v 1 • mk2 0 1 := euc2_ext (by simp) (by simp)
  conv_lhs => rw [hv]
  rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]

/-- Smooth radial cutoff on `Euc 2` equal to `1` on `closedBall p₀ (ρ / 2)` and `0` outside
`ball p₀ ρ`. -/
noncomputable def radialCutoff (p₀ : Euc 2) (ρ : ℝ) (q : Euc 2) : ℝ :=
  let s : ℝ → ℝ := fun t => expNegInvGlue t / (expNegInvGlue t + expNegInvGlue (1 - t))
  1 - s (4 * ((q 0 - p₀ 0) ^ 2 + (q 1 - p₀ 1) ^ 2) / ρ ^ 2 - 1)

lemma contDiff_radialCutoff (p₀ : Euc 2) (ρ : ℝ) :
    ContDiff ℝ ∞ (radialCutoff p₀ ρ) := by
  have hden : ∀ t : ℝ, expNegInvGlue t + expNegInvGlue (1 - t) ≠ 0 := fun t => by
    by_cases ht : 0 < t
    · exact (add_pos_of_pos_of_nonneg (expNegInvGlue.pos_of_pos ht)
        (expNegInvGlue.nonneg _)).ne'
    · exact (add_pos_of_nonneg_of_pos (expNegInvGlue.nonneg _)
        (expNegInvGlue.pos_of_pos (by linarith))).ne'
  have hs : ContDiff ℝ ∞
      (fun t => expNegInvGlue t / (expNegInvGlue t + expNegInvGlue (1 - t))) :=
    expNegInvGlue.contDiff.div
      (expNegInvGlue.contDiff.add (expNegInvGlue.contDiff.comp (by fun_prop))) hden
  have harg : ContDiff ℝ ∞
      (fun q : Euc 2 => 4 * ((q 0 - p₀ 0) ^ 2 + (q 1 - p₀ 1) ^ 2) / ρ ^ 2 - 1) := by
    have c0 := contDiff_coord 0
    have c1 := contDiff_coord 1
    exact (((contDiff_const.mul (((c0.sub contDiff_const).pow 2).add
      ((c1.sub contDiff_const).pow 2))).div_const (ρ ^ 2)).sub contDiff_const)
  exact contDiff_const.sub (hs.comp harg)

lemma radialCutoff_eq_one {p₀ q : Euc 2} {ρ : ℝ} (hρ : 0 < ρ) (hq : ‖q - p₀‖ ≤ ρ / 2) :
    radialCutoff p₀ ρ q = 1 := by
  have hsq : (q 0 - p₀ 0) ^ 2 + (q 1 - p₀ 1) ^ 2 ≤ (ρ / 2) ^ 2 := by
    have hn : ‖q - p₀‖ ^ 2 = (q 0 - p₀ 0) ^ 2 + (q 1 - p₀ 1) ^ 2 := by
      simpa using norm_sq_euc2 (q - p₀)
    rw [← hn]; nlinarith [norm_nonneg (q - p₀)]
  have ht : 4 * ((q 0 - p₀ 0) ^ 2 + (q 1 - p₀ 1) ^ 2) / ρ ^ 2 - 1 ≤ 0 := by
    rw [sub_nonpos, div_le_one (sq_pos_of_pos hρ)]; linarith
  simp [radialCutoff, expNegInvGlue.zero_of_nonpos ht]

lemma radialCutoff_eq_zero {p₀ q : Euc 2} {ρ : ℝ} (hρ : 0 < ρ) (hq : (4 / 5) * ρ ≤ ‖q - p₀‖) :
    radialCutoff p₀ ρ q = 0 := by
  have hsq : ((4 / 5) * ρ) ^ 2 ≤ (q 0 - p₀ 0) ^ 2 + (q 1 - p₀ 1) ^ 2 := by
    have hn : ‖q - p₀‖ ^ 2 = (q 0 - p₀ 0) ^ 2 + (q 1 - p₀ 1) ^ 2 := by
      simpa using norm_sq_euc2 (q - p₀)
    rw [← hn]; nlinarith
  have ht : 1 ≤ 4 * ((q 0 - p₀ 0) ^ 2 + (q 1 - p₀ 1) ^ 2) / ρ ^ 2 - 1 := by
    have : 2 ≤ 4 * ((q 0 - p₀ 0) ^ 2 + (q 1 - p₀ 1) ^ 2) / ρ ^ 2 := by
      rw [le_div_iff₀ (sq_pos_of_pos hρ)]; nlinarith [sq_pos_of_pos hρ]
    linarith
  have h1t : 1 - (4 * ((q 0 - p₀ 0) ^ 2 + (q 1 - p₀ 1) ^ 2) / ρ ^ 2 - 1) ≤ 0 := by linarith
  have hpos : 0 < expNegInvGlue (4 * ((q 0 - p₀ 0) ^ 2 + (q 1 - p₀ 1) ^ 2) / ρ ^ 2 - 1) :=
    expNegInvGlue.pos_of_pos (by linarith)
  simp [radialCutoff, expNegInvGlue.zero_of_nonpos h1t, div_self hpos.ne']

/-! ### Bilinear forms, Christoffel Levi-Civita connection, and curvature on `Euc 2` -/

/-- Bilinear form on `Euc 2` defined by a `2 × 2` coefficient function. -/
def qForm (A : Fin 2 → Fin 2 → ℝ) (u v : Euc 2) : ℝ :=
  ∑ i : Fin 2, ∑ j : Fin 2, A i j * u i * v j

/-- A smooth (`C^∞`) Riemannian metric tensor on `Euc 2`. -/
structure SmoothMetric2 where
  G : Euc 2 → Fin 2 → Fin 2 → ℝ
  smooth : ∀ i j, ContDiff ℝ ∞ (fun p => G p i j)
  symm : ∀ p i j, G p i j = G p j i
  pos : ∀ p (v : Euc 2), v ≠ 0 → 0 < qForm (G p) v v

lemma qForm_expand (A : Fin 2 → Fin 2 → ℝ) (u v : Euc 2) :
    qForm A u v =
      A 0 0 * u 0 * v 0 + A 0 1 * u 0 * v 1 + A 1 0 * u 1 * v 0 + A 1 1 * u 1 * v 1 := by
  simp [qForm, Fin.sum_univ_two]; ring

lemma SmoothMetric2.qForm_symm (m : SmoothMetric2) (p : Euc 2) (u v : Euc 2) :
    qForm (m.G p) u v = qForm (m.G p) v u := by
  rw [qForm_expand, qForm_expand, m.symm p 0 1]; ring

lemma SmoothMetric2.qForm_nonneg (m : SmoothMetric2) (p v : Euc 2) :
    0 ≤ qForm (m.G p) v v := by
  by_cases hv : v = 0
  · subst hv; simp [qForm]
  · exact (m.pos p v hv).le

/-- Linear bilinear map packaging `qForm (m.G p)`. -/
noncomputable def SmoothMetric2.bilin (m : SmoothMetric2) (p : Euc 2) :
    Euc 2 →ₗ[ℝ] Euc 2 →ₗ[ℝ] ℝ where
  toFun u :=
    { toFun := fun v => qForm (m.G p) u v
      map_add' := fun v w => by simp [qForm_expand]; ring
      map_smul' := fun c v => by simp [qForm_expand]; ring }
  map_add' u w := by ext v; simp [qForm_expand]; ring
  map_smul' c u := by ext v; simp [qForm_expand]; ring

lemma SmoothMetric2.det_pos (m : SmoothMetric2) (p : Euc 2) :
    0 < m.G p 0 0 * m.G p 1 1 - m.G p 0 1 ^ 2 := by
  have h00 : 0 < m.G p 0 0 := by
    have := m.pos p (mk2 1 0) (fun h => one_ne_zero (α := ℝ) (by simpa using congr_arg (fun v : Euc 2 => v 0) h))
    simpa [qForm_expand] using this
  let v := mk2 (-m.G p 0 1) (m.G p 0 0)
  have hv : v ≠ 0 := fun h => h00.ne' (by simpa [v] using congr_arg (fun w => w 1) h)
  have hq := m.pos p v hv
  rw [qForm_expand, m.symm p 1 0] at hq
  simp only [v, mk2_zero, mk2_one] at hq
  nlinarith

/-- Inverse matrix of `m.G p`. -/
noncomputable def SmoothMetric2.Ginv (m : SmoothMetric2) (p : Euc 2) (i j : Fin 2) : ℝ :=
  let d := m.G p 0 0 * m.G p 1 1 - m.G p 0 1 ^ 2
  match i, j with
  | 0, 0 => m.G p 1 1 / d
  | 0, 1 => -m.G p 0 1 / d
  | 1, 0 => -m.G p 1 0 / d
  | 1, 1 => m.G p 0 0 / d

lemma SmoothMetric2.smooth_Ginv (m : SmoothMetric2) (i j : Fin 2) :
    ContDiff ℝ ∞ (fun p => m.Ginv p i j) := by
  have hd : ContDiff ℝ ∞ (fun p => m.G p 0 0 * m.G p 1 1 - m.G p 0 1 ^ 2) :=
    ((m.smooth 0 0).mul (m.smooth 1 1)).sub ((m.smooth 0 1).pow 2)
  have hd_ne : ∀ p, m.G p 0 0 * m.G p 1 1 - m.G p 0 1 ^ 2 ≠ 0 := fun p => (m.det_pos p).ne'
  fin_cases i <;> fin_cases j
  · exact (m.smooth 1 1).div hd hd_ne
  · exact (m.smooth 0 1).neg.div hd hd_ne
  · exact (m.smooth 1 0).neg.div hd hd_ne
  · exact (m.smooth 0 0).div hd hd_ne

lemma SmoothMetric2.mul_Ginv (m : SmoothMetric2) (p : Euc 2) (k a : Fin 2) :
    ∑ l : Fin 2, m.G p k l * m.Ginv p l a = if k = a then 1 else 0 := by
  have hd : m.G p 0 0 * m.G p 1 1 - m.G p 0 1 ^ 2 ≠ 0 := (m.det_pos p).ne'
  have hs : m.G p 1 0 = m.G p 0 1 := m.symm p 1 0
  fin_cases k <;> fin_cases a <;>
    simp [SmoothMetric2.Ginv, Fin.sum_univ_two, hs] <;> field_simp <;> ring

/-- Coordinate partial derivative on `Euc 2`. -/
noncomputable def pderiv (f : Euc 2 → ℝ) (i : Fin 2) (p : Euc 2) : ℝ :=
  fderiv ℝ f p (EuclideanSpace.single i 1)

lemma contDiff_pderiv {f : Euc 2 → ℝ} (hf : ContDiff ℝ ∞ f) (i : Fin 2) :
    ContDiff ℝ ∞ (pderiv f i) :=
  (hf.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const

lemma pderiv_comm {f : Euc 2 → ℝ} (hf : ContDiff ℝ ∞ f) (i j : Fin 2) (p : Euc 2) :
    pderiv (pderiv f j) i p = pderiv (pderiv f i) j p := by
  have h2 : ContDiff ℝ 2 f := hf.of_le (WithTop.coe_le_coe.mpr le_top)
  have hsymm := (h2.contDiffAt (x := p)).isSymmSndFDerivAt (by simp)
  have heval : ∀ a b : Fin 2, pderiv (pderiv f b) a p =
      fderiv ℝ (fderiv ℝ f) p (EuclideanSpace.single a 1) (EuclideanSpace.single b 1) := by
    intro a b
    have hff : DifferentiableAt ℝ (fderiv ℝ f) p :=
      (hf.fderiv_right (m := ∞) (by simp)).differentiable (by simp) p
    have happ := ((ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single b 1)).hasFDerivAt).comp p
      hff.hasFDerivAt
    exact congr_arg (fun L => L (EuclideanSpace.single a 1)) happ.fderiv
  rw [heval i j, heval j i]
  exact hsymm.eq (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)

lemma fderiv_eq_sum_pderiv (f : Euc 2 → ℝ) (p v : Euc 2) :
    fderiv ℝ f p v = ∑ i : Fin 2, v i * pderiv f i p := by
  have hv : v = ∑ i : Fin 2, v i • EuclideanSpace.single i (1 : ℝ) := by
    ext k; simp [Fin.sum_univ_two]; fin_cases k <;> simp
  conv_lhs => rw [hv]
  simp [pderiv, map_smul, smul_eq_mul]

/-- Christoffel symbols `Γ^l_{ij}(p)` of `m`. -/
noncomputable def SmoothMetric2.chris (m : SmoothMetric2) (p : Euc 2) (l i j : Fin 2) : ℝ :=
  (1 / 2) * ∑ a : Fin 2, m.Ginv p l a *
    (pderiv (fun q => m.G q j a) i p + pderiv (fun q => m.G q i a) j p -
      pderiv (fun q => m.G q i j) a p)

lemma SmoothMetric2.smooth_chris (m : SmoothMetric2) (l i j : Fin 2) :
    ContDiff ℝ ∞ (fun p => m.chris p l i j) :=
  contDiff_const.mul <| ContDiff.sum fun a _ =>
    (m.smooth_Ginv l a).mul
      (((contDiff_pderiv (m.smooth j a) i).add (contDiff_pderiv (m.smooth i a) j)).sub
        (contDiff_pderiv (m.smooth i j) a))

lemma SmoothMetric2.chris_symm (m : SmoothMetric2) (p : Euc 2) (l i j : Fin 2) :
    m.chris p l i j = m.chris p l j i := by
  unfold SmoothMetric2.chris
  congr 1; refine Finset.sum_congr rfl fun a _ => ?_
  have hij : (fun q => m.G q i j) = fun q => m.G q j i := funext fun q => m.symm q i j
  rw [hij]; ring

lemma SmoothMetric2.chris_lower (m : SmoothMetric2) (p : Euc 2) (k i j : Fin 2) :
    ∑ l : Fin 2, m.G p k l * m.chris p l i j =
      (1 / 2) * (pderiv (fun q => m.G q j k) i p + pderiv (fun q => m.G q i k) j p -
        pderiv (fun q => m.G q i j) k p) := by
  have hsum : ∑ l : Fin 2, m.G p k l * m.chris p l i j =
      (1 / 2) * ∑ a : Fin 2, (∑ l : Fin 2, m.G p k l * m.Ginv p l a) *
        (pderiv (fun q => m.G q j a) i p + pderiv (fun q => m.G q i a) j p -
          pderiv (fun q => m.G q i j) a p) := by
    simp [SmoothMetric2.chris, Fin.sum_univ_two]; ring
  rw [hsum]
  simp [m.mul_Ginv p k]

/-- Directional derivative on `Euc 2`. -/
noncomputable def dirEuc (X : Euc 2 → Euc 2) (f : Euc 2 → ℝ) (p : Euc 2) : ℝ :=
  fderiv ℝ f p (X p)

lemma contDiff_dirEuc {X : Euc 2 → Euc 2} {f : Euc 2 → ℝ}
    (hX : ContDiff ℝ ∞ X) (hf : ContDiff ℝ ∞ f) :
    ContDiff ℝ ∞ (dirEuc X f) :=
  (hf.fderiv_right (m := ∞) (by simp)).clm_apply hX

/-- Covariant derivative `∇_X Y` on `Euc 2`. -/
noncomputable def SmoothMetric2.cov (m : SmoothMetric2) (X Y : Euc 2 → Euc 2) (p : Euc 2) :
    Euc 2 :=
  (WithLp.equiv 2 (Fin 2 → ℝ)).symm fun l =>
    fderiv ℝ (fun q => Y q l) p (X p) +
      ∑ i : Fin 2, ∑ j : Fin 2, X p i * Y p j * m.chris p l i j

@[simp] lemma SmoothMetric2.cov_apply (m : SmoothMetric2) (X Y : Euc 2 → Euc 2)
    (p : Euc 2) (l : Fin 2) :
    m.cov X Y p l = fderiv ℝ (fun q => Y q l) p (X p) +
      ∑ i : Fin 2, ∑ j : Fin 2, X p i * Y p j * m.chris p l i j := rfl

lemma SmoothMetric2.cov_smooth (m : SmoothMetric2) {X Y : Euc 2 → Euc 2}
    (hX : ContDiff ℝ ∞ X) (hY : ContDiff ℝ ∞ Y) :
    ContDiff ℝ ∞ (m.cov X Y) := by
  have coord : ∀ l : Fin 2, ContDiff ℝ ∞ (fun p => m.cov X Y p l) := fun l => by
    have hYl : ContDiff ℝ ∞ (fun q => Y q l) := (contDiff_coord l).comp hY
    refine (contDiff_dirEuc hX hYl).add ?_
    exact ContDiff.sum fun i _ => ContDiff.sum fun j _ =>
      (((contDiff_coord i).comp hX).mul ((contDiff_coord j).comp hY)).mul (m.smooth_chris l i j)
  have heq : m.cov X Y = fun p => mk2 (m.cov X Y p 0) (m.cov X Y p 1) :=
    funext fun p => (mk2_eta _).symm
  rw [heq]; exact contDiff_mk2 (coord 0) (coord 1)

lemma SmoothMetric2.cov_congr (m : SmoothMetric2) {X₁ X₂ Y₁ Y₂ : Euc 2 → Euc 2} {p : Euc 2}
    (hX : X₁ p = X₂ p) (hY : Y₁ =ᶠ[𝓝 p] Y₂) :
    m.cov X₁ Y₁ p = m.cov X₂ Y₂ p := by
  have hYp : Y₁ p = Y₂ p := hY.self_of_nhds
  ext l
  have hYl : (fun q => Y₁ q l) =ᶠ[𝓝 p] (fun q => Y₂ q l) :=
    hY.mono fun q hq => congr_arg (fun v => v l) hq
  simp [SmoothMetric2.cov_apply, hX, hYp, hYl.fderiv_eq]

lemma SmoothMetric2.cov_add_left (m : SmoothMetric2) (X₁ X₂ Y : Euc 2 → Euc 2) :
    m.cov (X₁ + X₂) Y = m.cov X₁ Y + m.cov X₂ Y := by
  ext p l; simp [SmoothMetric2.cov_apply, Fin.sum_univ_two]; ring

lemma SmoothMetric2.cov_smul_left (m : SmoothMetric2) (f : Euc 2 → ℝ) (X Y : Euc 2 → Euc 2)
    (p : Euc 2) :
    m.cov (fun q => f q • X q) Y p = f p • m.cov X Y p := by
  ext l; simp [SmoothMetric2.cov_apply, Fin.sum_univ_two]; ring

lemma SmoothMetric2.cov_add_right (m : SmoothMetric2) (X : Euc 2 → Euc 2) {Y₁ Y₂ : Euc 2 → Euc 2}
    (hY₁ : ContDiff ℝ ∞ Y₁) (hY₂ : ContDiff ℝ ∞ Y₂) :
    m.cov X (Y₁ + Y₂) = m.cov X Y₁ + m.cov X Y₂ := by
  ext p l
  have d1 : DifferentiableAt ℝ (fun q => Y₁ q l) p :=
    ((contDiff_coord l).comp hY₁).differentiable (by simp) p
  have d2 : DifferentiableAt ℝ (fun q => Y₂ q l) p :=
    ((contDiff_coord l).comp hY₂).differentiable (by simp) p
  have hfd : fderiv ℝ (fun q => Y₁ q l + Y₂ q l) p =
      fderiv ℝ (fun q => Y₁ q l) p + fderiv ℝ (fun q => Y₂ q l) p := fderiv_add d1 d2
  simp only [SmoothMetric2.cov_apply, Pi.add_apply, PiLp.add_apply, hfd,
    add_apply, Fin.sum_univ_two]
  ring

lemma SmoothMetric2.cov_leibniz (m : SmoothMetric2) {f : Euc 2 → ℝ} (X : Euc 2 → Euc 2)
    {Y : Euc 2 → Euc 2} (hf : ContDiff ℝ ∞ f) (hY : ContDiff ℝ ∞ Y) (p : Euc 2) :
    m.cov X (fun q => f q • Y q) p = dirEuc X f p • Y p + f p • m.cov X Y p := by
  ext l
  have df : DifferentiableAt ℝ f p := hf.differentiable (by simp) p
  have dY : DifferentiableAt ℝ (fun q => Y q l) p :=
    ((contDiff_coord l).comp hY).differentiable (by simp) p
  have hfd : fderiv ℝ (fun q => f q * Y q l) p (X p) =
      f p * fderiv ℝ (fun q => Y q l) p (X p) + Y p l * fderiv ℝ f p (X p) := by
    have := (df.hasFDerivAt.mul dY.hasFDerivAt).fderiv
    change fderiv ℝ (f * fun q => Y q l) p (X p) = _
    rw [this]; simp
  simp only [SmoothMetric2.cov_apply, PiLp.add_apply, PiLp.smul_apply,
    smul_eq_mul, hfd, dirEuc, Fin.sum_univ_two]
  ring

lemma SmoothMetric2.metric_compat (m : SmoothMetric2) {X Y Z : Euc 2 → Euc 2}
    (hY : ContDiff ℝ ∞ Y) (hZ : ContDiff ℝ ∞ Z) (p : Euc 2) :
    dirEuc X (fun q => qForm (m.G q) (Y q) (Z q)) p =
      qForm (m.G p) (m.cov X Y p) (Z p) + qForm (m.G p) (Y p) (m.cov X Z p) := by
  have dG : ∀ j k, DifferentiableAt ℝ (fun q => m.G q j k) p := fun j k =>
    (m.smooth j k).differentiable (by simp) p
  have dY : ∀ j, DifferentiableAt ℝ (fun q => Y q j) p := fun j =>
    ((contDiff_coord j).comp hY).differentiable (by simp) p
  have dZ : ∀ k, DifferentiableAt ℝ (fun q => Z q k) p := fun k =>
    ((contDiff_coord k).comp hZ).differentiable (by simp) p
  have hterm : ∀ j k : Fin 2,
      HasFDerivAt (fun q => m.G q j k * Y q j * Z q k)
        (((m.G p j k * Y p j) • fderiv ℝ (fun q => Z q k) p +
          Z p k • (m.G p j k • fderiv ℝ (fun q => Y q j) p +
            Y p j • fderiv ℝ (fun q => m.G q j k) p))) p := fun j k => by
    have h12 := (dG j k).hasFDerivAt.mul (dY j).hasFDerivAt
    have h123 := h12.mul (dZ k).hasFDerivAt
    exact h123.congr_fderiv (ContinuousLinearMap.ext fun v => by
      simp only [add_apply, smul_apply, smul_eq_mul]
      change (m.G p j k * Y p j) * fderiv ℝ (fun q => Z q k) p v + Z p k * (m.G p j k * fderiv ℝ (fun q => Y q j) p v + Y p j * fderiv ℝ (fun q => m.G q j k) p v) = _; ring)
  have hsum := HasFDerivAt.sum (u := (Finset.univ : Finset (Fin 2))) fun j _ =>
    HasFDerivAt.sum (u := (Finset.univ : Finset (Fin 2))) fun k _ => hterm j k
  have hlhs : dirEuc X (fun q => qForm (m.G q) (Y q) (Z q)) p =
      (∑ j : Fin 2, ∑ k : Fin 2, m.G p j k * fderiv ℝ (fun q => Y q j) p (X p) * Z p k) +
      (∑ j : Fin 2, ∑ k : Fin 2, m.G p j k * Y p j * fderiv ℝ (fun q => Z q k) p (X p)) +
      (∑ i : Fin 2, ∑ j : Fin 2, ∑ k : Fin 2,
        X p i * Y p j * Z p k * pderiv (fun q => m.G q j k) i p) := by
    have hfsum : fderiv ℝ (fun q => qForm (m.G q) (Y q) (Z q)) p = _ := hsum.fderiv
    unfold dirEuc; rw [hfsum]
    simp only [FunLike.coe_sum, Finset.sum_apply, add_apply,
      smul_apply, smul_eq_mul]
    have hpd : ∀ j k : Fin 2, fderiv ℝ (fun q => m.G q j k) p (X p) =
        ∑ i : Fin 2, X p i * pderiv (fun q => m.G q j k) i p :=
      fun j k => fderiv_eq_sum_pderiv _ p (X p)
    simp only [hpd, Fin.sum_univ_two]; ring
  have hcompat : ∀ i j k : Fin 2,
      (∑ l : Fin 2, m.G p k l * m.chris p l i j) +
      (∑ l : Fin 2, m.G p j l * m.chris p l i k) =
      pderiv (fun q => m.G q j k) i p := fun i j k => by
    rw [m.chris_lower, m.chris_lower]
    have hjk : (fun q => m.G q k j) = fun q => m.G q j k := funext fun q => m.symm q k j
    rw [hjk]; ring
  have hrhs : qForm (m.G p) (m.cov X Y p) (Z p) + qForm (m.G p) (Y p) (m.cov X Z p) =
      (∑ j : Fin 2, ∑ k : Fin 2, m.G p j k * fderiv ℝ (fun q => Y q j) p (X p) * Z p k) +
      (∑ j : Fin 2, ∑ k : Fin 2, m.G p j k * Y p j * fderiv ℝ (fun q => Z q k) p (X p)) +
      (∑ i : Fin 2, ∑ j : Fin 2, ∑ k : Fin 2, X p i * Y p j * Z p k *
        ((∑ l : Fin 2, m.G p k l * m.chris p l i j) +
          (∑ l : Fin 2, m.G p j l * m.chris p l i k))) := by
    have hs01 := m.symm p 1 0
    simp only [qForm, SmoothMetric2.cov_apply, Fin.sum_univ_two, hs01]; ring
  rw [hlhs, hrhs]; simp only [hcompat]

lemma SmoothMetric2.torsion_free (m : SmoothMetric2) {X Y : Euc 2 → Euc 2} {f : Euc 2 → ℝ}
    (hX : ContDiff ℝ ∞ X) (hY : ContDiff ℝ ∞ Y) (hf : ContDiff ℝ ∞ f) (p : Euc 2) :
    dirEuc (m.cov X Y - m.cov Y X) f p =
      dirEuc X (dirEuc Y f) p - dirEuc Y (dirEuc X f) p := by
  have df : ∀ q, DifferentiableAt ℝ f q := fun q => hf.differentiable (by simp) q
  have hdir : ∀ (A B : Euc 2 → Euc 2), ContDiff ℝ ∞ B →
      dirEuc A (dirEuc B f) p =
        (∑ j : Fin 2, fderiv ℝ (fun q => B q j) p (A p) * pderiv f j p) +
        (∑ i : Fin 2, ∑ j : Fin 2, A p i * B p j * pderiv (pderiv f j) i p) := by
    intro A B hB
    have heq : dirEuc B f = fun q => ∑ j : Fin 2, B q j * pderiv f j q :=
      funext fun q => fderiv_eq_sum_pderiv f q (B q)
    have hterm : ∀ j : Fin 2, HasFDerivAt (fun q => B q j * pderiv f j q)
        (B p j • fderiv ℝ (pderiv f j) p + pderiv f j p • fderiv ℝ (fun q => B q j) p) p :=
      fun j => (((contDiff_coord j).comp hB).differentiable (by simp) p).hasFDerivAt.mul
        ((contDiff_pderiv hf j).differentiable (by simp) p).hasFDerivAt
    have hts := (hterm 0).add (hterm 1)
    have heq2 : dirEuc B f = (fun q => B q 0 * pderiv f 0 q) + (fun q => B q 1 * pderiv f 1 q) :=
      funext fun q => by rw [heq]; exact Fin.sum_univ_two _
    have htsf : fderiv ℝ ((fun q => B q 0 * pderiv f 0 q) + (fun q => B q 1 * pderiv f 1 q)) p = _ := hts.fderiv
    change fderiv ℝ (dirEuc B f) p (A p) = _; rw [heq2, htsf]
    simp only [add_apply, smul_apply, smul_eq_mul]
    have hpd : ∀ j : Fin 2, fderiv ℝ (pderiv f j) p (A p) =
        ∑ i : Fin 2, A p i * pderiv (pderiv f j) i p := fun j =>
      fderiv_eq_sum_pderiv (pderiv f j) p (A p)
    simp only [hpd, Fin.sum_univ_two]; ring
  rw [hdir X Y hY, hdir Y X hX]
  unfold dirEuc; rw [fderiv_eq_sum_pderiv f p _]
  have hc0 := m.chris_symm p 0 0 1
  have hc1 := m.chris_symm p 1 0 1
  have hp01 := pderiv_comm hf 0 1 p
  simp only [Pi.sub_apply, PiLp.sub_apply, SmoothMetric2.cov_apply,
    Fin.sum_univ_two, hc0, hc1, hp01]
  ring

/-! ### Riemann curvature tensoriality, 2D basis invariance, and Koszul orthogonal-chart formula -/

noncomputable def SmoothMetric2.curv (m : SmoothMetric2) (X Y Z : Euc 2 → Euc 2) :
    Euc 2 → Euc 2 :=
  m.cov X (m.cov Y Z) - m.cov Y (m.cov X Z) - m.cov (m.cov X Y - m.cov Y X) Z

noncomputable def SmoothMetric2.areaSq (m : SmoothMetric2) (p u v : Euc 2) : ℝ :=
  qForm (m.G p) u u * qForm (m.G p) v v - qForm (m.G p) u v ^ 2

noncomputable def SmoothMetric2.secCurv (m : SmoothMetric2) (X Y : Euc 2 → Euc 2) (p : Euc 2) :
    ℝ :=
  qForm (m.G p) (m.curv X Y Y p) (X p) / m.areaSq p (X p) (Y p)

lemma SmoothMetric2.curv_add_left (m : SmoothMetric2) {X₁ X₂ Y Z : Euc 2 → Euc 2}
    (hX₁ : ContDiff ℝ ∞ X₁) (hX₂ : ContDiff ℝ ∞ X₂) (_hY : ContDiff ℝ ∞ Y)
    (hZ : ContDiff ℝ ∞ Z) (p : Euc 2) :
    m.curv (X₁ + X₂) Y Z p = m.curv X₁ Y Z p + m.curv X₂ Y Z p := by
  have h1 := m.cov_add_left X₁ X₂ (m.cov Y Z)
  have h2 := m.cov_add_left X₁ X₂ Z
  have h3 := m.cov_add_right Y (m.cov_smooth hX₁ hZ) (m.cov_smooth hX₂ hZ)
  have hbr : m.cov (X₁ + X₂) Y - m.cov Y (X₁ + X₂) =
      (m.cov X₁ Y - m.cov Y X₁) + (m.cov X₂ Y - m.cov Y X₂) := by
    rw [m.cov_add_left, m.cov_add_right Y hX₁ hX₂]; ext q l; simp; ring
  change (m.cov (X₁ + X₂) (m.cov Y Z) p - m.cov Y (m.cov (X₁ + X₂) Z) p -
      m.cov (m.cov (X₁ + X₂) Y - m.cov Y (X₁ + X₂)) Z p) = _
  rw [h1, h2, h3, hbr, m.cov_add_left]
  ext l; simp [SmoothMetric2.curv]; ring

lemma SmoothMetric2.curv_smul_left (m : SmoothMetric2) {f : Euc 2 → ℝ} {X Y Z : Euc 2 → Euc 2}
    (hf : ContDiff ℝ ∞ f) (hX : ContDiff ℝ ∞ X) (_hY : ContDiff ℝ ∞ Y) (hZ : ContDiff ℝ ∞ Z)
    (p : Euc 2) :
    m.curv (fun q => f q • X q) Y Z p = f p • m.curv X Y Z p := by
  have h1 : m.cov (fun q => f q • X q) (m.cov Y Z) p = f p • m.cov X (m.cov Y Z) p :=
    m.cov_smul_left f X (m.cov Y Z) p
  have h2 : m.cov Y (m.cov (fun q => f q • X q) Z) p =
      dirEuc Y f p • m.cov X Z p + f p • m.cov Y (m.cov X Z) p := by
    have heq : m.cov (fun q => f q • X q) Z = fun q => f q • m.cov X Z q :=
      funext fun q => m.cov_smul_left f X Z q
    rw [heq]; exact m.cov_leibniz Y hf (m.cov_smooth hX hZ) p
  have h3 : m.cov (m.cov (fun q => f q • X q) Y - m.cov Y (fun q => f q • X q)) Z p =
      f p • m.cov (m.cov X Y - m.cov Y X) Z p - dirEuc Y f p • m.cov X Z p := by
    have hbp : (m.cov (fun q => f q • X q) Y - m.cov Y (fun q => f q • X q)) p =
        f p • (m.cov X Y - m.cov Y X) p + (-dirEuc Y f p) • X p := by
      simp only [Pi.sub_apply, m.cov_smul_left, m.cov_leibniz Y hf hX p]
      ext l; simp; ring
    have heq := m.cov_congr (Y₁ := Z) (Y₂ := Z)
      (X₂ := (fun q => f q • (m.cov X Y - m.cov Y X) q) + (fun q => (-dirEuc Y f q) • X q))
      hbp Filter.EventuallyEq.rfl
    rw [heq, m.cov_add_left, Pi.add_apply, m.cov_smul_left, m.cov_smul_left]
    ext l; simp; ring
  simp only [SmoothMetric2.curv, Pi.sub_apply, h1, h2, h3]
  ext l; simp; ring

lemma SmoothMetric2.curv_antisymm (m : SmoothMetric2) (X Y Z : Euc 2 → Euc 2) (p : Euc 2) :
    m.curv Y X Z p = -m.curv X Y Z p := by
  have hbr : m.cov Y X - m.cov X Y = fun q => (-1 : ℝ) • (m.cov X Y - m.cov Y X) q := by
    ext q l; simp
  simp only [SmoothMetric2.curv, Pi.sub_apply, hbr, m.cov_smul_left]
  ext l; simp; ring

lemma SmoothMetric2.curv_add_right (m : SmoothMetric2) {X Y₁ Y₂ Z : Euc 2 → Euc 2}
    (hX : ContDiff ℝ ∞ X) (hY₁ : ContDiff ℝ ∞ Y₁) (hY₂ : ContDiff ℝ ∞ Y₂) (hZ : ContDiff ℝ ∞ Z)
    (p : Euc 2) :
    m.curv X (Y₁ + Y₂) Z p = m.curv X Y₁ Z p + m.curv X Y₂ Z p := by
  rw [m.curv_antisymm, m.curv_add_left hY₁ hY₂ hX hZ, m.curv_antisymm Y₁, m.curv_antisymm Y₂]
  ext l; simp; ring

lemma SmoothMetric2.curv_smul_right (m : SmoothMetric2) {f : Euc 2 → ℝ} {X Y Z : Euc 2 → Euc 2}
    (hf : ContDiff ℝ ∞ f) (hX : ContDiff ℝ ∞ X) (hY : ContDiff ℝ ∞ Y) (hZ : ContDiff ℝ ∞ Z)
    (p : Euc 2) :
    m.curv X (fun q => f q • Y q) Z p = f p • m.curv X Y Z p := by
  rw [m.curv_antisymm, m.curv_smul_left hf hY hX hZ, m.curv_antisymm Y]
  ext l; simp

lemma SmoothMetric2.curv_add_third (m : SmoothMetric2) {X Y Z₁ Z₂ : Euc 2 → Euc 2}
    (hX : ContDiff ℝ ∞ X) (hY : ContDiff ℝ ∞ Y) (hZ₁ : ContDiff ℝ ∞ Z₁) (hZ₂ : ContDiff ℝ ∞ Z₂)
    (p : Euc 2) :
    m.curv X Y (Z₁ + Z₂) p = m.curv X Y Z₁ p + m.curv X Y Z₂ p := by
  simp only [SmoothMetric2.curv, Pi.sub_apply, m.cov_add_right _ hZ₁ hZ₂,
    m.cov_add_right X (m.cov_smooth hY hZ₁) (m.cov_smooth hY hZ₂),
    m.cov_add_right Y (m.cov_smooth hX hZ₁) (m.cov_smooth hX hZ₂), Pi.add_apply]
  ext l; simp; ring

lemma SmoothMetric2.curv_smul_third (m : SmoothMetric2) {f : Euc 2 → ℝ} {X Y Z : Euc 2 → Euc 2}
    (hf : ContDiff ℝ ∞ f) (hX : ContDiff ℝ ∞ X) (hY : ContDiff ℝ ∞ Y) (hZ : ContDiff ℝ ∞ Z)
    (p : Euc 2) :
    m.curv X Y (fun q => f q • Z q) p = f p • m.curv X Y Z p := by
  have eY : m.cov Y (fun q => f q • Z q) = (fun q => dirEuc Y f q • Z q) + (fun q => f q • m.cov Y Z q) :=
    funext fun q => m.cov_leibniz Y hf hZ q
  have eX : m.cov X (fun q => f q • Z q) = (fun q => dirEuc X f q • Z q) + (fun q => f q • m.cov X Z q) :=
    funext fun q => m.cov_leibniz X hf hZ q
  have h1 : m.cov X (m.cov Y (fun q => f q • Z q)) p =
      dirEuc X (dirEuc Y f) p • Z p + dirEuc Y f p • m.cov X Z p +
        dirEuc X f p • m.cov Y Z p + f p • m.cov X (m.cov Y Z) p := by
    rw [eY]
    have := congr_fun (m.cov_add_right X ((contDiff_dirEuc hY hf).smul hZ)
      (hf.smul (m.cov_smooth hY hZ))) p
    simp only [Pi.add_apply] at this
    exact this.trans (congr_arg₂ (· + ·)
      (m.cov_leibniz X (contDiff_dirEuc hY hf) hZ p)
      (m.cov_leibniz X hf (m.cov_smooth hY hZ) p) |>.trans (by ext l; simp; ring))
  have h2 : m.cov Y (m.cov X (fun q => f q • Z q)) p =
      dirEuc Y (dirEuc X f) p • Z p + dirEuc X f p • m.cov Y Z p +
        dirEuc Y f p • m.cov X Z p + f p • m.cov Y (m.cov X Z) p := by
    rw [eX]
    have := congr_fun (m.cov_add_right Y ((contDiff_dirEuc hX hf).smul hZ)
      (hf.smul (m.cov_smooth hX hZ))) p
    simp only [Pi.add_apply] at this
    exact this.trans (congr_arg₂ (· + ·)
      (m.cov_leibniz Y (contDiff_dirEuc hX hf) hZ p)
      (m.cov_leibniz Y hf (m.cov_smooth hX hZ) p) |>.trans (by ext l; simp; ring))
  have h3 := m.cov_leibniz (m.cov X Y - m.cov Y X) hf hZ p
  have htf := m.torsion_free hX hY hf p
  simp only [SmoothMetric2.curv, Pi.sub_apply, h1, h2, h3, htf]
  ext l; simp; ring

lemma SmoothMetric2.curv_inner_self (m : SmoothMetric2) {X Y Z : Euc 2 → Euc 2}
    (hX : ContDiff ℝ ∞ X) (hY : ContDiff ℝ ∞ Y) (hZ : ContDiff ℝ ∞ Z) (p : Euc 2) :
    qForm (m.G p) (m.curv X Y Z p) (Z p) = 0 := by
  let h : Euc 2 → ℝ := fun q => qForm (m.G q) (Z q) (Z q)
  have hh : ContDiff ℝ ∞ h :=
    ContDiff.sum fun i _ => ContDiff.sum fun j _ =>
      ((m.smooth i j).mul ((contDiff_coord i).comp hZ)).mul ((contDiff_coord j).comp hZ)
  have hd1 : ∀ A : Euc 2 → Euc 2, dirEuc A h = fun q => 2 * qForm (m.G q) (m.cov A Z q) (Z q) :=
    fun A => funext fun q => by
      dsimp [h]; rw [m.metric_compat hZ hZ q, m.qForm_symm q (Z q)]; ring
  have hdXY : dirEuc X (dirEuc Y h) p =
      2 * (qForm (m.G p) (m.cov X (m.cov Y Z) p) (Z p) +
        qForm (m.G p) (m.cov Y Z p) (m.cov X Z p)) := by
    rw [hd1 Y]; unfold dirEuc
    have hdiff : DifferentiableAt ℝ (fun q => qForm (m.G q) (m.cov Y Z q) (Z q)) p := by
      have hc : ContDiff ℝ ∞ (fun q => qForm (m.G q) (m.cov Y Z q) (Z q)) :=
        ContDiff.sum fun i _ => ContDiff.sum fun j _ =>
          ((m.smooth i j).mul ((contDiff_coord i).comp (m.cov_smooth hY hZ))).mul
            ((contDiff_coord j).comp hZ)
      exact hc.differentiable (by simp) p
    rw [(hdiff.hasFDerivAt.const_mul 2).fderiv, smul_apply, smul_eq_mul]
    congr 1; exact m.metric_compat (m.cov_smooth hY hZ) hZ p
  have hdYX : dirEuc Y (dirEuc X h) p =
      2 * (qForm (m.G p) (m.cov Y (m.cov X Z) p) (Z p) +
        qForm (m.G p) (m.cov X Z p) (m.cov Y Z p)) := by
    rw [hd1 X]; unfold dirEuc
    have hdiff : DifferentiableAt ℝ (fun q => qForm (m.G q) (m.cov X Z q) (Z q)) p := by
      have hc : ContDiff ℝ ∞ (fun q => qForm (m.G q) (m.cov X Z q) (Z q)) :=
        ContDiff.sum fun i _ => ContDiff.sum fun j _ =>
          ((m.smooth i j).mul ((contDiff_coord i).comp (m.cov_smooth hX hZ))).mul
            ((contDiff_coord j).comp hZ)
      exact hc.differentiable (by simp) p
    rw [(hdiff.hasFDerivAt.const_mul 2).fderiv, smul_apply, smul_eq_mul]
    congr 1; exact m.metric_compat (m.cov_smooth hX hZ) hZ p
  have hdB : dirEuc (m.cov X Y - m.cov Y X) h p =
      2 * qForm (m.G p) (m.cov (m.cov X Y - m.cov Y X) Z p) (Z p) := congr_fun (hd1 _) p
  have htf := m.torsion_free hX hY hh p
  have hsym := m.qForm_symm p (m.cov Y Z p) (m.cov X Z p)
  have hexp : qForm (m.G p) (m.curv X Y Z p) (Z p) =
      qForm (m.G p) (m.cov X (m.cov Y Z) p) (Z p) -
      qForm (m.G p) (m.cov Y (m.cov X Z) p) (Z p) -
      qForm (m.G p) (m.cov (m.cov X Y - m.cov Y X) Z p) (Z p) := by
    simp [SmoothMetric2.curv, qForm_expand]; ring
  linarith

lemma SmoothMetric2.curv_inner_skew (m : SmoothMetric2) {X Y Z W : Euc 2 → Euc 2}
    (hX : ContDiff ℝ ∞ X) (hY : ContDiff ℝ ∞ Y) (hZ : ContDiff ℝ ∞ Z) (hW : ContDiff ℝ ∞ W)
    (p : Euc 2) :
    qForm (m.G p) (m.curv X Y Z p) (W p) = -qForm (m.G p) (m.curv X Y W p) (Z p) := by
  have hsum := m.curv_inner_self hX hY (hZ.add hW) p
  have hz := m.curv_inner_self hX hY hZ p
  have hw := m.curv_inner_self hX hY hW p
  change qForm (m.G p) (m.curv X Y (Z + W) p) ((Z + W) p) = 0 at hsum
  rw [m.curv_add_third hX hY hZ hW p] at hsum
  have hbil : qForm (m.G p) (m.curv X Y Z p + m.curv X Y W p) ((Z + W) p) =
      qForm (m.G p) (m.curv X Y Z p) (Z p) + qForm (m.G p) (m.curv X Y Z p) (W p) +
      qForm (m.G p) (m.curv X Y W p) (Z p) + qForm (m.G p) (m.curv X Y W p) (W p) := by
    simp [qForm_expand]; ring
  linarith

/-- In 2D, `secCurv` is independent of the spanning pair `(X, Y)`. -/
lemma SmoothMetric2.secCurv_eq_of_frame (m : SmoothMetric2) {E₁ E₂ X Y : Euc 2 → Euc 2}
    {p : Euc 2}
    (hE₁ : ContDiff ℝ ∞ E₁) (hE₂ : ContDiff ℝ ∞ E₂)
    (hX : ContDiff ℝ ∞ X) (hY : ContDiff ℝ ∞ Y)
    (h11 : qForm (m.G p) (E₁ p) (E₁ p) = 1)
    (h12 : qForm (m.G p) (E₁ p) (E₂ p) = 0)
    (h22 : 0 < qForm (m.G p) (E₂ p) (E₂ p))
    (harea : 0 < m.areaSq p (X p) (Y p)) :
    m.secCurv X Y p = m.secCurv E₁ E₂ p := by
  -- Express X p = a1 • E₁ p + a2 • E₂ p and Y p = b1 • E₁ p + b2 • E₂ p using constant-coeff fields!
  set a1 : ℝ := qForm (m.G p) (X p) (E₁ p)
  set a2 : ℝ := qForm (m.G p) (X p) (E₂ p) / qForm (m.G p) (E₂ p) (E₂ p)
  set b1 : ℝ := qForm (m.G p) (Y p) (E₁ p)
  set b2 : ℝ := qForm (m.G p) (Y p) (E₂ p) / qForm (m.G p) (E₂ p) (E₂ p)
  have hdecomp : ∀ (v : Euc 2),
      v = qForm (m.G p) v (E₁ p) • E₁ p +
        (qForm (m.G p) v (E₂ p) / qForm (m.G p) (E₂ p) (E₂ p)) • E₂ p := by
    intro v
    set c1 := qForm (m.G p) v (E₁ p)
    set c2 := qForm (m.G p) v (E₂ p) / qForm (m.G p) (E₂ p) (E₂ p)
    set w := v - (c1 • E₁ p + c2 • E₂ p)
    have h21 : qForm (m.G p) (E₂ p) (E₁ p) = 0 := by rw [m.qForm_symm]; exact h12
    have hw1 : qForm (m.G p) w (E₁ p) = 0 := by
      change m.bilin p (v - (c1 • E₁ p + c2 • E₂ p)) (E₁ p) = 0
      simp only [map_sub, map_add, map_smul, LinearMap.sub_apply, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul]
      change qForm _ v _ - (c1 * qForm _ _ _ + c2 * qForm _ _ _) = 0
      rw [h11, h21]; dsimp [c1]; ring
    have hw2 : qForm (m.G p) w (E₂ p) = 0 := by
      change m.bilin p (v - (c1 • E₁ p + c2 • E₂ p)) (E₂ p) = 0
      simp only [map_sub, map_add, map_smul, LinearMap.sub_apply, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul]
      change qForm _ v _ - (c1 * qForm _ _ _ + c2 * qForm _ _ _) = 0
      rw [h12]; dsimp [c2]; rw [div_mul_cancel₀ _ h22.ne']; ring
    -- In 2D, E₁ p and E₂ p span Euc 2 since they are orthogonal and nonzero!
    have hdet : E₁ p 0 * E₂ p 1 - E₁ p 1 * E₂ p 0 ≠ 0 := by
      intro hd
      by_cases he : E₁ p 0 = 0
      · have he1 : E₁ p 1 ≠ 0 := fun h1 => by
          have : E₁ p = 0 := euc2_ext he h1
          rw [this] at h11; simp [qForm] at h11
        have he20 : E₂ p 0 = 0 := by rw [he, zero_mul, zero_sub, neg_eq_zero, mul_eq_zero] at hd; exact hd.resolve_left he1
        have hcol : E₂ p = (E₂ p 1 / E₁ p 1) • E₁ p :=
          euc2_ext (by simp [he, he20]) (by simp [div_mul_cancel₀ _ he1])
        rw [hcol] at h22
        have : qForm (m.G p) (E₁ p) ((E₂ p 1 / E₁ p 1) • E₁ p) = 0 := by rw [← hcol]; exact h12
        change m.bilin p (E₁ p) _ = 0 at this
        simp only [map_smul, smul_eq_mul] at this
        have hc0 : E₂ p 1 / E₁ p 1 = 0 := by change _ * qForm _ _ _ = 0 at this; nlinarith
        rw [hc0, zero_smul] at h22
        exact absurd (show qForm (m.G p) 0 0 = 0 by simp [qForm]) h22.ne'
      · have hcol : E₂ p = (E₂ p 0 / E₁ p 0) • E₁ p :=
          euc2_ext (by simp [div_mul_cancel₀ _ he])
            (by simp; field_simp; linarith)
        have : qForm (m.G p) (E₁ p) ((E₂ p 0 / E₁ p 0) • E₁ p) = 0 := by rw [← hcol]; exact h12
        change m.bilin p (E₁ p) _ = 0 at this
        simp only [map_smul, smul_eq_mul] at this
        have hc0 : E₂ p 0 / E₁ p 0 = 0 := by change _ * qForm _ _ _ = 0 at this; nlinarith
        rw [hcol, hc0, zero_smul] at h22; simp [qForm] at h22
    -- Express w as d1 • E₁ p + d2 • E₂ p
    set det := E₁ p 0 * E₂ p 1 - E₁ p 1 * E₂ p 0
    set d1 := (w 0 * E₂ p 1 - w 1 * E₂ p 0) / det
    set d2 := (E₁ p 0 * w 1 - E₁ p 1 * w 0) / det
    have hw_lin : w = d1 • E₁ p + d2 • E₂ p :=
      euc2_ext (by simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, d1, d2]; field_simp; dsimp [det]; ring)
        (by simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, d1, d2]; field_simp; dsimp [det]; ring)
    have hww : qForm (m.G p) w w = 0 := by
      change m.bilin p w w = 0
      conv_rhs => skip
      rw [show m.bilin p w w = d1 * m.bilin p w (E₁ p) + d2 * m.bilin p w (E₂ p) by
        conv_lhs => arg 2; rw [hw_lin]
        simp]
      change d1 * qForm (m.G p) w (E₁ p) + d2 * qForm (m.G p) w (E₂ p) = 0
      rw [hw1, hw2]; ring
    have hw0 : w = 0 := by
      by_contra hne; exact (m.pos p w hne).ne' hww
    exact sub_eq_zero.mp hw0
  -- Tensoriality: curv X Y Y p depends only on X p, Y p!
  have hcurv_point : ∀ (U V Z' : Euc 2 → Euc 2), ContDiff ℝ ∞ U → ContDiff ℝ ∞ V →
      ContDiff ℝ ∞ Z' → U p = 0 → m.curv U V Z' p = 0 := by
    intro U V Z' hU hV hZ' hUp
    let K0 : Euc 2 → Euc 2 := fun _ => mk2 1 0
    let K1 : Euc 2 → Euc 2 := fun _ => mk2 0 1
    have hUeq : U = (fun q => U q 0 • K0 q) + (fun q => U q 1 • K1 q) := by
      ext q i; fin_cases i <;> simp [K0, K1]
    have hK0 : ContDiff ℝ ∞ K0 := contDiff_const
    have hK1 : ContDiff ℝ ∞ K1 := contDiff_const
    have hf0 : ContDiff ℝ ∞ (fun q => U q 0) := (contDiff_coord 0).comp hU
    have hf1 : ContDiff ℝ ∞ (fun q => U q 1) := (contDiff_coord 1).comp hU
    have s0 := m.curv_smul_left (f := fun q => U q 0) hf0 hK0 hV hZ' p
    have s1 := m.curv_smul_left (f := fun q => U q 1) hf1 hK1 hV hZ' p
    exact (congr_arg (fun A => m.curv A V Z' p) hUeq).trans
      ((m.curv_add_left (hf0.smul hK0) (hf1.smul hK1) hV hZ' p).trans
        ((congr_arg₂ (· + ·) s0 s1).trans (by simp [hUp])))
  let X' : Euc 2 → Euc 2 := (fun q => a1 • E₁ q) + (fun q => a2 • E₂ q)
  let Y' : Euc 2 → Euc 2 := (fun q => b1 • E₁ q) + (fun q => b2 • E₂ q)
  have hX' : ContDiff ℝ ∞ X' := (hE₁.const_smul a1).add (hE₂.const_smul a2)
  have hY' : ContDiff ℝ ∞ Y' := (hE₁.const_smul b1).add (hE₂.const_smul b2)
  have hXp : X p = X' p := hdecomp (X p)
  have hYp : Y p = Y' p := hdecomp (Y p)
  have hsubX : m.curv X Y Y p = m.curv X' Y Y p := by
    have hz := hcurv_point (X - X') Y Y (hX.sub hX') hY hY (by simp [hXp])
    have hadd := m.curv_add_left (hX.sub hX') hX' hY hY p
    exact (congr_arg (fun A => m.curv A Y Y p) (sub_add_cancel X X').symm).trans (hadd.trans (by change m.curv (X - X') Y Y p + _ = _; rw [hz, zero_add]))
  have hsubY : m.curv X' Y Y p = m.curv X' Y' Y p := by
    rw [← neg_inj, ← m.curv_antisymm X' Y, ← m.curv_antisymm X' Y']
    have hz := hcurv_point (Y - Y') X' Y (hY.sub hY') hX' hY (by simp [hYp])
    have hadd := m.curv_add_left (hY.sub hY') hY' hX' hY p
    exact (congr_arg (fun A => m.curv A X' Y p) (sub_add_cancel Y Y').symm).trans (hadd.trans (by change m.curv (Y - Y') X' Y p + _ = _; rw [hz, zero_add]))
  have hsubZ : m.curv X' Y' Y p = m.curv X' Y' Y' p := by
    have hD : Y - Y' = (fun q => (Y - Y') q 0 • mk2 1 0) +
        (fun q => (Y - Y') q 1 • mk2 0 1) := by ext q i; fin_cases i <;> simp
    have hZ0 : m.curv X' Y' (Y - Y') p = 0 := by
      let K0 : Euc 2 → Euc 2 := fun _ => mk2 1 0
      let K1 : Euc 2 → Euc 2 := fun _ => mk2 0 1
      change m.curv X' Y' (Y - Y') p = 0
      have hD' : Y - Y' = (fun q => (Y - Y') q 0 • K0 q) + (fun q => (Y - Y') q 1 • K1 q) := hD
      have hK0 : ContDiff ℝ ∞ K0 := contDiff_const
      have hK1 : ContDiff ℝ ∞ K1 := contDiff_const
      have hg0 : ContDiff ℝ ∞ (fun q => (Y - Y') q 0) := (contDiff_coord 0).comp (hY.sub hY')
      have hg1 : ContDiff ℝ ∞ (fun q => (Y - Y') q 1) := (contDiff_coord 1).comp (hY.sub hY')
      have s0 := m.curv_smul_third (f := fun q => (Y - Y') q 0) hg0 hX' hY' hK0 p
      have s1 := m.curv_smul_third (f := fun q => (Y - Y') q 1) hg1 hX' hY' hK1 p
      exact (congr_arg (fun A => m.curv X' Y' A p) hD').trans
        ((m.curv_add_third hX' hY' (hg0.smul hK0) (hg1.smul hK1) p).trans
          ((congr_arg₂ (· + ·) s0 s1).trans (by simp [hYp])))
    have hadd := m.curv_add_third hX' hY' (hY.sub hY') hY' p
    exact (congr_arg (fun A => m.curv X' Y' A p) (sub_add_cancel Y Y').symm).trans (hadd.trans (by change m.curv X' Y' (Y - Y') p + _ = _; rw [hZ0, zero_add]))
  -- Expand curv X' Y' Y' p = (a1*b2 - a2*b1) • (b2 • R(E₁,E₂)E₂ + b1 • R(E₁,E₂)E₁)
  have hR11 : ∀ Z, m.curv E₁ E₁ Z p = 0 := fun Z => by
    have h := m.curv_antisymm E₁ E₁ Z p; ext l
    have hl : m.curv E₁ E₁ Z p l = -m.curv E₁ E₁ Z p l := congr_arg (fun v : Euc 2 => v l) h
    simp only [PiLp.zero_apply]; linarith
  have hR22 : ∀ Z, m.curv E₂ E₂ Z p = 0 := fun Z => by
    have h := m.curv_antisymm E₂ E₂ Z p; ext l
    have hl : m.curv E₂ E₂ Z p l = -m.curv E₂ E₂ Z p l := congr_arg (fun v : Euc 2 => v l) h
    simp only [PiLp.zero_apply]; linarith
  have hXY' : ∀ Z, ContDiff ℝ ∞ Z →
      m.curv X' Y' Z p = (a1 * b2 - a2 * b1) • m.curv E₁ E₂ Z p := by
    intro Z hZ
    dsimp only [X', Y']
    rw [m.curv_add_left (hE₁.const_smul a1) (hE₂.const_smul a2) hY' hZ,
      m.curv_smul_left (f := fun _ => a1) contDiff_const hE₁ hY' hZ,
      m.curv_smul_left (f := fun _ => a2) contDiff_const hE₂ hY' hZ,
      m.curv_add_right hE₁ (hE₁.const_smul b1) (hE₂.const_smul b2) hZ,
      m.curv_add_right hE₂ (hE₁.const_smul b1) (hE₂.const_smul b2) hZ,
      m.curv_smul_right (f := fun _ => b1) contDiff_const hE₁ hE₁ hZ,
      m.curv_smul_right (f := fun _ => b2) contDiff_const hE₁ hE₂ hZ,
      m.curv_smul_right (f := fun _ => b1) contDiff_const hE₂ hE₁ hZ,
      m.curv_smul_right (f := fun _ => b2) contDiff_const hE₂ hE₂ hZ,
      hR11, hR22, m.curv_antisymm E₂ E₁ Z p]
    ext l; simp; ring
  have hnum : qForm (m.G p) (m.curv X Y Y p) (X p) =
      (a1 * b2 - a2 * b1) ^ 2 * qForm (m.G p) (m.curv E₁ E₂ E₂ p) (E₁ p) := by
    rw [hsubX, hsubY, hsubZ, hXY' Y' hY',
      m.curv_add_third hE₁ hE₂ (hE₁.const_smul b1) (hE₂.const_smul b2),
      m.curv_smul_third (f := fun _ => b1) contDiff_const hE₁ hE₂ hE₁,
      m.curv_smul_third (f := fun _ => b2) contDiff_const hE₁ hE₂ hE₂, hXp]
    have z1 := m.curv_inner_self hE₁ hE₂ hE₁ p
    have z2 := m.curv_inner_self hE₁ hE₂ hE₂ p
    have sk := m.curv_inner_skew hE₁ hE₂ hE₁ hE₂ p
    have hq_exp : ∀ (u1 u2 : Euc 2) (c d e1 e2 : ℝ),
        qForm (m.G p) (c • (d • u1 + e1 • u2)) (a1 • E₁ p + a2 • E₂ p) =
          c * (d * (a1 * qForm (m.G p) u1 (E₁ p) + a2 * qForm (m.G p) u1 (E₂ p)) +
            e1 * (a1 * qForm (m.G p) u2 (E₁ p) + a2 * qForm (m.G p) u2 (E₂ p))) :=
      fun _ _ _ _ _ _ => by simp [qForm_expand]; ring
    dsimp only [X', Pi.add_apply]
    rw [hq_exp _ _ _ _ _ (0 : ℝ), z1, z2, sk]; ring
  have hden : m.areaSq p (X p) (Y p) =
      (a1 * b2 - a2 * b1) ^ 2 * m.areaSq p (E₁ p) (E₂ p) := by
    have h21 : qForm (m.G p) (E₂ p) (E₁ p) = 0 := by rw [m.qForm_symm]; exact h12
    have hq : ∀ c1 c2 d1 d2 : ℝ,
        qForm (m.G p) (c1 • E₁ p + c2 • E₂ p) (d1 • E₁ p + d2 • E₂ p) =
          c1 * d1 + c2 * d2 * qForm (m.G p) (E₂ p) (E₂ p) := fun c1 c2 d1 d2 => by
      have : qForm (m.G p) (c1 • E₁ p + c2 • E₂ p) (d1 • E₁ p + d2 • E₂ p) =
          c1 * d1 * qForm (m.G p) (E₁ p) (E₁ p) + c1 * d2 * qForm (m.G p) (E₁ p) (E₂ p) +
          c2 * d1 * qForm (m.G p) (E₂ p) (E₁ p) + c2 * d2 * qForm (m.G p) (E₂ p) (E₂ p) := by
        simp [qForm_expand]; ring
      rw [this, h11, h12, h21]; ring
    unfold SmoothMetric2.areaSq
    rw [hXp, hYp]; dsimp only [X', Y', Pi.add_apply]
    rw [hq a1 a2 a1 a2, hq b1 b2 b1 b2, hq a1 a2 b1 b2, h11, h12]; ring
  have hsq_pos : (a1 * b2 - a2 * b1) ^ 2 ≠ 0 := fun hz => by
    rw [hden, hz, zero_mul] at harea; exact lt_irrefl 0 harea
  unfold SmoothMetric2.secCurv
  rw [hnum, hden, mul_div_mul_left _ _ hsq_pos]

/-- In `Euc 2`, a vector `m.G p`-orthogonal to two `m.G p`-orthogonal nonzero vectors is `0`. -/
lemma SmoothMetric2.eq_zero_of_orth (m : SmoothMetric2) {p e1 e2 w : Euc 2}
    (h11 : 0 < qForm (m.G p) e1 e1) (h12 : qForm (m.G p) e1 e2 = 0)
    (h22 : 0 < qForm (m.G p) e2 e2)
    (hw1 : qForm (m.G p) w e1 = 0) (hw2 : qForm (m.G p) w e2 = 0) : w = 0 := by
  have hdet : e1 0 * e2 1 - e1 1 * e2 0 ≠ 0 := fun hd => by
    have hcol : ∃ c : ℝ, e2 = c • e1 := by
      by_cases h0 : e1 0 = 0
      · have h1 : e1 1 ≠ 0 := fun h1 => h11.ne' (by rw [show e1 = 0 from euc2_ext h0 h1]; simp [qForm])
        have h20 : e2 0 = 0 := by
          rw [h0, zero_mul, zero_sub, neg_eq_zero, mul_eq_zero] at hd; exact hd.resolve_left h1
        exact ⟨e2 1 / e1 1, euc2_ext (by simp [h0, h20]) (by simp [div_mul_cancel₀ _ h1])⟩
      · exact ⟨e2 0 / e1 0, euc2_ext (by simp [div_mul_cancel₀ _ h0])
          (by simp only [PiLp.smul_apply, smul_eq_mul]; field_simp; linarith)⟩
    obtain ⟨c, hce⟩ := hcol
    have hc12 : c * qForm (m.G p) e1 e1 = 0 := by
      have : qForm (m.G p) e1 (c • e1) = c * qForm (m.G p) e1 e1 := by simp [qForm_expand]; ring
      rw [← hce] at this; linarith
    have hc0 : c = 0 := (mul_eq_zero.mp hc12).resolve_right h11.ne'
    have : qForm (m.G p) e2 e2 = 0 := by rw [hce, hc0, zero_smul]; simp [qForm]
    linarith
  set d := e1 0 * e2 1 - e1 1 * e2 0
  set c1 := (w 0 * e2 1 - w 1 * e2 0) / d
  set c2 := (e1 0 * w 1 - e1 1 * w 0) / d
  have hsp : w = c1 • e1 + c2 • e2 :=
    euc2_ext (by simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, c1, c2]; field_simp; dsimp [d]; ring)
      (by simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, c1, c2]; field_simp; dsimp [d]; ring)
  have hww : qForm (m.G p) w w = 0 := by
    have : qForm (m.G p) w (c1 • e1 + c2 • e2) = c1 * qForm (m.G p) w e1 + c2 * qForm (m.G p) w e2 := by
      simp [qForm_expand]; ring
    conv_lhs => arg 3; rw [hsp]
    rw [this, hw1, hw2]; ring
  by_contra hne; exact (m.pos p w hne).ne' hww

/-- Koszul curvature and Hessian formula for any local smooth orthogonal chart
`Φ : ℝ × ℝ → Euc 2` in which `m` pulls back to `du² + F(u, v)² dv²`. -/
private lemma SmoothMetric2.orthChart_curv_R (m : SmoothMetric2)
    {E₁ E₂ : Euc 2 → Euc 2} {Fg : Euc 2 → ℝ} {B0 : Set (Euc 2)} {p₀ : Euc 2}
    (hE₁ : ContDiff ℝ ∞ E₁) (hE₂ : ContDiff ℝ ∞ E₂) (hFg : ContDiff ℝ ∞ Fg)
    (hB0_mem : B0 ∈ 𝓝 p₀) (_hp0_B0 : p₀ ∈ B0)
    (hbracket : m.cov E₁ E₂ p₀ = m.cov E₂ E₁ p₀)
    (hcov11 : m.cov E₁ E₁ p₀ = 0)
    (hcov12_1 : ∀ q ∈ B0, qForm (m.G q) (m.cov E₁ E₂ q) (E₁ q) = 0)
    (hcov12_sq : qForm (m.G p₀) (m.cov E₁ E₂ p₀) (m.cov E₁ E₂ p₀) = dirEuc E₁ Fg p₀ ^ 2)
    (hcov22_1 : ∀ q ∈ B0, qForm (m.G q) (m.cov E₂ E₂ q) (E₁ q) = -Fg q * dirEuc E₁ Fg q) :
    qForm (m.G p₀) (m.curv E₁ E₂ E₂ p₀) (E₁ p₀) = -Fg p₀ * dirEuc E₁ (dirEuc E₁ Fg) p₀ := by
  have ht1 : qForm (m.G p₀) (m.cov E₁ (m.cov E₂ E₂) p₀) (E₁ p₀) =
      -(dirEuc E₁ Fg p₀ ^ 2) - Fg p₀ * dirEuc E₁ (dirEuc E₁ Fg) p₀ := by
    have hm := m.metric_compat (X := E₁) (m.cov_smooth hE₂ hE₂) hE₁ p₀
    rw [hcov11, show qForm (m.G p₀) (m.cov E₂ E₂ p₀) 0 = 0 by simp [qForm], add_zero] at hm
    rw [← hm]
    have hev : (fun q => qForm (m.G q) (m.cov E₂ E₂ q) (E₁ q)) =ᶠ[𝓝 p₀]
        fun q => -Fg q * dirEuc E₁ Fg q := Filter.mem_of_superset hB0_mem hcov22_1
    unfold dirEuc; rw [hev.fderiv_eq]
    have d1 := (hFg.neg.differentiable (by simp) p₀).hasFDerivAt
    have d2 := ((contDiff_dirEuc hE₁ hFg).differentiable (by simp) p₀).hasFDerivAt
    have heq' : (fun q => -Fg q * dirEuc E₁ Fg q) = (-Fg) * dirEuc E₁ Fg := rfl
    have hdm : fderiv ℝ ((-Fg) * dirEuc E₁ Fg) p₀ = _ := (d1.mul d2).fderiv
    rw [heq', hdm]
    have hneg : fderiv ℝ (fun x => -Fg x) p₀ (E₁ p₀) = -dirEuc E₁ Fg p₀ := by
      rw [fderiv_fun_neg]; rfl
    change -Fg p₀ * dirEuc E₁ (dirEuc E₁ Fg) p₀ +
      dirEuc E₁ Fg p₀ * fderiv ℝ (fun x => -Fg x) p₀ (E₁ p₀) =
      -(dirEuc E₁ Fg p₀ ^ 2) - Fg p₀ * dirEuc E₁ (dirEuc E₁ Fg) p₀
    rw [hneg]; ring
  have ht2 : qForm (m.G p₀) (m.cov E₂ (m.cov E₁ E₂) p₀) (E₁ p₀) = -(dirEuc E₁ Fg p₀ ^ 2) := by
    have hm := m.metric_compat (X := E₂) (m.cov_smooth hE₁ hE₂) hE₁ p₀
    rw [← hbracket, hcov12_sq] at hm
    have hz : dirEuc E₂ (fun q => qForm (m.G q) (m.cov E₁ E₂ q) (E₁ q)) p₀ = 0 := by
      have hev : (fun q => qForm (m.G q) (m.cov E₁ E₂ q) (E₁ q)) =ᶠ[𝓝 p₀] fun _ => 0 := ?_
      · unfold dirEuc; rw [hev.fderiv_eq, fderiv_const_apply (0 : ℝ), zero_apply]
      · exact Filter.mem_of_superset hB0_mem hcov12_1
    rw [hz] at hm; linarith
  have ht3 : qForm (m.G p₀) (m.cov (m.cov E₁ E₂ - m.cov E₂ E₁) E₂ p₀) (E₁ p₀) = 0 := by
    have h0 : m.cov (m.cov E₁ E₂ - m.cov E₂ E₁) E₂ p₀ = 0 :=
      euc2_ext (by simp [SmoothMetric2.cov_apply, sub_eq_zero.mpr hbracket])
        (by simp [SmoothMetric2.cov_apply, sub_eq_zero.mpr hbracket])
    rw [h0]; simp [qForm]
  have hcurv : qForm (m.G p₀) (m.curv E₁ E₂ E₂ p₀) (E₁ p₀) =
      qForm (m.G p₀) (m.cov E₁ (m.cov E₂ E₂) p₀) (E₁ p₀) -
      qForm (m.G p₀) (m.cov E₂ (m.cov E₁ E₂) p₀) (E₁ p₀) -
      qForm (m.G p₀) (m.cov (m.cov E₁ E₂ - m.cov E₂ E₁) E₂ p₀) (E₁ p₀) := by
    change m.bilin p₀ (m.cov E₁ (m.cov E₂ E₂) p₀ - m.cov E₂ (m.cov E₁ E₂) p₀ -
      m.cov (m.cov E₁ E₂ - m.cov E₂ E₁) E₂ p₀) (E₁ p₀) = _
    simp only [map_sub]; rfl
  linarith

private lemma SmoothMetric2.orthChart_secCurv_aux (m : SmoothMetric2)
    {Φ : ℝ × ℝ → Euc 2} {Ψ : Euc 2 → ℝ × ℝ} {E₁ E₂ : Euc 2 → Euc 2}
    {Fg : Euc 2 → ℝ} {F : ℝ × ℝ → ℝ} {B0 : Set (Euc 2)} {z₀ : ℝ × ℝ} {p₀ : Euc 2}
    (hΦ : ContDiffAt ℝ ∞ Φ z₀) (hΦ0 : Φ z₀ = p₀) (hE₁ : ContDiff ℝ ∞ E₁)
    (hFg : ContDiff ℝ ∞ Fg) (hΨz0 : Ψ p₀ = z₀)
    (hleft : ∀ᶠ z in 𝓝 z₀, Ψ (Φ z) = z)
    (hB0_mem : B0 ∈ 𝓝 p₀) (hp0_B0 : p₀ ∈ B0)
    (hdir_E1 : ∀ q ∈ B0, ∀ h : Euc 2 → ℝ, DifferentiableAt ℝ h q →
      dirEuc E₁ h q = deriv (fun u => h (Φ (u, (Ψ q).2))) (Ψ q).1)
    (hFp : 0 < F z₀)
    (he11 : qForm (m.G p₀) (E₁ p₀) (E₁ p₀) = 1)
    (he12 : qForm (m.G p₀) (E₁ p₀) (E₂ p₀) = 0)
    (he22 : qForm (m.G p₀) (E₂ p₀) (E₂ p₀) = Fg p₀ ^ 2)
    (hFgp0 : Fg p₀ = F z₀)
    (hR : qForm (m.G p₀) (m.curv E₁ E₂ E₂ p₀) (E₁ p₀) = -Fg p₀ * dirEuc E₁ (dirEuc E₁ Fg) p₀)
    (hFg_ev : (Fg ∘ Φ) =ᶠ[𝓝 z₀] F) :
    m.secCurv E₁ E₂ p₀ = -deriv (deriv (fun u => F (u, z₀.2))) z₀.1 / F z₀ := by
  have hl : ContinuousAt (fun u : ℝ => (u, z₀.2)) z₀.1 :=
    continuousAt_id.prodMk continuousAt_const
  have hslice : (fun u => Fg (Φ (u, z₀.2))) =ᶠ[𝓝 z₀.1] fun u => F (u, z₀.2) :=
    hl.eventually hFg_ev
  have hdd : dirEuc E₁ (dirEuc E₁ Fg) p₀ = deriv (deriv (fun u => F (u, z₀.2))) z₀.1 := by
    rw [hdir_E1 p₀ hp0_B0 _ ((contDiff_dirEuc hE₁ hFg).differentiable (by simp) p₀), hΨz0]
    have hev1 : (fun u => dirEuc E₁ Fg (Φ (u, z₀.2))) =ᶠ[𝓝 z₀.1]
        deriv (fun u => F (u, z₀.2)) := by
      filter_upwards [hl.eventually (hΦ.continuousAt.eventually (hΦ0.symm ▸ hB0_mem)),
        hl.eventually hleft, eventually_eventually_nhds.mpr hslice] with u hB hlft
        (hs : (fun t => Fg (Φ (t, z₀.2))) =ᶠ[𝓝 u] fun t => F (t, z₀.2))
      rw [hdir_E1 _ hB Fg (hFg.differentiable (by simp) _), hlft, hs.deriv_eq]
    exact hev1.deriv_eq
  have harea0 : m.areaSq p₀ (E₁ p₀) (E₂ p₀) = F z₀ ^ 2 := by
    unfold SmoothMetric2.areaSq; rw [he11, he12, he22, hFgp0]; ring
  change qForm (m.G p₀) (m.curv E₁ E₂ E₂ p₀) (E₁ p₀) / m.areaSq p₀ (E₁ p₀) (E₂ p₀) = _
  rw [hR, harea0, hFgp0, hdd, sq, neg_mul, neg_div, mul_div_mul_left _ _ hFp.ne', neg_div]

private lemma SmoothMetric2.orthChart_hess_aux (m : SmoothMetric2)
    {Φ : ℝ × ℝ → Euc 2} {Ψ : Euc 2 → ℝ × ℝ} {E₁ : Euc 2 → Euc 2}
    {B0 : Set (Euc 2)} {z₀ : ℝ × ℝ} {p₀ : Euc 2}
    (hΦ : ContDiffAt ℝ ∞ Φ z₀) (hE₁ : ContDiff ℝ ∞ E₁)
    (hΨ_smooth : ContDiffAt ℝ ∞ Ψ p₀) (hΨz0 : Ψ p₀ = z₀)
    (hright : ∀ᶠ q in 𝓝 p₀, Φ (Ψ q) = q)
    (hleft : ∀ᶠ z in 𝓝 z₀, Ψ (Φ z) = z)
    (hB0_mem : B0 ∈ 𝓝 p₀) (hp0_B0 : p₀ ∈ B0)
    (hdir_E1 : ∀ q ∈ B0, ∀ h : Euc 2 → ℝ, DifferentiableAt ℝ h q →
      dirEuc E₁ h q = deriv (fun u => h (Φ (u, (Ψ q).2))) (Ψ q).1)
    (hcov11 : m.cov E₁ E₁ p₀ = 0)
    {rFun : Euc 2 → ℝ} {ρ : ℝ × ℝ → ℝ}
    (hρ_cd : ContDiffAt ℝ ∞ ρ z₀) (hr_ev : rFun ∘ Φ =ᶠ[𝓝 z₀] ρ) :
    ContDiffAt ℝ ∞ rFun p₀ ∧
      dirEuc E₁ rFun p₀ = deriv (fun u => ρ (u, z₀.2)) z₀.1 ∧
      dirEuc E₁ (dirEuc E₁ rFun) p₀ - dirEuc (m.cov E₁ E₁) rFun p₀ =
        deriv (deriv (fun u => ρ (u, z₀.2))) z₀.1 := by
  have h1 : ∀ᶠ q in 𝓝 p₀, (rFun ∘ Φ) (Ψ q) = ρ (Ψ q) :=
    hΨ_smooth.continuousAt.eventually (hΨz0.symm ▸ hr_ev)
  have hr_eq : ρ ∘ Ψ =ᶠ[𝓝 p₀] rFun := by
    filter_upwards [hright, h1] with q hΦΨ hq
    simpa [Function.comp, hΦΨ] using hq.symm
  have hr_cd : ContDiffAt ℝ ∞ rFun p₀ :=
    ((hΨz0.symm ▸ hρ_cd).comp p₀ hΨ_smooth).congr_of_eventuallyEq hr_eq.symm
  have hl : ContinuousAt (fun u : ℝ => (u, z₀.2)) z₀.1 :=
    continuousAt_id.prodMk continuousAt_const
  have hslice : (fun u => rFun (Φ (u, z₀.2))) =ᶠ[𝓝 z₀.1] fun u => ρ (u, z₀.2) :=
    hl.eventually hr_ev
  have hd1 : dirEuc E₁ rFun p₀ = deriv (fun u => ρ (u, z₀.2)) z₀.1 := by
    rw [hdir_E1 p₀ hp0_B0 rFun (hr_cd.differentiableAt (by simp)), hΨz0, hslice.deriv_eq]
  have hdiff_ev : ∀ᶠ q in 𝓝 p₀, DifferentiableAt ℝ rFun q :=
    (hr_cd.of_le (WithTop.coe_le_coe.mpr le_top : (1 : WithTop ℕ∞) ≤ ∞)).eventually (by simp)
      |>.mono fun q hq => hq.differentiableAt one_ne_zero
  have hdir_cd : ContDiffAt ℝ ∞ (dirEuc E₁ rFun) p₀ :=
    (hr_cd.fderiv_right (m := ∞) (by simp)).clm_apply hE₁.contDiffAt
  have hd2 : dirEuc E₁ (dirEuc E₁ rFun) p₀ = deriv (deriv (fun u => ρ (u, z₀.2))) z₀.1 := by
    rw [hdir_E1 p₀ hp0_B0 _ (hdir_cd.differentiableAt (by simp)), hΨz0]
    have hΦ_eq : Φ z₀ = p₀ := by
      have hc : ContDiffAt ℝ ∞ (Φ ∘ Ψ) p₀ := (hΨz0.symm ▸ hΦ).comp p₀ hΨ_smooth
      exact (congr_arg Φ hΨz0).symm.trans hright.self_of_nhds
    have hΦc : ContinuousAt Φ z₀ := hΦ.continuousAt
    have hB0_z : ∀ᶠ z in 𝓝 z₀, Φ z ∈ B0 := hΦc.eventually (hΦ_eq.symm ▸ hB0_mem)
    have hdiff_z : ∀ᶠ z in 𝓝 z₀, DifferentiableAt ℝ rFun (Φ z) :=
      hΦc.eventually (hΦ_eq.symm ▸ hdiff_ev)
    have hev : (fun u => dirEuc E₁ rFun (Φ (u, z₀.2))) =ᶠ[𝓝 z₀.1]
        deriv (fun u => ρ (u, z₀.2)) := by
      filter_upwards [hl.eventually hB0_z, hl.eventually hleft, hl.eventually hdiff_z,
        eventually_eventually_nhds.mpr hslice] with u hB hlft hdiff
        (hs : (fun t => rFun (Φ (t, z₀.2))) =ᶠ[𝓝 u] fun t => ρ (t, z₀.2))
      rw [hdir_E1 _ hB rFun hdiff, hlft, hs.deriv_eq]
    exact hev.deriv_eq
  have hcov0 : dirEuc (m.cov E₁ E₁) rFun p₀ = 0 := by unfold dirEuc; rw [hcov11, map_zero]
  exact ⟨hr_cd, hd1, by rw [hd2, hcov0, sub_zero]⟩

lemma SmoothMetric2.orthChart_curv_and_hess (m : SmoothMetric2)
    {Φ : ℝ × ℝ → Euc 2} {F : ℝ × ℝ → ℝ} {z₀ : ℝ × ℝ}
    (hΦ_ev : ∀ᶠ z in 𝓝 z₀, ContDiffAt ℝ ∞ Φ z)
    (hF_ev : ∀ᶠ z in 𝓝 z₀, ContDiffAt ℝ ∞ F z) (hFp : 0 < F z₀)
    (h11 : ∀ᶠ z in 𝓝 z₀, qForm (m.G (Φ z)) (fderiv ℝ Φ z (1, 0)) (fderiv ℝ Φ z (1, 0)) = 1)
    (h12 : ∀ᶠ z in 𝓝 z₀, qForm (m.G (Φ z)) (fderiv ℝ Φ z (1, 0)) (fderiv ℝ Φ z (0, 1)) = 0)
    (h22 : ∀ᶠ z in 𝓝 z₀,
      qForm (m.G (Φ z)) (fderiv ℝ Φ z (0, 1)) (fderiv ℝ Φ z (0, 1)) = F z ^ 2) :
    (∀ X Y : Euc 2 → Euc 2, ContDiff ℝ ∞ X → ContDiff ℝ ∞ Y →
      0 < m.areaSq (Φ z₀) (X (Φ z₀)) (Y (Φ z₀)) →
      m.secCurv X Y (Φ z₀) = -deriv (deriv (fun u => F (u, z₀.2))) z₀.1 / F z₀) ∧
    (∃ E₁ : Euc 2 → Euc 2, ContDiff ℝ ∞ E₁ ∧
      qForm (m.G (Φ z₀)) (E₁ (Φ z₀)) (E₁ (Φ z₀)) = 1 ∧
      m.cov E₁ E₁ (Φ z₀) = 0 ∧
      ∀ (rFun : Euc 2 → ℝ) (ρ : ℝ × ℝ → ℝ),
        ContDiffAt ℝ ∞ ρ z₀ → (rFun ∘ Φ) =ᶠ[𝓝 z₀] ρ →
        ContDiffAt ℝ ∞ rFun (Φ z₀) ∧
        dirEuc E₁ rFun (Φ z₀) = deriv (fun u => ρ (u, z₀.2)) z₀.1 ∧
        dirEuc E₁ (dirEuc E₁ rFun) (Φ z₀) - dirEuc (m.cov E₁ E₁) rFun (Φ z₀) =
          deriv (deriv (fun u => ρ (u, z₀.2))) z₀.1) := by
  have hΦ : ContDiffAt ℝ ∞ Φ z₀ := hΦ_ev.self_of_nhds
  have hF : ContDiffAt ℝ ∞ F z₀ := hF_ev.self_of_nhds
  set p₀ := Φ z₀
  set v1 := fderiv ℝ Φ z₀ (1, 0)
  set v2 := fderiv ℝ Φ z₀ (0, 1)
  have h11_0 : qForm (m.G p₀) v1 v1 = 1 := h11.self_of_nhds
  have h12_0 : qForm (m.G p₀) v1 v2 = 0 := h12.self_of_nhds
  have h22_0 : qForm (m.G p₀) v2 v2 = F z₀ ^ 2 := h22.self_of_nhds
  -- dΦ(z₀) is a linear isomorphism ℝ × ℝ ≃L[ℝ] Euc 2 since v1, v2 are g-orthogonal and nonzero!
  have hdet : v1 0 * v2 1 - v1 1 * v2 0 ≠ 0 := by
    intro hd
    have hlin : ∃ c1 c2 : ℝ, (c1 ≠ 0 ∨ c2 ≠ 0) ∧ c1 • v1 + c2 • v2 = 0 := by
      by_cases h0 : v1 0 = 0
      · by_cases h1 : v1 1 = 0
        · exact ⟨1, 0, Or.inl one_ne_zero, by simpa using euc2_ext h0 h1⟩
        · exact ⟨-v2 1, v1 1, Or.inr h1, euc2_ext (by simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, PiLp.zero_apply]; linarith) (by simp; ring)⟩
      · exact ⟨-v2 0, v1 0, Or.inr h0, euc2_ext (by simp; ring) (by simp; linarith)⟩
    obtain ⟨c1, c2, hne, hzero⟩ := hlin
    have hq : qForm (m.G p₀) (c1 • v1 + c2 • v2) (c1 • v1 + c2 • v2) =
        c1 ^ 2 + c2 ^ 2 * F z₀ ^ 2 := by
      have h21_0 : qForm (m.G p₀) v2 v1 = 0 := by rw [m.qForm_symm]; exact h12_0
      have : qForm (m.G p₀) (c1 • v1 + c2 • v2) (c1 • v1 + c2 • v2) =
          c1 ^ 2 * qForm (m.G p₀) v1 v1 + c1 * c2 * qForm (m.G p₀) v1 v2 +
          c2 * c1 * qForm (m.G p₀) v2 v1 + c2 ^ 2 * qForm (m.G p₀) v2 v2 := by
        simp [qForm_expand]; ring
      rw [this, h11_0, h12_0, h21_0, h22_0]; ring
    rw [hzero] at hq; simp [qForm] at hq
    rcases hne with h | h
    · nlinarith [sq_pos_of_ne_zero h, sq_nonneg (c2 * F z₀)]
    · nlinarith [sq_pos_of_ne_zero h, sq_pos_of_pos hFp, sq_nonneg c1]
  set det := v1 0 * v2 1 - v1 1 * v2 0
  let dΦ : (ℝ × ℝ) ≃L[ℝ] Euc 2 :=
    { toLinearEquiv :=
        { toFun := fun w => w.1 • v1 + w.2 • v2
          map_add' := fun a b => by ext i; simp; ring
          map_smul' := fun c a => by ext i; simp; ring
          invFun := fun u =>
            ((u 0 * v2 1 - u 1 * v2 0) / det, (v1 0 * u 1 - v1 1 * u 0) / det)
          left_inv := fun w => by
            apply Prod.ext <;> (simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; field_simp; dsimp [det]; ring)
          right_inv := fun u =>
            euc2_ext (by simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; field_simp; dsimp [det]; ring)
              (by simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; field_simp; dsimp [det]; ring) }
      continuous_toFun := by fun_prop
      continuous_invFun :=
        (((contDiff_coord 0).continuous.mul continuous_const).sub
          ((contDiff_coord 1).continuous.mul continuous_const)).div_const det |>.prodMk
        ((((continuous_const.mul (contDiff_coord 1).continuous).sub
          (continuous_const.mul (contDiff_coord 0).continuous)).div_const det)) }
  have hfdΦ : HasFDerivAt Φ dΦ.toContinuousLinearMap z₀ := by
    refine ((hΦ.differentiableAt (by simp)).hasFDerivAt).congr_fderiv ?_
    apply ContinuousLinearMap.ext; intro ⟨w1, w2⟩
    have hsp : ((w1, w2) : ℝ × ℝ) = w1 • (1, 0) + w2 • (0, 1) := by ext <;> simp
    change fderiv ℝ Φ z₀ (w1, w2) = w1 • v1 + w2 • v2
    rw [hsp, map_add, map_smul, map_smul]
  have hne0 : (∞ : WithTop ℕ∞) ≠ 0 := by simp
  have hstr := hΦ.hasStrictFDerivAt' hfdΦ hne0
  let e := hstr.toOpenPartialHomeomorph Φ
  let Ψ : Euc 2 → ℝ × ℝ := hΦ.localInverse hfdΦ hne0
  have hΨ_eq : Ψ = e.symm := hstr.localInverse_def
  have hΨ_smooth : ContDiffAt ℝ ∞ Ψ p₀ := hΦ.to_localInverse hfdΦ hne0
  have hz_src : z₀ ∈ e.source := hstr.mem_toOpenPartialHomeomorph_source
  have hp_tgt : p₀ ∈ e.target := hstr.image_mem_toOpenPartialHomeomorph_target
  -- Smooth vector fields V1(z) = dΦ(z)(1, 0), V2(z) = dΦ(z)(0, 1) near z₀
  let V1 : ℝ × ℝ → Euc 2 := fun z => fderiv ℝ Φ z (1, 0)
  let V2 : ℝ × ℝ → Euc 2 := fun z => fderiv ℝ Φ z (0, 1)
  have hgood_z : ∀ᶠ z in 𝓝 z₀,
      z ∈ e.source ∧ 0 < F z ∧
      ContDiffAt ℝ ∞ Φ z ∧ ContDiffAt ℝ ∞ F z ∧
      ContDiffAt ℝ ∞ V1 z ∧ ContDiffAt ℝ ∞ V2 z ∧
      qForm (m.G (Φ z)) (V1 z) (V1 z) = 1 ∧
      qForm (m.G (Φ z)) (V1 z) (V2 z) = 0 ∧
      qForm (m.G (Φ z)) (V2 z) (V2 z) = F z ^ 2 := by
    filter_upwards [e.open_source.mem_nhds hz_src, hF.continuousAt.eventually (isOpen_Ioi.mem_nhds hFp),
      hΦ_ev, hF_ev, h11, h12, h22] with z a1 a2 a3 a4 a7 a8 a9
    exact ⟨a1, a2, a3, a4,
      (a3.fderiv_right (m := ∞) (by simp)).clm_apply contDiffAt_const,
      (a3.fderiv_right (m := ∞) (by simp)).clm_apply contDiffAt_const, a7, a8, a9⟩
  have hgood_p : ∀ᶠ q in 𝓝 p₀,
      q ∈ e.target ∧ ContDiffAt ℝ ∞ Ψ q ∧
      Ψ q ∈ e.source ∧ 0 < F (Ψ q) ∧
      ContDiffAt ℝ ∞ Φ (Ψ q) ∧ ContDiffAt ℝ ∞ F (Ψ q) ∧
      ContDiffAt ℝ ∞ V1 (Ψ q) ∧ ContDiffAt ℝ ∞ V2 (Ψ q) ∧
      qForm (m.G q) (V1 (Ψ q)) (V1 (Ψ q)) = 1 ∧
      qForm (m.G q) (V1 (Ψ q)) (V2 (Ψ q)) = 0 ∧
      qForm (m.G q) (V2 (Ψ q)) (V2 (Ψ q)) = F (Ψ q) ^ 2 := by
    have hΨev : ∀ᶠ q in 𝓝 p₀, ContDiffAt ℝ ∞ Ψ q := by
      have hdet_ev : ∀ᶠ z in 𝓝 z₀, (fderiv ℝ Φ z (1, 0)) 0 * (fderiv ℝ Φ z (0, 1)) 1 -
          (fderiv ℝ Φ z (1, 0)) 1 * (fderiv ℝ Φ z (0, 1)) 0 ≠ 0 := by
        have hc1 : ContinuousAt (fun z => fderiv ℝ Φ z (1, 0)) z₀ :=
          ((hΦ.fderiv_right (m := ∞) (by simp)).clm_apply contDiffAt_const).continuousAt
        have hc2 : ContinuousAt (fun z => fderiv ℝ Φ z (0, 1)) z₀ :=
          ((hΦ.fderiv_right (m := ∞) (by simp)).clm_apply contDiffAt_const).continuousAt
        have hcd : ContinuousAt (fun z => (fderiv ℝ Φ z (1, 0)) 0 * (fderiv ℝ Φ z (0, 1)) 1 -
            (fderiv ℝ Φ z (1, 0)) 1 * (fderiv ℝ Φ z (0, 1)) 0) z₀ :=
          (((contDiff_coord 0).continuous.continuousAt.comp hc1).mul
            ((contDiff_coord 1).continuous.continuousAt.comp hc2)).sub
          (((contDiff_coord 1).continuous.continuousAt.comp hc1).mul
            ((contDiff_coord 0).continuous.continuousAt.comp hc2))
        exact hcd.eventually (isOpen_compl_singleton.mem_nhds hdet)
      have hΨz0' : Ψ p₀ = z₀ := by rw [hΨ_eq]; exact e.left_inv hz_src
      filter_upwards [e.open_target.mem_nhds hp_tgt,
        hΨ_smooth.continuousAt.eventually (by rwa [hΨz0'] : ∀ᶠ z in 𝓝 (Ψ p₀), ContDiffAt ℝ ∞ Φ z),
        hΨ_smooth.continuousAt.eventually (by rw [hΨz0']; exact hdet_ev)]
        with q hqt hΦz hdz
      set z := Ψ q
      set w1 := fderiv ℝ Φ z (1, 0); set w2 := fderiv ℝ Φ z (0, 1)
      set dz := w1 0 * w2 1 - w1 1 * w2 0
      let dΦz : (ℝ × ℝ) ≃L[ℝ] Euc 2 :=
        { toLinearEquiv :=
            { toFun := fun w => w.1 • w1 + w.2 • w2
              map_add' := fun a b => by ext i; simp; ring
              map_smul' := fun c a => by ext i; simp; ring
              invFun := fun u => ((u 0 * w2 1 - u 1 * w2 0) / dz, (w1 0 * u 1 - w1 1 * u 0) / dz)
              left_inv := fun w => by have hdz' : dz ≠ 0 := hdz; apply Prod.ext <;> (simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; field_simp; dsimp [dz]; ring)
              right_inv := fun u => by have hdz' : dz ≠ 0 := hdz; exact euc2_ext (by simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; field_simp; dsimp [dz]; ring) (by simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; field_simp; dsimp [dz]; ring) }
          continuous_toFun := by fun_prop
          continuous_invFun := (((contDiff_coord 0).continuous.mul continuous_const).sub ((contDiff_coord 1).continuous.mul continuous_const)).div_const dz |>.prodMk (((continuous_const.mul (contDiff_coord 1).continuous).sub (continuous_const.mul (contDiff_coord 0).continuous)).div_const dz) }
      have hfdz : HasFDerivAt Φ dΦz.toContinuousLinearMap z :=
        ((hΦz.differentiableAt (by simp)).hasFDerivAt).congr_fderiv (ContinuousLinearMap.ext fun ⟨a, b⟩ => by
          have hsp : ((a, b) : ℝ × ℝ) = a • (1, 0) + b • (0, 1) := by ext <;> simp
          change fderiv ℝ Φ z (a, b) = a • w1 + b • w2; rw [hsp, map_add, map_smul, map_smul])
      have hΦz_eq : Φ z = q := by dsimp [z]; rw [hΨ_eq]; exact e.right_inv hqt
      have hcd_inv : ContDiffAt ℝ ∞ (hΦz.localInverse hfdz hne0) q := by
        rw [← hΦz_eq]; exact hΦz.to_localInverse hfdz hne0
      refine hcd_inv.congr_of_eventuallyEq ?_
      have hstrz := hΦz.hasStrictFDerivAt' hfdz hne0
      let ez := hstrz.toOpenPartialHomeomorph Φ
      have hqt_z : q ∈ ez.target := by rw [← hΦz_eq]; exact hstrz.image_mem_toOpenPartialHomeomorph_target
      have hsrc_in : ∀ᶠ y in 𝓝 q, ez.symm y ∈ e.source := by
        have hez_q : ez.symm q = z := by rw [← hΦz_eq]; exact ez.left_inv hstrz.mem_toOpenPartialHomeomorph_source
        exact (ez.continuousAt_symm hqt_z).eventually (by rw [hez_q]; exact e.open_source.mem_nhds (e.map_target hqt))
      filter_upwards [e.open_target.mem_nhds hqt, ez.open_target.mem_nhds hqt_z, hsrc_in] with y hyt hyzt hys
      have e1 : hΦz.localInverse hfdz hne0 y = ez.symm y := congr_fun hstrz.localInverse_def y
      have e2 : Ψ y = e.symm y := congr_fun hΨ_eq y
      have hmid : ez.symm y = e.symm y := by
        have hli := e.left_inv hys
        have hri : e (ez.symm y) = y := ez.right_inv hyzt
        rw [hri] at hli; exact hli.symm
      exact e2.trans (hmid.symm.trans e1.symm)
    have hΨz0 : Ψ p₀ = z₀ := by rw [hΨ_eq]; exact e.left_inv hz_src
    have hpull : ∀ᶠ q in 𝓝 p₀, _ := hΨ_smooth.continuousAt.eventually (by rwa [hΨz0])
    filter_upwards [e.open_target.mem_nhds hp_tgt, hΨev, hpull] with q hqt hΨq hg
    have hΦΨ : Φ (Ψ q) = q := by rw [hΨ_eq]; exact e.right_inv hqt
    rcases hg with ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9⟩
    rw [hΦΨ] at a7 a8 a9
    exact ⟨hqt, hΨq, a1, a2, a3, a4, a5, a6, a7, a8, a9⟩
  obtain ⟨ρ, hρ, hball⟩ := Metric.eventually_nhds_iff_ball.mp hgood_p
  let χ := radialCutoff p₀ ρ
  have hχ : ContDiff ℝ ∞ χ := contDiff_radialCutoff p₀ ρ
  let E₁ : Euc 2 → Euc 2 := fun q => χ q • V1 (Ψ q)
  let E₂ : Euc 2 → Euc 2 := fun q => χ q • V2 (Ψ q)
  let Fg : Euc 2 → ℝ := fun q => χ q * F (Ψ q) + (1 - χ q)
  have hcut_smooth : ∀ {α : Type} [NormedAddCommGroup α] [NormedSpace ℝ α]
      (g : ℝ × ℝ → α), (∀ q ∈ Metric.ball p₀ ρ, ContDiffAt ℝ ∞ g (Ψ q)) →
      ContDiff ℝ ∞ (fun q => χ q • g (Ψ q)) := by
    intro α _ _ g hg
    rw [contDiff_iff_contDiffAt]; intro q
    by_cases hq : ‖q - p₀‖ < (9 / 10) * ρ
    · have hmem : q ∈ Metric.ball p₀ ρ := by
        rw [Metric.mem_ball, dist_eq_norm]; linarith
      exact hχ.contDiffAt.smul ((hg q hmem).comp q (hball q hmem).2.1)
    · refine (contDiffAt_const (c := (0 : α))).congr_of_eventuallyEq ?_
      have hopen : IsOpen {x : Euc 2 | (4 / 5) * ρ < ‖x - p₀‖} :=
        isOpen_lt continuous_const (continuous_id.sub continuous_const).norm
      filter_upwards [hopen.mem_nhds (show (4 / 5) * ρ < ‖q - p₀‖ by linarith)] with x hx
      change radialCutoff p₀ ρ x • g (Ψ x) = 0
      rw [radialCutoff_eq_zero hρ (le_of_lt hx), zero_smul]
  have hE₁ : ContDiff ℝ ∞ E₁ := hcut_smooth V1 fun q hq => (hball q hq).2.2.2.2.2.2.1
  have hE₂ : ContDiff ℝ ∞ E₂ := hcut_smooth V2 fun q hq => (hball q hq).2.2.2.2.2.2.2.1
  have hFg : ContDiff ℝ ∞ Fg := by
    have h1 : ContDiff ℝ ∞ (fun q => χ q • F (Ψ q)) :=
      hcut_smooth F fun q hq => (hball q hq).2.2.2.2.2.1
    exact h1.add (contDiff_const.sub hχ)
  let B0 := Metric.ball p₀ (ρ / 2)
  have hB0_mem : B0 ∈ 𝓝 p₀ := Metric.ball_mem_nhds p₀ (half_pos hρ)
  have hB0_sub : ∀ q ∈ B0, q ∈ Metric.ball p₀ ρ ∧ χ q = 1 := fun q hq => by
    have hn : ‖q - p₀‖ < ρ / 2 := by simpa [B0, Metric.mem_ball, dist_eq_norm] using hq
    exact ⟨by rw [Metric.mem_ball, dist_eq_norm]; linarith, radialCutoff_eq_one hρ hn.le⟩
  have hΨz0 : Ψ p₀ = z₀ := by rw [hΨ_eq]; exact e.left_inv hz_src
  have hE_on : ∀ q ∈ B0,
      E₁ q = V1 (Ψ q) ∧ E₂ q = V2 (Ψ q) ∧ Fg q = F (Ψ q) ∧ 0 < Fg q ∧
      qForm (m.G q) (E₁ q) (E₁ q) = 1 ∧
      qForm (m.G q) (E₁ q) (E₂ q) = 0 ∧
      qForm (m.G q) (E₂ q) (E₂ q) = Fg q ^ 2 := by
    intro q hq
    obtain ⟨hmem, hχ1⟩ := hB0_sub q hq
    have hb := hball q hmem
    have he1 : E₁ q = V1 (Ψ q) := by simp [E₁, hχ1]
    have he2 : E₂ q = V2 (Ψ q) := by simp [E₂, hχ1]
    have hfg : Fg q = F (Ψ q) := by simp [Fg, hχ1]
    exact ⟨he1, he2, hfg, hfg.symm ▸ hb.2.2.2.1,
      by rw [he1]; exact hb.2.2.2.2.2.2.2.2.1,
      by rw [he1, he2]; exact hb.2.2.2.2.2.2.2.2.2.1,
      by rw [he2, hfg]; exact hb.2.2.2.2.2.2.2.2.2.2⟩
  -- Pushforward rule: for q ∈ B0 and f diff at q, dirEuc E₁ f q = ∂₁(f ∘ Φ)(Ψ q), same for E₂!
  have hdir_E1 : ∀ q ∈ B0, ∀ (f : Euc 2 → ℝ), DifferentiableAt ℝ f q →
      dirEuc E₁ f q = deriv (fun u => f (Φ (u, (Ψ q).2))) (Ψ q).1 := by
    intro q hq f hdf
    obtain ⟨hmem, _⟩ := hB0_sub q hq
    have hΦΨ : Φ (Ψ q) = q := by rw [hΨ_eq]; exact e.right_inv (hball q hmem).1
    have hdΦq := ((hball q hmem).2.2.2.2.1.differentiableAt (by simp)).hasFDerivAt
    have hline : HasDerivAt (fun u : ℝ => (u, (Ψ q).2)) ((1, 0) : ℝ × ℝ) (Ψ q).1 :=
      (hasDerivAt_id _).prodMk (hasDerivAt_const _ _)
    have hΦl : HasDerivAt (fun u => Φ (u, (Ψ q).2)) (V1 (Ψ q)) (Ψ q).1 :=
      hdΦq.comp_hasDerivAt (Ψ q).1 hline
    have hdf' : HasFDerivAt f (fderiv ℝ f q) (Φ ((Ψ q).1, (Ψ q).2)) := by
      simpa [hΦΨ] using hdf.hasFDerivAt
    have hcomp : HasDerivAt (fun u => f (Φ (u, (Ψ q).2))) (fderiv ℝ f q (V1 (Ψ q))) (Ψ q).1 :=
      HasFDerivAt.comp_hasDerivAt (f := fun u => Φ (u, (Ψ q).2)) (Ψ q).1 hdf' hΦl
    rw [hcomp.deriv]; unfold dirEuc; rw [(hE_on q hq).1]
  have hdir_E2 : ∀ q ∈ B0, ∀ (f : Euc 2 → ℝ), DifferentiableAt ℝ f q →
      dirEuc E₂ f q = deriv (fun v => f (Φ ((Ψ q).1, v))) (Ψ q).2 := by
    intro q hq f hdf
    obtain ⟨hmem, _⟩ := hB0_sub q hq
    have hΦΨ : Φ (Ψ q) = q := by rw [hΨ_eq]; exact e.right_inv (hball q hmem).1
    have hdΦq := ((hball q hmem).2.2.2.2.1.differentiableAt (by simp)).hasFDerivAt
    have hline : HasDerivAt (fun v : ℝ => ((Ψ q).1, v)) ((0, 1) : ℝ × ℝ) (Ψ q).2 :=
      (hasDerivAt_const _ _).prodMk (hasDerivAt_id _)
    have hΦl : HasDerivAt (fun v => Φ ((Ψ q).1, v)) (V2 (Ψ q)) (Ψ q).2 :=
      hdΦq.comp_hasDerivAt (Ψ q).2 hline
    have hdf' : HasFDerivAt f (fderiv ℝ f q) (Φ ((Ψ q).1, (Ψ q).2)) := by
      simpa [hΦΨ] using hdf.hasFDerivAt
    have hcomp : HasDerivAt (fun v => f (Φ ((Ψ q).1, v))) (fderiv ℝ f q (V2 (Ψ q))) (Ψ q).2 :=
      HasFDerivAt.comp_hasDerivAt (f := fun v => Φ ((Ψ q).1, v)) (Ψ q).2 hdf' hΦl
    rw [hcomp.deriv]; unfold dirEuc; rw [(hE_on q hq).2.1]
  -- Coordinate fields commute on B0: [E₁, E₂] = 0 on B0!
  have hbracket : ∀ q ∈ B0, m.cov E₁ E₂ q = m.cov E₂ E₁ q := by
    intro q hq
    obtain ⟨hmem, _⟩ := hB0_sub q hq
    set W := m.cov E₁ E₂ - m.cov E₂ E₁
    have hWf : ∀ f : Euc 2 → ℝ, ContDiff ℝ ∞ f → dirEuc W f q = 0 := by
      intro f hf
      rw [m.torsion_free hE₁ hE₂ hf q]
      let g : ℝ × ℝ → ℝ := f ∘ Φ
      have hg_cd : ContDiffAt ℝ ∞ g (Ψ q) :=
        hf.contDiffAt.comp (Ψ q) (hball q hmem).2.2.2.2.1
      have hΦB : ∀ᶠ z in 𝓝 (Ψ q), Φ z ∈ B0 ∧ Ψ (Φ z) = z := by
        have hΦΨ : Φ (Ψ q) = q := by rw [hΨ_eq]; exact e.right_inv (hball q hmem).1
        have h1 : ∀ᶠ z in 𝓝 (Ψ q), Φ z ∈ B0 :=
          (hball q hmem).2.2.2.2.1.continuousAt.eventually (by rw [hΦΨ]; exact Metric.isOpen_ball.mem_nhds hq)
        filter_upwards [h1, e.open_source.mem_nhds (hball q hmem).2.2.1] with z hz hzs
        exact ⟨hz, by rw [hΨ_eq]; exact e.left_inv hzs⟩
      have h12_eq : dirEuc E₁ (dirEuc E₂ f) q =
          fderiv ℝ (fderiv ℝ g) (Ψ q) (1, 0) (0, 1) := by
        rw [hdir_E1 q hq _ ((contDiff_dirEuc hE₂ hf).differentiable (by simp) q)]
        have hev : (fun u => dirEuc E₂ f (Φ (u, (Ψ q).2))) =ᶠ[𝓝 (Ψ q).1]
            fun u => fderiv ℝ g (u, (Ψ q).2) (0, 1) := by
          have hl : ContinuousAt (fun u : ℝ => (u, (Ψ q).2)) (Ψ q).1 := by fun_prop
          obtain ⟨Ug, hUg, hgU⟩ := hg_cd.contDiffOn (m := 1) (by simp) (by simp)
          filter_upwards [hl.eventually hΦB, hl.eventually (eventually_mem_nhds_iff.mpr hUg)]
            with u ⟨hB, hleft⟩ hgu
          rw [hdir_E2 _ hB f (hf.differentiable (by simp) _), hleft]
          have hdg := ((hgU.contDiffAt hgu).differentiableAt one_ne_zero).hasFDerivAt
          exact (hdg.comp_hasDerivAt (Ψ q).2 ((hasDerivAt_const _ _).prodMk (hasDerivAt_id _))).deriv
        rw [hev.deriv_eq]
        have hdg2 := ((hg_cd.fderiv_right (m := ∞) (by simp)).differentiableAt
          (by simp)).hasFDerivAt
        have hline1 : HasDerivAt (fun u : ℝ => (u, (Ψ q).2)) ((1, 0) : ℝ × ℝ) (Ψ q).1 :=
          (hasDerivAt_id _).prodMk (hasDerivAt_const _ _)
        have happ := HasFDerivAt.comp_hasDerivAt (Ψ q).1
          ((ContinuousLinearMap.apply ℝ ℝ ((0, 1) : ℝ × ℝ)).hasFDerivAt.comp (Ψ q) hdg2) hline1
        exact happ.deriv
      have h21_eq : dirEuc E₂ (dirEuc E₁ f) q =
          fderiv ℝ (fderiv ℝ g) (Ψ q) (0, 1) (1, 0) := by
        rw [hdir_E2 q hq _ ((contDiff_dirEuc hE₁ hf).differentiable (by simp) q)]
        have hev : (fun v => dirEuc E₁ f (Φ ((Ψ q).1, v))) =ᶠ[𝓝 (Ψ q).2]
            fun v => fderiv ℝ g ((Ψ q).1, v) (1, 0) := by
          have hl : ContinuousAt (fun v : ℝ => ((Ψ q).1, v)) (Ψ q).2 := by fun_prop
          obtain ⟨Ug, hUg, hgU⟩ := hg_cd.contDiffOn (m := 1) (by simp) (by simp)
          filter_upwards [hl.eventually hΦB, hl.eventually (eventually_mem_nhds_iff.mpr hUg)]
            with v ⟨hB, hleft⟩ hgu
          rw [hdir_E1 _ hB f (hf.differentiable (by simp) _), hleft]
          have hdg := ((hgU.contDiffAt hgu).differentiableAt one_ne_zero).hasFDerivAt
          have hlv : HasDerivAt (fun u : ℝ => (u, v)) ((1, 0) : ℝ × ℝ) (Ψ q).1 :=
            (hasDerivAt_id _).prodMk (hasDerivAt_const _ _)
          exact (hdg.comp_hasDerivAt (Ψ q).1 hlv).deriv
        rw [hev.deriv_eq]
        have hdg2 := ((hg_cd.fderiv_right (m := ∞) (by simp)).differentiableAt
          (by simp)).hasFDerivAt
        have hline2 : HasDerivAt (fun v : ℝ => ((Ψ q).1, v)) ((0, 1) : ℝ × ℝ) (Ψ q).2 :=
          (hasDerivAt_const _ _).prodMk (hasDerivAt_id _)
        have happ := HasFDerivAt.comp_hasDerivAt (Ψ q).2
          ((ContinuousLinearMap.apply ℝ ℝ ((1, 0) : ℝ × ℝ)).hasFDerivAt.comp (Ψ q) hdg2) hline2
        exact happ.deriv
      have hsym := ((hg_cd.of_le (WithTop.coe_le_coe.mpr le_top : (2 : WithTop ℕ∞) ≤ ∞)).isSymmSndFDerivAt
        (by simp)).eq (1, 0) (0, 1)
      rw [h12_eq, h21_eq, hsym, sub_self]
    have h0 : W q 0 = 0 := by
      have h := hWf (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)) (contDiff_coord 0)
      unfold dirEuc at h; rwa [ContinuousLinearMap.fderiv] at h
    have h1 : W q 1 = 0 := by
      have h := hWf (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)) (contDiff_coord 1)
      unfold dirEuc at h; rwa [ContinuousLinearMap.fderiv] at h
    exact sub_eq_zero.mp (euc2_ext h0 h1)
  -- Koszul identities on B0!
  have hkoszul : ∀ q ∈ B0, ∀ A B C : Euc 2 → Euc 2,
      ContDiff ℝ ∞ A → ContDiff ℝ ∞ B → ContDiff ℝ ∞ C →
      m.cov A B q = m.cov B A q → m.cov B C q = m.cov C B q → m.cov A C q = m.cov C A q →
      2 * qForm (m.G q) (m.cov A B q) (C q) =
        dirEuc A (fun x => qForm (m.G x) (B x) (C x)) q +
        dirEuc B (fun x => qForm (m.G x) (A x) (C x)) q -
        dirEuc C (fun x => qForm (m.G x) (A x) (B x)) q := by
    intro q _ A B C hA hB hC hAB hBC hAC
    have m1 := m.metric_compat hB hC q (X := A)
    have m2 := m.metric_compat hA hC q (X := B)
    have m3 := m.metric_compat hA hB q (X := C)
    have e1 : qForm (m.G q) (B q) (m.cov A C q) = qForm (m.G q) (m.cov C A q) (B q) := by
      rw [hAC, m.qForm_symm]
    have e2 : qForm (m.G q) (m.cov B A q) (C q) = qForm (m.G q) (m.cov A B q) (C q) := by rw [hAB]
    have e3 : qForm (m.G q) (A q) (m.cov B C q) = qForm (m.G q) (m.cov C B q) (A q) := by
      rw [hBC, m.qForm_symm]
    have e4 : qForm (m.G q) (A q) (m.cov C B q) = qForm (m.G q) (m.cov C B q) (A q) := m.qForm_symm _ _ _
    linarith
  have hdir_const_zero : ∀ q ∈ B0, ∀ (A : Euc 2 → Euc 2) (φ : Euc 2 → ℝ) (c : ℝ),
      (∀ x ∈ B0, φ x = c) → dirEuc A φ q = 0 := by
    intro q hq A φ c hc
    have hev : φ =ᶠ[𝓝 q] fun _ => c := by
      filter_upwards [Metric.isOpen_ball.mem_nhds hq] with x hx; exact hc x hx
    unfold dirEuc; rw [hev.fderiv_eq]; simp
  have hdir_Fsq : ∀ q ∈ B0,
      dirEuc E₁ (fun x => qForm (m.G x) (E₂ x) (E₂ x)) q = 2 * Fg q * dirEuc E₁ Fg q := by
    intro q hq
    have hev : (fun x => qForm (m.G x) (E₂ x) (E₂ x)) =ᶠ[𝓝 q] fun x => Fg x ^ 2 := by
      filter_upwards [Metric.isOpen_ball.mem_nhds hq] with x hx; exact (hE_on x hx).2.2.2.2.2.2
    unfold dirEuc; rw [hev.fderiv_eq]
    have hd := ((hFg.differentiable (by simp) q).hasFDerivAt.mul (hFg.differentiable (by simp) q).hasFDerivAt).fderiv
    rw [show (fun x => Fg x ^ 2) = Fg * Fg from funext fun x => sq (Fg x), hd]
    change Fg q * fderiv ℝ Fg q (E₁ q) + Fg q * fderiv ℝ Fg q (E₁ q) = 2 * Fg q * fderiv ℝ Fg q (E₁ q); ring
  have hdir_E2_Fsq : ∀ q ∈ B0, ∀ A B : Euc 2 → Euc 2,
      (∀ x ∈ B0, qForm (m.G x) (A x) (B x) = 0) →
      dirEuc E₂ (fun x => qForm (m.G x) (A x) (B x)) q = 0 :=
    fun q hq A B h0 => hdir_const_zero q hq E₂ _ 0 h0
  -- 1) ∇_{E₁} E₁ = 0 on B0!
  have hcov11 : ∀ q ∈ B0, m.cov E₁ E₁ q = 0 := by
    intro q hq
    have k1 : qForm (m.G q) (m.cov E₁ E₁ q) (E₁ q) = 0 := by
      have := hkoszul q hq E₁ E₁ E₁ hE₁ hE₁ hE₁ rfl rfl rfl
      have z := hdir_const_zero q hq E₁ _ 1 fun x hx => (hE_on x hx).2.2.2.2.1
      linarith
    have k2 : qForm (m.G q) (m.cov E₁ E₁ q) (E₂ q) = 0 := by
      have := hkoszul q hq E₁ E₁ E₂ hE₁ hE₁ hE₂ rfl (hbracket q hq) (hbracket q hq)
      have z1 := hdir_const_zero q hq E₁ _ 0 fun x hx => (hE_on x hx).2.2.2.2.2.1
      have z2 := hdir_const_zero q hq E₂ _ 1 fun x hx => (hE_on x hx).2.2.2.2.1
      linarith
    have he := hE_on q hq
    exact m.eq_zero_of_orth (by rw [he.2.2.2.2.1]; exact zero_lt_one) he.2.2.2.2.2.1
      (by rw [he.2.2.2.2.2.2]; exact sq_pos_of_pos he.2.2.2.1) k1 k2
  -- 2) g(∇_{E₁} E₂, E₁) = 0, g(∇_{E₁} E₂, E₂) = Fg * (E₁ Fg), g(∇_{E₁} E₂, ∇_{E₁} E₂) = (E₁ Fg)^2 on B0!
  have hcov12 : ∀ q ∈ B0,
      qForm (m.G q) (m.cov E₁ E₂ q) (E₁ q) = 0 ∧
      qForm (m.G q) (m.cov E₁ E₂ q) (m.cov E₁ E₂ q) = dirEuc E₁ Fg q ^ 2 := by
    intro q hq
    have he := hE_on q hq
    have k1 : qForm (m.G q) (m.cov E₁ E₂ q) (E₁ q) = 0 := by
      have hk := hkoszul q hq E₁ E₂ E₁ hE₁ hE₂ hE₁ (hbracket q hq) (hbracket q hq).symm rfl
      have z1 := hdir_const_zero q hq E₁ (fun x => qForm (m.G x) (E₂ x) (E₁ x)) 0
        fun x hx => (m.qForm_symm _ _ _).trans (hE_on x hx).2.2.2.2.2.1
      have z2 := hdir_const_zero q hq E₂ (fun x => qForm (m.G x) (E₁ x) (E₁ x)) 1
        fun x hx => (hE_on x hx).2.2.2.2.1
      have z3 := hdir_const_zero q hq E₁ (fun x => qForm (m.G x) (E₁ x) (E₂ x)) 0
        fun x hx => (hE_on x hx).2.2.2.2.2.1
      rw [z1, z2, z3] at hk; linarith
    have k2 : qForm (m.G q) (m.cov E₁ E₂ q) (E₂ q) = Fg q * dirEuc E₁ Fg q := by
      have hk := hkoszul q hq E₁ E₂ E₂ hE₁ hE₂ hE₂ (hbracket q hq) rfl (hbracket q hq)
      have z1 := hdir_Fsq q hq
      have z2 := hdir_const_zero q hq E₂ _ 0 fun x hx => (hE_on x hx).2.2.2.2.2.1
      rw [z1, z2] at hk; linarith
    -- Thus w := ∇_{E₁} E₂ - ((E₁ Fg)/Fg) E₂ is orthogonal to E₁ and E₂, hence g(w, w) = 0!
    set c := dirEuc E₁ Fg q / Fg q
    have hFne : Fg q ≠ 0 := he.2.2.2.1.ne'
    have hw_eq : m.cov E₁ E₂ q = c • E₂ q := by
      set w := m.cov E₁ E₂ q - c • E₂ q
      have hw1 : qForm (m.G q) w (E₁ q) = 0 := by
        have s21 : qForm (m.G q) (E₂ q) (E₁ q) = 0 := by rw [m.qForm_symm]; exact he.2.2.2.2.2.1
        change m.bilin q w (E₁ q) = 0
        simp only [w, map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul]
        change qForm _ _ _ - c * qForm _ _ _ = 0; rw [k1, s21]; ring
      have hw2 : qForm (m.G q) w (E₂ q) = 0 := by
        change m.bilin q w (E₂ q) = 0
        simp only [w, map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul]
        have hF2 : qForm (m.G q) (E₂ q) (E₂ q) = Fg q ^ 2 := he.2.2.2.2.2.2
        change qForm _ _ _ - c * qForm _ _ _ = 0
        rw [k2, hF2]; dsimp only [c]; field_simp; ring
      exact sub_eq_zero.mp (m.eq_zero_of_orth (by rw [he.2.2.2.2.1]; exact zero_lt_one)
        he.2.2.2.2.2.1 (by rw [he.2.2.2.2.2.2]; exact sq_pos_of_pos he.2.2.2.1) hw1 hw2)
    refine ⟨k1, ?_⟩
    have hsc : qForm (m.G q) (c • E₂ q) (c • E₂ q) = c ^ 2 * qForm (m.G q) (E₂ q) (E₂ q) := by
      simp [qForm_expand]; ring
    rw [hw_eq, hsc, he.2.2.2.2.2.2]; dsimp [c]; field_simp
  -- 3) g(∇_{E₂} E₂, E₁) = -Fg * (E₁ Fg) on B0!
  have hcov22_1 : ∀ q ∈ B0, qForm (m.G q) (m.cov E₂ E₂ q) (E₁ q) = -Fg q * dirEuc E₁ Fg q := by
    intro q hq
    have := hkoszul q hq E₂ E₂ E₁ hE₂ hE₂ hE₁ rfl (hbracket q hq).symm (hbracket q hq).symm
    have z1 := hdir_const_zero q hq E₂ (fun x => qForm (m.G x) (E₂ x) (E₁ x)) 0 fun x hx =>
      (m.qForm_symm _ _ _).trans (hE_on x hx).2.2.2.2.2.1
    have z2 := hdir_Fsq q hq
    linarith
  -- 4) Compute g(R(E₁, E₂) E₂, E₁)(p₀) = -F(z₀) * E₁(E₁ Fg)(p₀)!
  have hp0_B0 : p₀ ∈ B0 := Metric.mem_ball_self (half_pos hρ)
  have he0 := hE_on p₀ hp0_B0
  have hFg_ev : (Fg ∘ Φ) =ᶠ[𝓝 z₀] F :=
    Filter.mem_of_superset (Filter.inter_mem (hΦ.continuousAt.eventually hB0_mem)
      (e.open_source.mem_nhds hz_src))
      fun z ⟨hzB, hzs⟩ => (hE_on (Φ z) hzB).2.2.1.trans (congr_arg F (hΨ_eq ▸ e.left_inv hzs))
  have hsec_frame : m.secCurv E₁ E₂ p₀ = -deriv (deriv (fun u => F (u, z₀.2))) z₀.1 / F z₀ :=
    m.orthChart_secCurv_aux hΦ rfl hE₁ hFg hΨz0
      (Filter.mem_of_superset (e.open_source.mem_nhds hz_src) fun z hzs => hΨ_eq ▸ e.left_inv hzs)
      hB0_mem hp0_B0 hdir_E1 hFp he0.2.2.2.2.1 he0.2.2.2.2.2.1 he0.2.2.2.2.2.2
      (he0.2.2.1.trans (congr_arg F hΨz0)) (m.orthChart_curv_R hE₁ hE₂ hFg hB0_mem hp0_B0 (hbracket p₀ hp0_B0) (hcov11 p₀ hp0_B0) (fun q hq => (hcov12 q hq).1) (hcov12 p₀ hp0_B0).2 hcov22_1) hFg_ev
  refine ⟨fun X Y hX hY harea => ?_, E₁, hE₁, (hE_on p₀ hp0_B0).2.2.2.2.1, hcov11 p₀ hp0_B0, ?_⟩
  · exact (m.secCurv_eq_of_frame hE₁ hE₂ hX hY he0.2.2.2.2.1 he0.2.2.2.2.2.1
      (he0.2.2.2.2.2.2.symm ▸ sq_pos_of_pos he0.2.2.2.1) harea).trans hsec_frame
  · intro rFun ρ hρ_cd hr_ev
    exact m.orthChart_hess_aux hΦ hE₁ hΨ_smooth hΨz0
      (Filter.mem_of_superset (e.open_target.mem_nhds hp_tgt) fun q hqt => hΨ_eq ▸ e.right_inv hqt)
      (Filter.mem_of_superset (e.open_source.mem_nhds hz_src) fun z hzs => hΨ_eq ▸ e.left_inv hzs)
      hB0_mem hp0_B0 hdir_E1 (hcov11 p₀ hp0_B0) hρ_cd hr_ev

/-! ### Piecewise-`C^1` curves and Riemannian distance `MetricSpace` on `Euc 2` -/

/-- Piecewise-`C^1` curve in `Euc 2` from `x` to `y`. -/
structure PWC1 (x y : Euc 2) where
  segments : ℕ
  partition : Fin (segments + 1) → ℝ
  partition_zero : partition 0 = 0
  partition_last : partition (Fin.last segments) = 1
  partition_strictMono : StrictMono partition
  toFun : ℝ → Euc 2
  source : toFun 0 = x
  target : toFun 1 = y
  c1_on : ∀ i : Fin segments,
    ContDiffOn ℝ 1 toFun (Icc (partition i.castSucc) (partition i.succ))

lemma PWC1.segments_pos {x y : Euc 2} (γ : PWC1 x y) : 0 < γ.segments := by
  by_contra h
  have hs : γ.segments = 0 := Nat.eq_zero_of_not_pos h
  have h01 : (0 : Fin (γ.segments + 1)) = Fin.last γ.segments := Fin.ext (by simp [hs])
  have := γ.partition_zero.symm.trans (congr_arg γ.partition h01 |>.trans γ.partition_last)
  exact zero_ne_one this

lemma PWC1.continuousOn {x y : Euc 2} (γ : PWC1 x y) :
    ContinuousOn γ.toFun (Icc 0 1) := by
  have hcover : Icc (0 : ℝ) 1 =
      ⋃ i : Fin γ.segments, Icc (γ.partition i.castSucc) (γ.partition i.succ) := by
    ext t; simp only [mem_Icc, mem_iUnion]
    constructor
    · intro ⟨ht0, ht1⟩
      -- Pick largest k with partition k ≤ t
      have hex : ∃ i : Fin γ.segments, t ≤ γ.partition i.succ := by
        have hpos := γ.segments_pos
        refine ⟨⟨γ.segments - 1, Nat.sub_lt hpos zero_lt_one⟩, ?_⟩
        have hl : (⟨γ.segments - 1, Nat.sub_lt hpos zero_lt_one⟩ : Fin γ.segments).succ =
            Fin.last γ.segments := by ext; simp; omega
        rwa [hl, γ.partition_last]
      classical
      let i₀ := Finset.min' (Finset.univ.filter fun i : Fin γ.segments => t ≤ γ.partition i.succ)
        (let ⟨i, hi⟩ := hex; ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩⟩)
      have hi₀ : t ≤ γ.partition i₀.succ :=
        (Finset.mem_filter.mp (Finset.min'_mem (Finset.univ.filter fun i : Fin γ.segments => t ≤ γ.partition i.succ) _)).2
      refine ⟨i₀, ?_, hi₀⟩
      by_cases hz : i₀.val = 0
      · have : i₀.castSucc = 0 := Fin.ext hz
        rwa [this, γ.partition_zero]
      · let j : Fin γ.segments := ⟨i₀.val - 1, by omega⟩
        have hji : j < i₀ := by show j.val < i₀.val; dsimp [j]; omega
        have hnot : ¬ t ≤ γ.partition j.succ := fun hle =>
          not_le_of_gt hji (Finset.min'_le _ j (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hle⟩))
        have hjs : j.succ = i₀.castSucc := by ext; simp [j]; omega
        rw [← hjs]; exact le_of_not_ge hnot
    · rintro ⟨i, h1, h2⟩
      exact ⟨by rw [← γ.partition_zero]; exact (γ.partition_strictMono.monotone (Fin.zero_le _)).trans h1,
        h2.trans (by rw [← γ.partition_last]; exact γ.partition_strictMono.monotone (Fin.le_last _))⟩
  intro t ht
  -- Locally finite closed cover by Icc (partition i.castSucc) (partition i.succ)
  refine Metric.continuousWithinAt_iff.mpr fun ε hε => ?_
  have hδ_i : ∀ i : Fin γ.segments, ∃ δ > 0,
      ∀ s ∈ Icc (γ.partition i.castSucc) (γ.partition i.succ), dist s t < δ →
        dist (γ.toFun s) (γ.toFun t) < ε := by
    intro i
    by_cases hti : t ∈ Icc (γ.partition i.castSucc) (γ.partition i.succ)
    · exact Metric.continuousWithinAt_iff.mp ((γ.c1_on i).continuousOn t hti) ε hε
    · obtain ⟨δ, hδ, hdisj⟩ := Metric.mem_nhds_iff.mp
        (isClosed_Icc.isOpen_compl.mem_nhds hti)
      exact ⟨δ, hδ, fun s hs hst => absurd (hdisj hst) (not_not.mpr hs)⟩
  choose δ hδ_pos hδ_spec using hδ_i
  have : Nonempty (Fin γ.segments) := ⟨⟨0, γ.segments_pos⟩⟩
  obtain ⟨δ₀, hδ₀, hle⟩ : ∃ δ₀ > 0, ∀ i, δ₀ ≤ δ i :=
    ⟨Finset.univ.inf' Finset.univ_nonempty δ,
      (Finset.lt_inf'_iff _).mpr fun i _ => hδ_pos i,
      fun i => Finset.inf'_le _ (Finset.mem_univ i)⟩
  refine ⟨δ₀, hδ₀, fun s hs hst => ?_⟩
  rw [hcover, mem_iUnion] at hs
  obtain ⟨i, hsi⟩ := hs
  exact hδ_spec i s hsi (lt_of_lt_of_le hst (hle i))

noncomputable def SmoothMetric2.speed (m : SmoothMetric2) (γ : ℝ → Euc 2) (s : Set ℝ) (t : ℝ) :
    ℝ :=
  Real.sqrt (qForm (m.G (γ t)) (derivWithin γ s t) (derivWithin γ s t))

lemma SmoothMetric2.continuousOn_speed (m : SmoothMetric2) {γ : ℝ → Euc 2} {a b : ℝ}
    (hab : a < b) (hγ : ContDiffOn ℝ 1 γ (Icc a b)) :
    ContinuousOn (m.speed γ (Icc a b)) (Icc a b) := by
  have hu : UniqueDiffOn ℝ (Icc a b) := uniqueDiffOn_Icc hab
  have hd : ContinuousOn (derivWithin γ (Icc a b)) (Icc a b) :=
    hγ.continuousOn_derivWithin hu le_rfl
  refine Continuous.comp_continuousOn Real.continuous_sqrt ?_
  refine continuousOn_finsetSum _ fun i _ => continuousOn_finsetSum _ fun j _ => ?_
  exact (((m.smooth i j).continuous.comp_continuousOn hγ.continuousOn).mul
    ((contDiff_coord i).continuous.comp_continuousOn hd)).mul
    ((contDiff_coord j).continuous.comp_continuousOn hd)

noncomputable def SmoothMetric2.len (m : SmoothMetric2) {x y : Euc 2} (γ : PWC1 x y) : ℝ :=
  ∑ i : Fin γ.segments,
    ∫ t in (γ.partition i.castSucc)..(γ.partition i.succ),
      m.speed γ.toFun (Icc (γ.partition i.castSucc) (γ.partition i.succ)) t

noncomputable def SmoothMetric2.rdist (m : SmoothMetric2) (x y : Euc 2) : ℝ :=
  sInf (range (m.len (x := x) (y := y)))

/-- Straight-line 1-segment curve from `x` to `y`. -/
noncomputable def linePWC1 (x y : Euc 2) : PWC1 x y where
  segments := 1
  partition := ![0, 1]
  partition_zero := rfl
  partition_last := rfl
  partition_strictMono := fun i j hij => by
    fin_cases i <;> fin_cases j <;> simp at hij ⊢
  toFun t := (1 - t) • x + t • y
  source := by simp
  target := by simp
  c1_on _ := ((contDiff_const.sub contDiff_id).smul contDiff_const |>.add
    (contDiff_id.smul contDiff_const)).contDiffOn

lemma SmoothMetric2.len_nonneg (m : SmoothMetric2) {x y : Euc 2} (γ : PWC1 x y) :
    0 ≤ m.len γ :=
  Finset.sum_nonneg fun _ _ =>
    intervalIntegral.integral_nonneg
      (γ.partition_strictMono (Fin.castSucc_lt_succ)).le
      fun _ _ => Real.sqrt_nonneg _

lemma SmoothMetric2.rdist_bddBelow (m : SmoothMetric2) (x y : Euc 2) :
    BddBelow (range (m.len (x := x) (y := y))) :=
  ⟨0, by rintro _ ⟨γ, rfl⟩; exact m.len_nonneg γ⟩

lemma SmoothMetric2.rdist_le_len (m : SmoothMetric2) {x y : Euc 2} (γ : PWC1 x y) :
    m.rdist x y ≤ m.len γ :=
  csInf_le (m.rdist_bddBelow x y) ⟨γ, rfl⟩

lemma SmoothMetric2.le_rdist (m : SmoothMetric2) {x y : Euc 2} {B : ℝ}
    (h : ∀ γ : PWC1 x y, B ≤ m.len γ) : B ≤ m.rdist x y :=
  le_csInf (⟨m.len (linePWC1 x y), linePWC1 x y, rfl⟩ : (range (m.len (x := x) (y := y))).Nonempty) (by rintro _ ⟨γ, rfl⟩; exact h γ)

lemma SmoothMetric2.rdist_nonneg (m : SmoothMetric2) (x y : Euc 2) : 0 ≤ m.rdist x y :=
  m.le_rdist fun γ => m.len_nonneg γ

lemma SmoothMetric2.rdist_self (m : SmoothMetric2) (x : Euc 2) : m.rdist x x = 0 := by
  refine le_antisymm ((m.rdist_le_len (linePWC1 x x)).trans ?_) (m.rdist_nonneg x x)
  have hfn : (linePWC1 x x).toFun = fun _ => x := by
    ext t i; simp [linePWC1]; ring
  unfold SmoothMetric2.len SmoothMetric2.speed; rw [hfn]; simp [qForm]

/-- Time-reversal of a piecewise-`C^1` curve. -/
noncomputable def PWC1.symm {x y : Euc 2} (γ : PWC1 x y) : PWC1 y x where
  segments := γ.segments
  partition i := 1 - γ.partition i.rev
  partition_zero := by simp [γ.partition_last]
  partition_last := by simp [γ.partition_zero]
  partition_strictMono i j hij := sub_lt_sub_left (γ.partition_strictMono (Fin.rev_lt_rev.mpr hij)) 1
  toFun t := γ.toFun (1 - t)
  source := by simp [γ.target]
  target := by simp [γ.source]
  c1_on i := by
    refine (γ.c1_on i.rev).comp (contDiff_const.sub contDiff_id).contDiffOn fun t ht => ?_
    simp only [mem_Icc, Fin.rev_castSucc, Fin.rev_succ] at ht ⊢
    exact ⟨by linarith [ht.2], by linarith [ht.1]⟩

lemma SmoothMetric2.len_symm (m : SmoothMetric2) {x y : Euc 2} (γ : PWC1 x y) :
    m.len γ.symm = m.len γ := by
  unfold SmoothMetric2.len
  have hseg : ∀ i : Fin γ.segments,
      (∫ t in (γ.symm.partition i.castSucc)..(γ.symm.partition i.succ),
        m.speed γ.symm.toFun (Icc (γ.symm.partition i.castSucc) (γ.symm.partition i.succ)) t) =
      ∫ u in (γ.partition i.rev.castSucc)..(γ.partition i.rev.succ),
        m.speed γ.toFun (Icc (γ.partition i.rev.castSucc) (γ.partition i.rev.succ)) u := by
    intro i
    set j := i.rev
    set a := γ.partition j.castSucc
    set b := γ.partition j.succ
    have hab : a < b := γ.partition_strictMono Fin.castSucc_lt_succ
    have hpa : γ.symm.partition i.castSucc = 1 - b := by simp [PWC1.symm, b, j, Fin.rev_castSucc]
    have hpb : γ.symm.partition i.succ = 1 - a := by simp [PWC1.symm, a, j, Fin.rev_succ]
    rw [hpa, hpb]
    have hcongr : EqOn (m.speed γ.symm.toFun (Icc (1 - b) (1 - a)))
        (fun t => m.speed γ.toFun (Icc a b) (1 - t)) (uIcc (1 - b) (1 - a)) := by
      rw [uIcc_of_le (by linarith)]
      intro t ht
      have h1t : 1 - t ∈ Icc a b := ⟨by linarith [ht.2], by linarith [ht.1]⟩
      have hdγ := ((γ.c1_on j).differentiableOn one_ne_zero (1 - t) h1t).hasDerivWithinAt
      have hsub : HasDerivWithinAt (fun s : ℝ => 1 - s) (-1) (Icc (1 - b) (1 - a)) t :=
        ((hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_id t)).hasDerivWithinAt.congr_deriv (by ring)
      have hcomp := hdγ.scomp t hsub (fun s hs => ⟨by linarith [hs.2], by linarith [hs.1]⟩)
      have hdw : derivWithin γ.symm.toFun (Icc (1 - b) (1 - a)) t =
          -derivWithin γ.toFun (Icc a b) (1 - t) := by
        have h1 := hcomp.derivWithin (uniqueDiffOn_Icc (by linarith) t ht)
        exact h1.trans (by ext k; change (-1 : ℝ) * _ = -_; ring)
      have hneg : ∀ v : Euc 2, qForm (m.G (γ.toFun (1 - t))) (-v) (-v) =
          qForm (m.G (γ.toFun (1 - t))) v v := fun v => by simp [qForm_expand]
      change Real.sqrt (qForm (m.G (γ.toFun (1 - t))) (derivWithin γ.symm.toFun _ t) _) = _
      rw [hdw, hneg]; rfl
    rw [intervalIntegral.integral_congr hcongr,
      intervalIntegral.integral_comp_sub_left (fun u => m.speed γ.toFun (Icc a b) u) 1]
    simp
  refine (Finset.sum_congr rfl fun i _ => hseg i).trans ?_
  exact Function.Bijective.sum_comp Fin.rev_bijective
    (fun j => ∫ u in (γ.partition j.castSucc)..(γ.partition j.succ),
      m.speed γ.toFun (Icc (γ.partition j.castSucc) (γ.partition j.succ)) u)

lemma SmoothMetric2.rdist_comm (m : SmoothMetric2) (x y : Euc 2) :
    m.rdist x y = m.rdist y x := by
  refine le_antisymm ?_ ?_
  · exact m.le_rdist fun γ => by rw [← m.len_symm γ]; exact m.rdist_le_len γ.symm
  · exact m.le_rdist fun γ => by rw [← m.len_symm γ]; exact m.rdist_le_len γ.symm

/-- Concatenation of two piecewise-`C^1` curves. -/
noncomputable def PWC1.trans {x y z : Euc 2} (γ₁ : PWC1 x y) (γ₂ : PWC1 y z) : PWC1 x z where
  segments := γ₁.segments + γ₂.segments
  partition k :=
    if hk : k.val ≤ γ₁.segments then
      γ₁.partition ⟨k.val, Nat.lt_succ_of_le hk⟩ / 2
    else
      (1 + γ₂.partition ⟨k.val - γ₁.segments, by omega⟩) / 2
  partition_zero := by simp [γ₁.partition_zero]
  partition_last := by
    have hpos := γ₂.segments_pos
    have hnot : ¬ γ₁.segments + γ₂.segments ≤ γ₁.segments := by omega
    simp only [Fin.val_last, hnot, ↓reduceDIte, add_tsub_cancel_left]
    change (1 + γ₂.partition (Fin.last γ₂.segments)) / 2 = 1
    rw [γ₂.partition_last]; norm_num
  partition_strictMono i j hij := by
    have hijv : i.val < j.val := hij
    by_cases hi : i.val ≤ γ₁.segments <;> by_cases hj : j.val ≤ γ₁.segments
    · simp only [hi, hj, ↓reduceDIte]
      exact div_lt_div_of_pos_right (γ₁.partition_strictMono (by exact hijv)) two_pos
    · simp only [hi, hj, ↓reduceDIte]
      have h1 : γ₁.partition ⟨i.val, Nat.lt_succ_of_le hi⟩ ≤ 1 := by
        rw [← γ₁.partition_last]; exact γ₁.partition_strictMono.monotone (Fin.le_last _)
      have h2 : 0 < γ₂.partition ⟨j.val - γ₁.segments, by omega⟩ := by
        rw [← γ₂.partition_zero]
        exact γ₂.partition_strictMono (by show 0 < j.val - γ₁.segments; omega)
      linarith
    · omega
    · simp only [hi, hj, ↓reduceDIte]
      have hlt : γ₂.partition ⟨i.val - γ₁.segments, by omega⟩ <
          γ₂.partition ⟨j.val - γ₁.segments, by omega⟩ :=
        γ₂.partition_strictMono (by show i.val - γ₁.segments < j.val - γ₁.segments; omega)
      linarith
  toFun t := if t ≤ 1 / 2 then γ₁.toFun (2 * t) else γ₂.toFun (2 * t - 1)
  source := by norm_num [γ₁.source]
  target := by norm_num [γ₂.target]
  c1_on k := by
    by_cases hk : k.val < γ₁.segments
    · let i : Fin γ₁.segments := ⟨k.val, hk⟩
      have h1 : k.val ≤ γ₁.segments := Nat.le_of_lt hk
      have h2 : k.val + 1 ≤ γ₁.segments := hk
      have hpa : (if h : k.val ≤ γ₁.segments then γ₁.partition ⟨k.val, Nat.lt_succ_of_le h⟩ / 2
          else (1 + γ₂.partition ⟨k.val - γ₁.segments, by omega⟩) / 2) =
          γ₁.partition i.castSucc / 2 := dif_pos h1
      have hpb : (if h : k.val + 1 ≤ γ₁.segments then
          γ₁.partition ⟨k.val + 1, Nat.lt_succ_of_le h⟩ / 2
          else (1 + γ₂.partition ⟨k.val + 1 - γ₁.segments, by omega⟩) / 2) =
          γ₁.partition i.succ / 2 := dif_pos h2
      change ContDiffOn ℝ 1 _ (Icc _ _)
      have hIeq : Icc (if h : k.val ≤ γ₁.segments then γ₁.partition ⟨k.val, Nat.lt_succ_of_le h⟩ / 2
          else (1 + γ₂.partition ⟨k.val - γ₁.segments, by omega⟩) / 2)
          (if h : k.val + 1 ≤ γ₁.segments then γ₁.partition ⟨k.val + 1, Nat.lt_succ_of_le h⟩ / 2
          else (1 + γ₂.partition ⟨k.val + 1 - γ₁.segments, by omega⟩) / 2) =
          Icc (γ₁.partition i.castSucc / 2) (γ₁.partition i.succ / 2) := by rw [hpa, hpb]
      change ContDiffOn ℝ 1 _ _; simp only [Fin.val_castSucc, Fin.val_succ]; rw [hIeq]
      have hbi : γ₁.partition i.succ ≤ 1 := by
        rw [← γ₁.partition_last]; exact γ₁.partition_strictMono.monotone (Fin.le_last _)
      refine ((γ₁.c1_on i).comp (contDiff_const.mul contDiff_id).contDiffOn
        fun t ht => by
          have h1 : γ₁.partition i.castSucc / 2 ≤ t := ht.1
          have h2 : t ≤ γ₁.partition i.succ / 2 := ht.2
          exact ⟨show γ₁.partition i.castSucc ≤ 2 * t by linarith, show 2 * t ≤ γ₁.partition i.succ by linarith⟩).congr
        fun t ht => by have h2 : t ≤ γ₁.partition i.succ / 2 := ht.2; exact if_pos (by linarith)
    · let j : Fin γ₂.segments := ⟨k.val - γ₁.segments, by omega⟩
      have hpb_val : (if h : k.val + 1 ≤ γ₁.segments then
          γ₁.partition ⟨k.val + 1, Nat.lt_succ_of_le h⟩ / 2
          else (1 + γ₂.partition ⟨k.val + 1 - γ₁.segments, by omega⟩) / 2) =
          (1 + γ₂.partition j.succ) / 2 := by
        rw [dif_neg (by omega)]; congr 1; congr 1; congr 1; ext; simp [j]; omega
      have hpa_val : (if h : k.val ≤ γ₁.segments then
          γ₁.partition ⟨k.val, Nat.lt_succ_of_le h⟩ / 2
          else (1 + γ₂.partition ⟨k.val - γ₁.segments, by omega⟩) / 2) =
          (1 + γ₂.partition j.castSucc) / 2 := by
        by_cases he : k.val = γ₁.segments
        · rw [dif_pos he.le]
          have hj0 : j.castSucc = 0 := by ext; simp [j, he]
          have hl : (⟨k.val, Nat.lt_succ_of_le he.le⟩ : Fin (γ₁.segments + 1)) =
              Fin.last γ₁.segments := by ext; simp [he]
          rw [hj0, γ₂.partition_zero, hl, γ₁.partition_last]; norm_num
        · rw [dif_neg (by omega)]; rfl
      change ContDiffOn ℝ 1 _ (Icc _ _)
      have hIeq : Icc (if h : k.val ≤ γ₁.segments then γ₁.partition ⟨k.val, Nat.lt_succ_of_le h⟩ / 2
          else (1 + γ₂.partition ⟨k.val - γ₁.segments, by omega⟩) / 2)
          (if h : k.val + 1 ≤ γ₁.segments then γ₁.partition ⟨k.val + 1, Nat.lt_succ_of_le h⟩ / 2
          else (1 + γ₂.partition ⟨k.val + 1 - γ₁.segments, by omega⟩) / 2) =
          Icc ((1 + γ₂.partition j.castSucc) / 2) ((1 + γ₂.partition j.succ) / 2) := by rw [hpa_val, hpb_val]
      simp only [Fin.val_castSucc, Fin.val_succ]; rw [hIeq]
      have haj : 0 ≤ γ₂.partition j.castSucc := by
        rw [← γ₂.partition_zero]; exact γ₂.partition_strictMono.monotone (Fin.zero_le _)
      refine ((γ₂.c1_on j).comp ((contDiff_const.mul contDiff_id).sub contDiff_const).contDiffOn
        fun t ht => by
          have h1 : (1 + γ₂.partition j.castSucc) / 2 ≤ t := ht.1
          have h2 : t ≤ (1 + γ₂.partition j.succ) / 2 := ht.2
          exact ⟨show γ₂.partition j.castSucc ≤ 2 * t - 1 by linarith, show 2 * t - 1 ≤ γ₂.partition j.succ by linarith⟩).congr
        fun t ht => ?_
      dsimp only [Function.comp_apply]
      split_ifs with hle
      · have h1 : (1 + γ₂.partition j.castSucc) / 2 ≤ t := ht.1
        have ht12 : t = 1 / 2 := by linarith
        rw [ht12]; norm_num [γ₁.target, γ₂.source]
      · rfl

lemma SmoothMetric2.len_trans (m : SmoothMetric2) {x y z : Euc 2}
    (γ₁ : PWC1 x y) (γ₂ : PWC1 y z) :
    m.len (γ₁.trans γ₂) = m.len γ₁ + m.len γ₂ := by
  unfold SmoothMetric2.len
  set γ := γ₁.trans γ₂
  change (∑ k : Fin (γ₁.segments + γ₂.segments), _) = _
  rw [Fin.sum_univ_add]
  congr 1
  · refine Finset.sum_congr rfl fun i _ => ?_
    set k : Fin (γ₁.segments + γ₂.segments) := Fin.castAdd γ₂.segments i
    set a := γ₁.partition i.castSucc
    set b := γ₁.partition i.succ
    have hab : a < b := γ₁.partition_strictMono Fin.castSucc_lt_succ
    have hbi : b ≤ 1 := by
      rw [← γ₁.partition_last]; exact γ₁.partition_strictMono.monotone (Fin.le_last _)
    have hpa : γ.partition (Fin.castAdd γ₂.segments i).castSucc = a / 2 := dif_pos (Nat.le_of_lt i.isLt)
    have hpb : γ.partition (Fin.castAdd γ₂.segments i).succ = b / 2 := dif_pos i.isLt
    change (∫ t in (γ.partition (Fin.castAdd γ₂.segments i).castSucc)..(γ.partition (Fin.castAdd γ₂.segments i).succ),
      m.speed γ.toFun (Icc (γ.partition (Fin.castAdd γ₂.segments i).castSucc) (γ.partition (Fin.castAdd γ₂.segments i).succ)) t) = _
    rw [hpa, hpb]
    have hcongr : EqOn (m.speed γ.toFun (Icc (a / 2) (b / 2)))
        (fun t => 2 * m.speed γ₁.toFun (Icc a b) (2 * t)) (uIcc (a / 2) (b / 2)) := by
      rw [uIcc_of_le (by linarith)]
      intro t ht
      have h2t : 2 * t ∈ Icc a b := ⟨by linarith [ht.1], by linarith [ht.2]⟩
      have heqOn : EqOn γ.toFun (fun s => γ₁.toFun (2 * s)) (Icc (a / 2) (b / 2)) :=
        fun s hs => if_pos (by linarith [hs.2])
      have hd1 := ((γ₁.c1_on i).differentiableOn one_ne_zero (2 * t) h2t).hasDerivWithinAt
      have hlin : HasDerivWithinAt (fun s : ℝ => 2 * s) 2 (Icc (a / 2) (b / 2)) t := by
        simpa using ((hasDerivAt_id t).const_mul (2 : ℝ)).hasDerivWithinAt
      have hcomp := (hd1.scomp t hlin fun s hs => ⟨by linarith [hs.1], by linarith [hs.2]⟩).congr
        heqOn (heqOn ht)
      have hdw := hcomp.derivWithin (uniqueDiffOn_Icc (by linarith) t ht)
      have hgt : γ.toFun t = γ₁.toFun (2 * t) := heqOn ht
      have hsc : ∀ v : Euc 2, qForm (m.G (γ₁.toFun (2 * t))) ((2 : ℝ) • v) ((2 : ℝ) • v) =
          4 * qForm (m.G (γ₁.toFun (2 * t))) v v := fun v => by simp [qForm_expand]; ring
      unfold SmoothMetric2.speed
      rw [hdw, hgt, hsc, Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4),
        show Real.sqrt 4 = 2 by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
    rw [intervalIntegral.integral_congr hcongr, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_comp_mul_left (fun u => m.speed γ₁.toFun (Icc a b) u) two_ne_zero]
    simp only [smul_eq_mul]; ring
  · refine Finset.sum_congr rfl fun j _ => ?_
    set k : Fin (γ₁.segments + γ₂.segments) := Fin.natAdd γ₁.segments j
    set a := γ₂.partition j.castSucc
    set b := γ₂.partition j.succ
    have hab : a < b := γ₂.partition_strictMono Fin.castSucc_lt_succ
    have haj : 0 ≤ a := by
      rw [← γ₂.partition_zero]; exact γ₂.partition_strictMono.monotone (Fin.zero_le _)
    have hpa : γ.partition (Fin.natAdd γ₁.segments j).castSucc = (1 + a) / 2 := by
      change (if h : γ₁.segments + j.val ≤ γ₁.segments then _ else _) = _
      by_cases hj0 : j.val = 0
      · have hh : γ₁.segments + j.val ≤ γ₁.segments := by omega
        rw [dif_pos hh]
        have ha0 : a = 0 := by
          have : j.castSucc = 0 := Fin.ext hj0
          simp [a, this, γ₂.partition_zero]
        have hl : (⟨γ₁.segments + j.val, Nat.lt_succ_of_le hh⟩ : Fin (γ₁.segments + 1)) =
            Fin.last γ₁.segments := by ext; simp [hj0]
        have hlast : γ₁.partition ⟨γ₁.segments + j.val, Nat.lt_succ_of_le hh⟩ = 1 := by rw [hl, γ₁.partition_last]
        change γ₁.partition ⟨γ₁.segments + j.val, Nat.lt_succ_of_le hh⟩ / 2 = (1 + a) / 2
        rw [hlast, ha0]; norm_num
      · rw [dif_neg (by omega)]; dsimp [a]; congr 3; ext; simp
    have hpb : γ.partition (Fin.natAdd γ₁.segments j).succ = (1 + b) / 2 := by
      change (if h : γ₁.segments + j.val + 1 ≤ γ₁.segments then _ else _) = _
      rw [dif_neg (by omega)]; dsimp [b]; congr 3; ext; simp; omega
    change (∫ t in (γ.partition (Fin.natAdd γ₁.segments j).castSucc)..(γ.partition (Fin.natAdd γ₁.segments j).succ),
      m.speed γ.toFun (Icc (γ.partition (Fin.natAdd γ₁.segments j).castSucc) (γ.partition (Fin.natAdd γ₁.segments j).succ)) t) = _
    rw [hpa, hpb]
    have heqOn : EqOn γ.toFun (fun s => γ₂.toFun (2 * s - 1)) (Icc ((1 + a) / 2) ((1 + b) / 2)) := by
      intro s hs; dsimp [γ, PWC1.trans]
      split_ifs with hle
      · have hs12 : s = 1 / 2 := by linarith [hs.1]
        rw [hs12]; norm_num [γ₁.target, γ₂.source]
      · rfl
    have hcongr : EqOn (m.speed γ.toFun (Icc ((1 + a) / 2) ((1 + b) / 2)))
        (fun t => 2 * m.speed γ₂.toFun (Icc a b) (2 * t - 1))
        (uIcc ((1 + a) / 2) ((1 + b) / 2)) := by
      rw [uIcc_of_le (by linarith)]
      intro t ht
      have h2t : 2 * t - 1 ∈ Icc a b := ⟨by linarith [ht.1], by linarith [ht.2]⟩
      have hd2 := ((γ₂.c1_on j).differentiableOn one_ne_zero (2 * t - 1) h2t).hasDerivWithinAt
      have hlin : HasDerivWithinAt (fun s : ℝ => 2 * s - 1) 2
          (Icc ((1 + a) / 2) ((1 + b) / 2)) t := by
        simpa using (((hasDerivAt_id t).const_mul (2 : ℝ)).sub_const 1).hasDerivWithinAt
      have hmaps : MapsTo (fun s : ℝ => 2 * s - 1) (Icc ((1 + a) / 2) ((1 + b) / 2)) (Icc a b) :=
        fun s hs => ⟨by linarith [hs.1], by linarith [hs.2]⟩
      have hcomp := (hd2.scomp t hlin hmaps).congr
        heqOn (heqOn ht)
      have hdw := hcomp.derivWithin (uniqueDiffOn_Icc (by linarith) t ht)
      have hsc : ∀ v : Euc 2, qForm (m.G (γ₂.toFun (2 * t - 1))) ((2 : ℝ) • v) ((2 : ℝ) • v) =
          4 * qForm (m.G (γ₂.toFun (2 * t - 1))) v v := fun v => by simp [qForm_expand]; ring
      unfold SmoothMetric2.speed
      rw [hdw, heqOn ht, hsc, Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4),
        show Real.sqrt 4 = 2 by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
    rw [intervalIntegral.integral_congr hcongr, intervalIntegral.integral_const_mul]
    have hchg := intervalIntegral.integral_comp_mul_sub
      (fun u => m.speed γ₂.toFun (Icc a b) u) (c := (2 : ℝ)) two_ne_zero (d := 1)
      (a := (1 + a) / 2) (b := (1 + b) / 2)
    rw [hchg]
    have ha' : 2 * ((1 + a) / 2) - 1 = a := by ring
    have hb' : 2 * ((1 + b) / 2) - 1 = b := by ring
    rw [ha', hb']; simp

lemma SmoothMetric2.rdist_triangle (m : SmoothMetric2) (x y z : Euc 2) :
    m.rdist x z ≤ m.rdist x y + m.rdist y z := by
  refine le_of_forall_pos_le_add fun ε hε => ?_
  have hhalf : 0 < ε / 2 := half_pos hε
  obtain ⟨_, ⟨γ₁, rfl⟩, h1⟩ := exists_lt_of_csInf_lt
    (⟨m.len (linePWC1 x y), linePWC1 x y, rfl⟩ : (range (m.len (x := x) (y := y))).Nonempty) (lt_add_of_pos_right (m.rdist x y) hhalf)
  obtain ⟨_, ⟨γ₂, rfl⟩, h2⟩ := exists_lt_of_csInf_lt
    (⟨m.len (linePWC1 y z), linePWC1 y z, rfl⟩ : (range (m.len (x := y) (y := z))).Nonempty) (lt_add_of_pos_right (m.rdist y z) hhalf)
  calc m.rdist x z ≤ m.len (γ₁.trans γ₂) := m.rdist_le_len _
    _ = m.len γ₁ + m.len γ₂ := m.len_trans γ₁ γ₂
    _ ≤ m.rdist x y + m.rdist y z + ε := by linarith

/-- Sub-curve of `γ` on `[0, T]` (`0 < T ≤ 1`), linearly reparametrized to `[0, 1]`, has length
`≤ m.len γ`. -/
lemma SmoothMetric2.prefix_len_le (m : SmoothMetric2) {x y : Euc 2} (γ : PWC1 x y)
    {T : ℝ} (hT0 : 0 < T) (hT1 : T ≤ 1) {c : ℝ} (hc : 0 < c)
    (hbd : ∀ t ∈ Icc 0 T, ∀ v : Euc 2, c ^ 2 * ‖v‖ ^ 2 ≤ qForm (m.G (γ.toFun t)) v v) :
    c * ‖γ.toFun T - x‖ ≤ m.len γ := by
  -- Bound on each segment [a, b] using min T a .. min T b!
  have hseg : ∀ i : Fin γ.segments,
      c * ‖γ.toFun (min T (γ.partition i.succ)) - γ.toFun (min T (γ.partition i.castSucc))‖ ≤
        ∫ t in (γ.partition i.castSucc)..(γ.partition i.succ),
          m.speed γ.toFun (Icc (γ.partition i.castSucc) (γ.partition i.succ)) t := by
    intro i
    set a := γ.partition i.castSucc
    set b := γ.partition i.succ
    have hab : a < b := γ.partition_strictMono Fin.castSucc_lt_succ
    have ha0 : 0 ≤ a := by
      rw [← γ.partition_zero]; exact γ.partition_strictMono.monotone (Fin.zero_le _)
    set b' := min T b
    by_cases haT : T ≤ a
    · change c * ‖γ.toFun b' - γ.toFun (min T a)‖ ≤ _
      rw [show b' = T from min_eq_left (haT.trans hab.le), min_eq_left haT, sub_self, norm_zero, mul_zero]
      exact intervalIntegral.integral_nonneg hab.le fun _ _ => Real.sqrt_nonneg _
    · have ha_lt : a < T := lt_of_not_ge haT
      change c * ‖γ.toFun b' - γ.toFun (min T a)‖ ≤ _
      rw [min_eq_right ha_lt.le]
      have hab' : a < b' := lt_min ha_lt hab
      have hb'b : b' ≤ b := min_le_right T b
      have hb'T : b' ≤ T := min_le_left T b
      have hsp_cont := m.continuousOn_speed hab (γ.c1_on i)
      have hnorm_le : ‖γ.toFun b' - γ.toFun a‖ ≤
          ∫ t in a..b', ‖derivWithin γ.toFun (Icc a b) t‖ := by
        have hd_cont : ContinuousOn (derivWithin γ.toFun (Icc a b)) (Icc a b') :=
          ((γ.c1_on i).continuousOn_derivWithin (uniqueDiffOn_Icc hab) le_rfl).mono
            (Icc_subset_Icc_right hb'b)
        have hftc : ∫ t in a..b', derivWithin γ.toFun (Icc a b) t = γ.toFun b' - γ.toFun a :=
          intervalIntegral.integral_eq_sub_of_hasDeriv_right
            (((γ.c1_on i).continuousOn).mono (by rw [uIcc_of_le hab'.le]; exact Icc_subset_Icc_right hb'b))
            (fun t ht => by
              rw [min_eq_left hab'.le, max_eq_right hab'.le] at ht
              have hda : HasDerivAt γ.toFun (derivWithin γ.toFun (Icc a b) t) t :=
                (((γ.c1_on i).differentiableOn one_ne_zero t
                  ⟨ht.1.le, ht.2.le.trans hb'b⟩).hasDerivWithinAt).hasDerivAt
                  (Icc_mem_nhds ht.1 (lt_of_lt_of_le ht.2 hb'b))
              exact hda.hasDerivWithinAt)
            (ContinuousOn.intervalIntegrable (by rwa [uIcc_of_le hab'.le]))
        rw [← hftc]
        exact intervalIntegral.norm_integral_le_integral_norm hab'.le
      have hpt : ∀ t ∈ Icc a b',
          c * ‖derivWithin γ.toFun (Icc a b) t‖ ≤ m.speed γ.toFun (Icc a b) t := by
        intro t ht
        have hv := hbd t ⟨ha0.trans ht.1, ht.2.trans hb'T⟩ (derivWithin γ.toFun (Icc a b) t)
        unfold SmoothMetric2.speed
        rw [← Real.sqrt_sq (mul_nonneg hc.le (norm_nonneg _)), mul_pow]
        exact Real.sqrt_le_sqrt hv
      have hd_int : IntervalIntegrable (fun t => c * ‖derivWithin γ.toFun (Icc a b) t‖)
          MeasureTheory.volume a b' :=
        (ContinuousOn.intervalIntegrable (by
          rw [uIcc_of_le hab'.le]
          exact continuousOn_const.mul
            (((γ.c1_on i).continuousOn_derivWithin (uniqueDiffOn_Icc hab) le_rfl).norm.mono
              (Icc_subset_Icc_right hb'b))))
      calc c * ‖γ.toFun b' - γ.toFun a‖
          ≤ c * ∫ t in a..b', ‖derivWithin γ.toFun (Icc a b) t‖ :=
            mul_le_mul_of_nonneg_left hnorm_le hc.le
        _ = ∫ t in a..b', c * ‖derivWithin γ.toFun (Icc a b) t‖ :=
            (intervalIntegral.integral_const_mul c _).symm
        _ ≤ ∫ t in a..b', m.speed γ.toFun (Icc a b) t :=
            intervalIntegral.integral_mono_on hab'.le hd_int
              (ContinuousOn.intervalIntegrable (hsp_cont.mono (by rw [uIcc_of_le hab'.le]; exact Icc_subset_Icc_right hb'b))) hpt
        _ ≤ ∫ t in a..b, m.speed γ.toFun (Icc a b) t := by
            have hi1 : IntervalIntegrable (m.speed γ.toFun (Icc a b)) MeasureTheory.volume a b' :=
              ContinuousOn.intervalIntegrable (hsp_cont.mono (by rw [uIcc_of_le hab'.le]; exact Icc_subset_Icc_right hb'b))
            have hi2 : IntervalIntegrable (m.speed γ.toFun (Icc a b)) MeasureTheory.volume b' b :=
              ContinuousOn.intervalIntegrable (hsp_cont.mono (by rw [uIcc_of_le hb'b]; exact Icc_subset_Icc_left hab'.le))
            have hsplit := (intervalIntegral.integral_add_adjacent_intervals hi1 hi2).symm
            have hrem : 0 ≤ ∫ t in b'..b, m.speed γ.toFun (Icc a b) t :=
              intervalIntegral.integral_nonneg hb'b fun _ _ => Real.sqrt_nonneg _
            linarith
  have htel : ‖γ.toFun (min T (γ.partition (Fin.last γ.segments))) -
      γ.toFun (min T (γ.partition 0))‖ ≤
      ∑ i : Fin γ.segments,
        ‖γ.toFun (min T (γ.partition i.succ)) - γ.toFun (min T (γ.partition i.castSucc))‖ := by
    let f : ℕ → Euc 2 := fun k =>
      if hk : k < γ.segments + 1 then γ.toFun (min T (γ.partition ⟨k, hk⟩)) else 0
    have hind : ∀ n : ℕ, n ≤ γ.segments →
        ‖f n - f 0‖ ≤ ∑ k ∈ Finset.range n, ‖f (k + 1) - f k‖ := by
      intro n hn
      induction n with
      | zero => simp
      | succ k ih =>
        rw [Finset.sum_range_succ]
        exact (norm_sub_le_norm_sub_add_norm_sub (f (k + 1)) (f k) (f 0)).trans
          (by linarith [ih (Nat.le_of_succ_le hn)])
    have h := hind γ.segments le_rfl
    rw [← Fin.sum_univ_eq_sum_range] at h
    convert h using 1
    · simp [f, Fin.last]
    · refine Finset.sum_congr rfl fun i _ => ?_
      have h1 : i.val + 1 < γ.segments + 1 := Nat.succ_lt_succ i.isLt
      have h2 : i.val < γ.segments + 1 := Nat.lt_succ_of_lt i.isLt
      dsimp [f]; rw [dif_pos h1, dif_pos h2]; rfl
  rw [γ.partition_last, min_eq_left hT1, γ.partition_zero, min_eq_right hT0.le, γ.source] at htel
  calc c * ‖γ.toFun T - x‖
      ≤ c * ∑ i : Fin γ.segments,
          ‖γ.toFun (min T (γ.partition i.succ)) - γ.toFun (min T (γ.partition i.castSucc))‖ :=
        mul_le_mul_of_nonneg_left htel hc.le
    _ = ∑ i : Fin γ.segments,
          c * ‖γ.toFun (min T (γ.partition i.succ)) - γ.toFun (min T (γ.partition i.castSucc))‖ :=
        Finset.mul_sum _ _ _
    _ ≤ m.len γ := Finset.sum_le_sum fun i _ => hseg i

/-- Uniform quadratic equivalence with Euclidean norm on any closed ball `closedBall x₀ R`. -/
lemma SmoothMetric2.equiv_on_closedBall (m : SmoothMetric2) (x₀ : Euc 2) {R : ℝ} (hR : 0 ≤ R) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧
      ∀ p ∈ Metric.closedBall x₀ R, ∀ v : Euc 2,
        c ^ 2 * ‖v‖ ^ 2 ≤ qForm (m.G p) v v ∧ qForm (m.G p) v v ≤ C ^ 2 * ‖v‖ ^ 2 := by
  let K : Set (Euc 2 × Euc 2) := Metric.closedBall x₀ R ×ˢ Metric.sphere (0 : Euc 2) 1
  have hKc : IsCompact K := (isCompact_closedBall x₀ R).prod (isCompact_sphere 0 1)
  have hv1 : mk2 1 0 ∈ Metric.sphere (0 : Euc 2) 1 := by
    rw [mem_sphere_zero_iff_norm, ← sq_eq_sq₀ (norm_nonneg _) zero_le_one, one_pow, norm_sq_euc2]; norm_num
  have hKne : K.Nonempty := ⟨(x₀, mk2 1 0), Metric.mem_closedBall_self hR, hv1⟩
  let φ : Euc 2 × Euc 2 → ℝ := fun pv => qForm (m.G pv.1) pv.2 pv.2
  have hφ : Continuous φ :=
    continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ =>
      (((m.smooth i j).continuous.comp continuous_fst).mul
        ((contDiff_coord i).continuous.comp continuous_snd)).mul
        ((contDiff_coord j).continuous.comp continuous_snd)
  obtain ⟨pv_min, hmin_mem, hmin⟩ := hKc.exists_isMinOn hKne hφ.continuousOn
  obtain ⟨pv_max, hmax_mem, hmax⟩ := hKc.exists_isMaxOn hKne hφ.continuousOn
  have hmin_pos : 0 < φ pv_min := by
    refine m.pos pv_min.1 pv_min.2 fun hz => ?_
    have : ‖pv_min.2‖ = 1 := mem_sphere_zero_iff_norm.mp hmin_mem.2
    rw [hz, norm_zero] at this; exact zero_ne_one this
  have hmax_pos : 0 < φ pv_max := lt_of_lt_of_le hmin_pos (hmin hmax_mem)
  refine ⟨Real.sqrt (φ pv_min), Real.sqrt (φ pv_max),
    Real.sqrt_pos.mpr hmin_pos, Real.sqrt_pos.mpr hmax_pos, fun p hp v => ?_⟩
  rw [Real.sq_sqrt hmin_pos.le, Real.sq_sqrt hmax_pos.le]
  by_cases hv : v = 0
  · subst hv; simp [qForm]
  · have hn : 0 < ‖v‖ := norm_pos_iff.mpr hv
    let u := (‖v‖⁻¹) • v
    have hu : u ∈ Metric.sphere (0 : Euc 2) 1 := by
      rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hn.ne']
    have hsc : qForm (m.G p) v v = φ (p, u) * ‖v‖ ^ 2 := by
      have hvu : v = ‖v‖ • u := by simp [u, smul_smul, mul_inv_cancel₀ hn.ne']
      conv_lhs => rw [hvu]
      dsimp [φ]; simp [qForm_expand]; ring
    rw [hsc]
    exact ⟨mul_le_mul_of_nonneg_right (hmin ⟨hp, hu⟩) (sq_nonneg _),
      mul_le_mul_of_nonneg_right (hmax ⟨hp, hu⟩) (sq_nonneg _)⟩

/-- Local bi-Lipschitz comparison between `m.rdist` and Euclidean norm around any `x₀`. -/
lemma SmoothMetric2.local_biLipschitz (m : SmoothMetric2) (x₀ : Euc 2) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧
      (∀ x ∈ Metric.closedBall x₀ 1, ∀ y ∈ Metric.closedBall x₀ 1,
        m.rdist x y ≤ C * ‖y - x‖) ∧
      (∀ x ∈ Metric.closedBall x₀ (1 / 2), ∀ y : Euc 2,
        c * min (1 / 2) ‖y - x‖ ≤ m.rdist x y) := by
  obtain ⟨c, C, hc, hC, hbd⟩ := m.equiv_on_closedBall x₀ zero_le_one
  refine ⟨c, C, hc, hC, ?_, ?_⟩
  · intro x hx y hy
    refine (m.rdist_le_len (linePWC1 x y)).trans ?_
    have hlen1 : m.len (linePWC1 x y) = ∫ t in (0 : ℝ)..1, m.speed (linePWC1 x y).toFun (Icc 0 1) t := by
      unfold SmoothMetric2.len
      have : (linePWC1 x y).segments = 1 := rfl
      exact Fin.sum_univ_one _
    rw [hlen1]
    have hpt : ∀ t ∈ Icc (0 : ℝ) 1,
        m.speed (linePWC1 x y).toFun (Icc 0 1) t ≤ C * ‖y - x‖ := by
      intro t ht
      have hmem : (linePWC1 x y).toFun t ∈ Metric.closedBall x₀ 1 :=
        (convex_closedBall x₀ 1) hx hy (by linarith [ht.2]) ht.1 (by ring)
      have hd : HasDerivWithinAt (linePWC1 x y).toFun (y - x) (Icc 0 1) t := by
        have h := (((hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_id t)).smul_const x).add
          ((hasDerivAt_id t).smul_const y)
        refine h.hasDerivWithinAt.congr_deriv ?_
        ext i; simp; ring
      have hdw := hd.derivWithin (uniqueDiffOn_Icc zero_lt_one t ht)
      unfold SmoothMetric2.speed; rw [hdw]
      exact Real.sqrt_le_iff.mpr ⟨by positivity,
        by rw [mul_pow]; exact (hbd _ hmem (y - x)).2⟩
    calc (∫ t in (0 : ℝ)..1, m.speed (linePWC1 x y).toFun (Icc 0 1) t)
        ≤ ∫ _ in (0 : ℝ)..1, C * ‖y - x‖ :=
          intervalIntegral.integral_mono_on zero_le_one
            (ContinuousOn.intervalIntegrable (by rw [uIcc_of_le zero_le_one]; exact m.continuousOn_speed zero_lt_one ((linePWC1 x y).c1_on ⟨0, Nat.zero_lt_one⟩)))
            (continuousOn_const.intervalIntegrable) hpt
      _ = C * ‖y - x‖ := by simp
  · intro x hx y
    refine m.le_rdist fun γ => ?_
    by_cases hall : ∀ t ∈ Icc (0 : ℝ) 1, γ.toFun t ∈ Metric.closedBall x₀ 1
    · calc c * min (1 / 2) ‖y - x‖
          ≤ c * ‖γ.toFun 1 - x‖ := by
            rw [γ.target]; exact mul_le_mul_of_nonneg_left (min_le_right _ _) hc.le
        _ ≤ m.len γ :=
            m.prefix_len_le γ zero_lt_one le_rfl hc fun t ht v => (hbd _ (hall t ht) v).1
    · -- First exit time T ∈ (0, 1] with ‖γ T - x₀‖ = 1!
      let S : Set ℝ := {t ∈ Icc (0 : ℝ) 1 | 1 ≤ ‖γ.toFun t - x₀‖}
      have hSne : S.Nonempty := by
        by_contra hemp
        apply hall; intro t ht
        rw [Metric.mem_closedBall, dist_eq_norm]
        by_contra hgt
        exact hemp ⟨t, ht, (lt_of_not_ge hgt).le⟩
      set T := sInf S
      have hS_closed : IsClosed S :=
        ((γ.continuousOn.sub continuousOn_const).norm).preimage_isClosed_of_isClosed
          isClosed_Icc isClosed_Ici
      have hT_mem : T ∈ S := hS_closed.csInf_mem hSne ⟨0, fun t ht => ht.1.1⟩
      have hx_norm : ‖x - x₀‖ ≤ 1 / 2 := by simpa [Metric.mem_closedBall, dist_eq_norm] using hx
      have hT_pos : 0 < T := by
        rcases eq_or_lt_of_le hT_mem.1.1 with h0 | hpos
        · have := hT_mem.2; rw [← h0, γ.source] at this; linarith
        · exact hpos
      have hT_stay : ∀ t ∈ Icc 0 T, γ.toFun t ∈ Metric.closedBall x₀ 1 := by
        intro t ht
        rw [Metric.mem_closedBall, dist_eq_norm]
        rcases eq_or_lt_of_le ht.2 with rfl | hlt
        · -- By IVT from 0 to T, cannot exceed 1 strictly!
          by_contra hgt
          have h1lt : 1 < ‖γ.toFun T - x₀‖ := lt_of_not_ge hgt
          have hcont : ContinuousOn (fun s => ‖γ.toFun s - x₀‖) (Icc 0 T) :=
            ((γ.continuousOn.sub continuousOn_const).norm).mono (Icc_subset_Icc_right hT_mem.1.2)
          obtain ⟨s, hs, hs1⟩ := intermediate_value_Icc hT_pos.le hcont
            ⟨by rw [γ.source]; linarith, h1lt.le⟩
          have hsS : s ∈ S := ⟨⟨hs.1, hs.2.trans hT_mem.1.2⟩, hs1.ge⟩
          have hsT : s < T := lt_of_le_of_ne hs.2 fun he => by rw [he] at hs1; linarith
          exact not_le_of_gt hsT (csInf_le ⟨0, fun u hu => hu.1.1⟩ hsS)
        · by_contra hgt
          exact not_le_of_gt hlt (csInf_le ⟨0, fun u hu => hu.1.1⟩
            ⟨⟨ht.1, hlt.le.trans hT_mem.1.2⟩, (lt_of_not_ge hgt).le⟩)
      have hdist_ge : (1 / 2 : ℝ) ≤ ‖γ.toFun T - x‖ := by
        have := norm_sub_le_norm_sub_add_norm_sub (γ.toFun T) x x₀
        linarith [hT_mem.2]
      calc c * min (1 / 2) ‖y - x‖
          ≤ c * (1 / 2) := mul_le_mul_of_nonneg_left (min_le_left _ _) hc.le
        _ ≤ c * ‖γ.toFun T - x‖ := mul_le_mul_of_nonneg_left hdist_ge hc.le
        _ ≤ m.len γ :=
            m.prefix_len_le γ hT_pos hT_mem.1.2 hc fun t ht v => (hbd _ (hT_stay t ht) v).1

lemma SmoothMetric2.eq_of_rdist_eq_zero (m : SmoothMetric2) {x y : Euc 2}
    (h : m.rdist x y = 0) : x = y := by
  obtain ⟨c, _, hc, _, _, hlo⟩ := m.local_biLipschitz x
  have h1 := hlo x (Metric.mem_closedBall_self (by norm_num)) y
  rw [h] at h1
  have hmin : min (1 / 2) ‖y - x‖ ≤ 0 := nonpos_of_mul_nonpos_right h1 hc
  have hn : ‖y - x‖ ≤ 0 := by
    rcases min_cases (1 / 2 : ℝ) ‖y - x‖ with ⟨h2, _⟩ | ⟨h2, _⟩
    · linarith
    · rwa [← h2]
  exact (sub_eq_zero.mp (norm_le_zero_iff.mp hn)).symm

/-- `1`-field wrapper around `Euc 2` carrying the Riemannian `MetricSpace` of `m` while agreeing
topologically and smoothly with `Euc 2`. -/
structure Surf (m : SmoothMetric2) where
  pt : Euc 2

noncomputable instance (m : SmoothMetric2) : MetricSpace (Surf m) where
  dist a b := m.rdist a.pt b.pt
  dist_self a := m.rdist_self a.pt
  dist_comm a b := m.rdist_comm a.pt b.pt
  dist_triangle a b c := m.rdist_triangle a.pt b.pt c.pt
  eq_of_dist_eq_zero {a b} h := by cases a; cases b; exact congr_arg Surf.mk (m.eq_of_rdist_eq_zero h)

lemma Surf.isOpen_iff (m : SmoothMetric2) (U : Set (Surf m)) :
    IsOpen U ↔ IsOpen (Surf.mk ⁻¹' U) := by
  rw [Metric.isOpen_iff, Metric.isOpen_iff]
  constructor
  · intro h x hx
    obtain ⟨ε, hε, hsub⟩ := h ⟨x⟩ hx
    obtain ⟨_, C, _, hC, hhi, _⟩ := m.local_biLipschitz x
    refine ⟨min 1 (ε / C), lt_min zero_lt_one (div_pos hε hC), fun y hy => hsub ?_⟩
    rw [Metric.mem_ball, dist_eq_norm] at hy
    rw [Metric.mem_ball]
    have hy1 : y ∈ Metric.closedBall x 1 := by
      rw [Metric.mem_closedBall, dist_eq_norm]; exact (hy.trans_le (min_le_left _ _)).le
    have hx1 : x ∈ Metric.closedBall x 1 := Metric.mem_closedBall_self zero_le_one
    calc m.rdist y x = m.rdist x y := m.rdist_comm y x
      _ ≤ C * ‖y - x‖ := hhi x hx1 y hy1
      _ < C * (ε / C) := mul_lt_mul_of_pos_left (hy.trans_le (min_le_right _ _)) hC
      _ = ε := mul_div_cancel₀ ε hC.ne'
  · intro h ⟨x⟩ hx
    obtain ⟨δ, hδ, hsub⟩ := h x hx
    obtain ⟨c, _, hc, _, _, hlo⟩ := m.local_biLipschitz x
    refine ⟨c * min (1 / 2) δ, mul_pos hc (lt_min (by norm_num) hδ), fun ⟨y⟩ hy => hsub ?_⟩
    rw [Metric.mem_ball] at hy
    have h1 : c * min (1 / 2) ‖y - x‖ < c * min (1 / 2) δ :=
      (hlo x (Metric.mem_closedBall_self (by norm_num)) y).trans_lt
        (by rwa [m.rdist_comm])
    have h2 : min (1 / 2) ‖y - x‖ < min (1 / 2) δ := lt_of_mul_lt_mul_left h1 hc.le
    rw [Metric.mem_ball, dist_eq_norm]
    rcases min_cases (1 / 2 : ℝ) ‖y - x‖ with ⟨he, _⟩ | ⟨he, _⟩
    · rw [he] at h2; exfalso; linarith [min_le_left (1 / 2 : ℝ) δ]
    · rw [he] at h2; exact h2.trans_le (min_le_right _ _)

/-- Global coordinate homeomorphism `Surf m ≃ₜ Euc 2`. -/
noncomputable def Surf.chartHomeo (m : SmoothMetric2) : Surf m ≃ₜ Euc 2 where
  toFun := Surf.pt
  invFun := Surf.mk
  left_inv a := by cases a; rfl
  right_inv _ := rfl
  continuous_toFun := continuous_def.mpr fun V hV => (Surf.isOpen_iff m _).mpr hV
  continuous_invFun := continuous_def.mpr fun U hU => (Surf.isOpen_iff m U).mp hU

noncomputable def Surf.globalChart (m : SmoothMetric2) : OpenPartialHomeomorph (Surf m) (Euc 2) :=
  (Surf.chartHomeo m).toOpenPartialHomeomorph

noncomputable instance (m : SmoothMetric2) : ChartedSpace (Euc 2) (Surf m) where
  atlas := {Surf.globalChart m}
  chartAt _ := Surf.globalChart m
  mem_chart_source _ := trivial
  chart_mem_atlas _ := rfl

instance (m : SmoothMetric2) : IsManifold (modelEuc 2) ∞ (Surf m) where
  compatible := by
    rintro e₁ e₂ (rfl : e₁ = Surf.globalChart m) (rfl : e₂ = Surf.globalChart m)
    exact symm_trans_mem_contDiffGroupoid (Surf.globalChart m)

instance (m : SmoothMetric2) : SecondCountableTopology (Surf m) :=
  (Surf.chartHomeo m).secondCountableTopology

instance (m : SmoothMetric2) : ConnectedSpace (Surf m) :=
  Function.Surjective.connectedSpace (Surf.chartHomeo m).symm.surjective
    (Surf.chartHomeo m).symm.continuous

instance (m : SmoothMetric2) : Nonempty (Surf m) := ⟨⟨0⟩⟩

lemma Surf.complete_and_noncompact (m : SmoothMetric2)
    (hcoerc : ∀ B : ℝ, ∃ K : ℝ, ∀ p : Euc 2, K ≤ ‖p‖ → B ≤ m.rdist 0 p) :
    CompleteSpace (Surf m) ∧ NoncompactSpace (Surf m) := by
  refine ⟨Metric.complete_of_cauchySeq_tendsto fun u hu => ?_, ?_⟩
  · obtain ⟨B, hB⟩ := hu.isBounded_range.subset_closedBall ⟨0⟩
    obtain ⟨K, hK⟩ := hcoerc (B + 1)
    have hbdd : ∀ n, (u n).pt ∈ Metric.closedBall (0 : Euc 2) (max K 0) := fun n => by
      rw [Metric.mem_closedBall, dist_zero_right]
      by_contra hgt
      have hge : K ≤ ‖(u n).pt‖ := (le_max_left K 0).trans (lt_of_not_ge hgt).le
      have h1 : B + 1 ≤ dist (⟨0⟩ : Surf m) (u n) := hK (u n).pt hge
      have h2 : dist (u n) ⟨0⟩ ≤ B := hB (mem_range_self n)
      rw [dist_comm] at h2; linarith
    obtain ⟨x, _, φ, hφ_mono, hφ_lim⟩ :=
      (isCompact_closedBall (0 : Euc 2) (max K 0)).tendsto_subseq hbdd
    have hsub : Tendsto (u ∘ φ) atTop (𝓝 ⟨x⟩) := by
      have := (Surf.chartHomeo m).symm.continuous.continuousAt.tendsto.comp hφ_lim
      exact this
    exact ⟨⟨x⟩, tendsto_nhds_of_cauchySeq_of_subseq hu hφ_mono.tendsto_atTop hsub⟩
  · refine ⟨fun hcomp => ?_⟩
    have himg : IsCompact (univ : Set (Euc 2)) := by
      simpa [Set.image_univ, (Surf.chartHomeo m).surjective.range_eq] using
        hcomp.image (Surf.chartHomeo m).continuous
    have hnc : NoncompactSpace (Euc 2) := inferInstance
    exact hnc.1 himg

lemma contDiffAt_norm_euc2 {p : Euc 2} (hp : p ≠ 0) :
    ContDiffAt ℝ ∞ (fun q : Euc 2 => ‖q‖) p := by
  have hsq : ContDiff ℝ ∞ (fun q : Euc 2 => q 0 ^ 2 + q 1 ^ 2) :=
    ((contDiff_coord 0).pow 2).add ((contDiff_coord 1).pow 2)
  have hpos : p 0 ^ 2 + p 1 ^ 2 ≠ 0 := by
    rw [← norm_sq_euc2]; exact (sq_pos_of_pos (norm_pos_iff.mpr hp)).ne'
  have heq : (fun q : Euc 2 => ‖q‖) = fun q => Real.sqrt (q 0 ^ 2 + q 1 ^ 2) := funext fun q => by
    rw [← norm_sq_euc2, Real.sqrt_sq (norm_nonneg q)]
  rw [heq]; exact hsq.contDiffAt.sqrt hpos

lemma hasFDerivAt_norm_euc2 {p : Euc 2} (hp : p ≠ 0) :
    HasFDerivAt (fun q : Euc 2 => ‖q‖)
      ((‖p‖⁻¹ * p 0) • (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)) +
        (‖p‖⁻¹ * p 1) • (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2))) p := by
  have hnp : 0 < ‖p‖ := norm_pos_iff.mpr hp
  have heq : (fun q : Euc 2 => ‖q‖) = fun q => Real.sqrt (q 0 ^ 2 + q 1 ^ 2) := funext fun q => by
    rw [← norm_sq_euc2, Real.sqrt_sq (norm_nonneg q)]
  rw [heq]
  have d0 := (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).hasFDerivAt (x := p)
  have d1 := (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).hasFDerivAt (x := p)
  have hp2 : p 0 ^ 2 + p 1 ^ 2 ≠ 0 := by rw [← norm_sq_euc2 p]; positivity
  have dsq := ((d0.pow 2).add (d1.pow 2)).sqrt hp2
  refine dsq.congr_fderiv (ContinuousLinearMap.ext fun v => ?_)
  have hsr : Real.sqrt (p 0 ^ 2 + p 1 ^ 2) = ‖p‖ := by
    rw [← norm_sq_euc2 p, Real.sqrt_sq hnp.le]
  have := hnp.ne'
  simp only [smul_apply, add_apply, smul_eq_mul, nsmul_eq_mul, Nat.cast_ofNat,
    Nat.add_one_sub_one, pow_one, Pi.add_apply]
  change (1 / (2 * Real.sqrt (p 0 ^ 2 + p 1 ^ 2))) * (2 * p 0 * v 0 + 2 * p 1 * v 1) =
    ‖p‖⁻¹ * p 0 * v 0 + ‖p‖⁻¹ * p 1 * v 1
  rw [hsr]; field_simp

private lemma contDiff_entire_series :
    ∀ {c : ℕ → ℝ}, (∀ A : ℝ, 0 < A → Summable fun m : ℕ => |c m| * A ^ m) →
      ContDiff ℝ ∞ (fun w => ∑' m : ℕ, c m * w ^ m) := by
  have hbound_shift : ∀ {c : ℕ → ℝ},
      (∀ A : ℝ, 0 < A → Summable fun m : ℕ => |c m| * A ^ m) →
      ∀ A : ℝ, 0 < A → Summable fun m : ℕ => |((m : ℝ) + 1) * c (m + 1)| * A ^ m := by
    intro c hc A hA
    have h2 : Summable fun m : ℕ => (1 / A) * (|c (m + 1)| * (2 * A) ^ (m + 1)) :=
      ((_root_.summable_nat_add_iff 1).mpr (hc (2 * A) (by linarith))).mul_left (1 / A)
    refine Summable.of_nonneg_of_le (fun _ => by positivity) (fun m => ?_) h2
    have hm2 : (m : ℝ) + 1 ≤ 2 ^ (m + 1) := by
      exact_mod_cast (Nat.lt_two_pow_self (n := m + 1)).le
    rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < (m : ℝ) + 1), mul_pow,
      pow_succ (A : ℝ), show (1 / A) * (|c (m + 1)| * (2 ^ (m + 1) * (A ^ m * A))) =
        2 ^ (m + 1) * |c (m + 1)| * A ^ m by field_simp]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hm2 (abs_nonneg _)) (pow_nonneg hA.le m)
  have hderiv_series : ∀ {c : ℕ → ℝ}
      (hc : ∀ A : ℝ, 0 < A → Summable fun m : ℕ => |c m| * A ^ m) (w : ℝ),
      HasDerivAt (fun x => ∑' m : ℕ, c m * x ^ m)
        (∑' m : ℕ, ((m : ℝ) + 1) * c (m + 1) * w ^ m) w := by
    intro c hc w
    set A : ℝ := |w| + 1
    have hA : 0 < A := by positivity
    let u : ℕ → ℝ := fun m =>
      match m with
      | 0 => 0
      | k + 1 => |((k : ℝ) + 1) * c (k + 1)| * A ^ k
    have hu : Summable u := by
      rw [← _root_.summable_nat_add_iff 1]
      exact hbound_shift hc A hA
    have hsum0 : Summable fun m : ℕ => c m * w ^ m :=
      Summable.of_norm_bounded (hc A hA) fun m => by
        rw [Real.norm_eq_abs, abs_mul, abs_pow]
        exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg w) (by dsimp [A]; linarith) m)
          (abs_nonneg _)
    have hhd : ∀ (m : ℕ) (x : Metric.ball (0 : ℝ) A),
        HasDerivAt (fun y => c m * y ^ m)
          (match m with | 0 => 0 | k + 1 => ((k : ℝ) + 1) * c (k + 1) * (x : ℝ) ^ k) x := by
      intro m x
      cases m with
      | zero => simpa using hasDerivAt_const (x : ℝ) (c 0)
      | succ k =>
        have h := ((hasDerivAt_pow (k + 1) (x : ℝ)).const_mul (c (k + 1)))
        refine h.congr_deriv ?_; push_cast; ring
    have hbd : ∀ (m : ℕ) (x : Metric.ball (0 : ℝ) A),
        ‖(match m with | 0 => (0 : ℝ) | k + 1 => ((k : ℝ) + 1) * c (k + 1) * (x : ℝ) ^ k)‖ ≤
          u m := by
      intro m x; cases m with
      | zero => simp [u]
      | succ k =>
        have hx : |(x : ℝ)| ≤ A := by
          have := x.2; rw [Metric.mem_ball, Real.dist_eq, sub_zero] at this; exact this.le
        simp only [u, Real.norm_eq_abs]
        rw [abs_mul, abs_pow]
        exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) hx k) (abs_nonneg _)
    have hw_mem : w ∈ Metric.ball (0 : ℝ) A := by
      rw [Metric.mem_ball, Real.dist_eq, sub_zero]; dsimp [A]; linarith
    have hts := hasDerivAt_tsum_of_isPreconnected (g' := fun m (x : ℝ) =>
        match m with | 0 => (0 : ℝ) | k + 1 => ((k : ℝ) + 1) * c (k + 1) * x ^ k)
      hu Metric.isOpen_ball (convex_ball (0 : ℝ) A).isPreconnected
      (fun m x hx => hhd m ⟨x, hx⟩) (fun m x hx => hbd m ⟨x, hx⟩) hw_mem hsum0 hw_mem
    refine hts.congr_deriv ?_
    have hsm : Summable (fun m : ℕ => match m with | 0 => (0 : ℝ) | k + 1 => ((k : ℝ) + 1) * c (k + 1) * w ^ k) :=
      Summable.of_norm_bounded hu fun m => hbd m ⟨w, hw_mem⟩
    rw [hsm.tsum_eq_zero_add]; simp
  have hfin : ∀ (k : ℕ) {c : ℕ → ℝ},
      (∀ A : ℝ, 0 < A → Summable fun m : ℕ => |c m| * A ^ m) →
      ContDiff ℝ k (fun w => ∑' m : ℕ, c m * w ^ m) := by
    intro k; induction k with
    | zero =>
      intro c hc
      exact contDiff_zero.mpr (continuous_iff_continuousAt.mpr fun w => (hderiv_series hc w).continuousAt)
    | succ k ih =>
      intro c hc
      rw [show ((k + 1 : ℕ) : WithTop ℕ∞) = (k : WithTop ℕ∞) + 1 from rfl]
      refine contDiff_succ_iff_deriv.mpr
        ⟨fun w => (hderiv_series hc w).differentiableAt, fun h => by simp at h, by
          have hdeq : deriv (fun w => ∑' m : ℕ, c m * w ^ m) =
              fun w => ∑' m : ℕ, (((m : ℝ) + 1) * c (m + 1)) * w ^ m :=
            funext fun w => (hderiv_series hc w).deriv
          rw [hdeq]; exact ih (hbound_shift hc)⟩
  intro c hc
  exact contDiff_infty.mpr fun k => hfin k hc

/-- Smooth function `hSph` with `z^2 - sin^2 z = z^4 * hSph (z^2)` for all `z : ℝ`. -/
lemma exists_hSph :
    ∃ hSph : ℝ → ℝ, ContDiff ℝ ∞ hSph ∧
      ∀ z : ℝ, z ^ 2 - Real.sin z ^ 2 = z ^ 4 * hSph (z ^ 2) := by
  let c : ℕ → ℝ := fun m => (-1 : ℝ) ^ m * (2 : ℝ) ^ (2 * m + 3) / ((2 * m + 4).factorial : ℝ)
  have hc : ∀ A : ℝ, 0 < A → Summable fun m : ℕ => |c m| * A ^ m := by
    intro A hA
    set B : ℝ := 2 * Real.sqrt A
    have hB : 0 ≤ B := by positivity
    have hexp : Summable fun n : ℕ => B ^ n / (n.factorial : ℝ) :=
      Real.summable_pow_div_factorial B
    have hsub : Summable fun m : ℕ => B ^ (2 * m + 4) / ((2 * m + 4).factorial : ℝ) :=
      hexp.comp_injective fun i j h => by omega
    have hBpos : 0 < B := by positivity
    refine Summable.of_nonneg_of_le (fun _ => by positivity) (fun m => ?_)
      (hsub.mul_left (1 / (2 * A ^ 2)))
    have hpow : B ^ (2 * m + 4) = (2 : ℝ) ^ (2 * m + 4) * A ^ (m + 2) := by
      dsimp [B]; rw [mul_pow]
      have : Real.sqrt A ^ (2 * m + 4) = A ^ (m + 2) := by
        rw [show 2 * m + 4 = 2 * (m + 2) by ring, pow_mul, Real.sq_sqrt hA.le]
      rw [this]
    have hfac : (0 : ℝ) < ((2 * m + 4).factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos _)
    have habs : |c m| = (2 : ℝ) ^ (2 * m + 3) / ((2 * m + 4).factorial : ℝ) := by
      dsimp [c]; rw [abs_div, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
        abs_of_pos (by positivity), abs_of_pos hfac]
    rw [habs, hpow]
    have h24 : (2 : ℝ) ^ (2 * m + 4) = 2 * (2 : ℝ) ^ (2 * m + 3) := by
      rw [show 2 * m + 4 = (2 * m + 3) + 1 by ring, pow_succ]; ring
    have hA2 : A ^ (m + 2) = A ^ 2 * A ^ m := by rw [pow_add]; ring
    rw [h24, hA2]; have := hA.ne'; have := hfac.ne'; apply le_of_eq; field_simp
  refine ⟨fun w => ∑' m : ℕ, c m * w ^ m, contDiff_entire_series hc, fun z => ?_⟩
  have hcos : HasSum (fun n : ℕ => (-1 : ℝ) ^ n * (2 * z) ^ (2 * n) / ((2 * n).factorial : ℝ))
      (Real.cos (2 * z)) := Real.hasSum_cos (2 * z)
  have hshift := (hasSum_nat_add_iff' 2).mpr hcos
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.factorial,
    Nat.cast_mul, Nat.cast_one] at hshift
  have hterm : (fun m : ℕ =>
      (-1 : ℝ) ^ (m + 2) * (2 * z) ^ (2 * (m + 2)) / ((2 * (m + 2)).factorial : ℝ)) =
      fun m : ℕ => 2 * (z ^ 4 * (c m * (z ^ 2) ^ m)) := funext fun m => by
    dsimp [c]
    have h1 : (-1 : ℝ) ^ (m + 2) = (-1 : ℝ) ^ m := by rw [pow_add]; norm_num
    have h2 : 2 * (m + 2) = 2 * m + 4 := by ring
    rw [h1, h2, mul_pow, show (2 : ℝ) ^ (2 * m + 4) = 2 * (2 : ℝ) ^ (2 * m + 3) by
      rw [show 2 * m + 4 = (2 * m + 3) + 1 by ring, pow_succ]; ring,
      show z ^ (2 * m + 4) = z ^ 4 * (z ^ 2) ^ m by rw [← pow_mul, ← pow_add]; ring]
    ring
  rw [hterm] at hshift
  have hts : 2 * (z ^ 4 * ∑' m : ℕ, c m * (z ^ 2) ^ m) =
      Real.cos (2 * z) - (1 - 2 * z ^ 2) := by
    have h1 := hshift.tsum_eq
    rw [tsum_mul_left, tsum_mul_left] at h1
    rw [h1]; norm_num; ring
  have htrig : Real.cos (2 * z) = 1 - 2 * Real.sin z ^ 2 := by
    have := Real.cos_two_mul z
    have := Real.sin_sq_add_cos_sq z
    linarith
  linarith

/-! ### 2. Polar angle `argEuc`, smooth local branches, and `C^1` angle lifting -/

noncomputable def argEuc (p : Euc 2) : ℝ :=
  Complex.arg ((p 0 : ℂ) + (p 1 : ℂ) * Complex.I)

lemma norm_cos_sin_argEuc (p : Euc 2) :
    ‖p‖ * Real.cos (argEuc p) = p 0 ∧ ‖p‖ * Real.sin (argEuc p) = p 1 := by
  let z : ℂ := (p 0 : ℂ) + (p 1 : ℂ) * Complex.I
  have hnz : ‖z‖ = ‖p‖ := by
    have hre : z.re = p 0 := by simp [z]
    have him : z.im = p 1 := by simp [z]
    rw [← sq_eq_sq₀ (norm_nonneg z) (norm_nonneg p), Complex.sq_norm, norm_sq_euc2,
      Complex.normSq_apply, hre, him]; ring
  have hre : z.re = p 0 := by simp [z]
  have him : z.im = p 1 := by simp [z]
  exact ⟨by rw [← hnz, ← hre]; exact Complex.norm_mul_cos_arg z,
    by rw [← hnz, ← him]; exact Complex.norm_mul_sin_arg z⟩

lemma eq_add_int_mul_two_pi_of_cos_sin {α β : ℝ}
    (hc : Real.cos α = Real.cos β) (hs : Real.sin α = Real.sin β) :
    ∃ k : ℤ, α = β + k * (2 * Real.pi) := by
  have h1 : Complex.exp (α * Complex.I) = Complex.exp (β * Complex.I) := by
    rw [Complex.exp_mul_I, Complex.exp_mul_I]
    simp [← Complex.ofReal_cos, ← Complex.ofReal_sin, hc, hs]
  obtain ⟨k, hk⟩ := Complex.exp_eq_exp_iff_exists_int.mp h1
  refine ⟨k, ?_⟩
  have hmul : (α : ℂ) * Complex.I = ((β + k * (2 * Real.pi) : ℝ) : ℂ) * Complex.I := by
    push_cast; linear_combination hk
  exact Complex.ofReal_injective (mul_right_cancel₀ Complex.I_ne_zero hmul)

/-- Smooth local branch of `argEuc` near any `p₀ ≠ 0`. -/
lemma exists_smooth_angle {p₀ : Euc 2} (hp₀ : p₀ ≠ 0) :
    ∃ θ : Euc 2 → ℝ, ContDiffAt ℝ ∞ θ p₀ ∧
      (∀ᶠ q in 𝓝 p₀,
        ‖q‖ * Real.cos (θ q) = q 0 ∧ ‖q‖ * Real.sin (θ q) = q 1 ∧
        ∃ k : ℤ, argEuc q = θ q + k * (2 * Real.pi)) ∧
      (∀ᶠ q in 𝓝 p₀, ∀ v : Euc 2,
        fderiv ℝ θ q v = (q 0 * v 1 - q 1 * v 0) / ‖q‖ ^ 2) := by
  have hfinish : ∀ θ : Euc 2 → ℝ, ContDiffAt ℝ ∞ θ p₀ →
      (∀ᶠ q in 𝓝 p₀, ‖q‖ * Real.cos (θ q) = q 0 ∧ ‖q‖ * Real.sin (θ q) = q 1) →
      ∃ θ : Euc 2 → ℝ, ContDiffAt ℝ ∞ θ p₀ ∧
        (∀ᶠ q in 𝓝 p₀,
          ‖q‖ * Real.cos (θ q) = q 0 ∧ ‖q‖ * Real.sin (θ q) = q 1 ∧
          ∃ k : ℤ, argEuc q = θ q + k * (2 * Real.pi)) ∧
        (∀ᶠ q in 𝓝 p₀, ∀ v : Euc 2,
          fderiv ℝ θ q v = (q 0 * v 1 - q 1 * v 0) / ‖q‖ ^ 2) := by
    intro θ hθ hcs
    have hne : ∀ᶠ q in 𝓝 p₀, q ≠ 0 := isOpen_compl_singleton.mem_nhds hp₀
    have hcs' : ∀ᶠ q in 𝓝 p₀,
        ‖q‖ * Real.cos (θ q) = q 0 ∧ ‖q‖ * Real.sin (θ q) = q 1 ∧
        ∃ k : ℤ, argEuc q = θ q + k * (2 * Real.pi) := by
      filter_upwards [hcs, hne] with q ⟨hc, hs⟩ hq
      have hnq : ‖q‖ ≠ 0 := norm_ne_zero_iff.mpr hq
      have ⟨ac, as⟩ := norm_cos_sin_argEuc q
      exact ⟨hc, hs, eq_add_int_mul_two_pi_of_cos_sin
        (mul_left_cancel₀ hnq (ac.trans hc.symm)) (mul_left_cancel₀ hnq (as.trans hs.symm))⟩
    obtain ⟨U, hU, hθU⟩ := hθ.contDiffOn (m := 1) (by simp) (by simp)
    have hfd : ∀ᶠ q in 𝓝 p₀, ∀ v : Euc 2,
        fderiv ℝ θ q v = (q 0 * v 1 - q 1 * v 0) / ‖q‖ ^ 2 := by
      filter_upwards [eventually_mem_nhds_iff.mpr hU, eventually_eventually_nhds.mpr hcs, hne]
        with q hqU (hloc : ∀ᶠ x in 𝓝 q, ‖x‖ * Real.cos (θ x) = x 0 ∧ ‖x‖ * Real.sin (θ x) = x 1)
          hq v
      have hdθ := ((hθU.contDiffAt hqU).differentiableAt one_ne_zero).hasFDerivAt
      have hdn := hasFDerivAt_norm_euc2 hq
      have h0 : fderiv ℝ (fun x : Euc 2 => ‖x‖ * Real.cos (θ x)) q v = v 0 := by
        have he0 : (fun x : Euc 2 => ‖x‖ * Real.cos (θ x)) =ᶠ[𝓝 q] fun x => x 0 := hloc.mono fun x hx => hx.1
        rw [he0.fderiv_eq]; exact congr_arg (fun L => L v) (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).fderiv
      have h1 : fderiv ℝ (fun x : Euc 2 => ‖x‖ * Real.sin (θ x)) q v = v 1 := by
        have he1 : (fun x : Euc 2 => ‖x‖ * Real.sin (θ x)) =ᶠ[𝓝 q] fun x => x 1 := hloc.mono fun x hx => hx.2
        rw [he1.fderiv_eq]; exact congr_arg (fun L => L v) (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).fderiv
      have dc := (hdn.mul (Real.hasDerivAt_cos (θ q) |>.comp_hasFDerivAt q hdθ)).fderiv
      have ds := (hdn.mul (Real.hasDerivAt_sin (θ q) |>.comp_hasFDerivAt q hdθ)).fderiv
      change fderiv ℝ ((fun x => ‖x‖) * (Real.cos ∘ θ)) q v = v 0 at h0
      change fderiv ℝ ((fun x => ‖x‖) * (Real.sin ∘ θ)) q v = v 1 at h1
      rw [dc] at h0; rw [ds] at h1
      change ‖q‖ * (-Real.sin (θ q) * fderiv ℝ θ q v) + Real.cos (θ q) * (‖q‖⁻¹ * q 0 * v 0 + ‖q‖⁻¹ * q 1 * v 1) = v 0 at h0
      change ‖q‖ * (Real.cos (θ q) * fderiv ℝ θ q v) + Real.sin (θ q) * (‖q‖⁻¹ * q 0 * v 0 + ‖q‖⁻¹ * q 1 * v 1) = v 1 at h1
      have ⟨qc, qs⟩ := hloc.self_of_nhds
      have hnq : 0 < ‖q‖ := norm_pos_iff.mpr hq
      have hsc : Real.cos (θ q) = q 0 / ‖q‖ := by rw [eq_div_iff hnq.ne']; linarith
      have hss : Real.sin (θ q) = q 1 / ‖q‖ := by rw [eq_div_iff hnq.ne']; linarith
      rw [hsc, hss] at h0 h1
      have hcomb : q 0 * v 1 - q 1 * v 0 = (q 0 ^ 2 + q 1 ^ 2) * fderiv ℝ θ q v := by
        have := hnq.ne'
        have e0 : ‖q‖ * (-(q 1 / ‖q‖) * fderiv ℝ θ q v) = -q 1 * fderiv ℝ θ q v := by
          field_simp
        have e1 : ‖q‖ * (q 0 / ‖q‖ * fderiv ℝ θ q v) = q 0 * fderiv ℝ θ q v := by
          field_simp
        have f0 : q 0 / ‖q‖ * (‖q‖⁻¹ * q 0 * v 0 + ‖q‖⁻¹ * q 1 * v 1) =
            q 0 * (q 0 * v 0 + q 1 * v 1) / ‖q‖ ^ 2 := by field_simp
        have f1 : q 1 / ‖q‖ * (‖q‖⁻¹ * q 0 * v 0 + ‖q‖⁻¹ * q 1 * v 1) =
            q 1 * (q 0 * v 0 + q 1 * v 1) / ‖q‖ ^ 2 := by field_simp
        rw [e0, f0] at h0; rw [e1, f1] at h1
        linear_combination q 0 * h1.symm - q 1 * h0.symm
      rw [← norm_sq_euc2] at hcomb
      rw [eq_div_iff (sq_pos_of_pos hnq).ne', hcomb, mul_comm]
    exact ⟨θ, hθ, hcs', hfd⟩
  by_cases hx : p₀ 0 ≠ 0
  · rcases lt_or_gt_of_ne hx with hneg | hpos
    · refine hfinish (fun q => Real.arctan (q 1 / q 0) + Real.pi) ?_ ?_
      · exact ((Real.contDiff_arctan.contDiffAt.comp p₀
          ((contDiff_coord 1).contDiffAt.div (contDiff_coord 0).contDiffAt hx)).add
          contDiffAt_const)
      · filter_upwards [(contDiff_coord 0).continuous.isOpen_preimage _ isOpen_Iio |>.mem_nhds hneg]
          with q (hq : q 0 < 0)
        rw [Real.cos_add_pi, Real.sin_add_pi, Real.cos_arctan, Real.sin_arctan]
        have hsq : Real.sqrt (1 + (q 1 / q 0) ^ 2) = ‖q‖ / (-q 0) := by
          have : 1 + (q 1 / q 0) ^ 2 = (‖q‖ / (-q 0)) ^ 2 := by
            have hns := norm_sq_euc2 q; rw [div_pow, div_pow, neg_sq]; have := hq.ne; field_simp; linarith
          rw [this, Real.sqrt_sq (div_nonneg (norm_nonneg q) (by linarith))]
        rw [hsq]
        have hnq : ‖q‖ ≠ 0 := (norm_pos_iff.mpr fun h => hq.ne (by simp [h])).ne'
        have := hq.ne
        exact ⟨by field_simp, by field_simp⟩
    · refine hfinish (fun q => Real.arctan (q 1 / q 0))
        (Real.contDiff_arctan.contDiffAt.comp p₀
          ((contDiff_coord 1).contDiffAt.div (contDiff_coord 0).contDiffAt hx)) ?_
      filter_upwards [(contDiff_coord 0).continuous.isOpen_preimage _ isOpen_Ioi |>.mem_nhds hpos]
        with q (hq : 0 < q 0)
      rw [Real.cos_arctan, Real.sin_arctan]
      have hsq : Real.sqrt (1 + (q 1 / q 0) ^ 2) = ‖q‖ / q 0 := by
        have : 1 + (q 1 / q 0) ^ 2 = (‖q‖ / q 0) ^ 2 := by
          have hns := norm_sq_euc2 q; rw [div_pow, div_pow]; have := hq.ne'; field_simp; linarith
        rw [this, Real.sqrt_sq (div_nonneg (norm_nonneg q) hq.le)]
      rw [hsq]
      have hnq : ‖q‖ ≠ 0 := (norm_pos_iff.mpr fun h => hq.ne' (by simp [h])).ne'
      have := hq.ne'
      exact ⟨by field_simp, by field_simp⟩
  · push Not at hx
    have hy : p₀ 1 ≠ 0 := fun h1 => hp₀ (euc2_ext hx h1)
    rcases lt_or_gt_of_ne hy with hneg | hpos
    · refine hfinish (fun q => -(Real.pi / 2) - Real.arctan (q 0 / q 1))
        (contDiffAt_const.sub (Real.contDiff_arctan.contDiffAt.comp p₀
          ((contDiff_coord 0).contDiffAt.div (contDiff_coord 1).contDiffAt hy))) ?_
      filter_upwards [(contDiff_coord 1).continuous.isOpen_preimage _ isOpen_Iio |>.mem_nhds hneg]
        with q (hq : q 1 < 0)
      have hc : Real.cos (-(Real.pi / 2) - Real.arctan (q 0 / q 1)) =
          -Real.sin (Real.arctan (q 0 / q 1)) := by
        rw [show -(Real.pi / 2) - Real.arctan (q 0 / q 1) = -(Real.arctan (q 0 / q 1) + Real.pi / 2) by ring,
          Real.cos_neg, Real.cos_add_pi_div_two]
      have hs : Real.sin (-(Real.pi / 2) - Real.arctan (q 0 / q 1)) =
          -Real.cos (Real.arctan (q 0 / q 1)) := by
        rw [show -(Real.pi / 2) - Real.arctan (q 0 / q 1) = -(Real.arctan (q 0 / q 1) + Real.pi / 2) by ring,
          Real.sin_neg, Real.sin_add_pi_div_two]
      rw [hc, hs, Real.sin_arctan, Real.cos_arctan]
      have hsq : Real.sqrt (1 + (q 0 / q 1) ^ 2) = ‖q‖ / (-q 1) := by
        have : 1 + (q 0 / q 1) ^ 2 = (‖q‖ / (-q 1)) ^ 2 := by
          have hns := norm_sq_euc2 q; rw [div_pow, div_pow, neg_sq]; have := hq.ne; field_simp; linarith
        rw [this, Real.sqrt_sq (div_nonneg (norm_nonneg q) (by linarith))]
      rw [hsq]
      have hnq : ‖q‖ ≠ 0 := (norm_pos_iff.mpr fun h => hq.ne (by simp [h])).ne'
      have := hq.ne
      exact ⟨by field_simp, by field_simp⟩
    · refine hfinish (fun q => Real.pi / 2 - Real.arctan (q 0 / q 1))
        (contDiffAt_const.sub (Real.contDiff_arctan.contDiffAt.comp p₀
          ((contDiff_coord 0).contDiffAt.div (contDiff_coord 1).contDiffAt hy))) ?_
      filter_upwards [(contDiff_coord 1).continuous.isOpen_preimage _ isOpen_Ioi |>.mem_nhds hpos]
        with q (hq : 0 < q 1)
      rw [Real.cos_pi_div_two_sub, Real.sin_pi_div_two_sub, Real.sin_arctan, Real.cos_arctan]
      have hsq : Real.sqrt (1 + (q 0 / q 1) ^ 2) = ‖q‖ / q 1 := by
        have : 1 + (q 0 / q 1) ^ 2 = (‖q‖ / q 1) ^ 2 := by
          have hns := norm_sq_euc2 q; rw [div_pow, div_pow]; have := hq.ne'; field_simp; linarith
        rw [this, Real.sqrt_sq (div_nonneg (norm_nonneg q) hq.le)]
      rw [hsq]
      have hnq : ‖q‖ ≠ 0 := (norm_pos_iff.mpr fun h => hq.ne' (by simp [h])).ne'
      have := hq.ne'
      exact ⟨by field_simp, by field_simp⟩

/-- `C^1` polar-angle lift on a closed interval `[a, b]` for any `C^1` curve avoiding `0`. -/
lemma lift_angle_Icc {γ : ℝ → Euc 2} {a b : ℝ} (hab : a < b)
    (hγ : ContDiffOn ℝ 1 γ (Icc a b)) (hne : ∀ t ∈ Icc a b, γ t ≠ 0)
    (θ₀ : ℝ) (h0 : ‖γ a‖ * Real.cos θ₀ = γ a 0 ∧ ‖γ a‖ * Real.sin θ₀ = γ a 1) :
    ∃ θ : ℝ → ℝ, θ a = θ₀ ∧
      (∀ t ∈ Icc a b, ‖γ t‖ * Real.cos (θ t) = γ t 0 ∧ ‖γ t‖ * Real.sin (θ t) = γ t 1) ∧
      (∀ t ∈ Icc a b,
        let v := derivWithin γ (Icc a b) t
        HasDerivWithinAt θ ((γ t 0 * v 1 - γ t 1 * v 0) / ‖γ t‖ ^ 2) (Icc a b) t) := by
  let angV : ℝ → ℝ := fun t =>
    let v := derivWithin γ (Icc a b) t
    (γ t 0 * v 1 - γ t 1 * v 0) / ‖γ t‖ ^ 2
  have hd_cont : ContinuousOn (derivWithin γ (Icc a b)) (Icc a b) :=
    hγ.continuousOn_derivWithin (uniqueDiffOn_Icc hab) le_rfl
  have hangV_cont : ContinuousOn angV (Icc a b) := by
    refine ContinuousOn.div ?_ ((hγ.continuousOn.norm).pow 2)
      fun t ht => (sq_pos_of_pos (norm_pos_iff.mpr (hne t ht))).ne'
    exact (((contDiff_coord 0).continuous.comp_continuousOn hγ.continuousOn).mul
      ((contDiff_coord 1).continuous.comp_continuousOn hd_cont)).sub
      (((contDiff_coord 1).continuous.comp_continuousOn hγ.continuousOn).mul
        ((contDiff_coord 0).continuous.comp_continuousOn hd_cont))
  let θ : ℝ → ℝ := fun t => θ₀ + ∫ s in a..t, angV s
  let angExt : ℝ → ℝ := fun t => angV (max a (min b t))
  have hclamp : Continuous (fun t : ℝ => max a (min b t)) :=
    continuous_const.sup (continuous_const.inf continuous_id)
  have hclamp_mem : ∀ t : ℝ, max a (min b t) ∈ Icc a b :=
    fun t => ⟨le_max_left _ _, max_le hab.le (min_le_left _ _)⟩
  have hclamp_eq : ∀ t ∈ Icc a b, max a (min b t) = t :=
    fun t ht => by rw [min_eq_right ht.2, max_eq_right ht.1]
  have hangExt_cont : Continuous angExt := hangV_cont.comp_continuous hclamp hclamp_mem
  have hθ_eq : ∀ t ∈ Icc a b, θ t = θ₀ + ∫ s in a..t, angExt s := fun t ht => by
    dsimp [θ]; congr 1
    refine intervalIntegral.integral_congr fun s hs => ?_
    rw [uIcc_of_le ht.1] at hs
    dsimp [angExt]; rw [hclamp_eq s ⟨hs.1, hs.2.trans ht.2⟩]
  have hθ_hd : ∀ t ∈ Icc a b, HasDerivWithinAt θ (angV t) (Icc a b) t := fun t ht => by
    have hda : HasDerivAt (fun u => θ₀ + ∫ s in a..u, angExt s) (angExt t) t := by
      simpa using (intervalIntegral.integral_hasDerivAt_right
        (hangExt_cont.intervalIntegrable a t)
        (hangExt_cont.stronglyMeasurableAtFilter MeasureTheory.volume (𝓝 t))
        hangExt_cont.continuousAt).const_add θ₀
    have heq : angExt t = angV t := by dsimp [angExt]; rw [hclamp_eq t ht]
    rw [heq] at hda
    exact hda.hasDerivWithinAt.congr (fun s hs => hθ_eq s hs) (hθ_eq t ht)
  have hθa : θ a = θ₀ := by simp [θ]
  refine ⟨θ, hθa, ?_, hθ_hd⟩
  -- Check that g(t) = (γ₀ cos θ + γ₁ sin θ - ‖γ‖)^2 + (-γ₀ sin θ + γ₁ cos θ)^2 has deriv 0!
  let u1 : ℝ → ℝ := fun t => (γ t 0 * Real.cos (θ t) + γ t 1 * Real.sin (θ t)) / ‖γ t‖
  let u2 : ℝ → ℝ := fun t => (-γ t 0 * Real.sin (θ t) + γ t 1 * Real.cos (θ t)) / ‖γ t‖
  have hderiv_u : ∀ t ∈ Icc a b,
      HasDerivWithinAt u1 0 (Icc a b) t ∧ HasDerivWithinAt u2 0 (Icc a b) t := by
    intro t ht
    set q := γ t; set v := derivWithin γ (Icc a b) t
    have hnq : 0 < ‖q‖ := norm_pos_iff.mpr (hne t ht)
    have hdγ := (hγ.differentiableOn one_ne_zero t ht).hasDerivWithinAt
    have hd0 : HasDerivWithinAt (fun s => γ s 0) (v 0) (Icc a b) t :=
      (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).hasFDerivAt.comp_hasDerivWithinAt t hdγ
    have hd1 : HasDerivWithinAt (fun s => γ s 1) (v 1) (Icc a b) t :=
      (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).hasFDerivAt.comp_hasDerivWithinAt t hdγ
    have hdn : HasDerivWithinAt (fun s => ‖γ s‖) ((q 0 * v 0 + q 1 * v 1) / ‖q‖) (Icc a b) t := by
      refine ((hasFDerivAt_norm_euc2 (hne t ht)).comp_hasDerivWithinAt t hdγ).congr_deriv ?_
      change ‖q‖⁻¹ * q 0 * v 0 + ‖q‖⁻¹ * q 1 * v 1 = _
      have := hnq.ne'; field_simp
    have hdc : HasDerivWithinAt (fun s => Real.cos (θ s)) (-Real.sin (θ t) * angV t) (Icc a b) t :=
      (Real.hasDerivAt_cos (θ t)).comp_hasDerivWithinAt t (hθ_hd t ht)
    have hds : HasDerivWithinAt (fun s => Real.sin (θ s)) (Real.cos (θ t) * angV t) (Icc a b) t :=
      (Real.hasDerivAt_sin (θ t)).comp_hasDerivWithinAt t (hθ_hd t ht)
    have h1 := ((hd0.mul hdc).add (hd1.mul hds)).div hdn hnq.ne'
    have h2 := ((hd0.neg.mul hds).add (hd1.mul hdc)).div hdn hnq.ne'
    have hnsq : ‖q‖ ^ 2 = q 0 ^ 2 + q 1 ^ 2 := norm_sq_euc2 q
    have hnq_ne := hnq.ne'
    have hnsq_ne : q 0 ^ 2 + q 1 ^ 2 ≠ 0 := by rw [← hnsq]; positivity
    refine ⟨h1.congr_deriv ?_, h2.congr_deriv ?_⟩
    · simp only [angV, Pi.add_apply, Pi.mul_apply, show γ t = q from rfl, show derivWithin γ (Icc a b) t = v from rfl]
      field_simp; simp only [hnsq]; ring
    · simp only [angV, Pi.add_apply, Pi.mul_apply, Pi.neg_apply, show γ t = q from rfl, show derivWithin γ (Icc a b) t = v from rfl]
      field_simp; simp only [hnsq]; ring
  have hu1_const : ∀ t ∈ Icc a b, u1 t = u1 a := fun t ht =>
    (convex_Icc a b).is_const_of_fderivWithin_eq_zero
      (fun s hs => (hderiv_u s hs).1.differentiableWithinAt)
      (fun s hs => by simpa using (hderiv_u s hs).1.hasFDerivWithinAt.fderivWithin (uniqueDiffOn_Icc hab s hs))
      ht ⟨le_rfl, hab.le⟩
  have hu2_const : ∀ t ∈ Icc a b, u2 t = u2 a := fun t ht =>
    (convex_Icc a b).is_const_of_fderivWithin_eq_zero
      (fun s hs => (hderiv_u s hs).2.differentiableWithinAt)
      (fun s hs => by simpa using (hderiv_u s hs).2.hasFDerivWithinAt.fderivWithin (uniqueDiffOn_Icc hab s hs))
      ht ⟨le_rfl, hab.le⟩
  have hna : ‖γ a‖ ≠ 0 := norm_ne_zero_iff.mpr (hne a ⟨le_rfl, hab.le⟩)
  have hu1a : u1 a = 1 := by
    dsimp [u1]; rw [hθa, ← h0.1, ← h0.2]
    have hsc := Real.sin_sq_add_cos_sq θ₀
    field_simp; linarith
  have hu2a : u2 a = 0 := by
    dsimp [u2]; rw [hθa, ← h0.1, ← h0.2]; field_simp; ring
  intro t ht
  have hnt : ‖γ t‖ ≠ 0 := norm_ne_zero_iff.mpr (hne t ht)
  have e1 : γ t 0 * Real.cos (θ t) + γ t 1 * Real.sin (θ t) = ‖γ t‖ := by
    have := (hu1_const t ht).trans hu1a; dsimp [u1] at this
    rw [div_eq_iff hnt] at this; linarith
  have e2 : -γ t 0 * Real.sin (θ t) + γ t 1 * Real.cos (θ t) = 0 := by
    have := (hu2_const t ht).trans hu2a; dsimp [u2] at this
    rwa [div_eq_zero_iff, or_iff_left hnt] at this
  have hsc := Real.sin_sq_add_cos_sq (θ t)
  exact ⟨by linear_combination Real.cos (θ t) * e1.symm - Real.sin (θ t) * e2.symm + γ t 0 * hsc,
    by linear_combination Real.sin (θ t) * e1.symm + Real.cos (θ t) * e2.symm + γ t 1 * hsc⟩

/-! ### 3. Straight-line minimizer property & smooth pullback through `H` -/

lemma graphDistFun_periodic {Φ : ℝ → ℝ} {T : ℝ} (hper : ∀ X, Φ (X + T) = Φ X)
    (P : ℝ × ℝ) (k : ℤ) :
    (⨅ X : ℝ, Real.sqrt ((P.1 + k * T - X) ^ 2 + (P.2 - Φ X) ^ 2)) =
    (⨅ X : ℝ, Real.sqrt ((P.1 - X) ^ 2 + (P.2 - Φ X) ^ 2)) := by
  have hper_int : ∀ (m : ℤ) (X : ℝ), Φ (X + m * T) = Φ X :=
    fun m X => (Function.Periodic.int_mul hper m) X
  exact ((Equiv.addRight ((k : ℝ) * T)).iInf_congr fun X => by
    dsimp only [Equiv.coe_addRight]
    rw [hper_int k X, show P.1 + (k : ℝ) * T - (X + (k : ℝ) * T) = P.1 - X by ring]).symm

lemma graphDistFun_attained_of_bdd {Φ : ℝ → ℝ}
    (hcont : Continuous Φ) (P : ℝ × ℝ) :
    ∃ X₀ : ℝ,
      Real.sqrt ((P.1 - X₀) ^ 2 + (P.2 - Φ X₀) ^ 2) =
        ⨅ X : ℝ, Real.sqrt ((P.1 - X) ^ 2 + (P.2 - Φ X) ^ 2) := by
  let g : ℝ → ℝ := fun X => Real.sqrt ((P.1 - X) ^ 2 + (P.2 - Φ X) ^ 2)
  have hg : Continuous g := by
    refine Real.continuous_sqrt.comp ?_
    exact ((continuous_const.sub continuous_id).pow 2).add ((continuous_const.sub hcont).pow 2)
  set R : ℝ := g P.1 + 1
  obtain ⟨X₀, _, hmin⟩ := (isCompact_Icc (a := P.1 - R) (b := P.1 + R)).exists_isMinOn
    (nonempty_Icc.mpr (by dsimp [R]; linarith [Real.sqrt_nonneg ((P.1 - P.1) ^ 2 + (P.2 - Φ P.1) ^ 2)]))
    hg.continuousOn
  have hP1 : P.1 ∈ Icc (P.1 - R) (P.1 + R) := by
    dsimp [R]; have : 0 ≤ g P.1 := Real.sqrt_nonneg _; constructor <;> linarith
  have hbb : BddBelow (range g) := ⟨0, by rintro _ ⟨X, rfl⟩; exact Real.sqrt_nonneg _⟩
  refine ⟨X₀, le_antisymm ?_ (ciInf_le hbb X₀)⟩
  refine le_ciInf fun X => ?_
  by_cases hX : X ∈ Icc (P.1 - R) (P.1 + R)
  · exact hmin hX
  · have hgt : R ≤ |P.1 - X| := by
      by_contra hlt
      have := abs_lt.mp (lt_of_not_ge hlt)
      exact hX ⟨by linarith, by linarith⟩
    have hge : R ≤ g X :=
      hgt.trans (by
        dsimp [g]; rw [← Real.sqrt_sq_eq_abs]
        exact Real.sqrt_le_sqrt (by linarith [sq_nonneg (P.2 - Φ X)]))
    have h0le : g X₀ ≤ g P.1 := hmin hP1
    dsimp [R] at hge; linarith

/-- The straight segment from a closest graph point `(X₀, Φ X₀)` to `P` (with `Φ P.1 ≤ P.2`)
stays entirely in the supergraph `{Q | Φ Q.1 ≤ Q.2}`. -/
lemma segment_stays_above_graph {Φ : ℝ → ℝ} (hcont : Continuous Φ) {P : ℝ × ℝ}
    (hP : Φ P.1 ≤ P.2) {X₀ : ℝ}
    (hmin : ∀ X : ℝ,
      Real.sqrt ((P.1 - X₀) ^ 2 + (P.2 - Φ X₀) ^ 2) ≤
        Real.sqrt ((P.1 - X) ^ 2 + (P.2 - Φ X) ^ 2)) :
    ∀ t ∈ Icc (0 : ℝ) 1,
      Φ ((1 - t) * X₀ + t * P.1) ≤ (1 - t) * Φ X₀ + t * P.2 := by
  intro t ht
  by_contra hlt
  have hneg : (1 - t) * Φ X₀ + t * P.2 - Φ ((1 - t) * X₀ + t * P.1) < 0 :=
    sub_neg.mpr (lt_of_not_ge hlt)
  have ht_pos : 0 < t := by
    rcases eq_or_lt_of_le ht.1 with rfl | hp
    · simp at hneg
    · exact hp
  let φ : ℝ → ℝ := fun s => (1 - s) * Φ X₀ + s * P.2 - Φ ((1 - s) * X₀ + s * P.1)
  have hφ : Continuous φ := by fun_prop
  have hφ1 : 0 ≤ φ 1 := by simp [φ, hP]
  obtain ⟨s, hs, hφs⟩ := intermediate_value_Icc ht.2 hφ.continuousOn ⟨hneg.le, hφ1⟩
  have hs_pos : 0 < s := lt_of_lt_of_le ht_pos hs.1
  have hΦs : Φ ((1 - s) * X₀ + s * P.1) = (1 - s) * Φ X₀ + s * P.2 := by
    dsimp [φ] at hφs; linarith
  set d0 := Real.sqrt ((P.1 - X₀) ^ 2 + (P.2 - Φ X₀) ^ 2)
  have hle := hmin ((1 - s) * X₀ + s * P.1)
  rw [hΦs, show P.1 - ((1 - s) * X₀ + s * P.1) = (1 - s) * (P.1 - X₀) by ring,
    show P.2 - ((1 - s) * Φ X₀ + s * P.2) = (1 - s) * (P.2 - Φ X₀) by ring,
    show ((1 - s) * (P.1 - X₀)) ^ 2 + ((1 - s) * (P.2 - Φ X₀)) ^ 2 =
      (1 - s) ^ 2 * ((P.1 - X₀) ^ 2 + (P.2 - Φ X₀) ^ 2) by ring,
    Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (sub_nonneg.mpr hs.2)] at hle
  have hd0_pos : 0 < d0 := by
    by_contra hz
    have h0 : (P.1 - X₀) ^ 2 + (P.2 - Φ X₀) ^ 2 = 0 := by
      have : d0 = 0 := le_antisymm (le_of_not_gt hz) (Real.sqrt_nonneg _)
      exact (Real.sqrt_eq_zero (by positivity)).mp this
    have hx : P.1 = X₀ := by nlinarith [sq_nonneg (P.1 - X₀), sq_nonneg (P.2 - Φ X₀)]
    have hy : P.2 = Φ X₀ := by nlinarith [sq_nonneg (P.1 - X₀), sq_nonneg (P.2 - Φ X₀)]
    rw [hx, hy] at hneg
    have e1 : (1 - t) * X₀ + t * X₀ = X₀ := by ring
    have e2 : (1 - t) * Φ X₀ + t * Φ X₀ = Φ X₀ := by ring
    rw [e1, e2] at hneg; linarith
  nlinarith

/-- Smooth pullback of a smooth curve `Γ : ℝ → ℝ × ℝ` lying in `{Q | Φ Q.1 ≤ Q.2}` through the
global supergraph bijection `H : [0, ∞) × ℝ → {Q | Φ Q.1 ≤ Q.2}`. -/
lemma smooth_pullback_supergraph {Φ : ℝ → ℝ} {H : ℝ × ℝ → ℝ × ℝ}
    (hH : ContDiff ℝ ∞ H)
    (hH_det : ∀ u > (-1 / 2 : ℝ), ∀ s,
      1 / 2 ≤ (fderiv ℝ H (u, s) (0, 1)).1 * (fderiv ℝ H (u, s) (1, 0)).2 -
        (fderiv ℝ H (u, s) (1, 0)).1 * (fderiv ℝ H (u, s) (0, 1)).2)
    (hH_below : ∀ u ∈ Ioo (-1 / 2 : ℝ) 0, ∀ s, (H (u, s)).2 < Φ (H (u, s)).1)
    (hH_bij : ∀ Q : ℝ × ℝ, Φ Q.1 ≤ Q.2 →
      ∃ us : ℝ × ℝ, 0 ≤ us.1 ∧ H us = Q ∧
        ∀ us' : ℝ × ℝ, 0 ≤ us'.1 → H us' = Q → us' = us)
    {Γ : ℝ → ℝ × ℝ} (hΓ : ContDiff ℝ ∞ Γ)
    (habove : ∀ t ∈ Icc (0 : ℝ) 1, Φ (Γ t).1 ≤ (Γ t).2) :
    ∃ η : ℝ → ℝ × ℝ, ContDiffOn ℝ 1 η (Icc 0 1) ∧
      (∀ t ∈ Icc (0 : ℝ) 1, 0 ≤ (η t).1 ∧ H (η t) = Γ t) := by
  let η : ℝ → ℝ × ℝ := fun t =>
    if ht : t ∈ Icc (0 : ℝ) 1 then (hH_bij (Γ t) (habove t ht)).choose else (0, 0)
  have hη_spec : ∀ t ∈ Icc (0 : ℝ) 1, 0 ≤ (η t).1 ∧ H (η t) = Γ t ∧
      (∀ us' : ℝ × ℝ, 0 ≤ us'.1 → H us' = Γ t → us' = η t) := fun t ht => by
    have hs := (hH_bij (Γ t) (habove t ht)).choose_spec
    have heq : η t = (hH_bij (Γ t) (habove t ht)).choose := dif_pos ht
    exact ⟨heq ▸ hs.1, heq ▸ hs.2.1, fun us' h1 h2 => (hs.2.2 us' h1 h2).trans heq.symm⟩
  refine ⟨η, fun t₀ ht₀ => ?_, fun t ht => ⟨(hη_spec t ht).1, (hη_spec t ht).2.1⟩⟩
  set us₀ := η t₀
  have hu₀ : -1 / 2 < us₀.1 := by linarith [(hη_spec t₀ ht₀).1]
  set Hu := fderiv ℝ H us₀ (1, 0)
  set Hs := fderiv ℝ H us₀ (0, 1)
  set det := Hs.1 * Hu.2 - Hu.1 * Hs.2
  have hdet_ne : det ≠ 0 := by linarith [hH_det us₀.1 hu₀ us₀.2]
  let dH : (ℝ × ℝ) ≃L[ℝ] (ℝ × ℝ) :=
    { toLinearEquiv :=
        { toFun := fun w => (w.1 * Hu.1 + w.2 * Hs.1, w.1 * Hu.2 + w.2 * Hs.2)
          map_add' := fun a b => Prod.ext (by dsimp; ring) (by dsimp; ring)
          map_smul' := fun c a => Prod.ext (by dsimp; ring) (by dsimp; ring)
          invFun := fun z =>
            ((Hs.1 * z.2 - Hs.2 * z.1) / det, (Hu.2 * z.1 - Hu.1 * z.2) / det)
          left_inv := fun w => Prod.ext (by dsimp only; field_simp; dsimp [det]; ring)
            (by dsimp only; field_simp; dsimp [det]; ring)
          right_inv := fun z => Prod.ext (by dsimp only; field_simp; dsimp [det]; ring)
            (by dsimp only; field_simp; dsimp [det]; ring) }
      continuous_toFun := by fun_prop
      continuous_invFun := by fun_prop }
  have hfdH : HasFDerivAt H dH.toContinuousLinearMap us₀ := by
    refine ((hH.differentiable (by simp) us₀).hasFDerivAt).congr_fderiv
      (ContinuousLinearMap.ext fun ⟨w1, w2⟩ => ?_)
    have hsp : ((w1, w2) : ℝ × ℝ) = w1 • (1, 0) + w2 • (0, 1) := by ext <;> simp
    change fderiv ℝ H us₀ (w1, w2) = (w1 * Hu.1 + w2 * Hs.1, w1 * Hu.2 + w2 * Hs.2)
    rw [hsp, map_add, map_smul, map_smul]; ext <;> simp [Hu, Hs]
  have hne0 : (∞ : WithTop ℕ∞) ≠ 0 := by simp
  have hstr := hH.contDiffAt.hasStrictFDerivAt' hfdH hne0
  let e := hstr.toOpenPartialHomeomorph H
  let Hinv := hH.contDiffAt.localInverse hfdH hne0
  have hHinv_eq : Hinv = e.symm := hstr.localInverse_def
  have hHus₀ : H us₀ = Γ t₀ := (hη_spec t₀ ht₀).2.1
  have hHinv_cd : ContDiffAt ℝ ∞ Hinv (Γ t₀) := by
    rw [← hHus₀]; exact hH.contDiffAt.to_localInverse hfdH hne0
  have hcomp_cd : ContDiffWithinAt ℝ 1 (Hinv ∘ Γ) (Icc 0 1) t₀ :=
    ((hHinv_cd.comp t₀ hΓ.contDiffAt).of_le (by simp)).contDiffWithinAt
  have htgt : Γ t₀ ∈ e.target := by
    rw [← hHus₀]; exact hstr.image_mem_toOpenPartialHomeomorph_target
  have hHinv_t0 : Hinv (Γ t₀) = us₀ := by
    rw [hHinv_eq, ← hHus₀]; exact e.left_inv hstr.mem_toOpenPartialHomeomorph_source
  have hgt_half : ∀ᶠ t in 𝓝 t₀, -1 / 2 < (Hinv (Γ t)).1 :=
    (continuous_fst.continuousAt.comp (hHinv_cd.comp t₀ hΓ.contDiffAt).continuousAt).eventually
      (isOpen_Ioi.mem_nhds (show -1 / 2 < (Hinv (Γ t₀)).1 by rw [hHinv_t0]; exact hu₀))
  have hin_tgt : ∀ᶠ t in 𝓝 t₀, Γ t ∈ e.target :=
    hΓ.continuous.continuousAt.eventually (e.open_target.mem_nhds htgt)
  refine hcomp_cd.congr_of_eventuallyEq (eventually_nhdsWithin_iff.mpr ?_)
    (by simp [Function.comp, hHinv_t0, us₀])
  filter_upwards [hin_tgt, hgt_half] with t hte hgt htI
  have hri : H (Hinv (Γ t)) = Γ t := by change H (e.symm (Γ t)) = Γ t; exact e.right_inv hte
  have hu_nn : 0 ≤ (Hinv (Γ t)).1 := by
    by_contra hneg
    have hlt := hH_below (Hinv (Γ t)).1 ⟨hgt, lt_of_not_ge hneg⟩ (Hinv (Γ t)).2
    rw [hri] at hlt; linarith [habove t htI]
  exact ((hη_spec t htI).2.2 (Hinv (Γ t)) hu_nn hri).symm

/-! ### 4. Global smooth counterexample metric, curvature, distance, and `OMA.disproof` -/

section CounterMetric

/-- Unit radial vector `p / ‖p‖` for `p ≠ 0`. -/
private noncomputable def eRad (p : Euc 2) : Euc 2 :=
  ‖p‖⁻¹ • p

/-- Unit tangential vector `(-p₁, p₀) / ‖p‖` for `p ≠ 0`. -/
private noncomputable def eTan (p : Euc 2) : Euc 2 :=
  ‖p‖⁻¹ • mk2 (-p 1) (p 0)

private lemma eRad_eTan_orth {p : Euc 2} (hp : p ≠ 0) (v : Euc 2) :
    (eRad p 0 * v 0 + eRad p 1 * v 1) ^ 2 + (eTan p 0 * v 0 + eTan p 1 * v 1) ^ 2 = ‖v‖ ^ 2 := by
  have hnp : ‖p‖ ≠ 0 := norm_ne_zero_iff.mpr hp
  have hsq : p 0 ^ 2 + p 1 ^ 2 = ‖p‖ ^ 2 := (norm_sq_euc2 p).symm
  rw [norm_sq_euc2]
  simp only [eRad, eTan, PiLp.smul_apply, smul_eq_mul, mk2_zero, mk2_one]
  calc (‖p‖⁻¹ * p 0 * v 0 + ‖p‖⁻¹ * p 1 * v 1) ^ 2 +
        (‖p‖⁻¹ * -p 1 * v 0 + ‖p‖⁻¹ * p 0 * v 1) ^ 2
      = (‖p‖⁻¹) ^ 2 * ((p 0 ^ 2 + p 1 ^ 2) * (v 0 ^ 2 + v 1 ^ 2)) := by ring
    _ = v 0 ^ 2 + v 1 ^ 2 := by rw [hsq]; field_simp

private lemma eRad_eTan_delta {p : Euc 2} (hp : p ≠ 0) (i j : Fin 2) :
    eRad p i * eRad p j + eTan p i * eTan p j = if i = j then 1 else 0 := by
  have hnp : ‖p‖ ≠ 0 := norm_ne_zero_iff.mpr hp
  have hsq : p 0 ^ 2 + p 1 ^ 2 = ‖p‖ ^ 2 := (norm_sq_euc2 p).symm
  fin_cases i <;> fin_cases j <;>
    simp only [eRad, eTan, PiLp.smul_apply, smul_eq_mul, mk2_zero, mk2_one, ↓reduceIte,
      Fin.zero_eta, Fin.isValue, Fin.mk_one, one_ne_zero, zero_ne_one]
  · field_simp; linarith
  · ring
  · ring
  · field_simp; linarith

/-- Cap metric matrix `dr² + fCap(r, θ)² dθ²` in Cartesian coordinates. -/
private noncomputable def capMat (fCap : ℝ → ℝ → ℝ) (p : Euc 2) (i j : Fin 2) : ℝ :=
  if p = 0 then (if i = j then 1 else 0)
  else eRad p i * eRad p j + (fCap ‖p‖ (argEuc p) / ‖p‖) ^ 2 * eTan p i * eTan p j

/-- Outer pullback metric matrix `(Ψ_out)* (dX² + dY²)` in Cartesian coordinates. -/
private noncomputable def outMat (R0 b0 : ℝ) (H : ℝ × ℝ → ℝ × ℝ) (p : Euc 2) (i j : Fin 2) :
    ℝ :=
  let u := ‖p‖ - R0
  let s := b0 * argEuc p
  let Hu := fderiv ℝ H (u, s) (1, 0)
  let Hs := fderiv ℝ H (u, s) (0, 1)
  (Hu.1 ^ 2 + Hu.2 ^ 2) * eRad p i * eRad p j +
    (b0 / ‖p‖) * (Hu.1 * Hs.1 + Hu.2 * Hs.2) * (eRad p i * eTan p j + eTan p i * eRad p j) +
    (b0 / ‖p‖) ^ 2 * (Hs.1 ^ 2 + Hs.2 ^ 2) * eTan p i * eTan p j

private lemma qForm_capMat (fCap : ℝ → ℝ → ℝ) {p : Euc 2} (hp : p ≠ 0) (v w : Euc 2) :
    qForm (capMat fCap p) v w =
      (eRad p 0 * v 0 + eRad p 1 * v 1) * (eRad p 0 * w 0 + eRad p 1 * w 1) +
      (fCap ‖p‖ (argEuc p) / ‖p‖) ^ 2 *
        (eTan p 0 * v 0 + eTan p 1 * v 1) * (eTan p 0 * w 0 + eTan p 1 * w 1) := by
  simp only [qForm_expand, capMat, hp, ↓reduceIte]; ring

private lemma qForm_outMat (R0 b0 : ℝ) (H : ℝ × ℝ → ℝ × ℝ) (p v w : Euc 2)
    {θ : ℝ} (hper : ∀ u s, fderiv ℝ H (u, s + 2 * (Real.pi * b0)) = fderiv ℝ H (u, s))
    (hk : ∃ k : ℤ, argEuc p = θ + k * (2 * Real.pi)) :
    let Hu := fderiv ℝ H (‖p‖ - R0, b0 * θ) (1, 0)
    let Hs := fderiv ℝ H (‖p‖ - R0, b0 * θ) (0, 1)
    let vr := eRad p 0 * v 0 + eRad p 1 * v 1
    let vs := (b0 / ‖p‖) * (eTan p 0 * v 0 + eTan p 1 * v 1)
    let wr := eRad p 0 * w 0 + eRad p 1 * w 1
    let ws := (b0 / ‖p‖) * (eTan p 0 * w 0 + eTan p 1 * w 1)
    qForm (outMat R0 b0 H p) v w =
      (vr * Hu.1 + vs * Hs.1) * (wr * Hu.1 + ws * Hs.1) +
      (vr * Hu.2 + vs * Hs.2) * (wr * Hu.2 + ws * Hs.2) := by
  have hper_int : ∀ (m : ℤ) u s, fderiv ℝ H (u, s + m * (2 * (Real.pi * b0))) = fderiv ℝ H (u, s) :=
    fun m u s => (Function.Periodic.int_mul (f := fun t => fderiv ℝ H (u, t)) (fun t => hper u t) m) s
  obtain ⟨k, hkeq⟩ := hk
  have hfd_eq : fderiv ℝ H (‖p‖ - R0, b0 * argEuc p) = fderiv ℝ H (‖p‖ - R0, b0 * θ) := by
    rw [hkeq, show b0 * (θ + k * (2 * Real.pi)) = b0 * θ + k * (2 * (Real.pi * b0)) by ring,
      hper_int k]
  intro Hu Hs vr vs wr ws
  simp only [qForm_expand, outMat, hfd_eq]
  dsimp only [Hu, Hs, vr, vs, wr, ws]; ring

private lemma fderiv_H_periodic {L LX : ℝ} {H : ℝ × ℝ → ℝ × ℝ}
    (hH : ContDiff ℝ ∞ H)
    (hper : ∀ u s, H (u, s + 2 * L) = ((H (u, s)).1 + 2 * LX, (H (u, s)).2)) :
    ∀ u s, fderiv ℝ H (u, s + 2 * L) = fderiv ℝ H (u, s) := by
  intro u s
  have hsh : HasFDerivAt (fun q : ℝ × ℝ => (q.1, q.2 + 2 * L))
      (ContinuousLinearMap.id ℝ (ℝ × ℝ)) (u, s) := by
    refine (hasFDerivAt_fst.prodMk (hasFDerivAt_snd.add_const (2 * L))).congr_fderiv ?_
    apply ContinuousLinearMap.ext; intro ⟨a, b⟩; ext <;> simp
  have htr : HasFDerivAt (fun P : ℝ × ℝ => (P.1 + 2 * LX, P.2))
      (ContinuousLinearMap.id ℝ (ℝ × ℝ)) (H (u, s)) := by
    refine ((hasFDerivAt_fst.add_const (2 * LX)).prodMk hasFDerivAt_snd).congr_fderiv ?_
    apply ContinuousLinearMap.ext; intro ⟨a, b⟩; ext <;> simp
  have h1 : HasFDerivAt (fun q : ℝ × ℝ => H (q.1, q.2 + 2 * L)) (fderiv ℝ H (u, s + 2 * L)) (u, s) :=
    (((hH.differentiable (by simp) (u, s + 2 * L)).hasFDerivAt).comp (u, s) hsh).congr_fderiv (by simp)
  have h2 : HasFDerivAt (fun q : ℝ × ℝ => ((H q).1 + 2 * LX, (H q).2)) (fderiv ℝ H (u, s)) (u, s) :=
    (htr.comp (u, s) ((hH.differentiable (by simp) (u, s)).hasFDerivAt)).congr_fderiv (by simp)
  have heq : (fun q : ℝ × ℝ => H (q.1, q.2 + 2 * L)) =
      fun q : ℝ × ℝ => ((H q).1 + 2 * LX, (H q).2) := funext fun q => hper q.1 q.2
  rw [heq] at h1
  exact h1.unique h2

/-- Assemble the global `SmoothMetric2` from the cap profile and outer diffeomorphism. -/
private noncomputable def buildCounterMetric
    (R0 b0 N0 : ℝ) (f0 zeta kappaS : ℝ → ℝ) (H : ℝ × ℝ → ℝ × ℝ)
    (hR0 : 14 ≤ R0) (hb0 : 5 ≤ b0) (hN0 : 30 ≤ N0)
    (hf0 : ContDiff ℝ ∞ f0) (hzeta : ContDiff ℝ ∞ zeta) (hkappaS : ContDiff ℝ ∞ kappaS)
    (hf0_sph : ∀ r ≤ (1 / 2 : ℝ), f0 r = N0 * Real.sin (r / N0))
    (hf0_cyl : ∀ r ≥ R0 - 4, f0 r = b0)
    (hzeta_zero : ∀ r ≤ R0 - 3, zeta r = 0)
    (hzeta_lin : ∀ r ≥ R0 - 1, zeta r = r - R0)
    (hkappaS_per : ∀ s, kappaS (s + 2 * (Real.pi * b0)) = kappaS s)
    (hfCap_pos : ∀ r ∈ Ioc (0 : ℝ) (R0 + 1), ∀ θ,
      0 < f0 r - b0 * kappaS (b0 * θ) * zeta r)
    (hH : ContDiff ℝ ∞ H)
    (hH_per : ∀ u s, H (u, s + 2 * (Real.pi * b0)) =
      ((H (u, s)).1 + (H (0, 2 * (Real.pi * b0))).1 - (H (0, 0)).1, (H (u, s)).2))
    (hH_collar : ∀ u < (1 / 2 : ℝ), ∀ s,
      let Hu := fderiv ℝ H (u, s) (1, 0)
      let Hs := fderiv ℝ H (u, s) (0, 1)
      Hu.1 ^ 2 + Hu.2 ^ 2 = 1 ∧
      Hu.1 * Hs.1 + Hu.2 * Hs.2 = 0 ∧
      Hs.1 ^ 2 + Hs.2 ^ 2 = (1 - u * kappaS s) ^ 2)
    (hH_qform : ∀ u > (-1 / 2 : ℝ), ∀ s du ds,
      let Hu := fderiv ℝ H (u, s) (1, 0)
      let Hs := fderiv ℝ H (u, s) (0, 1)
      (1 / 4) * (du ^ 2 + ds ^ 2) ≤ (du * Hu.1 + ds * Hs.1) ^ 2 + (du * Hu.2 + ds * Hs.2) ^ 2) :
    SmoothMetric2 :=
  let fCap : ℝ → ℝ → ℝ := fun r θ => f0 r - b0 * kappaS (b0 * θ) * zeta r
  let G : Euc 2 → Fin 2 → Fin 2 → ℝ := fun p i j =>
    if ‖p‖ ≤ R0 then capMat fCap p i j else outMat R0 b0 H p i j
  { G := G
    smooth := by
      have hHfd_per : ∀ u s, fderiv ℝ H (u, s + 2 * (Real.pi * b0)) = fderiv ℝ H (u, s) :=
        fderiv_H_periodic (LX := ((H (0, 2 * (Real.pi * b0))).1 - (H (0, 0)).1) / 2) hH
          (fun u s => by rw [hH_per]; ext <;> dsimp; ring)
      have hκ_int : ∀ (k : ℤ) s, kappaS (s + k * (2 * (Real.pi * b0))) = kappaS s :=
        fun k s => (Function.Periodic.int_mul hkappaS_per k) s
      have hoverlap : ∀ q : Euc 2, R0 - 1 / 2 < ‖q‖ → ‖q‖ < R0 + 1 / 2 →
          ∀ i j, outMat R0 b0 H q i j = capMat fCap q i j := by
        intro q hlo hhi i j
        have hnq : 0 < ‖q‖ := by linarith
        have hq0 : q ≠ 0 := norm_pos_iff.mp hnq
        obtain ⟨c1, c2, c3⟩ := hH_collar (‖q‖ - R0) (by linarith) (b0 * argEuc q)
        have hfc : fCap ‖q‖ (argEuc q) = b0 * (1 - (‖q‖ - R0) * kappaS (b0 * argEuc q)) := by
          dsimp [fCap]
          rw [hf0_cyl ‖q‖ (by linarith), hzeta_lin ‖q‖ (by linarith)]; ring
        simp only [outMat, capMat, hq0, ↓reduceIte, c1, c2, c3, hfc]
        have := hnq.ne'; field_simp; ring
      intro i j
      rw [contDiff_iff_contDiffAt]; intro p
      have heR_cd : ∀ {x : Euc 2}, x ≠ 0 → ∀ k : Fin 2, ContDiffAt ℝ ∞ (fun q => eRad q k) x :=
        fun hx k => ((contDiffAt_norm_euc2 hx).inv (norm_ne_zero_iff.mpr hx)).mul
          (contDiff_coord k).contDiffAt
      have heT_cd : ∀ {x : Euc 2}, x ≠ 0 → ∀ k : Fin 2, ContDiffAt ℝ ∞ (fun q => eTan q k) x :=
        fun hx k => by
          fin_cases k
          · exact ((contDiffAt_norm_euc2 hx).inv (norm_ne_zero_iff.mpr hx)).mul
              (contDiff_coord 1).neg.contDiffAt
          · exact ((contDiffAt_norm_euc2 hx).inv (norm_ne_zero_iff.mpr hx)).mul
              (contDiff_coord 0).contDiffAt
      by_cases h1 : ‖p‖ < 1 / 2
      · -- Near origin: G q i j = δ_{ij} - (1/N0^2) * hSph (‖q‖^2 / N0^2) * rotJ q i * rotJ q j!
        obtain ⟨hSph, hhSph, hhSph_eq⟩ := exists_hSph
        let rotJ : Euc 2 → Fin 2 → ℝ := fun q k => if k = 0 then -q 1 else q 0
        let g0 : Euc 2 → ℝ := fun q =>
          (if i = j then 1 else 0) -
            (1 / N0 ^ 2) * hSph ((q 0 ^ 2 + q 1 ^ 2) / N0 ^ 2) * rotJ q i * rotJ q j
        have hrot_cd : ∀ k : Fin 2, ContDiff ℝ ∞ (fun q => rotJ q k) := fun k => by
          fin_cases k
          · exact (contDiff_coord 1).neg
          · exact contDiff_coord 0
        have hg0 : ContDiff ℝ ∞ g0 :=
          contDiff_const.sub ((((contDiff_const.mul (hhSph.comp
            ((((contDiff_coord 0).pow 2).add ((contDiff_coord 1).pow 2)).div_const
              (N0 ^ 2)))).mul (hrot_cd i)).mul (hrot_cd j)))
        refine hg0.contDiffAt.congr_of_eventuallyEq ?_
        have hopen : IsOpen {q : Euc 2 | ‖q‖ < 1 / 2} := isOpen_lt continuous_norm continuous_const
        filter_upwards [hopen.mem_nhds h1] with q (hq : ‖q‖ < 1 / 2)
        dsimp only [G, g0]; rw [if_pos (by linarith)]
        by_cases hq0 : q = 0
        · subst hq0
          have hr0 : rotJ 0 i = 0 := by fin_cases i <;> simp [rotJ]
          simp [capMat, hr0]
        · have hnq : 0 < ‖q‖ := norm_pos_iff.mpr hq0
          have hN0_ne : N0 ≠ 0 := by linarith
          have hnq_ne : ‖q‖ ≠ 0 := hnq.ne'
          have hfc : fCap ‖q‖ (argEuc q) = N0 * Real.sin (‖q‖ / N0) := by
            dsimp [fCap]
            rw [hf0_sph ‖q‖ hq.le, hzeta_zero ‖q‖ (by linarith), mul_zero, sub_zero]
          have hsph := hhSph_eq (‖q‖ / N0)
          rw [div_pow, show (‖q‖ / N0) ^ 4 = ‖q‖ ^ 4 / N0 ^ 4 by ring] at hsph
          have hsin_eq : (N0 * Real.sin (‖q‖ / N0) / ‖q‖) ^ 2 =
              1 - (1 / N0 ^ 2) * hSph (‖q‖ ^ 2 / N0 ^ 2) * ‖q‖ ^ 2 := by
            have h1' : Real.sin (‖q‖ / N0) ^ 2 =
                ‖q‖ ^ 2 / N0 ^ 2 - ‖q‖ ^ 4 / N0 ^ 4 * hSph (‖q‖ ^ 2 / N0 ^ 2) := by linarith
            rw [mul_div_assoc, mul_pow, div_pow, h1']; field_simp
          have heT_rot : ∀ k : Fin 2, eTan q k = rotJ q k / ‖q‖ := fun k => by
            fin_cases k <;> simp [eTan, rotJ, div_eq_inv_mul]
          simp only [capMat, hq0, ↓reduceIte, hfc, hsin_eq, ← eRad_eTan_delta hq0 i j,
            ← norm_sq_euc2 q]
          rw [heT_rot i, heT_rot j]; field_simp; ring
      · have hp0 : p ≠ 0 := fun h => h1 (by simp [h])
        obtain ⟨θ, hθ_cd, hθ_cs, _⟩ := exists_smooth_angle hp0
        by_cases h2 : ‖p‖ < R0 + 1 / 2
        · -- Cap region 0 < ‖p‖ < R0 + 1/2
          let gc : Euc 2 → ℝ := fun q =>
            eRad q i * eRad q j +
              ((f0 ‖q‖ - b0 * kappaS (b0 * θ q) * zeta ‖q‖) / ‖q‖) ^ 2 * eTan q i * eTan q j
          have hgc : ContDiffAt ℝ ∞ gc p := by
            have hn := contDiffAt_norm_euc2 hp0
            have hfcd : ContDiffAt ℝ ∞ (fun q => f0 ‖q‖ - b0 * kappaS (b0 * θ q) * zeta ‖q‖) p :=
              (hf0.contDiffAt.comp p hn).sub
                ((contDiffAt_const.mul (hkappaS.contDiffAt.comp p
                  (contDiffAt_const.mul hθ_cd))).mul (hzeta.contDiffAt.comp p hn))
            exact ((heR_cd hp0 i).mul (heR_cd hp0 j)).add
              (((hfcd.div hn (norm_ne_zero_iff.mpr hp0)).pow 2).mul
                (heT_cd hp0 i) |>.mul (heT_cd hp0 j))
          refine hgc.congr_of_eventuallyEq ?_
          have hop : IsOpen {q : Euc 2 | 0 < ‖q‖ ∧ ‖q‖ < R0 + 1 / 2} :=
            (isOpen_lt continuous_const continuous_norm).inter
              (isOpen_lt continuous_norm continuous_const)
          filter_upwards [hop.mem_nhds ⟨norm_pos_iff.mpr hp0, h2⟩, hθ_cs]
            with q ⟨hq_pos, hq_hi⟩ ⟨_, _, k, hk⟩
          have hq0 : q ≠ 0 := norm_pos_iff.mp hq_pos
          have hcap_eq : capMat fCap q i j = gc q := by
            have hκeq : kappaS (b0 * argEuc q) = kappaS (b0 * θ q) := by
              rw [hk, show b0 * (θ q + k * (2 * Real.pi)) =
                b0 * θ q + k * (2 * (Real.pi * b0)) by ring, hκ_int k]
            simp [capMat, gc, fCap, hq0, hκeq]
          dsimp only [G]
          split_ifs with hle
          · exact hcap_eq
          · rw [hoverlap q (by linarith) hq_hi, hcap_eq]
        · -- Outer region ‖p‖ > R0 - 1/2
          have hp_gt : R0 - 1 / 2 < ‖p‖ := by linarith
          let us : Euc 2 → ℝ × ℝ := fun q => (‖q‖ - R0, b0 * θ q)
          have hus : ContDiffAt ℝ ∞ us p :=
            ((contDiffAt_norm_euc2 hp0).sub contDiffAt_const).prodMk (contDiffAt_const.mul hθ_cd)
          have hHu_cd : ContDiffAt ℝ ∞ (fun q => fderiv ℝ H (us q) (1, 0)) p :=
            ((hH.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const).contDiffAt.comp p hus
          have hHs_cd : ContDiffAt ℝ ∞ (fun q => fderiv ℝ H (us q) (0, 1)) p :=
            ((hH.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const).contDiffAt.comp p hus
          let go : Euc 2 → ℝ := fun q =>
            let Hu := fderiv ℝ H (us q) (1, 0)
            let Hs := fderiv ℝ H (us q) (0, 1)
            (Hu.1 ^ 2 + Hu.2 ^ 2) * eRad q i * eRad q j +
              (b0 / ‖q‖) * (Hu.1 * Hs.1 + Hu.2 * Hs.2) *
                (eRad q i * eTan q j + eTan q i * eRad q j) +
              (b0 / ‖q‖) ^ 2 * (Hs.1 ^ 2 + Hs.2 ^ 2) * eTan q i * eTan q j
          have hgo : ContDiffAt ℝ ∞ go p := by
            have hbq : ContDiffAt ℝ ∞ (fun q : Euc 2 => b0 / ‖q‖) p :=
              contDiffAt_const.div (contDiffAt_norm_euc2 hp0) (norm_ne_zero_iff.mpr hp0)
            have hu1 := contDiff_fst.contDiffAt.comp p hHu_cd
            have hu2 := contDiff_snd.contDiffAt.comp p hHu_cd
            have hs1 := contDiff_fst.contDiffAt.comp p hHs_cd
            have hs2 := contDiff_snd.contDiffAt.comp p hHs_cd
            have r1 := heR_cd hp0 i; have r2 := heR_cd hp0 j
            have t1 := heT_cd hp0 i; have t2 := heT_cd hp0 j
            exact ((((hu1.pow 2).add (hu2.pow 2)).mul r1).mul r2).add
              ((hbq.mul ((hu1.mul hs1).add (hu2.mul hs2))).mul ((r1.mul t2).add (t1.mul r2))) |>.add
              ((((hbq.pow 2).mul ((hs1.pow 2).add (hs2.pow 2))).mul t1).mul t2)
          refine hgo.congr_of_eventuallyEq ?_
          have hop : IsOpen {q : Euc 2 | R0 - 1 / 2 < ‖q‖} :=
            isOpen_lt continuous_const continuous_norm
          filter_upwards [hop.mem_nhds hp_gt, hθ_cs] with q (hq_lo : R0 - 1 / 2 < ‖q‖)
            ⟨_, _, k, hk⟩
          have hout_eq : outMat R0 b0 H q i j = go q := by
            have hfeq : fderiv ℝ H (‖q‖ - R0, b0 * argEuc q) = fderiv ℝ H (us q) := by
              dsimp [us]; rw [hk, show b0 * (θ q + k * (2 * Real.pi)) =
                b0 * θ q + k * (2 * (Real.pi * b0)) by ring]
              exact (Function.Periodic.int_mul (f := fun t => fderiv ℝ H (‖q‖ - R0, t)) (fun t => hHfd_per (‖q‖ - R0) t) k) (b0 * θ q)
            simp only [outMat, go, hfeq]
          dsimp only [G]
          split_ifs with hle
          · rw [← hoverlap q hq_lo (by linarith), hout_eq]
          · exact hout_eq
    symm := by
      intro p i j; dsimp only [G]
      split_ifs with h
      · by_cases h0 : p = 0
        · simp only [capMat, if_pos h0]; fin_cases i <;> fin_cases j <;> rfl
        · simp only [capMat, if_neg h0]; ring
      · dsimp only [outMat]; ring
    pos := by
      intro p v hv
      have hvn : 0 < ‖v‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hv)
      dsimp only [G]
      split_ifs with hle
      · by_cases hp0 : p = 0
        · subst hp0; simp only [qForm_expand, capMat, ↓reduceIte, Fin.isValue, one_ne_zero,
            zero_ne_one]
          rw [norm_sq_euc2] at hvn; linarith
        · rw [qForm_capMat fCap hp0 v v]
          have horth := eRad_eTan_orth hp0 v
          have hfp : 0 < (fCap ‖p‖ (argEuc p) / ‖p‖) ^ 2 :=
            sq_pos_of_pos (div_pos (hfCap_pos ‖p‖ ⟨norm_pos_iff.mpr hp0, by linarith⟩ _)
              (norm_pos_iff.mpr hp0))
          set a := eRad p 0 * v 0 + eRad p 1 * v 1
          set b := eTan p 0 * v 0 + eTan p 1 * v 1
          have hab : 0 < a ^ 2 + b ^ 2 := by linarith
          by_cases hb0' : b = 0
          · rw [hb0'] at hab ⊢; nlinarith
          · nlinarith [sq_pos_of_ne_zero hb0', sq_nonneg a]
      · have hp_gt : R0 < ‖p‖ := lt_of_not_ge hle
        have hp0 : p ≠ 0 := norm_pos_iff.mp (by linarith)
        have hHfd_per : ∀ u s, fderiv ℝ H (u, s + 2 * (Real.pi * b0)) = fderiv ℝ H (u, s) :=
          fderiv_H_periodic (LX := ((H (0, 2 * (Real.pi * b0))).1 - (H (0, 0)).1) / 2) hH
            (fun u s => by rw [hH_per]; ext <;> dsimp; ring)
        rw [qForm_outMat R0 b0 H p v v hHfd_per (θ := argEuc p) ⟨0, by simp⟩]
        set a := eRad p 0 * v 0 + eRad p 1 * v 1
        set b := eTan p 0 * v 0 + eTan p 1 * v 1
        have hq := hH_qform (‖p‖ - R0) (by linarith) (b0 * argEuc p) a ((b0 / ‖p‖) * b)
        have horth := eRad_eTan_orth hp0 v
        have hbp : 0 < b0 / ‖p‖ := div_pos (by linarith) (by linarith)
        have hpos_ab : 0 < a ^ 2 + ((b0 / ‖p‖) * b) ^ 2 := by
          by_cases hb0' : b = 0
          · have hbe : b = 0 := hb0'
            have ha2 : a ^ 2 = ‖v‖ ^ 2 := by linarith [show b ^ 2 = 0 by rw [hbe]; ring]
            have hvp : 0 < ‖v‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hv)
            linarith [sq_nonneg ((b0 / ‖p‖) * b)]
          · have : 0 < ((b0 / ‖p‖) * b) ^ 2 := sq_pos_of_ne_zero (mul_ne_zero hbp.ne' hb0')
            linarith [sq_nonneg a]
        nlinarith }

/-- Radial lower bound: any piecewise-`C^1` curve `γ` starting at `0` satisfies
`min R0 ‖γ T‖ ≤ m.len γ` (in fact on any prefix `[0, T]` with `‖γ t‖ ≤ R0` on `[0, T]`,
`‖γ T‖ ≤ prefix integral`). -/
private lemma radial_prefix_lower (m : SmoothMetric2) {R0 : ℝ} (hR0 : 0 < R0)
    (hrad : ∀ q : Euc 2, 0 < ‖q‖ → ‖q‖ ≤ R0 → ∀ v : Euc 2,
      (eRad q 0 * v 0 + eRad q 1 * v 1) ^ 2 ≤ qForm (m.G q) v v)
    {y : Euc 2} (γ : PWC1 0 y) {T : ℝ} (hT0 : 0 ≤ T) (hT1 : T ≤ 1) :
    min R0 ‖γ.toFun T‖ ≤
      ∑ i : Fin γ.segments,
        ∫ t in (min T (γ.partition i.castSucc))..(min T (γ.partition i.succ)),
          m.speed γ.toFun (Icc (γ.partition i.castSucc) (γ.partition i.succ)) t := by
  -- First pick T' ∈ [0, T] with ∀ t ∈ [0, T'], ‖γ t‖ ≤ R0 and min R0 ‖γ T‖ ≤ ‖γ T'‖!
  have hex : ∃ T' ∈ Icc 0 T, (∀ t ∈ Icc 0 T', ‖γ.toFun t‖ ≤ R0) ∧
      min R0 ‖γ.toFun T‖ ≤ ‖γ.toFun T'‖ := by
    by_cases hall : ∀ t ∈ Icc 0 T, ‖γ.toFun t‖ ≤ R0
    · exact ⟨T, ⟨hT0, le_rfl⟩, hall, min_le_right _ _⟩
    · let S : Set ℝ := {t ∈ Icc 0 T | R0 ≤ ‖γ.toFun t‖}
      have hSne : S.Nonempty := by
        by_contra hemp; apply hall; intro t ht; by_contra hgt
        exact hemp ⟨t, ht, (lt_of_not_ge hgt).le⟩
      have hSc : IsClosed S :=
        ((γ.continuousOn.mono (Icc_subset_Icc_right hT1)).norm).preimage_isClosed_of_isClosed
          isClosed_Icc isClosed_Ici
      set T' := sInf S
      have hT'm : T' ∈ S := hSc.csInf_mem hSne ⟨0, fun t ht => ht.1.1⟩
      have hstay : ∀ t ∈ Icc 0 T', ‖γ.toFun t‖ ≤ R0 := by
        intro t ht
        rcases eq_or_lt_of_le ht.2 with rfl | hlt
        · by_contra hgt
          have hcont : ContinuousOn (fun s => ‖γ.toFun s‖) (Icc 0 T') :=
            (γ.continuousOn.mono (Icc_subset_Icc_right (hT'm.1.2.trans hT1))).norm
          obtain ⟨s, hs, hsR⟩ := intermediate_value_Icc hT'm.1.1 hcont
            ⟨by rw [γ.source, norm_zero]; exact hR0.le, (lt_of_not_ge hgt).le⟩
          have hs_lt : s < T' := lt_of_le_of_ne hs.2 fun he => by rw [he] at hsR; exact hgt hsR.le
          exact not_le_of_gt hs_lt (csInf_le ⟨0, fun u hu => hu.1.1⟩
            ⟨⟨hs.1, hs.2.trans hT'm.1.2⟩, hsR.ge⟩)
        · by_contra hgt
          exact not_le_of_gt hlt (csInf_le ⟨0, fun u hu => hu.1.1⟩
            ⟨⟨ht.1, hlt.le.trans hT'm.1.2⟩, (lt_of_not_ge hgt).le⟩)
      exact ⟨T', hT'm.1, hstay, (min_le_left _ _).trans hT'm.2⟩
  obtain ⟨T', ⟨hT'0, hT'T⟩, hstay, hmin_le⟩ := hex
  -- Prove ∀ ε > 0, √(‖γ T'‖^2 + ε^2) - ε ≤ RHS!
  suffices heps : ∀ ε > (0 : ℝ),
      Real.sqrt (‖γ.toFun T'‖ ^ 2 + ε ^ 2) - ε ≤
        ∑ i : Fin γ.segments,
          ∫ t in (min T (γ.partition i.castSucc))..(min T (γ.partition i.succ)),
            m.speed γ.toFun (Icc (γ.partition i.castSucc) (γ.partition i.succ)) t by
    refine hmin_le.trans (le_of_forall_pos_le_add fun ε hε => ?_)
    have h1 := heps ε hε
    have h2 : ‖γ.toFun T'‖ ≤ Real.sqrt (‖γ.toFun T'‖ ^ 2 + ε ^ 2) :=
      Real.le_sqrt_of_sq_le (by linarith [sq_nonneg ε])
    linarith
  intro ε hε
  let ρε : ℝ → ℝ := fun t => Real.sqrt (γ.toFun t 0 ^ 2 + γ.toFun t 1 ^ 2 + ε ^ 2)
  have hseg : ∀ i : Fin γ.segments,
      ρε (min T' (γ.partition i.succ)) - ρε (min T' (γ.partition i.castSucc)) ≤
        ∫ t in (min T (γ.partition i.castSucc))..(min T (γ.partition i.succ)),
          m.speed γ.toFun (Icc (γ.partition i.castSucc) (γ.partition i.succ)) t := by
    intro i
    set a := γ.partition i.castSucc; set b := γ.partition i.succ
    have hab : a < b := γ.partition_strictMono Fin.castSucc_lt_succ
    have ha0 : 0 ≤ a := by
      rw [← γ.partition_zero]; exact γ.partition_strictMono.monotone (Fin.zero_le _)
    have hsp_c := m.continuousOn_speed hab (γ.c1_on i)
    have hnn_T : 0 ≤ ∫ t in (min T a)..(min T b), m.speed γ.toFun (Icc a b) t :=
      intervalIntegral.integral_nonneg (min_le_min_left T hab.le) fun _ _ => Real.sqrt_nonneg _
    by_cases haT' : T' ≤ a
    · rw [min_eq_left haT', min_eq_left (haT'.trans hab.le), sub_self]; exact hnn_T
    · have ha_lt : a < T' := lt_of_not_ge haT'
      set b1 := min T' b; set b2 := min T b
      have hb12 : b1 ≤ b2 := min_le_min_right b hT'T
      have hb2b : b2 ≤ b := min_le_right T b
      have hab1 : a < b1 := lt_min ha_lt hab
      rw [min_eq_right ha_lt.le, min_eq_right (ha_lt.le.trans hT'T)]
      let dρ : ℝ → ℝ := fun t =>
        let q := γ.toFun t; let v := derivWithin γ.toFun (Icc a b) t
        (q 0 * v 0 + q 1 * v 1) / ρε t
      have hftc : ∫ t in a..b1, dρ t = ρε b1 - ρε a := by
        have hd_c : ContinuousOn (derivWithin γ.toFun (Icc a b)) (Icc a b) :=
          (γ.c1_on i).continuousOn_derivWithin (uniqueDiffOn_Icc hab) le_rfl
        have hdρ_c : ContinuousOn dρ (uIcc a b1) := by
          rw [uIcc_of_le hab1.le]
          refine (ContinuousOn.div
            ((((contDiff_coord 0).continuous.comp_continuousOn (γ.c1_on i).continuousOn).mul
              ((contDiff_coord 0).continuous.comp_continuousOn hd_c)).add
            (((contDiff_coord 1).continuous.comp_continuousOn (γ.c1_on i).continuousOn).mul
              ((contDiff_coord 1).continuous.comp_continuousOn hd_c)))
            (Real.continuous_sqrt.comp_continuousOn
              (((((contDiff_coord 0).continuous.comp_continuousOn (γ.c1_on i).continuousOn).pow 2).add
                (((contDiff_coord 1).continuous.comp_continuousOn (γ.c1_on i).continuousOn).pow 2)).add
                continuousOn_const))
            fun t _ => (Real.sqrt_pos.mpr (add_pos_of_nonneg_of_pos (add_nonneg (sq_nonneg _) (sq_nonneg _)) (sq_pos_of_pos hε))).ne').mono
              (Icc_subset_Icc_right (hb12.trans hb2b))
        refine intervalIntegral.integral_eq_sub_of_hasDeriv_right
          ((Real.continuous_sqrt.comp_continuousOn
            (((((contDiff_coord 0).continuous.comp_continuousOn (γ.c1_on i).continuousOn).pow 2).add
              (((contDiff_coord 1).continuous.comp_continuousOn (γ.c1_on i).continuousOn).pow 2)).add
              continuousOn_const)).mono (by rw [uIcc_of_le hab1.le]; exact Icc_subset_Icc_right (hb12.trans hb2b)))
          (fun t ht => ?_) hdρ_c.intervalIntegrable
        rw [min_eq_left hab1.le, max_eq_right hab1.le] at ht
        have hda : HasDerivAt γ.toFun (derivWithin γ.toFun (Icc a b) t) t :=
          (((γ.c1_on i).differentiableOn one_ne_zero t
            ⟨ht.1.le, ht.2.le.trans (hb12.trans hb2b)⟩).hasDerivWithinAt).hasDerivAt
            (Icc_mem_nhds ht.1 (lt_of_lt_of_le ht.2 (hb12.trans hb2b)))
        have d0 := (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).hasFDerivAt.comp_hasDerivAt t hda
        have d1 := (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).hasFDerivAt.comp_hasDerivAt t hda
        have hpos_sq : γ.toFun t 0 ^ 2 + γ.toFun t 1 ^ 2 + ε ^ 2 ≠ 0 :=
          (add_pos_of_nonneg_of_pos (add_nonneg (sq_nonneg _) (sq_nonneg _)) (sq_pos_of_pos hε)).ne'
        have dsq := (((d0.pow 2).add (d1.pow 2)).add_const (ε ^ 2)).sqrt hpos_sq
        have hre_ne : ρε t ≠ 0 := (Real.sqrt_pos.mpr (add_pos_of_nonneg_of_pos (add_nonneg (sq_nonneg _) (sq_nonneg _)) (sq_pos_of_pos hε))).ne'
        exact (dsq.congr_deriv (by change (2 * γ.toFun t 0 ^ 1 * (derivWithin γ.toFun (Icc a b) t) 0 + 2 * γ.toFun t 1 ^ 1 * (derivWithin γ.toFun (Icc a b) t) 1) / (2 * ρε t) = (γ.toFun t 0 * (derivWithin γ.toFun (Icc a b) t) 0 + γ.toFun t 1 * (derivWithin γ.toFun (Icc a b) t) 1) / ρε t; field_simp)).hasDerivWithinAt
      have hpt : ∀ t ∈ Icc a b1, dρ t ≤ m.speed γ.toFun (Icc a b) t := by
        intro t ht
        set q := γ.toFun t; set v := derivWithin γ.toFun (Icc a b) t
        by_cases hq0 : q = 0
        · have : dρ t = 0 := by simp [dρ, q, hq0]
          rw [this]; exact Real.sqrt_nonneg _
        · have hnq : 0 < ‖q‖ := norm_pos_iff.mpr hq0
          have hqR : ‖q‖ ≤ R0 := hstay t ⟨ha0.trans ht.1, ht.2.trans (min_le_left T' b)⟩
          have hρε_ge : ‖q‖ ≤ ρε t := by
            dsimp [ρε]; change ‖q‖ ≤ Real.sqrt (q 0 ^ 2 + q 1 ^ 2 + ε ^ 2)
            rw [← norm_sq_euc2 q]; exact Real.le_sqrt_of_sq_le (by linarith [sq_nonneg ε])
          calc dρ t ≤ |q 0 * v 0 + q 1 * v 1| / ρε t :=
                div_le_div_of_nonneg_right (le_abs_self _) (by linarith)
            _ ≤ |q 0 * v 0 + q 1 * v 1| / ‖q‖ :=
                div_le_div_of_nonneg_left (abs_nonneg _) hnq hρε_ge
            _ = |eRad q 0 * v 0 + eRad q 1 * v 1| := by
                have : (q 0 * v 0 + q 1 * v 1) / ‖q‖ = eRad q 0 * v 0 + eRad q 1 * v 1 := by
                  simp [eRad, div_eq_inv_mul]; ring
                rw [← abs_of_pos hnq, ← abs_div, this]
            _ ≤ m.speed γ.toFun (Icc a b) t := by
                unfold SmoothMetric2.speed
                rw [← Real.sqrt_sq_eq_abs]
                exact Real.sqrt_le_sqrt (hrad q hnq hqR v)
      have hdρ_int : IntervalIntegrable dρ MeasureTheory.volume a b1 := by
        have hd_c : ContinuousOn (derivWithin γ.toFun (Icc a b)) (Icc a b) :=
          (γ.c1_on i).continuousOn_derivWithin (uniqueDiffOn_Icc hab) le_rfl
        refine ContinuousOn.intervalIntegrable (by
          rw [uIcc_of_le hab1.le]
          exact (ContinuousOn.div
            ((((contDiff_coord 0).continuous.comp_continuousOn (γ.c1_on i).continuousOn).mul
              ((contDiff_coord 0).continuous.comp_continuousOn hd_c)).add
            (((contDiff_coord 1).continuous.comp_continuousOn (γ.c1_on i).continuousOn).mul
              ((contDiff_coord 1).continuous.comp_continuousOn hd_c)))
            (Real.continuous_sqrt.comp_continuousOn
              (((((contDiff_coord 0).continuous.comp_continuousOn (γ.c1_on i).continuousOn).pow 2).add
                (((contDiff_coord 1).continuous.comp_continuousOn (γ.c1_on i).continuousOn).pow 2)).add
                continuousOn_const))
            fun t _ => (Real.sqrt_pos.mpr (add_pos_of_nonneg_of_pos (add_nonneg (sq_nonneg _) (sq_nonneg _)) (sq_pos_of_pos hε))).ne').mono
              (Icc_subset_Icc_right (hb12.trans hb2b)))
      calc ρε b1 - ρε a = ∫ t in a..b1, dρ t := hftc.symm
        _ ≤ ∫ t in a..b1, m.speed γ.toFun (Icc a b) t :=
            intervalIntegral.integral_mono_on hab1.le hdρ_int
              (ContinuousOn.intervalIntegrable (hsp_c.mono (by rw [uIcc_of_le hab1.le]; exact Icc_subset_Icc_right (hb12.trans hb2b)))) hpt
        _ ≤ ∫ t in a..b2, m.speed γ.toFun (Icc a b) t := by
            have hi1 : IntervalIntegrable (m.speed γ.toFun (Icc a b)) MeasureTheory.volume a b1 :=
              ContinuousOn.intervalIntegrable (hsp_c.mono (by rw [uIcc_of_le hab1.le]; exact Icc_subset_Icc_right (hb12.trans hb2b)))
            have hi2 : IntervalIntegrable (m.speed γ.toFun (Icc a b)) MeasureTheory.volume b1 b2 :=
              ContinuousOn.intervalIntegrable (hsp_c.mono (fun s hs => by rw [uIcc_of_le hb12] at hs; exact ⟨hab1.le.trans hs.1, hs.2.trans hb2b⟩))
            have hsp := (intervalIntegral.integral_add_adjacent_intervals hi1 hi2).symm
            have hrem : 0 ≤ ∫ t in b1..b2, m.speed γ.toFun (Icc a b) t :=
              intervalIntegral.integral_nonneg hb12 fun _ _ => Real.sqrt_nonneg _
            linarith
  have htel : ρε (min T' (γ.partition (Fin.last γ.segments))) - ρε (min T' (γ.partition 0)) =
      ∑ i : Fin γ.segments,
        (ρε (min T' (γ.partition i.succ)) - ρε (min T' (γ.partition i.castSucc))) := by
    let f : ℕ → ℝ := fun k =>
      if hk : k < γ.segments + 1 then ρε (min T' (γ.partition ⟨k, hk⟩)) else 0
    have h := (Finset.sum_range_sub f γ.segments).symm
    rw [← Fin.sum_univ_eq_sum_range] at h
    have hfL : f γ.segments = ρε (min T' (γ.partition (Fin.last γ.segments))) := dif_pos (Nat.lt_succ_self _)
    have hf0 : f 0 = ρε (min T' (γ.partition 0)) := dif_pos (Nat.succ_pos _)
    rw [hfL, hf0] at h
    refine h.trans (Finset.sum_congr rfl fun i _ => ?_)
    dsimp only [f]; rw [dif_pos (Nat.succ_lt_succ i.isLt), dif_pos (Nat.lt_succ_of_lt i.isLt)]; rfl
  have hsum := (htel.le).trans (Finset.sum_le_sum fun i _ => hseg i)
  rw [γ.partition_last, min_eq_left (hT'T.trans hT1), γ.partition_zero, min_eq_right hT'0] at hsum
  have h0 : ρε 0 = ε := by
    simp [ρε, γ.source, Real.sqrt_sq hε.le]
  have h1 : ρε T' = Real.sqrt (‖γ.toFun T'‖ ^ 2 + ε ^ 2) := by
    simp only [ρε, ← norm_sq_euc2]
  rwa [h0, h1] at hsum

/-- Outer suffix lower bound: on `[T, 1]` where `‖γ t‖ ≥ R0` and `‖γ T‖ = R0`, the suffix integral
is at least `graphDistFun PhiPer (H (‖γ 1‖ - R0, b0 * argEuc (γ 1)))`. -/
private lemma outer_suffix_lower (m : SmoothMetric2) {R0 b0 LX : ℝ}
    {PhiPer invX : ℝ → ℝ} {H : ℝ × ℝ → ℝ × ℝ}
    (hR0 : 0 < R0) (hPP_per : ∀ X, PhiPer (X + 2 * LX) = PhiPer X)
    (hH : ContDiff ℝ ∞ H)
    (hH_per : ∀ u s, H (u, s + 2 * (Real.pi * b0)) = ((H (u, s)).1 + 2 * LX, (H (u, s)).2))
    (hH_zero : ∀ s, H (0, s) = (invX s, PhiPer (invX s)))
    (hout : ∀ q : Euc 2, R0 < ‖q‖ → ∀ i j, m.G q i j = outMat R0 b0 H q i j)
    (hstay_eq : ∀ q : Euc 2, ‖q‖ = R0 → ∀ i j, m.G q i j = outMat R0 b0 H q i j)
    {y : Euc 2} (γ : PWC1 0 y) {T : ℝ} (hT0 : 0 ≤ T) (hT1 : T ≤ 1)
    (hγT : ‖γ.toFun T‖ = R0) (hge : ∀ t ∈ Icc T 1, R0 ≤ ‖γ.toFun t‖) :
    graphDistFun PhiPer (H (‖y‖ - R0, b0 * argEuc y)) ≤
      ∑ i : Fin γ.segments,
        ∫ t in (max T (γ.partition i.castSucc))..(max T (γ.partition i.succ)),
          m.speed γ.toFun (Icc (γ.partition i.castSucc) (γ.partition i.succ)) t := by
  have hHfd_per : ∀ u s, fderiv ℝ H (u, s + 2 * (Real.pi * b0)) = fderiv ℝ H (u, s) :=
    fderiv_H_periodic hH hH_per
  have hH_int : ∀ (k : ℤ) u s,
      H (u, s + k * (2 * (Real.pi * b0))) = ((H (u, s)).1 + k * (2 * LX), (H (u, s)).2) := by
    intro k u s
    have h2 : (H (u, s + k * (2 * (Real.pi * b0)))).2 = (H (u, s)).2 :=
      (Function.Periodic.int_mul (f := fun t => (H (u, t)).2) (fun t => by change (H (u, t + 2 * (Real.pi * b0))).2 = (H (u, t)).2; rw [hH_per]) k) s
    have h1 : (H (u, s + k * (2 * (Real.pi * b0)))).1 = (H (u, s)).1 + k * (2 * LX) := by
      by_cases hb : b0 = 0
      · subst hb; simp only [mul_zero, add_zero]
        have hLX0 : LX = 0 := by linarith [show (H (u, s)).1 = (H (u, s)).1 + 2 * LX by simpa using congr_arg Prod.fst (hH_per u s)]
        simp [hLX0]
      · have hpb : Real.pi * b0 ≠ 0 := mul_ne_zero Real.pi_ne_zero hb
        have hper1 : Function.Periodic (fun t => (H (u, t)).1 - (LX / (Real.pi * b0)) * t) (2 * (Real.pi * b0)) := fun t => by
          dsimp only; rw [congr_arg Prod.fst (hH_per u t)]; field_simp; ring
        have hk1 := (hper1.int_mul k) s
        have hlin : (LX / (Real.pi * b0)) * (s + (k : ℝ) * (2 * (Real.pi * b0))) - (LX / (Real.pi * b0)) * s = (k : ℝ) * (2 * LX) := by field_simp; ring
        linarith
    exact Prod.ext h1 h2
  let eucN : ℝ × ℝ → ℝ := fun P => Real.sqrt (P.1 ^ 2 + P.2 ^ 2)
  have heuc_tri : ∀ A B C : ℝ × ℝ,
      eucN (C.1 - A.1, C.2 - A.2) ≤ eucN (C.1 - B.1, C.2 - B.2) + eucN (B.1 - A.1, B.2 - A.2) := by
    intro A B C
    have heq : ∀ P : ℝ × ℝ, eucN P = ‖mk2 P.1 P.2‖ := fun P => by
      have hns := (norm_sq_euc2 (mk2 P.1 P.2)).symm
      dsimp only [eucN, mk2_zero, mk2_one] at hns ⊢; rw [hns, Real.sqrt_sq (norm_nonneg _)]
    rw [heq, heq, heq]
    have htri := norm_sub_le_norm_sub_add_norm_sub (mk2 C.1 C.2) (mk2 B.1 B.2) (mk2 A.1 A.2)
    have e1 : mk2 (C.1 - A.1) (C.2 - A.2) = mk2 C.1 C.2 - mk2 A.1 A.2 := euc2_ext rfl rfl
    have e2 : mk2 (C.1 - B.1) (C.2 - B.2) = mk2 C.1 C.2 - mk2 B.1 B.2 := euc2_ext rfl rfl
    have e3 : mk2 (B.1 - A.1) (B.2 - A.2) = mk2 B.1 B.2 - mk2 A.1 A.2 := euc2_ext rfl rfl
    rwa [e1, e2, e3]
  -- Per-segment angle-lift & pullback bound on [a', b'] = [max T a, max T b]!
  have hseg_lift : ∀ (i : Fin γ.segments) (θa : ℝ),
      let a' := max T (γ.partition i.castSucc)
      let b' := max T (γ.partition i.succ)
      ‖γ.toFun a'‖ * Real.cos θa = γ.toFun a' 0 ∧ ‖γ.toFun a'‖ * Real.sin θa = γ.toFun a' 1 →
      ∃ θb : ℝ,
        (‖γ.toFun b'‖ * Real.cos θb = γ.toFun b' 0 ∧ ‖γ.toFun b'‖ * Real.sin θb = γ.toFun b' 1) ∧
        eucN ((H (‖γ.toFun b'‖ - R0, b0 * θb)).1 - (H (‖γ.toFun a'‖ - R0, b0 * θa)).1,
              (H (‖γ.toFun b'‖ - R0, b0 * θb)).2 - (H (‖γ.toFun a'‖ - R0, b0 * θa)).2) ≤
          ∫ t in a'..b',
            m.speed γ.toFun (Icc (γ.partition i.castSucc) (γ.partition i.succ)) t := by
    intro i θa a' b' hθa
    set a := γ.partition i.castSucc; set b := γ.partition i.succ
    have hab : a < b := γ.partition_strictMono Fin.castSucc_lt_succ
    have hb1 : b ≤ 1 := by
      rw [← γ.partition_last]; exact γ.partition_strictMono.monotone (Fin.le_last _)
    have ha'b' : a' ≤ b' := max_le_max_left T hab.le
    rcases eq_or_lt_of_le ha'b' with heq | hlt
    · refine ⟨θa, by rwa [← heq], ?_⟩
      rw [← heq]; simp [eucN]
    · have hTb_le : T ≤ b := by
        by_contra h; have hgt : b < T := lt_of_not_ge h
        have ha'T : a' = T := max_eq_left (hab.le.trans hgt.le)
        have hb'T : b' = T := max_eq_left hgt.le
        linarith
      have hb'_eq : b' = b := max_eq_right hTb_le
      have hsub : Icc a' b' ⊆ Icc a b := Icc_subset_Icc (le_max_right T a) hb'_eq.le
      have hne : ∀ t ∈ Icc a' b', γ.toFun t ≠ 0 := fun t ht =>
        norm_pos_iff.mp (lt_of_lt_of_le hR0 (hge t ⟨(le_max_left T a).trans ht.1,
          ht.2.trans (hb'_eq.le.trans hb1)⟩))
      obtain ⟨θ, hθ0, hθ_cs, hθ_hd⟩ :=
        lift_angle_Icc hlt ((γ.c1_on i).mono hsub) hne θa hθa
      refine ⟨θ b', hθ_cs b' ⟨hlt.le, le_rfl⟩, ?_⟩
      let Γ : ℝ → Euc 2 := fun t =>
        let P := H (‖γ.toFun t‖ - R0, b0 * θ t)
        mk2 P.1 P.2
      have hΓ_hd : ∀ t ∈ Icc a' b',
          let q := γ.toFun t
          let v := derivWithin γ.toFun (Icc a b) t
          let Hu := fderiv ℝ H (‖q‖ - R0, b0 * θ t) (1, 0)
          let Hs := fderiv ℝ H (‖q‖ - R0, b0 * θ t) (0, 1)
          let vr := eRad q 0 * v 0 + eRad q 1 * v 1
          let vs := (b0 / ‖q‖) * (eTan q 0 * v 0 + eTan q 1 * v 1)
          HasDerivWithinAt Γ (mk2 (vr * Hu.1 + vs * Hs.1) (vr * Hu.2 + vs * Hs.2))
            (Icc a' b') t := by
        intro t ht
        set q := γ.toFun t; set v := derivWithin γ.toFun (Icc a b) t
        have hq0 : q ≠ 0 := hne t ht
        have hnq : 0 < ‖q‖ := norm_pos_iff.mpr hq0
        have hdγ : HasDerivWithinAt γ.toFun v (Icc a' b') t :=
          (((γ.c1_on i).differentiableOn one_ne_zero t (hsub ht)).hasDerivWithinAt).mono hsub
        have hdw_eq : derivWithin γ.toFun (Icc a' b') t = v :=
          hdγ.derivWithin (uniqueDiffOn_Icc hlt t ht)
        have hdu : HasDerivWithinAt (fun s => ‖γ.toFun s‖ - R0)
            (eRad q 0 * v 0 + eRad q 1 * v 1) (Icc a' b') t := by
          refine (((hasFDerivAt_norm_euc2 hq0).comp_hasDerivWithinAt t hdγ).sub_const R0).congr_deriv ?_
          simp [eRad, add_apply, smul_apply, smul_eq_mul]
        have hds : HasDerivWithinAt (fun s => b0 * θ s)
            ((b0 / ‖q‖) * (eTan q 0 * v 0 + eTan q 1 * v 1)) (Icc a' b') t := by
          refine ((hθ_hd t ht).const_mul b0).congr_deriv ?_
          change b0 * ((q 0 * (derivWithin γ.toFun (Icc a' b') t) 1 - q 1 * (derivWithin γ.toFun (Icc a' b') t) 0) / ‖q‖ ^ 2) = _
          rw [hdw_eq]; simp only [eTan, PiLp.smul_apply, smul_eq_mul, mk2_zero, mk2_one]
          have := hnq.ne'; field_simp; ring
        have hfdH := (hH.differentiable (by simp) (‖q‖ - R0, b0 * θ t)).hasFDerivAt
        have hpair := hfdH.comp_hasDerivWithinAt t (hdu.prodMk hds)
        set vr := eRad q 0 * v 0 + eRad q 1 * v 1
        set vs := (b0 / ‖q‖) * (eTan q 0 * v 0 + eTan q 1 * v 1)
        set Hu := fderiv ℝ H (‖q‖ - R0, b0 * θ t) (1, 0)
        set Hs := fderiv ℝ H (‖q‖ - R0, b0 * θ t) (0, 1)
        have hval : fderiv ℝ H (‖q‖ - R0, b0 * θ t) (vr, vs) =
            (vr * Hu.1 + vs * Hs.1, vr * Hu.2 + vs * Hs.2) := by
          rw [show ((vr, vs) : ℝ × ℝ) = vr • (1, 0) + vs • (0, 1) by ext <;> simp,
            map_add, map_smul, map_smul]; ext <;> simp [Hu, Hs]
        have hp' := hpair.congr_deriv hval
        have hc1 := ((ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivWithinAt t hp').smul_const
          (mk2 1 0)
        have hc2 := ((ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivWithinAt t hp').smul_const
          (mk2 0 1)
        exact ((hc1.add hc2).congr (fun s _ => euc2_ext (by simp [Γ]) (by simp [Γ]))
          (euc2_ext (by simp [Γ]) (by simp [Γ]))).congr_deriv (euc2_ext (by simp [mk2, PiLp.add_apply, PiLp.smul_apply, vr, vs, Hu, Hs, mul_assoc]) (by simp [mk2, PiLp.add_apply, PiLp.smul_apply, vr, vs, Hu, Hs, mul_assoc]))
      have hsp_eq : ∀ t ∈ Icc a' b',
          ‖derivWithin Γ (Icc a' b') t‖ = m.speed γ.toFun (Icc a b) t := by
        intro t ht
        have hdw := (hΓ_hd t ht).derivWithin (uniqueDiffOn_Icc hlt t ht)
        rw [hdw]
        have hqR : R0 ≤ ‖γ.toFun t‖ := hge t ⟨(le_max_left T a).trans ht.1,
          ht.2.trans (hb'_eq.le.trans hb1)⟩
        have hGeq : m.G (γ.toFun t) = outMat R0 b0 H (γ.toFun t) := by
          ext k l; rcases eq_or_lt_of_le hqR with he | hg
          · exact hstay_eq _ he.symm k l
          · exact hout _ hg k l
        have ⟨ac, as⟩ := norm_cos_sin_argEuc (γ.toFun t)
        have ⟨tc, ts⟩ := hθ_cs t ht
        have hnq : ‖γ.toFun t‖ ≠ 0 := norm_ne_zero_iff.mpr (hne t ht)
        have hk := eq_add_int_mul_two_pi_of_cos_sin
          (mul_left_cancel₀ hnq (ac.trans tc.symm)) (mul_left_cancel₀ hnq (as.trans ts.symm))
        unfold SmoothMetric2.speed
        rw [hGeq, qForm_outMat R0 b0 H (γ.toFun t) _ _ hHfd_per hk,
          ← sq_eq_sq₀ (norm_nonneg _) (Real.sqrt_nonneg _), norm_sq_euc2]
        simp only [mk2_zero, mk2_one]
        rw [Real.sq_sqrt (add_nonneg (mul_self_nonneg _) (mul_self_nonneg _))]; ring
      have hΓ_cont : ContinuousOn Γ (uIcc a' b') := by
        rw [uIcc_of_le hlt.le]; exact fun t ht => (hΓ_hd t ht).continuousWithinAt
      have hdΓ_cont : ContinuousOn (derivWithin Γ (Icc a' b')) (Icc a' b') := by
        have hθ_c : ContinuousOn θ (Icc a' b') := fun t ht => (hθ_hd t ht).continuousWithinAt
        have hγ_c := (γ.c1_on i).continuousOn.mono hsub
        have hd_c := ((γ.c1_on i).continuousOn_derivWithin (uniqueDiffOn_Icc hab) le_rfl).mono hsub
        have hus_c : ContinuousOn (fun t => (‖γ.toFun t‖ - R0, b0 * θ t)) (Icc a' b') :=
          (hγ_c.norm.sub continuousOn_const).prodMk (continuousOn_const.mul hθ_c)
        have hHu_c : ContinuousOn (fun t => fderiv ℝ H (‖γ.toFun t‖ - R0, b0 * θ t) (1, 0))
            (Icc a' b') :=
          (((hH.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const).continuous).comp_continuousOn hus_c
        have hHs_c : ContinuousOn (fun t => fderiv ℝ H (‖γ.toFun t‖ - R0, b0 * θ t) (0, 1))
            (Icc a' b') :=
          (((hH.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const).continuous).comp_continuousOn hus_c
        have hvr_c : ContinuousOn (fun t =>
            eRad (γ.toFun t) 0 * derivWithin γ.toFun (Icc a b) t 0 +
            eRad (γ.toFun t) 1 * derivWithin γ.toFun (Icc a b) t 1) (Icc a' b') := by
          have hinv : ContinuousOn (fun t => ‖γ.toFun t‖⁻¹) (Icc a' b') :=
            hγ_c.norm.inv₀ fun t ht => norm_ne_zero_iff.mpr (hne t ht)
          exact ((hinv.mul ((contDiff_coord 0).continuous.comp_continuousOn hγ_c)).mul
            ((contDiff_coord 0).continuous.comp_continuousOn hd_c)).add
            ((hinv.mul ((contDiff_coord 1).continuous.comp_continuousOn hγ_c)).mul
              ((contDiff_coord 1).continuous.comp_continuousOn hd_c))
        have hvs_c : ContinuousOn (fun t =>
            (b0 / ‖γ.toFun t‖) * (eTan (γ.toFun t) 0 * derivWithin γ.toFun (Icc a b) t 0 +
              eTan (γ.toFun t) 1 * derivWithin γ.toFun (Icc a b) t 1)) (Icc a' b') := by
          have hinv : ContinuousOn (fun t => ‖γ.toFun t‖⁻¹) (Icc a' b') :=
            hγ_c.norm.inv₀ fun t ht => norm_ne_zero_iff.mpr (hne t ht)
          exact (continuousOn_const.div hγ_c.norm fun t ht => norm_ne_zero_iff.mpr (hne t ht)).mul
            (((hinv.mul ((contDiff_coord 1).neg.continuous.comp_continuousOn hγ_c)).mul
              ((contDiff_coord 0).continuous.comp_continuousOn hd_c)).add
              ((hinv.mul ((contDiff_coord 0).continuous.comp_continuousOn hγ_c)).mul
                ((contDiff_coord 1).continuous.comp_continuousOn hd_c)))
        have hc0 := (hvr_c.mul (continuous_fst.comp_continuousOn hHu_c)).add
          (hvs_c.mul (continuous_fst.comp_continuousOn hHs_c))
        have hc1 := (hvr_c.mul (continuous_snd.comp_continuousOn hHu_c)).add
          (hvs_c.mul (continuous_snd.comp_continuousOn hHs_c))
        refine ((hc0.smul (continuousOn_const (c := mk2 1 0))).add (hc1.smul (continuousOn_const (c := mk2 0 1)))).congr fun t ht => ?_
        rw [(hΓ_hd t ht).derivWithin (uniqueDiffOn_Icc hlt t ht)]
        exact euc2_ext (by simp [mk2, PiLp.add_apply, PiLp.smul_apply]) (by simp [mk2, PiLp.add_apply, PiLp.smul_apply])
      have hftc : ∫ t in a'..b', derivWithin Γ (Icc a' b') t = Γ b' - Γ a' :=
        intervalIntegral.integral_eq_sub_of_hasDeriv_right hΓ_cont
          (fun t ht => by
            rw [min_eq_left hlt.le, max_eq_right hlt.le] at ht
            exact ((hΓ_hd t ⟨ht.1.le, ht.2.le⟩).mono Ioo_subset_Icc_self).hasDerivAt
              (Ioo_mem_nhds ht.1 ht.2) |>.hasDerivWithinAt.congr_deriv
              ((hΓ_hd t ⟨ht.1.le, ht.2.le⟩).derivWithin (uniqueDiffOn_Icc hlt t ⟨ht.1.le, ht.2.le⟩)).symm)
          (ContinuousOn.intervalIntegrable (by rwa [uIcc_of_le hlt.le]))
      have hn_eq : eucN ((H (‖γ.toFun b'‖ - R0, b0 * θ b')).1 - (H (‖γ.toFun a'‖ - R0, b0 * θa)).1,
          (H (‖γ.toFun b'‖ - R0, b0 * θ b')).2 - (H (‖γ.toFun a'‖ - R0, b0 * θa)).2) =
          ‖Γ b' - Γ a'‖ := by
        dsimp [eucN, Γ]; rw [hθ0, ← sq_eq_sq₀ (Real.sqrt_nonneg _) (norm_nonneg _),
          Real.sq_sqrt (by positivity), norm_sq_euc2]; simp
      rw [hn_eq, ← hftc]
      refine (intervalIntegral.norm_integral_le_integral_norm hlt.le).trans (le_of_eq ?_)
      refine intervalIntegral.integral_congr fun t ht => ?_
      rw [uIcc_of_le hlt.le] at ht; exact hsp_eq t ht
  -- Chain across all k = 0 .. γ.segments by induction!
  let θstart := argEuc (γ.toFun T)
  have hchain : ∀ k : ℕ, (hk : k ≤ γ.segments) →
      let tk := max T (γ.partition ⟨k, Nat.lt_succ_of_le hk⟩)
      ∃ θk : ℝ,
        (‖γ.toFun tk‖ * Real.cos θk = γ.toFun tk 0 ∧
          ‖γ.toFun tk‖ * Real.sin θk = γ.toFun tk 1) ∧
        eucN ((H (‖γ.toFun tk‖ - R0, b0 * θk)).1 - (H (0, b0 * θstart)).1,
              (H (‖γ.toFun tk‖ - R0, b0 * θk)).2 - (H (0, b0 * θstart)).2) ≤
          ∑ i : Fin γ.segments, if i.val < k then
            ∫ t in (max T (γ.partition i.castSucc))..(max T (γ.partition i.succ)),
              m.speed γ.toFun (Icc (γ.partition i.castSucc) (γ.partition i.succ)) t else 0 := by
    intro k; induction k with
    | zero =>
      intro hk
      have ht0 : max T (γ.partition ⟨0, Nat.lt_succ_of_le hk⟩) = T := by
        change max T (γ.partition 0) = T; rw [γ.partition_zero]; exact max_eq_left hT0
      refine ⟨θstart, by rw [ht0]; exact norm_cos_sin_argEuc _, ?_⟩
      rw [ht0, hγT, sub_self, Finset.sum_eq_zero (fun i _ => if_neg (Nat.not_lt_zero _))]
      simp [eucN]
    | succ k ih =>
      intro hk
      obtain ⟨θk, hcs_k, hbd_k⟩ := ih (Nat.le_of_succ_le hk)
      let ik : Fin γ.segments := ⟨k, hk⟩
      obtain ⟨θk1, hcs_k1, hbd_seg⟩ := hseg_lift ik θk hcs_k
      refine ⟨θk1, hcs_k1, ?_⟩
      have hsplit : (∑ i : Fin γ.segments, if i.val < k + 1 then
          ∫ t in (max T (γ.partition i.castSucc))..(max T (γ.partition i.succ)),
            m.speed γ.toFun (Icc (γ.partition i.castSucc) (γ.partition i.succ)) t else 0) =
          (∑ i : Fin γ.segments, if i.val < k then
            ∫ t in (max T (γ.partition i.castSucc))..(max T (γ.partition i.succ)),
              m.speed γ.toFun (Icc (γ.partition i.castSucc) (γ.partition i.succ)) t else 0) +
          ∫ t in (max T (γ.partition ik.castSucc))..(max T (γ.partition ik.succ)),
            m.speed γ.toFun (Icc (γ.partition ik.castSucc) (γ.partition ik.succ)) t := by
        have : ∀ i : Fin γ.segments,
            (if i.val < k + 1 then
              ∫ t in (max T (γ.partition i.castSucc))..(max T (γ.partition i.succ)),
                m.speed γ.toFun (Icc (γ.partition i.castSucc) (γ.partition i.succ)) t else 0) =
            (if i.val < k then
              ∫ t in (max T (γ.partition i.castSucc))..(max T (γ.partition i.succ)),
                m.speed γ.toFun (Icc (γ.partition i.castSucc) (γ.partition i.succ)) t else 0) +
            (if i = ik then
              ∫ t in (max T (γ.partition i.castSucc))..(max T (γ.partition i.succ)),
                m.speed γ.toFun (Icc (γ.partition i.castSucc) (γ.partition i.succ)) t else 0) := by
          intro i
          by_cases h1 : i.val < k
          · have h2 : i.val < k + 1 := Nat.lt_succ_of_lt h1
            have h3 : i ≠ ik := fun he => by subst he; exact Nat.lt_irrefl k h1
            simp [h1, h2, h3]
          · by_cases h3 : i = ik
            · subst h3; simp [ik]
            · have hne_v : i.val ≠ k := fun hv => h3 (Fin.ext hv)
              have h2 : ¬ i.val < k + 1 := by omega
              simp [h1, h2, h3]
        simp_rw [this]; rw [Finset.sum_add_distrib, Finset.sum_ite_eq', if_pos (Finset.mem_univ _)]
      rw [hsplit]
      exact (heuc_tri (H (0, b0 * θstart))
        (H (‖γ.toFun (max T (γ.partition ik.castSucc))‖ - R0, b0 * θk))
        (H (‖γ.toFun (max T (γ.partition ik.succ))‖ - R0, b0 * θk1))).trans
        (by rw [add_comm]; exact add_le_add hbd_k hbd_seg)
  obtain ⟨θ1, hcs1, hbd1⟩ := hchain γ.segments le_rfl
  have ht1 : max T (γ.partition ⟨γ.segments, Nat.lt_succ_self _⟩) = 1 := by
    change max T (γ.partition (Fin.last γ.segments)) = 1
    rw [γ.partition_last]; exact max_eq_right hT1
  simp only [ht1, γ.target, Fin.is_lt, ↓reduceIte] at hcs1 hbd1
  refine le_trans ?_ hbd1
  have hny : ‖y‖ ≠ 0 := (lt_of_lt_of_le hR0 (by rw [← γ.target]; exact hge 1 ⟨hT1, le_rfl⟩)).ne'
  have ⟨ac, as⟩ := norm_cos_sin_argEuc y
  obtain ⟨k, hk⟩ := eq_add_int_mul_two_pi_of_cos_sin
    (mul_left_cancel₀ hny (hcs1.1.trans ac.symm)) (mul_left_cancel₀ hny (hcs1.2.trans as.symm))
  have hH1 : H (‖y‖ - R0, b0 * θ1) =
      ((H (‖y‖ - R0, b0 * argEuc y)).1 + k * (2 * LX), (H (‖y‖ - R0, b0 * argEuc y)).2) := by
    rw [hk, show b0 * (argEuc y + k * (2 * Real.pi)) =
      b0 * argEuc y + k * (2 * (Real.pi * b0)) by ring, hH_int k]
  rw [hH1, hH_zero (b0 * θstart)]
  refine (graphDistFun_periodic hPP_per (H (‖y‖ - R0, b0 * argEuc y)) k).symm.le.trans ?_
  exact ciInf_le ⟨0, by rintro _ ⟨X, rfl⟩; exact Real.sqrt_nonneg _⟩ (invX (b0 * θstart))

end CounterMetric

/-! ### 5. Exact distance formulas, global sectional curvature bound, manifold bridge & disproof -/

section FinalDisproof

open OMA.S_mo_264403

/-- Exact distance from `0` in `buildCounterMetric`:
- `m.rdist 0 p = ‖p‖` for `‖p‖ ≤ R0`;
- `m.rdist 0 p = R0 + graphDistFun PhiPer (H (‖p‖ - R0, b0 * argEuc p))` for `R0 ≤ ‖p‖`. -/
private lemma counter_rdist_zero (m : SmoothMetric2)
    {R0 b0 LX δ_cap : ℝ} {fCap : ℝ → ℝ → ℝ} {PhiPer invX : ℝ → ℝ} {H : ℝ × ℝ → ℝ × ℝ}
    (hR0 : 14 ≤ R0) (hb0 : 5 ≤ b0)
    (hPP : ContDiff ℝ ∞ PhiPer) (hPP_per : ∀ X, PhiPer (X + 2 * LX) = PhiPer X)
    (_hPP_bd : ∀ X, |PhiPer X| ≤ δ_cap ∧ |deriv PhiPer X| ≤ δ_cap)
    (hH : ContDiff ℝ ∞ H)
    (hH_per : ∀ u s, H (u, s + 2 * (Real.pi * b0)) = ((H (u, s)).1 + 2 * LX, (H (u, s)).2))
    (hH_zero : ∀ s, H (0, s) = (invX s, PhiPer (invX s)))
    (hH_det : ∀ u > (-1 / 2 : ℝ), ∀ s,
      1 / 2 ≤ (fderiv ℝ H (u, s) (0, 1)).1 * (fderiv ℝ H (u, s) (1, 0)).2 -
        (fderiv ℝ H (u, s) (1, 0)).1 * (fderiv ℝ H (u, s) (0, 1)).2)
    (hH_above : ∀ u ≥ (0 : ℝ), ∀ s, PhiPer (H (u, s)).1 ≤ (H (u, s)).2 ∧
      ((H (u, s)).2 = PhiPer (H (u, s)).1 ↔ u = 0) ∧
      (1 / 2) * u ≤ (H (u, s)).2 - PhiPer (H (u, s)).1)
    (hH_below : ∀ u ∈ Ioo (-1 / 2 : ℝ) 0, ∀ s, (H (u, s)).2 < PhiPer (H (u, s)).1)
    (hH_bij : ∀ P : ℝ × ℝ, PhiPer P.1 ≤ P.2 →
      ∃ us : ℝ × ℝ, 0 ≤ us.1 ∧ H us = P ∧
        ∀ us' : ℝ × ℝ, 0 ≤ us'.1 → H us' = P → us' = us)
    (hG_cap : ∀ q : Euc 2, ‖q‖ ≤ R0 → ∀ i j, m.G q i j = capMat fCap q i j)
    (hG_out : ∀ q : Euc 2, R0 ≤ ‖q‖ → ∀ i j, m.G q i j = outMat R0 b0 H q i j) :
    (∀ p : Euc 2, ‖p‖ ≤ R0 → m.rdist 0 p = ‖p‖) ∧
    (∀ p : Euc 2, R0 ≤ ‖p‖ →
      m.rdist 0 p = R0 + graphDistFun PhiPer (H (‖p‖ - R0, b0 * argEuc p))) := by
  have hR0_pos : 0 < R0 := by linarith
  have hb0_pos : 0 < b0 := by linarith
  have hrad : ∀ q : Euc 2, 0 < ‖q‖ → ‖q‖ ≤ R0 → ∀ v : Euc 2,
      (eRad q 0 * v 0 + eRad q 1 * v 1) ^ 2 ≤ qForm (m.G q) v v := by
    intro q hqp hqR v
    have hGe : m.G q = capMat fCap q := by ext i j; exact hG_cap q hqR i j
    rw [hGe, qForm_capMat fCap (norm_pos_iff.mp hqp) v v]
    have hnn : 0 ≤ (fCap ‖q‖ (argEuc q) / ‖q‖) ^ 2 *
        (eTan q 0 * v 0 + eTan q 1 * v 1) * (eTan q 0 * v 0 + eTan q 1 * v 1) := by
      rw [mul_assoc]; exact mul_nonneg (sq_nonneg _) (mul_self_nonneg _)
    linarith [sq (eRad q 0 * v 0 + eRad q 1 * v 1)]
  have hcap_upper : ∀ p : Euc 2, ‖p‖ ≤ R0 → m.rdist 0 p ≤ ‖p‖ := by
    intro p hp
    refine (m.rdist_le_len (linePWC1 0 p)).trans (le_of_eq ?_)
    have hl : m.len (linePWC1 0 p) =
        ∫ t in (0 : ℝ)..1, m.speed (linePWC1 0 p).toFun (Icc 0 1) t :=
      Fin.sum_univ_one _
    rw [hl]
    have hsp : EqOn (m.speed (linePWC1 0 p).toFun (Icc 0 1)) (fun _ => ‖p‖) (uIcc 0 1) := by
      rw [uIcc_of_le zero_le_one]; intro t ht
      have hfn : (linePWC1 0 p).toFun = fun s : ℝ => s • p := by ext s i; simp [linePWC1]
      have hd : HasDerivWithinAt (fun s : ℝ => s • p) p (Icc 0 1) t := by
        simpa using (hasDerivAt_id t).smul_const p |>.hasDerivWithinAt
      have hdw : derivWithin (linePWC1 0 p).toFun (Icc 0 1) t = p := by
        rw [hfn]; exact hd.derivWithin (uniqueDiffOn_Icc zero_lt_one t ht)
      have htp_le : ‖t • p‖ ≤ R0 := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg ht.1]
        exact (mul_le_of_le_one_left (norm_nonneg p) ht.2).trans hp
      have hGe : m.G (t • p) = capMat fCap (t • p) := by ext i j; exact hG_cap _ htp_le i j
      unfold SmoothMetric2.speed; rw [hdw, show (linePWC1 0 p).toFun t = t • p by rw [hfn]]
      rw [hGe]
      by_cases htp0 : t • p = 0
      · simp only [qForm_expand, capMat, htp0, ↓reduceIte, Fin.isValue, one_ne_zero, zero_ne_one]
        have : 1 * p 0 * p 0 + 0 * p 0 * p 1 + 0 * p 1 * p 0 + 1 * p 1 * p 1 = ‖p‖ ^ 2 := by
          rw [norm_sq_euc2]; ring
        rw [this, Real.sqrt_sq (norm_nonneg p)]
      · have ht_pos : 0 < t := lt_of_le_of_ne ht.1 fun h0 => htp0 (by simp [← h0])
        have hp_pos : 0 < ‖p‖ := norm_pos_iff.mpr fun h0 => htp0 (by simp [h0])
        rw [qForm_capMat fCap htp0 p p]
        have hnt : ‖t • p‖ = t * ‖p‖ := by rw [norm_smul, Real.norm_eq_abs, abs_of_pos ht_pos]
        have hr_val : eRad (t • p) 0 * p 0 + eRad (t • p) 1 * p 1 = ‖p‖ := by
          simp only [eRad, hnt, PiLp.smul_apply, smul_eq_mul]
          have hpsq := (norm_sq_euc2 p).symm
          have := ht_pos.ne'; have := hp_pos.ne'
          field_simp; linarith
        have ht_val : eTan (t • p) 0 * p 0 + eTan (t • p) 1 * p 1 = 0 := by
          simp only [eTan, hnt, PiLp.smul_apply, smul_eq_mul, mk2_zero, mk2_one]; ring
        rw [hr_val, ht_val]; simp
    rw [intervalIntegral.integral_congr hsp]; simp
  have hcap_eq : ∀ p : Euc 2, ‖p‖ ≤ R0 → m.rdist 0 p = ‖p‖ := by
    intro p hp
    refine le_antisymm (hcap_upper p hp) (m.le_rdist fun γ => ?_)
    have h1 := radial_prefix_lower m hR0_pos hrad γ zero_le_one le_rfl
    rw [γ.target, min_eq_right hp] at h1
    refine h1.trans (le_of_eq (Finset.sum_congr rfl fun i _ => ?_))
    have ha1 : γ.partition i.castSucc ≤ 1 := by
      rw [← γ.partition_last]; exact γ.partition_strictMono.monotone (Fin.le_last _)
    have hb1 : γ.partition i.succ ≤ 1 := by
      rw [← γ.partition_last]; exact γ.partition_strictMono.monotone (Fin.le_last _)
    rw [min_eq_right ha1, min_eq_right hb1]
  refine ⟨hcap_eq, fun p hp => le_antisymm ?_ ?_⟩
  · -- Upper bound for ‖p‖ ≥ R0: pull back straight segment from minimizer (X₀, PhiPer X₀) to P!
    set P := H (‖p‖ - R0, b0 * argEuc p)
    have hu_nn : 0 ≤ ‖p‖ - R0 := sub_nonneg.mpr hp
    have hP_above : PhiPer P.1 ≤ P.2 := (hH_above (‖p‖ - R0) hu_nn (b0 * argEuc p)).1
    obtain ⟨X₀, hX₀⟩ := graphDistFun_attained_of_bdd hPP.continuous P
    let Γ : ℝ → ℝ × ℝ := fun t =>
      ((1 - t) * X₀ + t * P.1, (1 - t) * PhiPer X₀ + t * P.2)
    have hΓ_cd : ContDiff ℝ ∞ Γ := by dsimp [Γ]; fun_prop
    have hΓ_above : ∀ t ∈ Icc (0 : ℝ) 1, PhiPer (Γ t).1 ≤ (Γ t).2 :=
      segment_stays_above_graph hPP.continuous hP_above fun X => by
        rw [hX₀]; exact ciInf_le ⟨0, by rintro _ ⟨Y, rfl⟩; exact Real.sqrt_nonneg _⟩ X
    obtain ⟨η, hη_c1, hη_spec⟩ :=
      smooth_pullback_supergraph hH hH_det hH_below hH_bij hΓ_cd hΓ_above
    have hη0_u : (η 0).1 = 0 := by
      have ⟨hu0, hH0⟩ := hη_spec 0 ⟨le_rfl, zero_le_one⟩
      refine ((hH_above (η 0).1 hu0 (η 0).2).2.1).mp ?_
      rw [hH0]; simp [Γ]
    have hη1 : η 1 = (‖p‖ - R0, b0 * argEuc p) := by
      obtain ⟨_, _, huniq⟩ := hH_bij P hP_above
      have h1 := huniq.2 (η 1) (hη_spec 1 ⟨zero_le_one, le_rfl⟩).1
        (by simpa [Γ] using (hη_spec 1 ⟨zero_le_one, le_rfl⟩).2)
      have h2 := huniq.2 (‖p‖ - R0, b0 * argEuc p) hu_nn rfl
      exact h1.trans h2.symm
    let pol : ℝ × ℝ → Euc 2 := fun us =>
      mk2 ((R0 + us.1) * Real.cos (us.2 / b0)) ((R0 + us.1) * Real.sin (us.2 / b0))
    have hpol_cd : ContDiff ℝ ∞ pol := by
      have c1 : ContDiff ℝ ∞ (fun us : ℝ × ℝ => (R0 + us.1) * Real.cos (us.2 / b0)) := by fun_prop
      have c2 : ContDiff ℝ ∞ (fun us : ℝ × ℝ => (R0 + us.1) * Real.sin (us.2 / b0)) := by fun_prop
      exact contDiff_mk2 c1 c2
    set q₀ := pol (η 0)
    have hq₀_norm : ‖q₀‖ = R0 := by
      rw [← sq_eq_sq₀ (norm_nonneg _) hR0_pos.le, norm_sq_euc2]
      dsimp [q₀, pol]; rw [hη0_u, add_zero]
      have hsc := Real.sin_sq_add_cos_sq ((η 0).2 / b0)
      linear_combination R0 ^ 2 * hsc
    have hpol1 : pol (η 1) = p := by
      rw [hη1]; dsimp [pol]
      rw [show R0 + (‖p‖ - R0) = ‖p‖ by ring, mul_div_cancel_left₀ _ hb0_pos.ne']
      have ⟨ac, as⟩ := norm_cos_sin_argEuc p
      exact euc2_ext ac as
    let γ₂ : PWC1 q₀ p :=
      { segments := 1
        partition := ![0, 1]
        partition_zero := rfl
        partition_last := rfl
        partition_strictMono := fun i j hij => by fin_cases i <;> fin_cases j <;> simp at hij ⊢
        toFun := pol ∘ η
        source := rfl
        target := hpol1
        c1_on := fun i => by fin_cases i; exact (hpol_cd.of_le (WithTop.coe_le_coe.mpr le_top)).comp_contDiffOn hη_c1 }
    have hlen2 : m.len γ₂ = graphDistFun PhiPer P := by
      have hl : m.len γ₂ = ∫ t in (0 : ℝ)..1, m.speed γ₂.toFun (Icc 0 1) t :=
        Fin.sum_univ_one _
      have hHfd_per := fderiv_H_periodic hH hH_per
      have hsp : EqOn (m.speed γ₂.toFun (Icc 0 1))
          (fun _ => Real.sqrt ((P.1 - X₀) ^ 2 + (P.2 - PhiPer X₀) ^ 2)) (uIcc 0 1) := by
        rw [uIcc_of_le zero_le_one]; intro t ht
        set u := (η t).1; set s := (η t).2; set r := R0 + u; set θ := s / b0
        have hu : 0 ≤ u := (hη_spec t ht).1
        have hr_ge : R0 ≤ r := by dsimp [r]; linarith
        have hr_pos : 0 < r := lt_of_lt_of_le hR0_pos hr_ge
        have hqt_norm : ‖γ₂.toFun t‖ = r := by
          rw [← sq_eq_sq₀ (norm_nonneg _) hr_pos.le, norm_sq_euc2]
          change (r * Real.cos θ) ^ 2 + (r * Real.sin θ) ^ 2 = r ^ 2
          linear_combination r ^ 2 * Real.sin_sq_add_cos_sq θ
        have hdη := (hη_c1.differentiableOn one_ne_zero t ht).hasDerivWithinAt
        set w := derivWithin η (Icc 0 1) t
        have hdu : HasDerivWithinAt (fun τ => (η τ).1) w.1 (Icc 0 1) t :=
          (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivWithinAt t hdη
        have hds : HasDerivWithinAt (fun τ => (η τ).2) w.2 (Icc 0 1) t :=
          (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivWithinAt t hdη
        -- Compute derivWithin γ₂ = w.1 • (cos θ, sin θ) + (r * w.2 / b0) • (-sin θ, cos θ)
        have hdr : HasDerivWithinAt (fun τ => R0 + (η τ).1) w.1 (Icc 0 1) t := by
          simpa using hdu.const_add R0
        have hdθ : HasDerivWithinAt (fun τ => (η τ).2 / b0) (w.2 / b0) (Icc 0 1) t :=
          hds.div_const b0
        have hd0 : HasDerivWithinAt (fun τ => γ₂.toFun τ 0)
            (w.1 * Real.cos θ - r * (w.2 / b0) * Real.sin θ) (Icc 0 1) t :=
          (hdr.mul (HasDerivAt.comp_hasDerivWithinAt (h := fun τ => (η τ).2 / b0) t (Real.hasDerivAt_cos θ) hdθ)).congr_deriv (by dsimp [r, θ]; ring)
        have hd1 : HasDerivWithinAt (fun τ => γ₂.toFun τ 1)
            (w.1 * Real.sin θ + r * (w.2 / b0) * Real.cos θ) (Icc 0 1) t :=
          (hdr.mul (HasDerivAt.comp_hasDerivWithinAt (h := fun τ => (η τ).2 / b0) t (Real.hasDerivAt_sin θ) hdθ)).congr_deriv (by dsimp [r, θ]; ring)
        have hdwγ : derivWithin γ₂.toFun (Icc 0 1) t =
            mk2 (w.1 * Real.cos θ - r * (w.2 / b0) * Real.sin θ)
                (w.1 * Real.sin θ + r * (w.2 / b0) * Real.cos θ) := by
          have hγd := (γ₂.c1_on 0).differentiableOn one_ne_zero t ht |>.hasDerivWithinAt
          have huI := uniqueDiffOn_Icc zero_lt_one t ht
          have c0 : HasDerivWithinAt (fun τ => γ₂.toFun τ 0) ((derivWithin γ₂.toFun (Icc 0 1) t) 0) (Icc 0 1) t :=
            (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).hasFDerivAt.comp_hasDerivWithinAt t hγd
          have c1 : HasDerivWithinAt (fun τ => γ₂.toFun τ 1) ((derivWithin γ₂.toFun (Icc 0 1) t) 1) (Icc 0 1) t :=
            (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).hasFDerivAt.comp_hasDerivWithinAt t hγd
          have e0 := (c0.derivWithin huI).symm.trans (hd0.derivWithin huI)
          have e1 := (c1.derivWithin huI).symm.trans (hd1.derivWithin huI)
          exact euc2_ext e0 e1
        -- Also d(H ∘ η)(t) = dΓ(t) = (P.1 - X₀, P.2 - PhiPer X₀)!
        set Hu := fderiv ℝ H (u, s) (1, 0); set Hs := fderiv ℝ H (u, s) (0, 1)
        have hdHη : (w.1 * Hu.1 + w.2 * Hs.1, w.1 * Hu.2 + w.2 * Hs.2) =
            (P.1 - X₀, P.2 - PhiPer X₀) := by
          have hc1 := ((hH.differentiable (by simp) (u, s)).hasFDerivAt.comp_hasDerivWithinAt t hdη).congr
            (fun τ hτ => (hη_spec τ hτ).2.symm) (hη_spec t ht).2.symm
          have hc2 : HasDerivWithinAt Γ (P.1 - X₀, P.2 - PhiPer X₀) (Icc 0 1) t := by
            have a1 := (((hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_id t)).mul_const X₀).add
              ((hasDerivAt_id t).mul_const P.1)
            have a2 := (((hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_id t)).mul_const (PhiPer X₀)).add
              ((hasDerivAt_id t).mul_const P.2)
            exact (a1.prodMk a2).hasDerivWithinAt.congr_deriv (Prod.ext (by dsimp; ring) (by dsimp; ring))
          have huI := uniqueDiffOn_Icc zero_lt_one t ht
          have heq := (hc1.derivWithin huI).symm.trans (hc2.derivWithin huI)
          rw [show w = w.1 • (1, 0) + w.2 • (0, 1) by ext <;> simp,
            map_add, map_smul, map_smul] at heq
          exact (show (w.1 * Hu.1 + w.2 * Hs.1, w.1 * Hu.2 + w.2 * Hs.2) =
            w.1 • Hu + w.2 • Hs by ext <;> simp).trans heq
        have hGe : m.G (γ₂.toFun t) = outMat R0 b0 H (γ₂.toFun t) := by
          ext i j; exact hG_out _ (by rwa [hqt_norm]) i j
        have ⟨ac, as⟩ := norm_cos_sin_argEuc (γ₂.toFun t)
        have hk : ∃ k : ℤ, argEuc (γ₂.toFun t) = θ + k * (2 * Real.pi) :=
          eq_add_int_mul_two_pi_of_cos_sin
            (mul_left_cancel₀ hr_pos.ne' (by rw [hqt_norm] at ac; exact ac))
            (mul_left_cancel₀ hr_pos.ne' (by rw [hqt_norm] at as; exact as))
        unfold SmoothMetric2.speed
        rw [hGe, qForm_outMat R0 b0 H (γ₂.toFun t) _ _ hHfd_per hk]
        have hvr : eRad (γ₂.toFun t) 0 * (derivWithin γ₂.toFun (Icc 0 1) t) 0 +
            eRad (γ₂.toFun t) 1 * (derivWithin γ₂.toFun (Icc 0 1) t) 1 = w.1 := by
          rw [hdwγ]; simp only [eRad, hqt_norm, PiLp.smul_apply, smul_eq_mul, mk2_zero, mk2_one]
          change (r⁻¹ * (r * Real.cos θ)) * (w.1 * Real.cos θ - r * (w.2 / b0) * Real.sin θ) +
            (r⁻¹ * (r * Real.sin θ)) * (w.1 * Real.sin θ + r * (w.2 / b0) * Real.cos θ) = w.1
          rw [inv_mul_cancel_left₀ hr_pos.ne', inv_mul_cancel_left₀ hr_pos.ne']
          linear_combination w.1 * Real.sin_sq_add_cos_sq θ
        have hvs : (b0 / ‖γ₂.toFun t‖) *
            (eTan (γ₂.toFun t) 0 * (derivWithin γ₂.toFun (Icc 0 1) t) 0 +
              eTan (γ₂.toFun t) 1 * (derivWithin γ₂.toFun (Icc 0 1) t) 1) = w.2 := by
          rw [hdwγ]; simp only [eTan, hqt_norm, PiLp.smul_apply, smul_eq_mul, mk2_zero, mk2_one]
          change (b0 / r) * (r⁻¹ * -(r * Real.sin θ) * (w.1 * Real.cos θ - r * (w.2 / b0) * Real.sin θ) +
            r⁻¹ * (r * Real.cos θ) * (w.1 * Real.sin θ + r * (w.2 / b0) * Real.cos θ)) = w.2
          have hsc := Real.sin_sq_add_cos_sq θ
          have := hr_pos.ne'; have := hb0_pos.ne'
          field_simp; linear_combination r * w.2 * hsc
        have hus_eq : (‖γ₂.toFun t‖ - R0, b0 * θ) = (u, s) := by
          rw [hqt_norm]; dsimp [r, θ]; ext <;> dsimp
          · ring
          · exact mul_div_cancel₀ s hb0_pos.ne'
        have hdH1 : w.1 * (fderiv ℝ H (u, s) (1, 0)).1 + w.2 * (fderiv ℝ H (u, s) (0, 1)).1 = P.1 - X₀ := congr_arg Prod.fst hdHη
        have hdH2 : w.1 * (fderiv ℝ H (u, s) (1, 0)).2 + w.2 * (fderiv ℝ H (u, s) (0, 1)).2 = P.2 - PhiPer X₀ := congr_arg Prod.snd hdHη
        dsimp only; rw [hvr, hvs, hus_eq, hdH1, hdH2, ← sq, ← sq]
      rw [hl, intervalIntegral.integral_congr hsp]; simp only [intervalIntegral.integral_const, sub_zero, one_smul]; exact hX₀
    calc m.rdist 0 p ≤ m.rdist 0 q₀ + m.rdist q₀ p := m.rdist_triangle 0 q₀ p
      _ ≤ R0 + m.len γ₂ := by
          rw [hcap_eq q₀ hq₀_norm.le, hq₀_norm]
          exact add_le_add_right (m.rdist_le_len γ₂) R0
      _ = R0 + graphDistFun PhiPer P := by rw [hlen2]
  · -- Lower bound for ‖p‖ ≥ R0: split any curve γ at last time T with ‖γ T‖ ≤ R0!
    refine m.le_rdist fun γ => ?_
    let S : Set ℝ := {t ∈ Icc (0 : ℝ) 1 | ‖γ.toFun t‖ ≤ R0}
    have h0S : (0 : ℝ) ∈ S := ⟨⟨le_rfl, zero_le_one⟩, by rw [γ.source, norm_zero]; exact hR0_pos.le⟩
    have hSc : IsClosed S :=
      (γ.continuousOn.norm).preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic
    set T := sSup S
    have hTm : T ∈ S := hSc.csSup_mem ⟨0, h0S⟩ ⟨1, fun t ht => ht.1.2⟩
    have hge : ∀ t ∈ Icc T 1, R0 ≤ ‖γ.toFun t‖ := by
      intro t ht
      rcases eq_or_lt_of_le ht.1 with rfl | hlt
      · by_cases hT1 : T = 1
        · rwa [hT1, γ.target]
        · by_contra hltR
          have hlt1 : T < 1 := lt_of_le_of_ne hTm.1.2 hT1
          have hca : ContinuousWithinAt (fun s => ‖γ.toFun s‖) (Icc 0 1) T :=
            γ.continuousOn.norm T hTm.1
          obtain ⟨δ, hδ, hball⟩ := Metric.continuousWithinAt_iff.mp hca
            (R0 - ‖γ.toFun T‖) (sub_pos.mpr (lt_of_not_ge hltR))
          set s := min 1 (T + δ / 2)
          have hs_ge : T ≤ s := le_min hTm.1.2 (by linarith)
          have hsI : s ∈ Icc (0 : ℝ) 1 := ⟨hTm.1.1.trans hs_ge, min_le_left _ _⟩
          have hdist : dist s T < δ := by
            rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hs_ge)]
            linarith [min_le_right 1 (T + δ / 2)]
          have hslt := hball hsI hdist
          rw [Real.dist_eq] at hslt
          have hsS : s ∈ S := ⟨hsI, by linarith [(abs_lt.mp hslt).2]⟩
          have hTs : T < s := lt_min hlt1 (by linarith)
          exact not_le_of_gt hTs (le_csSup ⟨1, fun u hu => hu.1.2⟩ hsS)
      · by_contra hltR
        exact not_le_of_gt hlt (le_csSup ⟨1, fun u hu => hu.1.2⟩
          ⟨⟨hTm.1.1.trans hlt.le, ht.2⟩, (lt_of_not_ge hltR).le⟩)
    have hγT : ‖γ.toFun T‖ = R0 := le_antisymm hTm.2 (hge T ⟨le_rfl, hTm.1.2⟩)
    have hpre := radial_prefix_lower m hR0_pos hrad γ hTm.1.1 hTm.1.2
    rw [hγT, min_self] at hpre
    have hsuf := outer_suffix_lower m hR0_pos hPP_per hH hH_per hH_zero
      (fun q hq => hG_out q hq.le) (fun q hq => hG_out q hq.ge)
      γ hTm.1.1 hTm.1.2 hγT hge
    have hsplit : m.len γ =
        (∑ i : Fin γ.segments,
          ∫ t in (min T (γ.partition i.castSucc))..(min T (γ.partition i.succ)),
            m.speed γ.toFun (Icc (γ.partition i.castSucc) (γ.partition i.succ)) t) +
        (∑ i : Fin γ.segments,
          ∫ t in (max T (γ.partition i.castSucc))..(max T (γ.partition i.succ)),
            m.speed γ.toFun (Icc (γ.partition i.castSucc) (γ.partition i.succ)) t) := by
      unfold SmoothMetric2.len; rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      set a := γ.partition i.castSucc; set b := γ.partition i.succ
      have hab : a < b := γ.partition_strictMono Fin.castSucc_lt_succ
      by_cases hTa : T ≤ a
      · rw [min_eq_left hTa, min_eq_left (hTa.trans hab.le), max_eq_right hTa,
          max_eq_right (hTa.trans hab.le), intervalIntegral.integral_same, zero_add]
      · by_cases hbT : b ≤ T
        · rw [min_eq_right (le_of_not_ge hTa), min_eq_right hbT, max_eq_left (le_of_not_ge hTa),
            max_eq_left hbT, intervalIntegral.integral_same, add_zero]
        · have haT : a < T := lt_of_not_ge hTa
          have hTb : T < b := lt_of_not_ge hbT
          rw [min_eq_right haT.le, min_eq_left hTb.le, max_eq_left haT.le, max_eq_right hTb.le]
          have hsc := m.continuousOn_speed hab (γ.c1_on i)
          exact (intervalIntegral.integral_add_adjacent_intervals
            (ContinuousOn.intervalIntegrable (hsc.mono (by rw [uIcc_of_le haT.le]; exact Icc_subset_Icc_right hTb.le)))
            (ContinuousOn.intervalIntegrable (hsc.mono (by rw [uIcc_of_le hTb.le]; exact Icc_subset_Icc_left haT.le)))).symm
    linarith

/-! ### 1-chart `Surf m` bridge to `OMA.S_mo_264403` -/

private lemma surf_contMDiff_real_iff (m : SmoothMetric2) (f : Surf m → ℝ) :
    ContMDiff (modelEuc 2) modelReal ∞ f ↔ ContDiff ℝ ∞ (fun p : Euc 2 => f ⟨p⟩) := by
  change ContMDiff (modelWithCornersSelf ℝ (Euc 2)) (modelWithCornersSelf ℝ ℝ) ∞ f ↔ _
  constructor
  · intro hf
    have hc : ContMDiff (modelWithCornersSelf ℝ (Euc 2)) (modelEuc 2) ∞ (Surf.mk : Euc 2 → Surf m) := by
      rw [contMDiff_iff]
      refine ⟨(Surf.chartHomeo m).symm.continuous, fun x y => contDiffOn_id⟩
    exact contMDiff_iff_contDiff.mp (hf.comp hc)
  · intro hf
    have hc : ContMDiff (modelEuc 2) (modelWithCornersSelf ℝ (Euc 2)) ∞ (Surf.pt : Surf m → Euc 2) := by
      rw [contMDiff_iff]
      refine ⟨(Surf.chartHomeo m).continuous, fun x y => contDiffOn_id⟩
    exact (contMDiff_iff_contDiff.mpr hf).comp hc

private lemma surf_contMDiffAt_real (m : SmoothMetric2) {f : Surf m → ℝ} {p : Euc 2}
    (hf : ContDiffAt ℝ ∞ (fun q : Euc 2 => f ⟨q⟩) p) :
    ContMDiffAt (modelEuc 2) modelReal ∞ f ⟨p⟩ := by
  have hc : ContMDiff (modelEuc 2) (modelWithCornersSelf ℝ (Euc 2)) ∞ (Surf.pt : Surf m → Euc 2) := by
    rw [contMDiff_iff]; exact ⟨(Surf.chartHomeo m).continuous, fun _ _ => contDiffOn_id⟩
  exact hf.contMDiffAt.comp ⟨p⟩ hc.contMDiffAt

private lemma surf_smoothVF_iff (m : SmoothMetric2) (X : VectorField 2 (Surf m)) :
    IsSmoothVectorField 2 (Surf m) X ↔ ContDiff ℝ ∞ (fun p : Euc 2 => (X ⟨p⟩ : Euc 2)) := by
  unfold IsSmoothVectorField
  rw [contMDiff_iff]
  have hch_eq : ∀ a : Surf m, chartAt (Euc 2) a = (Surf.chartHomeo m).toOpenPartialHomeomorph :=
    fun _ => rfl
  constructor
  · rintro ⟨_, hch⟩
    have h := hch ⟨0⟩ ⟨⟨0⟩, 0⟩
    have hsub : (univ : Set (Euc 2)) ⊆ (extChartAt (modelEuc 2) (⟨0⟩ : Surf m)).target ∩
        (extChartAt (modelEuc 2) (⟨0⟩ : Surf m)).symm ⁻¹'
          ((fun x : Surf m => (⟨x, X x⟩ : TangentBundle (modelEuc 2) (Surf m))) ⁻¹'
            (extChartAt (modelEuc 2).tangent (⟨⟨0⟩, 0⟩ : TangentBundle (modelEuc 2) (Surf m))).source) :=
      fun p _ => ⟨by simp [extChartAt, hch_eq, modelEuc, Surf.chartHomeo],
        by simp [extChartAt, chartAt, FiberBundle.chartedSpace_chartAt, hch_eq, modelEuc, Surf.chartHomeo]⟩
    have hcd : ContDiffOn ℝ ∞ (fun p : Euc 2 => ((p, (X ⟨p⟩ : Euc 2)) : Euc 2 × Euc 2)) univ :=
      (h.mono hsub).congr fun p _ => by
        change _ = (chartAt (ModelProd (Euc 2) (Euc 2)) (⟨⟨0⟩, 0⟩ : TangentBundle (modelEuc 2) (Surf m))) ⟨⟨p⟩, X ⟨p⟩⟩
        rw [FiberBundle.chartedSpace_chartAt]
        simp [TangentBundle.trivializationAt_apply, hch_eq, modelEuc]
        rfl
    exact contDiff_snd.comp (contDiffOn_univ.mp hcd)
  · intro hX
    have hpair : ContDiff ℝ ∞ (fun p : Euc 2 => ((p, (X ⟨p⟩ : Euc 2)) : Euc 2 × Euc 2)) :=
      contDiff_id.prodMk hX
    refine ⟨continuous_iff_continuousAt.mpr fun x => ?_, fun x y => ?_⟩
    · let ch := chartAt (ModelProd (Euc 2) (Euc 2)) (⟨x, X x⟩ : TangentBundle (modelEuc 2) (Surf m))
      let sec : Surf m → TangentBundle (modelEuc 2) (Surf m) := fun z => ⟨z, X z⟩
      have hpre : sec ⁻¹' ch.source ∈ 𝓝 x := Eventually.of_forall fun z => by
        simp [ch, sec, chartAt, FiberBundle.chartedSpace_chartAt, hch_eq, Surf.chartHomeo]
      have hcomp : ContinuousAt (ch ∘ sec) x :=
        ((hpair.continuous.comp (Surf.chartHomeo m).continuous).continuousAt).congr
          (Eventually.of_forall fun z => by
            dsimp only [ch, sec, Function.comp_apply]
            rw [FiberBundle.chartedSpace_chartAt]
            simp [TangentBundle.trivializationAt_apply, hch_eq, modelEuc]
            rfl)
      exact (ch.continuousAt_iff_continuousAt_comp_left hpre).mpr hcomp
    · exact hpair.contDiffOn.congr fun p _ => by
        change (chartAt (ModelProd (Euc 2) (Euc 2)) y) ⟨⟨p⟩, X ⟨p⟩⟩ = _
        rw [FiberBundle.chartedSpace_chartAt]
        simp [TangentBundle.trivializationAt_apply, hch_eq, modelEuc]
        rfl

private lemma surf_dirDeriv_eq (m : SmoothMetric2) (X : VectorField 2 (Surf m))
    (f : Surf m → ℝ) (x : Surf m) :
    dirDeriv 2 (Surf m) X f x = dirEuc (fun p => X ⟨p⟩) (fun p => f ⟨p⟩) x.pt := by
  unfold dirDeriv dirEuc mfderiv
  by_cases hd : MDifferentiableAt (modelEuc 2) modelReal f x
  · simp only [hd, ↓reduceIte, modelEuc, modelReal,
      modelWithCornersSelf_coe, Set.range_id, fderivWithin_univ]
    rfl
  · simp only [hd, ↓reduceIte, zero_apply]
    have hnd : ¬ DifferentiableAt ℝ (fun p : Euc 2 => f ⟨p⟩) x.pt := fun h => hd (by
      have hc : ContMDiff (modelEuc 2) (modelWithCornersSelf ℝ (Euc 2)) ∞ (Surf.pt : Surf m → Euc 2) := by
        rw [contMDiff_iff]; exact ⟨(Surf.chartHomeo m).continuous, fun _ _ => contDiffOn_id⟩
      exact h.mdifferentiableAt.comp x (hc.contMDiffAt.mdifferentiableAt (by simp)))
    rw [fderiv_zero_of_not_differentiableAt hnd]; rfl

private noncomputable def surfMetric (m : SmoothMetric2) : RiemannianMetric 2 (Surf m) where
  inner x := m.bilin x.pt
  symm x u v := m.qForm_symm x.pt u v
  pos_def x u hu := m.pos x.pt u hu
  smooth_inner X Y hX hY := by
    rw [surf_contMDiff_real_iff]
    have hXe := (surf_smoothVF_iff m X).mp hX
    have hYe := (surf_smoothVF_iff m Y).mp hY
    have hs : ContDiff ℝ ∞ (fun p : Euc 2 => ∑ i : Fin 2, ∑ j : Fin 2, m.G p i j * (EuclideanSpace.proj i (show Euc 2 from X ⟨p⟩)) * (EuclideanSpace.proj j (show Euc 2 from Y ⟨p⟩))) :=
      ContDiff.sum fun i _ => ContDiff.sum fun j _ =>
        ((m.smooth i j).mul ((contDiff_coord i).comp hXe)).mul ((contDiff_coord j).comp hYe)
    exact hs

private noncomputable def surfLC (m : SmoothMetric2) :
    LeviCivitaConnection 2 (Surf m) (surfMetric m) where
  covDeriv X Y x := m.cov (fun p => X ⟨p⟩) (fun p => Y ⟨p⟩) x.pt
  smooth_covDeriv X Y hX hY := (surf_smoothVF_iff m _).mpr
    (m.cov_smooth ((surf_smoothVF_iff m X).mp hX) ((surf_smoothVF_iff m Y).mp hY))
  add_left X₁ X₂ Y _ _ _ := funext fun x =>
    congr_fun (m.cov_add_left (fun p => X₁ ⟨p⟩) (fun p => X₂ ⟨p⟩) (fun p => Y ⟨p⟩)) x.pt
  smul_left f X Y _ _ _ x := m.cov_smul_left (fun p => f ⟨p⟩) (fun p => X ⟨p⟩) (fun p => Y ⟨p⟩) x.pt
  add_right X Y₁ Y₂ _ hY₁ hY₂ := funext fun x =>
    congr_fun (m.cov_add_right (fun p => X ⟨p⟩)
      ((surf_smoothVF_iff m Y₁).mp hY₁) ((surf_smoothVF_iff m Y₂).mp hY₂)) x.pt
  leibniz f X Y hf _ hY x := by
    rw [surf_dirDeriv_eq]
    exact m.cov_leibniz (fun p => X ⟨p⟩) ((surf_contMDiff_real_iff m f).mp hf)
      ((surf_smoothVF_iff m Y).mp hY) x.pt
  metric_compat X Y Z _ hY hZ x := by
    rw [surf_dirDeriv_eq]
    exact m.metric_compat ((surf_smoothVF_iff m Y).mp hY) ((surf_smoothVF_iff m Z).mp hZ) x.pt
  torsion_free X Y hX hY := by
    have hXe := (surf_smoothVF_iff m X).mp hX
    have hYe := (surf_smoothVF_iff m Y).mp hY
    refine ⟨(surf_smoothVF_iff m _).mpr ((m.cov_smooth hXe hYe).sub (m.cov_smooth hYe hXe)),
      fun f hf x => ?_⟩
    simp only [surf_dirDeriv_eq]
    exact m.torsion_free hXe hYe ((surf_contMDiff_real_iff m f).mp hf) x.pt

private lemma surf_riemannianDist_eq (m : SmoothMetric2) (x y : Surf m) :
    dist x y = riemannianDist 2 (Surf m) (surfMetric m) x y := by
  have hmc_iff : ∀ (γ : ℝ → Surf m) (a b : ℝ),
      ContMDiffOn modelReal (modelEuc 2) 1 γ (Icc a b) ↔
        ContDiffOn ℝ 1 (fun t => (γ t).pt) (Icc a b) := by
    intro γ a b
    constructor
    · intro h
      have hc : ContMDiff (modelEuc 2) (modelWithCornersSelf ℝ (Euc 2)) 1
          (Surf.pt : Surf m → Euc 2) := by
        rw [contMDiff_iff]; exact ⟨(Surf.chartHomeo m).continuous, fun _ _ => contDiffOn_id⟩
      exact contMDiffOn_iff_contDiffOn.mp (hc.comp_contMDiffOn h)
    · intro h
      have hc : ContMDiff (modelWithCornersSelf ℝ (Euc 2)) (modelEuc 2) 1
          (Surf.mk : Euc 2 → Surf m) := by
        rw [contMDiff_iff]; exact ⟨(Surf.chartHomeo m).symm.continuous, fun _ _ => contDiffOn_id⟩
      exact hc.comp_contMDiffOn (contMDiffOn_iff_contDiffOn.mpr h)
  have hspeed_eq : ∀ (γ : ℝ → Surf m) (a b : ℝ) (hab : a < b),
      ContDiffOn ℝ 1 (fun t => (γ t).pt) (Icc a b) →
      ∀ t ∈ Icc a b,
        curveSpeed 2 (Surf m) (surfMetric m) γ (Icc a b) t =
          m.speed (fun s => (γ s).pt) (Icc a b) t := by
    intro γ a b hab hγ t ht
    unfold curveSpeed SmoothMetric2.speed
    have hmd : MDifferentiableWithinAt modelReal (modelEuc 2) γ (Icc a b) t :=
      (((hmc_iff γ a b).mpr hγ) t ht).mdifferentiableWithinAt one_ne_zero
    have hmf : (mfderivWithin modelReal (modelEuc 2) γ (Icc a b) t (1 : ℝ) : Euc 2) =
        derivWithin (fun s => (γ s).pt) (Icc a b) t := by
      unfold mfderivWithin
      simp only [hmd, ↓reduceIte, modelEuc, modelReal,
        modelWithCornersSelf_coe, Set.range_id, Set.inter_univ]
      rfl
    change Real.sqrt (qForm (m.G (γ t).pt) (mfderivWithin modelReal (modelEuc 2) γ (Icc a b) t (1 : ℝ)) _) = _
    rw [hmf]
  have hrange : range (m.len (x := x.pt) (y := y.pt)) =
      range (curveLength 2 (Surf m) (surfMetric m) (x := x) (y := y)) := by
    ext L; constructor
    · rintro ⟨γ, rfl⟩
      let γM : PiecewiseC1Curve 2 (Surf m) x y :=
        { segments := γ.segments
          partition := γ.partition
          partition_zero := γ.partition_zero
          partition_last := γ.partition_last
          partition_strictMono := γ.partition_strictMono
          toFun := fun t => ⟨γ.toFun t⟩
          source := by rw [γ.source]
          target := by rw [γ.target]
          c1_on := fun i => (hmc_iff _ _ _).mpr (γ.c1_on i) }
      refine ⟨γM, Finset.sum_congr rfl fun i _ => intervalIntegral.integral_congr fun t ht => ?_⟩
      have hab : γ.partition i.castSucc < γ.partition i.succ :=
        γ.partition_strictMono Fin.castSucc_lt_succ
      rw [uIcc_of_le hab.le] at ht
      exact hspeed_eq γM.toFun _ _ hab (γ.c1_on i) t ht
    · rintro ⟨γM, rfl⟩
      let γ : PWC1 x.pt y.pt :=
        { segments := γM.segments
          partition := γM.partition
          partition_zero := γM.partition_zero
          partition_last := γM.partition_last
          partition_strictMono := γM.partition_strictMono
          toFun := fun t => (γM.toFun t).pt
          source := by rw [γM.source]
          target := by rw [γM.target]
          c1_on := fun i => (hmc_iff _ _ _).mp (γM.c1_on i) }
      refine ⟨γ, Finset.sum_congr rfl fun i _ => intervalIntegral.integral_congr fun t ht => ?_⟩
      have hab : γM.partition i.castSucc < γM.partition i.succ :=
        γM.partition_strictMono Fin.castSucc_lt_succ
      rw [uIcc_of_le hab.le] at ht
      exact (hspeed_eq γM.toFun _ _ hab (γ.c1_on i) t ht).symm
  change m.rdist x.pt y.pt = sInf _
  unfold SmoothMetric2.rdist; rw [hrange]

/-- Complete disproof of `OMA.S_mo_264403.main`: there exists `k > 2` and a complete noncompact
smooth Riemannian surface `(M, g)` with `|K(x)| ≤ 1 / (1 + dist o x ^ k)` everywhere (and `K = 0`
outside a bounded geodesic ball) along which the Hessian of `dist o` achieves `-(n + 1)` on unit
level-set tangent vectors at a sequence of smooth points `p_n` with `dist o p_n → +∞`, refuting
`|Hess(r) - (1 / r) g_r| ≤ C / r ^ m` for every `m > 0`, `C`, and `R₀ > 0`. -/
private lemma exists_outer_flat_chart
    {m : SmoothMetric2} {R0 b0 LX : ℝ} {f0 zeta kappaS PhiPer : ℝ → ℝ} {H : ℝ × ℝ → ℝ × ℝ}
    (hR0 : 14 ≤ R0) (hb0 : 5 ≤ b0)
    (hf0_cyl : ∀ r ≥ R0 - 4, f0 r = b0) (hzeta_lin : ∀ r ≥ R0 - 1, zeta r = r - R0)
    (hPP_per : ∀ X, PhiPer (X + 2 * LX) = PhiPer X)
    (hH : ContDiff ℝ ∞ H)
    (hH_per_diff : ∀ u s, H (u, s + 2 * (Real.pi * b0)) = ((H (u, s)).1 + 2 * LX, (H (u, s)).2))
    (hH_collar : ∀ u ∈ Ioo (-1 / 2 : ℝ) (1 / 2 : ℝ), ∀ s,
      (fderiv ℝ H (u, s) (1, 0)).1 ^ 2 + (fderiv ℝ H (u, s) (1, 0)).2 ^ 2 = 1 ∧
      (fderiv ℝ H (u, s) (1, 0)).1 * (fderiv ℝ H (u, s) (0, 1)).1 +
        (fderiv ℝ H (u, s) (1, 0)).2 * (fderiv ℝ H (u, s) (0, 1)).2 = 0 ∧
      (fderiv ℝ H (u, s) (0, 1)).1 ^ 2 + (fderiv ℝ H (u, s) (0, 1)).2 ^ 2 =
        (1 - u * kappaS s) ^ 2)
    (hH_jac : ∀ u > (-1 / 2 : ℝ), ∀ s,
      let Hu := fderiv ℝ H (u, s) (1, 0); let Hs := fderiv ℝ H (u, s) (0, 1)
      1 / 2 ≤ Hs.1 * Hu.2 - Hu.1 * Hs.2 ∧
      ∀ du ds : ℝ,
        (1 / 4 : ℝ) * (du ^ 2 + ds ^ 2) ≤ (du * Hu.1 + ds * Hs.1) ^ 2 + (du * Hu.2 + ds * Hs.2) ^ 2 ∧
        (du * Hu.1 + ds * Hs.1) ^ 2 + (du * Hu.2 + ds * Hs.2) ^ 2 ≤ 4 * (du ^ 2 + ds ^ 2))
    (hrdist_out : ∀ p : Euc 2, R0 ≤ ‖p‖ → m.rdist 0 p = R0 + graphDistFun PhiPer (H (‖p‖ - R0, b0 * argEuc p)))
    (hG_cap : ∀ q : Euc 2, ‖q‖ ≤ R0 → ∀ i j, m.G q i j = capMat (fun r θ => f0 r - b0 * kappaS (b0 * θ) * zeta r) q i j)
    (hG_out : ∀ q : Euc 2, R0 ≤ ‖q‖ → ∀ i j, m.G q i j = outMat R0 b0 H q i j)
    (u₀ s₀ : ℝ) (hu₀ : -1 / 4 < u₀) :
    ∃ Φ : ℝ × ℝ → Euc 2,
      Φ (H (u₀, s₀)) = mk2 ((R0 + u₀) * Real.cos (s₀ / b0)) ((R0 + u₀) * Real.sin (s₀ / b0)) ∧
      (∀ᶠ P in 𝓝 (H (u₀, s₀)), ContDiffAt ℝ ∞ Φ P) ∧
      (∀ᶠ P in 𝓝 (H (u₀, s₀)),
        qForm (m.G (Φ P)) (fderiv ℝ Φ P (1, 0)) (fderiv ℝ Φ P (1, 0)) = 1 ∧
        qForm (m.G (Φ P)) (fderiv ℝ Φ P (1, 0)) (fderiv ℝ Φ P (0, 1)) = 0 ∧
        qForm (m.G (Φ P)) (fderiv ℝ Φ P (0, 1)) (fderiv ℝ Φ P (0, 1)) = 1) ∧
      (0 < u₀ → ∀ᶠ P in 𝓝 (H (u₀, s₀)), m.rdist 0 (Φ P) = R0 + graphDistFun PhiPer P) := by
  set P₀ := H (u₀, s₀)
  set p₀ := mk2 ((R0 + u₀) * Real.cos (s₀ / b0)) ((R0 + u₀) * Real.sin (s₀ / b0))
  have hb0_pos : 0 < b0 := by linarith
  have hHfd_per : ∀ u s, fderiv ℝ H (u, s + 2 * (Real.pi * b0)) = fderiv ℝ H (u, s) :=
    fderiv_H_periodic hH hH_per_diff
  let fCap : ℝ → ℝ → ℝ := fun r θ => f0 r - b0 * kappaS (b0 * θ) * zeta r
  have hr₀ : 0 < R0 + u₀ := by linarith
  have hb0_pos : 0 < b0 := by linarith
  -- Local inverse of H at (u₀, s₀), composed with polar map (u, s) ↦ ((R0+u) cos(s/b0), (R0+u) sin(s/b0))!
  let pol : ℝ × ℝ → Euc 2 := fun us =>
    mk2 ((R0 + us.1) * Real.cos (us.2 / b0)) ((R0 + us.1) * Real.sin (us.2 / b0))
  have hpol : ContDiff ℝ ∞ pol :=
    contDiff_mk2 (by fun_prop) (by fun_prop)
  have hdet_fn : ∀ us : ℝ × ℝ, -1 / 2 < us.1 →
      1 / 2 ≤ (fderiv ℝ H us (0, 1)).1 * (fderiv ℝ H us (1, 0)).2 -
        (fderiv ℝ H us (1, 0)).1 * (fderiv ℝ H us (0, 1)).2 :=
    fun us hus => by linarith [(hH_jac us.1 hus us.2).1]
  let mkEquiv : (us : ℝ × ℝ) → (-1 / 2 < us.1) → ((ℝ × ℝ) ≃L[ℝ] (ℝ × ℝ)) := fun us hus =>
    let Hu := fderiv ℝ H us (1, 0); let Hs := fderiv ℝ H us (0, 1)
    let det := Hs.1 * Hu.2 - Hu.1 * Hs.2
    have hne : det ≠ 0 := by linarith [hdet_fn us hus]
    { toLinearEquiv :=
        { toFun := fun w => (w.1 * Hu.1 + w.2 * Hs.1, w.1 * Hu.2 + w.2 * Hs.2)
          map_add' := fun a b => Prod.ext (by dsimp; ring) (by dsimp; ring)
          map_smul' := fun c a => Prod.ext (by dsimp; ring) (by dsimp; ring)
          invFun := fun z => ((Hs.1 * z.2 - Hs.2 * z.1) / det, (Hu.2 * z.1 - Hu.1 * z.2) / det)
          left_inv := fun w => Prod.ext (by dsimp only; field_simp; dsimp [det]; ring)
            (by dsimp only; field_simp; dsimp [det]; ring)
          right_inv := fun z => Prod.ext (by dsimp only; field_simp; dsimp [det]; ring)
            (by dsimp only; field_simp; dsimp [det]; ring) }
      continuous_toFun := by fun_prop
      continuous_invFun := by fun_prop }
  have hfd_at : ∀ us (hus : -1 / 2 < us.1),
      HasFDerivAt H (mkEquiv us hus).toContinuousLinearMap us := fun us hus =>
    ((hH.differentiable (by simp) us).hasFDerivAt).congr_fderiv
      (ContinuousLinearMap.ext fun ⟨a, b⟩ => by
        rw [show ((a, b) : ℝ × ℝ) = a • (1, 0) + b • (0, 1) by ext <;> simp,
          map_add, map_smul, map_smul]; ext <;> simp [mkEquiv])
  have hu₀' : -1 / 2 < u₀ := by linarith
  have hne0 : (∞ : WithTop ℕ∞) ≠ 0 := by simp
  have hfd0 := hfd_at (u₀, s₀) hu₀'
  have hstr0 := hH.contDiffAt.hasStrictFDerivAt' hfd0 hne0
  let e := hstr0.toOpenPartialHomeomorph H
  let Hinv := hH.contDiffAt.localInverse hfd0 hne0
  have hHinv_eq : Hinv = e.symm := hstr0.localInverse_def
  have hP0_tgt : P₀ ∈ e.target := hstr0.image_mem_toOpenPartialHomeomorph_target
  have hHinv_P0 : Hinv P₀ = (u₀, s₀) := by
    rw [hHinv_eq]; exact e.left_inv hstr0.mem_toOpenPartialHomeomorph_source
  have hHinv_cd0 : ContDiffAt ℝ ∞ Hinv P₀ := hH.contDiffAt.to_localInverse hfd0 hne0
  let Φ : ℝ × ℝ → Euc 2 := pol ∘ Hinv
  have hopen_u : ∀ᶠ P in 𝓝 P₀, P ∈ e.target ∧ -1 / 4 < (Hinv P).1 := by
    have hc := (continuous_fst.continuousAt.comp hHinv_cd0.continuousAt).eventually
      (isOpen_Ioi.mem_nhds (show (Hinv P₀).1 > -1 / 4 by rw [hHinv_P0]; exact hu₀))
    exact Filter.inter_mem (e.open_target.mem_nhds hP0_tgt) hc
  have hHinv_props : ∀ᶠ P in 𝓝 P₀, ContDiffAt ℝ ∞ Hinv P ∧
      fderiv ℝ H (Hinv P) (fderiv ℝ Hinv P (1, 0)) = (1, 0) ∧
      fderiv ℝ H (Hinv P) (fderiv ℝ Hinv P (0, 1)) = (0, 1) := by
    filter_upwards [hopen_u] with P ⟨hPt, hPu⟩
    have hPu' : -1 / 2 < (Hinv P).1 := by linarith
    have hfdP := hfd_at (Hinv P) hPu'
    have hstrP := hH.contDiffAt.hasStrictFDerivAt' hfdP hne0
    have hHP : H (Hinv P) = P := by rw [hHinv_eq]; exact e.right_inv hPt
    let ez := hstrP.toOpenPartialHomeomorph H
    have hPt_z : P ∈ ez.target := by
      rw [← hHP]; exact hstrP.image_mem_toOpenPartialHomeomorph_target
    have heq_loc : hH.contDiffAt.localInverse hfdP hne0 =ᶠ[𝓝 P] Hinv := by
      have hez_P : ez.symm P = Hinv P := by
        have hli : ez.symm (H (Hinv P)) = Hinv P := ez.left_inv hstrP.mem_toOpenPartialHomeomorph_source
        rwa [hHP] at hli
      have hsrc : ∀ᶠ Q in 𝓝 P, ez.symm Q ∈ e.source :=
        (ez.continuousAt_symm hPt_z).eventually
          (by rw [hez_P, hHinv_eq]; exact e.open_source.mem_nhds (e.map_target hPt))
      filter_upwards [e.open_target.mem_nhds hPt, ez.open_target.mem_nhds hPt_z, hsrc]
        with Q hQt hQzt hQs
      change ez.symm Q = e.symm Q
      have hli := e.left_inv hQs; have hri : e (ez.symm Q) = Q := ez.right_inv hQzt; rw [hri] at hli; exact hli.symm
    have hcdP0 : ContDiffAt ℝ ∞ (hH.contDiffAt.localInverse hfdP hne0) (H (Hinv P)) :=
      hH.contDiffAt.to_localInverse hfdP hne0
    have hcdP : ContDiffAt ℝ ∞ Hinv P := (hHP ▸ hcdP0).congr_of_eventuallyEq heq_loc.symm
    have hcomp_id : (H ∘ Hinv) =ᶠ[𝓝 P] id := by
      filter_upwards [e.open_target.mem_nhds hPt] with Q hQt
      change H (Hinv Q) = Q; rw [hHinv_eq]; exact e.right_inv hQt
    have hchain : (fderiv ℝ H (Hinv P)).comp (fderiv ℝ Hinv P) =
        ContinuousLinearMap.id ℝ (ℝ × ℝ) := by
      have h1 := ((hH.differentiable (by simp) (Hinv P)).hasFDerivAt.comp P
        (hcdP.differentiableAt (by simp)).hasFDerivAt).fderiv
      rw [← h1, hcomp_id.fderiv_eq, fderiv_id]
    exact ⟨hcdP, by simpa using congr_arg (fun L => L (1, 0)) hchain,
      by simpa using congr_arg (fun L => L (0, 1)) hchain⟩
  -- Note m.G q = outMat R0 b0 H q for ALL q with ‖q‖ > R0 - 1/2!
  have hG_out_ext : ∀ q : Euc 2, R0 - 1 / 2 < ‖q‖ → m.G q = outMat R0 b0 H q := by
    intro q hq; ext i j
    by_cases hle : ‖q‖ ≤ R0
    · rw [hG_cap q hle]
      have hq0 : q ≠ 0 := norm_pos_iff.mp (by linarith)
      obtain ⟨c1, c2, c3⟩ := hH_collar (‖q‖ - R0) ⟨by linarith, by linarith⟩ (b0 * argEuc q)
      have hfc : fCap ‖q‖ (argEuc q) = b0 * (1 - (‖q‖ - R0) * kappaS (b0 * argEuc q)) := by
        dsimp [fCap]; rw [hf0_cyl ‖q‖ (by linarith), hzeta_lin ‖q‖ (by linarith)]; ring
      have hnq : ‖q‖ ≠ 0 := by linarith
      have hnb : b0 ≠ 0 := hb0_pos.ne'
      set Hu := fderiv ℝ H (‖q‖ - R0, b0 * argEuc q) (1, 0)
      set Hs := fderiv ℝ H (‖q‖ - R0, b0 * argEuc q) (0, 1)
      change capMat fCap q i j = outMat R0 b0 H q i j
      have hc1' : Hu.1 ^ 2 + Hu.2 ^ 2 = 1 := c1
      have hc2' : Hu.1 * Hs.1 + Hu.2 * Hs.2 = 0 := c2
      have hc3' : Hs.1 ^ 2 + Hs.2 ^ 2 = (1 - (‖q‖ - R0) * kappaS (b0 * argEuc q)) ^ 2 := c3
      simp only [capMat, outMat, hq0, ↓reduceIte, hfc]
      have hdiv : (b0 * (1 - (‖q‖ - R0) * kappaS (b0 * argEuc q)) / ‖q‖) ^ 2 =
          (b0 / ‖q‖) ^ 2 * (1 - (‖q‖ - R0) * kappaS (b0 * argEuc q)) ^ 2 := by ring
      rw [hdiv]
      linear_combination -(eRad q i * eRad q j) * hc1' -
        ((b0 / ‖q‖) * (eRad q i * eTan q j + eTan q i * eRad q j)) * hc2' -
        ((b0 / ‖q‖) ^ 2 * (eTan q i * eTan q j)) * hc3'
    · exact hG_out q (lt_of_not_ge hle).le i j
  refine ⟨Φ, by change pol (Hinv P₀) = _; rw [hHinv_P0], ?_, ?_, ?_⟩
  · filter_upwards [hHinv_props] with P ⟨hcd, _, _⟩
    exact hpol.contDiffAt.comp P hcd
  · filter_upwards [hopen_u, hHinv_props] with P ⟨_, hPu⟩ ⟨hcd, he1, he2⟩
    set u := (Hinv P).1; set s := (Hinv P).2; set r := R0 + u; set θ := s / b0
    have hrp : 0 < r := by dsimp [r]; linarith
    have hnorm : ‖Φ P‖ = r := by
      rw [← sq_eq_sq₀ (norm_nonneg _) hrp.le, norm_sq_euc2]
      change (r * Real.cos θ) ^ 2 + (r * Real.sin θ) ^ 2 = r ^ 2
      linear_combination r ^ 2 * Real.sin_sq_add_cos_sq θ
    have hGe : m.G (Φ P) = outMat R0 b0 H (Φ P) := hG_out_ext _ (by rw [hnorm]; dsimp [r]; linarith)
    have ⟨ac, as⟩ := norm_cos_sin_argEuc (Φ P)
    have hk : ∃ k : ℤ, argEuc (Φ P) = θ + k * (2 * Real.pi) :=
      eq_add_int_mul_two_pi_of_cos_sin
        (mul_left_cancel₀ hrp.ne' (by rw [hnorm] at ac; exact ac))
        (mul_left_cancel₀ hrp.ne' (by rw [hnorm] at as; exact as))
    have hpull : ∀ a b : ℝ × ℝ,
        qForm (m.G (Φ P)) (fderiv ℝ Φ P a) (fderiv ℝ Φ P b) =
          (fderiv ℝ H (u, s) (fderiv ℝ Hinv P a)).1 * (fderiv ℝ H (u, s) (fderiv ℝ Hinv P b)).1 +
          (fderiv ℝ H (u, s) (fderiv ℝ Hinv P a)).2 * (fderiv ℝ H (u, s) (fderiv ℝ Hinv P b)).2 := by
      intro a b
      have hdpol : ∀ w : ℝ × ℝ, fderiv ℝ pol (u, s) w =
          mk2 (w.1 * Real.cos θ - r * (w.2 / b0) * Real.sin θ)
              (w.1 * Real.sin θ + r * (w.2 / b0) * Real.cos θ) := fun w => by
        have d1 := ((hasFDerivAt_const R0 (u, s)).add hasFDerivAt_fst).mul
          ((Real.hasDerivAt_cos θ).comp_hasFDerivAt (u, s) ((hasFDerivAt_snd (𝕜 := ℝ) (E := ℝ) (F := ℝ)).mul_const b0⁻¹))
        have d2 := ((hasFDerivAt_const R0 (u, s)).add hasFDerivAt_fst).mul
          ((Real.hasDerivAt_sin θ).comp_hasFDerivAt (u, s) ((hasFDerivAt_snd (𝕜 := ℝ) (E := ℝ) (F := ℝ)).mul_const b0⁻¹))
        have e0 := congr_arg (fun L => L w) ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).hasFDerivAt.comp
          (u, s) (hpol.differentiable (by simp) (u, s)).hasFDerivAt |>.fderiv.symm.trans d1.fderiv)
        have e1 := congr_arg (fun L => L w) ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).hasFDerivAt.comp
          (u, s) (hpol.differentiable (by simp) (u, s)).hasFDerivAt |>.fderiv.symm.trans d2.fderiv)
        refine euc2_ext ?_ ?_
        · refine e0.trans ?_
          simp only [add_apply, smul_apply, smul_eq_mul, Pi.add_apply, Function.comp_apply,
            zero_apply,
            ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', mk2_zero]
          dsimp only [r, θ]; rw [div_eq_mul_inv, div_eq_mul_inv]; ring
        · refine e1.trans ?_
          simp only [add_apply, smul_apply, smul_eq_mul, Pi.add_apply, Function.comp_apply,
            zero_apply, ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', mk2_one]
          dsimp only [r, θ]; rw [div_eq_mul_inv, div_eq_mul_inv]; ring
      have hcomp : ∀ c : ℝ × ℝ, fderiv ℝ Φ P c = fderiv ℝ pol (u, s) (fderiv ℝ Hinv P c) := fun c => by
        change fderiv ℝ (pol ∘ Hinv) P c = _
        rw [fderiv_comp P ((hpol.differentiable (by simp)) (u, s))
          (hcd.differentiableAt (by simp))]; rfl
      have hproj : ∀ c : ℝ × ℝ,
          let w := fderiv ℝ Hinv P c
          eRad (Φ P) 0 * (fderiv ℝ Φ P c) 0 + eRad (Φ P) 1 * (fderiv ℝ Φ P c) 1 = w.1 ∧
          (b0 / ‖Φ P‖) * (eTan (Φ P) 0 * (fderiv ℝ Φ P c) 0 +
            eTan (Φ P) 1 * (fderiv ℝ Φ P c) 1) = w.2 := fun c => by
        set w := fderiv ℝ Hinv P c
        rw [hcomp c, hdpol w]
        simp only [eRad, eTan, hnorm, PiLp.smul_apply, smul_eq_mul, mk2_zero, mk2_one]
        have hsc := Real.sin_sq_add_cos_sq θ
        have := hrp.ne'; have := hb0_pos.ne'
        refine ⟨?_, ?_⟩
        · change r⁻¹ * (r * Real.cos θ) * (w.1 * Real.cos θ - r * (w.2 / b0) * Real.sin θ) +
            r⁻¹ * (r * Real.sin θ) * (w.1 * Real.sin θ + r * (w.2 / b0) * Real.cos θ) = w.1
          rw [inv_mul_cancel_left₀ hrp.ne', inv_mul_cancel_left₀ hrp.ne']
          linear_combination w.1 * hsc
        · change (b0 / r) * (r⁻¹ * -(r * Real.sin θ) * _ + r⁻¹ * (r * Real.cos θ) * _) = w.2
          field_simp; linear_combination r * w.2 * hsc
      have hlin : ∀ w : ℝ × ℝ, fderiv ℝ H (u, s) w =
          (w.1 * (fderiv ℝ H (u, s) (1, 0)).1 + w.2 * (fderiv ℝ H (u, s) (0, 1)).1,
           w.1 * (fderiv ℝ H (u, s) (1, 0)).2 + w.2 * (fderiv ℝ H (u, s) (0, 1)).2) := fun w => by
        conv_lhs => rw [show w = w.1 • (1, 0) + w.2 • (0, 1) by ext <;> simp]
        rw [map_add, map_smul, map_smul]; ext <;> simp
      have hus_eq : (‖Φ P‖ - R0, b0 * θ) = (u, s) := by
        rw [hnorm]; dsimp [r, θ]; ext <;> dsimp
        · ring
        · exact mul_div_cancel₀ s hb0_pos.ne'
      rw [hGe, qForm_outMat R0 b0 H (Φ P) _ _ hHfd_per hk]
      dsimp only
      rw [(hproj a).1, (hproj a).2, (hproj b).1, (hproj b).2, hus_eq,
        hlin (fderiv ℝ Hinv P a), hlin (fderiv ℝ Hinv P b)]
    refine ⟨?_, ?_, ?_⟩
    · rw [hpull, he1]; norm_num
    · rw [hpull, he1, he2]; norm_num
    · rw [hpull, he2]; norm_num
  · intro hu_pos
    have hup_ev : ∀ᶠ P in 𝓝 P₀, 0 < (Hinv P).1 :=
      (continuous_fst.continuousAt.comp hHinv_cd0.continuousAt).eventually
        (isOpen_Ioi.mem_nhds (show (Hinv P₀).1 > 0 by rw [hHinv_P0]; exact hu_pos))
    filter_upwards [e.open_target.mem_nhds hP0_tgt, hup_ev] with P hPt hPu
    set u := (Hinv P).1; set s := (Hinv P).2; set r := R0 + u; set θ := s / b0
    have hrp : 0 < r := by dsimp [r]; linarith
    have hnorm : ‖Φ P‖ = r := by
      rw [← sq_eq_sq₀ (norm_nonneg _) hrp.le, norm_sq_euc2]
      change (r * Real.cos θ) ^ 2 + (r * Real.sin θ) ^ 2 = r ^ 2
      linear_combination r ^ 2 * Real.sin_sq_add_cos_sq θ
    rw [hrdist_out (Φ P) (by rw [hnorm]; dsimp [r]; linarith), hnorm]
    have ⟨ac, as⟩ := norm_cos_sin_argEuc (Φ P)
    obtain ⟨k, hk⟩ := eq_add_int_mul_two_pi_of_cos_sin
      (mul_left_cancel₀ hrp.ne' (by change r * Real.cos (argEuc (Φ P)) = (Φ P) 0; rwa [← hnorm]))
      (mul_left_cancel₀ hrp.ne' (by change r * Real.sin (argEuc (Φ P)) = (Φ P) 1; rwa [← hnorm]))
    have hH_int : ∀ (j : ℤ) u' s',
        H (u', s' + j * (2 * (Real.pi * b0))) = ((H (u', s')).1 + j * (2 * LX), (H (u', s')).2) := by
      intro j u' s'
      have h2 := (Function.Periodic.int_mul (f := fun t => (H (u', t)).2) (fun t => by change (H (u', t + 2 * (Real.pi * b0))).2 = (H (u', t)).2; rw [hH_per_diff]) j) s'
      have hpb : Real.pi * b0 ≠ 0 := mul_ne_zero Real.pi_ne_zero hb0_pos.ne'
      have hper1 : Function.Periodic (fun t => (H (u', t)).1 - (LX / (Real.pi * b0)) * t) (2 * (Real.pi * b0)) := fun t => by
        dsimp only; rw [congr_arg Prod.fst (hH_per_diff u' t)]; field_simp; ring
      have hk1 := (hper1.int_mul j) s'
      have hlin : (LX / (Real.pi * b0)) * (s' + (j : ℝ) * (2 * (Real.pi * b0))) - (LX / (Real.pi * b0)) * s' = (j : ℝ) * (2 * LX) := by field_simp; ring
      exact Prod.ext (by linarith) h2
    have hus : b0 * θ = s := mul_div_cancel₀ s hb0_pos.ne'
    have hHP : H (u, s) = P := by change H (Hinv P) = P; rw [hHinv_eq]; exact e.right_inv hPt
    rw [show r - R0 = u by dsimp [r]; ring, hk,
      show b0 * (θ + k * (2 * Real.pi)) = s + k * (2 * (Real.pi * b0)) by rw [← hus]; ring,
      hH_int k, hHP]
    unfold graphDistFun
    rw [graphDistFun_periodic hPP_per P k]

theorem disproof_impl : ¬ (type_of% @OMA.S_mo_264403.main) := by
  intro hmain
  -- Step 1: Assemble the cap profile and outer periodic focusing half-cylinder!
  obtain ⟨kExp, R0, b0, N0, δ_cap, f0, zeta,
    hkExp, hR0, hb0, hN0, hδ_pos, hδ_le, hf0, hzeta,
    hf0_sph, _, hf0_cyl, hzeta_zero, hzeta_lin, hfCap_spec⟩ := exists_cap_profile
  set L : ℝ := Real.pi * b0
  have hL : 15 ≤ L := by dsimp [L]; nlinarith [Real.pi_gt_three]
  obtain ⟨S, hS1, hSC2⟩ := stdStep_C2_bound
  obtain ⟨eps, LX, PhiPer, arcS, invX, kappaS, H,
    heps, _, hPP, hPP_per, hPP_np, hPP_eq, hPP_bd,
    _, _, hleft, _, _, hkappaS, hkappaS_per, hkappaS_bd,
    hH, hH_per, hH_zero, hH_gt1, hH_collar, hH_jac, hH_above, hH_below, hH_bij⟩ :=
    exists_outer_diffeo L δ_cap hL hδ_pos hδ_le
      stdStep contDiff_stdStep (fun _ ht => stdStep_of_nonpos ht) (fun _ ht => stdStep_of_one_le ht)
      stdStep_mem_Icc ⟨S, hS1, fun t => (hSC2 t).1⟩
      dipSum contDiff_dipSum dipSum_nonneg (fun _ h => dipSum_eq_zero_outside h) dipSum_bound_C2
  have hκ_ang : ∀ θ, |kappaS (b0 * θ)| ≤ δ_cap := fun θ => hkappaS_bd (b0 * θ)
  obtain ⟨hfCap_pos, hfCap_curv⟩ := hfCap_spec (fun θ => kappaS (b0 * θ)) hκ_ang
  let fCap : ℝ → ℝ → ℝ := fun r θ => f0 r - b0 * kappaS (b0 * θ) * zeta r
  have hH_per_diff : ∀ u s, H (u, s + 2 * (Real.pi * b0)) =
      ((H (u, s)).1 + (H (0, 2 * (Real.pi * b0))).1 - (H (0, 0)).1, (H (u, s)).2) := by
    intro u s; change H (u, s + 2 * L) = _
    have h0 := congr_arg Prod.fst (hH_per 0 0); simp only [zero_add] at h0
    rw [hH_per]; ext <;> dsimp; linarith
  let m : SmoothMetric2 := buildCounterMetric R0 b0 N0 f0 zeta kappaS H hR0 hb0 hN0
    hf0 hzeta hkappaS hf0_sph hf0_cyl hzeta_zero hzeta_lin hkappaS_per hfCap_pos
    hH hH_per_diff hH_collar (fun u hu s du ds => by
      exact ((hH_jac u hu s).2 du ds).1)
  have hG_cap : ∀ q : Euc 2, ‖q‖ ≤ R0 → ∀ i j, m.G q i j = capMat fCap q i j :=
    fun q hq i j => if_pos hq
  have hG_out : ∀ q : Euc 2, R0 ≤ ‖q‖ → ∀ i j, m.G q i j = outMat R0 b0 H q i j := by
    intro q hq i j
    rcases eq_or_lt_of_le hq with he | hgt
    · change (if ‖q‖ ≤ R0 then capMat fCap q i j else outMat R0 b0 H q i j) = _
      rw [if_pos he.symm.le]
      have hq0 : q ≠ 0 := norm_pos_iff.mp (by linarith)
      obtain ⟨c1, c2, c3⟩ := hH_collar 0 (by norm_num) (b0 * argEuc q)
      have hfc : fCap R0 (argEuc q) = b0 := by
        dsimp [fCap]; rw [hf0_cyl R0 (by linarith), hzeta_lin R0 (by linarith)]; ring
      simp only [capMat, outMat, hq0, ↓reduceIte, ← he, sub_self, c1, c2, c3, hfc,
        zero_mul, sub_zero, one_pow]
      ring
    · exact if_neg hgt.not_ge
  -- Step 2: Exact distance from 0, coercivity, completeness, and noncompactness!
  obtain ⟨hrdist_cap, hrdist_out⟩ := counter_rdist_zero m hR0 hb0 hPP hPP_per hPP_bd
    hH hH_per hH_zero (fun u hu s => (hH_jac u hu s).1) hH_above hH_below hH_bij hG_cap hG_out
  have hcoerc : ∀ B : ℝ, ∃ K : ℝ, ∀ p : Euc 2, K ≤ ‖p‖ → B ≤ m.rdist 0 p := by
    intro B
    refine ⟨max R0 (R0 + 2 * (|B| + 2)), fun p hp => ?_⟩
    have hpR : R0 ≤ ‖p‖ := (le_max_left _ _).trans hp
    have hpB : R0 + 2 * (|B| + 2) ≤ ‖p‖ := (le_max_right _ _).trans hp
    rw [hrdist_out p hpR]
    set P := H (‖p‖ - R0, b0 * argEuc p)
    have hlo : (1 / 2) * (‖p‖ - R0) ≤ P.2 - PhiPer P.1 :=
      (hH_above (‖p‖ - R0) (sub_nonneg.mpr hpR) (b0 * argEuc p)).2.2
    have hgd : (1 / 2) * (‖p‖ - R0) - 1 ≤ graphDistFun PhiPer P := by
      refine le_ciInf fun X => ?_
      have hd1 := (hPP_bd P.1).1; have hd2 := (hPP_bd X).1
      have hdy : (1 / 2) * (‖p‖ - R0) - 1 ≤ P.2 - PhiPer X := by
        linarith [(abs_le.mp hd1).1, (abs_le.mp hd1).2, (abs_le.mp hd2).1, (abs_le.mp hd2).2]
      exact hdy.trans ((le_abs_self _).trans (by
        rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt (by linarith [sq_nonneg (P.1 - X)])))
    linarith [le_abs_self B]
  obtain ⟨hComp, hNoncomp⟩ := Surf.complete_and_noncompact m hcoerc
  -- Step 3: Local flat outer isometry Φ_out for any p₀ with ‖p₀‖ > R0 - 1/4!
  have hHfd_per := fderiv_H_periodic hH hH_per
  have houter_chart := exists_outer_flat_chart hR0 hb0 hf0_cyl hzeta_lin hPP_per hH
    hH_per (fun u hu s => hH_collar u hu.2 s) hH_jac hrdist_out hG_cap hG_out
  have hcurv_pos : ∀ (p : Euc 2), p ≠ 0 → ∀ (X Y : Euc 2 → Euc 2),
      ContDiff ℝ ∞ X → ContDiff ℝ ∞ Y → 0 < m.areaSq p (X p) (Y p) →
      |m.secCurv X Y p| ≤ 1 / (1 + m.rdist 0 p ^ kExp) := by
    intro p hp0 X Y hX hY harea
    by_cases hle : ‖p‖ ≤ R0
    · -- Polar orthogonal chart Φ_pol(r, θ) = (r cos θ, r sin θ) at (‖p‖, argEuc p)!
      let Φp : ℝ × ℝ → Euc 2 := fun z => mk2 (z.1 * Real.cos z.2) (z.1 * Real.sin z.2)
      have hΦp : ContDiff ℝ ∞ Φp := contDiff_mk2 (by fun_prop) (by fun_prop)
      let Fp : ℝ × ℝ → ℝ := fun z => fCap z.1 z.2
      have hFp : ContDiff ℝ ∞ Fp := by dsimp [Fp, fCap]; fun_prop
      set z₀ : ℝ × ℝ := (‖p‖, argEuc p)
      have hΦz0 : Φp z₀ = p := by
        have ⟨ac, as⟩ := norm_cos_sin_argEuc p; exact euc2_ext ac as
      have hκ_int : ∀ (k : ℤ) r θ, fCap r (θ + k * (2 * Real.pi)) = fCap r θ := fun k r θ => by
        dsimp [fCap]; rw [show b0 * (θ + (k : ℝ) * (2 * Real.pi)) = b0 * θ + (k : ℝ) * (2 * L) by dsimp [L]; ring,
          (Function.Periodic.int_mul hkappaS_per k) (b0 * θ)]
      have hG_cap_ext : ∀ q : Euc 2, 0 < ‖q‖ → ‖q‖ < R0 + 1 / 2 → m.G q = capMat fCap q := by
        intro q hqp hqh; ext i j
        by_cases hqR : ‖q‖ ≤ R0
        · exact hG_cap q hqR i j
        · rw [hG_out q (lt_of_not_ge hqR).le]
          have hq0 : q ≠ 0 := norm_pos_iff.mp hqp
          obtain ⟨c1, c2, c3⟩ := hH_collar (‖q‖ - R0) (by linarith) (b0 * argEuc q)
          have hfc : fCap ‖q‖ (argEuc q) = b0 * (1 - (‖q‖ - R0) * kappaS (b0 * argEuc q)) := by
            dsimp [fCap]; rw [hf0_cyl ‖q‖ (by linarith), hzeta_lin ‖q‖ (by linarith)]; ring
          set Hu := fderiv ℝ H (‖q‖ - R0, b0 * argEuc q) (1, 0)
          set Hs := fderiv ℝ H (‖q‖ - R0, b0 * argEuc q) (0, 1)
          have hc1' : Hu.1 ^ 2 + Hu.2 ^ 2 = 1 := c1
          have hc2' : Hu.1 * Hs.1 + Hu.2 * Hs.2 = 0 := c2
          have hc3' : Hs.1 ^ 2 + Hs.2 ^ 2 = (1 - (‖q‖ - R0) * kappaS (b0 * argEuc q)) ^ 2 := c3
          simp only [capMat, outMat, hq0, ↓reduceIte, hfc]
          have hdiv : (b0 * (1 - (‖q‖ - R0) * kappaS (b0 * argEuc q)) / ‖q‖) ^ 2 =
              (b0 / ‖q‖) ^ 2 * (1 - (‖q‖ - R0) * kappaS (b0 * argEuc q)) ^ 2 := by ring
          rw [hdiv]
          linear_combination (eRad q i * eRad q j) * hc1' +
            ((b0 / ‖q‖) * (eRad q i * eTan q j + eTan q i * eRad q j)) * hc2' +
            ((b0 / ‖q‖) ^ 2 * (eTan q i * eTan q j)) * hc3'
      have horth : ∀ᶠ z in 𝓝 z₀,
          qForm (m.G (Φp z)) (fderiv ℝ Φp z (1, 0)) (fderiv ℝ Φp z (1, 0)) = 1 ∧
          qForm (m.G (Φp z)) (fderiv ℝ Φp z (1, 0)) (fderiv ℝ Φp z (0, 1)) = 0 ∧
          qForm (m.G (Φp z)) (fderiv ℝ Φp z (0, 1)) (fderiv ℝ Φp z (0, 1)) = Fp z ^ 2 := by
        have hop : IsOpen {z : ℝ × ℝ | 0 < z.1 ∧ z.1 < R0 + 1 / 2} :=
          (isOpen_lt continuous_const continuous_fst).inter
            (isOpen_lt continuous_fst continuous_const)
        filter_upwards [hop.mem_nhds ⟨norm_pos_iff.mpr hp0, by dsimp [z₀]; linarith⟩]
          with z ⟨hz1, hz2⟩
        have hnz : ‖Φp z‖ = z.1 := by
          rw [← sq_eq_sq₀ (norm_nonneg _) hz1.le, norm_sq_euc2]
          dsimp [Φp]; linear_combination z.1 ^ 2 * Real.sin_sq_add_cos_sq z.2
        have hΦ0 : Φp z ≠ 0 := norm_pos_iff.mp (by rw [hnz]; exact hz1)
        have hd1 : fderiv ℝ Φp z (1, 0) = mk2 (Real.cos z.2) (Real.sin z.2) := by
          have c0 := (hasDerivAt_id z.1).mul_const (Real.cos z.2)
          have c1 := (hasDerivAt_id z.1).mul_const (Real.sin z.2)
          have hl : HasDerivAt (fun r : ℝ => (r, z.2)) ((1, 0) : ℝ × ℝ) z.1 :=
            (hasDerivAt_id _).prodMk (hasDerivAt_const _ _)
          have hcomp := (hΦp.differentiable (by simp) z).hasFDerivAt.comp_hasDerivAt z.1 hl
          exact euc2_ext
            (((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).hasFDerivAt.comp_hasDerivAt z.1 hcomp).unique
              (c0.congr_deriv (by simp)))
            (((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).hasFDerivAt.comp_hasDerivAt z.1 hcomp).unique
              (c1.congr_deriv (by simp)))
        have hd2 : fderiv ℝ Φp z (0, 1) = mk2 (-z.1 * Real.sin z.2) (z.1 * Real.cos z.2) := by
          have c0 := (Real.hasDerivAt_cos z.2).const_mul z.1
          have c1 := (Real.hasDerivAt_sin z.2).const_mul z.1
          have hl : HasDerivAt (fun θ : ℝ => (z.1, θ)) ((0, 1) : ℝ × ℝ) z.2 :=
            (hasDerivAt_const _ _).prodMk (hasDerivAt_id _)
          have hcomp := (hΦp.differentiable (by simp) z).hasFDerivAt.comp_hasDerivAt z.2 hl
          exact euc2_ext
            (((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).hasFDerivAt.comp_hasDerivAt z.2 hcomp).unique
              (c0.congr_deriv (by simp [neg_mul, mul_neg])))
            (((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).hasFDerivAt.comp_hasDerivAt z.2 hcomp).unique c1)
        have ⟨ac, as⟩ := norm_cos_sin_argEuc (Φp z)
        obtain ⟨k, hk⟩ := eq_add_int_mul_two_pi_of_cos_sin
          (mul_left_cancel₀ hz1.ne' (by change z.1 * Real.cos (argEuc (Φp z)) = (Φp z) 0; rwa [← hnz]))
          (mul_left_cancel₀ hz1.ne' (by change z.1 * Real.sin (argEuc (Φp z)) = (Φp z) 1; rwa [← hnz]))
        have hfc_eq : fCap ‖Φp z‖ (argEuc (Φp z)) = Fp z := by
          rw [hnz, hk]; exact hκ_int k z.1 z.2
        rw [hG_cap_ext _ (by rw [hnz]; exact hz1) (by rw [hnz]; exact hz2), hd1, hd2,
          qForm_capMat fCap hΦ0, qForm_capMat fCap hΦ0, qForm_capMat fCap hΦ0, hfc_eq]
        have hsc := Real.sin_sq_add_cos_sq z.2
        have := hz1.ne'
        simp only [eRad, eTan, hnz, Φp, PiLp.smul_apply, smul_eq_mul, mk2_zero, mk2_one]
        have hsc' : Real.cos z.2 ^ 2 + Real.sin z.2 ^ 2 = 1 := by linarith [hsc]
        have hnz1 : z.1 ≠ 0 := hz1.ne'
        refine ⟨by field_simp; linear_combination (z.1 ^ 2 * (Real.cos z.2 ^ 2 + Real.sin z.2 ^ 2 + 1)) * hsc',
          by field_simp; ring,
          by field_simp; linear_combination (Fp z ^ 2 * (Real.cos z.2 ^ 2 + Real.sin z.2 ^ 2 + 1)) * hsc'⟩
      have hFp_pos : 0 < Fp z₀ := hfCap_pos ‖p‖ ⟨norm_pos_iff.mpr hp0, by linarith⟩ (argEuc p)
      have hK := (m.orthChart_curv_and_hess (Eventually.of_forall fun _ => hΦp.contDiffAt)
        (Eventually.of_forall fun _ => hFp.contDiffAt) hFp_pos
        (horth.mono fun _ h => h.1) (horth.mono fun _ h => h.2.1)
        (horth.mono fun _ h => h.2.2)).1 X Y hX hY (by rwa [hΦz0])
      rw [hΦz0] at hK
      rw [hK, abs_div, abs_neg, abs_of_pos hFp_pos, hrdist_cap p hle]
      exact hfCap_curv ‖p‖ ⟨norm_pos_iff.mpr hp0, hle⟩ (argEuc p)
    · -- Outer flat region ‖p‖ > R0: K = 0!
      have hgt : R0 < ‖p‖ := lt_of_not_ge hle
      obtain ⟨Φ, hΦ0, hΦ_ev, horth, _⟩ :=
        houter_chart (‖p‖ - R0) (b0 * argEuc p) (by linarith)
      have hp_eq : Φ (H (‖p‖ - R0, b0 * argEuc p)) = p := by
        rw [hΦ0, show R0 + (‖p‖ - R0) = ‖p‖ by ring,
          mul_div_cancel_left₀ _ (show b0 ≠ 0 by linarith)]
        have ⟨ac, as⟩ := norm_cos_sin_argEuc p; exact euc2_ext ac as
      have hK := (m.orthChart_curv_and_hess hΦ_ev
        (Eventually.of_forall fun _ => (contDiffAt_const (c := (1 : ℝ)))) zero_lt_one
        (horth.mono fun _ h => h.1) (horth.mono fun _ h => h.2.1)
        (horth.mono fun _ h => by simpa using h.2.2)).1 X Y hX hY (by rwa [hp_eq])
      rw [hp_eq] at hK; simp only [deriv_const', neg_zero, zero_div] at hK
      rw [hK, abs_zero]
      have hnn : 0 ≤ m.rdist 0 p ^ kExp := Real.rpow_nonneg (m.rdist_nonneg 0 p) kExp
      positivity
  have hcurv_all : ∀ (p : Euc 2) (X Y : Euc 2 → Euc 2),
      ContDiff ℝ ∞ X → ContDiff ℝ ∞ Y → 0 < m.areaSq p (X p) (Y p) →
      |m.secCurv X Y p| ≤ 1 / (1 + m.rdist 0 p ^ kExp) := by
    intro p X Y hX hY harea
    by_cases hp0 : p = 0
    · subst hp0
      -- Deduce at 0 by continuity along t ↦ mk2 t 0 as t → 0⁺!
      let γ0 : ℝ → Euc 2 := fun t => mk2 t 0
      have hγ0 : Continuous γ0 := (contDiff_mk2 (n := ∞) contDiff_id contDiff_const).continuous
      have hq_cont : ∀ A B : Euc 2 → Euc 2, ContDiff ℝ ∞ A → ContDiff ℝ ∞ B →
          Continuous fun q => qForm (m.G q) (A q) (B q) := fun A B hA hB =>
        continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ =>
          (((m.smooth i j).continuous.mul ((contDiff_coord i).comp hA).continuous).mul
            ((contDiff_coord j).comp hB).continuous)
      have harea_c : Continuous fun q => m.areaSq q (X q) (Y q) :=
        ((hq_cont X X hX hX).mul (hq_cont Y Y hY hY)).sub ((hq_cont X Y hX hY).pow 2)
      have hR_cd : ContDiff ℝ ∞ (m.curv X Y Y) :=
        ((m.cov_smooth hX (m.cov_smooth hY hY)).sub (m.cov_smooth hY (m.cov_smooth hX hY))).sub
          (m.cov_smooth ((m.cov_smooth hX hY).sub (m.cov_smooth hY hX)) hY)
      have hsec_ca : ContinuousAt (fun t : ℝ => |m.secCurv X Y (γ0 t)|) 0 := by
        have h0 : γ0 0 = 0 := euc2_ext rfl rfl
        exact continuous_abs.continuousAt.comp
          (((hq_cont _ X hR_cd hX).continuousAt.div harea_c.continuousAt
            (by rw [h0]; exact harea.ne')).comp hγ0.continuousAt)
      have hrhs_ca : ContinuousAt (fun t : ℝ => 1 / (1 + t ^ kExp)) 0 := by
        refine continuousAt_const.div (continuousAt_const.add
          (Real.continuousAt_rpow_const 0 kExp (Or.inr (by linarith)))) ?_
        rw [Real.zero_rpow (by linarith)]; norm_num
      have hev_le : ∀ᶠ t in 𝓝[>] (0 : ℝ), |m.secCurv X Y (γ0 t)| ≤ 1 / (1 + t ^ kExp) := by
        have hap : ∀ᶠ t in 𝓝 (0 : ℝ), 0 < m.areaSq (γ0 t) (X (γ0 t)) (Y (γ0 t)) :=
          (harea_c.comp hγ0).continuousAt.eventually
            (isOpen_Ioi.mem_nhds (show 0 < m.areaSq (γ0 0) (X (γ0 0)) (Y (γ0 0)) by rwa [show γ0 0 = 0 from euc2_ext rfl rfl]))
        filter_upwards [nhdsWithin_le_nhds hap, Ioo_mem_nhdsGT zero_lt_one] with t hat ⟨ht0, ht1⟩
        have hnt : ‖γ0 t‖ = t := by
          rw [← sq_eq_sq₀ (norm_nonneg _) ht0.le, norm_sq_euc2]; simp [γ0]
        have hne : γ0 t ≠ 0 := fun h => ht0.ne' (by simpa [h] using hnt.symm)
        have hb := hcurv_pos (γ0 t) hne X Y hX hY hat
        rwa [hrdist_cap (γ0 t) (by rw [hnt]; linarith), hnt] at hb
      have h0_le : |m.secCurv X Y (γ0 0)| ≤ 1 / (1 + (0 : ℝ) ^ kExp) :=
        le_of_tendsto_of_tendsto hsec_ca.continuousWithinAt hrhs_ca.continuousWithinAt hev_le
      rw [show γ0 0 = 0 from euc2_ext rfl rfl] at h0_le; rwa [m.rdist_self 0]
    · exact hcurv_pos p hp0 X Y hX hY harea
  -- Step 5: Instantiate hmain at k = kExp > 2, n = 2, M = Surf m, o = ⟨0⟩!
  obtain ⟨mExp, hmExp_pos, hmExp⟩ := hmain kExp hkExp
  have : CompleteSpace (Surf m) := hComp
  have : NoncompactSpace (Surf m) := hNoncomp
  obtain ⟨C, R₀, hR₀_pos, hbound⟩ :=
    hmExp 2 le_rfl (Surf m) (surfMetric m) (surfLC m) ⟨0⟩ (surf_riemannianDist_eq m)
      (fun x X Y hX hY harea =>
        hcurv_all x.pt (fun p => X ⟨p⟩) (fun p => Y ⟨p⟩)
          ((surf_smoothVF_iff m X).mp hX) ((surf_smoothVF_iff m Y).mp hY) harea)
  -- Step 6: Choose n large enough that c_n = curvDip eps n < 1/10, r(p_n) ≥ max R₀ 1, and n + 1 > max C 0!
  have hlim := tendsto_curvDip_zero eps
  have hsmall_ev : ∀ᶠ n : ℕ in atTop,
      curvDip eps n < 1 / (max R₀ 1 + 10) ∧ curvDip eps n < 1 / 10 := by
    have h1 : (0 : ℝ) < 1 / (max R₀ 1 + 10) := one_div_pos.mpr (by linarith [le_max_right R₀ 1])
    exact (hlim.eventually (isOpen_Iio.mem_nhds h1)).and
      (hlim.eventually (isOpen_Iio.mem_nhds (by norm_num)))
  obtain ⟨N₁, hN₁⟩ := Filter.eventually_atTop.mp hsmall_ev
  obtain ⟨N₂, hN₂⟩ := exists_nat_gt (max C 0)
  set n : ℕ := max N₁ N₂
  obtain ⟨hcn_R, hcn_10⟩ := hN₁ n (le_max_left _ _)
  have hn_C : max C 0 < (n : ℝ) + 1 := by
    have : (N₂ : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr (le_max_right _ _)
    linarith
  have hcn_pos : 0 < curvDip eps n := curvDip_pos heps n
  set u_n : ℝ := 1 / curvDip eps n - 1 / ((n : ℝ) + 1)
  have hu_n_gt : max R₀ 1 + 9 < u_n := by
    have h1 : max R₀ 1 + 10 < 1 / curvDip eps n := by
      have hmr : 0 < max R₀ 1 + 10 := by linarith [le_max_right R₀ 1]
      exact (lt_div_iff₀ hcn_pos).mpr (
        (by have hlt' := (lt_div_iff₀ hmr).mp hcn_R; rwa [mul_comm] at hlt'))
    have h2 : 1 / ((n : ℝ) + 1) ≤ 1 :=
      div_le_one_of_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) n]) (by positivity)
    dsimp [u_n]; linarith
  have hu_n_gt1 : 1 < u_n := by linarith [le_max_right R₀ 1]
  set s_n : ℝ := arcS (xPos n)
  have hx_in : xPos n ∈ Ioo (-1 : ℝ) 1 := by
    have hp := xPos_pos n
    have hle : xPos n ≤ 1 / 10 := by
      unfold xPos; exact one_div_le_one_div_of_le (by norm_num)
        (by linarith [Nat.cast_nonneg (α := ℝ) n])
    exact ⟨by linarith, by linarith⟩
  have hPn_eq : H (u_n, s_n) = (xPos n, Phi eps (xPos n) + u_n) := by
    rw [hH_gt1 u_n hu_n_gt1 s_n, hleft, hPP_eq (xPos n) hx_in]; rfl
  obtain ⟨Φ, hΦ_pn, hΦ_ev, horth, hrdist_Φ⟩ := houter_chart u_n s_n (by linarith)
  set P₀ : ℝ × ℝ := (xPos n, Phi eps (xPos n) + u_n)
  set p_n : Euc 2 := Φ (H (u_n, s_n))
  obtain ⟨_, E₁, hE₁, hE₁_unit, _, hE₁_hess⟩ :=
    m.orthChart_curv_and_hess (z₀ := H (u_n, s_n)) hΦ_ev
      (Eventually.of_forall fun _ => contDiffAt_const (c := (1 : ℝ))) zero_lt_one
      (horth.mono fun _ h => h.1) (horth.mono fun _ h => h.2.1)
      (horth.mono fun _ h => by simpa using h.2.2)
  obtain ⟨_, hgd_val, hgd_cd, hgd_dx, _, hgd_dxx⟩ := graphDist_smooth_and_hessian heps n hcn_10
  have hgd_coin : graphDistFun PhiPer =ᶠ[𝓝 P₀] graphDist eps :=
    graphDistFun_eq_graphDist_near heps hPP_np hPP_eq n hcn_10
  have hρ_cd : ContDiffAt ℝ ∞ (fun P => R0 + graphDist eps P) (H (u_n, s_n)) := by
    rw [hPn_eq]; exact contDiffAt_const.add hgd_cd
  have hr_comp : ((m.rdist 0) ∘ Φ) =ᶠ[𝓝 (H (u_n, s_n))] fun P => R0 + graphDist eps P := by
    have hcoin' : graphDistFun PhiPer =ᶠ[𝓝 (H (u_n, s_n))] graphDist eps := by rwa [hPn_eq]
    filter_upwards [hrdist_Φ (by linarith), hcoin'] with P h1 h2
    change m.rdist 0 (Φ P) = R0 + graphDist eps P; rw [h1, h2]
  obtain ⟨hr_cd, hdr_zero, hhess_val⟩ := hE₁_hess (m.rdist 0) _ hρ_cd hr_comp
  have hdr_zero' : dirEuc E₁ (m.rdist 0) p_n = 0 := by
    rw [hdr_zero, hPn_eq]
    have hd : deriv (fun x => R0 + graphDist eps (x, P₀.2)) P₀.1 =
        deriv (fun x => graphDist eps (x, P₀.2)) P₀.1 := by
      have hc : ContDiffAt ℝ ∞ (fun x => graphDist eps (x, P₀.2)) P₀.1 :=
        ContDiffAt.comp (g := graphDist eps) P₀.1 hgd_cd (contDiffAt_id.prodMk contDiffAt_const)
      simp [((hc.differentiableAt (by simp)).hasDerivAt.const_add R0).deriv]
    rw [hd]; exact hgd_dx
  have hhess_val' :
      dirEuc E₁ (dirEuc E₁ (m.rdist 0)) p_n - dirEuc (m.cov E₁ E₁) (m.rdist 0) p_n =
        -((n : ℝ) + 1) := by
    rw [hhess_val, hPn_eq]
    have hdeq : deriv (fun x => R0 + graphDist eps (x, P₀.2)) =
        deriv (fun x => graphDist eps (x, P₀.2)) := funext fun x => deriv_const_add R0
    rw [hdeq]; exact hgd_dxx
  -- Evaluate r(p_n) = R0 + u_n!
  have hr_pn : dist (⟨0⟩ : Surf m) ⟨p_n⟩ = R0 + u_n := by
    change ((m.rdist 0) ∘ Φ) (H (u_n, s_n)) = R0 + u_n
    exact hr_comp.self_of_nhds.trans (by dsimp only; rw [hPn_eq, hgd_val])
  have hr_ge_R0 : R₀ ≤ dist (⟨0⟩ : Surf m) ⟨p_n⟩ := by
    rw [hr_pn]; linarith [le_max_left R₀ 1]
  have hr_ge_1 : 1 ≤ dist (⟨0⟩ : Surf m) ⟨p_n⟩ := by
    rw [hr_pn]; linarith [le_max_right R₀ 1]
  have hr_pos : 0 < dist (⟨0⟩ : Surf m) ⟨p_n⟩ := by linarith
  -- Apply hbound at x = ⟨p_n⟩ and X = Y = fun q => E₁ q.pt!
  let XM : VectorField 2 (Surf m) := fun q => E₁ q.pt
  have hXM : IsSmoothVectorField 2 (Surf m) XM := (surf_smoothVF_iff m XM).mpr hE₁
  have hdirM : dirDeriv 2 (Surf m) XM (dist ⟨0⟩) ⟨p_n⟩ = 0 := by
    rw [surf_dirDeriv_eq]; exact hdr_zero'
  have hhessM : hessian 2 (Surf m) (surfLC m) (dist ⟨0⟩) XM XM ⟨p_n⟩ = -((n : ℝ) + 1) := by
    unfold hessian
    simp only [surf_dirDeriv_eq]; exact hhess_val'
  have hunitM : (surfMetric m).inner ⟨p_n⟩ (XM ⟨p_n⟩) (XM ⟨p_n⟩) = 1 := hE₁_unit
  have hineq := hbound ⟨p_n⟩ hr_ge_R0 (surf_contMDiffAt_real m hr_cd) XM XM hXM hXM hdirM hdirM
  rw [hhessM, hunitM, Real.sqrt_one, mul_one, mul_one, mul_one] at hineq
  have hlhs : (n : ℝ) + 1 < |-((n : ℝ) + 1) - 1 / dist (⟨0⟩ : Surf m) ⟨p_n⟩| := by
    have hpos : 0 < ((n : ℝ) + 1) + 1 / dist (⟨0⟩ : Surf m) ⟨p_n⟩ := by positivity
    rw [show -((n : ℝ) + 1) - 1 / dist (⟨0⟩ : Surf m) ⟨p_n⟩ =
      -(((n : ℝ) + 1) + 1 / dist (⟨0⟩ : Surf m) ⟨p_n⟩) by ring, abs_neg, abs_of_pos hpos]
    linarith [one_div_pos.mpr hr_pos]
  have hrhs : C / (dist (⟨0⟩ : Surf m) ⟨p_n⟩) ^ mExp ≤ max C 0 := by
    have hrpow : 1 ≤ (dist (⟨0⟩ : Surf m) ⟨p_n⟩) ^ mExp :=
      Real.one_le_rpow hr_ge_1 hmExp_pos.le
    calc C / (dist (⟨0⟩ : Surf m) ⟨p_n⟩) ^ mExp
        ≤ max C 0 / (dist (⟨0⟩ : Surf m) ⟨p_n⟩) ^ mExp :=
          div_le_div_of_nonneg_right (le_max_left C 0) (by linarith)
      _ ≤ max C 0 / 1 :=
          div_le_div_of_nonneg_left (le_max_right C 0) zero_lt_one hrpow
      _ = max C 0 := div_one _
  linarith

end FinalDisproof

end

end OMA.Disproof_mo_264403

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_264403.main) :=
  OMA.Disproof_mo_264403.disproof_impl

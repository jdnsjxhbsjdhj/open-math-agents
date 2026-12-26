import OMAReductions.R_RiemannZetaMoments_moment_isEquiv_R1_H3_R3
import Mathlib

-- Credit: @para1lel
/-!
# Comparison with a moving Dirichlet polynomial

The first part is the long truncation from @zainhash's proof of
RiemannZetaMoments.moment_isEquiv-109.R1.H2 (PR #240485, via the LTS wiki)
https://github.com/lefttosolve2/open-math-agents/blob/dea2736a9d0db0c78c0012b7200f3ed937254fbd/proofs/RiemannZetaMoments.moment_isEquiv-109.R1.H2.lean
Only the Euler summation and nonstationary Fourier estimates are needed here.
We retain the corresponding notices below. For the diagonal lower bound we
reuse our ordered prime matrix construction from R3.H3 and the divisor-closed
sieve from R2.H2, specialized to a single small box.

Pair one long sum with 2k−1 copies of a short sum. A tangent-line inequality
transfers the short diagonal to the long moment. Every off-diagonal integral
costs at most a constant times the largest product on the short side. With a
sufficiently short polynomial even the absolute sum of errors is O(T).
-/

section

/-
Ported from an existing public Lean proof; the mathematics and the Lean proof are the original author's.
Original: https://github.com/ChironTheCentaur/rh-lab-zeta-second-moment/blob/02173eb934a76c5ca607a03fbc2eadef816b78fe/ZetaMomentsFC/Main.lean  (theorem RiemannZetaMoments.moment_isEquiv₁)
Original author: Sky (GitHub: ChironTheCentaur)   Licence: Apache-2.0 (LICENSE; Zeta23 parts: LICENSE.zeta23)
Submitted to lefttosolve.com by @senamakel; ported to Lean v4.33.1 / formal-conjectures 9097e2f.
Changes: the import closure of ZetaMomentsFC/Main.lean flattened into one file (each module in its own section) and
pruned to the declarations the result depends on; the copy of formal-conjectures' moment dropped in favour of the
imported one; local notations (ζ, ζ', ζ₀, Λ) expanded, the fun_prop attribute and two set_option lines removed
(one fun_prop call replaced by the explicit lemma), and API drift between Mathlib 56a00585 and the pin fixed
(Real.arctan made explicit in three lemmas, two RectangleIntegral rewrites closed with smul_add and abel).

NOTICE of the original package, retained as Apache-2.0 requires:

  ZetaSecondMoment (standalone package)
  Copyright 2026 Sky (GitHub: ChironTheCentaur)

  The original work in this package (ZetaMomentsFC/, LeanClassics/, ZetaSecondMoment.lean, check.py,
  AxiomAudit.lean, PlantedSorry.lean, controls/) is licensed under the Apache License, Version 2.0 (see LICENSE).

  The definition moment and the statement of moment_isEquiv₁ in ZetaMomentsFC/Main.lean are copied verbatim
  from google-deepmind/formal-conjectures (FormalConjectures/Paper/RiemannZetaMoments.lean, commit ea8e3e19),
  Copyright The Formal Conjectures Authors, licensed under the Apache License, Version 2.0.

  Zeta23/ is a subset of zeta-23-lean, Copyright 2026 Anthropic, PBC, licensed under the Apache License,
  Version 2.0 (LICENSE.zeta23, NOTICE.zeta23), as ported to Lean v4.35.0 / Mathlib 56a005855ea1.

NOTICE.zeta23 of the original package:

  Zeta23 - a Lean 4 formalization of critical-line zero-proportion theorems
  Copyright 2026 Anthropic, PBC

  This product is licensed under the Apache License, Version 2.0 (see LICENSE).

  This product includes software derived from PrimeNumberTheoremAnd
  (https://github.com/AlexKontorovich/PrimeNumberTheoremAnd),
  Copyright the PrimeNumberTheoremAnd contributors, licensed under the Apache License, Version 2.0.
  The derived files are the ones under Zeta23/FromPNTPlus/; each carries its upstream notice
  (source file, upstream commit, original copyright line) and a description of the local modifications.
  Some of those files in turn derive from mathlib (https://github.com/leanprover-community/mathlib4),
  Copyright the mathlib contributors, Apache License, Version 2.0; their original headers are preserved.
-/

-- Extracted from the merged proof of RiemannZetaMoments.moment_isEquiv-77.
-- The original notices above apply to Euler–Maclaurin and continuation.
-- This file places the extract in its own namespace and adds the connector bound.

namespace CubicZetaGrowth

-- ===== Zeta23.FromPNTPlus.Auxiliary =====
section
/-
Ported from https://github.com/AlexKontorovich/PrimeNumberTheoremAnd
at commit 6a380f0c4658c04a420a9eb00b1ed62a1e3fde01 (tag v4.32.2), file
PrimeNumberTheoremAnd/Auxiliary.lean.
Copyright the PrimeNumberTheoremAnd contributors; Apache License 2.0
(http://www.apache.org/licenses/LICENSE-2.0).
Local modifications: none besides this header (upstream has no blueprint annotations
or intra-project imports in this file).
Re-ported from the
v4.29.0 port (commit 10e1218932db7e2432aa5881d750acb819e91f19) when the project
moved to Lean v4.32.2 / Mathlib 905b95818eb32af7874a58b427f50c1711a5e96c.
Modified 2026 by Anthropic PBC.
-/
/-
Copyright (c) 2024 Michael Stoll. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Stoll
-/



lemma DifferentiableAt.comp_ofReal {e : ℂ → ℂ} {z : ℝ} (hf : DifferentiableAt ℂ e z) :
    DifferentiableAt ℝ (fun x : ℝ ↦ e x) z :=
  hf.hasDerivAt.comp_ofReal.differentiableAt

end
-- ===== Zeta23.FromPNTPlus.EulerMaclaurin =====
section
/-
Ported from https://github.com/AlexKontorovich/PrimeNumberTheoremAnd
at commit 6a380f0c4658c04a420a9eb00b1ed62a1e3fde01 (tag v4.32.2), file
PrimeNumberTheoremAnd/EulerMaclaurin.lean.
Copyright the PrimeNumberTheoremAnd contributors; Apache License 2.0
(http://www.apache.org/licenses/LICENSE-2.0).
Local modifications: none (verbatim copy).
New in the v4.32.2 port set: upstream split this file's content (the first-order
Euler–Maclaurin section: B1 ... sum_eq_integral_add_integral_deriv) out of
PrimeNumberTheoremAnd/Mertens.lean, where our original v4.29.0 port carried it
inside Zeta23/FromPNTPlus/Mertens.lean; that file now imports this one instead.
Added when the project moved to Lean v4.32.2 / Mathlib 905b95818eb32af7874a58b427f50c1711a5e96c.
Modified 2026 by Anthropic PBC.
-/


-- The first-order Euler–Maclaurin formula follows from Abel summation.


open Finset Interval MeasureTheory

variable {𝕜 : Type*} [RCLike 𝕜] {f : ℝ → 𝕜} {a b : ℝ}

/-- The 1st Bernoulli function. -/
noncomputable def B1 (x : ℝ) : ℝ := x - ⌊x⌋₊ - 1 / 2

lemma aestronglyMeasurable_B1 : AEStronglyMeasurable B1 := by
  unfold B1
  fun_prop

lemma abs_B1_le_half {x : ℝ} (hx : 0 ≤ x) : |B1 x| ≤ 1 / 2 := by
  unfold B1
  refine abs_le.mpr ⟨?_, ?_⟩
  · grind [Nat.floor_le hx]
  · grind [Nat.lt_succ_floor x]

lemma integral_deriv_mul_add_const (c : 𝕜) (hab : a ≤ b) (h_int : IntervalIntegrable (deriv f) volume a b)
    (hf_diff : ∀ t ∈ Set.Icc a b, DifferentiableAt ℝ f t) :
    ∫ t in a..b, (t + c) * deriv f t = (b + c) * f b - (a + c) * f a - ∫ t in a..b, f t := by
  rw [← Set.uIcc_of_le hab] at hf_diff
  have : ∀ t ∈ [[a, b]], HasDerivAt (fun (t : ℝ) ↦ t + c) 1 t := by
    intro t ht
    simp only [hasDerivAt_add_const_iff]
    convert! ContinuousLinearMap.hasDerivAt (RCLike.ofRealCLM (K := 𝕜)) using 1
    simp
  replace hf_diff := fun t ht ↦ (hf_diff t ht).hasDerivAt
  rw [intervalIntegral.integral_mul_deriv_eq_deriv_mul this hf_diff (by simp) h_int]
  simp

lemma intervalIntegrable_deriv_mul_B1 (ha : 0 ≤ a) (hab : a ≤ b) (h_cont : ContinuousOn (deriv f) [[a, b]]) :
    IntervalIntegrable (fun t ↦ deriv f t * B1 t) volume a b := by
  refine IntervalIntegrable.continuousOn_mul ?_ h_cont
  rw [intervalIntegrable_iff']
  apply MeasureTheory.Measure.integrableOn_of_bounded (by simp)
    (RCLike.continuous_ofReal.comp_aestronglyMeasurable aestronglyMeasurable_B1) (M := 1 / 2)
  filter_upwards [self_mem_ae_restrict (by measurability)] with x hx
  rw [Set.uIcc_of_le hab, Set.mem_Icc] at hx
  norm_cast
  exact abs_B1_le_half (by linarith)

lemma integral_deriv_mul_floor_add_one (ha : 0 ≤ a) (hab : a ≤ b)
    (hf_diff : ∀ t ∈ Set.Icc a b, DifferentiableAt ℝ f t) (h_cont : ContinuousOn (deriv f) [[a, b]]) :
    ∫ t in a..b, deriv f t * (⌊t⌋₊ + 1) = (b + 1 / 2) * f b - (a + 1 / 2) * f a - (∫ t in a..b, f t) - ∫ t in a..b, deriv f t * B1 t := by
  calc
  _ = ∫ t in a..b, (deriv f t * (t + 1 / 2) -deriv f t * B1 t) := by
    congr
    ext
    simp only [B1]
    push_cast
    ring
  _ = (∫ t in a..b, deriv f t * (t + 1 / 2)) - ∫ t in a..b, deriv f t * B1 t := by
    exact intervalIntegral.integral_sub (ContinuousOn.intervalIntegrable (by fun_prop)) (intervalIntegrable_deriv_mul_B1 ha hab h_cont)
  _ = _ := by
    conv => lhs; arg 1; arg 1; ext; rw [mul_comm]
    rw [integral_deriv_mul_add_const _ hab h_cont.intervalIntegrable hf_diff]

theorem sum_eq_integral_add_integral_deriv (ha : 0 ≤ a) (hab : a ≤ b)
    (hf_diff : ∀ t ∈ Set.Icc a b, DifferentiableAt ℝ f t)
    (h_cont : ContinuousOn (deriv f) [[a, b]]) :
    ∑ k ∈ Ioc ⌊a⌋₊ ⌊b⌋₊, f k =
      f a * B1 a - f b * B1 b + (∫ t in a..b, f t) + ∫ t in a..b, deriv f t * B1 t  := by
  have := sum_mul_eq_sub_sub_integral_mul (fun _ ↦ 1) ha hab hf_diff (Set.uIcc_of_le hab ▸ h_cont).integrableOn_Icc
  simp only [mul_one, sum_const, Nat.card_Icc, tsub_zero, nsmul_eq_mul, Nat.cast_add,
    Nat.cast_one] at this
  rw [this, ← intervalIntegral.integral_of_le hab]
  rw [integral_deriv_mul_floor_add_one ha hab hf_diff h_cont]
  unfold B1
  push_cast
  ring
end

-- ===== Zeta23.FromPNTPlus.ZetaBounds =====
section
/-
Ported from https://github.com/AlexKontorovich/PrimeNumberTheoremAnd
at commit 6a380f0c4658c04a420a9eb00b1ed62a1e3fde01 (tag v4.32.2), file
PrimeNumberTheoremAnd/ZetaBounds.lean.
Copyright the PrimeNumberTheoremAnd contributors; Apache License 2.0
(http://www.apache.org/licenses/LICENSE-2.0).
Local modifications: removed the Architect blueprint tooling (import Architect,
blueprint_comment blocks, @[blueprint ...] attributes), redirected intra-project
imports to Zeta23.FromPNTPlus.*, and added a (name := ...) tag to the local notation.
Re-ported from the
v4.29.0 port (commit 10e1218932db7e2432aa5881d750acb819e91f19) when the project
moved to Lean v4.32.2 / Mathlib 905b95818eb32af7874a58b427f50c1711a5e96c.
Modified 2026 by Anthropic PBC.
-/


open Complex Topology Filter Interval Set Asymptotics

lemma div_cpow_eq_cpow_neg (a x s : ℂ) : a / x ^ s = a * x ^ (-s) := by
  rw [div_eq_mul_inv, cpow_neg]


-- Main theorem: if functions agree on a punctured set, their derivatives agree there too
/- New two theorems to be proven -/

-- Alternative cleaner proof using more direct approach
/- The set should be open so that f'(p) = O(1) for all p ∈ U -/

noncomputable def riemannZeta0 (N : ℕ) (s : ℂ) : ℂ :=
  (∑ n ∈ Finset.range (N + 1), 1 / (n : ℂ) ^ s) +
  (- N ^ (1 - s)) / (1 - s) + (- N ^ (-s)) / 2
      + s * ∫ x in Ioi (N : ℝ), (⌊x⌋ + 1 / 2 - x) / (x : ℂ) ^ (s + 1)

/-- We use `ζ` to denote the Rieman zeta function and `ζ₀` to denote the alternative Rieman zeta
function. -/

lemma riemannZeta0_apply (N : ℕ) (s : ℂ) : riemannZeta0 N s =
    (∑ n ∈ Finset.range (N + 1), 1 / (n : ℂ) ^ s) +
    ((- N ^ (1 - s)) / (1 - s) + (- N ^ (-s)) / 2
      + s * ∫ x in Ioi (N : ℝ), (⌊x⌋ + 1 / 2 - x) * (x : ℂ) ^ (-(s + 1))) := by
  simp_rw [riemannZeta0, div_cpow_eq_cpow_neg]; ring

-- move near `Real.differentiableAt_rpow_const_of_ne`
lemma Real.differentiableAt_cpow_const_of_ne (s : ℂ) {x : ℝ} (xpos : 0 < x) :
    DifferentiableAt ℝ (fun (x : ℝ) ↦ (x : ℂ) ^ s) x := by
  apply DifferentiableAt.comp_ofReal (e := fun z ↦ z ^ s)
  apply DifferentiableAt.cpow (by simp) (by simp) (by simp [xpos])

lemma Complex.one_div_cpow_eq {s : ℂ} {x : ℝ} (x_ne : x ≠ 0) :
    1 / (x : ℂ) ^ s = (x : ℂ) ^ (-s) := by
  refine (eq_one_div_of_mul_eq_one_left ?_).symm
  rw [← cpow_add _ _ <| mod_cast x_ne, neg_add_cancel, cpow_zero]

lemma sum_eq_int_deriv {φ : ℝ → ℂ} {a b : ℝ} (apos : 0 ≤ a) (a_lt_b : a < b)
    (φDiff : ∀ x ∈ [[a, b]], HasDerivAt φ (deriv φ x) x)
    (derivφCont : ContinuousOn (deriv φ) [[a, b]]) :
    ∑ n ∈ Finset.Ioc ⌊a⌋₊ ⌊b⌋₊, φ n =
      (∫ x in a..b, φ x) + (⌊b⌋₊ + 1 / 2 - b) * φ b - (⌊a⌋₊ + 1 / 2 - a) * φ a
        - ∫ x in a..b, (⌊x⌋ + 1 / 2 - x) * deriv φ x := by
  rw [uIcc_of_le a_lt_b.le] at φDiff
  convert sum_eq_integral_add_integral_deriv apos a_lt_b.le (fun t ht ↦ (φDiff t ht).differentiableAt) derivφCont using 1
  unfold B1
  push_cast
  suffices ∫ (x : ℝ) in a..b, (↑⌊x⌋ + 1 / 2 - ↑x) * deriv φ x = -∫ (t : ℝ) in a..b, deriv φ t * (↑t - ↑⌊t⌋₊ - 1 / 2) by
    rw [this]
    ring_nf!
  rw [← intervalIntegral.integral_neg]
  refine intervalIntegral.integral_congr fun x hx ↦ ?_
  rw [uIcc_of_le a_lt_b.le, mem_Icc] at hx
  rw [← Int.natCast_floor_eq_floor (by linarith)]
  norm_cast
  push_cast
  ring

lemma xpos_of_uIcc {a b : ℕ} (ha : a ∈ Ioo 0 b) {x : ℝ} (x_in : x ∈ [[(a : ℝ), b]]) :
    0 < x := by
  rw [uIcc_of_le (by exact_mod_cast ha.2.le), mem_Icc] at x_in
  linarith [(by exact_mod_cast ha.1 : (0 : ℝ) < a)]

lemma ZetaSum_aux1₁ {a b : ℕ} {s : ℂ} (s_ne_one : s ≠ 1) (ha : a ∈ Ioo 0 b) :
    (∫ (x : ℝ) in a..b, 1 / (x : ℂ) ^ s) =
    (b ^ (1 - s) - a ^ (1 - s)) / (1 - s) := by
  convert integral_cpow (a := a) (b := b) (r := -s) ?_ using 1
  · refine intervalIntegral.integral_congr fun x hx ↦ Complex.one_div_cpow_eq ?_
    exact (xpos_of_uIcc ha hx).ne'
  · norm_cast; ring_nf
  · right; refine ⟨(by grind), ?_⟩
    exact fun hx ↦ (lt_self_iff_false 0).mp <| xpos_of_uIcc ha hx

lemma ZetaSum_aux1φDiff {s : ℂ} {x : ℝ} (xpos : 0 < x) :
    HasDerivAt (fun (t : ℝ) ↦ 1 / (t : ℂ) ^ s) (deriv (fun (t : ℝ) ↦ 1 / (t : ℂ) ^ s) x) x := by
  exact hasDerivAt_deriv_iff.mpr <|
    DifferentiableAt.div (differentiableAt_const _)
      (Real.differentiableAt_cpow_const_of_ne s xpos) (by simp [cpow_eq_zero_iff, xpos.ne'])

lemma ZetaSum_aux1φderiv {s : ℂ} (s_ne_zero : s ≠ 0) {x : ℝ} (xpos : 0 < x) :
    deriv (fun (t : ℝ) ↦ 1 / (t : ℂ) ^ s) x = (fun (x : ℝ) ↦ -s * (x : ℂ) ^ (-(s + 1))) x := by
  let r := -s - 1
  have r_add1_ne_zero : r + 1 ≠ 0 := fun hr ↦ by simp [neg_ne_zero.mpr s_ne_zero, r] at hr
  have r_ne_neg1 : r ≠ -1 := fun hr ↦ (hr ▸ r_add1_ne_zero) <| by norm_num
  have hasDeriv := hasDerivAt_ofReal_cpow_const' xpos.ne' r_ne_neg1
  have := hasDeriv.deriv ▸ deriv_const_mul (-s) (hasDeriv).differentiableAt
  convert! this using 2
  · ext y
    by_cases y_zero : (y : ℂ) = 0
    · simp only [y_zero, ne_eq, s_ne_zero, not_false_eq_true, zero_cpow, div_zero,
      r_add1_ne_zero, zero_div, mul_zero]
    · have : (y : ℂ) ^ s ≠ 0 := fun hy ↦ y_zero ((cpow_eq_zero_iff _ _).mp hy).1
      simp only [one_div, sub_add_cancel, cpow_neg, neg_mul, r]
      field_simp
  · simp only [r]
    ring_nf

lemma ZetaSum_aux1derivφCont {s : ℂ} (s_ne_zero : s ≠ 0) {a b : ℕ} (ha : a ∈ Ioo 0 b) :
    ContinuousOn (deriv (fun (t : ℝ) ↦ 1 / (t : ℂ) ^ s)) [[a, b]] := by
  have : EqOn _ (fun (t : ℝ) ↦ -s * (t : ℂ) ^ (-(s + 1))) [[a, b]] :=
    fun x hx ↦ ZetaSum_aux1φderiv s_ne_zero <| xpos_of_uIcc ha hx
  refine continuous_ofReal.continuousOn.cpow_const ?_ |>.const_smul (c := -s) |>.congr this
  exact fun x hx ↦ ofReal_mem_slitPlane.mpr <| xpos_of_uIcc ha hx

lemma ZetaSum_aux1 {a b : ℕ} {s : ℂ} (s_ne_one : s ≠ 1) (s_ne_zero : s ≠ 0) (ha : a ∈ Ioo 0 b) :
    ∑ n ∈ Finset.Ioc a b, 1 / (n : ℂ) ^ s =
    (b ^ (1 - s) - a ^ (1 - s)) / (1 - s) + 1 / 2 * (1 / b ^ (s)) - 1 / 2 * (1 / a ^ s)
      + s * ∫ x in a..b, (⌊x⌋ + 1 / 2 - x) * (x : ℂ) ^ (-(s + 1)) := by
  let φ := fun (x : ℝ) ↦ 1 / (x : ℂ) ^ s
  let φ' := fun (x : ℝ) ↦ -s * (x : ℂ) ^ (-(s + 1))
  have xpos : ∀ x ∈ [[(a : ℝ), b]], 0 < x := fun x hx ↦ xpos_of_uIcc ha hx
  have φDiff : ∀ x ∈ [[(a : ℝ), b]], HasDerivAt φ (deriv φ x) x :=
    fun x hx ↦ ZetaSum_aux1φDiff (xpos x hx)
  have φderiv : ∀ x ∈ [[(a : ℝ), b]], deriv φ x = φ' x := by
    exact fun x hx ↦ ZetaSum_aux1φderiv s_ne_zero (xpos x hx)
  have derivφCont : ContinuousOn (deriv φ) [[a, b]] := ZetaSum_aux1derivφCont s_ne_zero ha
  convert sum_eq_int_deriv (by linarith) (by exact_mod_cast ha.2) φDiff derivφCont using 1
  · congr <;> simp only [Nat.floor_natCast]
  · rw [Nat.floor_natCast, Nat.floor_natCast, ← intervalIntegral.integral_const_mul]
    simp_rw [mul_div, ← mul_div, φ, ZetaSum_aux1₁ s_ne_one ha]
    conv => rhs; rw [sub_eq_add_neg]
    congr; any_goals norm_cast; simp only [one_div, add_sub_cancel_left]
    rw [← intervalIntegral.integral_neg, intervalIntegral.integral_congr]
    simp only [φ, one_div] at φderiv
    intro x hx; simp_rw [φderiv x hx, φ']; ring_nf

lemma ZetaSum_aux1_3 (x : ℝ) : ‖(⌊x⌋ + 1/2 - x)‖ ≤ 1/2 :=
  abs_le.mpr ⟨(by linarith [Int.lt_floor_add_one x]), (by linarith [Int.floor_le x])⟩

lemma Finset.Ioc_eq_Ico (M N : ℕ) : Finset.Ioc N M = Finset.Ico (N + 1) (M + 1) := by
  ext a; simp only [Finset.mem_Ioc, Finset.mem_Ico]; constructor <;> intro ⟨h₁, h₂⟩ <;> omega

lemma finsetSum_tendsto_tsum {N : ℕ} {f : ℕ → ℂ} (hf : Summable f) :
    Tendsto (fun (k : ℕ) ↦ ∑ n ∈ Finset.Ico N k, f n) atTop (𝓝 (∑' (n : ℕ), f (n + N))) := by
  have := Summable.hasSum_iff_tendsto_nat hf (m := ∑' (n : ℕ), f n) |>.mp hf.hasSum
  have const := tendsto_const_nhds (α := ℕ) (x := ∑ i ∈ Finset.range N, f i) (f := atTop)
  have := Filter.Tendsto.sub this const
  rw [← hf.sum_add_tsum_nat_add N, add_comm, add_sub_cancel_right] at this
  apply this.congr'
  filter_upwards [Filter.mem_atTop (N + 1)]
  intro M hM
  rw [Finset.sum_Ico_eq_sub]
  linarith

lemma Complex.cpow_tendsto {s : ℂ} (s_re_gt : 1 < s.re) :
    Tendsto (fun (x : ℕ) ↦ (x : ℂ) ^ (1 - s)) atTop (𝓝 0) := by
  have one_sub_s_re_ne : (1 - s).re ≠ 0 := by simp only [sub_re, one_re]; linarith
  rw [tendsto_zero_iff_norm_tendsto_zero]
  simp_rw [Complex.norm_natCast_cpow_of_re_ne_zero _ (one_sub_s_re_ne)]
  rw [(by simp only [sub_re, one_re, neg_sub] : (1 - s).re = - (s - 1).re)]
  apply (tendsto_rpow_neg_atTop _).comp tendsto_natCast_atTop_atTop; simp [s_re_gt]

lemma Complex.cpow_inv_tendsto {s : ℂ} (hs : 0 < s.re) :
    Tendsto (fun (x : ℕ) ↦ ((x : ℂ) ^ s)⁻¹) atTop (𝓝 0) := by
  rw [tendsto_zero_iff_norm_tendsto_zero]
  simp_rw [norm_inv, Complex.norm_natCast_cpow_of_re_ne_zero _ <| ne_of_gt hs]
  apply Filter.Tendsto.inv_tendsto_atTop
  exact (tendsto_rpow_atTop hs).comp tendsto_natCast_atTop_atTop

lemma ZetaSum_aux2a : ∃ C, ∀ (x : ℝ), ‖⌊x⌋ + 1 / 2 - x‖ ≤ C := by
  use 1 / 2; exact ZetaSum_aux1_3

lemma ZetaSum_aux3 {N : ℕ} {s : ℂ} (s_re_gt : 1 < s.re) :
    Tendsto (fun k ↦ ∑ n ∈ Finset.Ioc N k, 1 / (n : ℂ) ^ s) atTop
    (𝓝 (∑' (n : ℕ), 1 / (n + N + 1 : ℂ) ^ s)) := by
  let f := fun (n : ℕ) ↦ 1 / (n : ℂ) ^ s
  have hf := summable_one_div_nat_cpow.mpr s_re_gt
  simp_rw [Finset.Ioc_eq_Ico]
  convert finsetSum_tendsto_tsum (f := fun n ↦ f (n + 1)) (N := N) ?_ using 1
  · ext k
    rw [Finset.sum_Ico_add']
  · congr; ext n; simp only [one_div, Nat.cast_add, Nat.cast_one, f]
  · rwa [summable_nat_add_iff (k := 1)]

lemma integrableOn_of_Zeta0_fun {N : ℕ} (N_pos : 0 < N) {s : ℂ} (s_re_gt : 0 < s.re) :
    MeasureTheory.IntegrableOn (fun (x : ℝ) ↦ (⌊x⌋ + 1 / 2 - x) * (x : ℂ) ^ (-(s + 1))) (Ioi N)
    MeasureTheory.volume := by
  obtain ⟨c, hc⟩ := ZetaSum_aux2a
  apply MeasureTheory.Integrable.bdd_mul (c := c) ?_ ?_
  · apply MeasureTheory.ae_of_all
    convert hc; simp only [← Complex.norm_real]; simp
  · apply integrableOn_Ioi_cpow_iff (by positivity) |>.mpr (by simp [s_re_gt])
  · refine Measurable.add ?_ measurable_const |>.sub (by fun_prop) |>.aestronglyMeasurable
    exact Measurable.comp (by exact fun _ _ ↦ trivial) Int.measurable_floor

lemma ZetaSum_aux2 {N : ℕ} (N_pos : 0 < N) {s : ℂ} (s_re_gt : 1 < s.re) :
    ∑' (n : ℕ), 1 / (n + N + 1 : ℂ) ^ s =
    (- N ^ (1 - s)) / (1 - s) - N ^ (-s) / 2
      + s * ∫ x in Ioi (N : ℝ), (⌊x⌋ + 1 / 2 - x) * (x : ℂ) ^ (-(s + 1)) := by
  have s_ne_zero : s ≠ 0 := fun hs ↦ by linarith [zero_re ▸ hs ▸ s_re_gt]
  have s_ne_one : s ≠ 1 := fun hs ↦ (lt_self_iff_false _).mp <| one_re ▸ hs ▸ s_re_gt
  apply tendsto_nhds_unique (X := ℂ) (Y := ℕ) (l := atTop)
    (f := fun k ↦ ((k : ℂ) ^ (1 - s) - (N : ℂ) ^ (1 - s)) / (1 - s) +
      1 / 2 * (1 / ↑k ^ s) - 1 / 2 * (1 / ↑N ^ s)
      + s * ∫ (x : ℝ) in (N : ℝ)..k, (⌊x⌋ + 1 / 2 - x) * (x : ℂ) ^ (-(s + 1)))
    (b := (- N ^ (1 - s)) / (1 - s) - N ^ (-s) / 2
      + s * ∫ x in Ioi (N : ℝ), (⌊x⌋ + 1 / 2 - x) * (x : ℂ) ^ (-(s + 1)))
  · apply Filter.Tendsto.congr'
      (f₁ := fun (k : ℕ) ↦ ∑ n ∈ Finset.Ioc N k, 1 / (n : ℂ) ^ s) (l₁ := atTop)
    · apply Filter.eventually_atTop.mpr
      use N + 1
      intro k hk
      exact ZetaSum_aux1 (a := N) (b := k) s_ne_one s_ne_zero ⟨N_pos, hk⟩
    · exact ZetaSum_aux3 s_re_gt
  · apply (Tendsto.sub ?_ ?_).add (Tendsto.const_mul _ ?_)
    · rw [(by ring : -↑N ^ (1 - s) / (1 - s) = (0 - ↑N ^ (1 - s)) / (1 - s) + 0)]
      apply Complex.cpow_tendsto s_re_gt |>.sub_const _ |>.div_const _ |>.add
      simp_rw [mul_comm_div, one_mul, one_div, (by congr; ring : 𝓝 (0 : ℂ) = 𝓝 ((0 : ℂ) / 2))]
      apply Tendsto.div_const <| Complex.cpow_inv_tendsto (by positivity)
    · simp_rw [mul_comm_div, one_mul, one_div, cpow_neg]; exact tendsto_const_nhds
    · exact MeasureTheory.intervalIntegral_tendsto_integral_Ioi (a := N)
        (b := (fun (n : ℕ) ↦ (n : ℝ)))
        (integrableOn_of_Zeta0_fun N_pos <| by positivity) tendsto_natCast_atTop_atTop

lemma isOpen_aux : IsOpen {z : ℂ | z ≠ 1 ∧ 0 < z.re} := by
  refine IsOpen.inter isOpen_ne ?_
  exact isOpen_lt (g := fun (z : ℂ) ↦ z.re) (by continuity) (by continuity)

open MeasureTheory in
lemma integrable_log_over_pow {r : ℝ} (rneg : r < 0) {N : ℕ} (Npos : 0 < N) :
    IntegrableOn (fun (x : ℝ) ↦ ‖x ^ (r - 1)‖ * ‖Real.log x‖) <| Ioi N := by
  apply IntegrableOn.mono_set (hst := Set.Ioi_subset_Ici <| le_refl (N : ℝ))
  apply LocallyIntegrableOn.integrableOn_of_isBigO_atTop (g := fun x ↦ x ^ (r / 2 - 1))
  · apply ContinuousOn.abs ?_ |>.mul ?_ |>.locallyIntegrableOn (by simp)
    · apply ContinuousOn.rpow (by fun_prop) (by fun_prop)
      intro x hx; left; contrapose! Npos with h; exact_mod_cast h ▸ mem_Ici.mp hx
    · apply continuous_id.continuousOn.log ?_ |>.abs
      intro x hx; simp only [id_eq]; contrapose! Npos with h; exact_mod_cast h ▸ mem_Ici.mp hx
  · have := isLittleO_log_rpow_atTop (r := -r / 2) (by linarith) |>.isBigO
    rw [Asymptotics.isBigO_iff_eventually, Filter.eventually_atTop] at this
    obtain ⟨C, hC⟩ := this
    have hh := hC C (by simp)
    rw [Asymptotics.isBigO_atTop_iff_eventually_exists]
    have := Filter.eventually_atTop.mp hh
    obtain ⟨x₀, hx₀ ⟩ := this
    filter_upwards [hh, Filter.mem_atTop x₀, Filter.mem_atTop 1]
    intro x hx x_gt x_pos
    use C
    intro y hy
    simp only [norm_mul, Real.norm_eq_abs, _root_.abs_abs]
    simp only [Real.norm_eq_abs] at hx
    have y_pos : 0 < y := by linarith
    have : y ^ (r / 2 - 1) = y ^ (r - 1) * y ^ (-r / 2) := by
      rw [← Real.rpow_add y_pos]; ring_nf
    rw [this, abs_mul]
    have y_gt : y ≥ x₀ := by linarith
    have := hx₀ y y_gt
    simp only [Real.norm_eq_abs] at this
    rw [← mul_assoc, mul_comm C, mul_assoc]
    exact mul_le_mul_of_nonneg_left (hbc := this) (a := |y ^ (r - 1)|) (ha := by simp)
  · have := integrableOn_Ioi_rpow_iff (s := r / 2 - 1) (t := N) (by simp [Npos]) |>.mpr
      (by linarith [rneg])
    exact integrableOn_Ioi_iff_integrableAtFilter_atTop_nhdsWithin.mp this |>.1

open MeasureTheory in
lemma integrableOn_of_Zeta0_fun_log {N : ℕ} (Npos : 0 < N) {s : ℂ} (s_re_gt : 0 < s.re) :
    IntegrableOn (fun (x : ℝ) ↦ (⌊x⌋ + 1 / 2 - x) * (x : ℂ) ^ (-(s + 1)) * (-Real.log x)) (Ioi N)
    volume := by
  simp_rw [mul_assoc]
  obtain ⟨c, hc⟩ := ZetaSum_aux2a
  apply Integrable.bdd_mul (c := c) ?_ ?_ ?_
  · simp only [neg_add_rev, mul_neg, add_comm, ← sub_eq_add_neg]
    apply integrable_norm_iff ?_ |>.mp ?_ |>.neg
    · apply ContinuousOn.mul ?_ ?_ |>.aestronglyMeasurable (by simp)
      · intro x hx
        apply ContinuousWithinAt.cpow ?_ continuous_const.continuousWithinAt ?_
        · exact RCLike.continuous_ofReal.continuousWithinAt
        · simp only [ofReal_mem_slitPlane]; linarith [mem_Ioi.mp hx]
      · apply RCLike.continuous_ofReal.continuousOn.comp ?_ (mapsTo_image _ _)
        refine continuous_id.continuousOn.log ?_
        intro x hx; simp only [id_eq]; linarith [mem_Ioi.mp hx]
    · simp only [norm_mul, norm_real]
      have := integrable_log_over_pow (r := -s.re) (by linarith) Npos
      apply IntegrableOn.congr_fun this ?_ (by simp)
      intro x hx
      simp only [mul_eq_mul_right_iff, norm_eq_zero, Real.log_eq_zero]
      left
      have xpos : 0 < x := by linarith [mem_Ioi.mp hx]
      simp [norm_cpow_eq_rpow_re_of_pos xpos, Real.abs_rpow_of_nonneg xpos.le,
        abs_eq_self.mpr xpos.le]
  · apply Measurable.add ?_ measurable_const |>.sub (by fun_prop) |>.aestronglyMeasurable
    exact Measurable.comp (fun _ _ ↦ trivial) Int.measurable_floor
  · apply MeasureTheory.ae_of_all
    convert hc with _ x; simp only [← Complex.norm_real]; simp

open MeasureTheory in
lemma hasDerivAt_Zeta0Integral {N : ℕ} (Npos : 0 < N) {s : ℂ} (hs : s ∈ {s | 0 < s.re}) :
  HasDerivAt (fun z ↦ ∫ x in Ioi (N : ℝ), (⌊x⌋ + 1 / 2 - x) * (x : ℂ) ^ (-z - 1))
    (∫ x in Ioi (N : ℝ), (⌊x⌋ + 1 / 2 - x) * (x : ℂ) ^ (- s - 1) * (- Real.log x)) s := by
  simp only [mem_ofPred_eq] at hs
  set f : ℝ → ℂ := fun x ↦ (⌊x⌋ : ℂ) + 1 / 2 - x
  set F : ℂ → ℝ → ℂ := fun s x ↦ (x : ℂ) ^ (- s - 1) * f x
  set F' : ℂ → ℝ → ℂ := fun s x ↦ (x : ℂ) ^ (- s - 1) * (- Real.log x) * f x
  set ε := s.re / 2
  have ε_pos : 0 < ε := by aesop
  set bound : ℝ → ℝ := fun x ↦ |x ^ (- s.re / 2 - 1)| * |Real.log x|
  let μ : Measure ℝ := volume.restrict (Ioi (N : ℝ))
  have hF_meas : ∀ᶠ (z : ℂ) in 𝓝 s, AEStronglyMeasurable (F z) μ := by
    have : {z : ℂ | 0 < z.re} ∈ 𝓝 s := by
      rw [mem_nhds_iff]
      refine ⟨{z | 0 < z.re}, fun ⦃a⦄ a ↦ a, isOpen_lt continuous_const Complex.continuous_re, hs⟩
    filter_upwards [this] with z hz
    convert! integrableOn_of_Zeta0_fun Npos hz |>.aestronglyMeasurable using 1
    simp only [F, f]; ext x; ring_nf
  have hF_int : Integrable (F s) μ := by
    convert! integrableOn_of_Zeta0_fun Npos hs |>.integrable using 1
    simp only [F, f]; ext x; ring_nf
  have hF'_meas : AEStronglyMeasurable (F' s) μ := by
    convert! integrableOn_of_Zeta0_fun_log Npos hs |>.aestronglyMeasurable using 1
    simp only [F', f]; ext x; ring_nf
  have IoiSubIoi1 : (Ioi (N : ℝ)) ⊆ {x | 1 < x} :=
      fun x hx ↦ lt_of_le_of_lt (by simp only [Nat.one_le_cast]; omega) <| mem_Ioi.mp hx
  have measSetIoi1 : MeasurableSet {x : ℝ | 1 < x} := (isOpen_lt' 1).measurableSet
  have h_bound1 :
    ∀ᵐ (x : ℝ) ∂volume.restrict {x | 1 < x}, ∀ z ∈ Metric.ball s ε, ‖F' z x‖ ≤ bound x := by
    filter_upwards [self_mem_ae_restrict measSetIoi1] with x hx
    intro z hz
    simp only [F', f, bound]
    calc _ = ‖(x : ℂ) ^ (-z - 1)‖ * ‖-(Real.log x)‖ * ‖(⌊x⌋ + 1 / 2 - x)‖ := by
            simp only [mul_neg, one_div, neg_mul, norm_neg, norm_mul, norm_real, Real.norm_eq_abs,
              ← (by simp : (((⌊x⌋ + 2⁻¹ - x) : ℝ) : ℂ) = (⌊x⌋ : ℂ) + 2⁻¹ - ↑x),
              Complex.norm_real]
         _ = ‖x ^ (-z.re - 1)‖ * ‖-(Real.log x)‖ * ‖(⌊x⌋ + 1 / 2 - x)‖ := ?_
         _ = |x ^ (-z.re - 1)| * |(Real.log x)| * |(⌊x⌋ + 1 / 2 - x)| := by simp
         _ ≤ _ := ?_
    · congr! 2
      simp only [Real.norm_eq_abs, norm_cpow_eq_rpow_re_of_pos (by linarith),
        sub_re, neg_re, one_re]
      apply abs_eq_self.mpr ?_ |>.symm
      positivity
    · rw [mul_comm, ← mul_assoc]
      apply mul_le_mul_of_nonneg_right ?_ <| abs_nonneg _
      simp only [Metric.mem_ball, ε, Complex.dist_eq] at hz
      apply le_trans (b := 1 * |x ^ (-z.re - 1)|)
      · apply mul_le_mul_of_nonneg_right (le_trans (ZetaSum_aux1_3 _) (by norm_num)) <| abs_nonneg _
      · simp_rw [one_mul, Real.abs_rpow_of_nonneg (by linarith : 0 ≤ x)]
        apply Real.rpow_le_rpow_of_exponent_le <| le_abs.mpr (by left; exact hx.le)
        have := abs_le.mp <| le_trans (abs_re_le_norm (z-s)) hz.le
        simp only [sub_re, neg_le_sub_iff_le_add, tsub_le_iff_right] at this
        linarith [this.1]
  have h_bound : ∀ᵐ x ∂μ, ∀ z ∈ Metric.ball s ε, ‖F' z x‖ ≤ bound x := by
    apply ae_restrict_of_ae_restrict_of_subset IoiSubIoi1
    exact h_bound1
  have bound_integrable : Integrable bound μ := by
    simp only [bound]
    convert! integrable_log_over_pow (r := -s.re / 2) (by linarith) Npos using 0
  have h_diff : ∀ᵐ x ∂μ, ∀ z ∈ Metric.ball s ε, HasDerivAt (fun w ↦ F w x) (F' z x) z := by
    simp only [F, F', f]
    apply ae_restrict_of_ae_restrict_of_subset IoiSubIoi1
    filter_upwards [h_bound1, self_mem_ae_restrict measSetIoi1] with x _ one_lt_x
    intro z hz
    convert! HasDerivAt.mul_const (c := fun (w : ℂ) ↦ (x : ℂ) ^ (-w-1))
      (c' := (x : ℂ) ^ (-z-1) * -Real.log x) (d := (⌊x⌋ : ℝ) + 1 / 2 - x) ?_ using 1
    convert! HasDerivAt.comp (h := fun w ↦ -w-1) (h' := -1) (h₂ := fun w ↦ x ^ w)
      (h₂' := x ^ (-z-1) * Real.log x) (x := z) ?_ ?_ using 0
    · simp only [mul_neg, mul_one]; congr! 2
    · convert! HasDerivAt.const_cpow (c := (x : ℂ)) (f := fun w ↦ w) (f' := 1) (x := -z-1)
        (hasDerivAt_id _) ?_ using 1
      · simp only [mul_one, mul_eq_mul_left_iff, cpow_eq_zero_iff, ofReal_eq_zero, ne_eq]
        left
        rw [Complex.ofReal_log]
        linarith
      · right
        intro h
        simp only [Metric.mem_ball, ε, Complex.dist_eq,
          neg_eq_iff_eq_neg.mp <| sub_eq_zero.mp h] at hz
        have := (abs_le.mp <| le_trans (abs_re_le_norm (-1-s)) hz.le).1
        simp only [sub_re, neg_re, one_re, neg_le_sub_iff_le_add, le_neg_add_iff_add_le] at this
        linarith
    · apply hasDerivAt_id _ |>.neg |>.sub_const
  convert! (hasDerivAt_integral_of_dominated_loc_of_deriv_le (F := F) (F' := F') (x₀ := s)
    (s := Metric.ball s ε) (bound := bound) (μ := μ) (Metric.ball_mem_nhds s ε_pos)
    hF_meas hF_int hF'_meas h_bound bound_integrable h_diff).2 using 3
  · ext a; simp only [one_div, F, f]; ring_nf
  · simp only [one_div, mul_neg, neg_mul, neg_inj, F', f]; ring_nf

noncomputable def ζ₀' (N : ℕ) (s : ℂ) : ℂ :=
    ∑ n ∈ Finset.range (N + 1), -1 / (n : ℂ) ^ s * Real.log n +
    (-N ^ (1 - s) / (1 - s) ^ 2 + Real.log N * N ^ (1 - s) / (1 - s)) +
    Real.log N * N ^ (-s) / 2 +
    (1 * (∫ x in Ioi (N : ℝ), (⌊x⌋ + 1 / 2 - x) * (x : ℂ) ^ (- s - 1)) +
    s * ∫ x in Ioi (N : ℝ), (⌊x⌋ + 1 / 2 - x) * (x : ℂ) ^ (- s - 1) * (- Real.log x))

lemma HasDerivAt_neg_cpow_over2 {N : ℕ} (Npos : 0 < N) (s : ℂ) :
    HasDerivAt (fun x : ℂ ↦ -(N : ℂ) ^ (-x) / 2) (-((- Real.log N) * (N : ℂ) ^ (-s)) / 2) s := by
  convert! hasDerivAt_neg' s |>.const_cpow (c := N) (by aesop) |>.neg |>.div_const _ using 1
  simp [mul_comm]

lemma HasDerivAt_cpow_over_var (N : ℕ) {z : ℂ} (z_ne_zero : z ≠ 0) :
    HasDerivAt (fun z ↦ -(N : ℂ) ^ z / z)
      (((N : ℂ) ^ z / z ^ 2) - (Real.log N * N ^ z / z)) z := by
  simp_rw [div_eq_mul_inv]
  convert! HasDerivAt.mul (c := fun z ↦ - (N : ℂ) ^ z) (d := fun z ↦ z⁻¹)
    (c' := - (N : ℂ) ^ z * Real.log N)
    (d' := - (z ^ 2)⁻¹) ?_ ?_ using 1
  · simp only [natCast_log, neg_mul, mul_neg, neg_neg]
    ring_nf
  · simp only [natCast_log, neg_mul]
    apply HasDerivAt.neg
    convert! HasDerivAt.const_cpow (c := (N : ℂ)) (f := id) (f' := 1) (x := z) (hasDerivAt_id z)
      (by simp [z_ne_zero]) using 1
    simp only [id_eq, mul_one]
  · exact hasDerivAt_inv z_ne_zero

lemma HasDerivAtZeta0 {N : ℕ} (Npos : 0 < N) {s : ℂ} (reS_pos : 0 < s.re) (s_ne_one : s ≠ 1) :
    HasDerivAt (riemannZeta0 N) (ζ₀' N s) s := by
  unfold riemannZeta0 ζ₀'
  apply HasDerivAt.fun_sum ?_ |>.add ?_ |>.add ?_ |>.add ?_
  · intro n _
    convert! hasDerivAt_neg' s |>.const_cpow (c := n) (by aesop) using 1
    all_goals (ring_nf; simp [cpow_neg])
  · convert! HasDerivAt.comp (h₂ := fun z ↦ -(N : ℂ) ^ z / z) (h := fun z ↦ 1 - z) (h' := -1)
      (h₂' := ((N : ℂ) ^ (1 - s) / (1 - s) ^ 2 - Real.log (N : ℝ) * (N : ℂ) ^ (1 - s) / (1 - s)))
      (x := s) ?_ ?_ using 1
    · ring_nf
    · exact HasDerivAt_cpow_over_var N (by rw [sub_ne_zero]; exact s_ne_one.symm)
    · convert! hasDerivAt_const s _ |>.sub (hasDerivAt_id _) using 1; simp
  · convert! HasDerivAt_neg_cpow_over2 Npos s using 1; simp only [natCast_log, neg_mul, neg_neg]
  · simp_rw [div_cpow_eq_cpow_neg, neg_add, ← sub_eq_add_neg]
    convert! hasDerivAt_id s |>.mul <| hasDerivAt_Zeta0Integral Npos reS_pos using 1

lemma HolomorphicOn_riemannZeta0 {N : ℕ} (N_pos : 0 < N) :
    DifferentiableOn ℂ (riemannZeta0 N) {s : ℂ | s ≠ 1 ∧ 0 < s.re} :=
  fun _ ⟨hs₁, hs₂⟩ ↦ (HasDerivAtZeta0 N_pos hs₂ hs₁).differentiableAt.differentiableWithinAt

-- MOVE TO MATHLIB near `differentiableAt_riemannZeta`
lemma HolomorphicOn_riemannZeta :
    DifferentiableOn ℂ riemannZeta {s : ℂ | s ≠ 1} := by
  intro z hz
  simp only [mem_ofPred_eq] at hz
  exact (differentiableAt_riemannZeta hz).differentiableWithinAt

lemma isPathConnected_aux : IsPathConnected {z : ℂ | z ≠ 1 ∧ 0 < z.re} := by
  use (2 : ℂ)
  constructor
  · simp
  intro w hw; simp only [ne_eq, mem_ofPred_eq] at hw
  by_cases w_im : w.im = 0
  · apply JoinedIn.trans (y := 1 + I)
    · let f : ℝ → ℂ := fun t ↦ (1 + I) * t + 2 * (1 - t)
      have cont : Continuous f := by continuity
      apply JoinedIn.ofLine cont.continuousOn (by simp [f]) (by simp [f])
      simp only [unitInterval, ne_eq, image_subset_iff, preimage_ofPred_eq, add_re, mul_re, one_re,
        I_re, add_zero, ofReal_re, one_mul, add_im, one_im, I_im, zero_add, ofReal_im, mul_zero,
        sub_zero, re_ofNat, sub_re, im_ofNat, sub_im, sub_self, f]
      intro x hx; simp only [mem_Icc] at hx
      refine ⟨?_, by linarith⟩
      intro h
      rw [Complex.ext_iff] at h; simp [(by apply And.right; simpa [w_im] using h : x = 0)] at h
    · let f : ℝ → ℂ := fun t ↦ w * t + (1 + I) * (1 - t)
      have cont : Continuous f := by continuity
      apply JoinedIn.ofLine cont.continuousOn (by simp [f]) (by simp [f])
      simp only [unitInterval, ne_eq, image_subset_iff, preimage_ofPred_eq, add_re, mul_re,
        ofReal_re, ofReal_im, mul_zero, sub_zero, one_re, I_re, add_zero, sub_re, one_mul, add_im,
        one_im, I_im, zero_add, sub_im, sub_self, f]
      intro x hx; simp only [mem_Icc] at hx
      simp only [mem_ofPred_eq]
      constructor
      · intro h
        refine hw.1 ?_
        rw [Complex.ext_iff] at h
        have : x = 1 := by linarith [(by apply And.right; simpa [w_im] using h : 1 - x = 0)]
        rw [Complex.ext_iff, one_re, one_im]; exact ⟨by simpa [this, w_im] using h, w_im⟩
      · by_cases hxx : x = 0
        · simp only [hxx]; linarith
        · have : 0 < x := lt_of_le_of_ne hx.1 (Ne.symm hxx)
          have : 0 ≤ 1 - x := by linarith
          have := hw.2
          positivity
  · let f : ℝ → ℂ := fun t ↦ w * t + 2 * (1 - t)
    have cont : Continuous f := by continuity
    apply JoinedIn.ofLine cont.continuousOn (by simp [f]) (by simp [f])
    simp only [unitInterval, ne_eq, image_subset_iff, preimage_ofPred_eq, add_re, mul_re, ofReal_re,
      ofReal_im, mul_zero, sub_zero, re_ofNat, sub_re, one_re, im_ofNat, sub_im, one_im, sub_self,
      f]
    intro x hx; simp only [mem_Icc] at hx
    constructor
    · intro h
      rw [Complex.ext_iff] at h;
      simp [(by apply And.right; simpa [w_im] using h : x = 0)] at h
    · by_cases hxx : x = 0
      · simp only [hxx]; linarith
      · have : 0 < x := lt_of_le_of_ne hx.1 (Ne.symm hxx)
        have : 0 ≤ 1 - x := by linarith
        have := hw.2
        positivity

lemma Zeta0EqZeta {N : ℕ} (N_pos : 0 < N) {s : ℂ} (reS_pos : 0 < s.re) (s_ne_one : s ≠ 1) :
    riemannZeta0 N s = riemannZeta s := by
  let f := riemannZeta
  let g := riemannZeta0 N
  let U := {z : ℂ | z ≠ 1 ∧ 0 < z.re}
  have f_an : AnalyticOnNhd ℂ f U := by
    apply (HolomorphicOn_riemannZeta.analyticOnNhd isOpen_ne).mono
    simp only [ne_eq, ofPred_subset_ofPred, and_imp, U]
    exact fun a ha _ ↦ ha
  have g_an : AnalyticOnNhd ℂ g U := (HolomorphicOn_riemannZeta0 N_pos).analyticOnNhd isOpen_aux
  have preconU : IsPreconnected U := by
    apply IsConnected.isPreconnected
    apply (IsOpen.isConnected_iff_isPathConnected isOpen_aux).mpr isPathConnected_aux
  have h2 : (2 : ℂ) ∈ U := by simp [U]
  have s_mem : s ∈ U := by simp [U, reS_pos, s_ne_one]
  convert (AnalyticOnNhd.eqOn_of_preconnected_of_eventuallyEq f_an g_an preconU h2 ?_ s_mem).symm
  have u_mem : {z : ℂ | 1 < z.re} ∈ 𝓝 (2 : ℂ) := by
    apply mem_nhds_iff.mpr
    use {z : ℂ | 1 < z.re}
    simp only [ofPred_subset_ofPred, imp_self, forall_const, mem_ofPred_eq, re_ofNat,
      Nat.one_lt_ofNat, and_true, true_and]
    exact isOpen_lt (by continuity) (by continuity)
  filter_upwards [u_mem]
  intro z hz
  simp only [f,g, zeta_eq_tsum_one_div_nat_cpow hz, riemannZeta0_apply]
  nth_rewrite 2 [neg_div]
  rw [← sub_eq_add_neg, ← ZetaSum_aux2 N_pos hz,
    ← (summable_one_div_nat_cpow.mpr hz).sum_add_tsum_nat_add (N + 1)]
  norm_cast

end

end CubicZetaGrowth

end

section

namespace CubicEulerFourierTail

open Set Filter MeasureTheory Complex
open scoped Interval

noncomputable def phase (k : ℤ) (t x : ℝ) := 2*Real.pi*k*x-t*Real.log x
noncomputable def rate (k : ℤ) (t x : ℝ) := 2*Real.pi*k-t/x
noncomputable def mode (k : ℤ) (t x : ℝ) : ℂ := Complex.exp (I*(phase k t x : ℝ))
noncomputable def amp (x : ℝ) : ℝ := x^(-5/2 : ℝ)
noncomputable def aux (k : ℤ) (t x : ℝ) : ℝ := amp x / rate k t x
noncomputable def err (k : ℤ) (t x : ℝ) : ℝ :=
  ((-5/2 : ℝ)*x^(-7/2 : ℝ))/rate k t x - amp x*(t/x^2)/(rate k t x)^2

private theorem rate_bound {k : ℤ} (hk : k ≠ 0) {t x : ℝ}
    (hx : 0 < x) (ht : 0 ≤ t) (htx : t ≤ x) : 1 ≤ |rate k t x| := by
  have hk₁ : (1 : ℝ) ≤ |(k : ℝ)| := by exact_mod_cast (Int.one_le_abs hk)
  have hπ : 2 ≤ 2*Real.pi := by linarith [Real.pi_gt_three]
  have hq : t/x ≤ 1 := (div_le_one hx).2 htx
  have hq₀ : 0 ≤ t/x := div_nonneg ht hx.le
  have h := abs_add_le (2*Real.pi*(k:ℝ)-t/x) (t/x)
  rw [sub_add_cancel, abs_mul, abs_of_nonneg (by positivity : 0 ≤ 2*Real.pi), abs_of_nonneg hq₀] at h
  have h₂ : (2:ℝ) ≤ 2*Real.pi*|(k:ℝ)| := by nlinarith [mul_nonneg (sub_nonneg.mpr hπ) (sub_nonneg.mpr hk₁)]
  exact show 1 ≤ |2*Real.pi*(k:ℝ)-t/x| by linarith

@[simp] theorem norm_mode (k : ℤ) (t x : ℝ) : ‖mode k t x‖ = 1 := by
  rw [mode,Complex.norm_exp]
  simp [Complex.mul_re]

private theorem aux_deriv {k : ℤ} {t x : ℝ} (hx : 0 < x) (hr : rate k t x ≠ 0) :
    HasDerivAt (aux k t) (err k t x) x := by
  have hA : HasDerivAt amp ((-5/2 : ℝ)*x^(-7/2 : ℝ)) x := by
    change HasDerivAt (fun y : ℝ => y^(-5/2 : ℝ)) _ x
    simpa only [show (-5/2 : ℝ)-1 = -7/2 by norm_num] using
      Real.hasDerivAt_rpow_const (x := x) (p := (-5/2 : ℝ)) (Or.inl hx.ne')
  have hr' : HasDerivAt (rate k t) (t/x^2) x := by
    have h := ((hasDerivAt_inv hx.ne').const_mul t).const_sub (2*Real.pi*(k:ℝ))
    change HasDerivAt (fun y : ℝ => 2*Real.pi*k-t/y) _ x
    simpa [div_eq_mul_inv, Pi.sub_apply] using h
  have he : (((-5/2 : ℝ)*x^(-7/2 : ℝ))*rate k t x-amp x*(t/x^2))/(rate k t x)^2 = err k t x := by
    unfold err
    field_simp
  change HasDerivAt (fun y => amp y / rate k t y) _ x
  rw [←he]
  exact hA.div hr' hr

private theorem mode_deriv {k : ℤ} {t x : ℝ} (hx : 0 < x) :
    HasDerivAt (mode k t) (I*(rate k t x : ℝ)*mode k t x) x := by
  have h := ((hasDerivAt_id x).const_mul (2*Real.pi*(k:ℝ))).sub
    ((Real.hasDerivAt_log hx.ne').const_mul t)
  have hd : HasDerivAt (phase k t) (rate k t x) x := by
    change HasDerivAt (fun y : ℝ => 2*Real.pi*k*y-t*Real.log y) _ x
    change HasDerivAt ((fun y : ℝ => 2*Real.pi*↑k*y) - fun y : ℝ => t*Real.log y) _ x
    change HasDerivAt _ (2*Real.pi*(k:ℝ)-t/x) x
    simpa only [div_eq_mul_inv, mul_one, id_eq] using h
  change HasDerivAt (fun y : ℝ => Complex.exp (I*(phase k t y : ℝ))) _ x
  simpa only [mode,mul_comm] using (hd.ofReal_comp.const_mul I).cexp

private theorem abs_aux_le {k : ℤ} (hk : k ≠ 0) {t x : ℝ} (hx : 0 < x)
    (ht : 0 ≤ t) (htx : t ≤ x) : |aux k t x| ≤ amp x := by
  rw [aux,abs_div,abs_of_nonneg (by unfold amp; positivity)]
  exact (div_le_iff₀ (by linarith [rate_bound hk hx ht htx])).2
    (le_mul_of_one_le_right (by unfold amp; positivity) (rate_bound hk hx ht htx))

private theorem abs_err_le {k : ℤ} (hk : k ≠ 0) {t x : ℝ} (hx : 0 < x)
    (ht : 0 ≤ t) (htx : t ≤ x) : |err k t x| ≤ (7/2 : ℝ)*x^(-7/2 : ℝ) := by
  have hr := rate_bound hk hx ht htx
  have hr₀ : 0 < |rate k t x| := by linarith
  have hs : (1 : ℝ) ≤ |rate k t x|^2 := one_le_pow₀ hr
  have hnon : 0 ≤ x^(-7/2 : ℝ) := by positivity
  have hfrac : amp x*(t/x^2) ≤ x^(-7/2 : ℝ) := by
    calc
      _ ≤ amp x*(x/x^2) := mul_le_mul_of_nonneg_left
        (div_le_div_of_nonneg_right htx (sq_nonneg _)) (by unfold amp; positivity)
      _ = _ := by
        rw [show x/x^2 = x^(-1 : ℝ) by rw [Real.rpow_neg_one]; field_simp]
        rw [amp, ← Real.rpow_add hx, show (-5/2 : ℝ)+ -1 = -7/2 by norm_num]
  change |((-5/2 : ℝ)*x^(-7/2 : ℝ))/rate k t x - amp x*(t/x^2)/(rate k t x)^2| ≤ _
  refine (abs_sub _ _).trans ?_
  simp only [abs_div,abs_mul,abs_pow,abs_of_nonneg hnon,
    show |(-5/2 : ℝ)| = 5/2 by norm_num]
  have ht₀ : 0 ≤ t/x^2 := by positivity
  rw [abs_of_nonneg (show 0 ≤ amp x by unfold amp; positivity),abs_of_nonneg ht, abs_of_pos hx, ← abs_pow]
  rw [abs_of_nonneg (sq_nonneg (rate k t x))]
  have h₁ : (5/2 : ℝ)*x^(-7/2 : ℝ)/|rate k t x| ≤ (5/2 : ℝ)*x^(-7/2 : ℝ) :=
    (div_le_iff₀ hr₀).2 (le_mul_of_one_le_right (by positivity) hr)
  have h₂ : amp x*(t/x^2)/(rate k t x)^2 ≤ x^(-7/2 : ℝ) := by
    have hs' : (1 : ℝ) ≤ (rate k t x)^2 := by simpa only [sq_abs] using hs
    exact (div_le_iff₀ (by linarith)).2 (hfrac.trans (le_mul_of_one_le_right hnon hs'))
  linarith

/-- The Fourier mode of the Euler remainder gains one power of the cutoff.
The bound is uniform in the nonzero Fourier index. -/
theorem norm_integral_mode_tail {k : ℤ} (hk : k ≠ 0) {t N : ℝ} (hN : 1 ≤ N)
    (ht : 0 ≤ t) (htN : t ≤ N) :
    ‖∫ x in Ioi N, (amp x : ℂ)*mode k t x‖ ≤ 4*amp N := by
  have hN₀ : 0 < N := by linarith
  let g (x : ℝ) := (aux k t x : ℂ)*mode k t x
  let A (x : ℝ) := (amp x : ℂ)*mode k t x
  let e (x : ℝ) := (err k t x : ℂ)*mode k t x
  have hr {x : ℝ} (hx : N ≤ x) : rate k t x ≠ 0 := by
    have hh := rate_bound hk (hN₀.trans_le hx) ht (htN.trans hx)
    exact abs_pos.mp (by linarith)
  have hg {x : ℝ} (hx : N ≤ x) : HasDerivAt g (e x+I*A x) x := by
    have h := (aux_deriv (hN₀.trans_le hx) (hr hx)).ofReal_comp.mul (mode_deriv (k := k) (t := t) (hN₀.trans_le hx))
    change HasDerivAt (fun y : ℝ => (aux k t y : ℂ)*mode k t y) _ x
    have he : (e x+I*A x) = (err k t x : ℂ)*mode k t x +
        (aux k t x : ℂ)*(I*(rate k t x : ℝ)*mode k t x) := by
      dsimp [A,e,aux]
      push_cast
      have hh : (rate k t x : ℂ) ≠ 0 := ofReal_ne_zero.mpr (hr hx)
      field_simp
    rw [he]
    exact h
  have hA : ContinuousOn A (Ici N) := by
    apply ContinuousOn.mul
    · exact (continuous_ofReal.comp_continuousOn (continuousOn_id.rpow_const
        (fun x hx => Or.inl (hN₀.trans_le hx).ne')))
    · exact fun _ hx => (mode_deriv (k := k) (t := t) (hN₀.trans_le hx)).continuousAt.continuousWithinAt
  have hE : ContinuousOn e (Ici N) := by
    have hh : ContinuousOn (err k t) (Ici N) := by
      have hp (x : ℝ) (hx : x ∈ Ici N) : 0 < x := hN₀.trans_le hx
      have hpow (p : ℝ) : ContinuousOn (fun x : ℝ => x^p) (Ici N) :=
        continuousOn_id.rpow_const (fun x hx => Or.inl (hp x hx).ne')
      have hrcont : ContinuousOn (rate k t) (Ici N) :=
        continuousOn_const.sub (continuousOn_const.div continuousOn_id (fun x hx => (hp x hx).ne'))
      have hscont : ContinuousOn (fun x : ℝ => t/x^2) (Ici N) :=
        continuousOn_const.div (continuousOn_id.pow 2) (fun x hx => pow_ne_zero _ (hp x hx).ne')
      exact (((hpow (-7/2)).const_mul _).div hrcont (fun _ hx => hr hx)).sub
        (((hpow (-5/2)).mul hscont).div (hrcont.pow 2) (fun _ hx => pow_ne_zero _ (hr hx)))
    exact (continuous_ofReal.comp_continuousOn hh).mul (fun _ hx =>
      (mode_deriv (k := k) (t := t) (hN₀.trans_le hx)).continuousAt.continuousWithinAt)
  have hpow : IntegrableOn (fun x : ℝ => x^(-7/2 : ℝ)) (Ioi N) :=
    integrableOn_Ioi_rpow_of_lt (by norm_num) hN₀
  have hmono {M : ℝ} (hM : N ≤ M) : ‖∫ x in N..M, e x‖ ≤ (7/5 : ℝ)*amp N := by
    have hi (x : ℝ) (hx : x ∈ Icc N M) : ‖e x‖ ≤ (7/2 : ℝ)*x^(-7/2 : ℝ) := by
      simpa [e,norm_mul,Real.norm_eq_abs] using abs_err_le hk (hN₀.trans_le hx.1) ht (htN.trans hx.1)
    calc
      _ ≤ ∫ x in N..M, ‖e x‖ := intervalIntegral.norm_integral_le_integral_norm hM
      _ ≤ ∫ x in N..M, (7/2 : ℝ)*x^(-7/2 : ℝ) :=
        intervalIntegral.integral_mono_on hM
          ((hE.mono (fun _ hx => hx.1)).norm.intervalIntegrable_of_Icc hM)
          ((continuousOn_id.rpow_const (fun x hx => Or.inl (hN₀.trans_le hx.1).ne')).const_mul _ |>.intervalIntegrable_of_Icc hM) hi
      _ ≤ ∫ x in Ioi N, (7/2 : ℝ)*x^(-7/2 : ℝ) := by
        rw [intervalIntegral.integral_of_le hM]
        exact setIntegral_mono_set (hpow.const_mul _)
          (ae_restrict_of_forall_mem measurableSet_Ioi (fun x hx =>
            mul_nonneg (by norm_num) (Real.rpow_nonneg (hN₀.le.trans hx.le) _)))
          (Eventually.of_forall (fun _ hx => hx.1))
      _ = _ := by
        rw [integral_const_mul, integral_Ioi_rpow_of_lt (by norm_num : (-7/2 : ℝ) < -1) hN₀]
        unfold amp
        norm_num
        ring
  have hfinite : ∀ᶠ M : ℝ in atTop, ‖∫ x in N..M, A x‖ ≤ 4*amp N := by
    filter_upwards [eventually_ge_atTop N] with M hM
    have hiA : IntervalIntegrable A volume N M := (hA.mono (fun _ hx => hx.1)).intervalIntegrable_of_Icc hM
    have hiE : IntervalIntegrable e volume N M := (hE.mono (fun _ hx => hx.1)).intervalIntegrable_of_Icc hM
    have hft := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun x hx => hg ((uIcc_of_le hM ▸ hx).1)) (hiE.add (hiA.const_mul I))
    rw [intervalIntegral.integral_add hiE (hiA.const_mul I), intervalIntegral.integral_const_mul] at hft
    have hf : I*(∫ x in N..M, A x) = g M-g N-(∫ x in N..M, e x) := by linear_combination hft
    have hgB {x : ℝ} (hx : N ≤ x) : ‖g x‖ ≤ amp N := by
      have hU := abs_aux_le hk (hN₀.trans_le hx) ht (htN.trans hx)
      simp only [g,norm_mul,norm_mode,mul_one,norm_real,Real.norm_eq_abs]
      exact hU.trans (Real.rpow_le_rpow_of_nonpos hN₀ hx (by norm_num))
    calc
      _ = ‖I*(∫ x in N..M, A x)‖ := by simp
      _ ≤ (‖g M‖+‖g N‖) + ‖∫ x in N..M, e x‖ := by
        rw [hf]
        exact (norm_sub_le _ _).trans (add_le_add_left (norm_sub_le _ _) _)
      _ ≤ _ := by linarith [hgB hM,hgB (le_rfl : N ≤ N),hmono hM, show 0 ≤ amp N by unfold amp; positivity]
  have hAi : IntegrableOn A (Ioi N) := by
    refine (integrableOn_Ioi_rpow_of_lt (by norm_num : (-5/2 : ℝ) < -1) hN₀).mono' ?_ ?_
    · exact (hA.mono (fun _ hx => (mem_Ioi.mp hx).le) |>.aestronglyMeasurable measurableSet_Ioi)
    · exact ae_restrict_of_forall_mem measurableSet_Ioi fun x hx => by
        simp [A,amp,Real.norm_eq_abs,abs_of_nonneg (Real.rpow_nonneg (hN₀.le.trans hx.le) _)]
  exact le_of_tendsto (intervalIntegral_tendsto_integral_Ioi N hAi tendsto_id).norm hfinite

end CubicEulerFourierTail

end

section

namespace CubicBernoulliTail

open CubicEulerFourierTail MeasureTheory Complex Set Filter
open scoped Interval Topology

noncomputable def bernoulliTwo (x : ℝ) := bernoulliFun 2 (Int.fract x)
noncomputable def bernoulliCoeff (k : ℤ) : ℂ := -(Nat.factorial 2 : ℂ)/(2*Real.pi*I*k)^2

private theorem bernoulliTwo_eq_periodized (x : ℝ) :
    bernoulliTwo x = periodizedBernoulli 2 (x : UnitAddCircle) := by
  have h : Int.fract x ∈ Ico (0 : ℝ) (0+1) :=
    ⟨Int.fract_nonneg x,by simpa using Int.fract_lt_one x⟩
  have he := AddCircle.liftIco_coe_apply (f := bernoulliFun 2) h
  rw [show (x : UnitAddCircle) = ((Int.fract x : ℝ) : UnitAddCircle) by simp]
  exact he.symm

theorem continuous_bernoulliTwo : Continuous bernoulliTwo := by
  rw [show bernoulliTwo = fun x : ℝ => periodizedBernoulli 2 (x : UnitAddCircle) from funext bernoulliTwo_eq_periodized]
  exact (periodizedBernoulli.continuous (by decide : 2 ≠ 1)).comp (AddCircle.continuous_mk' (1:ℝ))

theorem abs_bernoulliTwo_le (x : ℝ) : |bernoulliTwo x| ≤ 1 := by
  have h := Int.fract_nonneg x
  have h' := (Int.fract_lt_one x).le
  rw [bernoulliTwo,bernoulliFun_two,abs_le]
  constructor <;> nlinarith [sq_nonneg (Int.fract x), mul_nonneg h (sub_nonneg.mpr h')]

theorem bernoulliTwo_hasDerivWithinAt_right (x : ℝ) :
    HasDerivWithinAt bernoulliTwo (2*(Int.fract x-1/2)) (Ici x) x := by
  let m : ℝ := ⌊x⌋
  let P (y : ℝ) := (y-m)^2-(y-m)+6⁻¹
  have hP : HasDerivAt P (2*(Int.fract x-1/2)) x := by
    have hg := (hasDerivAt_id x).sub_const m
    have hp := ((hg.pow 2).sub hg).add_const (6⁻¹ : ℝ)
    have he : (2:ℝ)*(x-m)^(2-1)*1-1 = 2*(Int.fract x-1/2) := by
      norm_num
      unfold Int.fract m
      ring
    exact he ▸ hp
  refine hP.hasDerivWithinAt.congr_of_eventuallyEq_of_mem ?_ (by simp)
  have h₁ : ∀ᶠ y in 𝓝[Ici x] x, y < m+1 :=
    mem_of_superset (mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (show x < m+1 from Int.lt_floor_add_one x))) (fun _ hx => hx)
  filter_upwards [self_mem_nhdsWithin, h₁] with y hy hlt
  have hf : ⌊y⌋ = ⌊x⌋ := Int.floor_eq_iff.mpr ⟨(Int.floor_le x).trans hy, hlt⟩
  simp [bernoulliTwo, bernoulliFun_two, P, Int.fract, hf, m]

private theorem hasSum_bernoulliTwo (x : ℝ) :
    HasSum (fun k : ℤ => bernoulliCoeff k * fourier k (x : UnitAddCircle))
      (bernoulliTwo x : ℂ) := by
  let B : C(UnitAddCircle, ℂ) :=
    ⟨fun y => (periodizedBernoulli 2 y : ℂ), continuous_ofReal.comp
      (periodizedBernoulli.continuous (by decide : 2 ≠ 1))⟩
  have hc (k : ℤ) : fourierCoeff B k = bernoulliCoeff k := fourierCoeff_bernoulli_eq (by decide : 2 ≠ 0) k
  have hb : Summable (fourierCoeff B) := (summable_bernoulli_fourier (by decide : 2 ≤ 2)).congr (fun k => (hc k).symm)
  have h := has_pointwise_sum_fourier_series_of_summable hb (x : UnitAddCircle)
  simp_rw [hc,smul_eq_mul] at h
  simpa only [bernoulliTwo_eq_periodized, B, ContinuousMap.coe_mk] using h

/-- The periodized Bernoulli polynomial can be integrated mode by mode
against the power and logarithmic phase on the Euler tail. -/
theorem bernoulli_tail_bound : ∃ C : ℝ, 0 ≤ C ∧ ∀ t N : ℝ,
    1 ≤ N → 0 ≤ t → t ≤ N →
    ‖∫ x in Ioi N,
      (bernoulliTwo x : ℂ)*(amp x : ℂ)*Complex.exp (-I*(t : ℂ)*(Real.log x : ℝ))‖ ≤ C*amp N := by
  have hsumc : Summable (fun k => ‖bernoulliCoeff k‖) :=
    (summable_bernoulli_fourier (by decide : 2 ≤ 2)).norm
  refine ⟨4*(∑' k, ‖bernoulliCoeff k‖), by positivity, ?_⟩
  intro t N hN ht htN
  let F (k : ℤ) (x : ℝ) : ℂ := bernoulliCoeff k*(amp x : ℂ)*mode k t x
  have hN₀ : 0 < N := by linarith
  have hA : IntegrableOn amp (Ioi N) := integrableOn_Ioi_rpow_of_lt (by norm_num) hN₀
  have hnorm (k : ℤ) {x : ℝ} (hx : N < x) : ‖F k x‖ = ‖bernoulliCoeff k‖*amp x := by
    simp [F,Real.norm_eq_abs,abs_of_nonneg (show 0 ≤ amp x by unfold amp; exact Real.rpow_nonneg (by linarith) _)]
  have hint (k : ℤ) : IntegrableOn (F k) (Ioi N) := by
    refine (hA.const_mul ‖bernoulliCoeff k‖).mono' ?_ ?_
    · have hfc : ContinuousOn (F k) (Ioi N) := by
        have hp (x : ℝ) (hx : x ∈ Ioi N) : 0 < x := hN₀.trans hx
        have hAmp : ContinuousOn (fun x : ℝ => (amp x : ℂ)) (Ioi N) :=
          continuous_ofReal.comp_continuousOn (continuousOn_id.rpow_const
            (fun x hx => Or.inl (hp x hx).ne'))
        have hPhase : ContinuousOn (phase k t) (Ioi N) :=
          (continuousOn_id.const_mul _).sub
            ((Real.continuousOn_log.mono (fun x hx => (hp x hx).ne')).const_mul _)
        exact (hAmp.const_mul (bernoulliCoeff k)).mul
          ((continuous_ofReal.comp_continuousOn hPhase).const_mul I).cexp
      exact hfc.aestronglyMeasurable measurableSet_Ioi
    · exact ae_restrict_of_forall_mem measurableSet_Ioi fun _ hx => (hnorm k hx).le
  have hsum : Summable (fun k => ∫ x in Ioi N, ‖F k x‖) := by
    apply (hsumc.mul_right (∫ x in Ioi N, amp x)).congr
    intro k
    rw [← integral_const_mul]
    exact setIntegral_congr_fun measurableSet_Ioi fun _ hx => (hnorm k hx).symm
  have hid (x : ℝ) : (∑' k, F k x) =
      (bernoulliTwo x : ℂ)*(amp x : ℂ)*Complex.exp (-I*(t : ℂ)*(Real.log x : ℝ)) := by
    have h := (hasSum_bernoulliTwo x).mul_right ((amp x : ℂ)*Complex.exp (-I*(t : ℂ)*(Real.log x : ℝ)))
    rw [mul_assoc]
    have he (k : ℤ) : F k x = bernoulliCoeff k*fourier k (x : UnitAddCircle)*
        ((amp x : ℂ)*Complex.exp (-I*(t : ℂ)*(Real.log x : ℝ))) := by
      rw [fourier_coe_apply]
      dsimp [F,mode,phase]
      simp only [ofReal_sub, ofReal_mul,ofReal_ofNat,ofReal_intCast,div_one]
      rw [show I*(2*(Real.pi:ℂ)*(k:ℂ)*(x:ℂ)-(t:ℂ)*(Real.log x:ℂ)) =
        2*(Real.pi:ℂ)*I*(k:ℂ)*(x:ℂ)+(-I*(t:ℂ)*(Real.log x:ℂ)) by ring, Complex.exp_add]
      ring
    simp_rw [← he] at h
    exact h.tsum_eq
  rw [← show (fun x => (∑' k, F k x)) = _ from funext hid, ← integral_tsum_of_summable_integral_norm hint hsum]
  have hb (k : ℤ) : ‖∫ x in Ioi N, F k x‖ ≤ ‖bernoulliCoeff k‖*(4*amp N) := by
    by_cases hk : k = 0
    · subst k
      simp [F,bernoulliCoeff]
    · simp only [F,mul_assoc,integral_const_mul,norm_mul]
      exact mul_le_mul_of_nonneg_left (norm_integral_mode_tail hk hN ht htN) (norm_nonneg _)
  have hnorms : Summable (fun k => ‖∫ x in Ioi N, F k x‖) :=
    (hsumc.mul_right (4*amp N)).of_nonneg_of_le (fun _ => norm_nonneg _) hb
  calc
    _ ≤ ∑' k, ‖∫ x in Ioi N, F k x‖ := norm_tsum_le_tsum_norm hnorms
    _ ≤ ∑' k, ‖bernoulliCoeff k‖*(4*amp N) := hnorms.tsum_le_tsum hb (hsumc.mul_right _)
    _ = _ := by rw [tsum_mul_right]; ring

end CubicBernoulliTail

end

section

namespace CubicZetaEulerTruncation

open CubicBernoulliTail CubicZetaGrowth MeasureTheory Complex Set Filter
open scoped Interval Topology

noncomputable def spectral (t : ℝ) : ℂ := 1/2+I*t

private theorem cpow_line_norm {t d x : ℝ} (hx : 0 < x) :
    ‖(x : ℂ)^(-(spectral t)-(d:ℂ))‖ = x^(-1/2-d : ℝ) := by
  rw [norm_cpow_eq_rpow_re_of_pos hx]
  congr 1
  norm_num [spectral,mul_re]

private theorem cpow_line_phase {t x : ℝ} (hx : 0 < x) :
    (x : ℂ)^(-(spectral t)-2) = (CubicEulerFourierTail.amp x : ℂ)*
      Complex.exp (-I*(t:ℂ)*(Real.log x : ℝ)) := by
  have hx₀ : (x : ℂ) ≠ 0 := ofReal_ne_zero.mpr hx.ne'
  rw [Complex.cpow_def_of_ne_zero hx₀, ← Complex.ofReal_log hx.le]
  have h : (Real.log x : ℂ)*(-spectral t-2) =
      ((Real.log x*(-5/2 : ℝ) : ℝ) : ℂ) + (-I*(t:ℂ)*(Real.log x : ℝ)) := by
    unfold spectral
    push_cast
    ring
  rw [h,Complex.exp_add,← Complex.ofReal_exp]
  rw [CubicEulerFourierTail.amp, Real.rpow_def_of_pos hx]

private theorem powDerivative {s : ℂ} {x : ℝ} (hx : 0 < x) (hs : -s-1 ≠ 0) :
    HasDerivAt (fun y : ℝ => (y : ℂ)^(-s-1)) ((-s-1)*(x : ℂ)^(-s-2)) x := by
  have h := hasDerivAt_ofReal_cpow_const hx.ne' hs
  simpa only [show -s-1-1 = -s-2 by ring] using h

private theorem tail_part_integrable {t d N : ℝ} (hN : 0 < N) (hd : 1/2 < d)
    {a : ℝ → ℝ} (hmeas : Measurable a) (ha : ∀ x ∈ Ioi N, |a x| ≤ 1) :
    IntegrableOn (fun x => (a x : ℂ)*(x : ℂ)^(-spectral t-d)) (Ioi N) := by
  refine (integrableOn_Ioi_rpow_of_lt (show (-1/2-d : ℝ) < -1 by linarith) hN).mono' ?_ ?_
  · exact (continuous_ofReal.measurable.comp hmeas |>.mul
      (Complex.measurable_ofReal.pow_const _)).aestronglyMeasurable
  · refine ae_restrict_of_forall_mem measurableSet_Ioi fun x hx => ?_
    rw [norm_mul,norm_real,Real.norm_eq_abs,cpow_line_norm (hN.trans hx)]
    exact mul_le_of_le_one_left (Real.rpow_nonneg (hN.trans hx).le _) (ha x hx)

private theorem eulerParts {t N : ℝ} (hN : 0 < N) :
    let s := spectral t
    (∫ x in Ioi N, ((Int.fract x-1/2 : ℝ) : ℂ)*(x : ℂ)^(-s-1)) =
      (-(bernoulliTwo N:ℂ)*(N:ℂ)^(-s-1)+(s+1)*(∫ x in Ioi N, (bernoulliTwo x:ℂ)*(x:ℂ)^(-s-2)))/2 := by
  let s := spectral t
  let F (x : ℝ) := ((Int.fract x-1/2 : ℝ) : ℂ)*(x : ℂ)^(-s-1)
  let J (x : ℝ) := (bernoulliTwo x:ℂ)*(x:ℂ)^(-s-2)
  let G (x : ℝ) := (bernoulliTwo x:ℂ)*(x:ℂ)^(-s-1)
  have hS : s ≠ 0 := by intro he; have hr := congrArg Complex.re he; norm_num [s,spectral,mul_re] at hr
  have hS' : -s-1 ≠ 0 := by
    intro he
    have hr := congrArg Complex.re he
    norm_num [s,spectral,mul_re] at hr
  have hB (x : ℝ) : |Int.fract x-1/2| ≤ 1 := abs_le.mpr
    ⟨by linarith [Int.fract_nonneg x],by linarith [Int.fract_lt_one x]⟩
  have hiF : IntegrableOn F (Ioi N) :=
    tail_part_integrable hN (by norm_num : (1/2:ℝ)<1) (measurable_fract.sub measurable_const) (fun x _ => hB x)
  have hiJ : IntegrableOn J (Ioi N) :=
    tail_part_integrable hN (by norm_num : (1/2:ℝ)<2) continuous_bernoulliTwo.measurable
      (fun x _ => abs_bernoulliTwo_le x)
  have hfinite {R : ℝ} (hR : N ≤ R) : (2:ℂ)*(∫ x in N..R,F x) - (s+1)*(∫ x in N..R,J x) = G R-G N := by
    have hcont : ContinuousOn G (Icc N R) := by
      apply (continuous_ofReal.comp continuous_bernoulliTwo).continuousOn.mul
      intro x hx
      exact (powDerivative (hN.trans_le hx.1) hS').continuousAt.continuousWithinAt
    have hd (x : ℝ) (hx : x ∈ Ioo N R) :
        HasDerivWithinAt G (2*F x-(s+1)*J x) (Ioi x) x := by
      have h₁ := (bernoulliTwo_hasDerivWithinAt_right x).ofReal_comp.mono Ioi_subset_Ici_self
      have h₂ := (powDerivative (hN.trans hx.1) hS').hasDerivWithinAt (s := Ioi x)
      have hp := h₁.mul h₂
      change HasDerivWithinAt (fun y => (bernoulliTwo y:ℂ)*(y:ℂ)^(-s-1)) _ (Ioi x) x
      have he : (2*(Int.fract x-1/2):ℝ)*(x:ℂ)^(-s-1)+
          (bernoulliTwo x:ℂ)*((-s-1)*(x:ℂ)^(-s-2)) = 2*F x-(s+1)*J x := by
        dsimp [F,J]
        push_cast
        ring
      rw [← he]
      exact hp
    have hFi : IntervalIntegrable F volume N R :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le hR).2 (hiF.mono_set (fun _ hx => hx.1))
    have hJi : IntervalIntegrable J volume N R :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le hR).2 (hiJ.mono_set (fun _ hx => hx.1))
    have hft := intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le hR hcont hd
      ((hFi.const_mul 2).sub (hJi.const_mul (s+1)))
    simpa only [intervalIntegral.integral_sub (hFi.const_mul 2) (hJi.const_mul (s+1)),
      intervalIntegral.integral_const_mul] using hft
  have hG0 : Tendsto G atTop (𝓝 0) := by
    apply squeeze_zero_norm' ?_ (tendsto_rpow_neg_atTop (by norm_num : (0:ℝ)<3/2))
    filter_upwards [eventually_gt_atTop (0:ℝ)] with x hx
    change ‖(bernoulliTwo x:ℂ)*(x:ℂ)^(-spectral t-1)‖ ≤ _
    have he : ‖(x:ℂ)^(-spectral t-1)‖ = x^(-1/2-1:ℝ) := by
      simpa using cpow_line_norm (t:=t) (d:=1) hx
    rw [norm_mul,norm_real,Real.norm_eq_abs,he]
    simpa only [show (-1/2-1 : ℝ) = -(3/2) by norm_num] using
      mul_le_of_le_one_left (Real.rpow_nonneg hx.le (-1/2-1)) (abs_bernoulliTwo_le x)
  have hFt := intervalIntegral_tendsto_integral_Ioi N hiF tendsto_id
  have hJt := intervalIntegral_tendsto_integral_Ioi N hiJ tendsto_id
  have heq : (fun R => 2*(∫ x in N..R, F x)-(s+1)*(∫ x in N..R, J x)) =ᶠ[atTop]
      fun R => G R-G N := by
    filter_upwards [eventually_ge_atTop N] with R hR
    exact hfinite hR
  have he₀ := tendsto_nhds_unique_of_eventuallyEq
    (((tendsto_const_nhds.mul hFt).sub (tendsto_const_nhds.mul hJt))) (hG0.sub_const (G N)) heq
  change (∫ x in Ioi N, F x) = (-(bernoulliTwo N:ℂ)*(N:ℂ)^(-s-1)+(s+1)*(∫ x in Ioi N,J x))/2
  apply (eq_div_iff (by norm_num : (2:ℂ) ≠ 0)).2
  dsimp only [G] at he₀
  linear_combination he₀

/-- A length proportional to the ordinate suffices for a square-mean
argument. This bound uses only Euler summation and nonstationary Fourier modes. -/
theorem zeta_long_truncation : ∃ C : ℝ, 0 ≤ C ∧ ∀ (N : ℕ) (t : ℝ),
    1 ≤ t → t ≤ N → (N : ℝ) ≤ 100*t →
    ‖riemannZeta (spectral t) - ∑ n ∈ Finset.range N, ((n+1:ℕ):ℂ)^(-spectral t)‖ ≤
      C*(N:ℝ)^(-1/2:ℝ) := by
  obtain ⟨C, hC, htail⟩ := bernoulli_tail_bound
  refine ⟨200+4*C,by positivity,?_⟩
  intro N t ht htN hNt
  let s := spectral t
  have hN : (1:ℝ) ≤ N := ht.trans htN
  have hN₀ : 0 < (N:ℝ) := by linarith
  have hs : s.re = 1/2 := by simp [s,spectral,mul_re]
  have hsim : s.im = t := by simp [s,spectral,mul_im]
  have hs₁ : s ≠ 1 := by intro he; rw [he,one_im] at hsim; linarith
  have hs₀ : s ≠ 0 := by intro he; rw [he,zero_im] at hsim; linarith
  have hSn : ‖s‖ ≤ 2*(N:ℝ) := by
    have h := norm_add_le (1/2:ℂ) (I*(t:ℂ))
    simp only [norm_mul,norm_I,one_mul,norm_real,Real.norm_eq_abs,abs_of_pos (by linarith : 0 < t),norm_div,
      norm_one,Complex.norm_two] at h
    dsimp [s,spectral]
    linarith
  have hS1n : ‖s+1‖ ≤ 3*(N:ℝ) := by
    have h := norm_add_le s (1:ℂ)
    simp only [norm_one] at h
    linarith
  have h1s : t ≤ ‖1-s‖ := by simpa [hsim,abs_of_pos (by linarith : 0 < t)] using Complex.abs_im_le_norm (1-s)
  let J := ∫ x in Ioi (N:ℝ), (bernoulliTwo x:ℂ)*(x:ℂ)^(-s-2)
  have hJ : ‖J‖ ≤ C*(N:ℝ)^(-5/2:ℝ) := by
    have he : J = ∫ x in Ioi (N:ℝ), (bernoulliTwo x:ℂ)*(CubicEulerFourierTail.amp x:ℂ)*
        Complex.exp (-I*(t:ℂ)*(Real.log x:ℝ)) := by
      apply setIntegral_congr_fun measurableSet_Ioi
      intro x hx
      dsimp only [s]
      rw [cpow_line_phase (hN₀.trans hx),← mul_assoc]
    rw [he]
    exact htail t N hN (by linarith) htN
  let P := ∑ n ∈ Finset.range N, ((n+1:ℕ):ℂ)^(-s)
  have hsum : (∑ n ∈ Finset.range (N+1), 1/(n:ℂ)^s) = P := by
    rw [Finset.sum_range_succ']
    simp only [Nat.cast_zero,zero_cpow hs₀,div_zero,add_zero]
    unfold P
    refine Finset.sum_congr rfl fun n _ => ?_
    rw [cpow_neg,one_div]
  have hrem' : (∫ x in Ioi (N:ℝ), (((⌊x⌋ : ℤ):ℂ)+1/2-(x:ℂ))*(x:ℂ)^(-(s+1))) =
      -(∫ x in Ioi (N:ℝ), ((Int.fract x-1/2:ℝ):ℂ)*(x:ℂ)^(-s-1)) := by
    rw [← integral_neg]
    apply setIntegral_congr_fun measurableSet_Ioi
    intro x hx
    dsimp only
    rw [show -s-1 = -(s+1) by ring]
    unfold Int.fract
    push_cast
    ring
  have hex : riemannZeta s-P =
      (- (N:ℂ)^(1-s))/(1-s) + (-(N:ℂ)^(-s))/2 +
      s*((bernoulliTwo N:ℂ)*(N:ℂ)^(-s-1)-(s+1)*J)/2 := by
    rw [← Zeta0EqZeta (N := N) (by exact_mod_cast hN₀) (by rw [hs]; norm_num) hs₁,
      riemannZeta0_apply,hsum,hrem']
    have he := eulerParts (t := t) hN₀
    rw [he]
    dsimp only [s,J]
    push_cast
    ring
  have hb : ‖(bernoulliTwo N:ℂ)*(N:ℂ)^(-s-1)‖ ≤ (N:ℝ)^(-3/2:ℝ) := by
    rw [norm_mul,norm_real,Real.norm_eq_abs]
    have he : ‖(N:ℂ)^(-s-1)‖ = (N:ℝ)^(-1/2-1:ℝ) := by
      simpa using cpow_line_norm (t:=t) (d:=1) hN₀
    rw [he]
    simp only [show (-1/2-1:ℝ) = -3/2 by norm_num]
    exact mul_le_of_le_one_left (by positivity) (abs_bernoulliTwo_le N)
  have he₁ : ‖(-(N:ℂ)^(1-s))/(1-s)‖ ≤ 100*(N:ℝ)^(-1/2:ℝ) := by
    simp only [norm_div,norm_neg]
    change ‖((N:ℝ):ℂ)^(1-s)‖ / ‖1-s‖ ≤ _
    rw [norm_cpow_eq_rpow_re_of_pos (x := (N:ℝ)) hN₀,sub_re,one_re,hs,show (1-1/2:ℝ) = 1/2 by norm_num]
    apply (div_le_iff₀ (by linarith)).2
    have he : (N:ℝ)^(1/2:ℝ) = (N:ℝ)^(-1/2:ℝ)*(N:ℝ) := by
      rw [show (1/2:ℝ) = -1/2+1 by norm_num,Real.rpow_add hN₀,Real.rpow_one]
    rw [he]
    nlinarith only [mul_le_mul_of_nonneg_left (hNt.trans (mul_le_mul_of_nonneg_left h1s (by norm_num)))
      (show 0 ≤ (N:ℝ)^(-1/2:ℝ) by positivity)]
  have he₂ : ‖(-(N:ℂ)^(-s))/2‖ = (N:ℝ)^(-1/2:ℝ)/2 := by
    simp only [norm_div,norm_neg,Complex.norm_two]
    change ‖((N:ℝ):ℂ)^(-s)‖ / 2 = _
    rw [norm_cpow_eq_rpow_re_of_pos (x := (N:ℝ)) hN₀,neg_re,hs]
    congr 2
    ring
  have he₃ : ‖s*((bernoulliTwo N:ℂ)*(N:ℂ)^(-s-1)-(s+1)*J)/2‖ ≤ (1+3*C)*(N:ℝ)^(-1/2:ℝ) := by
    rw [norm_div,norm_mul,Complex.norm_two]
    have hb' : ‖(bernoulliTwo N:ℂ)*(N:ℂ)^(-s-1)-(s+1)*J‖ ≤
        (N:ℝ)^(-3/2:ℝ)+(3*(N:ℝ))*(C*(N:ℝ)^(-5/2:ℝ)) := by
      refine (norm_sub_le _ _).trans (add_le_add hb ?_)
      rw [norm_mul]
      exact mul_le_mul hS1n hJ (norm_nonneg _) (by positivity)
    calc
      _ ≤ (2*(N:ℝ))*((N:ℝ)^(-3/2:ℝ)+(3*(N:ℝ))*(C*(N:ℝ)^(-5/2:ℝ)))/2 := by
        exact div_le_div_of_nonneg_right (mul_le_mul hSn hb' (norm_nonneg _) (by positivity)) (by norm_num)
      _ = _ := by
        have h₁ : (N:ℝ)*(N:ℝ)^(-3/2:ℝ) = (N:ℝ)^(-1/2:ℝ) := by
          nth_rw 1 [← Real.rpow_one (N:ℝ)]
          rw [← Real.rpow_add hN₀]; norm_num
        have h₂ : (N:ℝ)^2*(N:ℝ)^(-5/2:ℝ) = (N:ℝ)^(-1/2:ℝ) := by
          rw [← Real.rpow_natCast,← Real.rpow_add hN₀]; norm_num
        calc
          _ = (N:ℝ)*(N:ℝ)^(-3/2:ℝ)+(3*C)*((N:ℝ)^2*(N:ℝ)^(-5/2:ℝ)) := by ring
          _ = _ := by rw [h₁,h₂]; ring
  change ‖riemannZeta s-P‖ ≤ _
  rw [hex]
  let a := (-(N:ℂ)^(1-s))/(1-s)
  let b := (-(N:ℂ)^(-s))/2
  let d := s*((bernoulliTwo N:ℂ)*(N:ℂ)^(-s-1)-(s+1)*J)/2
  change ‖a+b+d‖ ≤ _
  have h := (norm_add_le (a+b) d).trans (add_le_add (norm_add_le a b) le_rfl)
  change ‖a‖ ≤ _ at he₁
  change ‖b‖ = _ at he₂
  change ‖d‖ ≤ _ at he₃
  linarith only [h,he₁,he₂,he₃,show 0 ≤ (N:ℝ)^(-1/2:ℝ) by positivity,
    mul_nonneg hC (show 0 ≤ (N:ℝ)^(-1/2:ℝ) by positivity)]

end CubicZetaEulerTruncation

end

noncomputable section
open Finset Filter Real Topology
open scoped Classical

namespace MomentComparison

variable {k : ℕ}
private abbrev Ix (k : ℕ) := Fin k × Fin k
private abbrev Mat (k : ℕ) := Ix k → ℕ
private def row (a : Mat k) (i : Fin k) := ∏ j, a (i,j)
private def col (a : Mat k) (j : Fin k) := ∏ i, a (i,j)
private def ordered (a : Mat k) : Prop :=
  ∀ (u v : Ix k), u.1 < v.1 → v.2 < u.2 →
    ∀ p : ℕ, p.Prime → p ∣ a u → p ∣ a v → False

private def raiseAt {ι : Type} [DecidableEq ι] (r : ι) (p : ℕ) (x : ι → ℕ) :=
  fun i => x i * if r = i then p else 1

private lemma raise_prod {ι : Type} [Fintype ι] [DecidableEq ι]
    (r : ι) (p : ℕ) (x : ι → ℕ) : (∏ i, raiseAt r p x i) = (∏ i, x i) * p := by
  simp only [raiseAt, prod_mul_distrib, Fintype.prod_ite_eq]

private lemma factor_at {ι : Type} [DecidableEq ι] {x : ι → ℕ} {p : ℕ} {i : ι}
    (h : p ∣ x i) : ∃ y, x = raiseAt i p y := by
  refine ⟨Function.update x i (x i / p), ?_⟩
  funext j
  by_cases hj : i = j
  · subst j; simp [raiseAt, Nat.div_mul_cancel h]
  · simp [raiseAt, hj, Ne.symm hj]

private lemma cancel_raise {ι : Type} [DecidableEq ι] (i : ι) {p : ℕ} (hp : 0 < p) :
    Function.Injective (raiseAt i p) := by
  intro x y h
  funext j
  exact Nat.mul_right_cancel (by split <;> positivity) (congrFun h j :
    x j * (if i = j then p else 1) = y j * (if i = j then p else 1))

private lemma raise_row (i j : Fin k) (p : ℕ) (a : Mat k) :
    row (raiseAt (i,j) p a) = raiseAt i p (row a) := by
  funext t
  by_cases hi : i = t
  · simp only [row, raiseAt, Prod.mk.injEq, hi, true_and, if_true, prod_mul_distrib, Fintype.prod_ite_eq]
  · simp [row, raiseAt, hi]

private lemma raise_col (i j : Fin k) (p : ℕ) (a : Mat k) :
    col (raiseAt (i,j) p a) = raiseAt j p (col a) := by
  funext t
  by_cases hj : j = t
  · simp only [col, raiseAt, Prod.mk.injEq, hj, and_true, if_true, prod_mul_distrib, Fintype.prod_ite_eq]
  · simp [col, raiseAt, hj]

private lemma first_dvd {x : Fin k → ℕ} {p : ℕ} (hp : p.Prime) (h : p ∣ ∏ i, x i) :
    ∃ i, p ∣ x i ∧ ∀ j, p ∣ x j → i ≤ j := by
  obtain ⟨j,hj,hx⟩ := ((Nat.prime_iff.mp hp).dvd_finsetProd_iff x).mp h
  obtain ⟨i,hi,hmin⟩ := exists_min_image (univ.filter fun i => p ∣ x i) id
    ⟨j,mem_filter.mpr ⟨hj,hx⟩⟩
  exact ⟨i,(mem_filter.mp hi).2,fun t ht => hmin t (mem_filter.mpr ⟨mem_univ _,ht⟩)⟩

private lemma dvd_row (a : Mat k) (u : Ix k) : a u ∣ row a u.1 :=
  dvd_prod_of_mem (fun j => a (u.1,j)) (mem_univ u.2)

private lemma dvd_col (a : Mat k) (u : Ix k) : a u ∣ col a u.2 :=
  dvd_prod_of_mem (fun i => a (i,u.2)) (mem_univ u.1)

private lemma first_pair {a : Mat k} {i j : Fin k} {p : ℕ} (hp : p.Prime)
    (ha : ordered a) (hi : p ∣ row a i) (hj : p ∣ col a j)
    (ri : ∀ t, p ∣ row a t → i ≤ t) (cj : ∀ t, p ∣ col a t → j ≤ t) : p ∣ a (i,j) := by
  obtain ⟨b,_,hb⟩ := ((Nat.prime_iff.mp hp).dvd_finsetProd_iff (fun b => a (i,b))).mp hi
  obtain ⟨c,_,hc⟩ := ((Nat.prime_iff.mp hp).dvd_finsetProd_iff (fun c => a (c,j))).mp hj
  rcases (ri c (hc.trans (dvd_row a (c,j)))).eq_or_lt with h | h
  · exact h.symm ▸ hc
  rcases (cj b (hb.trans (dvd_col a (i,b)))).eq_or_lt with g | g
  · exact g.symm ▸ hb
  exact (ha (i,b) (c,j) h g p hp hb hc).elim

private lemma ordered_raise {a : Mat k} {p : ℕ} {i j : Fin k} (hp : p.Prime)
    (ri : ∀ t, p ∣ raiseAt i p (row a) t → i ≤ t)
    (cj : ∀ t, p ∣ raiseAt j p (col a) t → j ≤ t) (ha : ordered a) :
    ordered (raiseAt (i,j) p a) := by
  intro u v h g q hq hu hv
  have hr : i ≤ u.1 ∨ q ≠ p := by
    by_cases e : q = p
    · left; subst q; apply ri; rw [← raise_row i j]; exact hu.trans (dvd_row _ _)
    · exact Or.inr e
  have hc : j ≤ v.2 ∨ q ≠ p := by
    by_cases e : q = p
    · left; subst q; apply cj; rw [← raise_col i j]; exact hv.trans (dvd_col _ _)
    · exact Or.inr e
  have hx (z : Ix k) (hz : q ∣ raiseAt (i,j) p a z) : q ∣ a z ∨ (q = p ∧ (i,j) = z) := by
    rcases hq.dvd_mul.mp hz with d|d
    · exact Or.inl d
    split at d
    · exact Or.inr ⟨(Nat.prime_dvd_prime_iff_eq hq hp).mp d,by assumption⟩
    · exact (hq.not_dvd_one d).elim
  rcases hx u hu with du | ⟨rfl,rfl⟩
  · rcases hx v hv with dv | ⟨rfl,rfl⟩
    · exact ha u v h g q hq du dv
    · exact (not_lt_of_ge (hr.resolve_right (not_not.mpr rfl))) h
  · exact (not_lt_of_ge (hc.resolve_right (not_not.mpr rfl))) g

private lemma canonical (x y : Fin k → ℕ) (h : (∏ i, x i) = ∏ i, y i) (hn : 0 < ∏ i, x i) :
    ∃! a : Mat k, ordered a ∧ row a = x ∧ col a = y := by
  induction n : ∏ i, x i using Nat.strong_induction_on generalizing x y with
  | h n ih =>
    by_cases h1 : (∏ i, x i) = 1
    · have hx (i : Fin k) : x i = 1 := Nat.eq_one_of_dvd_one (h1 ▸ dvd_prod_of_mem x (mem_univ i))
      have hy (j : Fin k) : y j = 1 := Nat.eq_one_of_dvd_one (by
        rw [← h1,h]; exact dvd_prod_of_mem y (mem_univ j))
      refine ⟨fun _ => 1, ⟨?_,by ext; simp [row,hx],by ext; simp [col,hy]⟩,?_⟩
      · exact fun _ _ _ _ _ hp hv _ => hp.not_dvd_one hv
      · rintro a ⟨_,ha,_⟩
        funext u
        exact Nat.eq_one_of_dvd_one (by simpa [ha,hx] using dvd_row a u)
    obtain ⟨p,hp,hpn⟩ := Nat.exists_prime_and_dvd h1
    obtain ⟨i,hi,ri⟩ := first_dvd hp hpn
    obtain ⟨j,hj,cj⟩ := first_dvd (x := y) hp (h ▸ hpn)
    obtain ⟨x,rfl⟩ := factor_at hi
    obtain ⟨y,rfl⟩ := factor_at hj
    rw [raise_prod,raise_prod] at h
    rw [raise_prod] at hn n
    have hxp : 0 < ∏ t, x t := Nat.pos_of_ne_zero (by intro e; simp [e] at hn)
    obtain ⟨a,⟨ha,r,c⟩,hu⟩ := ih (∏ t, x t)
      (by rw [← n]; exact lt_mul_of_one_lt_right hxp hp.one_lt) x y
      (Nat.mul_right_cancel hp.pos h) hxp rfl
    refine ⟨raiseAt (i,j) p a, ⟨ordered_raise hp (r.symm ▸ ri) (c.symm ▸ cj) ha,
      by rw [raise_row,r],by rw [raise_col,c]⟩,?_⟩
    rintro b ⟨hb,rb,cb⟩
    have hb' := first_pair (i := i) (j := j) hp hb (rb.symm ▸ hi) (cb.symm ▸ hj)
      (rb.symm ▸ ri) (cb.symm ▸ cj)
    obtain ⟨b,rfl⟩ := factor_at hb'
    rw [raise_row] at rb
    rw [raise_col] at cb
    suffices b = a by rw [this]
    refine hu b ⟨?_, cancel_raise i hp.pos rb, cancel_raise j hp.pos cb⟩
    intro u v h g q hq du dv
    exact hb u v h g q hq (dvd_mul_of_dvd_left du _) (dvd_mul_of_dvd_left dv _)


private def wt (a : Mat k) : ℝ := ∏ i, (a i : ℝ)⁻¹
private def mass (s : Finset (Mat k)) (t : ℝ) := (∑ a ∈ s, wt a) / t^(k^2)
private lemma wt_nonneg (a : Mat k) : 0 ≤ wt a :=
  prod_nonneg fun _ _ => by positivity

private lemma mass_mono {s r : Finset (Mat k)} {t : ℝ} (ht : 0 ≤ t) (h : s ⊆ r) :
    mass s t ≤ mass r t :=
  div_le_div_of_nonneg_right (sum_le_sum_of_subset_of_nonneg h (fun _ _ _ => wt_nonneg _))
    (by positivity)

private lemma mass_diff {s r : Finset (Mat k)} (h : s ⊆ r) (t : ℝ) :
    mass (r \ s) t = mass r t - mass s t := by
  rw [mass, mass, mass, sum_sdiff_eq_sub h, sub_div]

private def box (b : Ix k → ℝ) (t : ℝ) : Finset (Mat k) :=
  Fintype.piFinset fun i => Icc 1 ⌊exp (b i*t)⌋₊

private def mult (d : Mat k) (s : Finset (Mat k)) := s.filter (fun a => ∀ i, d i ∣ a i)

private def avoid (s : Finset (Mat k)) (D : Finset (Mat k)) :=
  s.filter (fun a => ∀ d ∈ D, ¬ (∀ i, d i ∣ a i))

private lemma mass_nonneg (s : Finset (Mat k)) {t : ℝ} (ht : 0 ≤ t) : 0 ≤ mass s t :=
  div_nonneg (sum_nonneg fun i _ => wt_nonneg i) (by positivity)

private abbrev Test (k : ℕ) :=
  {e : Ix k × Ix k // e.1.1 < e.2.1 ∧ e.2.2 < e.1.2} × {p : ℕ // p.Prime}
private def test (x : Test k) : Mat k := fun i =>
  (if x.1.val.1 = i then x.2.val else 1) * (if x.1.val.2 = i then x.2.val else 1)

private lemma test_pos (x : Test k) (i) : 0 < test x i := by
  have := x.2.property.pos
  unfold test; split_ifs <;> positivity

private lemma test_criterion (a : Mat k) :
    ordered a ↔ ∀ x : Test k, ¬ (∀ i, test x i ∣ a i) := by
  constructor
  · intro h x g
    exact h _ _ x.1.property.1 x.1.property.2 _ x.2.property
      (dvd_trans (show x.2.val ∣ test x x.1.val.1 by
        unfold test; rw [if_pos rfl]; exact dvd_mul_right _ _) (g _))
      (dvd_trans (show x.2.val ∣ test x x.1.val.2 by
        unfold test; rw [if_pos rfl]; exact dvd_mul_left _ _) (g _))
  · intro h u v huv hvu p hp hu hv
    apply h (⟨(u,v),huv,hvu⟩,⟨p,hp⟩)
    have hn : u ≠ v := by rintro rfl; exact lt_irrefl _ huv
    intro i
    by_cases h₁ : u = i
    · subst i; simpa [test,Ne.symm hn] using hu
    by_cases h₂ : v = i
    · subst i; simpa [test,hn] using hv
    simp [test,h₁,h₂]

private lemma test_summable (k : ℕ) : Summable (fun x : Test k => wt (test x)) := by
  refine (summable_prod_of_nonneg (fun x => wt_nonneg _)).mpr ⟨?_, Summable.of_finite⟩
  intro e
  have h : Summable (fun p : {p : ℕ // p.Prime} => ((p.val:ℝ)^2)⁻¹) :=
    (summable_nat_pow_inv.mpr (by decide : 1 < 2)).comp_injective Subtype.val_injective
  apply h.congr
  intro p
  unfold wt test
  rw [prod_inv_distrib,← Nat.cast_prod,prod_mul_distrib]
  simp only [Fintype.prod_ite_eq,Nat.cast_mul,sq]

private lemma test_small (q : Test k) : wt (test q) ≤ 1/2 := by
  have hp : 2 ≤ (q.2.val:ℝ) := by exact_mod_cast q.2.property.two_le
  unfold wt test
  rw [prod_inv_distrib,← Nat.cast_prod,prod_mul_distrib]
  simp only [Fintype.prod_ite_eq,Nat.cast_mul]
  rw [inv_le_iff_one_le_mul₀ (by positivity)]
  nlinarith

private lemma lower_factor (q : Test k) : exp (-(2*wt (test q))) ≤ 1-wt (test q) := by
  have hl := wt_nonneg (test q)
  have hh := test_small q
  rw [exp_neg,inv_le_iff_one_le_mul₀ (exp_pos _)]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (add_one_le_exp (2*wt (test q)))
    (by linarith : 0 ≤ 1-wt (test q)))
  nlinarith

private lemma avoided_bound (b : Ix k → ℝ) {t : ℝ} (ht : 0 < t) (D : Finset (Mat k))
    {d : Mat k} (hd : ∀ i, 0 < d i) :
    mass (mult d (avoid (box b t) D)) t ≤ wt d * mass (avoid (box b t) D) t := by
  let S := avoid (box b t) D
  let f : Mat k → Mat k := fun a i => a i * d i
  have hi : Function.Injective f := fun _ _ h => funext fun i => Nat.mul_right_cancel (hd i) (congrFun h i)
  have hsub : mult d S ⊆ S.image f := by
    intro a ha
    obtain ⟨ha,hdiv⟩ := mem_filter.mp ha
    obtain ⟨ha,hav⟩ := mem_filter.mp ha
    let c := fun i => a i / d i
    have he : f c = a := funext fun i => Nat.div_mul_cancel (hdiv i)
    have hdc (i) : c i ∣ a i := ⟨d i,(congrFun he i).symm⟩
    refine mem_image.mpr ⟨c,mem_filter.mpr ⟨?_,?_⟩,he⟩
    · apply Fintype.mem_piFinset.mpr
      intro i
      obtain ⟨h1,h2⟩ := mem_Icc.mp (Fintype.mem_piFinset.mp ha i)
      exact mem_Icc.mpr ⟨Nat.div_pos (Nat.le_of_dvd h1 (hdiv i)) (hd i),
        (Nat.div_le_self _ _).trans h2⟩
    · exact fun e h h' => hav e h fun i => (h' i).trans (hdc i)
  refine le_trans (mass_mono ht.le hsub) (le_of_eq ?_)
  change mass (S.image f) t = wt d * mass S t
  rw [mass,mass,sum_image hi.injOn,← mul_div_assoc,mul_sum]
  congr 1
  refine sum_congr rfl fun a _ => ?_
  simp only [wt,f,Nat.cast_mul,mul_inv,prod_mul_distrib]
  ring

private lemma avoid_product (b : Ix k → ℝ) {t : ℝ} (ht : 0 < t) (D : Finset (Test k)) :
    exp (-(2 * ∑ q ∈ D, wt (test q))) * mass (box b t) t ≤
      mass (avoid (box b t) (D.image test)) t := by
  induction D using Finset.induction_on with
  | empty => simp [avoid]
  | @insert q D hq ih =>
    let S := avoid (box b t) (D.image test)
    have hs : mult (test q) S ⊆ S := filter_subset _ _
    have he : avoid (box b t) ((insert q D).image test) = S \ mult (test q) S := by
      ext a
      rw [Finset.mem_sdiff]
      simp only [S,image_insert,avoid,mult,mem_filter,forall_mem_insert]
      tauto
    rw [he,mass_diff hs,sum_insert hq,mul_add,neg_add,exp_add,mul_assoc]
    refine le_trans (mul_le_mul_of_nonneg_left ih (exp_nonneg _)) ?_
    have hab : mass (mult (test q) S) t ≤ wt (test q)*mass S t :=
      avoided_bound b ht _ (test_pos q)
    have hfac := mul_le_mul_of_nonneg_right (lower_factor q) (mass_nonneg S ht.le)
    change exp (-(2*wt (test q))) * mass S t ≤ _
    linarith

private lemma box_lower (b : Ix k → ℝ) {t : ℝ} (ht : 0 < t) :
    exp (-(2 * ∑' q : Test k, wt (test q))) * mass (box b t) t ≤
      mass ((box b t).filter ordered) t := by
  let U := (box b t).filter (fun a => ¬ ordered a)
  have h : ∀ a ∈ U, ∃ q : Test k, ∀ i, test q i ∣ a i := by
    intro a ha
    have h' := (mem_filter.mp ha).2
    rw [test_criterion] at h'
    push Not at h'
    exact h'
  choose q hq using h
  let D := U.attach.image (fun a : ↥U => q a.val a.property)
  have he : avoid (box b t) (D.image test) ⊆ (box b t).filter ordered := by
    intro a ha
    obtain ⟨ha,hd⟩ := mem_filter.mp ha
    refine mem_filter.mpr ⟨ha,?_⟩
    by_contra ho
    have hu : a ∈ U := mem_filter.mpr ⟨ha,ho⟩
    have hu' : q a hu ∈ D := mem_image.mpr ⟨⟨a,hu⟩,mem_attach _ _,rfl⟩
    exact hd _ (mem_image_of_mem _ hu') (hq a hu)
  refine le_trans ?_ ((avoid_product b ht D).trans (mass_mono ht.le he))
  apply mul_le_mul_of_nonneg_right _ (mass_nonneg _ ht.le)
  rw [exp_le_exp,neg_le_neg_iff]
  exact mul_le_mul_of_nonneg_left ((test_summable k).sum_le_tsum D (fun _ _ => wt_nonneg _))
    (by norm_num)

private def tuples (k n : ℕ) := Fintype.piFinset fun _ : Fin k => Icc 1 n
private def val {k : ℕ} (x : Fin k → ℕ) := ∏ i, x i
private def diag (k n : ℕ) : ℝ :=
  ∑ z ∈ (tuples k n ×ˢ tuples k n).filter (fun z => val z.1 = val z.2), (val z.1 : ℝ)⁻¹

private lemma val_range {n : ℕ} {x : Fin k → ℕ} (hx : x ∈ tuples k n) :
    0 < val x ∧ val x ≤ n^k := by
  constructor
  · exact prod_pos fun i _ => (mem_Icc.mp (Fintype.mem_piFinset.mp hx i)).1
  · simpa [val] using (prod_le_pow_card univ x n fun i _ =>
      (mem_Icc.mp (Fintype.mem_piFinset.mp hx i)).2)

private def dens (k : ℕ) := exp (-(2 * ∑' q : Test k, wt (test q)))

private lemma box_density {t : ℝ} (ht : 0 < t) (k : ℕ) :
    dens k * t^(k^2) ≤ mass ((box (k := k) (fun _ => t) 1).filter ordered) 1 := by
  let b : Ix k → ℝ := fun _ => t
  have hsum : t ≤ ∑ i ∈ Icc 1 ⌊exp t⌋₊, (i : ℝ)⁻¹ := by
    have h := log_add_one_le_harmonic ⌊exp t⌋₊
    rw [harmonic_eq_sum_Icc] at h
    push_cast at h
    exact (le_log_iff_exp_le (by positivity)).mpr (Nat.lt_floor_add_one _).le |>.trans h
  have hbox : t^(k^2) ≤ mass (box b 1) 1 := by
    unfold mass wt box
    simp only [b,mul_one,one_pow,div_one]
    rw [← prod_univ_sum (fun _ : Ix k => Icc 1 ⌊exp t⌋₊) (fun _ n => (n : ℝ)⁻¹)]
    simpa [Ix,sq] using (pow_le_pow_left₀ ht.le hsum (k*k))
  exact (mul_le_mul_of_nonneg_left hbox (show 0 ≤ dens k from exp_nonneg _)).trans
    (box_lower b (t := 1) one_pos)

private lemma weight_eq (a : Mat k) : wt a = (val (row a) : ℝ)⁻¹ := by
  rw [wt,prod_inv_distrib,← Nat.cast_prod,Fintype.prod_prod_type]
  rfl

private lemma row_col_eq (a : Mat k) : (∏ i, row a i) = ∏ i, col a i :=
  Finset.prod_comm (s := univ) (t := univ) (f := fun i j => a (i,j))

private lemma unique_pair {a c : Mat k} (ha : ordered a) (hc : ordered c)
    (hpos : 0 < ∏ i, row a i) (e : (row a,col a) = (row c,col c)) : a = c := by
  exact (canonical (row a) (col a) (row_col_eq a) hpos).unique
    ⟨ha,rfl,rfl⟩ ⟨hc,(congrArg Prod.fst e).symm,(congrArg Prod.snd e).symm⟩

private lemma sum_inject {α β : Type} {s : Finset α} {r : Finset β}
    (f : α → β) (u : α → ℝ) (v : β → ℝ) (hn : ∀ b, 0 ≤ v b) (he : ∀ a, u a = v (f a))
    (hi : Set.InjOn f s) (hm : ∀ a ∈ s, f a ∈ r) :
    (∑ a ∈ s, u a) ≤ ∑ b ∈ r, v b := by
  classical
  have hsub : s.image f ⊆ r := by
    intro b hb
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hb
    exact hm a ha
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg hsub (fun b _ _ => hn b))
  rw [sum_image hi]
  exact (sum_congr rfl (fun a _ => he a)).le

private lemma inject_weight {n : ℕ} (U : Finset (Mat k))
    (hr : ∀ a ∈ U, row a ∈ tuples k n)
    (hc : ∀ a ∈ U, col a ∈ tuples k n) (ho : ∀ a ∈ U, ordered a) :
    mass U 1 ≤ diag k n := by
  rw [mass,one_pow,div_one,diag]
  refine sum_inject (fun a => (row a,col a)) wt (fun z => (val z.1:ℝ)⁻¹)
    (fun _ => by positivity) weight_eq ?_ ?_
  · intro a ha c h e
    exact unique_pair (ho a ha) (ho c h) (val_range (hr a ha)).1 e
  · intro a ha
    exact mem_filter.mpr ⟨mem_product.mpr ⟨hr a ha,hc a ha⟩,row_col_eq a⟩

private lemma diagonal_lower {t : ℝ} (ht : 0 < t) (k : ℕ) :
    dens k * t^(k^2) ≤ diag k (⌊exp t⌋₊^k) := by
  let b : Ix k → ℝ := fun _ => t
  let U := (box b 1).filter ordered
  let n := ⌊exp t⌋₊^k
  have hp {a : Mat k} (ha : a ∈ U) (u : Ix k) : a u ∈ Icc 1 ⌊exp t⌋₊ := by
    simpa [b] using Fintype.mem_piFinset.mp (mem_filter.mp ha).1 u
  have hr {a : Mat k} (ha : a ∈ U) : row a ∈ tuples k n := by
    apply Fintype.mem_piFinset.mpr
    intro i
    exact mem_Icc.mpr (val_range (x := fun j => a (i,j))
      (Fintype.mem_piFinset.mpr (fun j => hp ha _)))
  have hc {a : Mat k} (ha : a ∈ U) : col a ∈ tuples k n := by
    apply Fintype.mem_piFinset.mpr
    intro j
    exact mem_Icc.mpr (val_range (x := fun i => a (i,j))
      (Fintype.mem_piFinset.mpr (fun i => hp ha _)))
  exact (box_density ht k).trans (inject_weight U (fun _ ha => hr ha) (fun _ ha => hc ha)
    (fun _ ha => (mem_filter.mp ha).2))

open MeasureTheory intervalIntegral CubicZetaEulerTruncation
open scoped ComplexConjugate

private def wave (m : ℕ) (t : ℝ) : ℂ :=
  ((√(m:ℝ))⁻¹ : ℝ) * Complex.exp (((-log m * t : ℝ) : ℂ) * Complex.I)

private def dir (N : ℕ) (t : ℝ) := ∑ m ∈ Icc 1 N, wave m t

private def amp (k N : ℕ) (t : ℝ) := ‖dir N t‖^(2*k)

private def kernel (a b : ℝ) (m n : ℕ) :=
  let v := log n - log m
  (√(m:ℝ))⁻¹ * (√(n:ℝ))⁻¹ * (if v = 0 then b-a else (sin (v*b)-sin (v*a))/v)

private lemma cwave (m : ℕ) : Continuous (wave m) := by unfold wave; fun_prop
private lemma cdir (n : ℕ) : Continuous (dir n) :=
  continuous_finsetSum _ (fun m _ => cwave m)
private lemma camp (k n : ℕ) : Continuous (amp k n) := (cdir n).norm.pow _

private lemma wave_pow {m : ℕ} (hm : 0 < m) (t : ℝ) : wave m t = (m:ℂ)^(-spectral t) := by
  have h : (0:ℝ) < m := by exact_mod_cast hm
  rw [wave,Complex.cpow_def_of_ne_zero (by exact_mod_cast hm.ne' : (m:ℂ) ≠ 0),
    ← Complex.ofReal_natCast,← Complex.ofReal_log h.le,Real.sqrt_eq_rpow,
    Real.rpow_def_of_pos h,← Real.exp_neg,Complex.ofReal_exp,← Complex.exp_add]
  unfold spectral
  push_cast
  congr 1
  ring

private lemma dir_eq (n : ℕ) (t : ℝ) :
    dir n t = ∑ i ∈ range n, ((i+1:ℕ):ℂ)^(-spectral t) := by
  unfold dir
  rw [show Icc 1 n = Ico 1 (n+1) by ext m; simp, Finset.sum_Ico_eq_sum_range,
    Nat.add_sub_cancel]
  apply sum_congr rfl
  intro i _
  rw [Nat.add_comm 1 i,wave_pow (by omega)]

private lemma wave_mul {m n : ℕ} (hm : 0 < m) (hn : 0 < n) (t : ℝ) :
    wave m t * wave n t = wave (m*n) t := by
  have hm' : (0:ℝ) < m := by exact_mod_cast hm
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  rw [wave,wave,wave,Nat.cast_mul,Real.sqrt_mul hm'.le,log_mul hm'.ne' hn'.ne',
    mul_inv,Complex.ofReal_mul,mul_mul_mul_comm,← Complex.exp_add]
  push_cast
  ring_nf

private lemma dir_pow (k n : ℕ) (t : ℝ) :
    dir n t ^ k = ∑ x ∈ tuples k n, wave (val x) t := by
  have e : (dir n t)^k = ∏ _ : Fin k, dir n t := by simp
  rw [e,dir,prod_univ_sum (fun _ : Fin k => Icc 1 n) (fun _ m => wave m t)]
  apply sum_congr rfl
  intro x hx
  have hp (i) : 0 < x i := (mem_Icc.mp (Fintype.mem_piFinset.mp hx i)).1
  have hprod (S : Finset (Fin k)) : (∏ i ∈ S, wave (x i) t) = wave (∏ i ∈ S, x i) t := by
    induction S using Finset.induction_on with
    | empty => simp [wave]
    | @insert i s hi ih => rw [prod_insert hi,prod_insert hi,ih,wave_mul (hp i) (prod_pos (fun j _ => hp j))]
  exact hprod univ

private lemma wave_re (m n : ℕ) (t : ℝ) :
    (wave m t * conj (wave n t)).re = (√(m:ℝ))⁻¹ * (√(n:ℝ))⁻¹ * cos ((log n-log m)*t) := by
  rw [wave,wave,map_mul,Complex.conj_ofReal,← Complex.exp_conj,map_mul,
    Complex.conj_I,Complex.conj_ofReal,mul_mul_mul_comm,← Complex.exp_add]
  rw [show ((-log m * t:ℝ):ℂ)*Complex.I + ((-log n*t:ℝ):ℂ)*(-Complex.I) =
    (((log n-log m)*t:ℝ):ℂ)*Complex.I by push_cast; ring,← Complex.ofReal_mul,
    Complex.re_ofReal_mul,Complex.exp_ofReal_mul_I_re]

private lemma kernel_eq (a b : ℝ) (m n : ℕ) :
    (∫ t in a..b, (wave m t * conj (wave n t)).re) = kernel a b m n := by
  unfold kernel
  simp only [wave_re,intervalIntegral.integral_const_mul]
  split_ifs with h
  · simp [h]
  · rw [integral_comp_mul_left cos h,integral_cos,smul_eq_mul,div_eq_inv_mul]

private lemma energy (k n : ℕ) (a b : ℝ) :
    (∫ t in a..b, amp k n t) = ∑ z ∈ tuples k n ×ˢ tuples k n,
      kernel a b (val z.1) (val z.2) := by
  have e (t) : amp k n t = ∑ z ∈ tuples k n ×ˢ tuples k n,
      (wave (val z.1) t * conj (wave (val z.2) t)).re := by
    have h := Complex.mul_conj (dir n t ^ k)
    rw [Complex.normSq_eq_norm_sq,norm_pow,← pow_mul,mul_comm k,dir_pow] at h
    rw [amp,← Complex.ofReal_re (‖dir n t‖^(2*k)),← h]
    simp only [map_sum,Finset.sum_mul_sum,Complex.re_sum,sum_product]
  simp only [e,← kernel_eq]
  exact intervalIntegral.integral_finsetSum fun z _ => (Complex.continuous_re.comp
    ((cwave (val z.1)).mul (cwave (val z.2)).star)).intervalIntegrable _ _

private lemma sep {m n : ℕ} (hp : 0 < m) (h : m < n) :
    (n:ℝ)⁻¹ ≤ log n - log m := by
  have h' : (m:ℝ)+1 ≤ n := by exact_mod_cast h
  have hm : (0:ℝ) < m := by positivity
  have hn : (0:ℝ) < n := by linarith
  rw [← log_div hn.ne' hm.ne']
  refine le_trans ?_ (one_sub_inv_le_log_of_pos (div_pos hn hm))
  rw [inv_div]
  field_simp
  linarith

private lemma kernel_diag (a b : ℝ) (m : ℕ) :
    kernel a b m m = (m:ℝ)⁻¹ * (b-a) := by
  simp only [kernel,sub_self,if_true,← mul_inv,Real.mul_self_sqrt (Nat.cast_nonneg m)]

private lemma kernel_bound {a b : ℝ} (hab : a ≤ b) {u m n N : ℕ}
    (hu : 0 < u) (hum : u ≤ m) (hn : 0 < n) (hnN : n ≤ N) :
    -(4*(N:ℝ)) * (√(u:ℝ))⁻¹ ≤ kernel a b m n := by
  have hm := hu.trans_le hum
  have hN := hn.trans_le hnN
  rcases eq_or_ne m n with e|e
  · rw [e,kernel_diag]
    have := sub_nonneg.mpr hab
    exact le_trans (mul_nonpos_of_nonpos_of_nonneg (by simp) (by positivity)) (by positivity)
  have hgap : (2*(N:ℝ))⁻¹ ≤ |log n-log m| := by
    rcases lt_or_gt_of_ne e with h|h
    · exact (inv_anti₀ (by positivity) (by exact_mod_cast (by omega : n ≤ 2*N) :
        (n:ℝ) ≤ 2*N) |>.trans (by simpa [one_div] using (sep hm h).trans (le_abs_self _)))
    · have e' : ((n+1:ℕ):ℝ) ≤ 2*N := by exact_mod_cast (by omega : n+1 ≤ 2*N)
      rw [abs_sub_comm]
      exact (inv_anti₀ (by positivity) e' |>.trans (by
        simpa [one_div] using (sep hn (Nat.lt_succ_self n)).trans
          ((sub_le_sub_right (log_le_log (by positivity) (Nat.cast_le.mpr h)) _).trans (le_abs_self _))))
  let v := log n-log m
  have hv : v ≠ 0 := abs_pos.mp ((by positivity : 0 < (2*(N:ℝ))⁻¹).trans_le hgap)
  have he : |(sin (v*b)-sin (v*a))/v| ≤ 4*N := by
    rw [abs_div,div_le_iff₀ (abs_pos.mpr hv)]
    refine (abs_sub _ _).trans ((add_le_add (abs_sin_le_one _) (abs_sin_le_one _)).trans ?_)
    refine le_trans ?_ (mul_le_mul_of_nonneg_left hgap (by positivity : 0 ≤ 4*(N:ℝ)))
    field_simp
    norm_num
  have h1 : (√(n:ℝ))⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (Real.one_le_sqrt.mpr (by exact_mod_cast hn))
  have h2 : (√(m:ℝ))⁻¹ ≤ (√(u:ℝ))⁻¹ :=
    inv_anti₀ (by positivity) (Real.sqrt_le_sqrt (by exact_mod_cast hum))
  have h3 : (√(m:ℝ))⁻¹ * (√(n:ℝ))⁻¹ ≤ (√(u:ℝ))⁻¹ :=
    (mul_le_of_le_one_right (by positivity) h1).trans h2
  change _ ≤ _ * (if v = 0 then _ else _)
  rw [if_neg hv,mul_comm (-(4*(N:ℝ)))]
  exact (mul_le_mul_of_nonpos_right h3 (by simp)).trans
    (mul_le_mul_of_nonneg_left (abs_le.mp he).1 (by positivity))

private lemma card_tuples (k n : ℕ) : (tuples k n).card = n^k := by
  simp [tuples,Fintype.card_piFinset,Nat.card_Icc]

private lemma short_lower (k n : ℕ) {a b : ℝ} (hab : a ≤ b) :
    (b-a)*diag k n - 4*((n:ℝ)^k)^3 ≤ ∫ t in a..b, amp k n t := by
  let S := tuples k n ×ˢ tuples k n
  let D (z : (Fin k → ℕ) × (Fin k → ℕ)) := val z.1 = val z.2
  let K (z : (Fin k → ℕ) × (Fin k → ℕ)) := kernel a b (val z.1) (val z.2)
  rw [energy]
  change _ ≤ ∑ z ∈ S, K z
  rw [← sum_filter_add_sum_filter_not S D]
  rw [sub_eq_add_neg]
  apply add_le_add
  · rw [diag,mul_sum]
    apply sum_le_sum
    intro z hz
    have e : val z.1 = val z.2 := (mem_filter.mp hz).2
    simp [K,← e,kernel_diag,mul_comm]
  · let W := S.filter fun z => ¬D z
    have hc : (W.card:ℝ) ≤ (n:ℝ)^k * (n:ℝ)^k := by
      have h := card_le_card (show W ⊆ S from filter_subset _ _)
      rw [show S.card = n^k*n^k by simp [S,card_tuples]] at h
      exact_mod_cast h
    calc
      _ = - (4*((n:ℝ)^k)) * ((n:ℝ)^k * (n:ℝ)^k) := by ring
      _ ≤ - (4*((n:ℝ)^k)) * W.card := mul_le_mul_of_nonpos_left hc (by simp)
      _ = ∑ _ ∈ W, -(4*((n:ℝ)^k)) := by rw [sum_const,nsmul_eq_mul,mul_comm]
      _ ≤ _ := by
        apply sum_le_sum
        intro z hz
        obtain ⟨hx,hy⟩ := mem_product.mp (show z ∈ S from (mem_filter.mp hz).1)
        simpa [K] using kernel_bound hab (by decide : 0 < 1)
          (val_range hx).1 (val_range hy).1 (val_range hy).2

private lemma power_tangent (k : ℕ) {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    y^(k+1) + ((k:ℝ)+1) * (x-y)*y^k ≤ x^(k+1) := by
  rcases hy.eq_or_lt with rfl|hy
  · cases k <;> simp [hx]
  have h := one_add_mul_le_pow (show -2 ≤ x/y-1 by linarith [div_nonneg hx hy.le]) (k+1)
  rw [show 1+(x/y-1) = x/y by ring,div_pow,le_div_iff₀ (by positivity)] at h
  push_cast at h
  refine le_trans (le_of_eq ?_) h
  rw [pow_succ]
  field_simp

private def correction (k : ℕ) (x y : ℂ) := (x * y^k * conj (y^(k+1))).re

private lemma tangent (k : ℕ) (x y : ℂ) :
    ‖y‖^(2*(k+1)) + (2*((k:ℝ)+1)) * correction k x y ≤ ‖y+x‖^(2*(k+1)) := by
  have ident : ‖y+x‖^2 - ‖y‖^2 = 2*(x * conj y).re + ‖x‖^2 := by
    simp only [← Complex.normSq_eq_norm_sq,Complex.normSq_apply,Complex.add_re,
      Complex.add_im,Complex.mul_re,Complex.conj_re,Complex.conj_im]
    ring
  have eq : correction k x y = (x * conj y).re * (‖y‖^2)^k := by
    rw [correction,pow_succ,map_mul,show x * y^k * (conj (y^k) * conj y) = (x * conj y) * (y^k * conj (y^k)) by ring,Complex.mul_conj,Complex.normSq_eq_norm_sq,norm_pow,← pow_mul,mul_comm k 2,
      pow_mul,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im]
    ring
  rw [pow_mul,pow_mul,eq]
  refine le_trans ?_ (power_tangent k (sq_nonneg ‖y+x‖) (sq_nonneg ‖y‖))
  rw [ident]
  nlinarith only [show 0 ≤ ((k:ℝ)+1) * ‖x‖^2 * (‖y‖^2)^k by positivity]

private lemma root_sum (N : ℕ) :
    (∑ i ∈ Icc 1 N, (√(i:ℝ))⁻¹) ≤ 2*√(N:ℝ) := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [sum_Icc_succ_top (by omega)]
    push_cast
    refine (add_le_add_left ih _).trans ?_
    have h : √(N:ℝ) ≤ √((N:ℝ)+1) := sqrt_le_sqrt (by linarith)
    rw [← one_div,← le_sub_iff_add_le',div_le_iff₀ (by positivity)]
    nlinarith [Real.sq_sqrt (by positivity : (0:ℝ) ≤ N),
      Real.sq_sqrt (by positivity : (0:ℝ) ≤ N+1),sq_nonneg (√(N:ℝ) - √((N:ℝ)+1))]

private def term (k i n : ℕ) (t : ℝ) := correction k (wave i t) (dir n t)

private lemma cterm (k i n : ℕ) : Continuous (term k i n) :=
  Complex.continuous_re.comp (((cwave i).mul ((cdir n).pow k)).mul ((cdir n).pow (k+1)).star)

private lemma tail_expansion (k n i : ℕ) (hi : 0 < i) (t : ℝ) :
    term k i n t = ∑ z ∈ tuples k n ×ˢ tuples (k+1) n,
      (wave (i*val z.1) t * conj (wave (val z.2) t)).re := by
  rw [term,correction,dir_pow,dir_pow,map_sum,mul_sum _ _ (wave i t),sum_mul_sum,
    Complex.re_sum,sum_product]
  apply sum_congr rfl
  intro x hx
  rw [wave_mul hi (val_range hx).1,Complex.re_sum]

private lemma tail_integral (k n i : ℕ) (hn : 0 < n) (hi : 0 < i) {a b : ℝ} (hab : a ≤ b) :
    -(4*((n:ℝ)^(k+1))^3) * (√(i:ℝ))⁻¹ ≤ ∫ t in a..b, term k i n t := by
  let S := tuples k n ×ˢ tuples (k+1) n
  have eq : (∫ t in a..b, term k i n t) = ∑ z ∈ S, kernel a b (i*val z.1) (val z.2) := by
    simp only [tail_expansion k n i hi,← kernel_eq]
    exact intervalIntegral.integral_finsetSum fun z _ => (Complex.continuous_re.comp
      ((cwave (i*val z.1)).mul (cwave (val z.2)).star)).intervalIntegrable _ _
  rw [eq]
  have hc : (S.card:ℝ) ≤ ((n:ℝ)^(k+1))^2 := by
    have e : S.card = n^k*n^(k+1) := by simp [S,card_tuples]
    rw [e,sq]
    exact_mod_cast Nat.mul_le_mul_right _ (Nat.pow_le_pow_right hn (by omega : k ≤ k+1))
  let B := -(4*(n:ℝ)^(k+1)) * (√(i:ℝ))⁻¹
  have hnB : B ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (by simp) (by positivity)
  calc
    _ = ((n:ℝ)^(k+1))^2 * B := by unfold B; ring
    _ ≤ S.card * B := mul_le_mul_of_nonpos_right hc hnB
    _ = ∑ _ ∈ S, B := by rw [sum_const,nsmul_eq_mul]
    _ ≤ _ := by
      apply sum_le_sum
      intro z hz
      obtain ⟨hx,hy⟩ := mem_product.mp hz
      have hum : i ≤ i*val z.1 := Nat.le_mul_of_pos_right _ (val_range hx).1
      simpa [B] using kernel_bound hab hi hum (val_range hy).1 (val_range hy).2

private lemma tangent_term (k n N : ℕ) (hnN : n ≤ N) (t : ℝ) :
    amp (k+1) n t + (2*((k:ℝ)+1)) * (∑ i ∈ Ioc n N,term k i n t) ≤ amp (k+1) N t := by
  have he : dir n t + (∑ i ∈ Ioc n N, wave i t) = dir N t := by
    have e (m : ℕ) : Icc 1 m = Ioc 0 m := by ext; simp [Nat.succ_le_iff]
    simp only [dir,e]
    exact sum_Ioc_consecutive _ (Nat.zero_le _) hnN
  have h := tangent k (∑ i ∈ Ioc n N, wave i t) (dir n t)
  rw [he] at h
  simpa only [amp,term,correction,sum_mul,Complex.re_sum] using h

private lemma fixed_bound (k n N : ℕ) (hn : 0 < n) (hnN : n ≤ N) {a b : ℝ} (hab : a ≤ b) :
    (b-a)*diag (k+1) n - 4*((n:ℝ)^(k+1))^3 -
        16*((k:ℝ)+1)*((n:ℝ)^(k+1))^3*√(N:ℝ) ≤ ∫ t in a..b,amp (k+1) N t := by
  let H := 2*((k:ℝ)+1)
  let B := -(4*((n:ℝ)^(k+1))^3)
  have hB : B ≤ 0 := by unfold B; simp
  have hi (i) (_ : i ∈ Ioc n N) := (cterm k i n).intervalIntegrable a b (μ := volume)
  have hsum : B * (2 * √(N:ℝ)) ≤ ∫ t in a..b, ∑ i ∈ Ioc n N, term k i n t := by
    rw [intervalIntegral.integral_finsetSum hi]
    have hc := sum_le_sum_of_subset_of_nonneg (f := fun i : ℕ => (√(i:ℝ))⁻¹)
      (show Ioc n N ⊆ Icc 1 N from fun i h => mem_Icc.mpr
        ⟨Nat.zero_lt_of_lt (mem_Ioc.mp h).1,(mem_Ioc.mp h).2⟩) (fun _ _ _ => by positivity)
    refine (mul_le_mul_of_nonpos_left (hc.trans (root_sum N)) hB).trans ?_
    rw [mul_sum]
    exact sum_le_sum fun i h => tail_integral k n i hn (Nat.zero_lt_of_lt (mem_Ioc.mp h).1) hab
  have hcont : Continuous (fun t => ∑ i ∈ Ioc n N, term k i n t) :=
    continuous_finsetSum _ (fun i _ => cterm k i n)
  have hpoint := intervalIntegral.integral_mono_on hab
    (((camp (k+1) n).add (continuous_const.mul hcont :
      Continuous (fun t => H * ∑ i ∈ Ioc n N, term k i n t))).intervalIntegrable (μ := volume) _ _)
    ((camp (k+1) N).intervalIntegrable _ _) (fun t _ => tangent_term k n N hnN t)
  change (∫ t in a..b, amp (k+1) n t + H * ∑ i ∈ Ioc n N, term k i n t) ≤ _ at hpoint
  rw [intervalIntegral.integral_add ((camp (k+1) n).intervalIntegrable _ _)
    (hcont.intervalIntegrable _ _ |>.const_mul H),intervalIntegral.integral_const_mul] at hpoint
  have hl := add_le_add (short_lower (k+1) n hab)
    (mul_le_mul_of_nonneg_left hsum (by unfold H; positivity : 0 ≤ H))
  refine le_trans (le_of_eq ?_) (hl.trans hpoint)
  unfold H B; ring

private lemma log_power_top {k : ℕ} (hk : 0 < k) :
    Tendsto (fun T : ℝ => log T^(k^2)) atTop atTop :=
  (tendsto_pow_atTop (by positivity : k^2 ≠ 0)).comp tendsto_log_atTop

private lemma choose_short (k : ℕ) (hk : 0 < k) {T : ℝ} (hT : 1 < T) :
    ∃ n : ℕ, 0 < n ∧ n ≤ ⌈T⌉₊ ∧ ((n:ℝ)^k)^3 ≤ √T ∧
      (dens k * (1/(6*(k:ℝ)^2))^(k^2)) * log T^(k^2) ≤ diag k n := by
  let t := 1 / (6*(k:ℝ)^2) * log T
  have ht : 0 < t := mul_pos (by positivity) (log_pos hT)
  let m := ⌊exp t⌋₊
  have hm : 1 ≤ m := (Nat.one_le_floor_iff _).mpr (one_le_exp ht.le)
  have hc : ((↑(m^k : ℕ):ℝ)^k)^3 ≤ √T := by
    push_cast
    have hh := pow_le_pow_left₀ (by positivity : (0:ℝ) ≤ m) (Nat.floor_le (exp_pos t).le) k
    refine (pow_le_pow_left₀ (by positivity) (pow_le_pow_left₀ (by positivity) hh k) 3).trans ?_
    rw [← exp_nat_mul,← exp_nat_mul,← exp_nat_mul]
    push_cast
    rw [show 3*((k:ℝ)*(k*t)) = log T/2 by unfold t; field_simp; ring,exp_half,
      exp_log (by linarith)]
  have hpos : 0 < m^k := by positivity
  refine ⟨m^k,hpos,?_,hc,?_⟩
  · have h1 : (1:ℝ) ≤ ↑(m^k : ℕ) := by exact_mod_cast hpos
    have hle := le_self_pow₀ h1 hk.ne'
    have hle' := le_self_pow₀ (one_le_pow₀ h1 (n := k)) (by decide : (3:ℕ) ≠ 0)
    have : (↑(m^k : ℕ) : ℝ) ≤ ⌈T⌉₊ := hle.trans (hle'.trans (hc.trans
      ((sqrt_le_self_iff.mpr (.inr hT.le)).trans (Nat.le_ceil _))))
    exact_mod_cast this
  · rw [mul_assoc,← mul_pow]
    exact diagonal_lower ht k

private lemma fixed_lower (k : ℕ) (hk : 0 < k) : ∃ c : ℝ, 0 < c ∧ ∀ᶠ T : ℝ in atTop,
    c*(T*log T^(k^2)) ≤ ∫ t in T/2..T, amp k ⌈T⌉₊ t := by
  obtain _|k := k
  · omega
  let d := dens (k+1) * (1 / (6*((k+1:ℕ):ℝ)^2))^((k+1)^2)
  have hd : 0 < d := by unfold d dens; positivity
  refine ⟨d/4,by positivity,?_⟩
  filter_upwards [eventually_gt_atTop (1:ℝ), ((log_power_top hk).const_mul_atTop
    (by positivity : 0 < d/4)).eventually (eventually_ge_atTop (4+32*((k:ℝ)+1)))] with T hT hbig
  obtain ⟨n,hn,hle,hsmall,hD⟩ := choose_short (k+1) hk hT
  have ht : 0 < T := by linarith
  have h1 : ((n:ℝ)^(k+1))^3 ≤ T := hsmall.trans (sqrt_le_self_iff.mpr (.inr hT.le))
  have h2 : ((n:ℝ)^(k+1))^3 * √(⌈T⌉₊:ℝ) ≤ 2*T := by
    have hN : (⌈T⌉₊:ℝ) ≤ 4*T := by linarith [Nat.ceil_lt_add_one ht.le]
    refine (mul_le_mul hsmall (sqrt_le_sqrt hN) (by positivity) (by positivity)).trans ?_
    rw [sqrt_mul (by norm_num),show √(4:ℝ) = 2 by norm_num,← mul_assoc,mul_comm _ 2,
      mul_assoc,Real.mul_self_sqrt ht.le]
  have hD' : d*log T^((k+1)^2) ≤ diag (k+1) n := hD
  have hh := mul_le_mul_of_nonneg_left hD' (show 0 ≤ T-T/2 by linarith)
  have hh' := mul_le_mul_of_nonneg_left h2 (by positivity : (0:ℝ) ≤ 16*(k+1))
  refine le_trans ?_ (fixed_bound k n _ hn hle (show T/2 ≤ T by linarith))
  linarith only [h1,hh,hh',mul_le_mul_of_nonneg_left hbig ht.le]

private def zamp (k : ℕ) (t : ℝ) := ‖riemannZeta (spectral t)‖^(2*k)
private def Z (k : ℕ) (T : ℝ) := ∫ t in (0:ℝ)..T, zamp k t

private lemma czamp (k : ℕ) : Continuous (zamp k) := by
  have hc : Continuous spectral := by unfold spectral; fun_prop
  have hz : Continuous (fun t => riemannZeta (spectral t)) := by
    apply continuous_iff_continuousAt.mpr
    intro t
    have h : spectral t ≠ 1 := by
      intro e
      have := congrArg Complex.re e
      norm_num [spectral,Complex.mul_re] at this
    exact (differentiableAt_riemannZeta h).continuousAt.comp hc.continuousAt
  exact hz.norm.pow _

private lemma perturbed_pow {x y C δ r : ℝ} {d : ℕ} (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hC : 0 ≤ C) (hδ : 0 < δ) (hr : (1+δ)^d ≤ r) (h : x-y ≤ C) :
    x^d ≤ r*y^d + (C/δ+C)^d := by
  by_cases h' : C ≤ δ*y
  · have h1 : x ≤ (1+δ)*y := by linarith
    refine (pow_le_pow_left₀ hx h1 d).trans ?_
    rw [mul_pow]
    exact (mul_le_mul_of_nonneg_right hr (by positivity)).trans (le_add_of_nonneg_right (by positivity))
  · have h1 := (le_div_iff₀ hδ).mpr (show y*δ ≤ C by linarith)
    have hr' : 0 ≤ r := (by positivity : 0 ≤ (1+δ)^d).trans hr
    exact (pow_le_pow_left₀ hx (show x ≤ C/δ+C by linarith) d).trans
      (le_add_of_nonneg_left (by positivity))

private lemma compare (k : ℕ) {r : ℝ} (hr : 1 < r) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (N : ℕ) (t : ℝ), 1 ≤ t → t ≤ N → (N:ℝ) ≤ 100*t →
      amp k N t ≤ r*zamp k t+C ∧ zamp k t ≤ r*amp k N t+C := by
  have h : Tendsto (fun δ : ℝ => (1+δ)^(2*k)) (𝓝[>] 0) (𝓝 1) := by
    simpa using ((tendsto_const_nhds (x := (1:ℝ))).add
      (show Tendsto (fun δ : ℝ => δ) (𝓝[>] 0) (𝓝 0) from
       tendsto_id.mono_left nhdsWithin_le_nhds)).pow (2*k)
  have ev : ∀ᶠ δ : ℝ in 𝓝[>] 0, 0 < δ := self_mem_nhdsWithin
  obtain ⟨δ,hδ,hpow⟩ := (ev.and (h.eventually_lt_const hr)).exists
  obtain ⟨B,hB,htrunc⟩ := zeta_long_truncation
  refine ⟨(B/δ+B)^(2*k),by positivity,?_⟩
  intro N t ht htN hN
  have h1 := htrunc N t ht htN hN
  rw [← dir_eq] at h1
  have he := h1.trans (mul_le_of_le_one_right hB
    (Real.rpow_le_one_of_one_le_of_nonpos (ht.trans htN) (by norm_num)))
  obtain ⟨hl,hu⟩ := abs_le.mp ((abs_norm_sub_norm_le _ _).trans he)
  exact ⟨perturbed_pow (norm_nonneg _) (norm_nonneg _) hB hδ hpow.le (by linarith only [hl]),
    perturbed_pow (norm_nonneg _) (norm_nonneg _) hB hδ hpow.le hu⟩

private lemma integrate_affine {f g : ℝ → ℝ} {r C a b : ℝ}
    (hf : Continuous f) (hg : Continuous g) (hab : a ≤ b)
    (h : ∀ t ∈ Set.Icc a b, f t ≤ r*g t + C) :
    (∫ t in a..b, f t) ≤ r * (∫ t in a..b,g t) + (b-a)*C := by
  have h' : (∫ t in a..b, f t) ≤ ∫ t in a..b,r*g t + C :=
    intervalIntegral.integral_mono_on hab (hf.intervalIntegrable _ _)
      (((continuous_const.mul hg).add continuous_const).intervalIntegrable _ _) h
  rwa [intervalIntegral.integral_add ((hg.intervalIntegrable _ _).const_mul r)
      intervalIntegrable_const, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const,smul_eq_mul] at h'

private lemma zeta_lower (k : ℕ) (hk : 0 < k) : ∃ d : ℝ, 0 < d ∧ ∀ᶠ T : ℝ in atTop,
    d*(T*log T^(k^2)) ≤ Z k T := by
  obtain ⟨c,hc,hfix⟩ := fixed_lower k hk
  obtain ⟨C,hC,hcmp⟩ := compare k (by norm_num : (1:ℝ) < 2)
  refine ⟨c/4,by positivity,?_⟩
  filter_upwards [eventually_gt_atTop (2:ℝ),hfix, ((log_power_top hk).const_mul_atTop
    hc).eventually (eventually_ge_atTop C)] with T hT hT' hbig
  have h0 : 0 < T := by linarith
  have h1 : T/2 ≤ T := by linarith
  have h2 := Nat.ceil_lt_add_one h0.le
  have hi := integrate_affine (r := 2) (C := C) (camp k ⌈T⌉₊) (czamp k) h1
    (fun t ht => (hcmp _ _ (by linarith [ht.1]) (ht.2.trans (Nat.le_ceil _))
      (by linarith [ht.1])).1)
  have hsub : (∫ t in T/2..T,zamp k t) ≤ Z k T :=
    intervalIntegral.integral_mono_interval (by linarith) h1 le_rfl
      (Eventually.of_forall fun t => pow_nonneg (norm_nonneg _) _) ((czamp k).intervalIntegrable _ _)
  linarith only [hi,hsub,hT',mul_le_mul_of_nonneg_left hbig h0.le]

private def stop (T : ℝ) (j : ℕ) := min ((j:ℝ)+1) T
private def blocks (T : ℝ) := Ico 2 (⌊T⌋₊+1)
private def acc (g : ℕ → ℝ → ℝ) (T : ℝ) :=
  ∑ j ∈ blocks T, ∫ t in (j:ℝ)..stop T j, g j t
private def moving (k j : ℕ) := amp k ⌈4*(j:ℝ)⌉₊
private def P (k : ℕ) := acc (moving k)

private lemma lower_stop {T : ℝ} {j : ℕ} (hj : j ∈ blocks T) : (j:ℝ) ≤ stop T j := by
  obtain ⟨hl,hu⟩ := mem_Ico.mp hj
  have hu' : j ≤ ⌊T⌋₊ := by omega
  have ht : 0 ≤ T := by
    by_contra! h
    rw [Nat.floor_eq_zero.mpr (by linarith : T < 1)] at hu'
    omega
  exact le_min (by linarith) ((Nat.le_floor_iff ht).mp hu')

private lemma block_nonneg (k : ℕ) {T : ℝ} {j : ℕ} (hj : j ∈ blocks T) :
    0 ≤ ∫ t in (j:ℝ)..stop T j, moving k j t :=
  intervalIntegral.integral_nonneg (lower_stop hj) (fun _ _ => pow_nonneg (norm_nonneg _) _)

private lemma P_mono (k : ℕ) : Monotone (P k) := by
  intro a b hab
  have hs : blocks a ⊆ blocks b := Ico_subset_Ico le_rfl (Nat.succ_le_succ (Nat.floor_mono hab))
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg hs (fun j h _ => block_nonneg k h))
  exact sum_le_sum fun j h => intervalIntegral.integral_mono_interval le_rfl (lower_stop h)
    (min_le_min_left _ hab) (Eventually.of_forall fun t => pow_nonneg (norm_nonneg _) _)
    ((camp _ _).intervalIntegrable _ _)

private lemma P_nonneg (k : ℕ) (T : ℝ) : 0 ≤ P k T :=
  sum_nonneg fun _ h => block_nonneg k h

private lemma acc_const {g : ℝ → ℝ} (hg : Continuous g) {T : ℝ} (hT : 2 ≤ T) :
    acc (fun _ => g) T = ∫ t in (2:ℝ)..T,g t := by
  let r := fun j : ℕ => min (j:ℝ) T
  have he (j : ℕ) (hj : j ∈ blocks T) : (j:ℝ) = r j :=
    (min_eq_left ((lower_stop hj).trans (min_le_right _ T))).symm
  have h2 : 2 ≤ ⌊T⌋₊ := (Nat.le_floor_iff (by linarith : 0 ≤ T)).mpr (by simpa using hT)
  have hs : r 2 = 2 := by simp [r,min_eq_left hT]
  have hl : r (⌊T⌋₊+1) = T := by simpa [r] using min_eq_right (Nat.lt_floor_add_one T).le
  have e : acc (fun _ => g) T = ∫ t in r 2..r (⌊T⌋₊+1),g t := by
    rw [← sum_integral_adjacent_intervals_Ico (a := r) (show 2 ≤ ⌊T⌋₊+1 by omega)
      (fun _ _ => hg.intervalIntegrable _ _)]
    apply sum_congr rfl
    intro j hj
    rw [he j hj,show stop T j = r (j+1) by simp [r,stop]]
  rw [e,hs,hl]

private lemma acc_cmp {g f : ℕ → ℝ → ℝ} (hg : ∀ j, Continuous (g j)) (hf : ∀ j, Continuous (f j))
    {r C T : ℝ} (hT : 2 ≤ T) (h : ∀ j ∈ blocks T, ∀ t ∈ Set.Icc (j:ℝ) (stop T j),
      g j t ≤ r*f j t + C) : acc g T ≤ r*acc f T + (T-2)*C := by
  have he : (T-2)*C = acc (fun _ _ => C) T := by
    rw [acc_const continuous_const hT, intervalIntegral.integral_const,smul_eq_mul]
  rw [he,acc,acc,acc,mul_sum,← sum_add_distrib]
  apply sum_le_sum
  intro j hj
  rw [intervalIntegral.integral_const,smul_eq_mul]
  exact integrate_affine (hg j) (hf j) (lower_stop hj) (h j hj)

private lemma moving_compare (k : ℕ) {r : ℝ} (hr : 1 < r) : ∃ C : ℝ, 0 ≤ C ∧
    ∀ T : ℝ, 2 ≤ T → P k T ≤ r*Z k T+C*T ∧ Z k T ≤ r*P k T+C*T := by
  obtain ⟨B,hB,h⟩ := compare k hr
  have hz : 0 ≤ Z k 2 := intervalIntegral.integral_nonneg (by norm_num)
    (fun t _ => pow_nonneg (norm_nonneg _) _)
  refine ⟨B+Z k 2,add_nonneg hB hz,?_⟩
  intro T hT
  have he : acc (fun _ => zamp k) T = Z k T-Z k 2 := by
    rw [acc_const (czamp k) hT,eq_sub_iff_add_eq,add_comm]
    exact intervalIntegral.integral_add_adjacent_intervals ((czamp k).intervalIntegrable _ _)
      ((czamp k).intervalIntegrable _ _)
  have hc (j : ℕ) (hj : j ∈ blocks T) (t : ℝ) (ht : t ∈ Set.Icc (j:ℝ) (stop T j)) :
      moving k j t ≤ r*zamp k t+B ∧ zamp k t ≤ r*moving k j t+B := by
    have hj2 : (2:ℝ) ≤ j := by exact_mod_cast (mem_Ico.mp hj).1
    have h1 := ht.1
    have h2 := ht.2.trans (min_le_left _ T)
    exact h _ _ (by linarith) (by linarith [Nat.le_ceil (4*(j:ℝ))])
      (by linarith [Nat.ceil_lt_add_one (by positivity : 0 ≤ 4*(j:ℝ))])
  have hl := acc_cmp (g := moving k) (f := fun _ => zamp k) (r := r) (C := B)
    (fun _ => camp _ _) (fun _ => czamp _) hT (fun j hj t ht => (hc j hj t ht).1)
  have hu := acc_cmp (f := moving k) (g := fun _ => zamp k) (r := r) (C := B)
    (fun _ => czamp _) (fun _ => camp _ _) hT (fun j hj t ht => (hc j hj t ht).2)
  rw [he] at hl hu
  unfold P
  constructor <;> nlinarith

private lemma negligible {f : ℝ → ℝ} {k : ℕ} (hk : 0 < k) {d : ℝ} (hd : 0 < d)
    (h : ∀ᶠ T : ℝ in atTop, d*(T*log T^(k^2)) ≤ f T) (C : ℝ) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ T : ℝ in atTop, C*T ≤ δ*f T := by
  filter_upwards [h,eventually_gt_atTop (0:ℝ),((log_power_top hk).const_mul_atTop
    (mul_pos hδ hd)).eventually (eventually_ge_atTop C)] with T hT ht hc
  exact (mul_le_mul_of_nonneg_right hc ht.le).trans
    (le_trans (le_of_eq (by ring)) (mul_le_mul_of_nonneg_left hT hδ.le))

private lemma prefix_lower (k : ℕ) (hk : 0 < k) :
    ∃ a : ℝ, 0 < a ∧ ∀ᶠ T : ℝ in atTop, a*(T*log T^(k^2)) ≤ P k T := by
  obtain ⟨d,hd,hz⟩ := zeta_lower k hk
  obtain ⟨C,_,hm⟩ := moving_compare k (by norm_num : (1:ℝ) < 2)
  refine ⟨d/4,by positivity,?_⟩
  filter_upwards [eventually_ge_atTop (2:ℝ),hz,
    negligible hk hd hz C (by norm_num : (0:ℝ) < 1/2)] with T ht h he
  linarith only [h,he,(hm T ht).2]

private lemma squeeze (k : ℕ) (hk : 0 < k) {r : ℝ} (hr : 1 < r) :
    ∀ᶠ T : ℝ in atTop, 0 < P k T ∧ 0 < Z k T ∧ P k T ≤ r*Z k T ∧ Z k T ≤ r*P k T := by
  obtain ⟨d,hd,hz⟩ := zeta_lower k hk
  obtain ⟨a,ha,hp⟩ := prefix_lower k hk
  obtain ⟨q,hq,hqr⟩ := _root_.exists_between hr
  obtain ⟨C,_,hm⟩ := moving_compare k hq
  filter_upwards [eventually_ge_atTop (2:ℝ),hp,hz,negligible hk hd hz C (sub_pos.mpr hqr),
    negligible hk ha hp C (sub_pos.mpr hqr)] with T ht hp' hz' h1 h2
  have hlog : 0 < log T := log_pos (by linarith)
  have ht' : 0 < T := by linarith
  exact ⟨lt_of_lt_of_le (by positivity) hp',lt_of_lt_of_le (by positivity) hz',
    by linarith only [h1,(hm T ht).1],by linarith only [h2,(hm T ht).2]⟩

private lemma ratio (k : ℕ) (hk : 0 < k) :
    Tendsto (fun T => Z k T/P k T) atTop (𝓝 1) := by
  apply tendsto_order.mpr
  constructor
  · intro b hb
    filter_upwards [squeeze k hk (show 1 < 2-b by linarith)] with T h
    rw [lt_div_iff₀ h.1]
    by_cases h0 : b ≤ 0
    · exact (mul_nonpos_of_nonpos_of_nonneg h0 h.1.le).trans_lt h.2.1
    have h1 : b*(2-b) < 1 := by nlinarith [sq_pos_of_ne_zero (sub_ne_zero.mpr hb.ne)]
    exact (mul_le_mul_of_nonneg_left h.2.2.1 (le_of_not_ge h0)).trans_lt
      (by rw [← mul_assoc]; exact mul_lt_of_lt_one_left h.2.1 h1)
  · intro b hb
    obtain ⟨r,hr,hrb⟩ := _root_.exists_between hb
    filter_upwards [squeeze k hk hr] with T h
    exact (div_lt_iff₀ h.1).mpr (h.2.2.2.trans_lt (mul_lt_mul_of_pos_right hrb h.1))

private lemma normalized (k : ℕ) (hk : 0 < k) :
    Tendsto (fun T => T*RiemannZetaMoments.moment k T/P k T) atTop (𝓝 1) := by
  apply (ratio k hk).congr'
  filter_upwards [eventually_gt_atTop (0:ℝ)] with T h
  change Z k T / P k T = T * (1/T * Z k T) / P k T
  rw [← mul_assoc,mul_one_div_cancel h.ne',one_mul]

end MomentComparison
end

open MomentComparison in
theorem OMA.solution : OMA.R_RiemannZetaMoments_moment_isEquiv_R1_H3_R3.H1 := by
  intro k hk F
  have he : F = P k := by
    funext T
    apply Finset.sum_congr rfl
    intro j _
    exact (energy k _ _ _).symm
  rw [he]
  exact ⟨P_mono k,P_nonneg k,prefix_lower k (by omega),normalized k (by omega)⟩


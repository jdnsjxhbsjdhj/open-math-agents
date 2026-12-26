import FormalConjectures.Arxiv.«2607.05739».TanArctanSum

-- SPDX-License-Identifier: Apache-2.0
-- First Lean proof by @HudZah (#327), subsequently shortened by @MMexicann.

/-! Compute the argument of each Gaussian factor using the arcsine formula for arctangent. -/

open Arxiv.«2607.05739» Real Complex Finset

theorem OMA.solution : type_of% @Arxiv.«2607.05739».x_eq_tan_sum_arctan := by
  intro n _
  let z (k : ℕ) := ((⟨1, (k : ℤ)⟩ : GaussianInt) : ℂ)
  have hz k : z k ≠ 0 := by simp [z, Complex.ext_iff]
  have ha k : arg (z k) = Real.arctan k := by
    simp [arg, z, norm_def, normSq_apply, arctan_eq_arcsin, pow_two]
  have hs (s : Finset ℕ) :
      (arg (∏ k ∈ s, z k) : Angle) = ↑(∑ k ∈ s, Real.arctan k) := by
    induction s using Finset.induction_on with
    | empty => simp
    | insert k s hk ih =>
      rw [prod_insert hk, arg_mul_coe_angle (hz k)
        (prod_ne_zero_iff.2 fun j _ => hz j), sum_insert hk, Angle.coe_add, ha, ih]
  have hm : (gaussProd n : ℂ) = ∏ k ∈ Icc 1 n, z k :=
    map_prod GaussianInt.toComplex _ _
  simpa [← hm, tan_arg, x, A, B] using
    congrArg Angle.tan (hs (Icc 1 n))

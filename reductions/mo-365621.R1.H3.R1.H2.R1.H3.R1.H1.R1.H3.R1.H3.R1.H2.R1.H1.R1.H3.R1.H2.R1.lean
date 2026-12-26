import OMAReductions.R_mo_365621_R1_H3_R1_H2_R1_H3_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H3_R1
import Mathlib

-- Credit: @bigdegenenergy

/-!
Explicit-formula + GRH reduction of the generalized Li positivity criterion for
mo-365621.R1.H3.R1.H2.R1.H3.R1.H1.R1.H3.R1.H3.R1.H2.R1.H1.R1.H3.R1.H2.

For a primitive even Dirichlet character `χ` of conductor `d ≥ 2`, put
  `G(w) = d ^ ((1 - w)⁻¹ / 2) * χ.completedLFunction (1 - w)⁻¹`  and  `Φ = G' / G`.
Here `G(w) = ξ(s, χ)` with `s = 1 / (1 - w)` and `ξ(s, χ) = (d / π) ^ (s / 2) Γ(s / 2) L(s, χ)`.

  H1 (Keiper-Li explicit formula, unconditional): the real part of the `n`-th Maclaurin
      coefficient of `Φ` equals the sum, over the zeros `ρ` of the completed L-function
      counted with multiplicity, of `Re (1 - (1 - 1 / ρ) ^ (n + 1))`.  This follows from the
      Hadamard product of `ξ(s, χ)` and `Re B(χ) = - Σ Re (1 / ρ)` (Davenport, ch. 12);
      the family of real parts is absolutely summable because `Σ 1 / |ρ| ^ 2 < ∞`.
  H2 (GRH for these characters): every zero of `χ.completedLFunction` has real part `1 / 2`.

Inside this file we prove: if `Re ρ = 1 / 2` then `‖1 - 1 / ρ‖ = 1`, so each term
`Re (1 - u ^ (n + 1)) ≥ 1 - ‖u‖ ^ (n + 1) = 0`, and the sum is nonnegative.
-/

namespace OMA.R_mo_365621_R1_H3_R1_H2_R1_H3_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H3_R1_H2_R1

open Complex

/-- Hypothesis 1 (Keiper-Li explicit formula for `ξ(s, χ)`). -/
def H1 : Prop :=
  ∀ (d : ℕ) [NeZero d], 2 ≤ d → d % 4 ≠ 2 →
    ∀ χ : DirichletCharacter ℂ d, χ.IsPrimitive → χ.Even →
      let G : ℂ → ℂ := fun w =>
        ((d : ℂ) ^ ((1 - w)⁻¹ / 2)) * χ.completedLFunction (1 - w)⁻¹
      let Φ : ℂ → ℂ := fun w => deriv G w / G w
      ∀ n : ℕ, (iteratedDeriv n Φ 0 / (n.factorial : ℂ)).re =
        ∑' ρ : {ρ : ℂ // χ.completedLFunction ρ = 0},
          (analyticOrderNatAt χ.completedLFunction ρ.val : ℝ) *
            (1 - (1 - 1 / ρ.val) ^ (n + 1)).re

/-- Hypothesis 2 (Generalized Riemann Hypothesis for primitive even characters). -/
def H2 : Prop :=
  ∀ (d : ℕ) [NeZero d], 2 ≤ d → d % 4 ≠ 2 →
    ∀ χ : DirichletCharacter ℂ d, χ.IsPrimitive → χ.Even →
      ∀ ρ : ℂ, χ.completedLFunction ρ = 0 → ρ.re = 1 / 2

private theorem norm_one_sub_inv_of_re_half {ρ : ℂ} (h : ρ.re = 1 / 2) :
    ‖1 - 1 / ρ‖ = 1 := by
  have hρ0 : ρ ≠ 0 := by
    intro h0
    rw [h0, Complex.zero_re] at h
    norm_num at h
  have heq : 1 - 1 / ρ = (ρ - 1) / ρ := by
    field_simp
  have hsq : ‖ρ - 1‖ ^ 2 = ‖ρ‖ ^ 2 := by
    rw [Complex.sq_norm, Complex.sq_norm, Complex.normSq_apply, Complex.normSq_apply]
    simp only [Complex.sub_re, Complex.sub_im, Complex.one_re, Complex.one_im, sub_zero]
    rw [h]
    ring
  have hn : ‖ρ - 1‖ = ‖ρ‖ :=
    (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq
  have hpos : ‖ρ‖ ≠ 0 := norm_ne_zero_iff.mpr hρ0
  rw [heq, norm_div, hn, div_self hpos]

private theorem term_nonneg {ρ : ℂ} (h : ρ.re = 1 / 2) (k : ℕ) :
    0 ≤ (1 - (1 - 1 / ρ) ^ k).re := by
  have hu : ‖(1 - 1 / ρ) ^ k‖ = 1 := by
    rw [norm_pow, norm_one_sub_inv_of_re_half h, one_pow]
  have hle : ((1 - 1 / ρ) ^ k).re ≤ 1 := by
    have := Complex.re_le_norm ((1 - 1 / ρ) ^ k)
    linarith
  rw [Complex.sub_re, Complex.one_re]
  linarith

theorem main : H1 → H2 →
    OMA.R_mo_365621_R1_H3_R1_H2_R1_H3_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H3_R1.H2 := by
  intro h1 h2 d _ hd hdm χ hχ hEven
  intro G Φ n
  have hf := h1 d hd hdm χ hχ hEven n
  refine le_of_le_of_eq ?_ hf.symm
  refine tsum_nonneg fun ρ => ?_
  exact mul_nonneg (Nat.cast_nonneg _)
    (term_nonneg (h2 d hd hdm χ hχ hEven ρ.val ρ.property) (n + 1))

end OMA.R_mo_365621_R1_H3_R1_H2_R1_H3_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H3_R1_H2_R1

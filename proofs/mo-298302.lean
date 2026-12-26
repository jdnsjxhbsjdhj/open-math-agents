import OMAStatements.S_mo_298302
import Mathlib

-- Credit: @pankajarm

namespace OMA.P_mo_298302

open OMA.S_mo_298302
open scoped InnerProductSpace ENNReal

variable {ι H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

omit [CompleteSpace H] in
/-- Parseval's identity for a Hilbert basis, with real squared norms. -/
lemma pars (b : HilbertBasis ι ℂ H) (x : H) :
    HasSum (fun i => ‖⟪b i, x⟫_ℂ‖ ^ 2) (‖x‖ ^ 2) := by
  have h := b.hasSum_inner_mul_inner x x
  have e : (fun i => ⟪x, b i⟫_ℂ * ⟪b i, x⟫_ℂ) = fun i => ((‖⟪b i, x⟫_ℂ‖ ^ 2 : ℝ) : ℂ) := by
    funext i
    rw [← inner_conj_symm, RCLike.conj_mul]
    push_cast
    rfl
  rw [e, inner_self_eq_norm_sq_to_K] at h
  rw [← Complex.hasSum_ofReal, Complex.ofReal_pow]
  exact h

/-- The squared Hilbert-Schmidt norm with respect to `b`, in `ℝ≥0∞`. -/
noncomputable def NN (b : HilbertBasis ι ℂ H) (t : H →L[ℂ] H) : ℝ≥0∞ :=
  ∑' i, ENNReal.ofReal (‖t (b i)‖ ^ 2)

omit [CompleteSpace H] in
lemma pars_e (b : HilbertBasis ι ℂ H) (x : H) :
    ENNReal.ofReal (‖x‖ ^ 2) = ∑' j, ENNReal.ofReal (‖⟪b j, x⟫_ℂ‖ ^ 2) := by
  rw [← (pars b x).tsum_eq,
    ENNReal.ofReal_tsum_of_nonneg (fun _ => by positivity) (pars b x).summable]

lemma NN_adj (b : HilbertBasis ι ℂ H) (t : H →L[ℂ] H) :
    NN b t = NN b (ContinuousLinearMap.adjoint t) := by
  unfold NN
  simp_rw [pars_e b]
  rw [ENNReal.tsum_comm]
  congr 1
  funext j
  congr 1
  funext i
  rw [← ContinuousLinearMap.adjoint_inner_left t (b i) (b j),
    norm_inner_symm (ContinuousLinearMap.adjoint t (b j)) (b i)]

omit [CompleteSpace H] in
lemma NN_comp_le (b : HilbertBasis ι ℂ H) (A t : H →L[ℂ] H) :
    NN b (A * t) ≤ ENNReal.ofReal (‖A‖ ^ 2) * NN b t := by
  unfold NN
  rw [← ENNReal.tsum_mul_left]
  refine ENNReal.tsum_le_tsum fun i => ?_
  rw [← ENNReal.ofReal_mul (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  rw [show (A * t) (b i) = A (t (b i)) from rfl, ← mul_pow]
  gcongr
  exact A.le_opNorm _

lemma hs_iff (b : HilbertBasis ι ℂ H) (t : H →L[ℂ] H) : IsHS b t ↔ NN b t ≠ ⊤ := by
  unfold IsHS NN
  constructor
  · intro h
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ => by positivity) h]
    exact ENNReal.ofReal_ne_top
  · intro h
    refine (ENNReal.summable_toReal h).congr fun i => ?_
    exact ENNReal.toReal_ofReal (by positivity)

end OMA.P_mo_298302

open OMA.S_mo_298302 OMA.P_mo_298302 in
open scoped InnerProductSpace in
theorem OMA.solution : type_of% @OMA.S_mo_298302.main := by
  intro ι H _ _ _ b a
  constructor
  · intro t ht
    set s : H →L[ℂ] H := ((a⁻¹ : (H →L[ℂ] H)ˣ) : H →L[ℂ] H)
    rw [hs_iff] at ht ⊢
    have h1 : NN b (t * s) ≠ ⊤ := by
      rw [NN_adj]
      have e : ContinuousLinearMap.adjoint (t * s) =
          ContinuousLinearMap.adjoint s * ContinuousLinearMap.adjoint t :=
        ContinuousLinearMap.adjoint_comp t s
      rw [e]
      refine ne_top_of_le_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ?_) (NN_comp_le b _ _)
      rwa [← NN_adj]
    rw [mul_assoc]
    exact ne_top_of_le_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top h1) (NN_comp_le b _ _)
  · intro hc
    by_cases hx : ∃ x : H, x ≠ 0
    · obtain ⟨x0, hx0⟩ := hx
      have hxx : ⟪x0, x0⟫_ℂ ≠ 0 := inner_self_ne_zero.mpr hx0
      refine ⟨⟪x0, (a : H →L[ℂ] H) x0⟫_ℂ / ⟪x0, x0⟫_ℂ, ?_⟩
      ext v
      let R : H →L[ℂ] H := (innerSL ℂ x0).smulRight v
      have hR : IsHS b R := by
        unfold IsHS
        refine ((pars b x0).summable.mul_right (‖v‖ ^ 2)).congr fun i => ?_
        simp only [R, ContinuousLinearMap.smulRight_apply, innerSL_apply_apply, norm_smul, mul_pow]
        rw [norm_inner_symm]
      have h : ⟪x0, x0⟫_ℂ • (a : H →L[ℂ] H) v = ⟪x0, (a : H →L[ℂ] H) x0⟫_ℂ • v := by
        have := congrArg (fun T : H →L[ℂ] H => T x0) (hc R hR)
        change (a : H →L[ℂ] H) (R x0) = R ((a : H →L[ℂ] H) x0) at this
        simp only [R, ContinuousLinearMap.smulRight_apply,
          innerSL_apply_apply, map_smul] at this
        exact this
      show (a : H →L[ℂ] H) v = (⟪x0, (a : H →L[ℂ] H) x0⟫_ℂ / ⟪x0, x0⟫_ℂ) • v
      rw [div_eq_mul_inv, mul_comm,
        mul_smul, ← h, smul_smul, inv_mul_cancel₀ hxx, one_smul]
    · simp only [not_exists, not_not] at hx
      refine ⟨0, ?_⟩
      ext v
      rw [hx ((a : H →L[ℂ] H) v), hx ((0 • (1 : H →L[ℂ] H)) v)]

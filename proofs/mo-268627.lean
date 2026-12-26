import OMAStatements.S_mo_268627
import Mathlib

open OMA.S_mo_268627

theorem OMA.solution : type_of% @OMA.S_mo_268627.main := by
  refine ⟨?_, ?_, ?_⟩
  · -- (1) Trace-free decomposition, idempotence, and HE characterization
    intro r hr F γ
    have hrC : (r : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have htr1 : (1 : Matrix (Fin r) (Fin r) ℂ).trace = (r : ℂ) := by
      simp [Matrix.trace, Matrix.diag]
    have htr0 : (traceFree r F).trace = 0 := by
      unfold traceFree
      rw [Matrix.trace_sub, Matrix.trace_smul, htr1, smul_eq_mul, div_mul_cancel₀ _ hrC, sub_self]
    refine ⟨htr0, ?_, ?_⟩
    · unfold traceFree at htr0 ⊢
      rw [htr0, zero_div, zero_smul, sub_zero]
    · constructor
      · rintro rfl
        have htr : (γ • (1 : Matrix (Fin r) (Fin r) ℂ)).trace = (r : ℂ) * γ := by
          rw [Matrix.trace_smul, htr1, smul_eq_mul, mul_comm]
        refine ⟨?_, htr⟩
        unfold traceFree
        rw [htr, mul_div_cancel_left₀ _ hrC, sub_self]
      · rintro ⟨h0, htr⟩
        unfold traceFree at h0
        have heq : F = (F.trace / (r : ℂ)) • (1 : Matrix (Fin r) (Fin r) ℂ) := sub_eq_zero.mp h0
        rwa [htr, mul_div_cancel_left₀ _ hrC] at heq
  · -- (2) Hilbert-Schmidt / Bogomolov-Lubke Pythagorean decomposition
    intro r hr F
    have hrR : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr (by omega)
    have hrC : (r : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have htr1 : (1 : Matrix (Fin r) (Fin r) ℂ).trace = (r : ℂ) := by
      simp [Matrix.trace, Matrix.diag]
    have htr_ct : F.conjTranspose.trace = starRingEnd ℂ F.trace := by
      simp [Matrix.trace, Matrix.diag, Matrix.conjTranspose_apply]
    have hpyth : ((traceFree r F).conjTranspose * traceFree r F).trace =
        (F.conjTranspose * F).trace - ((‖F.trace‖ ^ 2 / (r : ℝ) : ℝ) : ℂ) := by
      unfold traceFree
      set c : ℂ := F.trace / (r : ℂ)
      have hct : (F - c • (1 : Matrix (Fin r) (Fin r) ℂ)).conjTranspose =
          F.conjTranspose - starRingEnd ℂ c • (1 : Matrix (Fin r) (Fin r) ℂ) := by
        ext i j
        by_cases hij : i = j <;>
          simp [Matrix.conjTranspose_apply, Matrix.sub_apply, Matrix.smul_apply,
            Matrix.one_apply, hij, eq_comm]
      rw [hct]
      simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.smul_mul, Matrix.mul_smul,
        Matrix.one_mul, Matrix.mul_one, Matrix.trace_sub, Matrix.trace_smul, htr1, htr_ct,
        smul_eq_mul]
      have hmulc : starRingEnd ℂ c * F.trace = ((‖F.trace‖ ^ 2 / (r : ℝ) : ℝ) : ℂ) := by
        dsimp [c]
        rw [map_div₀, map_natCast, div_mul_eq_mul_div, mul_comm (starRingEnd ℂ F.trace),
            Complex.mul_conj, Complex.normSq_eq_norm_sq]
        push_cast; rfl
      have hmulc2 : F.trace * starRingEnd ℂ c = ((‖F.trace‖ ^ 2 / (r : ℝ) : ℝ) : ℂ) := by
        rw [mul_comm, hmulc]
      have hmulc3 : starRingEnd ℂ c * (c * (r : ℂ)) = ((‖F.trace‖ ^ 2 / (r : ℝ) : ℝ) : ℂ) := by
        have : c * (r : ℂ) = F.trace := div_mul_cancel₀ _ hrC
        rw [this, hmulc]
      have hmulc4 : c * starRingEnd ℂ F.trace = ((‖F.trace‖ ^ 2 / (r : ℝ) : ℝ) : ℂ) := by
        dsimp [c]
        rw [div_mul_eq_mul_div, Complex.mul_conj, Complex.normSq_eq_norm_sq]
        push_cast; rfl
      rw [mul_sub, hmulc, hmulc4, ← mul_assoc, mul_comm c, mul_assoc, hmulc3]
      ring
    have hhs_re : ∀ M : Matrix (Fin r) (Fin r) ℂ,
        (M.conjTranspose * M).trace.re = ∑ i : Fin r, ∑ j : Fin r, ‖M i j‖ ^ 2 := fun M => by
      simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.conjTranspose_apply,
        Complex.re_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.ofReal_re,
          Complex.normSq_eq_norm_sq]
    have hhs_nn : 0 ≤ ((traceFree r F).conjTranspose * traceFree r F).trace.re := by
      rw [hhs_re]
      exact Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => sq_nonneg _
    have hre_eq : ((traceFree r F).conjTranspose * traceFree r F).trace.re =
        (F.conjTranspose * F).trace.re - ‖F.trace‖ ^ 2 / (r : ℝ) := by
      rw [hpyth, Complex.sub_re, Complex.ofReal_re]
    refine ⟨hpyth, by linarith, ?_⟩
    constructor
    · intro heq
      have h0 : ∑ i : Fin r, ∑ j : Fin r, ‖traceFree r F i j‖ ^ 2 = 0 := by
        rw [← hhs_re]; linarith
      ext i j
      have hi := (Finset.sum_eq_zero_iff_of_nonneg fun a _ =>
        Finset.sum_nonneg fun b _ => sq_nonneg ‖traceFree r F a b‖).mp h0 i (Finset.mem_univ i)
      have hj := (Finset.sum_eq_zero_iff_of_nonneg fun b _ =>
        sq_nonneg ‖traceFree r F i b‖).mp hi j (Finset.mem_univ j)
      exact norm_eq_zero.mp (sq_eq_zero_iff.mp hj)
    · intro h0
      rw [h0] at hre_eq
      simp at hre_eq
      linarith
  · -- (3) Kahler contraction factorial ratio
    intro n hn
    have hfac : Nat.factorial n = n * Nat.factorial (n - 1) := by
      have := Nat.mul_factorial_pred (show n ≠ 0 by omega)
      exact this.symm
    have hfn : (Nat.factorial (n - 1) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    have hnQ : (n : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    rw [hfac, Nat.cast_mul]
    field_simp [hfn, hnQ]

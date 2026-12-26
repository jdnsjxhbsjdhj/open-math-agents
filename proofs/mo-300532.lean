import OMAStatements.S_mo_300532
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_300532.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro R _ _
    constructor
    · intro p q hpq
      ext n
      have h := congrArg (PowerSeries.coeff n) hpq
      simpa using h
    · intro hsurj
      obtain ⟨p, hp⟩ := hsurj (PowerSeries.mk fun _ ↦ (1 : R))
      have h1 := congrArg (PowerSeries.coeff (p.natDegree + 1)) hp
      simp only [Polynomial.coeToPowerSeries.ringHom_apply, Polynomial.coeff_coe,
        PowerSeries.coeff_mk] at h1
      rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)] at h1
      exact zero_ne_one h1
  · intro p hp
    have hpr : p.Prime := hp.out
    constructor
    · refine ⟨⟨1 - PowerSeries.C (p : ℤ_[p]) * PowerSeries.X,
               PowerSeries.mk fun n ↦ (p : ℤ_[p]) ^ n, ?_, ?_⟩, rfl⟩
      · ext n
        rw [sub_mul, one_mul, map_sub, mul_assoc, PowerSeries.coeff_C_mul]
        cases n with
        | zero => simp [PowerSeries.coeff_zero_X_mul]
        | succ n =>
          rw [PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_mk, PowerSeries.coeff_mk,
            PowerSeries.coeff_one]
          simp [pow_succ']
      · ext n
        rw [mul_sub, mul_one, map_sub, ← mul_assoc, mul_comm (PowerSeries.mk _) (PowerSeries.C _),
          mul_assoc, PowerSeries.coeff_C_mul, mul_comm (PowerSeries.mk _) PowerSeries.X]
        cases n with
        | zero => simp [PowerSeries.coeff_zero_X_mul]
        | succ n =>
          rw [PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_mk, PowerSeries.coeff_mk,
            PowerSeries.coeff_one]
          simp [pow_succ']
    · intro hu
      obtain ⟨q, hq⟩ := isUnit_iff_exists_inv.mp hu
      have hp_ne : (p : ℤ_[p]) ≠ 0 := by
        exact_mod_cast hpr.ne_zero
      have hdeg := congrArg Polynomial.natDegree hq
      have hf_deg : (1 - Polynomial.C (p : ℤ_[p]) * Polynomial.X).natDegree = 1 := by
        have h1 : (Polynomial.C (p : ℤ_[p]) * Polynomial.X).natDegree = 1 := by
          rw [Polynomial.natDegree_C_mul_X _ hp_ne]
        rw [sub_eq_add_neg, Polynomial.natDegree_add_eq_right_of_natDegree_lt]
        · simpa [Polynomial.natDegree_neg] using h1
        · rw [Polynomial.natDegree_one, Polynomial.natDegree_neg, h1]; omega
      have hq_ne : q ≠ 0 := by
        intro hq0; subst hq0; simp at hq
      have hf_ne : 1 - Polynomial.C (p : ℤ_[p]) * Polynomial.X ≠ 0 := by
        intro h0; rw [h0] at hf_deg; simp at hf_deg
      rw [Polynomial.natDegree_mul hf_ne hq_ne, hf_deg, Polynomial.natDegree_one] at hdeg
      omega
  · intro R _
    dsimp only
    let E : Matrix (Fin 2) (Fin 2) R := Matrix.of ![![1, 0], ![0, 0]]
    constructor
    · rw [Matrix.fromBlocks_transpose]
      ext i j
      cases i with
      | inl a => cases j with
        | inl b => fin_cases a <;> fin_cases b <;> simp [Matrix.fromBlocks]
        | inr b => fin_cases a <;> fin_cases b <;> simp [Matrix.fromBlocks]
      | inr a => cases j with
        | inl b => fin_cases a <;> fin_cases b <;> simp [Matrix.fromBlocks, E]
        | inr b => fin_cases a <;> fin_cases b <;> simp [Matrix.fromBlocks]
    · refine Matrix.det_eq_zero_of_row_eq_zero (Sum.inr 1) fun j ↦ ?_
      cases j with
      | inl b => fin_cases b <;> simp [Matrix.fromBlocks, E]
      | inr b => fin_cases b <;> simp [Matrix.fromBlocks]

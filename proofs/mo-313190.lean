import OMAStatements.S_mo_313190
import Mathlib

open OMA.S_mo_313190

theorem OMA.solution : type_of% @OMA.S_mo_313190.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro R _ N k σ
    exact MvPolynomial.esymm_isSymmetric (Fin N) R k σ
  · intro R _ N σ z
    exact Equiv.prod_comp σ (fun i => Polynomial.X - Polynomial.C (z i))
  · intro R _ N z
    constructor
    · rw [Polynomial.coeff_zero_eq_eval_zero, Polynomial.eval_prod]
      simp [Finset.prod_neg]
    · unfold MvPolynomial.esymm
      rw [map_sum]
      have hfilt : (Finset.univ : Finset (Fin N)).powersetCard N = {Finset.univ} := by
        ext s
        simp only [Finset.mem_powersetCard, Finset.subset_univ, true_and, Finset.mem_singleton]
        constructor
        · intro hc
          exact Finset.eq_univ_of_card s (by rw [Fintype.card_fin]; exact hc)
        · rintro rfl; exact Finset.card_fin N
      rw [hfilt, Finset.sum_singleton, map_prod]
      simp
  · intro N hN; unfold ellProjDim; omega
  · intro k _ z₁ z₂
    unfold su2Trace
    constructor
    · intro h
      have h1 : (z₁ : k) * (z₂ : k) ≠ 0 := mul_ne_zero z₁.ne_zero z₂.ne_zero
      have hfac : ((z₁ : k) - (z₂ : k)) * ((z₁ : k) * (z₂ : k) - 1) = 0 := by
        have hmul := congrArg (fun x => x * ((z₁ : k) * (z₂ : k))) h
        simp only [Units.val_inv_eq_inv_val] at hmul
        field_simp [z₁.ne_zero, z₂.ne_zero] at hmul
        linear_combination hmul
      rcases mul_eq_zero.mp hfac with ha | hb
      · left; exact Units.ext (sub_eq_zero.mp ha)
      · right
        apply Units.ext
        rw [Units.val_inv_eq_inv_val]
        have hprod : (z₁ : k) * (z₂ : k) = 1 := sub_eq_zero.mp hb
        exact eq_inv_of_mul_eq_one_left hprod
    · rintro (rfl | rfl)
      · rfl
      · simp [add_comm]

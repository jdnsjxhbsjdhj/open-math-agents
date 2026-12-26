import OMAStatements.S_mo_281380
import Mathlib

open OMA.S_mo_281380

theorem OMA.solution : type_of% @OMA.S_mo_281380.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro R A B M _ _ _ _ _ _ _ _ f hf
    exact Module.Flat.lTensor_preserves_injective_linearMap f hf
  · intro K _
    dsimp only
    let R := Polynomial K
    let I : Ideal R := Ideal.span {Polynomial.X}
    let M := R ⧸ I
    let mulX : R →ₗ[R] R := LinearMap.mulLeft R Polynomial.X
    have hinj : Function.Injective mulX := fun a b hab =>
      mul_left_cancel₀ Polynomial.X_ne_zero hab
    have hzero : LinearMap.lTensor M mulX = 0 := by
      apply TensorProduct.ext'
      intro m r
      change m ⊗ₜ[R] (Polynomial.X * r) = 0
      rw [show (Polynomial.X * r : R) = Polynomial.X • r by rw [smul_eq_mul],
        TensorProduct.tmul_smul]
      have hkill : (Polynomial.X : R) • m = 0 := by
        obtain ⟨q, rfl⟩ := Ideal.Quotient.mk_surjective m
        change Ideal.Quotient.mk I (Polynomial.X * q) = 0
        rw [Ideal.Quotient.eq_zero_iff_mem]
        exact Ideal.mul_mem_right q I (Ideal.subset_span (Set.mem_singleton _))
      rw [TensorProduct.smul_tmul', hkill, TensorProduct.zero_tmul]
    have hMnt : Nontrivial M := by
      refine ⟨Ideal.Quotient.mk I 1, 0, ?_⟩
      intro h
      have hmem : (1 : R) ∈ I := Ideal.Quotient.eq_zero_iff_mem.mp h
      rw [Ideal.mem_span_singleton] at hmem
      obtain ⟨q, hq⟩ := hmem
      have hev := congrArg (Polynomial.eval (0 : K)) hq
      rw [Polynomial.eval_one, Polynomial.eval_mul, Polynomial.eval_X, zero_mul] at hev
      exact one_ne_zero hev
    have hnt : Nontrivial (TensorProduct R M R) :=
      (TensorProduct.rid R M).toEquiv.nontrivial
    have hnotinj : ¬ Function.Injective (LinearMap.lTensor M mulX) := by
      intro hi
      rw [hzero] at hi
      obtain ⟨x, y, hxy⟩ := hnt
      exact hxy (hi rfl)
    exact ⟨hinj, hzero, hnt, hnotinj⟩
  · intro K A B _ _ _ _ _ _ _
    exact Module.finrank_tensorProduct
  · intro m n a b
    rw [Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [pow_add]; ring

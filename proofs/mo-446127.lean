import OMAStatements.S_mo_446127
import Mathlib

open OMA.S_mo_446127

theorem OMA.solution : type_of% @OMA.S_mo_446127.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro k _ M H _ _ _ _ a b α β
    apply TensorProduct.ext'; intro m h
    change (a * α h + b * β h) • m = a • (α h • m) + b • (β h • m)
    rw [add_smul, mul_smul, mul_smul]
  · intro k _ M' M H _ _ _ _ _ _ α f z
    induction z using TensorProduct.induction_on with
    | zero => simp
    | tmul m h =>
      change α h • f m = f (α h • m)
      exact (map_smul f (α h) m).symm
    | add u v hu hv => simp [map_add, hu, hv]
  · intro k _ M H _ _ _ _ r b z
    have hdecomp : z = ∑ l : Fin r, (slant (b.coord l) z) ⊗ₜ[k] b l := by
      induction z using TensorProduct.induction_on with
      | zero => simp
      | tmul m h =>
        have hh : h = ∑ l : Fin r, b.coord l h • b l := (b.sum_repr h).symm
        calc m ⊗ₜ[k] h = m ⊗ₜ[k] (∑ l : Fin r, b.coord l h • b l) := by rw [← hh]
          _ = ∑ l : Fin r, m ⊗ₜ[k] (b.coord l h • b l) := TensorProduct.tmul_sum _ _ _
          _ = ∑ l : Fin r, (b.coord l h • m) ⊗ₜ[k] b l := by
            apply Finset.sum_congr rfl; intro l _
            rw [TensorProduct.tmul_smul, TensorProduct.smul_tmul']
      | add u v hu hv =>
        simp only [map_add, TensorProduct.add_tmul, Finset.sum_add_distrib]
        rw [← hu, ← hv]
    refine ⟨hdecomp, ?_⟩
    constructor
    · intro h0 l; rw [h0, map_zero]
    · intro hall; rw [hdecomp]; simp [hall]
  · intro g d hd; omega

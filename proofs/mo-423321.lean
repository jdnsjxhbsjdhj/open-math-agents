import OMAStatements.S_mo_423321
import Mathlib

open Polynomial OMA.S_mo_423321

theorem OMA.solution : type_of% @OMA.S_mo_423321.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro k mult _
    dsimp only
    have hsum : (∑ i : Fin k, ((mult i : ℤ) - 1)) = (∑ i : Fin k, (mult i : ℤ)) - (k : ℤ) := by
      rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul, mul_one]
    have hcast : ((∑ i : Fin k, mult i : ℕ) : ℤ) = ∑ i : Fin k, (mult i : ℤ) := by
      push_cast; rfl
    rw [hcast]
    exact ⟨hsum, fun r => by ring, fun r => by omega⟩
  · intro k hk; exact ⟨by ring, by omega⟩
  · intro K _ k z mult hzinj
    have hfac_mon : ∀ i : Fin k, ((X - C (z i) : Polynomial K) ^ mult i).Monic :=
      fun i => (monic_X_sub_C (z i)).pow (mult i)
    have hmon : (coverPoly k z mult).Monic :=
      monic_prod_of_monic _ _ fun i _ => hfac_mon i
    have hdeg : (coverPoly k z mult).natDegree = ∑ i : Fin k, mult i := by
      unfold coverPoly
      rw [natDegree_prod_of_monic _ _ fun i _ => hfac_mon i]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [natDegree_pow, natDegree_X_sub_C, mul_one]
    refine ⟨hmon, hdeg, fun i => ?_⟩
    let rest : Polynomial K := ∏ j ∈ Finset.univ.erase i, (X - C (z j)) ^ mult j
    have hsplit : coverPoly k z mult = (X - C (z i)) ^ mult i * rest := by
      unfold coverPoly
      exact (Finset.mul_prod_erase Finset.univ (fun j => (X - C (z j)) ^ mult j)
        (Finset.mem_univ i)).symm
    have hrest_ne : rest.eval (z i) ≠ 0 := by
      rw [eval_prod]
      refine Finset.prod_ne_zero_iff.mpr fun j hj => ?_
      have hji : j ≠ i := (Finset.mem_erase.mp hj).1
      rw [eval_pow, eval_sub, eval_X, eval_C]
      exact pow_ne_zero _ (sub_ne_zero.mpr fun h => hji (hzinj h.symm))
    have hrest0 : rest ≠ 0 := fun h => hrest_ne (by rw [h, eval_zero])
    have hrm_rest : rest.rootMultiplicity (z i) = 0 :=
      rootMultiplicity_eq_zero hrest_ne
    have hpow0 : ((X - C (z i) : Polynomial K) ^ mult i) ≠ 0 := (hfac_mon i).ne_zero
    rw [hsplit, rootMultiplicity_mul (mul_ne_zero hpow0 hrest0),
      rootMultiplicity_X_sub_C_pow, hrm_rest, add_zero]

import OMAStatements.S_mo_436506
import Mathlib

namespace OMA_Helpers
open scoped Classical
open OMA.S_mo_436506

lemma tr_eq (R W : Type) [CommSemiring R] [Group W] [Fintype W] (w v : W) :
    (springerTrace W w v : R) = ∑ y : W, if w * y = y * v then (1 : R) else 0 := by
  unfold springerTrace
  rw [Finset.sum_boole, Fintype.card_subtype]

lemma aux1 {W : Type} [Group W] {w w' y z : W} (h : w' * z = z * (y⁻¹ * w * y)) :
    w * (y * z⁻¹) = y * z⁻¹ * w' := by
  have h2 : w' = z * (y⁻¹ * w * y) * z⁻¹ := by rw [← h]; group
  rw [h2]; group

lemma aux2 {W : Type} [Group W] {w w' y x : W} (h : w * x = x * w') :
    w' * (x⁻¹ * y) = x⁻¹ * y * (y⁻¹ * w * y) := by
  have h2 : w' = x⁻¹ * (w * x) := by rw [h]; group
  rw [h2]; group

lemma tr_conj (W : Type) [Group W] [Fintype W] (w w' y : W) :
    springerTrace W w' (y⁻¹ * w * y) = springerTrace W w w' := by
  unfold springerTrace
  refine Fintype.card_congr ⟨fun z => ⟨y * z.1⁻¹, aux1 z.2⟩,
    fun x => ⟨x.1⁻¹ * y, aux2 x.2⟩, ?_, ?_⟩
  · intro z; ext; simp
  · intro x; ext; simp

end OMA_Helpers

open scoped Classical in
open OMA.S_mo_436506 OMA_Helpers in
theorem OMA.solution : type_of% @OMA.S_mo_436506.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro W _ _ K _ w v
    rw [LinearMap.trace_eq_matrix_trace K (Pi.basisFun K W), Matrix.trace, tr_eq]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [Matrix.diag_apply, LinearMap.toMatrix_apply]
    simp only [Pi.basisFun_repr, Pi.basisFun_apply, springerOp, LinearMap.coe_mk, AddHom.coe_mk,
      Pi.single_apply]
    refine if_congr ?_ rfl rfl
    rw [mul_assoc, inv_mul_eq_iff_eq_mul, eq_comm]
  · intro W _ _ w v
    split_ifs with h
    · obtain ⟨c, hc⟩ := isConj_iff.1 h
      subst hc
      unfold springerTrace
      refine Fintype.card_congr ⟨fun y => ⟨y.1 * c, ?_⟩, fun x => ⟨x.1 * c⁻¹, ?_⟩, ?_, ?_⟩
      · have h := y.2
        rw [Subgroup.mem_centralizer_singleton_iff]
        first
        | (rw [← mul_assoc, h]; group; done)
        | (symm; rw [← mul_assoc, h]; group; done)
      · have h := Subgroup.mem_centralizer_singleton_iff.1 x.2
        rw [← mul_assoc]
        first
        | (rw [h]; group; done)
        | (rw [← h]; group; done)
      · intro z; ext; simp
      · intro x; ext; simp
    · unfold springerTrace
      rw [Fintype.card_eq_zero_iff]
      refine ⟨fun y => h (isConj_iff.2 ⟨y.1⁻¹, ?_⟩)⟩
      rw [mul_assoc, inv_inv, y.2]; group
  · intro W _ _ w w'
    have h1 : ∀ v : W, springerTrace W w v = ∑ y : W, if v = y⁻¹ * w * y then 1 else 0 := by
      intro v
      have := tr_eq ℕ W w v
      rw [Nat.cast_id] at this
      rw [this]
      refine Finset.sum_congr rfl fun y _ => if_congr ?_ rfl rfl
      rw [mul_assoc, eq_inv_mul_iff_mul_eq, eq_comm]
    calc _ = ∑ v : W, ∑ y : W, if v = y⁻¹ * w * y then springerTrace W w' v else 0 := by
          refine Finset.sum_congr rfl fun v _ => ?_
          rw [h1 v, Finset.sum_mul]
          simp
      _ = _ := by
          rw [Finset.sum_comm]
          simp [tr_conj]
  · intro W _ _ K _ _ χ hχ v
    calc _ = ∑ w : W, ∑ y : W, if w = y * v * y⁻¹ then χ w else 0 := by
          refine Finset.sum_congr rfl fun w _ => ?_
          rw [tr_eq, Finset.mul_sum]
          refine Finset.sum_congr rfl fun y _ => ?_
          rw [mul_ite, mul_one, mul_zero]
          exact if_congr eq_mul_inv_iff_mul_eq.symm rfl rfl
      _ = _ := by
          rw [Finset.sum_comm]
          simp [hχ]
  · intro K _ n d hd σ τ h
    exact Equiv.ext fun i => hd (congrFun h i)

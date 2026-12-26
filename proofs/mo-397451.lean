import OMAStatements.S_mo_397451
import Mathlib

section
open OMA.S_mo_397451

lemma oma397451_comm (R : Type u) [CommRing R] (n : ℕ) (i j k : Fin n) (hij : i ≠ j)
    (hjk : j ≠ k) (hik : i ≠ k) (r s : R) :
    elemUnit R n i j hij r * elemUnit R n j k hjk s * (elemUnit R n i j hij r)⁻¹ *
      (elemUnit R n j k hjk s)⁻¹ = elemUnit R n i k hik (r * s) := by
  ext1
  simp [elemUnit, elemMat, add_mul, mul_add, hij.symm, hjk.symm, hik.symm,
    ← Matrix.single_neg]
  abel

open Matrix SpecialLinearGroup

theorem OMA.solution : type_of% @OMA.S_mo_397451.main := by
  refine ⟨fun R _ n i j hij r s => Units.ext (transvection_mul_transvection_same _ _ hij r s),
    oma397451_comm, fun R _ n hn => ⟨(Subgroup.closure_le _).2 ?_,
      Abelianization.commutator_subset_ker _⟩, fun R _ n hn => ?_,
    fun F _ => le_antisymm (fun A hA => ?_) ((Subgroup.closure_le _).2
      fun g ⟨i, j, hij, r, h⟩ => h ▸ Units.ext (det_transvection_of_ne _ _ hij r))⟩
  · rintro g ⟨i, k, hik, r, rfl⟩
    obtain ⟨j, hji, hjk⟩ := Fin.exists_ne_and_ne_of_two_lt i k hn
    rw [← mul_one r, ← oma397451_comm R n i j k hji.symm hjk hik]
    apply Subgroup.commutator_mem_commutator <;> trivial
  · have : NeZero n := ⟨by omega⟩
    refine ⟨fun u => ?_, ⟨QuotientGroup.quotientKerEquivOfSurjective _ fun u =>
      ⟨diag0Unit R n hn u, Units.ext ?_⟩⟩⟩ <;> simp [diag0Unit, det_diagonal]
  exact (Units.ext rfl : toGL ⟨A.1, by simpa using Units.ext_iff.1 hA⟩ = A) ▸ SL2.transvection_induction
    (fun M => toGL M ∈ elemSubgroup F 2)
    (fun i j h c => Subgroup.subset_closure ⟨i, j, h, c, Units.ext rfl⟩)
    (fun A B hA hB => by simpa using mul_mem hA hB) _

end

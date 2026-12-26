import OMAStatements.S_mo_509822
import Mathlib

open scoped commutatorElement

namespace OMA_Helpers

theorem rel {n R : Type} [Fintype n] [DecidableEq n] [CommRing R]
    (i j k : n) (a : R) (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    Matrix.transvection i j a
      = Matrix.transvection i k a * Matrix.transvection k j 1 *
        Matrix.transvection i k (-a) * Matrix.transvection k j (-1) := by
  have hneg : ∀ (p q : n) (c : R), Matrix.single p q (-c) = -Matrix.single p q c := by
    intro p q c
    ext x y
    simp only [Matrix.single, Matrix.of_apply, Matrix.neg_apply]
    split_ifs <;> simp
  have h1 : Matrix.transvection i k a * Matrix.transvection k j 1
      = 1 + Matrix.single i k a + Matrix.single k j 1 + Matrix.single i j a := by
    simp [Matrix.transvection, mul_add, add_mul]
    abel
  have h2 : Matrix.transvection i k (-a) * Matrix.transvection k j (-1)
      = 1 + Matrix.single i k (-a) + Matrix.single k j (-1) + Matrix.single i j a := by
    simp [Matrix.transvection, mul_add, add_mul]
    abel
  rw [mul_assoc, h1, h2]
  simp only [mul_add, add_mul, one_mul, mul_one, Matrix.single_mul_single_same,
    Matrix.single_mul_single_of_ne _ _ _ _ hij, Matrix.single_mul_single_of_ne _ _ _ _ hij.symm,
    Matrix.single_mul_single_of_ne _ _ _ _ hik, Matrix.single_mul_single_of_ne _ _ _ _ hik.symm,
    Matrix.single_mul_single_of_ne _ _ _ _ hjk, Matrix.single_mul_single_of_ne _ _ _ _ hjk.symm,
    Matrix.transvection, mul_neg, hneg]
  abel

def tv {n R : Type} [Fintype n] [DecidableEq n] [CommRing R]
    (i j : n) (h : i ≠ j) (a : R) : Matrix.SpecialLinearGroup n R :=
  ⟨Matrix.transvection i j a, Matrix.det_transvection_of_ne i j h a⟩

theorem inv_eq {n R : Type} [Fintype n] [DecidableEq n] [CommRing R]
    (i j : n) (h : i ≠ j) (a : R) : (tv i j h a)⁻¹ = tv i j h (-a) := by
  apply inv_eq_of_mul_eq_one_right
  apply Subtype.ext
  change Matrix.transvection i j a * Matrix.transvection i j (-a) = 1
  rw [Matrix.transvection_mul_transvection_same i j h]
  simp

end OMA_Helpers

theorem OMA.solution : type_of% @OMA.S_mo_509822.main := by
  intro n R _ _ _
  refine ⟨fun i j k a => OMA_Helpers.rel i j k a, ?_⟩
  intro hc i j a g hij hg
  obtain ⟨k, hk⟩ : ∃ k, k ∉ ({i, j} : Finset n) := by
    by_contra hcon
    push Not at hcon
    have h1 := Finset.card_le_card (fun x _ => hcon x : (Finset.univ : Finset n) ⊆ {i, j})
    have h2 := Finset.card_le_two (a := i) (b := j)
    rw [Finset.card_univ] at h1
    omega
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
  have hik : i ≠ k := Ne.symm hk.1
  have hkj : k ≠ j := hk.2
  have key : g = ⁅OMA_Helpers.tv i k hik a, OMA_Helpers.tv k j hkj 1⁆ := by
    rw [commutatorElement_def, OMA_Helpers.inv_eq, OMA_Helpers.inv_eq]
    apply Subtype.ext
    exact hg.trans (OMA_Helpers.rel i j k a hij hik hkj.symm)
  rw [key]
  exact Subgroup.commutator_mem_commutator (Subgroup.mem_top _) (Subgroup.mem_top _)

import OMAReductions.R_mo_191526_R1
import Mathlib

section
open Finset

def ind (x : Fin 49) (B : Finset (Fin 49)) : ℤ := if x ∈ B then 1 else 0

def mm (B C : Finset (Fin 49)) : ℤ := ∑ x, ind x B * ind x C

lemma mm_card (B C : Finset (Fin 49)) : mm B C = ((B ∩ C).card : ℤ) := by
  simp only [mm, ind, ite_zero_mul_ite_zero, mul_one, ← mem_inter, sum_boole, filter_mem_eq_inter,
    univ_inter]

theorem OMA.solution : OMA.R_mo_191526_R1.H2 := by
  intro F hF hs hi hr hp
  have hpair : ∀ x y : Fin 49, ∑ D : ↥F, ind x D.1 * ind y D.1 = (if x = y then 39 else 0) + 13 := by
    intro x y
    rw [sum_coe_sort F fun D => ind x D * ind y D]
    simp only [ind, ite_zero_mul_ite_zero, mul_one, sum_boole]
    by_cases h : x = y <;> simp [hr, hp, h]
  have hcol : ∀ x : Fin 49, ∑ D : ↥F, ind x D.1 = 52 := fun x => by
    rw [sum_coe_sort F (ind x)]; simp [ind, hr]
  have hrow : ∀ B : ↥F, ∑ x, ind x B.1 = 13 := fun B => by simp [ind, hs _ B.2]
  have hS1 : ∀ B : ↥F, ∑ D : ↥F, mm B.1 D.1 = 676 ∧ ∑ D : ↥F, mm D.1 B.1 = 676 := fun B => by
    constructor <;> simp only [mm] <;> rw [sum_comm] <;> simp only [← mul_sum, ← sum_mul, hcol, hrow] <;> rfl
  have hS2 : ∀ x (C : ↥F), ∑ D : ↥F, ind x D.1 * mm D.1 C.1 = ind x C.1 * 39 + 169 := by
    intro x C
    simp only [mm, mul_sum, ← mul_assoc]
    rw [sum_comm]
    simp [-univ_eq_attach, ← sum_mul, hpair, add_mul, sum_add_distrib, ← mul_sum, hrow]
    ring
  have hS3 : ∀ B C : ↥F, ∑ D : ↥F, mm B.1 D.1 * mm D.1 C.1 = 2197 + 39 * mm B.1 C.1 := by
    intro B C
    simp only [mm.eq_1 B.1, sum_mul, mul_assoc]
    rw [sum_comm]
    simp only [← mul_sum, hS2]
    simp only [mul_add, sum_add_distrib, ← sum_mul, ← mul_assoc, hrow]
    ring
  let g : ↥F → ↥F → ℤ := fun B C => if B ≠ C ∧ (B.1 ∩ C.1).card = 1 then 1 else 0
  have hg : ∀ B C : ↥F, 3 * g B C = 4 - mm B.1 C.1 + if B = C then 9 else 0 := by
    intro B C
    by_cases h : B = C
    · subst h; simp [g, mm_card, hs]
    · rcases hi _ B.2 _ C.2 (mt Subtype.ext h) with e | e <;> simp [g, h, mm_card, e]
  have hgsymm : ∀ B C : ↥F, g B C = g C B := by
    intro B C; simp only [g, ne_comm, inter_comm]
  have key1 : ∀ x (B : ↥F), 3 * ∑ C : ↥F, ind x C.1 * g C B = 39 - 30 * ind x B.1 := by
    intro x B
    simp only [mul_sum, mul_left_comm (3:ℤ), hg]
    simp [-univ_eq_attach, mul_add, mul_sub, sum_add_distrib, sum_sub_distrib, ← sum_mul, hcol, hS2]
    ring
  have key2 : ∀ B C : ↥F,
      9 * ∑ D : ↥F, g B D * g D C = -3 + 21 * mm B.1 C.1 + if B = C then 81 else 0 := by
    intro B C
    simp only [mul_sum, show ∀ D, 9 * (g B D * g D C) = 3 * g B D * (3 * g D C) from fun _ => by ring,
      hg]
    simp [-univ_eq_attach, add_mul, mul_add, sub_mul, mul_sub, sum_add_distrib, sum_sub_distrib,
      ← mul_sum, ← sum_mul, hS1, hS3, hF]
    ring
  refine ⟨Matrix.of fun i j => match i, j with
    | .inl _, .inl _ => 0
    | .inl x, .inr C => ind x C.1
    | .inr B, .inl y => ind y B.1
    | .inr B, .inr C => g B C, ?_, ?_, ?_, ?_, fun _ _ => rfl⟩
  · rintro (x | B) (y | C) <;> simp [hgsymm]
  · rintro (x | B) <;> simp [g]
  · rintro (x | B) (y | C) <;> dsimp [ind, g] <;> (try split_ifs) <;> simp
  · rintro (x | B) (y | C) <;> simp [-univ_eq_attach, Matrix.mul_apply, hpair]
    · linarith [key1 x C]
    · simp only [mul_comm (g _ _), hgsymm B]; linarith [key1 y B]
    · have k := key2 B C
      have l := hg B C
      split_ifs at k l ⊢ <;> simp only [mm] at k l <;> linarith

end

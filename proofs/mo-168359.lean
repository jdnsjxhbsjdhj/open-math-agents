import OMAStatements.S_mo_168359

/-
Source: https://mathoverflow.net/questions/168359
Credit: @Kay0k1
B3, degree two: the right unreduced Burau Fox boundary for aba=bab has zero kernel over any domain with t distinct from one, including rational Laurent polynomials. Blocks are I-B+AB and A-I-BA, acting on rows. The identification with group homology via the aspherical presentation is external.
-/

theorem OMA.solution : type_of% @OMA.S_mo_168359.main := by
  intro R _ _ t x y z ht
  simp only [Prod.mk.injEq]
  constructor
  · rintro ⟨⟨ha, _, hz⟩, ⟨hx, hy, _⟩⟩
    have ey : y = 0 := neg_eq_zero.mp hy
    subst y
    rw [add_zero] at ha
    have ex := (mul_eq_zero.mp ha).resolve_right (sub_ne_zero.mpr (Ne.symm ht))
    subst x
    simp_all
  · rintro ⟨rfl,rfl,rfl⟩
    simp

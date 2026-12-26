import OMAStatements.S_mo_114847
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_114847.main := by
  intro V _ _ Q C w hpos
  refine ⟨?_, ?_, ?_⟩
  · intro x hx
    by_contra hne
    have hlt := hpos x hne
    rw [hx (C x)] at hlt
    exact lt_irrefl 0 hlt
  · rw [injective_iff_map_eq_zero]
    intro x hx
    by_contra hne
    have hlt := hpos x hne
    rw [hx, map_zero] at hlt
    exact lt_irrefl 0 hlt
  · intro hsym
    refine ⟨?_, ?_⟩
    · intro y hy
      by_contra hne
      have hlt := hpos y hne
      have h0 : Q y (C y) = 0 := by rw [hsym (C y) y, hy (C y), mul_zero]
      linarith
    · intro hodd x
      have h := hsym x x
      rw [hodd.neg_one_pow, neg_one_mul] at h
      linarith

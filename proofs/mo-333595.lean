import OMAStatements.S_mo_333595
import Mathlib

open OMA.S_mo_333595

theorem OMA.solution : type_of% @OMA.S_mo_333595.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro NS _ intP C H hCC hHC
    refine ⟨fun D hDC heq => by omega, ?_⟩
    intro m R hRC hHR hRzero hDC hHD
    rw [map_add, AddMonoidHom.add_apply, map_nsmul, AddMonoidHom.smul_apply, nsmul_eq_mul] at hDC
    rw [map_add, map_nsmul, nsmul_eq_mul] at hHD
    have hm_pos : 1 ≤ m := by
      by_contra h0
      have hm0 : m = 0 := by omega
      rw [hm0] at hDC; simp at hDC; omega
    have hHR0 : intP H R = 0 := by nlinarith
    have hm1 : m = 1 := by
      rw [hHR0, add_zero] at hHD
      nlinarith
    exact ⟨hm1, hRzero hHR0⟩
  · intro d hd h0 hvan; exact hvan hd
  · decide
  · intro x y; unfold blPair; ring
  · intro a; unfold blPair; ring
  · intro k hk
    unfold blPair
    exact ⟨by ring, by nlinarith⟩

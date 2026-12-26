import OMAStatements.S_mo_198237
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_198237.main := by
  intro N _ B K D hsym hL hH
  have hadd1 : ∀ x y z, B (x + y) z = B x z + B y z := by
    intro x y z; simp [map_add]
  have hadd2 : ∀ x y z, B x (y + z) = B x y + B x z := by
    intro x y z; simp [map_add]
  refine ⟨?_, ?_⟩
  · intro C g hg hDC
    constructor
    · intro h0
      have hC : C ≠ 0 := by rintro rfl; simp at hDC
      have := hH C h0 hC
      rw [hadd1] at h0
      omega
    · rintro ⟨rfl, h1, h2⟩
      rw [hadd1]
      simp at hg
      omega
  · intro C E hCE hCE0 hC1 hDC hLC hE1 hDE hLE
    by_cases hs : C + E = 0
    · have hE : E = -C := by
        rw [eq_neg_iff_add_eq_zero, add_comm]; exact hs
      subst hE
      simp at hDE
      omega
    · have := hH (C + E) (by rw [hadd2, hLC, hLE]; simp) hs
      rw [hadd1, hadd2, hadd2, hsym E C] at this
      omega

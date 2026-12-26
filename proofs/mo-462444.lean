import OMAStatements.S_mo_462444
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_462444.main := by
  rintro k H _ _ _ B _ p s n w rfl
  refine (fun m => ⟨m, ZMod.intCast_eq_zero_iff_even.1 ?_⟩) ?_
  open LinearMap Matrix in
  by_contra h
  simp at h
  let b := Module.finBasis (ZMod 2) (H ⟨k, by omega⟩)
  let U : Matrix _ _ ℤ := .of fun i j => if i < j then (B (b i) (b j)).cast else 0
  let A := U - Uᵀ
  have := A.det_transpose
  simp [show Aᵀ = -A by simp [A], det_neg, h] at this
  apply (separatingLeft_iff_det_ne_zero b).1 n
  rw [show toMatrix₂ b b B = A.map (↑) by
    ext i j
    obtain h | h | h := lt_trichotomy i j <;> simp [A, U, h, h.not_gt, w, s, CharTwo.neg_eq],
    ← Int.cast_det, show A.det = 0 by omega]
  rfl
  simp [CharTwo.neg_eq]
  refine Finset.sum_ninvolution (⟨2 * k - ·, by omega⟩)
    (p · ▸ CharTwo.add_self_eq_zero _) (fun ⟨i, _⟩ h e => h ?_) (by simp)
    fun i => by ext; dsimp; omega
  simp at e
  cases (by omega : i = k)
  exact m.natCast_zmod_two

import OMAStatements.S_mo_92285
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_92285.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro x y h
    have h1 : x - y ≠ 0 := sub_ne_zero.mpr h
    refine ⟨by rw [← neg_sub y x, neg_sq], ?_⟩
    have h2 := ((hasDerivAt_id y).const_sub x).inv h1
    refine h2.congr_deriv ?_
    simp
  · intro S ι W Pk per hW dW
    refine ⟨?_, ?_⟩
    · intro p q
      change (1 / 2 : ℂ) * W Pk q * W p Pk = (1 / 2 : ℂ) * W Pk p * W q Pk
      rw [hW Pk q, hW Pk p]
      ring
    · intro h j q
      have e : (fun p ↦ dW p q) = ((1 / 2 : ℂ) * W Pk q) • (fun p ↦ W p Pk) := by
        funext p
        rfl
      rw [e, map_smul, h j, smul_zero]
  · intro x lam h
    have h2 := (((hasDerivAt_id x).sub_const lam).inv h).const_mul (1 / 2 : ℂ)
    refine h2.congr_deriv ?_
    simp only [id]
    ring

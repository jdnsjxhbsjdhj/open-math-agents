import OMAStatements.S_mo_68500
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_68500.main := by
  intro R M N _ _ _ _ _ _ σ p n B φM φN hσ hp hF
  refine ⟨?_, ?_⟩
  · intro hB x hx
    apply hB
    intro y
    have h := hF x y
    rw [hx, map_zero, LinearMap.zero_apply] at h
    have h2 : σ (B x y) = 0 := (mul_eq_zero.mp h.symm).resolve_left (pow_ne_zero n hp)
    exact hσ (by rw [h2, map_zero])
  · intro x y a b hx hy hne hfix
    have h := hF x y
    rw [hx, hy, hfix] at h
    simp only [map_smul, LinearMap.smul_apply, smul_eq_mul] at h
    apply mul_right_cancel₀ hne
    rw [← h]
    ring

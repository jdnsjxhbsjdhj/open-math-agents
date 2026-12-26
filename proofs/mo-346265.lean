import OMAStatements.S_mo_346265
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_346265.main := by
  intro X _ k _ φ
  classical
  have h : ∃ x : X, φ (Pi.single x 1) ≠ 0 := by
    by_contra hc
    push Not at hc
    have h1 : (∑ x : X, Pi.single x (1 : k) : X → k) = 1 :=
      Finset.univ_sum_single (1 : X → k)
    have h2 := congrArg φ h1
    rw [map_sum, map_one, Finset.sum_eq_zero (fun x _ => hc x)] at h2
    exact zero_ne_one h2
  obtain ⟨x, hx⟩ := h
  refine ⟨x, fun f => ?_, fun y hy => ?_⟩
  · have h1 : f * Pi.single x (1 : k) = f x • (Pi.single x (1 : k) : X → k) := by
      funext y
      by_cases hyx : y = x
      · subst hyx
        simp
      · simp [hyx]
    have h2 := congrArg φ h1
    rw [map_mul, map_smul, smul_eq_mul] at h2
    exact mul_right_cancel₀ hx h2
  · by_contra hne
    apply hx
    rw [hy]
    simp [hne]

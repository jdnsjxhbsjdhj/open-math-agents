import OMAStatements.S_mo_161665
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_161665.main := by
  classical
  intro G _ H V _ _ _ _ g hg
  have key : ∀ v : V, (if hx : g ∈ H then (⟨g, hx⟩ : H) • v else 0) = v := by
    intro v
    have h1 := hg (fun x => if hx : x ∈ H then (⟨x, hx⟩ : H) • v else 0) (by
      intro h x
      by_cases hx : x ∈ H
      · have hhx : (h : G) * x ∈ H := H.mul_mem h.2 hx
        simp only [dif_pos hx, dif_pos hhx]
        rw [← mul_smul]
        rfl
      · have hhx : (h : G) * x ∉ H := fun h' => hx ((H.mul_mem_cancel_left h.2).1 h')
        simp only [dif_neg hx, dif_neg hhx, smul_zero]) 1
    simp only [one_mul, dif_pos H.one_mem] at h1
    rw [h1]
    exact one_smul H v
  by_cases hgH : g ∈ H
  · have h2 : (⟨g, hgH⟩ : H) = 1 := by
      apply FaithfulSMul.eq_of_smul_eq_smul (α := V)
      intro v
      have := key v
      rw [dif_pos hgH] at this
      rw [this, one_smul]
    exact congrArg Subtype.val h2
  · obtain ⟨v, hv⟩ := exists_ne (0 : V)
    have := key v
    rw [dif_neg hgH] at this
    exact absurd this.symm hv

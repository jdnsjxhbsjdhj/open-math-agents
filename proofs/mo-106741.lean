import OMAStatements.S_mo_106741
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_106741.main := by
  intro K L _ _ _ h2
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro H H1 Q Q1
    have key : ∀ t : K, ⁅Q + t • Q1, H + t • H1⁆ =
        ⁅Q, H⁆ + t • (⁅Q, H1⁆ + ⁅Q1, H⁆) + (t * t) • ⁅Q1, H1⁆ := by
      intro t
      simp only [add_lie, lie_add, smul_lie, lie_smul, smul_add, smul_smul]
      abel
    constructor
    · intro h
      have h0 : ⁅Q, H⁆ = 0 := by simpa using h 0
      have h1 := h 1
      have h3 := h (-1)
      rw [key, h0] at h1 h3
      simp only [zero_add, one_smul, mul_one, neg_smul, mul_neg, neg_neg] at h1 h3
      have hc : (2 : K) • ⁅Q1, H1⁆ = 0 := by
        rw [two_smul]
        calc ⁅Q1, H1⁆ + ⁅Q1, H1⁆ = (⁅Q, H1⁆ + ⁅Q1, H⁆ + ⁅Q1, H1⁆)
              + (-(⁅Q, H1⁆ + ⁅Q1, H⁆) + ⁅Q1, H1⁆) := by abel
          _ = 0 := by rw [h1, h3, add_zero]
      have hc' : ⁅Q1, H1⁆ = 0 := (smul_eq_zero.mp hc).resolve_left h2
      rw [hc', add_zero] at h1
      exact ⟨h0, h1, hc'⟩
    · rintro ⟨a, b, c⟩ t
      rw [key, a, b, c]
      simp
  · intro H H1 Q h
    have h' : ⁅H, Q⁆ = 0 := by rw [← lie_skew, h, neg_zero]
    rw [leibniz_lie, h', zero_lie, zero_add]
  · intro H H1 Q Q1 Q1' h
    rw [sub_lie, sub_eq_zero]
    constructor
    · intro h'
      exact add_left_cancel (h'.trans h.symm)
    · intro h'
      rw [h', h]
  · intro H P Q hP hQ
    rw [lie_lie, hP, hQ, lie_zero, lie_zero, sub_zero]

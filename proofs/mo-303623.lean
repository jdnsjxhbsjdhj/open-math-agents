import OMAStatements.S_mo_303623
import Mathlib

open OMA.S_mo_303623 in
theorem OMA.solution : type_of% @OMA.S_mo_303623.main := by
  have hs : ∀ x : ℂˣ, Complex.normSq ((star x : ℂˣ) : ℂ) = Complex.normSq (x : ℂ) := by
    intro x
    rw [Units.coe_star]
    exact Complex.normSq_conj _
  have hp : ∀ x : ℂˣ, 0 < Complex.normSq (x : ℂ) := fun x => Complex.normSq_pos.mpr x.ne_zero
  have hq : ∀ r : ℝ, 0 < r → ∃ x : ℂˣ, Complex.normSq (x : ℂ) = r := by
    intro r hr
    have h : ((Real.sqrt r : ℝ) : ℂ) ≠ 0 := by
      exact_mod_cast (Real.sqrt_pos.mpr hr).ne'
    refine ⟨Units.mk0 _ h, ?_⟩
    rw [Units.val_mk0, Complex.normSq_ofReal, Real.mul_self_sqrt hr.le]
  have hneg : ∀ x : ℂˣ, star (-x) = -star x := by
    intro x
    ext
    simp
  rintro ⟨a, x⟩ ⟨b, y⟩ ⟨c, w⟩ z
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · cases a <;> cases b <;> cases c <;>
      simp [WRmul, hneg, mul_assoc, mul_comm, mul_left_comm]
  · cases a <;> simp [WRmul, WRone]
  · cases a <;> simp [WRmul, WRone]
  · cases a <;> simp [WRmul, WRone, WRinv, hneg]
  · cases a <;> simp [WRmul, WRone, WRinv, hneg]
  · simp [WRmul, jElem]
  · simp [WRmul, jElem, WRinv]
  · cases a <;> cases b <;> simp [WRmul, phi, hs, Complex.normSq_mul, Complex.normSq_neg]
  · have := (hp x).ne'
    cases a <;> simp [phi]
  · intro r hr
    rcases lt_or_gt_of_ne hr with h | h
    · obtain ⟨u, hu⟩ := hq (-r) (by linarith)
      exact ⟨(true, u), by simp [phi, hu]⟩
    · obtain ⟨u, hu⟩ := hq r h
      exact ⟨(false, u), by simp [phi, hu]⟩
  · have := hp x
    cases a
    · simp [phi]
    · simp only [phi, if_true]
      constructor
      · intro h
        linarith
      · rintro ⟨h, _⟩
        cases h

import OMAStatements.S_mo_33365

open OMA.S_mo_33365

theorem OMA.solution : type_of% @OMA.S_mo_33365.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro k
    induction k with
    | zero =>
      intro p tape _
      refine ⟨rfl, by simp [steps], ?_⟩
      intro i
      have h : ¬ (p ≤ i ∧ i < p + (0 : ℕ)) := by omega
      simp [steps, h]
    | succ k ih =>
      intro p tape h
      have hp : tape p = .s1 := h p (by omega) (by omega)
      let t : ℤ → TMSym := Function.update tape p .s2
      have ht : ∀ i : ℤ, p + 1 ≤ i → i < p + 1 + k → t i = .s1 := by
        intro i hi hj
        have ne : i ≠ p := by omega
        simpa [t, Function.update_of_ne ne] using h i (by omega) (by omega)
      obtain ⟨hs, hh, hw⟩ := ih (p + 1) t ht
      have he : step ⟨.B, p, tape⟩ = ⟨.B, p + 1, t⟩ := by
        simp [step, hp, rule, t]
      simp only [steps, he]
      refine ⟨hs, by rw [hh]; omega, ?_⟩
      intro i
      rw [hw i]
      by_cases e : i = p
      · subst i
        have h₁ : ¬ (p + 1 ≤ p ∧ p < p + 1 + k) := by omega
        have h₂ : p ≤ p ∧ p < p + (k + 1 : ℕ) := by omega
        simp [h₁, h₂, t]
      · have heq : (p + 1 ≤ i ∧ i < p + 1 + k) ↔
            (p ≤ i ∧ i < p + (k + 1 : ℕ)) := by omega
        simp only [heq, t, Function.update_of_ne e]
  · intro k
    induction k with
    | zero =>
      intro p tape _
      refine ⟨rfl, by simp [steps], ?_⟩
      intro i
      have h : ¬ (p - (0 : ℕ) < i ∧ i ≤ p) := by omega
      simp [steps, h]
    | succ k ih =>
      intro p tape h
      have hp : tape p = .s1 := h p (by omega) (by omega)
      let t : ℤ → TMSym := Function.update tape p .s2
      have ht : ∀ i : ℤ, p - 1 - k < i → i ≤ p - 1 → t i = .s1 := by
        intro i hi hj
        have ne : i ≠ p := by omega
        simpa [t, Function.update_of_ne ne] using h i (by omega) (by omega)
      obtain ⟨hs, hh, hw⟩ := ih (p - 1) t ht
      have he : step ⟨.A, p, tape⟩ = ⟨.A, p - 1, t⟩ := by
        simp [step, hp, rule, t, sub_eq_add_neg]
      simp only [steps, he]
      refine ⟨hs, by rw [hh]; omega, ?_⟩
      intro i
      rw [hw i]
      by_cases e : i = p
      · subst i
        have h₁ : ¬ (p - 1 - k < p ∧ p ≤ p - 1) := by omega
        have h₂ : p - (k + 1 : ℕ) < p ∧ p ≤ p := by omega
        simp [h₁, h₂, t]
      · have heq : (p - 1 - k < i ∧ i ≤ p - 1) ↔
            (p - (k + 1 : ℕ) < i ∧ i ≤ p) := by omega
        simp only [heq, t, Function.update_of_ne e]
  · intro q
    cases q <;> simp [rule]
  · simp [step, blankCfg, rule]

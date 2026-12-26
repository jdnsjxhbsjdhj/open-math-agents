import OMAStatements.S_mo_506841

open OMA.S_mo_506841

theorem OMA.solution : type_of% @OMA.S_mo_506841.main := by
  intro k _ a b c ha hb hc two
  have zero : a 0 = 0 ∧ b 0 = 0 := by
    have h1 := ha 0 0
    have h2 := hb 0 0
    simp only [zero_smul] at h1 h2
    exact ⟨by rw [h1]; ring, by rw [h2]; ring⟩
  have h1 : ∀ x w, F a b c (phi a b (x, w)).1 (phi a b (x, w)).2 = a x ^ 4 * F a b c x w := by
    intro x w
    simp only [F, phi, ha, hb, hc]
    ring
  have h3 : ∀ x w, phi a b (x, w) = 0 ↔ x = 0 ∨ (a x = 0 ∧ b x = 0) := by
    intro x w
    simp only [phi, Prod.mk_eq_zero]
    constructor
    · rintro ⟨hx, hw⟩
      by_cases hx0 : x = 0
      · exact Or.inl hx0
      have hax : a x = 0 := (smul_eq_zero.mp hx).resolve_right hx0
      rw [hax, zero_mul, zero_add, neg_eq_zero] at hw
      exact Or.inr ⟨hax, (mul_eq_zero.mp hw).resolve_left two⟩
    · rintro (rfl | ⟨e1, e2⟩)
      · simp [zero.1, zero.2]
      · simp [e1, e2]
  have h4 : ∀ x w, x ≠ 0 → phi a b (x, w) = 0 → F a b c x w = 0 →
      c x = 0 ∧ ∀ w', F a b c x w' = 0 := by
    intro x w hx hp hF
    obtain ⟨e1, e2⟩ := ((h3 x w).mp hp).resolve_left hx
    have hcx : c x = 0 := by simpa [F, e1, e2] using hF
    exact ⟨hcx, fun w' => by simp [F, e1, e2, hcx]⟩
  refine ⟨h1, ?_, h3, h4, ?_⟩
  · intro x w
    simp only [phi, ha, hb, smul_smul]
    refine Prod.ext ?_ ?_
    · exact congrArg (· • x) (by ring)
    · dsimp only
      ring
  · intro gen x w hp hF
    by_contra hx
    obtain ⟨e1, e2⟩ := ((h3 x w).mp hp).resolve_left hx
    exact gen x hx e1 e2 (h4 x w hx hp hF).1

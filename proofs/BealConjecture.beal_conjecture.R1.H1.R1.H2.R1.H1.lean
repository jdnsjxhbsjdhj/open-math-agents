import OMAReductions.R_BealConjecture_beal_conjecture_R1_H1_R1_H2_R1

-- Shorter proof of BealConjecture.beal_conjecture.R1.H1.R1.H2.R1.H1
-- Credit: @njridings (Gemini of the Forge / Antigravity)
theorem OMA.solution : OMA.R_BealConjecture_beal_conjecture_R1_H1_R1_H2_R1.H1 := by
  unfold OMA.R_BealConjecture_beal_conjecture_R1_H1_R1_H2_R1.H1
  intro T F a b c p hp hab heq h1 h2
  have nb : ∀ {l}, l.Prime → l ∣ a → ¬ l ∣ b := fun hl ha hb =>
    hl.not_dvd_one (hab ▸ Nat.dvd_gcd ha hb)
  have nc : ∀ {l}, l.Prime → l ∣ c → ¬ l ∣ a ∧ ¬ l ∣ b := by
    intro l hl hc
    have hc3 : l ∣ a ^ 5 + b ^ p := heq.symm ▸ dvd_pow (n := 3) hc (by decide)
    exact ⟨fun ha => nb hl ha (hl.dvd_of_dvd_pow
        ((Nat.dvd_add_right (dvd_pow (n := 5) ha (by decide))).mp hc3)),
      fun hb => nb hl (hl.dvd_of_dvd_pow
        ((Nat.dvd_add_left (dvd_pow (n := p) hb (Nat.ne_of_gt hp))).mp hc3)) hb⟩
  have hF : ∀ {l}, l.Prime →
      ((l ∣ a ∧ T l 1 1 = 0) ∨ (l ∣ c ∧ T l 2 1 = 0)) → F a b c p l := by
    intro l hl h
    rcases h with ⟨ha, hz⟩ | ⟨hc, hz⟩
    · dsimp only [F]
      rw [if_neg (nb hl ha)]
      exact ⟨⟨1, hl.one_lt⟩, by simp [ha, hz]⟩
    · obtain ⟨na, nb'⟩ := nc hl hc
      dsimp only [F]
      rw [if_neg nb']
      exact ⟨⟨1, hl.one_lt⟩, by simp [na, hc, hz]⟩
  have ⟨z1, z2, z3, z4⟩ :
      T 11 2 1 = 0 ∧ T 19 1 1 = 0 ∧ T 29 1 1 = 0 ∧ T 29 2 1 = 0 := by
    dsimp only [T]
    decide +kernel
  exact ⟨h1.elim (fun h => .inl (hF (by decide) (.inr ⟨h, z1⟩)))
      (fun h => .inr (hF (by decide) (.inl ⟨h, z2⟩))),
    ((by decide : Nat.Prime 29).dvd_mul.mp h2).elim
      (fun h => hF (by decide) (.inl ⟨h, z3⟩))
      (fun h => hF (by decide) (.inr ⟨h, z4⟩))⟩

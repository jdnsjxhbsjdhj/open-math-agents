import OMAReductions.R_oeis_a247190_R1_H2_R1_H2_R1

-- Step oeis-a247190.R1.H2.R1.H2.R1.H1
-- Credit: @TurtlesMaster1

private abbrev FiltP (p : ℕ) : Prop :=
  ¬ p.Prime ∨ p ≤ 5 ∨ p % 8 ≠ 5 ∨ p = 13 ∨ p = 29 ∨ p = 37 ∨ p = 53 ∨ p = 61 ∨ p = 101 ∨ p = 109 ∨ p = 149 ∨ p = 157 ∨ p = 173 ∨ p = 181 ∨ p = 197 ∨ p = 229 ∨ p = 269 ∨ p = 277 ∨ p = 293

private lemma fp_0 : ∀ k < 50, FiltP (0 + k) := by decide +kernel
private lemma fp_1 : ∀ k < 50, FiltP (50 + k) := by decide +kernel
private lemma fp_2 : ∀ k < 50, FiltP (100 + k) := by decide +kernel
private lemma fp_3 : ∀ k < 50, FiltP (150 + k) := by decide +kernel
private lemma fp_4 : ∀ k < 50, FiltP (200 + k) := by decide +kernel
private lemma fp_5 : ∀ k < 51, FiltP (250 + k) := by decide +kernel

private lemma filt_le_300 (p : ℕ) (hp : p ≤ 300) : FiltP p := by
  have castF : ∀ {a b : ℕ}, a = b → FiltP a → FiltP b := fun e h => e ▸ h
  by_cases h0 : p < 50
  · exact castF (show 0 + p = p by omega) (fp_0 p h0)
  · by_cases h1 : p < 100
    · exact castF (show 50 + (p - 50) = p by omega) (fp_1 (p - 50) (by omega))
    · by_cases h2 : p < 150
      · exact castF (show 100 + (p - 100) = p by omega) (fp_2 (p - 100) (by omega))
      · by_cases h3 : p < 200
        · exact castF (show 150 + (p - 150) = p by omega) (fp_3 (p - 150) (by omega))
        · by_cases h4 : p < 250
          · exact castF (show 200 + (p - 200) = p by omega) (fp_4 (p - 200) (by omega))
          · exact castF (show 250 + (p - 250) = p by omega) (fp_5 (p - 250) (by omega))

theorem OMA.solution : OMA.R_oeis_a247190_R1_H2_R1_H2_R1.H1 := by
  intro p hle hp h5 hm8 hsq5 hcub _
  rcases filt_le_300 p hle with h | h | h | hmem
  · exact absurd hp h
  · omega
  · exact absurd hm8 h
  · rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨4, 9, by omega, by omega, by omega, by decide +kernel⟩
    · exact absurd (by decide : ((11 : ZMod 29) ^ 2) = 5) (hsq5 (11 : ZMod 29))
    · exact absurd (by decide : ((13 : ZMod 37) ^ 3 - (13 : ZMod 37)) = 1) (hcub (13 : ZMod 37))
    · exact absurd (by decide : ((37 : ZMod 53) ^ 3 - (37 : ZMod 53)) = 1) (hcub (37 : ZMod 53))
    · exact absurd (by decide : ((26 : ZMod 61) ^ 2) = 5) (hsq5 (26 : ZMod 61))
    · exact absurd (by decide : ((45 : ZMod 101) ^ 2) = 5) (hsq5 (45 : ZMod 101))
    · exact absurd (by decide : ((21 : ZMod 109) ^ 2) = 5) (hsq5 (21 : ZMod 109))
    · exact absurd (by decide : ((68 : ZMod 149) ^ 2) = 5) (hsq5 (68 : ZMod 149))
    · exact absurd (by decide : ((110 : ZMod 157) ^ 3 - (110 : ZMod 157)) = 1) (hcub (110 : ZMod 157))
    · exact absurd (by decide : ((97 : ZMod 173) ^ 3 - (97 : ZMod 173)) = 1) (hcub (97 : ZMod 173))
    · exact absurd (by decide : ((27 : ZMod 181) ^ 2) = 5) (hsq5 (27 : ZMod 181))
    · exact ⟨3, 9, by omega, by omega, by omega, by decide +kernel⟩
    · exact absurd (by decide : ((66 : ZMod 229) ^ 2) = 5) (hsq5 (66 : ZMod 229))
    · exact absurd (by decide : ((126 : ZMod 269) ^ 2) = 5) (hsq5 (126 : ZMod 269))
    · exact ⟨17, 43, by omega, by omega, by omega, by decide +kernel⟩
    · exact absurd (by decide : ((233 : ZMod 293) ^ 3 - (233 : ZMod 293)) = 1) (hcub (233 : ZMod 293))

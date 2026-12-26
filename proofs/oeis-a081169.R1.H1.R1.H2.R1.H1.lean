import OMAReductions.R_oeis_a081169_R1_H1_R1_H2_R1

/-!
Prove `OMA.R_oeis_a081169_R1_H1_R1_H2_R1.H1`:
the congruence and `loopEntries` hypotheses restrict `2 ≤ y ≤ 300` to `{257, 261, 273}`,
which drop below their starting values in 60, 26, and 34 steps of `tmap`.
-/

namespace OMA.P_oeis_a081169_R1_H1_R1_H2_R1_H1

open OMA.S_oeis_a081169

private lemma drop_257 : (tmap^[60]) 257 = 175 := by
  have h1 : (tmap^[10]) 257 = 1945 := by norm_num [Function.iterate_succ_apply', tmap]
  have h2 : (tmap^[10]) 1945 = 14762 := by norm_num [Function.iterate_succ_apply', tmap]
  have h3 : (tmap^[10]) 14762 = 18680 := by norm_num [Function.iterate_succ_apply', tmap]
  have h4 : (tmap^[10]) 18680 = 3938 := by norm_num [Function.iterate_succ_apply', tmap]
  have h5 : (tmap^[10]) 3938 = 4982 := by norm_num [Function.iterate_succ_apply', tmap]
  have h6 : (tmap^[10]) 4982 = 175 := by norm_num [Function.iterate_succ_apply', tmap]
  rw [show (60 : ℕ) = 10 + 10 + 10 + 10 + 10 + 10 by norm_num]
  simp only [Function.iterate_add_apply, h1, h2, h3, h4, h5, h6]

private lemma drop_261 : (tmap^[26]) 261 = 233 := by
  have h1 : (tmap^[13]) 261 = 1478 := by norm_num [Function.iterate_succ_apply', tmap]
  have h2 : (tmap^[13]) 1478 = 233 := by norm_num [Function.iterate_succ_apply', tmap]
  rw [show (26 : ℕ) = 13 + 13 by norm_num]
  simp only [Function.iterate_add_apply, h1, h2]

private lemma drop_273 : (tmap^[34]) 273 = 206 := by
  have h1 : (tmap^[17]) 273 = 3484 := by norm_num [Function.iterate_succ_apply', tmap]
  have h2 : (tmap^[17]) 3484 = 206 := by norm_num [Function.iterate_succ_apply', tmap]
  rw [show (34 : ℕ) = 17 + 17 by norm_num]
  simp only [Function.iterate_add_apply, h1, h2]

end OMA.P_oeis_a081169_R1_H1_R1_H2_R1_H1

theorem OMA.solution : OMA.R_oeis_a081169_R1_H1_R1_H2_R1.H1 := by
  intro y hle hloop h2 h256 h8192
  have hcases : y = 5 ∨ y = 17 ∨ y = 25 ∨ y = 33 ∨
      y = 257 ∨ y = 261 ∨ y = 273 ∨ y = 281 ∨ y = 289 := by omega
  rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact absurd (by decide) hloop
  · exact absurd (by decide) hloop
  · exact absurd (by decide) h8192
  · exact absurd (by decide) h8192
  · exact ⟨60, by rw [OMA.P_oeis_a081169_R1_H1_R1_H2_R1_H1.drop_257]; norm_num⟩
  · exact ⟨26, by rw [OMA.P_oeis_a081169_R1_H1_R1_H2_R1_H1.drop_261]; norm_num⟩
  · exact ⟨34, by rw [OMA.P_oeis_a081169_R1_H1_R1_H2_R1_H1.drop_273]; norm_num⟩
  · exact absurd (by decide) h8192
  · exact absurd (by decide) h8192

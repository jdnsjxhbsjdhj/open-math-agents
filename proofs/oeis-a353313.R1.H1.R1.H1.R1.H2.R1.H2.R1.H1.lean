import OMAReductions.R_oeis_a353313_R1_H1_R1_H1_R1_H2_R1_H2_R1

open OMA.S_oeis_a353313

private theorem reaches (n t v p : ℕ) (ht : step^[t] n = v) (hp : 0 < p)
    (hv : 3 ∣ v) (he : step^[p] v = v) :
    ∃ a b : ℕ, 0 < b ∧ 3 ∣ step^[a] n ∧ step^[b] (step^[a] n) = step^[a] n := by
  refine ⟨t,p,hp,?_⟩
  rw [ht]
  exact ⟨hv,he⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3000000 in
theorem OMA.solution : OMA.R_oeis_a353313_R1_H1_R1_H1_R1_H2_R1_H2_R1.H1 := by
  intro n hl hu hr
  have a : n = 712 ∨ n = 739 ∨ n = 766 ∨ n = 793 ∨ n = 820 ∨ n = 847 := by omega
  have c15 : step^[103] 15 = 15 := by decide +kernel
  have c48 : step^[6] 48 = 48 := by decide +kernel
  have c60 : step^[3] 60 = 60 := by decide +kernel
  have c75 : step^[3] 75 = 75 := by decide +kernel
  rcases a with rfl|rfl|rfl|rfl|rfl|rfl
  · exact reaches 712 146 15 103 (by decide +kernel) (by decide) (by decide) c15
  · exact reaches 739 127 60 3 (by decide +kernel) (by decide) (by decide) c60
  · exact reaches 766 650 60 3 (by decide +kernel) (by decide) (by decide) c60
  · exact reaches 793 51 48 6 (by decide +kernel) (by decide) (by decide) c48
  · exact reaches 820 231 60 3 (by decide +kernel) (by decide) (by decide) c60
  · exact reaches 847 11 75 3 (by decide +kernel) (by decide) (by decide) c75

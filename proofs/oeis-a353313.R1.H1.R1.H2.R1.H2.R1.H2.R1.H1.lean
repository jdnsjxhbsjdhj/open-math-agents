import OMAReductions.R_oeis_a353313_R1_H1_R1_H2_R1_H2_R1_H2_R1

open OMA.S_oeis_a353313

private theorem reaches (n t v p : ℕ) (ht : step^[t] n = v) (hp : 0 < p)
    (hv : 3 ∣ v) (he : step^[p] v = v) :
    ∃ a b : ℕ, 0 < b ∧ 3 ∣ step^[a] n ∧ step^[b] (step^[a] n) = step^[a] n := by
  refine ⟨t,p,hp,?_⟩
  rw [ht]
  exact ⟨hv,he⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3000000 in
theorem OMA.solution : OMA.R_oeis_a353313_R1_H1_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro n hl hu hr
  have a : n = 1099 ∨ n = 1126 ∨ n = 1153 ∨ n = 1180 ∨ n = 1207 ∨ n = 1234 := by omega
  have c15 : step^[103] 15 = 15 := by decide +kernel
  have c60 : step^[3] 60 = 60 := by decide +kernel
  rcases a with rfl|rfl|rfl|rfl|rfl|rfl
  · exact reaches 1099 10 60 3 (by decide +kernel) (by decide) (by decide) c60
  · exact reaches 1126 164 15 103 (by decide +kernel) (by decide) (by decide) c15
  · exact reaches 1153 186 15 103 (by decide +kernel) (by decide) (by decide) c15
  · exact reaches 1180 76 60 3 (by decide +kernel) (by decide) (by decide) c60
  · exact reaches 1207 851 60 3 (by decide +kernel) (by decide) (by decide) c60
  · exact reaches 1234 126 60 3 (by decide +kernel) (by decide) (by decide) c60

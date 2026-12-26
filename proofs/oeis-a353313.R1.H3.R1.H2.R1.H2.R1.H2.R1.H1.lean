import OMAReductions.R_oeis_a353313_R1_H3_R1_H2_R1_H2_R1_H2_R1

open OMA.S_oeis_a353313

private theorem reaches (n t v p : ℕ) (ht : step^[t] n = v) (hp : 0 < p)
    (hv : 3 ∣ v) (he : step^[p] v = v) :
    ∃ a b : ℕ, 0 < b ∧ 3 ∣ step^[a] n ∧ step^[b] (step^[a] n) = step^[a] n := by
  refine ⟨t,p,hp,?_⟩
  rw [ht]
  exact ⟨hv,he⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3000000 in
theorem OMA.solution : OMA.R_oeis_a353313_R1_H3_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro n hl hu hr
  have a : n = 1418 ∨ n = 1445 ∨ n = 1472 ∨ n = 1499 ∨ n = 1526 ∨ n = 1553 := by omega
  have c60 : step^[3] 60 = 60 := by decide +kernel
  rcases a with rfl|rfl|rfl|rfl|rfl|rfl
  · exact reaches 1418 261 60 3 (by decide +kernel) (by decide) (by decide) c60
  · exact reaches 1445 31 60 3 (by decide +kernel) (by decide) (by decide) c60
  · exact reaches 1472 53 60 3 (by decide +kernel) (by decide) (by decide) c60
  · exact reaches 1499 242 60 3 (by decide +kernel) (by decide) (by decide) c60
  · exact reaches 1526 138 60 3 (by decide +kernel) (by decide) (by decide) c60
  · exact reaches 1553 34 60 3 (by decide +kernel) (by decide) (by decide) c60

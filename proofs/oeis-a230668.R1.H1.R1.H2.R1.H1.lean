import OMAReductions.R_oeis_a230668_R1_H1_R1_H2_R1

open OMA.S_oeis_a230668

theorem OMA.solution : OMA.R_oeis_a230668_R1_H1_R1_H2_R1.H1 := by
  intro m _ hmax hr hg
  -- The fifth term is one of 25, 45, ..., 325.
  have h : ∀ j : Fin 16, ¬ Good (20 * j.val + 25) := by
    unfold Good
    decide +kernel
  have he : m + 8 = 20 * (m / 20) + 25 := by omega
  rw [he] at hg
  exact (h ⟨m / 20, by omega⟩ hg).elim

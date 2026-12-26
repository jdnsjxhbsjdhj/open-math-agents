import OMAReductions.R_Erdos1055_erdos_1055_R1_H2_R1

open Erdos1055

theorem OMA.solution : OMA.R_Erdos1055_erdos_1055_R1_H2_R1.H3 := by
  constructor
  · intro x
    unfold IsOfClass PNat.caseStrongInductionOn
    rw [PNat.strongInductionOn]
    rfl
  · rintro ⟨_ | k, hk⟩ x
    · exact (Nat.lt_irrefl 0 hk).elim
    unfold IsOfClass PNat.caseStrongInductionOn
    rw [PNat.strongInductionOn]
    constructor
    · rintro ⟨a, b, c⟩
      refine ⟨a, ?_, c⟩
      intro t ht
      obtain ⟨m, hm, h⟩ := b t ht
      exact ⟨m, hm, h⟩
    · rintro ⟨a, b, c⟩
      refine ⟨a, ?_, c⟩
      intro t ht
      obtain ⟨m, hm, h⟩ := b t ht
      exact ⟨m, hm, h⟩

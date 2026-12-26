import OMAReductions.R_Selfridge_selfridge_conjecture_R1_H2_R1_H2_R1_H2_R1

private abbrev possible (r : ℕ) : Prop :=
  2 ≤ 2*r+3 ∧ (2*r+3).minFac = 2*r+3

set_option maxRecDepth 4000 in
set_option maxHeartbeats 4000000 in
private theorem check : ∀ i : Fin 301, let r := 2+i.val
    possible r →
    ¬ ((2*r+3)^2 ∣ 2^(r+1)-1 ∨ (2*r+3)^2 ∣ 2^(r+1)+1) := by
  decide +kernel

theorem OMA.solution : OMA.R_Selfridge_selfridge_conjecture_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro r hl hu hp h
  have a := check ⟨r-2, by omega⟩
  dsimp only at a
  rw [show 2+(r-2)=r by omega] at a
  exact (a (Nat.prime_def_minFac.mp hp) h).elim

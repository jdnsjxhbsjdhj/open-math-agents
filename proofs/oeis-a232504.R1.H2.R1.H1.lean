import OMAReductions.R_oeis_a232504_R1_H2_R1
import Mathlib

private lemma p1_eq : Fintype.card (Nat.Partition 1) = 1 := by decide
private lemma q1_eq : (Nat.Partition.distincts 1).card = 1 := by decide

theorem OMA.solution : OMA.R_oeis_a232504_R1_H2_R1.H1 := by
  intro n hn hpr
  rcases hpr with hp | hq
  · refine ⟨n - 1, 1, by omega, by omega, by omega, ?_⟩
    rwa [q1_eq]
  · refine ⟨1, n - 1, by omega, by omega, by omega, ?_⟩
    rwa [p1_eq]

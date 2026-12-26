import OMAReductions.R_arxiv_2001_06995_R1

/-!
Split tail 13 ≤ v at v = 313.
-/

namespace OMA.R_arxiv_2001_06995_R1_H2_R1

open OMA.S_arxiv_2001_06995

def H1 : Prop :=
  ∀ v : ℕ, 13 ≤ v → v ≤ 313 → v % 6 = 1 → ¬ v.Prime →
    ∀ blocks : Finset (Finset (ZMod v)),
      IsCyclicSteinerTripleSystem blocks →
      ∃ reps : Finset (Finset (ZMod v)), IsSymmetricRepresentativeFamily blocks reps

def H2 : Prop :=
  ∀ v : ℕ, 313 < v → v % 6 = 1 → ¬ v.Prime →
    ∀ blocks : Finset (Finset (ZMod v)),
      IsCyclicSteinerTripleSystem blocks →
      ∃ reps : Finset (Finset (ZMod v)), IsSymmetricRepresentativeFamily blocks reps

theorem main : H1 → H2 → OMA.R_arxiv_2001_06995_R1.H2 := by
  intro h1 h2 v hlo
  by_cases hle : v ≤ 313
  · exact h1 v hlo hle
  · exact h2 v (by omega)

end OMA.R_arxiv_2001_06995_R1_H2_R1

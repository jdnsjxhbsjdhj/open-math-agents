import OMAReductions.R_arxiv_2004_08528_R1_H2_R1

/-!
Split H2 at d = 300.
-/

namespace OMA.R_arxiv_2004_08528_R1_H2_R1_H2_R1

open SimpleGraph OMA.S_arxiv_2004_08528
open Finset

def H1 : Prop :=
  ∀ (d : ℕ), d ≤ 300 → 5 ≤ d → ∀ H : SimpleGraph (Fin (d+1)),
    IsPlanar H → IsThreeDegenerate H →
    (∀ K : SimpleGraph (Fin (d+1)), H ≤ K → IsThreeDegenerate K → K = H) →
    ∀ (V : Type) [Fintype V] [Nonempty V] (G : SimpleGraph V),
    (∀ v : V, d ≤ (G.neighborSet v).ncard) →
    (¬ ∃ f : Fin (d+1) ↪ V, ∀ a b, H.Adj a b → G.Adj (f a) (f b)) →
    ContainsSubdivision G H

def H2 : Prop :=
  ∀ (d : ℕ), 300 < d → 5 ≤ d → ∀ H : SimpleGraph (Fin (d+1)),
    IsPlanar H → IsThreeDegenerate H →
    (∀ K : SimpleGraph (Fin (d+1)), H ≤ K → IsThreeDegenerate K → K = H) →
    ∀ (V : Type) [Fintype V] [Nonempty V] (G : SimpleGraph V),
    (∀ v : V, d ≤ (G.neighborSet v).ncard) →
    (¬ ∃ f : Fin (d+1) ↪ V, ∀ a b, H.Adj a b → G.Adj (f a) (f b)) →
    ContainsSubdivision G H

theorem main : H1 → H2 → OMA.R_arxiv_2004_08528_R1_H2_R1.H2 := by
  intro h1 h2 d
  by_cases hle : d ≤ 300
  · exact h1 d hle
  · exact h2 d (by omega)

end OMA.R_arxiv_2004_08528_R1_H2_R1_H2_R1

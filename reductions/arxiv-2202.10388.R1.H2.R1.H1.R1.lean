import OMAReductions.R_arxiv_2202_10388_R1_H2_R1

/-!
Split H1 interval 4 ≤ k at k = 304.
-/

namespace OMA.R_arxiv_2202_10388_R1_H2_R1_H1_R1

open SimpleGraph

def H1 : Prop :=
  ∀ k : ℕ, 4 ≤ k → k ≤ 304 → ∀ (V : Type) [Fintype V] (H : SimpleGraph V) [DecidableRel H.Adj], H.Connected →
    ((H.edgeSet.ncard:ℤ) - (Fintype.card V:ℤ) ≤ ((k + 1).choose 2 : ℤ) - 2) →
    (∀ v : V, 3 ≤ H.degree v) →
    Fintype.card V + 4 ≤ 2*((k+1).choose 2) →
    (∀ P : Finset V, (H.induce ((P : Set V)ᶜ)).IsAcyclic → k ≤ P.card) →
    ∃ C : ℕ, ∀ (n : ℕ), 1 ≤ n → ∀ (W : Type) [Fintype W] (G : SimpleGraph W),
      C*n^k ≤ Fintype.card W →
        (∃ f : V → W, Function.Injective f ∧ ∀ a b, H.Adj a b → G.Adj (f a) (f b)) ∨
        ∃ s : Finset W, Gᶜ.IsNClique n s

def H2 : Prop :=
  ∀ k : ℕ, 304 < k → ∀ (V : Type) [Fintype V] (H : SimpleGraph V) [DecidableRel H.Adj], H.Connected →
    ((H.edgeSet.ncard:ℤ) - (Fintype.card V:ℤ) ≤ ((k + 1).choose 2 : ℤ) - 2) →
    (∀ v : V, 3 ≤ H.degree v) →
    Fintype.card V + 4 ≤ 2*((k+1).choose 2) →
    (∀ P : Finset V, (H.induce ((P : Set V)ᶜ)).IsAcyclic → k ≤ P.card) →
    ∃ C : ℕ, ∀ (n : ℕ), 1 ≤ n → ∀ (W : Type) [Fintype W] (G : SimpleGraph W),
      C*n^k ≤ Fintype.card W →
        (∃ f : V → W, Function.Injective f ∧ ∀ a b, H.Adj a b → G.Adj (f a) (f b)) ∨
        ∃ s : Finset W, Gᶜ.IsNClique n s

theorem main : H1 → H2 → OMA.R_arxiv_2202_10388_R1_H2_R1.H1 := by
  intro h1 h2 k hlo
  by_cases hle : k ≤ 304
  · exact h1 k hlo hle
  · exact h2 k (by omega)

end OMA.R_arxiv_2202_10388_R1_H2_R1_H1_R1

import OMAReductions.R_arxiv_2007_00182_R1

/-!
Split H1 at m = 300.
-/

namespace OMA.R_arxiv_2007_00182_R1_H1_R1

open SimpleGraph OMA.S_arxiv_2007_00182
open scoped BigOperators

def H1 : Prop :=
  ∀ m : ℕ, m ≤ 300 → (m + 2).Prime → 5 ≤ m + 2 →
    ∀ (V : Type) [Fintype V] (G : SimpleGraph V), IsPlanar G →
      G.egirth = ((m + 2 : ℕ) : ℕ∞) →
      (∀ (v : V) (w : G.Walk v v), w.IsCycle → m + 2 < w.length →
        (m + 2) * (m + 2 - 2) < w.length) →
      ∃ d : V → V → Fin (m + 2),
        (∀ x y, G.Adj x y → d x y = -d y x) ∧
        (∀ x y, G.Adj x y → d x y = 1 ∨ d y x = 1) ∧
        ∀ (v : V) (w : G.Walk v v), w.IsCycle →
          ∑ i ∈ Finset.range w.length, d (w.getVert i) (w.getVert (i + 1)) = 0

def H2 : Prop :=
  ∀ m : ℕ, 300 < m → (m + 2).Prime → 5 ≤ m + 2 →
    ∀ (V : Type) [Fintype V] (G : SimpleGraph V), IsPlanar G →
      G.egirth = ((m + 2 : ℕ) : ℕ∞) →
      (∀ (v : V) (w : G.Walk v v), w.IsCycle → m + 2 < w.length →
        (m + 2) * (m + 2 - 2) < w.length) →
      ∃ d : V → V → Fin (m + 2),
        (∀ x y, G.Adj x y → d x y = -d y x) ∧
        (∀ x y, G.Adj x y → d x y = 1 ∨ d y x = 1) ∧
        ∀ (v : V) (w : G.Walk v v), w.IsCycle →
          ∑ i ∈ Finset.range w.length, d (w.getVert i) (w.getVert (i + 1)) = 0

theorem main : H1 → H2 → OMA.R_arxiv_2007_00182_R1.H1 := by
  intro h1 h2 m
  by_cases hle : m ≤ 300
  · exact h1 m hle
  · exact h2 m (by omega)

end OMA.R_arxiv_2007_00182_R1_H1_R1

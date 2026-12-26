import OMAReductions.R_arxiv_1809_05975_R1_H2_R1_H2_R1
import Mathlib

-- Credit: @bigdegenenergy

namespace OMA.R_arxiv_1809_05975_R1_H2_R1_H2_R1_H2_R1

/-- Extend a coloring at a vertex of degree at most four using smaller graphs. -/
def H1 : Prop :=
  let admissible : {V : Type} → SimpleGraph V → Prop := fun G =>
    (¬ OMA.S_arxiv_1809_05975.HasCompleteMinor G 5) ∧
    ¬ (∃ (A B : Fin 3 → Set _),
      (∀ i, (A i).Nonempty ∧ (G.induce (A i)).Connected) ∧
      (∀ j, (B j).Nonempty ∧ (G.induce (B j)).Connected) ∧
      (∀ i j, i ≠ j → Disjoint (A i) (A j)) ∧
      (∀ i j, i ≠ j → Disjoint (B i) (B j)) ∧
      (∀ i j, Disjoint (A i) (B j)) ∧
      (∀ i j, ∃ u ∈ A i, ∃ v ∈ B j, G.Adj u v))
  let smaller : ℕ → Prop := fun n =>
    ∀ (W : Type) [Fintype W] (F : SimpleGraph W),
      Fintype.card W < n → admissible F → F.Colorable 4
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj],
    admissible G → smaller (Fintype.card V) →
    ∀ v : V, (Finset.univ.filter (fun u => G.Adj v u)).card ≤ 4 → G.Colorable 4

/-- A smallest nonempty counterexample must have minimum degree at least five. -/
def H2 : Prop :=
  let admissible : {V : Type} → SimpleGraph V → Prop := fun G =>
    (¬ OMA.S_arxiv_1809_05975.HasCompleteMinor G 5) ∧
    ¬ (∃ (A B : Fin 3 → Set _),
      (∀ i, (A i).Nonempty ∧ (G.induce (A i)).Connected) ∧
      (∀ j, (B j).Nonempty ∧ (G.induce (B j)).Connected) ∧
      (∀ i j, i ≠ j → Disjoint (A i) (A j)) ∧
      (∀ i j, i ≠ j → Disjoint (B i) (B j)) ∧
      (∀ i j, Disjoint (A i) (B j)) ∧
      (∀ i j, ∃ u ∈ A i, ∃ v ∈ B j, G.Adj u v))
  let smaller : ℕ → Prop := fun n =>
    ∀ (W : Type) [Fintype W] (F : SimpleGraph W),
      Fintype.card W < n → admissible F → F.Colorable 4
  ∀ (V : Type) [Fintype V] [Nonempty V] (G : SimpleGraph V) [DecidableRel G.Adj],
    admissible G → smaller (Fintype.card V) →
    (∀ v : V, 5 ≤ (Finset.univ.filter (fun u => G.Adj v u)).card) → G.Colorable 4

theorem main : H1 → H2 → OMA.R_arxiv_1809_05975_R1_H2_R1_H2_R1.H2 := by
  intro low high
  let admissible : {V : Type} → SimpleGraph V → Prop := fun G =>
    (¬ OMA.S_arxiv_1809_05975.HasCompleteMinor G 5) ∧
    ¬ (∃ (A B : Fin 3 → Set _),
      (∀ i, (A i).Nonempty ∧ (G.induce (A i)).Connected) ∧
      (∀ j, (B j).Nonempty ∧ (G.induce (B j)).Connected) ∧
      (∀ i j, i ≠ j → Disjoint (A i) (A j)) ∧
      (∀ i j, i ≠ j → Disjoint (B i) (B j)) ∧
      (∀ i j, Disjoint (A i) (B j)) ∧
      (∀ i j, ∃ u ∈ A i, ∃ v ∈ B j, G.Adj u v))
  let smaller : ℕ → Prop := fun n =>
    ∀ (W : Type) [Fintype W] (F : SimpleGraph W),
      Fintype.card W < n → admissible F → F.Colorable 4
  have allColorable : ∀ n : ℕ, smaller n := by
    intro n
    induction n using Nat.strongRecOn with
    | ind n ih =>
      intro V _ G hn hG
      classical
      cases isEmpty_or_nonempty V with
      | inl hempty =>
        exact ⟨SimpleGraph.Coloring.mk (fun v => isEmptyElim v)
          (fun {u} _ => isEmptyElim u)⟩
      | inr hnonempty =>
        by_cases hv : ∃ v : V, (Finset.univ.filter (fun u => G.Adj v u)).card ≤ 4
        · obtain ⟨v, hv⟩ := hv
          exact low V G hG (ih _ hn) v hv
        · refine high V G hG (ih _ hn) (fun v => ?_)
          exact Nat.succ_le_of_lt (Nat.lt_of_not_ge (fun h => hv ⟨v, h⟩))
  intro V _ G _ hK5 _ _ _ _ _ hK33
  exact allColorable (Fintype.card V + 1) V G (Nat.lt_succ_self _) ⟨hK5, hK33⟩

end OMA.R_arxiv_1809_05975_R1_H2_R1_H2_R1_H2_R1

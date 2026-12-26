import OMAReductions.R_opg_hoand_reed_conjecture_R2

/-!
Split H2 at k = 300.
-/

namespace OMA.R_opg_hoand_reed_conjecture_R2_H2_R1

open Set

def H1 : Prop :=
  ∀ (k : ℕ), k ≤ 300 → 1 ≤ k →
  ∀ (V : Type) [Fintype V] [Nonempty V] (G : Digraph V) [DecidableRel G.Adj],
    (∀ v, ¬ G.Adj v v) →
    (∀ v, k + 1 ≤ OMA.S_opg_hoand_reed_conjecture.outdegree G v) →
    (∃ (len : Fin k → ℕ) (C : (j : Fin k) → Fin (len j) → V),
      (∀ j, OMA.S_opg_hoand_reed_conjecture.IsDirectedCycle G (C j)) ∧
      ∀ j : Fin k,
        (Set.range (C j) ∩ ⋃ (i : Fin k) (_ : i < j), Set.range (C i)).ncard ≤ 1) →
    (∃ (len : Fin (k + 1) → ℕ) (C : (j : Fin (k + 1)) → Fin (len j) → V),
      (∀ j, OMA.S_opg_hoand_reed_conjecture.IsDirectedCycle G (C j)) ∧
      ∀ j : Fin (k + 1),
        (Set.range (C j) ∩ ⋃ (i : Fin (k + 1)) (_ : i < j), Set.range (C i)).ncard ≤ 1)

def H2 : Prop :=
  ∀ (k : ℕ), 300 < k → 1 ≤ k →
  ∀ (V : Type) [Fintype V] [Nonempty V] (G : Digraph V) [DecidableRel G.Adj],
    (∀ v, ¬ G.Adj v v) →
    (∀ v, k + 1 ≤ OMA.S_opg_hoand_reed_conjecture.outdegree G v) →
    (∃ (len : Fin k → ℕ) (C : (j : Fin k) → Fin (len j) → V),
      (∀ j, OMA.S_opg_hoand_reed_conjecture.IsDirectedCycle G (C j)) ∧
      ∀ j : Fin k,
        (Set.range (C j) ∩ ⋃ (i : Fin k) (_ : i < j), Set.range (C i)).ncard ≤ 1) →
    (∃ (len : Fin (k + 1) → ℕ) (C : (j : Fin (k + 1)) → Fin (len j) → V),
      (∀ j, OMA.S_opg_hoand_reed_conjecture.IsDirectedCycle G (C j)) ∧
      ∀ j : Fin (k + 1),
        (Set.range (C j) ∩ ⋃ (i : Fin (k + 1)) (_ : i < j), Set.range (C i)).ncard ≤ 1)

theorem main : H1 → H2 → OMA.R_opg_hoand_reed_conjecture_R2.H2 := by
  intro h1 h2 k
  by_cases hle : k ≤ 300
  · exact h1 k hle
  · exact h2 k (by omega)

end OMA.R_opg_hoand_reed_conjecture_R2_H2_R1

import OMAReductions.R_opg_arc_disjoint_directed_cycles_in_regular_directed_graphs_R2_H2_R3

-- Credit: @kumagi
/-! Strong-induction reduction for the degree k ≥ 4 branch.
In the dense-order case, reverse-complement has degree n−1−k<k; its
one-way arcs agree with G. Removing each reciprocal pair costs at most one
packed cycle by splicing, and counting mutual pairs gives the transfer.
In the positive constant reciprocal-degree case, removing mutual pairs reduces
degree to k−b and recovers the lost cycles as disjoint digons.
The two degree-reducing cases are separated from the residual, with any
low-degree bases (k≤3) part of the first transfer task. The induction
hypothesis is strictly smaller degree on the *same* finite vertex type,
never an assumption about the current degree. Prior cycle extraction and
low-degree proofs credited to @Deldor14 and @pankajarm. -/
open OMA.S_opg_arc_disjoint_directed_cycles_in_regular_directed_graphs
open Finset
open scoped Classical
namespace OMA.R_opg_arc_disjoint_directed_cycles_in_regular_directed_graphs_R2_H2_R3_H2_R1

def H1 : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] [Nonempty V] (G : Digraph V)
    [DecidableRel G.Adj] (k : ℕ), 4 ≤ k →
    (∀ v, ¬ G.Adj v v) →
    (∀ v, (univ.filter (fun w => G.Adj v w)).card = k) →
    (∀ v, (univ.filter (fun w => G.Adj w v)).card = k) →
    (Fintype.card V ≤ 2*k ∨
      ∃ b : ℕ, 0 < b ∧ ∀ v, (univ.filter (fun w => G.Adj v w ∧ G.Adj w v)).card = b) →
    (∀ d : ℕ, 4 ≤ d → d < k → ∀ (D : Digraph V) [DecidableRel D.Adj],
      (∀ v, ¬ D.Adj v v) →
      (∀ v, (univ.filter (fun w => D.Adj v w)).card = d) →
      (∀ v, (univ.filter (fun w => D.Adj w v)).card = d) →
      ∃ (len : Fin ((d + 1).choose 2) → ℕ) (cyc : ∀ j, Fin (len j) → V),
        (∀ j, IsDirectedCycle D (cyc j)) ∧
        ∀ i j, i ≠ j → Disjoint (arcSet (cyc i)) (arcSet (cyc j))) →
    ∃ (len : Fin ((k + 1).choose 2) → ℕ) (cyc : ∀ j, Fin (len j) → V),
      (∀ j, IsDirectedCycle G (cyc j)) ∧
      ∀ i j, i ≠ j → Disjoint (arcSet (cyc i)) (arcSet (cyc j))

def H2 : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] [Nonempty V] (G : Digraph V)
    [DecidableRel G.Adj] (k : ℕ), 4 ≤ k →
    (∀ v, ¬ G.Adj v v) →
    (∀ v, (univ.filter (fun w => G.Adj v w)).card = k) →
    (∀ v, (univ.filter (fun w => G.Adj w v)).card = k) →
    2*k+1 ≤ Fintype.card V →
    (¬ ∃ b : ℕ, 0 < b ∧ ∀ v, (univ.filter (fun w => G.Adj v w ∧ G.Adj w v)).card = b) →
    ∃ (len : Fin ((k + 1).choose 2) → ℕ) (cyc : ∀ j, Fin (len j) → V),
      (∀ j, IsDirectedCycle G (cyc j)) ∧
      ∀ i j, i ≠ j → Disjoint (arcSet (cyc i)) (arcSet (cyc j))

theorem main : H1 → H2 → OMA.R_opg_arc_disjoint_directed_cycles_in_regular_directed_graphs_R2_H2_R3.H2 := by
  classical
  intro h1 h2 V _ _ _ G _ k hk loop out inn
  have all : ∀ j : ℕ, 4 ≤ j → ∀ (D : Digraph V) [DecidableRel D.Adj],
      (∀ v, ¬ D.Adj v v) →
      (∀ v, (univ.filter (fun w => D.Adj v w)).card = j) →
      (∀ v, (univ.filter (fun w => D.Adj w v)).card = j) →
      ∃ (len : Fin ((j + 1).choose 2) → ℕ) (cyc : ∀ i, Fin (len i) → V),
        (∀ i, IsDirectedCycle D (cyc i)) ∧
        ∀ a b, a ≠ b → Disjoint (arcSet (cyc a)) (arcSet (cyc b)) := by
    intro j
    induction j using Nat.strong_induction_on with
    | h j ih =>
      intro hj D _ hl ho hi
      by_cases hn : Fintype.card V ≤ 2*j ∨
        ∃ b : ℕ, 0 < b ∧ ∀ v, (univ.filter (fun w => D.Adj v w ∧ D.Adj w v)).card=b
      · exact h1 V D j hj hl ho hi hn (fun d hd hlt => ih d hlt hd)
      · exact h2 V D j hj hl ho hi (by omega) (fun hm => hn (Or.inr hm))
  exact all k hk G loop out inn

end OMA.R_opg_arc_disjoint_directed_cycles_in_regular_directed_graphs_R2_H2_R3_H2_R1

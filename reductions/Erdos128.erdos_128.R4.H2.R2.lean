import OMAReductions.R_Erdos128_erdos_128_R4
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Data.Finset.Card
import Mathlib.Data.Nat.Dist
import Mathlib.Tactic

/-! # All-order cut cohesion in a minimal sparse-halves counterexample

Every proper cut of a minimum-order counterexample has density strictly greater than 1/25, with an explicit positive integral additive term except at singleton shores. Regular even blocks obey a strengthened correlated cut bound. This forces an additional quantitative cut condition in the counterexample alternative; it does not finish Erdős #128.

Uses @faddat’s merged R4 (#244605) and the edge count identity originally due to @iskamag. -/
-- Credit: @damred
namespace OMA.R_Erdos128_erdos_128_R4_H2_R2
open Finset SimpleGraph
def H1 : Prop :=
 ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
 G.CliqueFree 3 → Even (Fintype.card V) →
 (∀u v : V, u ≠ v → ¬G.Adj u v → ∃z,G.Adj u z ∧ G.Adj v z) →
 (∀ R : Finset V, R.card < Fintype.card V → ∃ S : Finset V, S ⊆ R ∧ 2*S.card+1 ≥ R.card ∧
   50*(G.induce (S : Set V)).edgeSet.ncard ≤ R.card^2) →
 (∀ S : Finset V, 2*S.card = Fintype.card V → Fintype.card V^2 < 50*(G.induce (S : Set V)).edgeSet.ncard) →
 let cross (A B : Finset V) : ℕ := ∑ x ∈ A, (B.filter (G.Adj x)).card
 let dev (A : Finset V) (c : ℕ) : ℕ := ∑ x ∈ A, Nat.dist ((A.filter (G.Adj x)).card) c
 (∀ (A B : Finset V) (m k : ℕ), Disjoint A B → A ∪ B = Finset.univ →
   A.card = 2*m → B.card = 2*k → 0 < m → 0 < k →
   A.card*B.card < 25*cross A B ∧ ∀c d:ℕ, 4*(A.card*B.card) < 25*(cross A B+dev A c+dev B d)) ∧
 (∀ A B : Finset V, Disjoint A B → A ∪ B = Finset.univ → 0 < A.card → A.card ≤ B.card →
  let k := A.card/2
  let pay := if A.card%2=0 then 0 else k/2
  A.card*B.card+25*(k-pay) < 25*cross A B)

def H2 : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
    G.CliqueFree 3 →
    Even (Fintype.card V) →
    (∀ R : Finset V, R.card < Fintype.card V →
      ∃ S : Finset V, S ⊆ R ∧ 2 * S.card + 1 ≥ R.card ∧
        50 * (G.induce (S : Set V)).edgeSet.ncard ≤ R.card ^ 2) →
    (∀ u v : V, u ≠ v → ¬ G.Adj u v → ∃ w : V, G.Adj u w ∧ G.Adj v w) →
    (∀ I : Set V, G.IsIndepSet I → 5 * I.ncard < 2 * Fintype.card V) →
    (∀ I : Finset V, I.Nonempty → G.IsIndepSet (I : Set V) →
      23 * I.card + 2 * Fintype.card V <
        25 * ({x : V | ∃ y ∈ I, G.Adj y x} : Set V).ncard) →
    (∃ v : V, 3 * (G.neighborSet v).ncard ≤ Fintype.card V) →
    (∀ V' : Set V, 2 * V'.ncard + 1 ≥ Fintype.card V →
      50 * (G.induce V').edgeSet.ncard > Fintype.card V ^ 2) →
(let cross (A B : Finset V) : ℕ := ∑ x ∈ A, (B.filter (G.Adj x)).card
 let dev (A : Finset V) (c : ℕ) : ℕ := ∑ x ∈ A, Nat.dist ((A.filter (G.Adj x)).card) c
 (∀ (A B : Finset V) (m k : ℕ), Disjoint A B → A ∪ B = Finset.univ →
   A.card = 2*m → B.card = 2*k → 0 < m → 0 < k →
   A.card*B.card < 25*cross A B ∧ ∀c d:ℕ, 4*(A.card*B.card) < 25*(cross A B+dev A c+dev B d)) ∧
 (∀ A B : Finset V, Disjoint A B → A ∪ B = Finset.univ → 0 < A.card → A.card ≤ B.card →
  let k := A.card/2
  let pay := if A.card%2=0 then 0 else k/2
  A.card*B.card+25*(k-pay) < 25*cross A B)) → False

theorem main : H1 → H2 → OMA.R_Erdos128_erdos_128_R4.H2 := by
 intro gl remain V inst G tf even minord diameter alpha expansion low bad
 classical
 apply remain V G tf even minord diameter alpha expansion low bad
 apply gl V G tf even diameter minord
 intro S size
 have n : (S : Set V).ncard = S.card := Set.ncard_coe_finset _
 exact bad (S : Set V) (by rw [n]; omega)
end OMA.R_Erdos128_erdos_128_R4_H2_R2

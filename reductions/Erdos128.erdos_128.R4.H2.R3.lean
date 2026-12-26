import OMAReductions.R_Erdos128_erdos_128_R4
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Data.Finset.Card
import Mathlib.Tactic
/-! # Vertex connectivity of a minimum counterexample to sparse halves

Any separator leaving two nonempty anticomplete shores has size greater than
2n/25. If it has size at most n/11, it is at least the minimum degree.
This is a finite-order obstruction for the saturated minimal counterexample,
not a solution of unrestricted Erdős #128. The new proof refills two
actual sparse halves completely outside the separating vertices. This
reduction uses only @faddat's merged minimum-order core (#244605), not the
separate cut-expansion reduction. -/
-- Credit: @damred
namespace OMA.R_Erdos128_erdos_128_R4_H2_R3
open Finset SimpleGraph
def H1 : Prop :=
 ∀ (V:Type)[Fintype V][DecidableEq V](G:SimpleGraph V)[DecidableRel G.Adj], G.CliqueFree 3 →
 Even (Fintype.card V) →
 (∀R:Finset V,R.card< Fintype.card V → ∃T⊆R,2*T.card+1≥ R.card ∧ 50*(G.induce (T:Set V)).edgeSet.ncard≤ R.card^2) →
 (∀u v:V,u≠v → ¬G.Adj u v → ∃z,G.Adj u z ∧ G.Adj v z) →
 (∀x:V,2*(Fintype.card V)<25*(univ.filter (G.Adj x)).card) →
 (∀T:Finset V,2*T.card=Fintype.card V → Fintype.card V^2<50*(G.induce (T:Set V)).edgeSet.ncard) → (
∀ A B S:Finset V, Disjoint A (B∪S) → Disjoint B S → A∪(B∪S)=univ → 0< A.card → 0< B.card →
 (∀u∈A,∀v∈B,¬G.Adj u v) →
 2*(Fintype.card V)<25*S.card ∧
 (Fintype.card V<11*S.card ∨ ∃x:V,(univ.filter (G.Adj x)).card≤ S.card)
)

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
    (
∀ A B S:Finset V, Disjoint A (B∪S) → Disjoint B S → A∪(B∪S)=univ → 0< A.card → 0< B.card →
 (∀u∈A,∀v∈B,¬G.Adj u v) →
 2*(Fintype.card V)<25*S.card ∧
 (Fintype.card V<11*S.card ∨ ∃x:V,(univ.filter (G.Adj x)).card≤ S.card)
) → False

theorem main : H1 → H2 → OMA.R_Erdos128_erdos_128_R4.H2 := by
 intro sep rem V inst G tf ev localH dia alpha exp low bad
 classical
 apply rem V G tf ev localH dia alpha exp low bad
 apply sep V G tf ev localH dia
 · intro x
   have ind:G.IsIndepSet (({x}:Finset V):Set V):=by
    intro u hu v hv ne
    have ux:u=x:=Finset.mem_singleton.mp hu
    have vx:v=x:=Finset.mem_singleton.mp hv
    exact False.elim (ne (ux.trans vx.symm))
   have m:=exp ({x}:Finset V) (by simp) ind
   have eq:{v:V|∃y∈({x}:Finset V),G.Adj y v}=((univ.filter (G.Adj x):Finset V):Set V):=by ext v;simp
   rw[eq,Set.ncard_coe_finset]at m
   simp only[card_singleton,mul_one]at m;omega
 · intro T size
   exact bad (T:Set V) (by rw[Set.ncard_coe_finset];omega)
end OMA.R_Erdos128_erdos_128_R4_H2_R3

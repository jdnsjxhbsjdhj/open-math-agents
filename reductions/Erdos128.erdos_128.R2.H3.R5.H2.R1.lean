import OMAReductions.R_Erdos128_erdos_128_R2_H3_R5
import Mathlib.Tactic

/-! # A bounded core or the paired cube for four-negative triangle-free graphs

H1 is a graph-theoretic classification, independent of the sparse-half
objective. Every graph with four negative eigenvalues either maps to the
explicit paired cube on fifteen sites, or maps to a twin-free induced core
of at most forty sites, with maximum degree at most six. H2 treats all
images of the paired cube; H3 treats preimages of precisely those bounded
cores. There is no assumption of uniform, equal or positive fibre sizes,
and no bound on the order or degrees of the graph originally presented.
This is a three-lemma reduction of the merged spectral target, not a proof
of the unrestricted conjecture. The structural proof and paired-cube
weight certificates are developed independently of H3. -/
-- Reduction Erdos128.erdos_128.R2.H3.R5.H2.R1 of Erdős Problem 128
-- Credit: @damred
namespace OMA.R_Erdos128_erdos_128_R2_H3_R5_H2_R1
open SimpleGraph

def H1 : Prop :=
 ∀(V:Type)[Fintype V][DecidableEq V](G:SimpleGraph V)[DecidableRel G.Adj],
 G.CliqueFree 3 → {i | (G.isHermitian_adjMatrix ℝ).eigenvalues i<0}.ncard=4 →
 (∃ f:V→ Fin 15, ∀u v,G.Adj u v → (((#[32640,10884,21762,6544,26120,1984,30752,43,45,51,53,75,77,83,85]:Array ℕ)[(f u).val]?).getD 0).testBit (f v).val=true) ∨ ∃S:Finset V, S.card≤40 ∧
  (∀x y:↥S, (∀z:↥S, G.Adj x.val z.val ↔ G.Adj y.val z.val) → x=y) ∧
  (∀v:↥S, (Finset.univ.filter ((G.induce (S:Set V)).Adj v)).card≤6) ∧
  {i | ((G.induce (S:Set V)).isHermitian_adjMatrix ℝ).eigenvalues i<0}.ncard≤4 ∧
  Nonempty (G →g G.induce (S:Set V))

def H2 : Prop :=
 ∀ (V:Type)[Fintype V](G:SimpleGraph V),
 (∃ f:V→ Fin 15, ∀u v,G.Adj u v → (((#[32640,10884,21762,6544,26120,1984,30752,43,45,51,53,75,77,83,85]:Array ℕ)[(f u).val]?).getD 0).testBit (f v).val=true) → ∃T:Finset V,T.card=Fintype.card V/2 ∧ 50*(G.induce (T:Set V)).edgeSet.ncard≤(Fintype.card V)^2

def H3 : Prop :=
 ∀(V:Type)[Fintype V][DecidableEq V](G:SimpleGraph V)[DecidableRel G.Adj],
 ∀S:Finset V,(G.induce (S:Set V)).CliqueFree 3 →
 (S.card≤40 ∧
  (∀x y:↥S, (∀z:↥S, G.Adj x.val z.val ↔ G.Adj y.val z.val) → x=y) ∧
  (∀v:↥S, (Finset.univ.filter ((G.induce (S:Set V)).Adj v)).card≤6) ∧
  {i | ((G.induce (S:Set V)).isHermitian_adjMatrix ℝ).eigenvalues i<0}.ncard≤4 ∧
  Nonempty (G →g G.induce (S:Set V))) → ∃T:Finset V,T.card=Fintype.card V/2 ∧ 50*(G.induce (T:Set V)).edgeSet.ncard≤(Fintype.card V)^2

theorem main : H1 → H2 → H3 → OMA.R_Erdos128_erdos_128_R2_H3_R5.H2 := by
 intro classify cube cores V _ _ G _ tri four
 rcases classify V G tri four with h|⟨S,hs⟩
 · exact cube V G h
 · exact cores V G S (tri.comap ((Embedding.induce (S:Set V)).isContained)) hs
end OMA.R_Erdos128_erdos_128_R2_H3_R5_H2_R1

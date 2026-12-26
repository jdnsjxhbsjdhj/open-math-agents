import OMAReductions.R_Erdos128_erdos_128_R2_H3_R5
import Mathlib.Combinatorics.SimpleGraph.Circulant

/-! # Eliminating all subquartic cyclic hosts from the spectral residual
A triangle-free circulant of degree at most four uses at most two inverse pairs.
Collapse the common divisor to a connected circle; a strict middle-third
character places the source in an Andrásfai graph. Above 18 positions the
character always exists. At smaller orders two explicit spectral hosts
suffice, even for the 18-position nonprimitive exception. Their negative
eigenvalue counts (including a singular case) are proved by integral congruence.
This applies to arbitrary homomorphic preimages, not only uniform blowups.
Uses @iskamag's R2 formalization of Bedenknecht–Mota–Reiher–Schacht's
Andrásfai case, and the spectral residual in @damred's merged R5 (#355689).
It removes this entire family from that residual; it does not close #128. -/
-- Credit: @damred
namespace OMA.R_Erdos128_erdos_128_R2_H3_R5_H3_R2
open SimpleGraph
def H1 : Prop :=
 ∀ (V : Type) [Fintype V] (G : SimpleGraph V),
  (∀ (k : ℕ), k = 12 ∨ k = 13 → ∀ (J : SimpleGraph (Fin k)) [DecidableRel J.Adj],
    J.CliqueFree 3 → {i | (J.isHermitian_adjMatrix ℝ).eigenvalues i < 0}.ncard = 4 → IsEmpty (G →g J)) →
  ∀ (p : ℕ) [NeZero p] (S : Set (ZMod p)) [DecidableRel (circulantGraph S).Adj],
    (circulantGraph S).degree 0 ≤ 4 → (circulantGraph S).CliqueFree 3 → (G →g circulantGraph S) →
    ∃ T : Finset V, T.card = Fintype.card V / 2 ∧
      50 * (G.induce (T : Set V)).edgeSet.ncard ≤ (Fintype.card V) ^ 2

def H2 : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V),
    12 ≤ Fintype.card V →
    73 * Fintype.card V ^ 2 < 800 * G.edgeSet.ncard →
    500000 * G.edgeSet.ncard < 99999 * Fintype.card V ^ 2 →
    (∀ I : Set V, G.IsIndepSet I → 5 * I.ncard < 2 * Fintype.card V) →
    (∃ a b c d : V, a ≠ c ∧ b ≠ d ∧ G.Adj a b ∧ G.Adj b c ∧ G.Adj c d ∧ G.Adj d a) →
    (∃ a b c d e : V, a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ a ≠ e ∧ b ≠ c ∧ b ≠ d ∧ b ≠ e ∧
      c ≠ d ∧ c ≠ e ∧ d ≠ e ∧ G.Adj a b ∧ G.Adj b c ∧ G.Adj c d ∧ G.Adj d e ∧ G.Adj e a) →
    (∃ a b c d : V, a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ G.Adj a b ∧ G.Adj c d ∧
      ¬ G.Adj a c ∧ ¬ G.Adj a d ∧ ¬ G.Adj b c ∧ ¬ G.Adj b d) →
    (∃ v : V, 3 * (G.neighborSet v).ncard ≤ Fintype.card V) →

    (∀ (W : Type) [Fintype W] [DecidableEq W] (J : SimpleGraph W) [DecidableRel J.Adj],
      J.CliqueFree 3 → {i | (J.isHermitian_adjMatrix ℝ).eigenvalues i < 0}.ncard ≤ 4 →
      IsEmpty (G →g J)) →
    (∀ (p : ℕ) [NeZero p] (S : Set (ZMod p)) [DecidableRel (circulantGraph S).Adj],
      (circulantGraph S).degree 0 ≤ 4 → (circulantGraph S).CliqueFree 3 →
      IsEmpty (G →g circulantGraph S)) →
    (∀ V' : Set V, 2 * V'.ncard + 1 ≥ Fintype.card V →
      50 * (G.induce V').edgeSet.ncard > Fintype.card V ^ 2) →
    ¬ G.CliqueFree 3

theorem main : H1 → H2 → OMA.R_Erdos128_erdos_128_R2_H3_R5.H3 := by
 intro small residual V inst G size lo hi alpha c4 c5 pair degree hosts bad tri
 apply residual V G size lo hi alpha c4 c5 pair degree hosts _ bad tri
 intro p pn S dec deg tf
 constructor
 intro f
 obtain ⟨T,sz,cost⟩:=small V G (fun k _ J _ triangular eq => hosts _ J triangular eq.le) p S deg tf f
 have card:(T:Set V).ncard=T.card:=Set.ncard_coe_finset _
 have counter:=bad (T:Set V) (by rw[card,sz];omega)
 omega
end OMA.R_Erdos128_erdos_128_R2_H3_R5_H3_R2

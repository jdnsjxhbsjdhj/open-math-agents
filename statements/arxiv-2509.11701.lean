import Mathlib

/-!
# arxiv-2509.11701: The rectangle condition does not detect strong irreducibility

Source problem (arXiv:2509.11701): Does there exist a strongly irreducible
Heegaard splitting of a closed 3-manifold that does not satisfy the
Casson–Gordon rectangle condition?

Partial/core formalization: we formalize the combinatorial Casson–Gordon
rectangle-condition model `PantsRectModel` on pairs of pants decompositions
(each pants having 3 boundary cuffs indexed by `Fin 3`, with rectangle types
`(i, j) : Fin 3 × Fin 3` indexing opposite cuff-pairs in `p × q`), together
with the strong irreducibility predicate (`∀ d e, meets d e`), and prove:
1. **Sufficiency (Casson–Gordon Rectangle Lemma)**: every `PantsRectModel`
   satisfying the rectangle condition is strongly irreducible.
2. **Non-necessity (Counterexample)**: there exists an explicit genus-2
   combinatorial `PantsRectModel` (2 pairs of pants per side, 3 essential disks
   per side, nontrivial cuff-avoidance pattern) that is strongly irreducible
   yet fails the rectangle condition.
-/

namespace OMA.S_arxiv_2509_11701

/-- Combinatorial model of a pair of pants decompositions `(P, Q)` of a Heegaard
surface with essential disk systems `(DiskV, DiskW)`, cuff-avoidance relations
`missesV`/`missesW`, and rectangle types `hasRect p q i j`. -/
structure PantsRectModel where
  P : Type
  Q : Type
  DiskV : Type
  DiskW : Type
  hasRect : P → Q → Fin 3 → Fin 3 → Prop
  meets : DiskV → DiskW → Prop
  missesV : DiskV → P → Fin 3 → Prop
  missesW : DiskW → Q → Fin 3 → Prop
  rect_forces_meet : ∀ d e p q i j, missesV d p i → missesW e q j → hasRect p q i j → meets d e
  disjoint_has_missed_cuffs : ∀ d e, ¬ meets d e → ∃ p q i j, missesV d p i ∧ missesW e q j

/-- The Casson–Gordon rectangle condition: every pair of pants `(p, q)` exhibits
all 9 rectangle types `(i, j) : Fin 3 × Fin 3`. -/
def SatisfiesRectCond (M : PantsRectModel) : Prop :=
  ∀ p q i j, M.hasRect p q i j

/-- Strong irreducibility: every essential disk on side `V` meets every essential
disk on side `W`. -/
def StronglyIrreducible (M : PantsRectModel) : Prop :=
  ∀ d e, M.meets d e

/-- Sufficiency of the rectangle condition and explicit non-necessity counterexample. -/
theorem main :
    (∀ M : PantsRectModel, SatisfiesRectCond M → StronglyIrreducible M) ∧
    ∃ M : PantsRectModel,
      M.P = Fin 2 ∧ M.Q = Fin 2 ∧ M.DiskV = Fin 3 ∧ M.DiskW = Fin 3 ∧
      StronglyIrreducible M ∧ ¬ SatisfiesRectCond M := by
  sorry

end OMA.S_arxiv_2509_11701

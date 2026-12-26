import OMAReductions.R_opg_what_is_the_largest_graph_of_positive_curvature_R2_H3_R2_H1_R1

/-! Reduction of step `opg-what-is-the-largest-graph-of-positive-curvature.R2.H3.R2.H1.R1.H1`
(the conjunctive first hypothesis of the Proposition 3.4 reduction of L. Ghidelli,
arXiv:1708.08502v2) into its three independent conjuncts, each a theorem of a different section of
the paper.  All three repeat the preamble of the target -- a PCC embedding `G` with rotation
system `r`, the Euler equation, every face of size at least 3, every vertex of positive curvature
-- and `H2`, `H3` also quantify over the pairing `phi` exactly as the target does, so each is
strictly one conjunct of it; `main` is the three projections.

* `H1` = **Theorem 13.1** (paper section 13, lines 2300-2582): no face of a PCC graph has more than
  41 sides.  This is the statement the merged grandparent reduction
  `reductions/opg-...R2.H3.R2.lean` carries as its own `def H2`, transcribed verbatim.
* `H2` = the charge bound for the **auxiliary face symbol** (paper section 15, lines 2583-2604,
  = Proposition 3.4 (ix)).  With `Z` the set of vertices of face vector `(5,6,7)` or `(3,3,5,7)`
  the pairing puts `phi(v, inr true) = 1` exactly on `Z`; there `K(v) = 2/210` and the charge is
  `-2/(210*209)` each, so Lemma 15.1 (`card Z <= 210`, from `(2/210)*card Z <= sum of K over Z <=
  sum of K over V = 2`, the Gauss-Bonnet identity that the Euler equation in the preamble yields)
  gives total charge at least `-2/209`.
* `H3` = the charge bound for faces of **size 7** (paper section 7, lines 1282-1352, table 7.1;
  constants `c1 = -0.0057`, `c2 = 0.038`, `c3 = 0.012`, `c4 = 0.133`).  A 7-face has no special
  (non-incident) contributors, so the third antecedent is the plain zero clause and the fourth is
  table 7.1 row by row: the support statement (`4`, `8` or `9` must lie in the face vector), the
  two rows of the paper's set `A` transmitted exactly because their charge is negative, and lower
  bounds elsewhere.  The conclusion `0.0095` is the paper's bound for this class. -/

namespace OMA.R_opg_what_is_the_largest_graph_of_positive_curvature_R2_H3_R2_H1_R1_H1_R1
open OMA.S_opg_what_is_the_largest_graph_of_positive_curvature
open scoped Classical

variable {n : ℕ} {G : SimpleGraph (Fin n)}

/-- The size of a face is constant along its boundary cycle, so it descends to the quotient.
(The parent reduction proves the same fact privately; the two `Quot.lift` terms are definitionally
equal by proof irrelevance.) -/
private theorem faceSize_const (r : Equiv.Perm G.Dart) (d e : G.Dart)
    (h : (faceSuccessor r).SameCycle d e) : faceSize r d = faceSize r e := by
  unfold faceSize
  exact Nat.card_congr (Equiv.subtypeEquivRight (fun x =>
    ⟨fun hx => h.symm.trans hx, fun hx => h.trans hx⟩))

/-- Theorem 13.1 of the paper (section 13, lines 2300-2582): in a graph of positive combinatorial
curvature no face has more than 41 sides. -/
def H1 : Prop :=
  ∀ {n : ℕ} (G : SimpleGraph (Fin n)), IsPCC G →
  ∀ r : Equiv.Perm G.Dart, (∀ d e, r.SameCycle d e ↔ d.fst = e.fst) →
  n + Nat.card (Quot (faceSuccessor r).SameCycle) = Nat.card G.edgeSet + 2 →
  (∀ d, 3 ≤ faceSize r d) → (∀ v, 0 < curvature r v) →
  ∀ d : G.Dart, faceSize r d ≤ 41

/-- Section 15 of the paper (lines 2583-2604), the charge bound for the auxiliary face symbol
`Sum.inr true`, = Proposition 3.4 (ix).  Given that the pairing is the indicator of the set `Z` of
vertices whose face vector is `(5,6,7)` or `(3,3,5,7)`, and that `Z` is nonempty, the total charge
`sum over v of (K(v) - 2/209) * phi(v, inr true)` is at least `-2/209`.  Lemma 15.1 bounds
`card Z <= 210` by Gauss-Bonnet, which the Euler equation in the preamble supplies. -/
def H2 : Prop :=
  ∀ {n : ℕ} (G : SimpleGraph (Fin n)), IsPCC G →
  ∀ r : Equiv.Perm G.Dart, (∀ d e, r.SameCycle d e ↔ d.fst = e.fst) →
  n + Nat.card (Quot (faceSuccessor r).SameCycle) = Nat.card G.edgeSet + 2 →
  (∀ d, 3 ≤ faceSize r d) → (∀ v, 0 < curvature r v) →
  ∀ φ : Fin n → Quot (faceSuccessor r).SameCycle ⊕ Bool → ℚ,
  (∀ v (m : Multiset ℕ),
      Multiset.map (faceSize r) (Finset.univ.filter fun d : G.Dart => d.fst = v).val = m →
      (m = {5, 6, 7} ∨ m = {3, 3, 5, 7} → φ v (Sum.inr true) = 1) ∧
      (m ≠ {5, 6, 7} → m ≠ {3, 3, 5, 7} → φ v (Sum.inr true) = 0)) →
    (∑ᶠ v, φ v (Sum.inr true)) ≠ 0 →
    (-2 / 209 : ℚ) ≤ ∑ᶠ v, (curvature r v - 2 / 209) * φ v (Sum.inr true)

/-- Section 7 of the paper (lines 1282-1352, table 7.1), the charge bound for a face of size 7,
= Proposition 3.4 (ii).  The antecedents are: the face has size 7; the pairing is not identically
zero on it; only vertices incident to the face contribute (a 7-face has no special contributors);
and table 7.1, row by row -- the support statement that one of `4`, `8`, `9` must be a face size at
the vertex, the exact values `1` on the two rows of the paper's set `A` (the only rows of negative
charge), and lower bounds `1/4` resp. `1/2` on the rest. -/
def H3 : Prop :=
  ∀ {n : ℕ} (G : SimpleGraph (Fin n)), IsPCC G →
  ∀ r : Equiv.Perm G.Dart, (∀ d e, r.SameCycle d e ↔ d.fst = e.fst) →
  n + Nat.card (Quot (faceSuccessor r).SameCycle) = Nat.card G.edgeSet + 2 →
  (∀ d, 3 ≤ faceSize r d) → (∀ v, 0 < curvature r v) →
  ∀ (φ : Fin n → Quot (faceSuccessor r).SameCycle ⊕ Bool → ℚ)
    (σ : Quot (faceSuccessor r).SameCycle),
    Quot.lift (faceSize r) (faceSize_const r) σ = 7 →
    (∑ᶠ v, φ v (Sum.inl σ)) ≠ 0 →
    (∀ v, (¬ ∃ d : G.Dart, d.fst = v ∧ Quot.mk (faceSuccessor r).SameCycle d = σ) →
      φ v (Sum.inl σ) = 0) →
    (∀ v (m : Multiset ℕ),
      Multiset.map (faceSize r) (Finset.univ.filter fun d : G.Dart => d.fst = v).val = m →
      (∃ d : G.Dart, d.fst = v ∧ Quot.mk (faceSuccessor r).SameCycle d = σ) →
      (4 ∉ m → 8 ∉ m → 9 ∉ m → φ v (Sum.inl σ) = 0) ∧
      (m = {4, 7, 8} ∨ m = {4, 7, 9} → φ v (Sum.inl σ) = 1) ∧
      (m = {3, 3, 4, 7} → 1 / 4 ≤ φ v (Sum.inl σ)) ∧
      (m = {3, 4, 7} ∨ m = {4, 4, 7} ∨ m = {4, 5, 7} ∨ m = {4, 6, 7} ∨ m = {4, 7, 7} ∨
        m = {3, 7, 8} ∨ m = {3, 7, 9} → 1 / 2 ≤ φ v (Sum.inl σ))) →
    (0.0095 : ℚ) ≤ ∑ᶠ v, (curvature r v - 2 / 209) * φ v (Sum.inl σ)

theorem main : H1 → H2 → H3 →
    OMA.R_opg_what_is_the_largest_graph_of_positive_curvature_R2_H3_R2_H1_R1.H1 := by
  intro h1 h2 h3 n G hG r hrot heuler hf hpos
  exact ⟨h1 G hG r hrot heuler hf hpos,
    fun φ => ⟨h2 G hG r hrot heuler hf hpos φ, h3 G hG r hrot heuler hf hpos φ⟩⟩

end OMA.R_opg_what_is_the_largest_graph_of_positive_curvature_R2_H3_R2_H1_R1_H1_R1

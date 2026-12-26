import OMAReductions.R_opg_what_is_the_largest_graph_of_positive_curvature_R2_H3_R2_H1_R1

/-! Reduction of step `opg-what-is-the-largest-graph-of-positive-curvature.R2.H3.R2.H1.R1.H3`
(the third hypothesis of the Proposition 3.4 reduction of L. Ghidelli, arXiv:1708.08502v2) into its
two independent conjuncts, which are the theorems of two different sections of the paper.  The
target bundles them only because a reduction may carry at most four hypotheses: they share the
preamble -- a PCC embedding `G` with rotation system `r`, the Euler equation, every face of size at
least 3, every vertex of positive curvature -- and the pairing binder `phi`, and nothing else.
Both hypotheses repeat that preamble and quantify over `phi` exactly as the target does, so each is
strictly one conjunct of it; `main` is the two projections.

* `H1` = the charge bound for faces of **size 19** (paper section 11, lines 1967-2007,
  = Proposition 3.4 (vi)).  A 19-face has no special (non-incident) contributors, so the fourth
  antecedent is the plain zero clause; the third is the paper's pairing for this class, row by row:
  the support statement (`4` or `5` must be a face size at the vertex, since rules `R(3,4,19)`,
  `R(3,5,19)`, `R(4,4,19)` and `R(4,5,19)` are the only ones that fire on a 19-face) and the exact
  values `1/2`, `1/2`, `1` and `1/4` of those four rules.  The conclusion `0.0065` is the paper's
  bound for this class.
* `H2` = the charge bound for faces of **size 40 or 41** (paper section 12, lines 2008-2258,
  = Proposition 3.4 (vii)).  Here special vertices do contribute, so the third antecedent is the
  non-incident interface used for the large classes: a vertex not on the face either gets `0` or
  carries at least `c0 = 0.023` of charge (the minimum over the section's special rows).  The fourth
  is the incident table: the support statement `3 in f(v)`, the exact value `1` on `(3,7,N)` (the
  one row whose charge is negative) and lower bounds `1` resp. `1/2` on the remaining rows.  The
  conclusion `0.011` is the paper's bound for this class. -/

namespace OMA.R_opg_what_is_the_largest_graph_of_positive_curvature_R2_H3_R2_H1_R1_H3_R1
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

/-- Section 11 of the paper (lines 1967-2007), the charge bound for a face of size 19,
= Proposition 3.4 (vi).  The antecedents are: the face has size 19; the pairing is not identically
zero on it; the pairing is given by the four rules that fire on a 19-face, with the exact values the
paper assigns them, and vanishes at a vertex having neither a `4` nor a `5` among its face sizes;
and only vertices incident to the face contribute. -/
def H1 : Prop :=
  ∀ {n : ℕ} (G : SimpleGraph (Fin n)), IsPCC G →
  ∀ r : Equiv.Perm G.Dart, (∀ d e, r.SameCycle d e ↔ d.fst = e.fst) →
  n + Nat.card (Quot (faceSuccessor r).SameCycle) = Nat.card G.edgeSet + 2 →
  (∀ d, 3 ≤ faceSize r d) → (∀ v, 0 < curvature r v) →
  ∀ (φ : Fin n → Quot (faceSuccessor r).SameCycle ⊕ Bool → ℚ)
    (σ : Quot (faceSuccessor r).SameCycle),
    Quot.lift (faceSize r) (faceSize_const r) σ = 19 →
    (∑ᶠ v, φ v (Sum.inl σ)) ≠ 0 →
    (∀ v (m : Multiset ℕ),
      Multiset.map (faceSize r) (Finset.univ.filter fun d : G.Dart => d.fst = v).val = m →
      (∃ d : G.Dart, d.fst = v ∧ Quot.mk (faceSuccessor r).SameCycle d = σ) →
      (m = {3, 4, 19} → φ v (Sum.inl σ) = 1 / 2) ∧
      (m = {3, 5, 19} → φ v (Sum.inl σ) = 1 / 2) ∧
      (m = {4, 4, 19} → φ v (Sum.inl σ) = 1) ∧
      (m = {4, 5, 19} → φ v (Sum.inl σ) = 1 / 4) ∧
      (4 ∉ m → 5 ∉ m → φ v (Sum.inl σ) = 0)) →
    (∀ v, (¬ ∃ d : G.Dart, d.fst = v ∧ Quot.mk (faceSuccessor r).SameCycle d = σ) →
      φ v (Sum.inl σ) = 0) →
    (0.0065 : ℚ) ≤ ∑ᶠ v, (curvature r v - 2 / 209) * φ v (Sum.inl σ)

/-- Section 12 of the paper (lines 2008-2258), the charge bound for a face of size 40 or 41,
= Proposition 3.4 (vii).  The antecedents are: the face has size `N` with `N = 40` or `N = 41`; the
pairing is not identically zero on it; every vertex not incident to the face either receives nothing
or carries at least `0.023` of charge (the section's constant for a special vertex); and the table of
incident rows -- the support statement that `3` must be a face size at the vertex, the exact value
`1` on `(3,7,N)`, and lower bounds elsewhere. -/
def H2 : Prop :=
  ∀ {n : ℕ} (G : SimpleGraph (Fin n)), IsPCC G →
  ∀ r : Equiv.Perm G.Dart, (∀ d e, r.SameCycle d e ↔ d.fst = e.fst) →
  n + Nat.card (Quot (faceSuccessor r).SameCycle) = Nat.card G.edgeSet + 2 →
  (∀ d, 3 ≤ faceSize r d) → (∀ v, 0 < curvature r v) →
  ∀ (φ : Fin n → Quot (faceSuccessor r).SameCycle ⊕ Bool → ℚ)
    (σ : Quot (faceSuccessor r).SameCycle) (N : ℕ), (N = 40 ∨ N = 41) →
    Quot.lift (faceSize r) (faceSize_const r) σ = N →
    (∑ᶠ v, φ v (Sum.inl σ)) ≠ 0 →
    (∀ v, (¬ ∃ d : G.Dart, d.fst = v ∧ Quot.mk (faceSuccessor r).SameCycle d = σ) →
      φ v (Sum.inl σ) = 0 ∨ (0.023 : ℚ) ≤ (curvature r v - 2 / 209) * φ v (Sum.inl σ)) →
    (∀ v (m : Multiset ℕ),
      Multiset.map (faceSize r) (Finset.univ.filter fun d : G.Dart => d.fst = v).val = m →
      (∃ d : G.Dart, d.fst = v ∧ Quot.mk (faceSuccessor r).SameCycle d = σ) →
      (3 ∉ m → φ v (Sum.inl σ) = 0) ∧
      (m = {3, 3, N} ∨ m = {3, 5, N} ∨ m = {3, 6, N} ∨ m = {3, 3, 3, N} →
        1 ≤ φ v (Sum.inl σ)) ∧
      (m = {3, 4, N} → 1 / 2 ≤ φ v (Sum.inl σ)) ∧
      (m = {3, 7, N} → φ v (Sum.inl σ) = 1)) →
    (0.011 : ℚ) ≤ ∑ᶠ v, (curvature r v - 2 / 209) * φ v (Sum.inl σ)

theorem main : H1 → H2 →
    OMA.R_opg_what_is_the_largest_graph_of_positive_curvature_R2_H3_R2_H1_R1.H3 := by
  intro h1 h2 n G hG r hrot heuler hf hpos φ
  exact ⟨h1 G hG r hrot heuler hf hpos φ, h2 G hG r hrot heuler hf hpos φ⟩

end OMA.R_opg_what_is_the_largest_graph_of_positive_curvature_R2_H3_R2_H1_R1_H3_R1

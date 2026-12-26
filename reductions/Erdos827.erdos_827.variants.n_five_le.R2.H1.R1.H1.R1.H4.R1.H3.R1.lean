import OMAReductions.R_Erdos827_erdos_827_variants_n_five_le_R2_H1_R1_H1_R1_H4_R1
import Mathlib

-- Reduction Erdos827.erdos_827.variants.n_five_le.R2.H1.R1.H1.R1.H4.R1.H3.R1 of step Erdos827.erdos_827.variants.n_five_le.R2.H1.R1.H1.R1.H4.R1.H3
-- Credit: @El-Mallakh
/-!
# Splitting the high-excess core H3 into saturation-existence and geometric closure

H3 asks, for every 37-point set X in general position satisfying the four budget
hypotheses, that EVERY point a of X turn the saturated-local-data clause into a
rainbow five-set. The clause is the hypothesis of the final implication, so it is
only usable at points that carry a dense radius, and its last part ranges over
saturated non-extendable equal-radius four-sets Q with at least 396 free outside
pairs. This reduction isolates the two mathematical contents of that structure:

H1 (saturation existence): under the same four budgets, some radius r carries a
four-set Q of X all four of whose triples have circumradius r, which no outside
point extends at radius r, and with at least 396 outside pairs free of Q at radius
r. (Non-extendability is expected to be automatic: a third radius-r triangle on an
edge of Q would force four concyclic points, contradicting general position.)

H2 (geometric closure): from such a local configuration alone - a saturated
non-extendable equal-radius four-set Q with at least 396 free outside pairs - a
rainbow five-set exists. The derived conditions of the clause (no three equal
outer radii, and the 249-filter bound following from double_type2_le_147) are part
of this step's proof obligation, not of its statement.

main: given H1, produce Q and r; then H2 closes. The clause, the point a and the
budget choreography are not needed once the saturation data exists.
-/

namespace OMA.R_Erdos827_erdos_827_variants_n_five_le_R2_H1_R1_H1_R1_H4_R1_H3_R1
open Finset EuclideanGeometry Erdos827
open scoped Classical

def H1 : Prop := ∀ (X : Finset ℝ²), X.card = 37 → InGeneralPosition (X : Set ℝ²) →
  let EX := ∑ a ∈ X, ∑ T ∈ (X.powersetCard 3).filter (a ∈ ·),
    (((X.powersetCard 3).filter (fun U => a ∈ U ∧
      ∃ r, OnCircleOfRadius T r ∧ OnCircleOfRadius U r)).card - 12)
  let Def' := ∑ B ∈ X.powersetCard 2, (34 - ((((X.powersetCard 3).filter (B ⊆ ·)) ×ˢ
    ((X.powersetCard 3).filter (B ⊆ ·))).filter (fun x => x.2 ≠ x.1 ∧
      ∃ r, OnCircleOfRadius x.1 r ∧ OnCircleOfRadius x.2 r)).card)
  43252 + 19 * Def' ≤ EX →
  (∀ S ⊆ X, (∃ (M : ℝ²) (A B C : ℝ), A^2+B^2 ≠ 0 ∧
        ∀ x ∈ S, A*((4*x 0-M 0)^2-(4*x 1-M 1)^2)+B*(2*(4*x 0-M 0)*(4*x 1-M 1)) = C) → S.card ≤ 24) →
  23310 + 21 * Def' ≤ EX →
  38 * (X.filter (fun x => x ∉ convexHull ℝ ((X.erase x : Finset ℝ²) : Set ℝ²))).card ≤ 222 + Def' →
  ∃ (r : ℝ) (Q : Finset ℝ²), Q ⊆ X ∧ Q.card = 4 ∧
    (∀ T ∈ Q.powersetCard 3, OnCircleOfRadius T r)
 ∧
    (∀ B ∈ Q.powersetCard 2, ∀ z ∈ X \ Q, ¬OnCircleOfRadius (insert z B) r)
 ∧
    396 ≤ (((X \ Q).powersetCard 2).filter (fun P => ∀ b ∈ Q, ¬OnCircleOfRadius (insert b P) r)).card

def H2 : Prop := ∀ (X : Finset ℝ²), X.card = 37 → InGeneralPosition (X : Set ℝ²) →
  let EX := ∑ a ∈ X, ∑ T ∈ (X.powersetCard 3).filter (a ∈ ·),
    (((X.powersetCard 3).filter (fun U => a ∈ U ∧
      ∃ r, OnCircleOfRadius T r ∧ OnCircleOfRadius U r)).card - 12)
  let Def' := ∑ B ∈ X.powersetCard 2, (34 - ((((X.powersetCard 3).filter (B ⊆ ·)) ×ˢ
    ((X.powersetCard 3).filter (B ⊆ ·))).filter (fun x => x.2 ≠ x.1 ∧
      ∃ r, OnCircleOfRadius x.1 r ∧ OnCircleOfRadius x.2 r)).card)
  43252 + 19 * Def' ≤ EX →
  (∀ S ⊆ X, (∃ (M : ℝ²) (A B C : ℝ), A^2+B^2 ≠ 0 ∧
        ∀ x ∈ S, A*((4*x 0-M 0)^2-(4*x 1-M 1)^2)+B*(2*(4*x 0-M 0)*(4*x 1-M 1)) = C) → S.card ≤ 24) →
  23310 + 21 * Def' ≤ EX →
  38 * (X.filter (fun x => x ∉ convexHull ℝ ((X.erase x : Finset ℝ²) : Set ℝ²))).card ≤ 222 + Def' →
  ∀ (r : ℝ), ∀ Q ⊆ X, Q.card = 4 →
    (∀ T ∈ Q.powersetCard 3, OnCircleOfRadius T r) →
    (∀ B ∈ Q.powersetCard 2, ∀ z ∈ X \ Q, ¬OnCircleOfRadius (insert z B) r) →
    396 ≤ (((X \ Q).powersetCard 2).filter (fun P => ∀ b ∈ Q, ¬OnCircleOfRadius (insert b P) r)).card →
    ∃ Y ⊆ X, Y.card = 5 ∧ HasDistinctCircumradii Y

theorem main : H1 → H2 → OMA.R_Erdos827_erdos_827_variants_n_five_le_R2_H1_R1_H1_R1_H4_R1.H3 := by
  intro hsat hclo X size gp EX D h1 hcap hd hull _a _ha
  obtain ⟨r, Q, hQX, hQ4, hQr, hnsat, hG⟩ := hsat X size gp h1 hcap hd hull
  have hY : ∃ Y ⊆ X, Y.card = 5 ∧ HasDistinctCircumradii Y :=
    hclo X size gp h1 hcap hd hull r Q hQX hQ4 hQr hnsat hG
  intros
  exact hY

end OMA.R_Erdos827_erdos_827_variants_n_five_le_R2_H1_R1_H1_R1_H4_R1_H3_R1

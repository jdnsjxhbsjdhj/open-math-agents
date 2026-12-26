import OMAReductions.R_Erdos827_erdos_827_variants_n_five_le_R3

-- Reduction Erdos827.erdos_827.variants.n_five_le.R3.H2.R1 of step Erdos827.erdos_827.variants.n_five_le.R3.H2
-- Credit: @PetrouilFan

/-!
# Erdős 827: the shared-edge count, split into double counting and the sharp 4-set bound

`R3.H2` is the bound `#bad 5-sets ≤ 21978` for a 37-point set in general position, where a 5-set is
bad when two of its triples with equal circumradius share exactly an edge. The final count
`21978 = 33 * 666` factors into:

* `H1` (double counting, provable): every bad 5-set contains a bad 4-set (the union of the two
  triples), and every bad 4-set of a 37-point set lies in exactly `37 - 4 = 33` five-subsets;
* `H2` (the sharp geometric core): a 37-point general-position set has at most `C(37,2) = 666`
  bad 4-sets. For one shared edge `{a,b}` and one radius `r` there is at most one witness pair:
  the two circumcircles through `a,b` are mirror images and each holds at most one further point
  (no four concyclic). This gives `≤ 17` pairs per edge and hence `≤ 11322` bad 4-sets; the
  sharp `666 = C(37,2)` is the remaining gap and needs a genuine argument.

`main` is the arithmetic assembly.
-/

namespace OMA.R_Erdos827_erdos_827_variants_n_five_le_R3_H2_R1

open Finset EuclideanGeometry
open scoped Classical

/-- Shared-edge double counting. -/
def H1 : Prop :=
  ∀ X : Finset ℝ², X.card = 37 → InGeneralPosition (X : Set ℝ²) →
    ((X.powersetCard 5).filter (fun Y =>
      ∃ T ∈ Y.powersetCard 3, ∃ T' ∈ Y.powersetCard 3,
        T ≠ T' ∧ (T ∩ T').card = 2 ∧ ∃ r : ℝ,
          Erdos827.OnCircleOfRadius T r ∧ Erdos827.OnCircleOfRadius T' r)).card ≤
    33 * ((X.powersetCard 4).filter (fun Q =>
      ∃ T ∈ Q.powersetCard 3, ∃ T' ∈ Q.powersetCard 3,
        T ≠ T' ∧ (T ∩ T').card = 2 ∧ ∃ r : ℝ,
          Erdos827.OnCircleOfRadius T r ∧ Erdos827.OnCircleOfRadius T' r)).card

/-- The sharp 4-set bound. -/
def H2 : Prop :=
  ∀ X : Finset ℝ², X.card = 37 → InGeneralPosition (X : Set ℝ²) →
    ((X.powersetCard 4).filter (fun Q =>
      ∃ T ∈ Q.powersetCard 3, ∃ T' ∈ Q.powersetCard 3,
        T ≠ T' ∧ (T ∩ T').card = 2 ∧ ∃ r : ℝ,
          Erdos827.OnCircleOfRadius T r ∧ Erdos827.OnCircleOfRadius T' r)).card ≤ 666

theorem main : H1 → H2 → OMA.R_Erdos827_erdos_827_variants_n_five_le_R3.H2 := by
  intro h1 h2 X hX hGP
  have hA := h1 X hX hGP
  have hB := h2 X hX hGP
  exact le_trans hA (by
    have : 33 * ((X.powersetCard 4).filter (fun Q =>
        ∃ T ∈ Q.powersetCard 3, ∃ T' ∈ Q.powersetCard 3,
          T ≠ T' ∧ (T ∩ T').card = 2 ∧ ∃ r : ℝ,
            Erdos827.OnCircleOfRadius T r ∧ Erdos827.OnCircleOfRadius T' r)).card ≤ 33 * 666 :=
      Nat.mul_le_mul_left 33 hB
    exact le_trans this (by norm_num))

end OMA.R_Erdos827_erdos_827_variants_n_five_le_R3_H2_R1

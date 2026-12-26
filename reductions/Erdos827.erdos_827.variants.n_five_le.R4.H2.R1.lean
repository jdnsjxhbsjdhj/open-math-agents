import OMAReductions.R_Erdos827_erdos_827_variants_n_five_le_R4
import Mathlib

-- Reduction Erdos827.erdos_827.variants.n_five_le.R4.H2.R1 of step Erdos827.erdos_827.variants.n_five_le.R4.H2
-- Credit: @cubeysoft

namespace OMA.R_Erdos827_erdos_827_variants_n_five_le_R4_H2_R1

open Erdos827 EuclideanGeometry Finset
open scoped Classical

/- The anchor and direction conditions come from @oskarfreye's R4.
H1 isolates its density argument. H2 asks for the geometric extension
given at least 60 triangles of rainbow four-sets through the base.
Each triangle contributes six ordered triples to the sum below. -/
private theorem many {S : Finset ℝ²} (G : SimpleGraph S) [DecidableRel G.Adj]
    (size : Fintype.card S = 18) (dense : 180 ≤ ∑ x, G.degree x) :
    360 ≤ ∑ x, ∑ y ∈ G.neighborFinset x, (G.neighborFinset x ∩ G.neighborFinset y).card := by
  classical
  have swap : (∑ x, ∑ y ∈ G.neighborFinset x, G.degree y) =
      ∑ x, G.degree x * G.degree x := by
    have eq (x : S) : G.neighborFinset x = univ.filter (G.Adj x) := by
      ext y
      simp
    simp_rw [eq, sum_filter]
    rw [sum_comm]
    refine sum_congr rfl fun y _ => ?_
    have e : univ.filter (fun x => G.Adj x y) = G.neighborFinset y := by
      ext x
      simp [G.adj_comm]
    rw [← sum_filter, e, sum_const, G.card_neighborFinset_eq_degree, smul_eq_mul]
  have row (x y : S) : G.degree x + G.degree y ≤
      18 + (G.neighborFinset x ∩ G.neighborFinset y).card := by
    have h := card_union_add_card_inter (G.neighborFinset x) (G.neighborFinset y)
    have u := card_le_univ (G.neighborFinset x ∪ G.neighborFinset y)
    rw [G.card_neighborFinset_eq_degree, G.card_neighborFinset_eq_degree] at h
    omega
  have total := sum_le_sum (s := univ) fun x _ =>
    sum_le_sum (s := G.neighborFinset x) fun y _ => row x y
  simp only [sum_add_distrib, sum_const, G.card_neighborFinset_eq_degree, smul_eq_mul] at total
  rw [swap, ← sum_mul] at total
  have sq := sum_le_sum (s := univ) fun x _ =>
    show 20 * G.degree x ≤ G.degree x * G.degree x + 100 by
      nlinarith [sq_nonneg ((G.degree x : ℤ) - 10)]
  rw [← mul_sum, sum_add_distrib, sum_const, card_univ, size, smul_eq_mul] at sq
  omega


def H1 : Prop := ∀ (X : Finset ℝ²) (a b : ℝ²) (S : Finset ℝ²),
  let side := fun z : ℝ² => (b 0-a 0)*(z 1-a 1) - (b 1-a 1)*(z 0-a 0)
  let dir := fun z : ℝ² =>
    let u := (z 0-a 0)*(z 0-b 0) - (z 1-a 1)*(z 1-b 1)
    let v := (z 0-a 0)*(z 1-b 1) + (z 1-a 1)*(z 0-b 0)
    if u = 0 then (none : Option ℝ) else some (v/u)
  X.card = 37 → InGeneralPosition (X : Set ℝ²) → a ∈ X → b ∈ X → a ≠ b →
  (∀ x ∈ X, ∀ y ∈ X, x ≠ y → dist a b ≤ dist x y) →
  S ⊆ X → (∀ x ∈ S, a ≠ x ∧ b ≠ x) → S.card = 18 →
  ((∀ x ∈ S, 0 < side x) ∨ (∀ x ∈ S, side x < 0)) →
  (∀ x ∈ S, ∀ y ∈ S, x ≠ y → ∀ r,
    OnCircleOfRadius {a,b,x} r → ¬ OnCircleOfRadius {a,b,y} r) →
  (∀ q, (S.filter (fun x => dir x = q)).card ≤ 4) →
  ∃ G : SimpleGraph S, ∃ _ : DecidableRel G.Adj, 180 ≤ (∑ x : S, G.degree x) ∧
    ∀ x y : S, G.Adj x y → HasDistinctCircumradii {a,b,x.val,y.val}

def H2 : Prop := ∀ (X : Finset ℝ²) (a b : ℝ²) (S T : Finset ℝ²),
  let side := fun z : ℝ² => (b 0-a 0)*(z 1-a 1) - (b 1-a 1)*(z 0-a 0)
  let dir := fun z : ℝ² =>
    let u := (z 0-a 0)*(z 0-b 0) - (z 1-a 1)*(z 1-b 1)
    let v := (z 0-a 0)*(z 1-b 1) + (z 1-a 1)*(z 0-b 0)
    if u = 0 then (none : Option ℝ) else some (v/u)
  X.card = 37 → InGeneralPosition (X : Set ℝ²) → a ∈ X → b ∈ X → a ≠ b →
  (∀ x ∈ X, ∀ y ∈ X, x ≠ y → dist a b ≤ dist x y) →
  S ⊆ X → (∀ x ∈ S, a ≠ x ∧ b ≠ x) → S.card = 18 →
  ((∀ x ∈ S, 0 < side x) ∨ (∀ x ∈ S, side x < 0)) →
  (∀ x ∈ S, ∀ y ∈ S, x ≠ y → ∀ r,
    OnCircleOfRadius {a,b,x} r → ¬ OnCircleOfRadius {a,b,y} r) →
  T ⊆ S → T.card = 5 →
  (∀ q, (S.filter (fun x => dir x = q)).card ≤ 4) →
  Set.InjOn dir (T : Set ℝ²) →
  (∀ x ∈ T, ∀ y ∈ T, x ≠ y → ¬ ∃ r : ℝ, OnCircleOfRadius {x,y,a} r ∧ OnCircleOfRadius {x,y,b} r) →
  ∀ G : SimpleGraph S, ∀ _ : DecidableRel G.Adj,
  (∀ x y : S, G.Adj x y → HasDistinctCircumradii {a,b,x.val,y.val}) →
  360 ≤ (∑ x, ∑ y ∈ G.neighborFinset x, (G.neighborFinset x ∩ G.neighborFinset y).card) →
  ∃ Y ⊆ X, Y.card = 5 ∧ HasDistinctCircumradii Y

theorem main : H1 → H2 → OMA.R_Erdos827_erdos_827_variants_n_five_le_R4.H2 := by
  intro density extend
  intro X a b S T side dir size gp ha hb ne closest sub avoid card same base ts tc light inj diff _
  obtain ⟨G, dec, dense, good⟩ := density X a b S size gp ha hb ne closest sub avoid card same base light
  exact extend X a b S T size gp ha hb ne closest sub avoid card same base ts tc light inj diff
    G dec good (@many S G dec (by simpa using card) dense)

end OMA.R_Erdos827_erdos_827_variants_n_five_le_R4_H2_R1

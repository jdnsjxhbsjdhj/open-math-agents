import OMAReductions.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

/-! Bound the weight of an independent reserve set by its neighbors on either side. -/
open Set
open scoped BigOperators

theorem OMA.solution : OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H1 := by
  classical
  intro V _ G u A B
  dsimp only
  intro hex b S hS hI
  let d := fun x => (G.neighborSet x).ncard
  let m := fun (b : Bool) (P : Set V) =>
    ∑ x ∈ P.toFinite.toFinset, if b then (1 + ∑ y, d y) + d x else 1
  let X := fun P : Set V => {x ∈ P | ∃ y ∈ S, G.Adj y x}
  let X' := fun (P : Set V) (j : V) => {x ∈ P | u = j ∧ ∃ y ∈ S, G.Adj y x}
  change m b S ≤ m b (X A) ∧ m b S ≤ m b (X B)
  have h := hex b S ∅ ∅ (fun _ => u) hS (empty_subset _) hI (by simp)
    (by simp) (empty_subset _) (by simp)
  have hempty : m b ∅ = 0 := by simp [m]
  have hzero (P : Set V) (j : V) :
      m b {x ∈ P | u = j ∧ ∃ y ∈ (∅ : Set V), G.Adj y x} = 0 := by
    simpa using hempty
  simp only [sdiff_empty] at h
  change m b S + m b ∅ ≤ m b ∅ + ∑ j, min
    (m b (X' A j) + m b {x ∈ B | u = j ∧ ∃ y ∈ (∅ : Set V), G.Adj y x})
    (m b (X' B j) + m b {x ∈ A | u = j ∧ ∃ y ∈ (∅ : Set V), G.Adj y x}) at h
  simp only [hempty, hzero, add_zero, zero_add] at h
  have hf (j : V) :
      min (m b (X' A j)) (m b (X' B j)) =
        if u = j then min (m b (X A)) (m b (X B)) else 0 := by
    by_cases hj : u = j
    · simp only [X', X, hj, true_and, if_true]
    · simp [X', hj, hempty]
  simp only [hf, Finset.sum_ite_eq, Finset.mem_univ, if_true] at h
  exact ⟨h.trans (min_le_left _ _), h.trans (min_le_right _ _)⟩

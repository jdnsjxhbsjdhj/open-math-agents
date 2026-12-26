import OMAReductions.R_Erdos64_erdos_64_R1_H1_R3_H2_R1

open Finset SimpleGraph

theorem OMA.solution : OMA.R_Erdos64_erdos_64_R1_H1_R3_H2_R1.H2 := by
  classical
  intro n K inst cubic
  let cost (c : Fin n → Bool) (x y : Fin n) : ℕ :=
    if K.Adj x y then (if c x = c y then 1 else 0) else 0
  let row (c : Fin n → Bool) (x : Fin n) := ∑ y, cost c x y
  let total (c : Fin n → Bool) := ∑ x, row c x
  obtain ⟨c, _, minimal⟩ := exists_min_image univ total ⟨fun _ => false, mem_univ _⟩
  refine ⟨c, ?_⟩
  intro u v w hv hw cv cw
  by_contra ne
  let d := Function.update c u (!c u)
  let S := univ.erase u
  let rest (a : Fin n → Bool) := ∑ x ∈ S, ∑ y ∈ S, cost a x y
  -- Separate the two orientations of every edge incident to u.
  have splitCost (a : Fin n → Bool) : total a = rest a + row a u + row a u := by
    have splitRow (x : Fin n) : row a x = (∑ y ∈ S, cost a x y) + cost a x u :=
      (sum_erase_add _ _ (mem_univ u)).symm
    have col : (∑ x ∈ S, cost a x u) = row a u := by
      rw [splitRow u, show cost a u u = 0 by simp [cost], add_zero]
      apply sum_congr rfl
      intro x _
      simp only [cost, adj_comm, eq_comm]
    unfold total
    rw [← sum_erase_add _ _ (mem_univ u)]
    change (∑ x ∈ S, row a x) + row a u = _
    congr 1
    conv_lhs => arg 2; ext x; rw [splitRow]
    rw [sum_add_distrib, col]
  have unchanged : rest d = rest c := by
    apply sum_congr rfl
    intro x hx
    apply sum_congr rfl
    intro y hy
    simp [cost, d, (mem_erase.mp hx).1, (mem_erase.mp hy).1]
  have low : 2 ≤ row c u := by
    have sub : ({v,w} : Finset (Fin n)) ⊆ univ := subset_univ _
    calc
      2 = ∑ x ∈ ({v,w} : Finset (Fin n)), cost c u x := by
        simp [ne, cost, hv, hw, ← cv, ← cw]
      _ ≤ row c u := sum_le_sum_of_subset sub
  have flip : row c u + row d u = 3 := by
    unfold row
    rw [← sum_add_distrib, ← cubic u, ← card_neighborFinset_eq_degree]
    rw [neighborFinset_eq_filter, card_filter]
    apply sum_congr rfl
    intro x _
    by_cases h : K.Adj u x
    · simp [cost, h, d, h.ne.symm]
      <;> cases c u <;> cases c x <;> decide
    · simp [cost, h]
  have bound := minimal d (mem_univ _)
  rw [splitCost, splitCost, unchanged] at bound
  omega

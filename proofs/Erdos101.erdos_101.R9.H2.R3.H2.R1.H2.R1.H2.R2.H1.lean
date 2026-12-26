import OMAReductions.R_Erdos101_erdos_101_R9_H2_R3_H2_R1_H2_R1_H2_R2

open Finset

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R9_H2_R3_H2_R1_H2_R1_H2_R2.H1 := by
  classical
  intro S L D t
  dsimp only
  intro _ f s h
  let P := S.filter fun q => q.1 ∈ D
  let r := fun (q l : ℝ × ℝ) => q.2 = l.1 * q.1 + l.2
  have p : P.card = D.card * 3 :=
    (sum_card_fiberwise_eq_card_filter S D Prod.fst).symm.trans (sum_const_nat f)
  have a : ∀ q ∈ P, t ≤ ((L.bipartiteAbove r q).card : ℝ) := by
    intro q hq
    exact (h q (mem_filter.mp hq).1 (mem_filter.mp hq).2).le
  have b : ∀ l ∈ L, ((P.bipartiteBelow r l).card : ℝ) ≤ 1 := by
    intro l hl
    simp [P, bipartiteBelow, filter_filter, r, s l hl]
  simpa [nsmul_eq_mul, p, mul_comm] using card_nsmul_le_card_nsmul r a b

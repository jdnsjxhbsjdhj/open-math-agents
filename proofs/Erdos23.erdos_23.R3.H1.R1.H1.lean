import OMAReductions.R_Erdos23_erdos_23_R3_H1_R1

open SimpleGraph Finset OMA.R_Erdos23_erdos_23_R3
open scoped Classical

theorem OMA.solution : OMA.R_Erdos23_erdos_23_R3_H1_R1.H1 := by
  intro V inst G hg
  let a (u v : V) : ℕ := if G.Adj u v then 1 else 0
  have deg (u : V) : ∑ v, a u v = G.degree u := by
    simp [a, ← G.card_neighborFinset_eq_degree, G.neighborFinset_eq_filter, sum_boole]
  have count : (∑ x, ∑ u, ∑ v, a u x * a u v) = ∑ u, G.degree u ^ 2 := by
    rw [sum_comm]
    simp only [← mul_sum, ← sum_mul, deg, sq]
  have rev : (∑ x, ∑ u, ∑ v, a v x * a v u) = ∑ u, G.degree u ^ 2 := by
    rw [← count]
    exact sum_congr rfl fun x _ => sum_comm
  have total : (∑ x : V, ∑ u, ∑ v, a u v) =
      Fintype.card V * (2 * G.edgeFinset.card) := by
    simp only [a, edge_sum, sum_const, card_univ, smul_eq_mul]
  rw [two_mul, ← total]
  conv_lhs =>
    arg 2
    arg 1
    rw [← count]
  conv_lhs =>
    arg 2
    arg 2
    rw [← rev]
  simp only [← sum_add_distrib]
  refine sum_congr rfl fun x _ => sum_congr rfl fun u _ => sum_congr rfl fun v _ => ?_
  have nt (hu : G.Adj x u) (hv : G.Adj x v) (he : G.Adj u v) : False :=
    hg {x, u, v} (is3Clique_triple_iff.mpr ⟨hu, hv, he⟩)
  by_cases he : G.Adj u v
  · by_cases hu : G.Adj x u
    · have hv : ¬ G.Adj x v := fun h => nt hu h he
      simp [a, he, he.symm, hu, hv, hu.symm, mt Adj.symm hv]
    · by_cases hv : G.Adj x v
      · simp [a, he, he.symm, hu, hv, mt Adj.symm hu, hv.symm]
      · simp [a, he, he.symm, hu, hv, mt Adj.symm hu, mt Adj.symm hv]
  · simp [a, he, mt Adj.symm he]

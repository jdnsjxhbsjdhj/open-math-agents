import OMAReductions.R_Erdos766_erdos_766_variants_minExtremalNumber_strictMonoOn_R1_H2_R1

open Filter SimpleGraph

theorem OMA.solution :
    OMA.R_Erdos766_erdos_766_variants_minExtremalNumber_strictMonoOn_R1_H2_R1.H2 := by
  classical
  intro k G hG
  filter_upwards [eventually_ge_atTop 3] with n hn
  let a := n / 2
  let b := n - a
  have hab : a + b = n := by unfold b a; omega
  have free : G.Free (completeBipartiteGraph (Fin a) (Fin b)) := by
    rintro ⟨f⟩
    apply hG
    apply Colorable.of_hom f.toHom
    simpa using (CompleteBipartiteGraph.bicoloring (Fin a) (Fin b)).colorable
  have bound := card_edgeFinset_le_extremalNumber free
  rw [Fintype.card_sum, Fintype.card_fin, Fintype.card_fin, hab,
    ← Set.ncard_coe_finset, coe_edgeFinset, Set.ncard,
    encard_edgeSet_completeBipartiteGraph] at bound
  simp only [ENat.card_eq_coe_fintype_card, Fintype.card_fin, ENat.toNat_mul,
    ENat.toNat_coe] at bound
  refine le_trans ?_ (Nat.mul_le_mul_left 5 bound)
  have cases : b = a ∨ b = a + 1 := by unfold b a; omega
  rw [← hab]
  rcases cases with h | h <;> rw [h] <;> nlinarith

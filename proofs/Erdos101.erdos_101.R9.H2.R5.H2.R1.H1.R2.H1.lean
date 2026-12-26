import OMAReductions.R_Erdos101_erdos_101_R9_H2_R5_H2_R1_H1_R2

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R9_H2_R5_H2_R1_H1_R2.H1 := by
  classical
  intro V hv hp
  obtain ⟨g, hg⟩ := Module.exists_dual_forall_apply_ne_zero (K := ℝ)
    (fun v : V => v.val) (fun v => hv _ v.2)
  let P := {p : V × V // p.1.val ≠ p.2.val}
  let d (p : P) := p.1.1.val - (g p.1.1.val / g p.1.2.val) • p.1.2.val
  have hd (p : P) : d p ≠ 0 := fun h =>
    hp _ p.1.1.2 _ p.1.2.2 p.2 _ (sub_eq_zero.mp h)
  obtain ⟨f, hf⟩ := Module.exists_dual_forall_apply_ne_zero (K := ℝ) d hd
  refine ⟨f, g, fun v h => hg ⟨v, h⟩, ?_⟩
  intro u hu v hv heq
  by_contra huv
  apply hf ⟨(⟨u, hu⟩, ⟨v, hv⟩), huv⟩
  change f (u - (g u / g v) • v) = 0
  rw [map_sub, map_smul, smul_eq_mul, sub_eq_zero, div_mul_eq_mul_div,
    eq_div_iff (hg ⟨v, hv⟩), mul_comm (g u)]
  exact (div_eq_div_iff (hg ⟨u, hu⟩) (hg ⟨v, hv⟩)).mp heq

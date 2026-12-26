import OMAReductions.R_Erdos101_erdos_101_R9_H2_R5_H2_R1_H1_R1

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R9_H2_R5_H2_R1_H1_R1.H1 := by
  classical
  intro V hv hp
  obtain ⟨g, hg⟩ := Module.exists_dual_forall_apply_ne_zero (K := ℝ)
    (fun v : V => v.val) (fun v => hv _ v.property)
  let P := {p : V × V // p.1.val ≠ p.2.val}
  let d (p : P) := p.val.1.val - (g p.val.1.val / g p.val.2.val) • p.val.2.val
  have hd (p : P) : d p ≠ 0 := fun h =>
    hp _ p.val.1.property _ p.val.2.property p.property _ (sub_eq_zero.mp h)
  obtain ⟨f, hf⟩ := Module.exists_dual_forall_apply_ne_zero (K := ℝ) d hd
  refine ⟨f, g, fun v h => hg ⟨v, h⟩, ?_⟩
  intro u hu v hv heq
  by_contra huv
  apply hf ⟨(⟨u, hu⟩, ⟨v, hv⟩), huv⟩
  change f (u - (g u / g v) • v) = 0
  change f u / g u = f v / g v at heq
  rw [map_sub, map_smul, smul_eq_mul, (div_eq_iff (hg ⟨u, hu⟩)).mp heq]
  ring

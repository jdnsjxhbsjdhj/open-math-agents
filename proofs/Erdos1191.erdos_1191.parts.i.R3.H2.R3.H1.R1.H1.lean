import OMAReductions.R_Erdos1191_erdos_1191_parts_i_R3_H2_R3_H1_R1

open Filter

theorem OMA.solution : OMA.R_Erdos1191_erdos_1191_parts_i_R3_H2_R3_H1_R1.H1 := by
  intro F
  let b : ℕ → ℕ → Bool := fun k x => decide (x ∈ F k)
  obtain ⟨a, φ, hφ, ha⟩ := CompactSpace.tendsto_subseq b
  refine ⟨{x | a x = true}, fun n => ?_⟩
  have agree : ∀ᶠ i in atTop, ∀ x ∈ Set.Iic n, b (φ i) x = a x := by
    apply (eventually_all_finite (Set.finite_Iic n)).mpr
    intro x _
    have hx := tendsto_pi_nhds.mp ha x
    rw [nhds_discrete, tendsto_pure] at hx
    exact hx
  obtain ⟨i, hi, he⟩ := ((eventually_ge_atTop n).and agree).exists
  refine ⟨φ i, hi.trans (hφ.id_le i), fun x hx => ?_⟩
  change a x = true ↔ x ∈ F (φ i)
  rw [← he x hx]
  exact decide_eq_true_iff

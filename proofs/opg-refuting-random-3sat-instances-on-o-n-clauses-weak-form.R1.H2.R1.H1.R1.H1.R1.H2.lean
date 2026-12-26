import OMAReductions.R_opg_refuting_random_3sat_instances_on_o_n_clauses_weak_form_R1_H2_R1_H1_R1_H1_R1

-- Step opg-refuting-random-3sat-instances-on-o-n-clauses-weak-form.R1.H2.R1.H1.R1.H1.R1.H2: hypothesis H2 of reduction opg-refuting-random-3sat-instances-on-o-n-clauses-weak-form.R1.H2.R1.H1.R1.H1.R1
-- Credit: @huurou
-- H2 := ∀ d : ℕ, 300 < d → d = 6 →     ∃ᶠ n : ℕ in Filter.atTop,       (Fintype.card (Fin (d*n) → Fin 3 → Fin n × Bool) : ℚ) <         2 * ((Finset.univ.filter (fun I : Fin (d*n) → Fin 3 → Fin n × Bool =>           ∃ a : Fin n → Bool, (1-1/(d:ℚ)^2)*(d*n:ℕ) ≤ (numSat I a:ℚ))).card : ℚ)

theorem OMA.solution : OMA.R_opg_refuting_random_3sat_instances_on_o_n_clauses_weak_form_R1_H2_R1_H1_R1_H1_R1.H2 := by
  intro d hlarge hsix
  omega

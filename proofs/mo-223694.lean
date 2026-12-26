import OMAStatements.S_mo_223694

theorem OMA.solution : type_of% @OMA.S_mo_223694.main := by
  refine ⟨fun G _ n => ⟨?_, fun _ _ => ?_, fun _ => ?_⟩, fun G _ n => ⟨?_, fun _ => ?_, ?_, ?_⟩,
    fun G _ H n => ⟨?_, fun _ => ?_, ?_, fun _ => ?_⟩, fun G _ _ n i => ⟨Quot.ind (·.1.2.1 i), Quot.ind (·.1.2.2),
      continuous_quot_lift _ ((continuous_apply i).comp (by fun_prop))⟩⟩
  all_goals
    rintro ⟨p⟩
    first
    | exact Quot.sound ⟨by simp, by simp [Fin.forall_fin_succ', mul_assoc]⟩
    | rintro ⟨q⟩ h
      have ⟨h1, h2⟩ := Quotient.exact h
      exact Quot.sound ⟨by simpa [Subtype.ext_iff] using h1, by simpa [Fin.forall_fin_succ'] using h2⟩
    | have ⟨i, hi⟩ : ∃ i, p.1.1 i ≠ 0 := by
        by_contra! h
        simpa [h] using p.1.2.2
  · intro h
    simpa using (Quotient.exact h).2 i hi
  · rintro ⟨q⟩ h
    exact eq_div_of_mul_eq' ((Quotient.exact h).2 i hi) ▸ (q.2 i / p.2 i).2

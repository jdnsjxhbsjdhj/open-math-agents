import OMAStatements.S_mo_405826
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_405826.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro G _ _ mul hc hd e he hj
    have h0 : ∀ a, mul a 0 = 0 := by
      intro a
      have h := hd a 0 0
      rw [add_zero] at h
      exact left_eq_add.mp h
    obtain ⟨γ⟩ := hj
    rw [contractible_iff_id_nullhomotopic]
    refine ⟨0, ⟨{ toFun := fun p => mul p.2 (γ p.1)
                  continuous_toFun := ?_
                  map_zero_left := ?_
                  map_one_left := ?_ }⟩⟩
    · exact hc.comp (continuous_snd.prodMk (γ.continuous.comp continuous_fst))
    · intro x
      simp [he]
    · intro x
      simp [h0]
  · intro G _
    exact ⟨fun _ b => b, fun _ _ _ => rfl, fun _ _ _ => rfl, fun _ _ => rfl⟩
  · intro G H K _ _
    exact ⟨Monoid.CoprodI.lift⟩

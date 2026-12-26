import OMAStatements.S_mo_306338

open OMA.S_mo_306338

theorem OMA.solution : type_of% @OMA.S_mo_306338.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro H
    obtain ⟨h, hh⟩ := (H Bool Bool).2 (Equiv.swap true false)
    have hh' : Equiv.cast h = Equiv.swap true false := hh
    have h1 : Equiv.cast h true = Equiv.swap true false true := by rw [hh']
    rw [Equiv.cast_apply, cast_eq, Equiv.swap_apply_left] at h1
    exact Bool.noConfusion h1
  · rintro ⟨ua, H⟩
    have h1 := H Bool Bool (Equiv.swap true false) true
    rw [cast_eq, Equiv.swap_apply_left] at h1
    exact Bool.noConfusion h1
  · intro A a b p q
    rfl
  · intro A B f g h
    exact funext h
  · intro P Q h
    exact propext h

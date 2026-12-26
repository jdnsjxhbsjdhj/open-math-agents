import OMAStatements.S_mo_388561

open OMA.S_mo_388561

theorem OMA.solution : type_of% @OMA.S_mo_388561.main := by
  intro A B C _ _ _ _ _ f g exactness
  classical
  let I := Set.range g
  have pick : ∀ c : I, ∃ b, g b = c.val := fun c => c.property
  choose lift hl using pick
  apply Finite.of_surjective (fun z : I × A => lift z.1 + f z.2)
  intro b
  let c : I := ⟨g b, b, rfl⟩
  have h : g (b - lift c) = 0 := by
    rw [map_sub, hl]
    exact sub_self _
  obtain ⟨a, ha⟩ := (exactness _).mp h
  exact ⟨(c, a), by change lift c + f a = b; rw [ha, add_sub_cancel]⟩

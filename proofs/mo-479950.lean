import OMAStatements.S_mo_479950

theorem OMA.solution : type_of% @OMA.S_mo_479950.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro X A B _ _ _ f p q hf hp hq
    refine ⟨(AddMonoidHom.ker_eq_bot_iff _).mpr hf, ?_⟩
    ext a
    change (∃ x, f x = a) ↔ p a - q a = 0
    rw [sub_eq_zero]
    exact ⟨by rintro ⟨x, rfl⟩; exact hp x, hq a⟩
  · intro U X Y u f hu hf
    choose v hv using hu
    have h : ∀ a, f (v (u a)) = f a := fun a => hf _ _ (hv _)
    refine ⟨fun x => f (v x), h, ?_⟩
    intro g hg
    funext x
    simpa only [hv] using hg (v x)
  · intro G _ n hn g h
    have hd : ∀ i, g i i = 1 := fun i => mul_left_cancel ((h i i i).trans (mul_one _).symm)
    refine ⟨hd, fun i j => inv_eq_of_mul_eq_one_right ((h i j i).trans (hd i)) |>.symm, ?_⟩
    let a : Fin n := ⟨0, hn⟩
    exact ⟨g a, fun i j => (eq_inv_mul_iff_mul_eq).mpr (h a i j)⟩
  · refine ⟨fun _ _ => 1, ?_⟩
    rintro ⟨h, he⟩
    simpa using he 0 0

import OMAStatements.S_mo_365574

open OMA.S_mo_365574

theorem OMA.solution : type_of% @OMA.S_mo_365574.main := by
  intro G A B _ _ _ _ _ s t e compat equiv
  let E : (ℕ → A) ≃+ (ℕ → B) :=
    { toFun := fun x n => e n (x n)
      invFun := fun y n => (e n).symm (y n)
      left_inv := by intro x; funext n; exact (e n).symm_apply_apply _
      right_inv := by intro y; funext n; exact (e n).apply_symm_apply _
      map_add' := by intro x y; funext n; exact map_add (e n) _ _ }
  refine ⟨E, ?_, ?_, fun _ _ => rfl⟩
  · intro x
    apply forall_congr'
    intro n
    change _ ↔ t n (e (n+1) (x (n+1))) = e n (x n)
    rw [compat, (e n).injective.eq_iff]
  · intro g x
    funext n
    exact equiv n g _

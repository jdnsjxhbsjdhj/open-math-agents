import OMAStatements.S_mo_95236

open OMA.S_mo_95236

theorem OMA.solution : type_of% @OMA.S_mo_95236.main := by
  intro G K V _ _ _ _ _ ρ
  let E : sections ρ ≃ₗ[K] V :=
    { toFun := fun f => f.val 1
      invFun := fun v => ⟨fun g => ρ g v, fun g h => by change ρ (g * h) v = ρ g (ρ h v); rw [map_mul]; rfl⟩
      left_inv := by
        intro f
        apply Subtype.ext
        funext g
        change ρ g (f.val 1) = f.val g
        simpa using (f.property g 1).symm
      right_inv := by intro v; change ρ 1 v = v; rw [map_one]; rfl
      map_add' := by intros; rfl
      map_smul' := by intros; rfl }
  refine ⟨E, fun _ => rfl, ?_⟩
  intro g f
  change f.val (1 * g) = ρ g (f.val 1)
  simpa using f.property g 1

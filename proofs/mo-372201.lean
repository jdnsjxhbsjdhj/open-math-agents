import OMAStatements.S_mo_372201

open OMA.S_mo_372201

theorem OMA.solution : type_of% @OMA.S_mo_372201.main := by
  have conj_apply {Γ G : Type} [Group Γ] [Group G]
      (g : G) (ρ : Γ →* G) (x : Γ) :
      conjHom g ρ x = g * ρ x * g⁻¹ := rfl
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro Γ G _ _ g₁ g₂ ρ x
    refine ⟨?_, ?_, ?_⟩
    · ext y
      simp [conj_apply]
    · ext y
      simp [conj_apply, mul_assoc]
    · refine ⟨toUnits g₁, ?_⟩
      change g₁ * ρ x = conjHom g₁ ρ x * g₁
      simp [conj_apply, mul_assoc]
  · intro Γ _ n g ρ x
    rw [conj_apply]
    simp only [Matrix.GeneralLinearGroup.coe_mul]
    exact Matrix.trace_units_conj g (ρ x : Matrix (Fin n) (Fin n) ℂ)
  · intro G _
    let lift (g : G) : Multiplicative ℤ →* G :=
      { toFun := fun z => g ^ z.toAdd
        map_one' := zpow_zero g
        map_mul' := fun x y => zpow_add g x.toAdd y.toAdd }
    let e : (Multiplicative ℤ →* G) ≃ G :=
      { toFun := fun ρ => ρ (Multiplicative.ofAdd 1)
        invFun := lift
        left_inv := by
          intro ρ
          apply MonoidHom.ext
          intro z
          change ρ (Multiplicative.ofAdd 1) ^ z.toAdd = ρ z
          rw [← map_zpow]
          apply congrArg ρ
          change (Multiplicative.ofAdd (1 : ℤ) ^ z.toAdd).toAdd = z.toAdd
          exact zsmul_one _
        right_inv := fun g => zpow_one g }
    exact ⟨e, fun _ => rfl, fun _ _ => rfl⟩
  · intro G _ a b L₁ L₂
    have inv_relation (x y : G) : x * y = 1 ↔ y = x⁻¹ := by
      constructor
      · intro h
        calc
          y = x⁻¹ * (x * y) := by simp [← mul_assoc]
          _ = x⁻¹ := by rw [h, mul_one]
      · rintro rfl
        exact mul_inv_cancel _
    refine ⟨inv_relation a b, ?_⟩
    rw [inv_relation, inv_relation]
    constructor <;> intro h <;> rw [h, inv_inv]

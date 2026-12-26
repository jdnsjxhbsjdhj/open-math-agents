import OMAStatements.S_mo_165836

open OMA.S_mo_165836

private lemma koszul_add_left (U : SignedUnits) (d₁ d₂ d₃ : Int) :
    koszulSign U (d₁ + d₂) d₃ = U.mul (koszulSign U d₁ d₃) (koszulSign U d₂ d₃) := by
  unfold koszulSign
  have h1 : (d₁ + d₂) * d₃ = d₁ * d₃ + d₂ * d₃ := Int.add_mul d₁ d₂ d₃
  rw [h1]
  have ha : (d₁ * d₃) % 2 = 0 ∨ (d₁ * d₃) % 2 = 1 := by omega
  have hb : (d₂ * d₃) % 2 = 0 ∨ (d₂ * d₃) % 2 = 1 := by omega
  rcases ha with ha | ha <;> rcases hb with hb | hb
  · have hab : (d₁ * d₃ + d₂ * d₃) % 2 = 0 := by omega
    simp [ha, hb, hab, U.one_mul]
  · have hab : (d₁ * d₃ + d₂ * d₃) % 2 = 1 := by omega
    simp [ha, hb, hab, U.one_mul]
  · have hab : (d₁ * d₃ + d₂ * d₃) % 2 = 1 := by omega
    simp [ha, hb, hab, U.mul_one]
  · have hab : (d₁ * d₃ + d₂ * d₃) % 2 = 0 := by omega
    simp [ha, hb, hab, U.negOne_sq]

theorem OMA.solution : type_of% @OMA.S_mo_165836.main := by
  intro U
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro L₁ L₂ L₃
    cases L₁; cases L₂; cases L₃
    simp [tensor, Int.add_assoc, U.mul_assoc]
  · intro L
    cases L
    simp [tensor, unitLine, U.one_mul]
  · intro L
    cases L
    simp [tensor, dual, unitLine, U.mul_left_inv, Int.add_left_neg]
  · intro L₁ L₂
    cases L₁; cases L₂
    simp [tensor, Int.add_comm, U.mul_comm]
  · intro d₁ d₂
    unfold koszulSign
    rw [Int.mul_comm d₂ d₁]
    by_cases h : ((d₁ * d₂) % 2 == 0) = true
    · simp [h, U.one_mul]
    · simp [h, U.negOne_sq]
  · exact koszul_add_left U
  · intro d₁ d₂ d₃
    unfold koszulSign
    rw [Int.mul_comm d₁ (d₂ + d₃), Int.mul_comm d₁ d₂, Int.mul_comm d₁ d₃]
    exact koszul_add_left U d₂ d₃ d₁
  · simp [toScalar, unitLine]
  · intro L₁ L₂
    unfold toScalar tensor
    dsimp only
    have ha : L₁.deg % 2 = 0 ∨ L₁.deg % 2 = 1 := by omega
    have hb : L₂.deg % 2 = 0 ∨ L₂.deg % 2 = 1 := by omega
    rcases ha with ha | ha <;> rcases hb with hb | hb
    · have hab : (L₁.deg + L₂.deg) % 2 = 0 := by omega
      simp [ha, hb, hab]
    · have hab : (L₁.deg + L₂.deg) % 2 = 1 := by omega
      simp [ha, hb, hab]
      rw [← U.mul_assoc, U.mul_comm U.negOne L₁.unit, U.mul_assoc]
    · have hab : (L₁.deg + L₂.deg) % 2 = 1 := by omega
      simp [ha, hb, hab, U.mul_assoc]
    · have hab : (L₁.deg + L₂.deg) % 2 = 0 := by omega
      simp [ha, hb, hab]
      calc
        U.mul L₁.unit L₂.unit
            = U.mul U.one (U.mul L₁.unit L₂.unit) := (U.one_mul _).symm
        _ = U.mul (U.mul U.negOne U.negOne) (U.mul L₁.unit L₂.unit) := by rw [U.negOne_sq]
        _ = U.mul U.negOne (U.mul U.negOne (U.mul L₁.unit L₂.unit)) := U.mul_assoc _ _ _
        _ = U.mul U.negOne (U.mul (U.mul U.negOne L₁.unit) L₂.unit) := by
              rw [← U.mul_assoc U.negOne L₁.unit L₂.unit]
        _ = U.mul U.negOne (U.mul (U.mul L₁.unit U.negOne) L₂.unit) := by
              rw [U.mul_comm U.negOne L₁.unit]
        _ = U.mul U.negOne (U.mul L₁.unit (U.mul U.negOne L₂.unit)) := by
              rw [U.mul_assoc L₁.unit U.negOne L₂.unit]
        _ = U.mul (U.mul U.negOne L₁.unit) (U.mul U.negOne L₂.unit) := by
              rw [← U.mul_assoc]

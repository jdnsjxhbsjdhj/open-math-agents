import OMAStatements.S_mo_210509

theorem OMA.solution : type_of% @OMA.S_mo_210509.main := by
  have hunit : ∀ (num den a b μ k q : Nat),
      1 ≤ a → 1 ≤ b → 1 ≤ k → b ≤ q →
      OMA.S_mo_210509.ExceedsBound num den a b μ q →
      OMA.S_mo_210509.ExceedsUnitBound num den (μ + k) q := by
    intro num den a b μ k q ha _hb hk hbq h
    have hq1 : 1 ≤ q := Nat.le_trans _hb hbq
    have hpow_ge_q : q ≤ q ^ k := by
      have : q ^ 1 ≤ q ^ k := Nat.pow_le_pow_right hq1 hk
      simpa using this
    have hb_le_qk : b ≤ q ^ k := Nat.le_trans hbq hpow_ge_q
    have hden_le : den ≤ a * den := by
      calc den = 1 * den := (Nat.one_mul den).symm
        _ ≤ a * den := Nat.mul_le_mul_right den ha
    have h1 : den < b * num * q ^ μ := Nat.lt_of_le_of_lt hden_le h
    have h2 : b * num * q ^ μ ≤ num * q ^ (μ + k) := by
      rw [Nat.pow_add]
      calc b * num * q ^ μ = (num * q ^ μ) * b := by ac_rfl
        _ ≤ (num * q ^ μ) * q ^ k := Nat.mul_le_mul_left (num * q ^ μ) hb_le_qk
        _ = num * (q ^ μ * q ^ k) := by ac_rfl
    exact Nat.lt_of_lt_of_le h1 h2
  have hmono : ∀ (num den μ₁ μ₂ q : Nat),
      1 ≤ q → μ₁ ≤ μ₂ →
      OMA.S_mo_210509.ExceedsUnitBound num den μ₁ q →
      OMA.S_mo_210509.ExceedsUnitBound num den μ₂ q := by
    intro num den μ₁ μ₂ q hq1 hμ h
    have hpow : q ^ μ₁ ≤ q ^ μ₂ := Nat.pow_le_pow_right hq1 hμ
    exact Nat.lt_of_lt_of_le h (Nat.mul_le_mul_left num hpow)
  refine ⟨hunit, hmono, ?_⟩
  intro num den a b μ q ha hb hμ hbq h
  exact ⟨μ + 1, Nat.succ_lt_succ hμ, hunit num den a b μ 1 q ha hb (Nat.le_refl 1) hbq h⟩

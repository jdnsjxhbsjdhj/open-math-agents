import OMAStatements.S_mo_406364

theorem OMA.solution : type_of% @OMA.S_mo_406364.main := by
  have hstack : ∀ (Q : OMA.S_mo_406364.FinQuiver) (α : Fin Q.nv → ℕ),
      (OMA.S_mo_406364.repDim Q α : ℤ) - (OMA.S_mo_406364.glDim Q α : ℤ) =
      -OMA.S_mo_406364.titsForm Q α := by
    intro Q α
    simp only [OMA.S_mo_406364.repDim, OMA.S_mo_406364.glDim,
      OMA.S_mo_406364.titsForm, OMA.S_mo_406364.eulerForm,
      Nat.cast_sum, Nat.cast_mul]
    ring
  refine ⟨hstack, ?_, ?_, ?_, ?_⟩
  · intro Q α
    have h := hstack Q α
    simp only [OMA.S_mo_406364.doubledRepDim, Nat.cast_mul, Nat.cast_ofNat]
    linarith
  · refine ⟨?_, ?_, ?_, ?_⟩
    · decide
    · decide
    · decide
    · decide
  · intro m
    constructor
    · change (∑ _ : Fin 2, (1 : ℤ) * 1) - (∑ _ : Fin m, (1 : ℤ) * 1) = 2 - (m : ℤ)
      simp [Finset.sum_const]
    · change ((2 * ∑ _ : Fin m, (1 : ℕ) * 1 : ℕ) : ℤ) -
        2 * (((∑ _ : Fin 2, (1 : ℕ) * 1 : ℕ) : ℤ) - 1) = 2 * (m : ℤ) - 2
      simp [Finset.sum_const]
  · intro F _ _ _
    constructor
    · have hfilter :
          (Finset.univ.filter (fun x : F => x ≠ 0)) = Finset.univ.erase (0 : F) := by
        ext x
        simp
      rw [hfilter, Finset.card_erase_of_mem (Finset.mem_univ (0 : F)), Finset.card_univ]
    · intro x y hx hy
      refine ⟨1, Units.mk0 (y * x⁻¹) (mul_ne_zero hy (inv_ne_zero hx)), ?_⟩
      simp [hx]

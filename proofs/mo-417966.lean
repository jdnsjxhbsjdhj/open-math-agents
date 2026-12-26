import OMAStatements.S_mo_417966

open OMA.S_mo_417966

private lemma cancel_neg_add (Λ : WeightLattice) (x ρ : Λ.carrier) :
    Λ.add (Λ.add x (Λ.neg ρ)) ρ = x := by
  rw [Λ.add_assoc, Λ.add_left_neg, Λ.add_zero]

private lemma cancel_add_neg (Λ : WeightLattice) (x ρ : Λ.carrier) :
    Λ.add (Λ.add x ρ) (Λ.neg ρ) = x := by
  rw [Λ.add_assoc, Λ.add_comm ρ (Λ.neg ρ), Λ.add_left_neg, Λ.add_zero]

theorem OMA.solution : type_of% @OMA.S_mo_417966.main := by
  constructor
  · intro Λ A ρ
    refine ⟨?_, ?_, ?_⟩
    · intro wt
      unfold dotAct
      rw [A.act_one]
      exact cancel_add_neg Λ wt ρ
    · intro w₁ w₂ wt
      unfold dotAct
      rw [cancel_neg_add, A.act_mul]
    · intro w wt
      unfold dotAct
      exact cancel_neg_add Λ _ ρ
  · intro wt
    refine ⟨?_, ?_, ?_⟩
    · intro hge
      refine ⟨?_, ?_, ?_⟩
      · intro w
        cases w
        · simp [dotA1, hge]
        · simp [dotA1]; omega
      · simp [cohomDimP1, lenA1, dotA1, hge]
      · intro i hi
        match i with
        | 0 => exact False.elim (hi rfl)
        | 1 => simp [cohomDimP1]; omega
        | _ + 2 => rfl
    · intro hsing
      subst hsing
      refine ⟨by decide, ?_⟩
      intro i
      match i with
      | 0 => decide
      | 1 => decide
      | _ + 2 => rfl
    · intro hle
      refine ⟨?_, ?_, ?_⟩
      · intro w
        cases w
        · simp [dotA1]; omega
        · simp [dotA1]; omega
      · simp [cohomDimP1, lenA1, dotA1, hle]
        omega
      · intro i hi
        match i with
        | 0 => simp [cohomDimP1]; omega
        | 1 => exact False.elim (hi rfl)
        | _ + 2 => rfl

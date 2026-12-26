import OMAStatements.S_mo_370276

open OMA.S_mo_370276

private lemma map_foldr_comm {g : ℕ} {G H : Type*} [Group G] [Group H] (f : G →* H)
    (l : List (Fin g)) (a b : Fin g → G) :
    f (l.foldr (fun i acc => OMA.S_mo_370276.comm (a i) (b i) * acc) 1) =
    l.foldr (fun i acc => OMA.S_mo_370276.comm (f (a i)) (f (b i)) * acc) 1 := by
  induction l with
  | nil => simp
  | cons i is ih =>
    simp only [List.foldr_cons, map_mul, ih]
    simp only [OMA.S_mo_370276.comm, map_mul, map_inv]

private lemma sl2_inv_eq {R : Type*} [CommRing R] (A : Matrix.SpecialLinearGroup (Fin 2) R) :
    A⁻¹.1 = ![![A.1 1 1, -A.1 0 1], ![-A.1 1 0, A.1 0 0]] := by
  let invA : Matrix (Fin 2) (Fin 2) R := ![![A.1 1 1, -A.1 0 1], ![-A.1 1 0, A.1 0 0]]
  have hdA : A.1 0 0 * A.1 1 1 - A.1 0 1 * A.1 1 0 = 1 := by
    have := A.2; rwa [Matrix.det_fin_two] at this
  have hmul : A.1 * invA = 1 := by
    ext i j
    rw [Matrix.mul_apply, Fin.sum_univ_two]
    fin_cases i <;> fin_cases j <;> simp [invA] <;> first | linear_combination hdA | ring
  have hleft : A⁻¹.1 * A.1 = 1 := congrArg Subtype.val (inv_mul_cancel A)
  calc A⁻¹.1 = A⁻¹.1 * 1 := (Matrix.mul_one _).symm
    _ = A⁻¹.1 * (A.1 * invA) := by rw [hmul]
    _ = (A⁻¹.1 * A.1) * invA := by rw [Matrix.mul_assoc]
    _ = invA := by rw [hleft, Matrix.one_mul]

private lemma trace_mul4_fin_two {R : Type*} [CommRing R]
    (M₁ M₂ M₃ M₄ : Matrix (Fin 2) (Fin 2) R) :
    Matrix.trace (M₁ * M₂ * M₃ * M₄) =
      (M₁ 0 0 * M₂ 0 0 + M₁ 0 1 * M₂ 1 0) * (M₃ 0 0 * M₄ 0 0 + M₃ 0 1 * M₄ 1 0) +
      (M₁ 0 0 * M₂ 0 1 + M₁ 0 1 * M₂ 1 1) * (M₃ 1 0 * M₄ 0 0 + M₃ 1 1 * M₄ 1 0) +
      (M₁ 1 0 * M₂ 0 0 + M₁ 1 1 * M₂ 1 0) * (M₃ 0 0 * M₄ 0 1 + M₃ 0 1 * M₄ 1 1) +
      (M₁ 1 0 * M₂ 0 1 + M₁ 1 1 * M₂ 1 1) * (M₃ 1 0 * M₄ 0 1 + M₃ 1 1 * M₄ 1 1) := by
  rw [Matrix.mul_assoc (M₁ * M₂) M₃ M₄]
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Fin.sum_univ_two]
  ring

private lemma fricke_trace_id {R : Type*} [CommRing R]
    (A B : Matrix.SpecialLinearGroup (Fin 2) R) :
    let x := Matrix.trace A.1
    let y := Matrix.trace B.1
    let z := Matrix.trace (A.1 * B.1)
    x ^ 2 + y ^ 2 + z ^ 2 - x * y * z - 2 = Matrix.trace (A.1 * B.1 * A⁻¹.1 * B⁻¹.1) := by
  dsimp only
  have hdA : A.1 0 0 * A.1 1 1 - A.1 0 1 * A.1 1 0 = 1 := by
    have := A.2; rwa [Matrix.det_fin_two] at this
  have hdB : B.1 0 0 * B.1 1 1 - B.1 0 1 * B.1 1 0 = 1 := by
    have := B.2; rwa [Matrix.det_fin_two] at this
  rw [trace_mul4_fin_two A.1 B.1 A⁻¹.1 B⁻¹.1, sl2_inv_eq A, sl2_inv_eq B]
  simp [Matrix.trace, Matrix.diag, Matrix.mul_apply, Fin.sum_univ_two]
  linear_combination
    (-(B.1 0 0) ^ 2 - 2 * B.1 0 0 * B.1 1 1 - (B.1 1 1) ^ 2 + 2) * hdA +
    (-(A.1 0 0) ^ 2 - 2 * A.1 0 1 * A.1 1 0 - (A.1 1 1) ^ 2) * hdB

theorem OMA.solution : type_of% @OMA.S_mo_370276.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro g G _
    refine ⟨{
      toFun := fun f =>
        ⟨(fun i => f (QuotientGroup.mk (FreeGroup.of (.inl i))),
          fun i => f (QuotientGroup.mk (FreeGroup.of (.inr i)))), by
          dsimp [surfaceRel]
          have hcomp := map_foldr_comm (f.comp (QuotientGroup.mk' _)) (List.finRange g)
            (fun i => FreeGroup.of (.inl i)) (fun i => FreeGroup.of (.inr i))
          have hword : (QuotientGroup.mk (surfaceWord g) :
              FreeGroup (Fin g ⊕ Fin g) ⧸ Subgroup.normalClosure {surfaceWord g}) = 1 := by
            rw [QuotientGroup.eq_one_iff]
            exact Subgroup.subset_normalClosure rfl
          have hfw : (f.comp (QuotientGroup.mk' _)) (surfaceWord g) = 1 := by
            change f (QuotientGroup.mk (surfaceWord g)) = 1
            rw [hword]
            exact f.map_one
          exact hcomp.symm.trans hfw⟩
      invFun := fun p =>
        QuotientGroup.lift _ (FreeGroup.lift (Sum.elim p.1.1 p.1.2)) (by
          let φ := FreeGroup.lift (Sum.elim p.1.1 p.1.2)
          have hle : Subgroup.normalClosure ({surfaceWord g} : Set (FreeGroup (Fin g ⊕ Fin g))) ≤ φ.ker := by
            refine Subgroup.normalClosure_le_normal ?_
            rintro _ rfl
            show φ (surfaceWord g) = 1
            dsimp [surfaceWord, φ]
            rw [map_foldr_comm]
            simpa [surfaceRel] using p.2
          exact fun w hw => hle hw)
      left_inv := fun f => by
        apply MonoidHom.ext
        intro q
        induction q using QuotientGroup.induction_on with
        | H w =>
          change (FreeGroup.lift (Sum.elim _ _)) w = f (QuotientGroup.mk w)
          induction w using FreeGroup.induction_on with
          | C1 => exact (f.map_one).symm
          | of s => cases s <;> simp
          | inv_of s ih => cases s <;> (simp; exact (f.map_inv _).symm)
          | mul x y ihx ihy =>
            rw [map_mul, ihx, ihy]
            exact (f.map_mul (QuotientGroup.mk x) (QuotientGroup.mk y)).symm
      right_inv := fun p => by
        apply Subtype.ext
        ext i <;>
          change (QuotientGroup.lift _ (FreeGroup.lift (Sum.elim p.1.1 p.1.2)) _) (QuotientGroup.mk _) = _ <;>
          simp [QuotientGroup.lift_mk]
    }⟩
  · intro g G _ h a b
    dsimp [surfaceRel]
    have hconj := map_foldr_comm (MulAut.conj h : G →* G) (List.finRange g) a b
    simpa [MulAut.conj_apply] using hconj.symm
  · intro R _ U A B
    have hinv : U⁻¹.1 * U.1 = 1 := congrArg Subtype.val (inv_mul_cancel U)
    have hconj_tr : ∀ M : Matrix (Fin 2) (Fin 2) R,
        Matrix.trace (U.1 * M * U⁻¹.1) = Matrix.trace M := by
      intro M
      rw [Matrix.trace_mul_cycle, hinv, Matrix.one_mul]
    refine ⟨hconj_tr A.1, hconj_tr B.1, ?_⟩
    have hmul : (U.1 * A.1 * U⁻¹.1) * (U.1 * B.1 * U⁻¹.1) = U.1 * (A.1 * B.1) * U⁻¹.1 := by
      calc (U.1 * A.1 * U⁻¹.1) * (U.1 * B.1 * U⁻¹.1)
          = U.1 * A.1 * (U⁻¹.1 * U.1) * B.1 * U⁻¹.1 := by simp [Matrix.mul_assoc]
        _ = U.1 * (A.1 * B.1) * U⁻¹.1 := by rw [hinv]; simp [Matrix.mul_assoc]
    rw [hmul, hconj_tr]
  · intro R _ A B
    exact fricke_trace_id A B
  · intro R _ A B hcomm
    dsimp only
    have hid := fricke_trace_id A B
    dsimp only at hid
    have htr_comm : Matrix.trace (A.1 * B.1 * A⁻¹.1 * B⁻¹.1) = 2 := by
      have hAB : A.1 * B.1 = B.1 * A.1 := congrArg Subtype.val hcomm
      have hAA : A.1 * A⁻¹.1 = 1 := congrArg Subtype.val (mul_inv_cancel A)
      have hBB : B.1 * B⁻¹.1 = 1 := congrArg Subtype.val (mul_inv_cancel B)
      calc Matrix.trace (A.1 * B.1 * A⁻¹.1 * B⁻¹.1)
          = Matrix.trace (B.1 * (A.1 * A⁻¹.1) * B⁻¹.1) := by rw [hAB]; simp [Matrix.mul_assoc]
        _ = Matrix.trace (B.1 * B⁻¹.1) := by rw [hAA, Matrix.mul_one]
        _ = Matrix.trace (1 : Matrix (Fin 2) (Fin 2) R) := by rw [hBB]
        _ = 2 := by simp [Matrix.trace]
    rw [htr_comm] at hid
    linear_combination hid

import OMAStatements.S_mo_365677
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_365677.main := by
  intro R _
  have hJdet : ∀ g : ℕ, (Matrix.fromBlocks (0 : Matrix (Fin g) (Fin g) R) (1 : Matrix (Fin g) (Fin g) R) (-1 : Matrix (Fin g) (Fin g) R) (0 : Matrix (Fin g) (Fin g) R)).det = 1 := by
    intro g
    let Z : Matrix (Fin g) (Fin g) R := 0
    let I : Matrix (Fin g) (Fin g) R := 1
    let P : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) R := Matrix.fromBlocks Z I I Z
    have hJP : Matrix.fromBlocks Z I (-I) Z * P =
        Matrix.fromBlocks I Z Z (-I) := by
      simp [P, Z, I, Matrix.fromBlocks_multiply]
    have hPdet : P.det = (-1 : R) ^ g := by
      let σ : Equiv.Perm (Fin g ⊕ Fin g) := Equiv.sumComm (Fin g) (Fin g)
      have hPm : P = (1 : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) R).submatrix id σ := by
        ext i j; cases i <;> cases j <;> simp [P, Z, I, σ, Matrix.fromBlocks, Matrix.one_apply]
      rw [hPm, Matrix.det_permute', Matrix.det_one, mul_one]
      let prodSwaps : List (Fin g) → Equiv.Perm (Fin g ⊕ Fin g) :=
        fun L ↦ L.foldl (fun τ i ↦ τ * Equiv.swap (Sum.inl i) (Sum.inr i)) 1
      have hprod_apply : ∀ (L : List (Fin g)), L.Nodup → ∀ x : Fin g ⊕ Fin g,
          prodSwaps L x = match x with
            | Sum.inl i => if i ∈ L then Sum.inr i else Sum.inl i
            | Sum.inr i => if i ∈ L then Sum.inl i else Sum.inr i := by
        intro L
        induction L using List.reverseRecOn with
        | nil => intro _ x; cases x <;> simp [prodSwaps]
        | append_singleton rest i ih =>
          intro hnd x
          have hnd_r : rest.Nodup := (List.nodup_append.mp hnd).1
          have hni : i ∉ rest := fun hmem ↦ (List.nodup_append.mp hnd).2.2 i hmem i (by simp) rfl
          have hsnoc : prodSwaps (rest ++ [i]) = prodSwaps rest * Equiv.swap (Sum.inl i) (Sum.inr i) := by simp [prodSwaps, List.foldl_append]
          rw [hsnoc]
          rw [Equiv.Perm.mul_apply]
          cases x with
          | inl j =>
            by_cases hji : j = i
            · subst hji
              rw [Equiv.swap_apply_left, ih hnd_r]
              simp [hni]
            · have hne1 : (Sum.inl j : Fin g ⊕ Fin g) ≠ Sum.inl i := fun h ↦ hji (Sum.inl.inj h)
              have hne2 : (Sum.inl j : Fin g ⊕ Fin g) ≠ Sum.inr i := by simp
              rw [Equiv.swap_apply_of_ne_of_ne hne1 hne2, ih hnd_r]
              simp [hji]
          | inr j =>
            by_cases hji : j = i
            · subst hji
              rw [Equiv.swap_apply_right, ih hnd_r]
              simp [hni]
            · have hne1 : (Sum.inr j : Fin g ⊕ Fin g) ≠ Sum.inl i := by simp
              have hne2 : (Sum.inr j : Fin g ⊕ Fin g) ≠ Sum.inr i := fun h ↦ hji (Sum.inr.inj h)
              rw [Equiv.swap_apply_of_ne_of_ne hne1 hne2, ih hnd_r]
              simp [hji]
      have hσ_eq : σ = prodSwaps (List.finRange g) := by
        ext x
        rw [hprod_apply (List.finRange g) (List.nodup_finRange g) x]
        cases x <;> simp [σ, List.mem_finRange]
      have hsign_list : ∀ L : List (Fin g), Equiv.Perm.sign (prodSwaps L) = (-1 : ℤˣ) ^ L.length := by
        intro L
        induction L using List.reverseRecOn with
        | nil => simp [prodSwaps]
        | append_singleton rest i ih =>
          have hsnoc : prodSwaps (rest ++ [i]) = prodSwaps rest * Equiv.swap (Sum.inl i) (Sum.inr i) := by simp [prodSwaps, List.foldl_append]
          rw [hsnoc]
          rw [map_mul, ih, Equiv.Perm.sign_swap (by simp : (Sum.inl i : Fin g ⊕ Fin g) ≠ Sum.inr i),
            List.length_append, List.length_singleton, pow_succ]
      rw [hσ_eq, hsign_list, List.length_finRange]
      simp
    have hdet_lhs := congrArg Matrix.det hJP
    rw [Matrix.det_mul, Matrix.det_fromBlocks_zero₂₁, show I.det = 1 from Matrix.det_one, one_mul,
      Matrix.det_neg, show I.det = 1 from Matrix.det_one, Fintype.card_fin, hPdet] at hdet_lhs
    have hneg_sq : (-1 : R) ^ g * (-1 : R) ^ g = 1 := by
      rw [← mul_pow]; norm_num
    calc (Matrix.fromBlocks (0 : Matrix (Fin g) (Fin g) R) 1 (-1) 0).det
        = (Matrix.fromBlocks (0 : Matrix (Fin g) (Fin g) R) 1 (-1) 0).det * ((-1 : R) ^ g * (-1 : R) ^ g) := by
          rw [hneg_sq, mul_one]
      _ = ((Matrix.fromBlocks (0 : Matrix (Fin g) (Fin g) R) 1 (-1) 0).det * (-1 : R) ^ g) * (-1 : R) ^ g := by ring
      _ = (-1 : R) ^ g * (-1 : R) ^ g := by rw [hdet_lhs, mul_one]
      _ = 1 := hneg_sq
  refine ⟨fun g ↦ ?_, fun g M ↦ ?_, fun M ↦ ?_⟩
  · dsimp only
    let J : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) R := Matrix.fromBlocks 0 1 (-1) 0
    refine ⟨?_, ?_, by simp, fun M₁ M₂ h1 h2 ↦ ?_⟩
    · simp [Matrix.fromBlocks_transpose, Matrix.fromBlocks_neg]
    · ext i j; cases i <;> cases j <;> simp [Matrix.fromBlocks_multiply, Matrix.one_apply]
    · calc (M₁ * M₂).transpose * J * (M₁ * M₂)
          = M₂.transpose * (M₁.transpose * J * M₁) * M₂ := by
              rw [Matrix.transpose_mul]; simp only [Matrix.mul_assoc]
        _ = M₂.transpose * J * M₂ := by rw [h1]
        _ = J := h2
  · dsimp only
    have hd := hJdet g
    refine ⟨hd, fun hM ↦ ?_⟩
    have hdet := congrArg Matrix.det hM
    rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose, hd] at hdet
    linear_combination hdet
  · constructor
    · intro h
      have h01 := congrFun (congrFun h 0) 1
      simp only [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_two,
        Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons] at h01
      rw [Matrix.det_fin_two]
      linear_combination h01
    · intro h
      rw [Matrix.det_fin_two] at h
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp only [Fin.zero_eta, Fin.mk_one, Fin.isValue, Matrix.mul_apply, Matrix.transpose_apply,
          Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons]
      · ring
      · linear_combination h
      · linear_combination -h
      · ring

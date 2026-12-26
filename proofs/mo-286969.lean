import OMAStatements.S_mo_286969

open OMA.S_mo_286969
open Matrix

private theorem skew_quad {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ)
    (h : M + M.transpose = 0) (v : Fin n → ℝ) :
    dotProduct (M.mulVec v) v = 0 := by
  have hz (i j : Fin n) : M i j + M j i = 0 :=
    congrArg (fun A : Matrix (Fin n) (Fin n) ℝ => A i j) h
  change (∑ i, (∑ j, M i j * v j) * v i) = 0
  simp_rw [Finset.sum_mul]
  have hf : (∑ i, ∑ j, M i j * v j * v i) =
      -(∑ i, ∑ j, M i j * v j * v i) := by
    calc
      (∑ i, ∑ j, M i j * v j * v i) =
          (∑ i, ∑ j, M j i * v i * v j) := Finset.sum_comm
      _ = -(∑ i, ∑ j, M i j * v j * v i) := by
        rw [← Finset.sum_neg_distrib]
        apply Finset.sum_congr rfl
        intro i _
        rw [← Finset.sum_neg_distrib]
        apply Finset.sum_congr rfl
        intro j _
        have hh : M j i = - M i j := by linarith [hz i j]
        calc
          M j i * v i * v j = (-M i j) * v i * v j :=
            congrArg (fun x : ℝ => x * v i * v j) hh
          _ = -(M i j * v j * v i) := by ring
  linarith

private theorem zero_of_mulVec {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ)
    (h : ∀ v, M.mulVec v = 0) : M = 0 := by
  ext i j
  have hj := congrFun (h (fun k => if k = j then 1 else 0)) i
  simpa [Matrix.mulVec, dotProduct] using hj

theorem OMA.solution : type_of% @OMA.S_mo_286969.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro n g g' t G hG ht hd
    have hz : g'.transpose * g + g.transpose * g' = 0 := by
      ext i j
      have hf : HasDerivAt (fun s => ∑ k, G s k i * G s k j)
          (∑ k, (g' k i * g k j + g k i * g' k j)) t := by
        have hk (k : Fin n) : HasDerivAt (fun s => G s k i * G s k j)
            (g' k i * g k j + g k i * g' k j) t := by
          simpa only [ht] using (hd k i).fun_mul (hd k j)
        exact HasDerivAt.fun_sum (u := Finset.univ) (fun k _ => hk k)
      have he : (fun s => ∑ k, G s k i * G s k j) =
          fun _ : ℝ => (1 : Matrix (Fin n) (Fin n) ℝ) i j := by
        funext s
        exact congrArg (fun A : Matrix (Fin n) (Fin n) ℝ => A i j) (hG s)
      rw [he] at hf
      simpa [Matrix.mul_apply, Finset.sum_add_distrib] using hf.deriv.symm
    refine ⟨hz, fun v => skew_quad _ ?_ v⟩
    simpa [Matrix.transpose_mul] using hz
  · intro p q A B D
    constructor
    · rintro ⟨hu, hw⟩
      constructor
      · apply zero_of_mulVec
        intro u
        funext i
        simpa [Matrix.mulVec, dotProduct, Fintype.sum_sum_type] using
          congrFun (hu u) (Sum.inl i)
      · apply zero_of_mulVec
        intro w
        funext i
        simpa [Matrix.mulVec, dotProduct, Fintype.sum_sum_type] using
          congrFun (hw w) (Sum.inr i)
    · rintro ⟨rfl, rfl⟩
      constructor
      · intro u
        funext i
        cases i <;> simp [Matrix.mulVec, dotProduct, Fintype.sum_sum_type]
      · intro w
        funext i
        cases i <;> simp [Matrix.mulVec, dotProduct, Fintype.sum_sum_type]
  · intro n g v hg
    have hvec : (g.mulVec v) ᵥ* g = g.transpose.mulVec (g.mulVec v) := by
      ext i
      simp [Matrix.vecMul, Matrix.mulVec, dotProduct, mul_comm]
    calc
      matNormSq (g.mulVec v) = (g.mulVec v) ⬝ᵥ (g.mulVec v) := by
        simp [matNormSq, dotProduct, pow_two]
      _ = ((g.mulVec v) ᵥ* g) ⬝ᵥ v := by rw [Matrix.dotProduct_mulVec]
      _ = v ⬝ᵥ v := by rw [hvec, Matrix.mulVec_mulVec, hg, Matrix.one_mulVec]
      _ = matNormSq v := by simp [matNormSq, dotProduct, pow_two]
  · intro R t
    dsimp only
    have h1 : (fun i : Fin 2 => deriv (fun s =>
        (![R * Real.sin s, R * (1 - Real.cos s)] : Fin 2 → ℝ) i) t) =
        ![R * Real.cos t, R * Real.sin t] := by
      funext i
      fin_cases i
      · simpa using ((Real.hasDerivAt_sin t).const_mul R).deriv
      · simpa using (((hasDerivAt_const t (1 : ℝ)).sub
            (Real.hasDerivAt_cos t)).const_mul R).deriv
    have h2 : (fun i : Fin 2 => deriv (fun s =>
        (![R * s, 0] : Fin 2 → ℝ) i) t) = ![R, 0] := by
      funext i
      fin_cases i
      · simpa using ((hasDerivAt_id t).const_mul R).deriv
      · simp
    rw [h1, h2]
    refine ⟨?_, ?_, ?_, ?_⟩
    · ext i j
      fin_cases i <;> fin_cases j <;>
        simp [Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply, ← pow_two] <;>
        nlinarith [Real.sin_sq_add_cos_sq t]
    · rw [Matrix.det_fin_two]
      simp
      nlinarith [Real.sin_sq_add_cos_sq t]
    · funext i
      fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two] <;> ring
    · simp [matNormSq, Fin.sum_univ_two]
      rw [mul_pow, mul_pow, ← mul_add, add_comm (Real.cos t ^ 2),
        Real.sin_sq_add_cos_sq, mul_one]

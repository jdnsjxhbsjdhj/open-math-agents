import OMAStatements.S_mo_309930

open OMA.S_mo_309930
open Matrix

theorem OMA.solution : type_of% @OMA.S_mo_309930.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro n B u v h
    have h' : B * B.transpose = 1 := mul_eq_one_comm.mp h
    constructor
    · constructor
      · rintro rfl
        rw [mulVec_mulVec, h, one_mulVec]
      · intro hv
        rw [hv, mulVec_mulVec, h', one_mulVec]
    · rw [dotProduct_mulVec, ← vecMul_transpose, vecMul_vecMul, h, vecMul_one]
  · intro n B D t h hd
    dsimp only
    have hs (i j : Fin n) :
        (∑ k, (D k i * B t k j + B t k i * D k j)) = 0 := by
      have hp := HasDerivAt.sum (u := Finset.univ)
        (fun k _ => (hd k i).mul (hd k j))
      have he : (fun s => ∑ k, B s k i * B s k j) =
          fun _ => (1 : Matrix (Fin n) (Fin n) ℝ) i j := by
        funext s
        exact congrFun (congrFun (h s) i) j
      have hsum : (∑ k : Fin n, (fun s : ℝ => B s k i) * (fun s : ℝ => B s k j)) =
          fun _ => (1 : Matrix (Fin n) (Fin n) ℝ) i j := by
        funext s
        simpa only [Finset.sum_apply, Pi.mul_apply] using congrFun he s
      rw [hsum] at hp
      exact hp.unique (hasDerivAt_const t _)
    have hk : ((B t).transpose * D).transpose = -((B t).transpose * D) := by
      ext i j
      rw [transpose_apply, Matrix.neg_apply, mul_apply, mul_apply]
      simp only [transpose_apply]
      have hh := hs i j
      rw [Finset.sum_add_distrib] at hh
      simp_rw [mul_comm (D _ i)] at hh
      linarith
    refine ⟨hk, ?_⟩
    unfold Matrix.trace
    apply Finset.sum_eq_zero
    intro i _
    change ((B t).transpose * D) i i = 0
    have hh := congrFun (congrFun hk i) i
    change ((B t).transpose * D) i i = -((B t).transpose * D) i i at hh
    linarith
  · intro n B R u h
    rw [mulVec_mulVec, mul_assoc, h, mul_one]
  · intro t
    dsimp only
    have htrig := Real.sin_sq_add_cos_sq t
    have hc (s : ℝ) : deriv Real.cos s = -Real.sin s := (Real.hasDerivAt_cos s).deriv
    have hs (s : ℝ) : deriv Real.sin s = Real.cos s := (Real.hasDerivAt_sin s).deriv
    have hg (s : ℝ) :
        (fun i : Fin 3 => deriv (fun x => (![Real.cos x, Real.sin x, 0] : Fin 3 → ℝ) i) s) =
        ![-Real.sin s, Real.cos s, 0] := by
      funext i
      fin_cases i <;> simp [hc, hs]
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · ext i j
      fin_cases i <;> fin_cases j <;>
        simp [Matrix.mul_apply, Fin.sum_univ_three, Matrix.one_apply] <;>
        nlinarith
    · simp [Matrix.det_fin_three]
      nlinarith
    · rw [hg]
      funext i
      fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three]
    · have hh (i : Fin 3) :
          deriv (fun x => (![Real.cos x, Real.sin x, 0] : Fin 3 → ℝ) i) =
            fun s => (![-Real.sin s, Real.cos s, 0] : Fin 3 → ℝ) i := by
          funext s
          exact congrFun (hg s) i
      funext i
      rw [hh]
      fin_cases i <;> simp [hs, hc, deriv_neg]
    · rw [hg]
      simp [dotProduct, Fin.sum_univ_three]
      nlinarith

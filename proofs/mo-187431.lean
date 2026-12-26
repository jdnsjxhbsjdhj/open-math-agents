import OMAStatements.S_mo_187431

open OMA.S_mo_187431
open scoped BigOperators Matrix ComplexConjugate

theorem OMA.solution : type_of% @OMA.S_mo_187431.main := by
  classical
  constructor
  · intro d
    dsimp
    let f : Fin (d + 1) → ℝ := fun i ↦ if i.val < d then 1 else -1
    let η := Matrix.diagonal f
    change η.transpose = η ∧ η * η = 1 ∧ η.det = -1 ∧ _
    have hd : η.det = -1 := by
      rw [Matrix.det_diagonal, Fin.prod_univ_castSucc]
      have hf (i : Fin d) : f i.castSucc = 1 := if_pos i.isLt
      simp [hf, f]
    refine ⟨Matrix.diagonal_transpose _, ?_, hd, ?_⟩
    · rw [Matrix.diagonal_mul_diagonal]
      rw [← Matrix.diagonal_one]
      congr 1
      funext i
      dsimp [f]
      split <;> norm_num
    · intro g hg
      change g.transpose * η * g = η at hg
      have h := congrArg Matrix.det hg
      simp only [Matrix.det_mul, Matrix.det_transpose, hd] at h
      have h' : (g.det - 1) * (g.det + 1) = 0 := by nlinarith
      refine ⟨(mul_eq_zero.mp h').imp (fun h ↦ by linarith) (fun h ↦ by linarith), ?_⟩
      intro x
      change (g *ᵥ x) ⬝ᵥ (η *ᵥ (g *ᵥ x)) = x ⬝ᵥ (η *ᵥ x)
      rw [Matrix.dotProduct_mulVec, ← Matrix.vecMul_transpose, Matrix.vecMul_vecMul,
        Matrix.vecMul_transpose, ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec, hg]
  · intro n α x ha hx
    let b : Fin n → Fin n → ℂ := fun i j ↦ 1 - α i * star (α j) * (x : ℂ)
    have hdiag (i) : b i i = ((1 - x : ℝ) : ℂ) := by
      have h := Complex.mul_conj (α i)
      rw [Complex.normSq_eq_norm_sq, ha i] at h
      simp at h
      simp [b, h]
    have hc (i j) : conj (b i j) = b j i := by
      simp only [b, Complex.star_def, map_sub, map_one, map_mul, Complex.conj_ofReal,
        Complex.conj_conj]
      ring
    have hn (i j) : b i j ≠ 0 := by
      intro hz
      have h : α i * star (α j) * (x : ℂ) = 1 := sub_eq_zero.mp hz |>.symm
      have hh := congrArg norm h
      simp [norm_mul, ha, Complex.norm_real, Real.norm_eq_abs] at hh
      linarith
    have hprod (s : Finset (Fin n)) :
        ∃ r : ℝ, 0 < r ∧ (∏ i ∈ s, ∏ j ∈ s, b i j) = (r : ℂ) := by
      induction s using Finset.induction_on with
      | empty => exact ⟨1, by norm_num, by simp⟩
      | @insert a s hnot ih =>
        obtain ⟨r, hr, hEq⟩ := ih
        have hp (i : Fin n) :
            (∏ j ∈ insert a s, b i j) = b i a * ∏ j ∈ s, b i j :=
          Finset.prod_insert hnot
        rw [Finset.prod_insert hnot, hp a]
        simp only [hp, Finset.prod_mul_distrib]
        rw [hEq, hdiag]
        have hpair (i) : b a i * b i a = (Complex.normSq (b a i) : ℂ) := by
          rw [← hc a i, Complex.mul_conj]
        have hprodPair :
            (∏ i ∈ s, b a i) * (∏ i ∈ s, b i a) =
            ((∏ i ∈ s, Complex.normSq (b a i) : ℝ) : ℂ) := by
          rw [← Finset.prod_mul_distrib]
          push_cast
          exact Finset.prod_congr rfl fun i _ ↦ hpair i
        refine ⟨(1 - x) * (∏ i ∈ s, Complex.normSq (b a i)) * r, ?_, ?_⟩
        · exact mul_pos (mul_pos (by linarith [(abs_lt.mp hx).2])
            (Finset.prod_pos fun i _ ↦ Complex.normSq_pos.mpr (hn a i))) hr
        · rw [Complex.ofReal_mul, Complex.ofReal_mul, Complex.ofReal_sub,
            Complex.ofReal_one, ← hprodPair]
          ring
    obtain ⟨r, hr, he⟩ := hprod Finset.univ
    change (∀ i, b i i = _) ∧ (∏ i, ∏ j, b i j).im = 0 ∧
      0 < (∏ i, ∏ j, b i j).re
    rw [he]
    simpa using And.intro hdiag hr

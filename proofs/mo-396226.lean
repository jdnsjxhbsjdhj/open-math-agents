import OMAStatements.S_mo_396226

open OMA.S_mo_396226

theorem OMA.solution : type_of% @OMA.S_mo_396226.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro n Γ us uτ usτ uτs hΓ h
    rw [h, hΓ us uτ]
  · intro n J Γ s hd hJ
    dsimp only
    generalize hD : (Matrix.of fun i j => deriv (fun t => J t i j) s) = D
    have hAnti : D * J s + J s * D = 0 := by
      subst D
      ext i j
      have hsum : HasDerivAt (fun t => ∑ k : Fin n, J t i k * J t k j)
          (∑ k : Fin n, (deriv (fun t => J t i k) s * J s k j +
            J s i k * deriv (fun t => J t k j) s)) s := by
        rw [show (fun t => ∑ k : Fin n, J t i k * J t k j) =
          (∑ k : Fin n, (fun t => J t i k) * (fun t => J t k j)) by
            funext t
            rw [Finset.sum_apply]
            rfl]
        exact HasDerivAt.sum (u := Finset.univ)
          (fun k _ => (hd i k).hasDerivAt.mul (hd k j).hasDerivAt)
      have hfun : (fun t => ∑ k : Fin n, J t i k * J t k j) =
          (fun _ : ℝ => (-1 : Matrix (Fin n) (Fin n) ℝ) i j) := by
        funext t
        exact congrArg (fun M : Matrix (Fin n) (Fin n) ℝ => M i j) (hJ t)
      rw [hfun] at hsum
      have hz := hsum.unique (hasDerivAt_const s ((-1 : Matrix (Fin n) (Fin n) ℝ) i j))
      simpa [Matrix.mul_apply, Finset.sum_add_distrib] using hz
    refine ⟨hAnti, ?_⟩
    unfold covEnd
    calc
      (D + Γ * J s - J s * Γ) * J s + J s * (D + Γ * J s - J s * Γ) =
          (D * J s + J s * D) + Γ * (J s * J s) - (J s * J s) * Γ := by
            noncomm_ring
      _ = 0 := by simp [hAnti, hJ s]
  · intro n Γr Γτ J D ξ uτ ξτ uτr h
    subst uτr
    have hLeibniz : covMat n Γr (J.mulVec uτ) (D.mulVec uτ + J.mulVec ξτ) =
        (covEnd n Γr J D).mulVec uτ + J.mulVec (covMat n Γr uτ ξτ) := by
      simp only [covMat, covEnd, Matrix.add_mulVec, Matrix.sub_mulVec,
        Matrix.mulVec_add, Matrix.mulVec_mulVec]
      abel
    refine ⟨hLeibniz, ?_⟩
    rw [hLeibniz]
    congr 1
    abel

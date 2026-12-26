import OMAReductions.R_mo_281490_R1

-- Credit: @bigdegenenergy.

section

open scoped ContDiff
open OMA.S_mo_281490 (E partialDir christoffel ricci)

variable {n : ℕ} (a : Fin n → ℝ → ℝ) (x : E n)

private theorem coordPartial (b : ℝ → ℝ) (k i : Fin n) (hb : DifferentiableAt ℝ b (x i)) :
    partialDir k (fun y => b (y i)) x = if k = i then deriv b (x i) else 0 := by
  let P : E n →L[ℝ] ℝ := EuclideanSpace.proj i
  have h := hb.hasDerivAt.comp_hasFDerivAt x P.hasFDerivAt
  change fderiv ℝ (b ∘ P) x _ = _
  rw [h.fderiv]
  simp [P, eq_comm]

private theorem diagPartial (ha : ∀ i, Differentiable ℝ (a i)) (k i j : Fin n) :
    partialDir k (fun y => if i = j then a i (y i) else 0) x =
      if i = j ∧ k = i then deriv (a i) (x i) else 0 := by
  have := coordPartial x (a i) k i (ha i (x i))
  by_cases i = j <;> simp_all [partialDir]

private noncomputable def profile (k : Fin n) (u : ℝ) :=
  1 / 2 * ((a k u)⁻¹ * deriv (a k) u)

-- The only potentially nonzero Christoffel symbols have all three indices equal.
private theorem christoffelDiag (ha : ∀ i, Differentiable ℝ (a i)) (hp : ∀ i u, 0 < a i u)
    (k i j : Fin n) :
    christoffel (fun y => Matrix.diagonal (fun l => a l (y l))) x k i j =
      if k = i ∧ k = j then profile a k (x k) else 0 := by
  have hinv : (Matrix.diagonal (fun l => a l (x l)))⁻¹ =
      Matrix.diagonal (fun l => (a l (x l))⁻¹) :=
    Matrix.inv_eq_left_inv (by simp [(hp _ _).ne'])
  simp [christoffel, hinv, Matrix.diagonal_apply, diagPartial a x ha, ite_mul]
  by_cases k = i <;> by_cases k = j <;> by_cases i = j <;> simp_all [profile, ne_comm]

private theorem ricciDiag (ha : ∀ i, ContDiff ℝ ∞ (a i)) (hp : ∀ i u, 0 < a i u) (i j : Fin n) :
    ricci (fun y => Matrix.diagonal (fun l => a l (y l))) x i j = 0 := by
  have hd : ∀ i, Differentiable ℝ (a i) := fun i => (ha i).differentiable (by simp)
  simp only [ricci, christoffelDiag a _ hd hp, eq_self, true_and, and_true, sub_add_eq_add_sub,
    sub_sub, sub_eq_zero]
  congr 1 <;> refine Finset.sum_congr rfl fun k _ => ?_
  · have := coordPartial x (profile a k) j k ((differentiableAt_const _).mul
      (((hd k _).inv (hp k _).ne').mul ((contDiff_infty.mp (ha k) 2).differentiable_deriv_two _)))
    by_cases k = i <;> by_cases k = j <;> simp_all [partialDir, eq_comm]
  · refine Finset.sum_congr rfl fun l _ => ?_
    by_cases k = l <;> by_cases k = j <;> simp_all

end

theorem OMA.solution : OMA.R_mo_281490_R1.H1 := by
  intro n T _ g hsep he t ht x
  ext i j
  simpa [sub_eq_zero] using norm_image_sub_le_of_norm_deriv_le_segment' (f := fun r => g r x i j)
    (fun s hs => by
      have ⟨a, ha, hp, hg⟩ := hsep s hs
      simpa [funext hg, ricciDiag a x ha hp] using he s hs x i j) (fun _ _ => norm_zero.le) t ht

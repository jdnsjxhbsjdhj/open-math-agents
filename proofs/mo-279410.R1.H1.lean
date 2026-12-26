import OMAReductions.R_mo_279410_R1

-- Credit: @chaselario
section
open OMA.S_mo_279410

private noncomputable def wm (A : ℝ → ℝ) (x : Point 4) : Matrix (Fin 4) (Fin 4) ℝ :=
  !![1, 0, 0, 0;
    0, A (x 0) * (1 + x 2 ^ 2), 0, -(A (x 0) * x 2);
    0, 0, A (x 0), 0;
    0, -(A (x 0) * x 2), 0, A (x 0)]

set_option maxHeartbeats 1000000 in
private theorem wm_ricDiff (A : ℝ → ℝ) (hA : Differentiable ℝ A) (hp : ∀ t, A t ≠ 0) :
    ¬EinsteinMetric (wm A) := by
  -- the Christoffel symbols with a middle index 2 or 3
  have hC (x : Point 4) l j :
      christoffel (wm A) x l 2 j = !![0, 0, -deriv A (x 0) / 2, 0;
        0, x 2 / 2, 0, -1/2;
        deriv A (x 0) / (2 * A (x 0)), 0, 0, 0;
        0, (x 2 ^ 2 - 1)/2, 0, -(x 2 / 2)] l j ∧
      christoffel (wm A) x l 3 j = !![0, deriv A (x 0) * x 2 / 2, 0, -deriv A (x 0) / 2;
        0, 0, -1/2, 0;
        0, 1/2, 0, 0;
        deriv A (x 0) / (2 * A (x 0)), 0, -(x 2 / 2), 0] l j := by
    have h0 := hp (x 0)
    have ha := (hA (x 0)).hasDerivAt.comp_hasFDerivAt x
      (hasFDerivAt_apply (𝕜 := ℝ) (0 : Fin 4) x)
    change HasFDerivAt (A <| · 0) _ x at ha
    have hy := hasFDerivAt_apply (𝕜 := ℝ) 2 x
    -- the derivatives of the metric coefficients
    have hd i j k : partialAt (fun y => wm A y j k) x i =
        (let b := if i = 0 then deriv A (x 0) else 0
         let e : ℝ := if i = 2 then 1 else 0
         !![0, 0, 0, 0;
          0, b * (1 + x 2 ^ 2) + A (x 0) * (2 * x 2 * e), 0, -(b * x 2 + A (x 0) * e);
          0, 0, b, 0;
          0, -(b * x 2 + A (x 0) * e), 0, b]) j k := by
      fin_cases i <;> fin_cases j <;> fin_cases k <;>
        simp [wm, partialAt, ha.fderiv, (ha.fun_mul ((hy.pow 2).const_add 1)).fderiv,
          (ha.fun_mul hy).fderiv] <;> ring
    have hi : (wm A x)⁻¹ = !![1, 0, 0, 0;
        0, 1 / A (x 0), 0, x 2 / A (x 0);
        0, 0, 1 / A (x 0), 0;
        0, x 2 / A (x 0), 0, (1 + x 2 ^ 2) / A (x 0)] := by
      apply Matrix.inv_eq_right_inv
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [wm, Matrix.mul_apply, Fin.sum_univ_four] <;>
        field_simp [h0] <;> ring
    constructor <;> fin_cases l <;> fin_cases j <;>
      simp [christoffel, hi, hd, Fin.sum_univ_four] <;>
      field_simp [h0] <;> ring
  -- symmetry in the two lower indices
  have hs j x l i :
      christoffel (wm A) x l i j = christoffel (wm A) x l j i := by
    fin_cases i <;> fin_cases j <;> simp only [christoffel, add_comm] <;> rfl
  rintro ⟨-, -, c, hc⟩
  -- `wm A 0 2 2 = wm A 0 3 3`, while the Ricci components differ by `-1`
  suffices c * wm A 0 2 2 - c * wm A 0 3 3 = -1 by simp [wm] at this
  simp_rw [← hc, curvatureComponent, Fin.sum_univ_four, hC, hs 2, hs 3, hC]
  simp [partialAt]
  ring

theorem OMA.solution : OMA.R_mo_279410_R1.H1 := by
  rintro g f T - - hf hp hg
  obtain rfl : g = wm (f · ^ 2) := funext hg
  exact wm_ricDiff _ ((hf.differentiable (by simp)).fun_pow 2) fun t => (pow_pos (hp t) 2).ne'

end

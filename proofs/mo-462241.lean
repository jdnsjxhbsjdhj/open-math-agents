import OMAStatements.S_mo_462241
import Mathlib

-- Problem: mo-462241
-- Upstream: https://mathoverflow.net/questions/462241
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



open OMA.S_mo_462241

theorem OMA.solution : type_of% @OMA.S_mo_462241.main := by
  intro d ε he z
  have hn : 0 ≤ eucNormSq z :=
    Finset.sum_nonneg (s := Finset.univ) fun i _ => mul_self_nonneg (z i)
  have hp : 0 < eucNormSq z + ε ^ 2 := by positivity
  have hr : 0 < regNorm ε z := Real.sqrt_pos.2 hp
  have hl : Real.sqrt (eucNormSq z) ≤ regNorm ε z :=
    Real.sqrt_le_sqrt (le_add_of_nonneg_right (sq_nonneg ε))
  have hg (x v : Fin d → ℝ) :
      eucInner (gradRegNorm ε x) v = eucInner x v / regNorm ε x := by
    unfold eucInner gradRegNorm
    rw [Finset.sum_div]
    exact Finset.sum_congr rfl fun i _ => div_mul_eq_mul_div _ _ _
  have hb (v : Fin d → ℝ) : hessRegNorm ε z v ≤ eucNormSq v / regNorm ε z := by
    unfold hessRegNorm
    field_simp
    nlinarith [sq_nonneg (eucInner z v)]
  refine ⟨hl, ?_, ?_, ?_⟩
  · apply Real.sqrt_le_iff.mpr
    refine ⟨by positivity, ?_⟩
    nlinarith [Real.sq_sqrt hn, mul_nonneg (Real.sqrt_nonneg (eucNormSq z)) he.le]
  · intro v
    let x := fun (t : ℝ) (i : Fin d) => z i + t * v i
    have hx : x 0 = z := by ext i; simp [x]
    have hd (i : Fin d) : HasDerivAt (fun t => x t i) (v i) 0 := by
      simpa [x] using (((hasDerivAt_id' (0 : ℝ)).mul_const (v i)).const_add (z i))
    have hs : HasDerivAt (fun t => eucNormSq (x t)) (2 * eucInner z v) 0 := by
      unfold eucNormSq eucInner
      rw [Finset.mul_sum]
      apply HasDerivAt.fun_sum
      intro i _
      convert (hd i).fun_mul (hd i) using 1 <;> try rfl
      rw [hx]
      ring
    have hf : HasDerivAt (fun t => regNorm ε (x t)) (eucInner z v / regNorm ε z) 0 := by
      have h := (hs.add_const (ε ^ 2)).sqrt (by simpa only [hx] using hp.ne')
      simp only [hx, mul_div_mul_left _ _ (two_ne_zero : (2 : ℝ) ≠ 0)] at h
      exact h
    refine ⟨by rw [hg]; exact hf, ?_, hb v⟩
    have hi : HasDerivAt (fun t => eucInner (x t) v) (eucNormSq v) 0 := by
      exact HasDerivAt.fun_sum (u := Finset.univ) fun i _ => (hd i).mul_const (v i)
    simp_rw [hg]
    have h := hi.div hf (by simpa only [hx] using hr.ne')
    simp only [hx] at h
    convert h using 1 <;> try rfl
    unfold hessRegNorm
    field_simp
  · intro b σ ρ hρ h
    rw [hg]
    have hh := Finset.sum_le_sum (s := Finset.univ) fun j _ => hb (σ j)
    rw [← Finset.sum_div] at hh
    have hu := h.trans (mul_le_mul_of_nonneg_right hl hρ)
    apply le_trans (add_le_add (le_refl _) (mul_le_mul_of_nonneg_left hh (by norm_num : (0 : ℝ) ≤ 1 / 2)))
    field_simp
    linarith

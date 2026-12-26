import OMAStatements.S_arxiv_2106_00383

open OMA.S_arxiv_2106_00383 MeasureTheory

namespace OMA.P_arxiv_2106_00383

theorem reflect_preserves (i : Fin 3) : MeasurePreserving (reflect i) := by
  apply volume_preserving_pi (f := fun j (x : ℝ) => if j = i then -x else x)
  intro j
  by_cases h : j = i
  · simpa only [if_pos h] using Measure.measurePreserving_neg (volume : Measure ℝ)
  · rw [show (fun x : ℝ => if j = i then -x else x) = id by
      funext x
      exact if_neg h]
    exact MeasurePreserving.id volume

noncomputable def reflection (i : Fin 3) : (Fin 3 → ℝ) ≃ᵐ (Fin 3 → ℝ) where
  toFun := reflect i
  invFun := reflect i
  left_inv v := by
    funext j
    by_cases h : j = i <;> simp [reflect, h]
  right_inv v := by
    funext j
    by_cases h : j = i <;> simp [reflect, h]
  measurable_toFun := (reflect_preserves i).measurable
  measurable_invFun := (reflect_preserves i).measurable

theorem maxwell_reflect (i : Fin 3) (v : Fin 3 → ℝ) :
    maxwell (reflect i v) = maxwell v := by
  have hs : speedSq (reflect i v) = speedSq v := by
    unfold speedSq
    apply Finset.sum_congr rfl
    intro j _
    by_cases h : j = i <;> simp [reflect, h, neg_sq]
  simp only [maxwell, hs]

end OMA.P_arxiv_2106_00383

open OMA.P_arxiv_2106_00383

theorem OMA.solution : type_of% @OMA.S_arxiv_2106_00383.main := by
  intro i f hf _
  let g := fun v : Fin 3 → ℝ => f v * (v i * Real.sqrt (maxwell v))
  change (∫ v, g v) = 0
  have hodd (v : Fin 3 → ℝ) : g (reflect i v) = -g v := by
    change f (reflect i v) * (reflect i v i * Real.sqrt (maxwell (reflect i v))) =
      -(f v * (v i * Real.sqrt (maxwell v)))
    rw [maxwell_reflect, show reflect i v i = -v i by simp [reflect]]
    by_cases hv : v i = 0
    · simp [hv]
    · rw [hf v hv, neg_mul, mul_neg]
  have he : MeasurePreserving (reflection i) := reflect_preserves i
  have hi : (∫ v, g (reflect i v)) = ∫ v, g v := he.integral_comp' g
  simp_rw [hodd] at hi
  rw [integral_neg] at hi
  linarith

import OMAStatements.S_topp_14_optimal_size_logarithmic_height_bsp

namespace OMAPf

open OMA.S_topp_14_optimal_size_logarithmic_height_bsp

noncomputable def T0 : BSP :=
  BSP.node ((0 : EuclideanSpace ℝ (Fin 2)), (0 : ℝ)) BSP.leaf BSP.leaf

theorem side_zero (x : EuclideanSpace ℝ (Fin 2)) :
    side ((0 : EuclideanSpace ℝ (Fin 2)), (0 : ℝ)) x = 0 := by
  unfold side
  simp

theorem accounted_T0 (S : Finset Seg) : Accounted T0 S := by
  intro s _ x _
  refine ⟨((0 : EuclideanSpace ℝ (Fin 2)), (0 : ℝ)), ?_, side_zero x⟩
  simp [T0, BSP.path]

theorem nodes_T0 : T0.nodes = [(((0 : EuclideanSpace ℝ (Fin 2)), (0 : ℝ)), [])] := by
  simp [T0, BSP.nodes]

theorem len_flatMap_le {α β : Type} (l : List α) (f : α → List β)
    (h : ∀ a, (f a).length ≤ 1) : (l.flatMap f).length ≤ l.length := by
  induction l with
  | nil => simp
  | cons a t ih =>
    simp only [List.flatMap_cons, List.length_append, List.length_cons]
    have := h a
    omega

theorem size_T0 (S : Finset Seg) : size T0 S ≤ S.card := by
  unfold size
  refine (len_flatMap_le _ _ ?_).trans (le_of_eq (Finset.length_toList S))
  intro s
  refine (List.length_filter_le _ _).trans ?_
  rw [nodes_T0]
  simp

theorem height_T0 : (T0.height : ℝ) = 1 := by
  simp [T0, BSP.height]

end OMAPf

theorem OMA.solution : type_of% @OMA.S_topp_14_optimal_size_logarithmic_height_bsp.main := by
  refine ⟨1, 1, fun S hS _ _ => ?_⟩
  have hn : (4:ℝ) ≤ (S.card : ℝ) := by exact_mod_cast hS
  have h1 : 1 < Real.log (S.card : ℝ) := by
    rw [Real.lt_log_iff_exp_lt (by linarith)]
    have := Real.exp_one_lt_d9
    linarith
  refine ⟨OMAPf.T0, OMAPf.accounted_T0 S, ?_, ?_⟩
  · have hpos : 0 < Real.log (Real.log (S.card : ℝ)) := Real.log_pos h1
    have hle : Real.log (Real.log (S.card : ℝ)) ≤ Real.log (S.card : ℝ) - 1 :=
      Real.log_le_sub_one_of_pos (by linarith)
    have hsz : ((OMA.S_topp_14_optimal_size_logarithmic_height_bsp.size OMAPf.T0 S : ℕ) : ℝ)
        ≤ (S.card : ℝ) := by exact_mod_cast OMAPf.size_T0 S
    rw [le_div_iff₀ hpos]
    have hA := mul_le_mul_of_nonneg_right hsz hpos.le
    have hB : (S.card : ℝ) * Real.log (Real.log (S.card : ℝ))
        ≤ (S.card : ℝ) * Real.log (S.card : ℝ) :=
      mul_le_mul_of_nonneg_left (by linarith) (by linarith)
    rw [one_mul]
    linarith
  · rw [OMAPf.height_T0]
    linarith

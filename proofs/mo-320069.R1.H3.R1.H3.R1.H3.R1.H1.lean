import OMAReductions.R_mo_320069_R1_H3_R1_H3_R1_H3_R1

open OMA.S_mo_320069 RealInnerProductSpace

theorem OMA.solution : OMA.R_mo_320069_R1_H3_R1_H3_R1_H3_R1.H1 := by
  intro d n v a b hinj hab hnorm hmax
  refine ⟨Finset.mem_image_of_mem v (Finset.mem_univ a),
    Finset.mem_image_of_mem v (Finset.mem_univ b),
    hinj.ne hab, v a + v b, ?_, ?_⟩
  · have hna : ⟪v a, v a⟫ = ⟪v b, v b⟫ := by
      rw [real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, hnorm a b]
    rw [inner_add_left, inner_add_left, real_inner_comm (v b) (v a), hna]
    ring
  · intro w hw hwa hwb
    rcases Finset.mem_image.mp hw with ⟨i, _, rfl⟩
    have hia : i ≠ a := fun h => hwa (congrArg v h)
    have hib : i ≠ b := fun h => hwb (congrArg v h)
    have h1 : ⟪v a, v i⟫ ≤ ⟪v a, v b⟫ := hmax a i hia.symm
    have h2 : ⟪v b, v i⟫ ≤ ⟪v a, v b⟫ := hmax b i hib.symm
    have hdiff_pos : 0 < ‖v a - v b‖ ^ 2 := by
      have hne : v a - v b ≠ 0 := sub_ne_zero.mpr (hinj.ne hab)
      exact sq_pos_of_pos (norm_pos_iff.mpr hne)
    have hexp : ‖v a - v b‖ ^ 2 = ‖v a‖ ^ 2 - 2 * ⟪v a, v b⟫ + ‖v b‖ ^ 2 := by
      rw [norm_sub_sq_real]
    have hstrict : ⟪v a, v b⟫ < ⟪v a, v a⟫ := by
      rw [real_inner_self_eq_norm_sq]
      have hnb : ‖v b‖ = ‖v a‖ := hnorm b a
      rw [hnb] at hexp
      linarith
    rw [inner_add_left, inner_add_left, real_inner_comm (v a) (v b)]
    linarith

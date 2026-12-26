import OMAStatements.S_mo_292326

open OMA.S_mo_292326

theorem OMA.solution : type_of% @OMA.S_mo_292326.main := by
  constructor
  · intro q w1 w2 n α β hq
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro hα hβ
      unfold IsPure at *
      rw [norm_mul, hα, hβ, ← Real.rpow_add hq]
      push_cast
      congr 1
      ring
    · intro hα
      unfold IsPure at *
      rw [norm_inv, hα, ← Real.rpow_neg hq.le]
      push_cast
      congr 1
      ring
    · unfold IsPure
      rw [norm_zpow, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hq,
        ← Real.rpow_intCast]
      push_cast
      congr 1
      ring
    · intro hα a b ha hb hq1
      unfold IsPure at hα
      unfold IsMixed
      rw [hα]
      constructor <;> apply Real.rpow_le_rpow_of_exponent_le hq1.le
      · exact div_le_div_of_nonneg_right (by exact_mod_cast ha) (by norm_num)
      · exact div_le_div_of_nonneg_right (by exact_mod_cast hb) (by norm_num)
  · intro K A B C _ _ _ _ _ _ _ _ _ _ f g TA TB TC hf hg hex hA hC
    constructor
    · have hr := LinearMap.finrank_range_add_finrank_ker g
      rw [LinearMap.range_eq_top.mpr hg, finrank_top, ← hex,
        LinearMap.finrank_range_of_inj hf] at hr
      omega
    · intro μ b hb he
      by_cases hz : g b = 0
      · have hbker : b ∈ LinearMap.ker g := hz
        rw [← hex] at hbker
        obtain ⟨a, rfl⟩ := hbker
        left
        refine ⟨a, ?_, hf ?_⟩
        · rintro rfl
          exact hb (map_zero f)
        · rw [← hA, map_smul, he]
      · right
        exact ⟨g b, hz, by rw [← hC, he, map_smul]⟩

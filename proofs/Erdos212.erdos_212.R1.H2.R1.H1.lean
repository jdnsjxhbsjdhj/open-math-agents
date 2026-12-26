import OMAReductions.R_Erdos212_erdos_212_R1_H2_R1

theorem OMA.solution : OMA.R_Erdos212_erdos_212_R1_H2_R1.H1 := by
  letI : Nonempty {r : ℚ // 0 < r} := ⟨⟨1, by norm_num⟩⟩
  obtain ⟨f, hf⟩ := exists_surjective_nat (ℚ × ℚ × {r : ℚ // 0 < r})
  refine ⟨fun i => ((f i).1, (f i).2.1),
    fun i => ((f i).1 + (f i).2.2.val, (f i).2.1 + (f i).2.2.val), ?_, ?_⟩
  · intro i
    exact ⟨lt_add_of_pos_right _ (f i).2.2.property,
      lt_add_of_pos_right _ (f i).2.2.property⟩
  intro p q k hk
  have hk0 : 0 < k := hk
  obtain ⟨i, hi⟩ := hf (p, q, ⟨1 / (2 * (k : ℚ)), by positivity⟩)
  refine ⟨i, ?_⟩
  simp only [hi, Rat.cast_add, Rat.cast_div, Rat.cast_one, Rat.cast_mul,
    Rat.cast_ofNat, Rat.cast_natCast]
  intro x y hx hx' hy hy'
  have hkR : 0 < (k : ℝ) := by exact_mod_cast hk0
  refine lt_of_le_of_lt (add_le_add
    (pow_le_pow_left₀ (sub_nonneg.mpr hx) (sub_le_iff_le_add'.mpr hx') 2)
    (pow_le_pow_left₀ (sub_nonneg.mpr hy) (sub_le_iff_le_add'.mpr hy') 2)) ?_
  field_simp
  norm_num

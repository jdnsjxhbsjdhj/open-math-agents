import OMAStatements.S_mo_82424

open OMA.S_mo_82424 Matrix

theorem OMA.solution : type_of% @OMA.S_mo_82424.main := by
  intro K _ Γ _ v
  constructor
  · intro g hg
    have hg' : g 0 0 * g 1 1 - g 0 1 * g 1 0 = 1 := by rw [det_fin_two] at hg; exact hg
    by_cases h : v (g 0 1) ≤ v (g 1 1)
    · have hd : g 1 1 ≠ 0 := by
        intro hd
        rw [hd, map_zero] at h
        have hb : g 0 1 = 0 := (Valuation.zero_iff v).1 (le_antisymm h zero_le')
        rw [hb, hd] at hg'
        simp at hg'
      refine ⟨false, g 1 1, !![1, g 0 1 / g 1 1; 0, 1],
        !![1, 0; g 1 0 / g 1 1, 1], hd, ?_, ?_, ?_⟩
      · refine ⟨by simp [det_fin_two], by simp, ?_, by simp, by simp⟩
        show v (g 0 1 / g 1 1) ≤ 1
        rw [map_div₀]
        exact div_le_one_of_le₀ h zero_le'
      · exact ⟨rfl, rfl, rfl⟩
      · have h00 : g 0 0 = (g 1 1)⁻¹ + g 0 1 / g 1 1 * g 1 1 * (g 1 0 / g 1 1) := by
          field_simp
          linear_combination hg'
        ext a b
        fin_cases a <;> fin_cases b <;>
          simp [weylRep, Matrix.mul_apply, Fin.sum_univ_two]
        · exact h00
        · field_simp
        · field_simp
    · rw [not_le] at h
      have hb : g 0 1 ≠ 0 := by
        intro hb
        rw [hb, map_zero] at h
        exact not_lt_of_ge zero_le' h
      refine ⟨true, g 0 1, !![1, 0; g 1 1 / g 0 1, 1],
        !![1, 0; g 0 0 / g 0 1, 1], hb, ?_, ?_, ?_⟩
      · refine ⟨by simp [det_fin_two], by simp, by simp, ?_, by simp⟩
        show v (g 1 1 / g 0 1) < 1
        rw [map_div₀, div_lt_one₀ (zero_lt_iff.2 ((Valuation.ne_zero_iff v).2 hb))]
        exact h
      · exact ⟨rfl, rfl, rfl⟩
      · have h10 : g 1 0 = g 1 1 / g 0 1 * g 0 1 * (g 0 0 / g 0 1) + -(g 0 1)⁻¹ := by
          field_simp
          linear_combination -hg'
        ext a b
        fin_cases a <;> fin_cases b <;>
          simp [weylRep, Matrix.mul_apply, Fin.sum_univ_two]
        · field_simp
        · exact h10.trans (add_comm _ _)
        · field_simp
  · intro s s' t t' i i' n n' ht ht' hi hi' hn hn' heq
    have unit : ∀ j : Matrix (Fin 2) (Fin 2) K, Iwahori v j → v (j 0 0) = 1 ∧ v (j 1 1) = 1 := by
      rintro j ⟨hdet, h00, h01, h10, h11⟩
      rw [det_fin_two] at hdet
      have hlt : v (j 0 1 * j 1 0) < 1 := by
        rw [map_mul]
        exact lt_of_le_of_lt (mul_le_of_le_one_left' h01) h10
      have : j 0 0 * j 1 1 = 1 + j 0 1 * j 1 0 := by linear_combination hdet
      have h1 : v (j 0 0 * j 1 1) = 1 := by
        rw [this, Valuation.map_one_add_of_lt v hlt]
      rw [map_mul] at h1
      constructor
      · refine le_antisymm h00 ?_
        rw [← h1]
        exact mul_le_of_le_one_right' h11
      · refine le_antisymm h11 ?_
        rw [← h1]
        exact mul_le_of_le_one_left' h00
    have col : ∀ (b : Bool) (u : K) (j m : Matrix (Fin 2) (Fin 2) K), u ≠ 0 → Iwahori v j →
        LowerUnipotent m →
        let p := (j * weylRep b u * m) 0 1
        let q := (j * weylRep b u * m) 1 1
        (b = false → v p ≤ v u ∧ v q = v u) ∧ (b = true → v p = v u ∧ v q < v u) := by
      intro b u j m hu hj hm
      obtain ⟨h1, h2⟩ := unit j hj
      obtain ⟨_, _, h01, h10, _⟩ := hj
      obtain ⟨_, m01, m11⟩ := hm
      intro p q
      constructor
      · rintro rfl
        have hp : p = j 0 1 * u := by
          simp [p, weylRep, Matrix.mul_apply, Fin.sum_univ_two, m01, m11]
        have hq : q = j 1 1 * u := by
          simp [q, weylRep, Matrix.mul_apply, Fin.sum_univ_two, m01, m11]
        rw [hp, hq, map_mul, map_mul, h2, one_mul]
        exact ⟨mul_le_of_le_one_left' h01, rfl⟩
      · rintro rfl
        have hp : p = j 0 0 * u := by
          simp [p, weylRep, Matrix.mul_apply, Fin.sum_univ_two, m01, m11]
        have hq : q = j 1 0 * u := by
          simp [q, weylRep, Matrix.mul_apply, Fin.sum_univ_two, m01, m11]
        rw [hp, hq, map_mul, map_mul, h1, one_mul]
        refine ⟨rfl, ?_⟩
        have hpos : 0 < v u := zero_lt_iff.2 ((Valuation.ne_zero_iff v).2 hu)
        calc v (j 1 0) * v u < 1 * v u := mul_lt_mul_of_pos_right h10 hpos
          _ = v u := one_mul _
    have c := col s t i n ht hi hn
    have c' := col s' t' i' n' ht' hi' hn'
    simp only at c c'
    rw [heq] at c
    cases s <;> cases s'
    · exact ⟨rfl, ((c.1 rfl).2).symm.trans (c'.1 rfl).2⟩
    · exfalso
      obtain ⟨a1, a2⟩ := c.1 rfl
      obtain ⟨b1, b2⟩ := c'.2 rfl
      rw [a2] at b2
      rw [b1] at a1
      exact not_lt_of_ge a1 b2
    · exfalso
      obtain ⟨a1, a2⟩ := c.2 rfl
      obtain ⟨b1, b2⟩ := c'.1 rfl
      rw [b2] at a2
      rw [a1] at b1
      exact not_lt_of_ge b1 a2
    · exact ⟨rfl, ((c.2 rfl).1).symm.trans (c'.2 rfl).1⟩

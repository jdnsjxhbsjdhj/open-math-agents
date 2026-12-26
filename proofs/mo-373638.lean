import OMAStatements.S_mo_373638

open OMA.S_mo_373638

namespace OMA.P373638

theorem dec_iff (g : ℕ) (hg : 2 ≤ g) : (∃ b : ℚ, 0 < b ∧ Decomp g b canon) ↔ 24 ≤ g := by
  have hg' : (2 : ℚ) ≤ g := by exact_mod_cast hg
  constructor
  · rintro ⟨b, hb, a, ha, hlam, hdel⟩
    have h0 := hdel 0 (Nat.zero_le _)
    simp only [canon, bn, if_true] at hlam h0
    norm_num at h0
    by_contra hlt
    have hlt' : (g : ℚ) ≤ 23 := by exact_mod_cast (by omega : g ≤ 23)
    nlinarith
  · intro h24
    have h24' : (24 : ℚ) ≤ g := by exact_mod_cast h24
    refine ⟨((g : ℚ) - 23) / ((g : ℚ) + 1), by apply div_pos <;> linarith, 12 / ((g : ℚ) + 1),
      by positivity, ?_, ?_⟩
    · simp only [canon, bn]
      field_simp
      ring
    · intro i hi
      have h2i : 2 * i ≤ g := by omega
      have h2i' : 2 * (i : ℚ) ≤ g := by exact_mod_cast h2i
      have hpos : (0 : ℚ) < (g : ℚ) + 1 := by linarith
      rcases Nat.eq_zero_or_pos i with rfl | hi0
      · simp only [canon, bn]
        norm_num
        field_simp
        linarith
      · have hi1 : (1 : ℚ) ≤ i := by exact_mod_cast hi0
        have hne : i ≠ 0 := by omega
        simp only [canon, bn, hne, if_false]
        have key : (g : ℚ) - 1 ≤ (i : ℚ) * ((g : ℚ) - i) := by nlinarith
        have h3 : (3 : ℚ) * ((g : ℚ) + 1) ≤ 12 * ((i : ℚ) * ((g : ℚ) - i)) := by nlinarith
        have h4 : (3 : ℚ) ≤ 12 / ((g : ℚ) + 1) * ((i : ℚ) * ((g : ℚ) - i)) := by
          rw [div_mul_eq_mul_div, le_div_iff₀ hpos]
          linarith
        split_ifs <;> linarith

theorem dec23 : Decomp 23 0 canon := by
  refine ⟨1 / 2, by norm_num, ?_, ?_⟩
  · simp only [canon, bn]; norm_num
  · intro i hi
    have hi' : i ≤ 11 := by omega
    interval_cases i <;> simp [canon, bn] <;> norm_num

end OMA.P373638

open OMA.P373638 in
theorem OMA.solution : type_of% @OMA.S_mo_373638.main := by
  refine ⟨dec_iff, dec23, ?_⟩
  intro s b hs hb
  refine ⟨by linarith, by simp [canon], by simp [canon], ?_⟩
  intro i hi
  have := hb i hi
  simp only [canon]
  split_ifs <;> linarith

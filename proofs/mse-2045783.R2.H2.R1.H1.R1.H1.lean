import OMAReductions.R_mse_2045783_R2_H2_R1_H1_R1

-- Step mse-2045783.R2.H2.R1.H1.R1.H1: hypothesis H1 of reduction mse-2045783.R2.H2.R1.H1.R1
-- Credit: @<handle>
-- H1 := ∀ n : ℕ, 1 < n → n ≤ 301 → Odd n → 3 ∣ n → n % 9 = 3 →     (∀ p : ℕ, p.Prime → p ∣ n →       (p - 1) ∣ (n - 1) ∧ Nat.ModEq p (n / p) 1) →     n.Prime

theorem OMA.solution : OMA.R_mse_2045783_R2_H2_R1_H1_R1.H1 := by
  intro n h1 h2 hodd h3 h9 hall
  obtain ⟨k, rfl⟩ := hodd
  obtain ⟨j, hj⟩ : ∃ j, 2 * k + 1 = 18 * j + 3 := ⟨(2 * k + 1) / 18, by omega⟩
  rw [hj] at hall ⊢
  have hj' : j ≤ 16 := by omega
  interval_cases j
  · norm_num
  · exact absurd (hall 7 (by norm_num) (by norm_num)).1 (by norm_num)
  · exact absurd (hall 13 (by norm_num) (by norm_num)).1 (by norm_num)
  · exact absurd (hall 19 (by norm_num) (by norm_num)).1 (by norm_num)
  · exact absurd (hall 5 (by norm_num) (by norm_num)).1 (by norm_num)
  · exact absurd (hall 31 (by norm_num) (by norm_num)).1 (by norm_num)
  · exact absurd (hall 37 (by norm_num) (by norm_num)).1 (by norm_num)
  · exact absurd (hall 43 (by norm_num) (by norm_num)).1 (by norm_num)
  · exact absurd (hall 7 (by norm_num) (by norm_num)).1 (by norm_num)
  · exact absurd (hall 11 (by norm_num) (by norm_num)).1 (by norm_num)
  · exact absurd (hall 61 (by norm_num) (by norm_num)).1 (by norm_num)
  · exact absurd (hall 67 (by norm_num) (by norm_num)).1 (by norm_num)
  · exact absurd (hall 73 (by norm_num) (by norm_num)).1 (by norm_num)
  · exact absurd (hall 79 (by norm_num) (by norm_num)).1 (by norm_num)
  · exact absurd (hall 5 (by norm_num) (by norm_num)).1 (by norm_num)
  · exact absurd (hall 7 (by norm_num) (by norm_num)).1 (by norm_num)
  · exact absurd (hall 97 (by norm_num) (by norm_num)).1 (by norm_num)

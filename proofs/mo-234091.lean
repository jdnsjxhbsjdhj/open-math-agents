import OMAStatements.S_mo_234091

namespace OMA.S_mo_234091


noncomputable def fEx : ℤ →₀ ℂ := Finsupp.single (-1) 1 + Finsupp.single 1 (1 / 2)

lemma fEx_apply (k : ℤ) : fEx k = (if k = -1 then 1 else 0) + (if k = 1 then 1 / 2 else 0) := by
  simp only [fEx, Finsupp.add_apply, Finsupp.single_apply]
  congr 1 <;> split_ifs <;> simp_all [eq_comm]

theorem main_false : ¬ ((∀ (L : ℂ) (n : ℕ), L ≠ 0 → 0 < n →
      Complex.exp ((-(n : ℂ) / 2 + Complex.log (-1) / L) * L) =
        -((Complex.exp (L / 2) ^ n)⁻¹)) ∧
    (∀ (n : ℕ) (r a : ℂ), 0 < n → r ≠ 0 →
      (∀ m : ℕ, 0 < m → r ^ m ≠ 1) → a ^ 2 = -((r ^ n)⁻¹) →
      ∀ f : ℤ →₀ ℂ, IsNegativeE n r a f →
        HeckeAction a f (fun j => a * f j) ∧ (∀ j : ℤ, f (-j) = f j))) := by
  rintro ⟨-, H⟩
  obtain ⟨a, ha⟩ := IsAlgClosed.exists_pow_nat_eq (-(1 / 2 : ℂ)) (by norm_num : 0 < 2)
  have ha0 : a ≠ 0 := by rintro rfl; norm_num at ha
  have hainv : a⁻¹ = -2 * a := by
    field_simp
    linear_combination (2 : ℂ) * ha
  have hpow : ∀ m : ℕ, 0 < m → (2 : ℂ) ^ m ≠ 1 := by
    intro m hm h
    have : (2 : ℝ) ^ m = 1 := by exact_mod_cast h
    have := one_lt_pow₀ (by norm_num : (1 : ℝ) < 2) hm.ne'
    linarith
  have hE : IsNegativeE 1 2 a fEx := by
    refine ⟨by simp [fEx_apply], ?_, ?_⟩
    · intro j hj
      rw [fEx_apply]
      have h1 : j ≠ -1 := by intro h; subst h; simp at hj
      have h2 : j ≠ 1 := by intro h; subst h; simp at hj
      simp [h1, h2]
    · intro j
      simp only [fEx_apply, hainv]
      rcases (show j = -1 ∨ j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j ≤ -2 ∨ 4 ≤ j by omega) with
        h | h | h | h | h | h | h
      · subst h; norm_num <;> linear_combination (0 : ℂ) * ha
      · subst h; norm_num <;> linear_combination (0 : ℂ) * ha
      · subst h; norm_num <;> linear_combination (0 : ℂ) * ha
      · subst h; norm_num <;> linear_combination (0 : ℂ) * ha
      · subst h; norm_num <;> linear_combination (0 : ℂ) * ha
      · simp [show j - 2 ≠ -1 by omega, show j - 2 ≠ 1 by omega, show -(j - 2) ≠ -1 by omega,
          show -(j - 2) ≠ 1 by omega, show -j ≠ -1 by omega, show -j ≠ 1 by omega,
          show 2 - j ≠ -1 by omega, show 2 - j ≠ 1 by omega, show j ≠ -1 by omega,
          show j ≠ 1 by omega]
      · simp [show j - 2 ≠ -1 by omega, show j - 2 ≠ 1 by omega, show -(j - 2) ≠ -1 by omega,
          show -(j - 2) ≠ 1 by omega, show -j ≠ -1 by omega, show -j ≠ 1 by omega,
          show 2 - j ≠ -1 by omega, show 2 - j ≠ 1 by omega, show j ≠ -1 by omega,
          show j ≠ 1 by omega]
  obtain ⟨-, heven⟩ := H 1 2 a one_pos two_ne_zero hpow (by rw [ha]; norm_num) fEx hE
  have := heven 1
  rw [fEx_apply, fEx_apply] at this
  norm_num at this

end OMA.S_mo_234091

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_234091.main) := OMA.S_mo_234091.main_false

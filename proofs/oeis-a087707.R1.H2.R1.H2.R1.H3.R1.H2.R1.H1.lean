import OMAReductions.R_oeis_a087707_R1_H2_R1_H2_R1_H3_R1_H2_R1

-- Step oeis-a087707.R1.H2.R1.H2.R1.H3.R1.H2.R1.H1: hypothesis H1 of reduction oeis-a087707.R1.H2.R1.H2.R1.H3.R1.H2.R1
-- Credit: @wholien
-- H1 := ∀ n : ℕ, 1 ≤ n → n ≤ 301 → n % 729 ∈ ({404, 422, 431, 443, 503, 515, 524, 542} : Finset ℕ) → n % 9 = 8 →     (∀ j < 9, (fun k : ℕ => (5 * k + 2) / 3)^[j] (n % 19683) % 3 ≠ 0) →     n % 59049 ∉ ({2690, 4049, 4148, 5507, 9251, 10709, 13625, 15083,       20186, 21644, 24488, 25946, 28853, 30311, 31049, 32507,       35414, 35423, 36872, 36881, 39788, 41246, 41984, 43442,       45602, 46349, 47060, 47807, 52163, 53621, 56537, 57995} : Finset ℕ) →     ∃ m : ℕ, (f^[m] (n : ℚ)).den = 1 ∧ (n : ℚ) < f^[m] (n : ℚ)

theorem OMA.solution : OMA.R_oeis_a087707_R1_H2_R1_H2_R1_H3_R1_H2_R1.H1 := by
  intro n _ hn hres
  simp only [Nat.mod_eq_of_lt (show n < 729 by omega), Finset.mem_insert,
    Finset.mem_singleton] at hres
  omega

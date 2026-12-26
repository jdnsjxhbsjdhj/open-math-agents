import OMAStatements.S_mo_108540
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_108540.main := by
  intro K _
  refine ⟨?_, ?_⟩
  · intro p01 p02 p03 p12 p13 p23
    constructor
    · rintro ⟨a0, a1, a2, a3, b0, b1, b2, b3, rfl, rfl, rfl, rfl, rfl, rfl⟩
      ring
    · intro h
      by_cases h1 : p01 = 0
      · subst h1
        by_cases h2 : p02 = 0
        · subst h2
          by_cases h3 : p03 = 0
          · subst h3
            by_cases h4 : p12 = 0
            · subst h4
              by_cases h5 : p13 = 0
              · subst h5
                exact ⟨0, 0, 1, 0, 0, 0, 0, p23, by simp⟩
              · refine ⟨0, 1, p23 / p13, 0, 0, 0, 0, p13, ?_⟩
                simp [h5]
            · refine ⟨0, 1, 0, -p23 / p12, 0, 0, p12, p13, ?_⟩
              simp [h4]
          · have h4 : p12 = 0 := by simpa [h3] using h
            subst h4
            refine ⟨1, p13 / p03, p23 / p03, 0, 0, 0, 0, p03, ?_⟩
            simp [h3]
        · refine ⟨1, p12 / p02, 0, -p23 / p02, 0, 0, p02, p03, by ring, by ring, by ring, ?_, ?_, ?_⟩
          · field_simp; ring
          · field_simp; linear_combination -h
          · field_simp; ring
      · refine ⟨1, 0, -p12 / p01, -p13 / p01, 0, p01, p02, p03, by ring, by ring, by ring, ?_, ?_, ?_⟩
        · field_simp; ring
        · field_simp; ring
        · field_simp; linear_combination h
  · intro t
    have e1 := Nat.descFactorial_eq_factorial_mul_choose (t + 5) 5
    have e2 := Nat.descFactorial_eq_factorial_mul_choose (t + 3) 5
    have f : Nat.factorial 5 = 120 := rfl
    rw [f] at e1 e2
    rw [← e1, ← e2]
    rcases t with _ | t
    · decide
    · simp only [Nat.descFactorial_succ, Nat.descFactorial_zero]
      have s1 : t + 1 + 3 - 4 = t := by omega
      have s2 : t + 1 + 3 - 3 = t + 1 := by omega
      have s3 : t + 1 + 3 - 2 = t + 2 := by omega
      have s4 : t + 1 + 3 - 1 = t + 3 := by omega
      have r1 : t + 1 + 5 - 4 = t + 2 := by omega
      have r2 : t + 1 + 5 - 3 = t + 3 := by omega
      have r3 : t + 1 + 5 - 2 = t + 4 := by omega
      have r4 : t + 1 + 5 - 1 = t + 5 := by omega
      rw [s1, s2, s3, s4, r1, r2, r3, r4, Nat.sub_zero, Nat.sub_zero]
      ring

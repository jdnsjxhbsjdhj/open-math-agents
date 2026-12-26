import OMAStatements.S_mo_437318

open OMA.S_mo_437318

theorem OMA.solution : type_of% @OMA.S_mo_437318.main := by
  refine ⟨?_, by norm_num [Nat.choose], ?_⟩
  · intro d hd
    constructor
    · intro h
      have hlt : d < 5 := by
        by_contra hn
        have ha : 4 ≤ d - 1 := by omega
        have hb : 3 ≤ d - 2 := by omega
        have hp : 4 * 3 ≤ (d - 1) * (d - 2) := Nat.mul_le_mul ha hb
        omega
      interval_cases d <;> norm_num at *
    · rintro rfl
      norm_num
  · intro g hg
    omega

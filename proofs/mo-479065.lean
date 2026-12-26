import OMAStatements.S_mo_479065

open CategoryTheory OMA.S_mo_479065

theorem OMA.solution : type_of% @OMA.S_mo_479065.main := by
  intro p n hp he
  constructor
  · rintro ⟨j, _, hj, _⟩
    omega
  · intro h
    have hj : n / 2 ≤ n := by omega
    refine ⟨n / 2, hj, by omega, ?_⟩
    intro hd
    have hf : p ∣ n.factorial := by
      rw [← Nat.choose_mul_factorial_mul_factorial hj]
      exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left hd _) _
    have := hp.dvd_factorial.mp hf
    omega

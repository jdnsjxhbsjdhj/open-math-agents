import OMAReductions.R_mo_301039_R2_H2_R1

-- Credit: @sdphadke
set_option maxRecDepth 10000 in
set_option maxHeartbeats 9600000 in
theorem OMA.solution : OMA.R_mo_301039_R2_H2_R1.H1 := by
  intro p hp300 hp hp2 hexcl
  interval_cases p
  · norm_num at hp
  · norm_num at hp
  · exact absurd rfl hp2
  · refine ⟨0, 0, by decide, ?_⟩
    apply orderOf_eq_of_pow_and_pow_div_prime (by norm_num)
    · decide
    · intro q hq hdvd
      have hfact : (3 - 1 : ℕ) = 2 := by norm_num
      rw [hfact] at hdvd
      have hqeq : q = 2 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hdvd)
      subst hqeq
      decide
  · norm_num at hp
  · exact absurd ⟨by norm_num, 2, by norm_num⟩ hexcl
  · norm_num at hp
  · refine ⟨0, 1, by decide, ?_⟩
    apply orderOf_eq_of_pow_and_pow_div_prime (by norm_num)
    · decide
    · intro q hq hdvd
      have hfact : (7 - 1 : ℕ) = 2 * 3 := by norm_num
      rw [hfact] at hdvd
      rcases (Nat.Prime.dvd_mul hq).mp hdvd with hdvd | hdvd
      · -- left
        have hqeq : q = 2 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hdvd)
        subst hqeq
        decide
      · -- right
        have hqeq : q = 3 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hdvd)
        subst hqeq
        decide
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · refine ⟨0, 0, by decide, ?_⟩
    apply orderOf_eq_of_pow_and_pow_div_prime (by norm_num)
    · decide
    · intro q hq hdvd
      have hfact : (11 - 1 : ℕ) = 2 * 5 := by norm_num
      rw [hfact] at hdvd
      rcases (Nat.Prime.dvd_mul hq).mp hdvd with hdvd | hdvd
      · -- left
        have hqeq : q = 2 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hdvd)
        subst hqeq
        decide
      · -- right
        have hqeq : q = 5 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hdvd)
        subst hqeq
        decide
  · norm_num at hp
  · refine ⟨0, 0, by decide, ?_⟩
    apply orderOf_eq_of_pow_and_pow_div_prime (by norm_num)
    · decide
    · intro q hq hdvd
      have hfact : (13 - 1 : ℕ) = 2^2 * 3 := by norm_num
      rw [hfact] at hdvd
      rcases (Nat.Prime.dvd_mul hq).mp hdvd with hdvd | hdvd
      · -- left
        have hqeq : q = 2 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (Nat.Prime.dvd_of_dvd_pow hq hdvd)
        subst hqeq
        decide
      · -- right
        have hqeq : q = 3 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hdvd)
        subst hqeq
        decide
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · exact absurd ⟨by norm_num, 4, by norm_num⟩ hexcl
  · norm_num at hp
  · refine ⟨0, 0, by decide, ?_⟩
    apply orderOf_eq_of_pow_and_pow_div_prime (by norm_num)
    · decide
    · intro q hq hdvd
      have hfact : (19 - 1 : ℕ) = 2 * 3^2 := by norm_num
      rw [hfact] at hdvd
      rcases (Nat.Prime.dvd_mul hq).mp hdvd with hdvd | hdvd
      · -- left
        have hqeq : q = 2 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hdvd)
        subst hqeq
        decide
      · -- right
        have hqeq : q = 3 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (Nat.Prime.dvd_of_dvd_pow hq hdvd)
        subst hqeq
        decide
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · refine ⟨0, 2, by decide, ?_⟩
    apply orderOf_eq_of_pow_and_pow_div_prime (by norm_num)
    · decide
    · intro q hq hdvd
      have hfact : (23 - 1 : ℕ) = 2 * 11 := by norm_num
      rw [hfact] at hdvd
      rcases (Nat.Prime.dvd_mul hq).mp hdvd with hdvd | hdvd
      · -- left
        have hqeq : q = 2 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hdvd)
        subst hqeq
        decide
      · -- right
        have hqeq : q = 11 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hdvd)
        subst hqeq
        decide
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · refine ⟨0, 0, by decide, ?_⟩
    apply orderOf_eq_of_pow_and_pow_div_prime (by norm_num)
    · decide
    · intro q hq hdvd
      have hfact : (29 - 1 : ℕ) = 2^2 * 7 := by norm_num
      rw [hfact] at hdvd
      rcases (Nat.Prime.dvd_mul hq).mp hdvd with hdvd | hdvd
      · -- left
        have hqeq : q = 2 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (Nat.Prime.dvd_of_dvd_pow hq hdvd)
        subst hqeq
        decide
      · -- right
        have hqeq : q = 7 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hdvd)
        subst hqeq
        decide
  · norm_num at hp
  · refine ⟨0, 1, by decide, ?_⟩
    apply orderOf_eq_of_pow_and_pow_div_prime (by norm_num)
    · decide
    · intro q hq hdvd
      have hfact : (31 - 1 : ℕ) = 2 * 3 * 5 := by norm_num
      rw [hfact] at hdvd
      rcases (Nat.Prime.dvd_mul hq).mp hdvd with hdvd | hdvd
      · -- left
        rcases (Nat.Prime.dvd_mul hq).mp hdvd with hdvd | hdvd
        · -- left
          have hqeq : q = 2 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hdvd)
          subst hqeq
          decide
        · -- right
          have hqeq : q = 3 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hdvd)
          subst hqeq
          decide
      · -- right
        have hqeq : q = 5 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hdvd)
        subst hqeq
        decide
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · refine ⟨0, 0, by decide, ?_⟩
    apply orderOf_eq_of_pow_and_pow_div_prime (by norm_num)
    · decide
    · intro q hq hdvd
      have hfact : (37 - 1 : ℕ) = 2^2 * 3^2 := by norm_num
      rw [hfact] at hdvd
      rcases (Nat.Prime.dvd_mul hq).mp hdvd with hdvd | hdvd
      · -- left
        have hqeq : q = 2 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (Nat.Prime.dvd_of_dvd_pow hq hdvd)
        subst hqeq
        decide
      · -- right
        have hqeq : q = 3 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (Nat.Prime.dvd_of_dvd_pow hq hdvd)
        subst hqeq
        decide
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · refine ⟨0, 2, by decide, ?_⟩
    apply orderOf_eq_of_pow_and_pow_div_prime (by norm_num)
    · decide
    · intro q hq hdvd
      have hfact : (41 - 1 : ℕ) = 2^3 * 5 := by norm_num
      rw [hfact] at hdvd
      rcases (Nat.Prime.dvd_mul hq).mp hdvd with hdvd | hdvd
      · -- left
        have hqeq : q = 2 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (Nat.Prime.dvd_of_dvd_pow hq hdvd)
        subst hqeq
        decide
      · -- right
        have hqeq : q = 5 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hdvd)
        subst hqeq
        decide
  · norm_num at hp
  · refine ⟨0, 1, by decide, ?_⟩
    apply orderOf_eq_of_pow_and_pow_div_prime (by norm_num)
    · decide
    · intro q hq hdvd
      have hfact : (43 - 1 : ℕ) = 2 * 3 * 7 := by norm_num
      rw [hfact] at hdvd
      rcases (Nat.Prime.dvd_mul hq).mp hdvd with hdvd | hdvd
      · -- left
        rcases (Nat.Prime.dvd_mul hq).mp hdvd with hdvd | hdvd
        · -- left
          have hqeq : q = 2 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hdvd)
          subst hqeq
          decide
        · -- right
          have hqeq : q = 3 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hdvd)
          subst hqeq
          decide
      · -- right
        have hqeq : q = 7 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hdvd)
        subst hqeq
        decide
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · refine ⟨1, 3, by decide, ?_⟩
    apply orderOf_eq_of_pow_and_pow_div_prime (by norm_num)
    · decide
    · intro q hq hdvd
      have hfact : (47 - 1 : ℕ) = 2 * 23 := by norm_num
      rw [hfact] at hdvd
      rcases (Nat.Prime.dvd_mul hq).mp hdvd with hdvd | hdvd
      · -- left
        have hqeq : q = 2 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hdvd)
        subst hqeq
        decide
      · -- right
        have hqeq : q = 23 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hdvd)
        subst hqeq
        decide
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · refine ⟨0, 0, by decide, ?_⟩
    apply orderOf_eq_of_pow_and_pow_div_prime (by norm_num)
    · decide
    · intro q hq hdvd
      have hfact : (53 - 1 : ℕ) = 2^2 * 13 := by norm_num
      rw [hfact] at hdvd
      rcases (Nat.Prime.dvd_mul hq).mp hdvd with hdvd | hdvd
      · -- left
        have hqeq : q = 2 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (Nat.Prime.dvd_of_dvd_pow hq hdvd)
        subst hqeq
        decide
      · -- right
        have hqeq : q = 13 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hdvd)
        subst hqeq
        decide
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · refine ⟨0, 0, by decide, ?_⟩
    apply orderOf_eq_of_pow_and_pow_div_prime (by norm_num)
    · decide
    · intro q hq hdvd
      have hfact : (59 - 1 : ℕ) = 2 * 29 := by norm_num
      rw [hfact] at hdvd
      rcases (Nat.Prime.dvd_mul hq).mp hdvd with hdvd | hdvd
      · -- left
        have hqeq : q = 2 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hdvd)
        subst hqeq
        decide
      · -- right
        have hqeq : q = 29 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hdvd)
        subst hqeq
        decide
  · norm_num at hp
  · refine ⟨0, 0, by decide, ?_⟩
    apply orderOf_eq_of_pow_and_pow_div_prime (by norm_num)
    · decide
    · intro q hq hdvd
      have hfact : (61 - 1 : ℕ) = 2^2 * 3 * 5 := by norm_num
      rw [hfact] at hdvd
      rcases (Nat.Prime.dvd_mul hq).mp hdvd with hdvd | hdvd
      · -- left
        rcases (Nat.Prime.dvd_mul hq).mp hdvd with hdvd | hdvd
        · -- left
          have hqeq : q = 2 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (Nat.Prime.dvd_of_dvd_pow hq hdvd)
          subst hqeq
          decide
        · -- right
          have hqeq : q = 3 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hdvd)
          subst hqeq
          decide
      · -- right
        have hqeq : q = 5 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hdvd)
        subst hqeq
        decide
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · refine ⟨0, 0, by decide, ?_⟩
    apply orderOf_eq_of_pow_and_pow_div_prime (by norm_num)
    · decide
    · intro q hq hdvd
      have hfact : (67 - 1 : ℕ) = 2 * 3 * 11 := by norm_num
      rw [hfact] at hdvd
      rcases (Nat.Prime.dvd_mul hq).mp hdvd with hdvd | hdvd
      · -- left
        rcases (Nat.Prime.dvd_mul hq).mp hdvd with hdvd | hdvd
        · -- left
          have hqeq : q = 2 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hdvd)
          subst hqeq
          decide
        · -- right
          have hqeq : q = 3 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hdvd)
          subst hqeq
          decide
      · -- right
        have hqeq : q = 11 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hdvd)
        subst hqeq
        decide
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · refine ⟨0, 2, by decide, ?_⟩
    apply orderOf_eq_of_pow_and_pow_div_prime (by norm_num)
    · decide
    · intro q hq hdvd
      have hfact : (71 - 1 : ℕ) = 2 * 5 * 7 := by norm_num
      rw [hfact] at hdvd
      rcases (Nat.Prime.dvd_mul hq).mp hdvd with hdvd | hdvd
      · -- left
        rcases (Nat.Prime.dvd_mul hq).mp hdvd with hdvd | hdvd
        · -- left
          have hqeq : q = 2 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hdvd)
          subst hqeq
          decide
        · -- right
          have hqeq : q = 5 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hdvd)
          subst hqeq
          decide
      · -- right
        have hqeq : q = 7 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hdvd)
        subst hqeq
        decide
  · norm_num at hp
  · refine ⟨2, 3, by decide, ?_⟩
    apply orderOf_eq_of_pow_and_pow_div_prime (by norm_num)
    · decide
    · intro q hq hdvd
      have hfact : (73 - 1 : ℕ) = 2^3 * 3^2 := by norm_num
      rw [hfact] at hdvd
      rcases (Nat.Prime.dvd_mul hq).mp hdvd with hdvd | hdvd
      · -- left
        have hqeq : q = 2 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (Nat.Prime.dvd_of_dvd_pow hq hdvd)
        subst hqeq
        decide
      · -- right
        have hqeq : q = 3 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (Nat.Prime.dvd_of_dvd_pow hq hdvd)
        subst hqeq
        decide
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · refine ⟨0, 1, by decide, ?_⟩
    apply orderOf_eq_of_pow_and_pow_div_prime (by norm_num)
    · decide
    · intro q hq hdvd
      have hfact : (79 - 1 : ℕ) = 2 * 3 * 13 := by norm_num
      rw [hfact] at hdvd
      rcases (Nat.Prime.dvd_mul hq).mp hdvd with hdvd | hdvd
      · -- left
        rcases (Nat.Prime.dvd_mul hq).mp hdvd with hdvd | hdvd
        · -- left
          have hqeq : q = 2 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hdvd)
          subst hqeq
          decide
        · -- right
          have hqeq : q = 3 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hdvd)
          subst hqeq
          decide
      · -- right
        have hqeq : q = 13 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hdvd)
        subst hqeq
        decide
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · refine ⟨0, 0, by decide, ?_⟩
    apply orderOf_eq_of_pow_and_pow_div_prime (by norm_num)
    · decide
    · intro q hq hdvd
      have hfact : (83 - 1 : ℕ) = 2 * 41 := by norm_num
      rw [hfact] at hdvd
      rcases (Nat.Prime.dvd_mul hq).mp hdvd with hdvd | hdvd
      · -- left
        have hqeq : q = 2 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hdvd)
        subst hqeq
        decide
      · -- right
        have hqeq : q = 41 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hdvd)
        subst hqeq
        decide
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · refine ⟨0, 1, by decide, ?_⟩
    apply orderOf_eq_of_pow_and_pow_div_prime (by norm_num)
    · decide
    · intro q hq hdvd
      have hfact : (89 - 1 : ℕ) = 2^3 * 11 := by norm_num
      rw [hfact] at hdvd
      rcases (Nat.Prime.dvd_mul hq).mp hdvd with hdvd | hdvd
      · -- left
        have hqeq : q = 2 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (Nat.Prime.dvd_of_dvd_pow hq hdvd)
        subst hqeq
        decide
      · -- right
        have hqeq : q = 11 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hdvd)
        subst hqeq
        decide
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · refine ⟨0, 2, by decide, ?_⟩
    apply orderOf_eq_of_pow_and_pow_div_prime (by norm_num)
    · decide
    · intro q hq hdvd
      have hfact : (97 - 1 : ℕ) = 2^5 * 3 := by norm_num
      rw [hfact] at hdvd
      rcases (Nat.Prime.dvd_mul hq).mp hdvd with hdvd | hdvd
      · -- left
        have hqeq : q = 2 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (Nat.Prime.dvd_of_dvd_pow hq hdvd)
        subst hqeq
        decide
      · -- right
        have hqeq : q = 3 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hdvd)
        subst hqeq
        decide
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · refine ⟨0, 0, by decide, ?_⟩
    apply orderOf_eq_of_pow_and_pow_div_prime (by norm_num)
    · decide
    · intro q hq hdvd
      have hfact : (101 - 1 : ℕ) = 2^2 * 5^2 := by norm_num
      rw [hfact] at hdvd
      rcases (Nat.Prime.dvd_mul hq).mp hdvd with hdvd | hdvd
      · -- left
        have hqeq : q = 2 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (Nat.Prime.dvd_of_dvd_pow hq hdvd)
        subst hqeq
        decide
      · -- right
        have hqeq : q = 5 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (Nat.Prime.dvd_of_dvd_pow hq hdvd)
        subst hqeq
        decide
  · norm_num at hp
  · refine ⟨0, 3, by decide, ?_⟩
    apply orderOf_eq_of_pow_and_pow_div_prime (by norm_num)
    · decide
    · intro q hq hdvd
      have hfact : (103 - 1 : ℕ) = 2 * 3 * 17 := by norm_num
      rw [hfact] at hdvd
      rcases (Nat.Prime.dvd_mul hq).mp hdvd with hdvd | hdvd
      · -- left
        rcases (Nat.Prime.dvd_mul hq).mp hdvd with hdvd | hdvd
        · -- left
          have hqeq : q = 2 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hdvd)
          subst hqeq
          decide
        · -- right
          have hqeq : q = 3 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hdvd)
          subst hqeq
          decide
      · -- right
        have hqeq : q = 17 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hdvd)
        subst hqeq
        decide
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · refine ⟨0, 0, by decide, ?_⟩
    apply orderOf_eq_of_pow_and_pow_div_prime (by norm_num)
    · decide
    · intro q hq hdvd
      have hfact : (107 - 1 : ℕ) = 2 * 53 := by norm_num
      rw [hfact] at hdvd
      rcases (Nat.Prime.dvd_mul hq).mp hdvd with hdvd | hdvd
      · -- left
        have hqeq : q = 2 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hdvd)
        subst hqeq
        decide
      · -- right
        have hqeq : q = 53 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hdvd)
        subst hqeq
        decide
  · norm_num at hp
  · refine ⟨1, 4, by decide, ?_⟩
    apply orderOf_eq_of_pow_and_pow_div_prime (by norm_num)
    · decide
    · intro q hq hdvd
      have hfact : (109 - 1 : ℕ) = 2^2 * 3^3 := by norm_num
      rw [hfact] at hdvd
      rcases (Nat.Prime.dvd_mul hq).mp hdvd with hdvd | hdvd
      · -- left
        have hqeq : q = 2 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (Nat.Prime.dvd_of_dvd_pow hq hdvd)
        subst hqeq
        decide
      · -- right
        have hqeq : q = 3 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (Nat.Prime.dvd_of_dvd_pow hq hdvd)
        subst hqeq
        decide
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · refine ⟨0, 1, by decide, ?_⟩
    apply orderOf_eq_of_pow_and_pow_div_prime (by norm_num)
    · decide
    · intro q hq hdvd
      have hfact : (113 - 1 : ℕ) = 2^4 * 7 := by norm_num
      rw [hfact] at hdvd
      rcases (Nat.Prime.dvd_mul hq).mp hdvd with hdvd | hdvd
      · -- left
        have hqeq : q = 2 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (Nat.Prime.dvd_of_dvd_pow hq hdvd)
        subst hqeq
        decide
      · -- right
        have hqeq : q = 7 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hdvd)
        subst hqeq
        decide
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · refine ⟨0, 1, by decide, ?_⟩
    apply orderOf_eq_of_pow_and_pow_div_prime (by norm_num)
    · decide
    · intro q hq hdvd
      have hfact : (127 - 1 : ℕ) = 2 * 3^2 * 7 := by norm_num
      rw [hfact] at hdvd
      rcases (Nat.Prime.dvd_mul hq).mp hdvd with hdvd | hdvd
      · -- left
        rcases (Nat.Prime.dvd_mul hq).mp hdvd with hdvd | hdvd
        · -- left
          have hqeq : q = 2 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hdvd)
          subst hqeq
          decide
        · -- right
          have hqeq : q = 3 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (Nat.Prime.dvd_of_dvd_pow hq hdvd)
          subst hqeq
          decide
      · -- right
        have hqeq : q = 7 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hdvd)
        subst hqeq
        decide
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · refine ⟨0, 0, by decide, ?_⟩
    apply orderOf_eq_of_pow_and_pow_div_prime (by norm_num)
    · decide
    · intro q hq hdvd
      have hfact : (131 - 1 : ℕ) = 2 * 5 * 13 := by norm_num
      rw [hfact] at hdvd
      rcases (Nat.Prime.dvd_mul hq).mp hdvd with hdvd | hdvd
      · -- left
        rcases (Nat.Prime.dvd_mul hq).mp hdvd with hdvd | hdvd
        · -- left
          have hqeq : q = 2 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hdvd)
          subst hqeq
          decide
        · -- right
          have hqeq : q = 5 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hdvd)
          subst hqeq
          decide
      · -- right
        have hqeq : q = 13 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hdvd)
        subst hqeq
        decide
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · refine ⟨0, 1, by decide, ?_⟩
    apply orderOf_eq_of_pow_and_pow_div_prime (by norm_num)
    · decide
    · intro q hq hdvd
      have hfact : (137 - 1 : ℕ) = 2^3 * 17 := by norm_num
      rw [hfact] at hdvd
      rcases (Nat.Prime.dvd_mul hq).mp hdvd with hdvd | hdvd
      · -- left
        have hqeq : q = 2 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (Nat.Prime.dvd_of_dvd_pow hq hdvd)
        subst hqeq
        decide
      · -- right
        have hqeq : q = 17 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hdvd)
        subst hqeq
        decide
  · norm_num at hp
  · refine ⟨0, 0, by decide, ?_⟩
    apply orderOf_eq_of_pow_and_pow_div_prime (by norm_num)
    · decide
    · intro q hq hdvd
      have hfact : (139 - 1 : ℕ) = 2 * 3 * 23 := by norm_num
      rw [hfact] at hdvd
      rcases (Nat.Prime.dvd_mul hq).mp hdvd with hdvd | hdvd
      · -- left
        rcases (Nat.Prime.dvd_mul hq).mp hdvd with hdvd | hdvd
        · -- left
          have hqeq : q = 2 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hdvd)
          subst hqeq
          decide
        · -- right
          have hqeq : q = 3 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hdvd)
          subst hqeq
          decide
      · -- right
        have hqeq : q = 23 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hdvd)
        subst hqeq
        decide
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · refine ⟨0, 0, by decide, ?_⟩
    apply orderOf_eq_of_pow_and_pow_div_prime (by norm_num)
    · decide
    · intro q hq hdvd
      have hfact : (149 - 1 : ℕ) = 2^2 * 37 := by norm_num
      rw [hfact] at hdvd
      rcases (Nat.Prime.dvd_mul hq).mp hdvd with hdvd | hdvd
      · -- left
        have hqeq : q = 2 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (Nat.Prime.dvd_of_dvd_pow hq hdvd)
        subst hqeq
        decide
      · -- right
        have hqeq : q = 37 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hdvd)
        subst hqeq
        decide
  · norm_num at hp
  · refine ⟨0, 2, by decide, ?_⟩
    apply orderOf_eq_of_pow_and_pow_div_prime (by norm_num)
    · decide
    · intro q hq hdvd
      have hfact : (151 - 1 : ℕ) = 2 * 3 * 5^2 := by norm_num
      rw [hfact] at hdvd
      rcases (Nat.Prime.dvd_mul hq).mp hdvd with hdvd | hdvd
      · -- left
        rcases (Nat.Prime.dvd_mul hq).mp hdvd with hdvd | hdvd
        · -- left
          have hqeq : q = 2 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hdvd)
          subst hqeq
          decide
        · -- right
          have hqeq : q = 3 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hdvd)
          subst hqeq
          decide
      · -- right
        have hqeq : q = 5 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (Nat.Prime.dvd_of_dvd_pow hq hdvd)
        subst hqeq
        decide
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · refine ⟨0, 3, by decide, ?_⟩
    apply orderOf_eq_of_pow_and_pow_div_prime (by norm_num)
    · decide
    · intro q hq hdvd
      have hfact : (157 - 1 : ℕ) = 2^2 * 3 * 13 := by norm_num
      rw [hfact] at hdvd
      rcases (Nat.Prime.dvd_mul hq).mp hdvd with hdvd | hdvd
      · -- left
        rcases (Nat.Prime.dvd_mul hq).mp hdvd with hdvd | hdvd
        · -- left
          have hqeq : q = 2 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (Nat.Prime.dvd_of_dvd_pow hq hdvd)
          subst hqeq
          decide
        · -- right
          have hqeq : q = 3 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hdvd)
          subst hqeq
          decide
      · -- right
        have hqeq : q = 13 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hdvd)
        subst hqeq
        decide
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · refine ⟨0, 0, by decide, ?_⟩
    apply orderOf_eq_of_pow_and_pow_div_prime (by norm_num)
    · decide
    · intro q hq hdvd
      have hfact : (163 - 1 : ℕ) = 2 * 3^4 := by norm_num
      rw [hfact] at hdvd
      rcases (Nat.Prime.dvd_mul hq).mp hdvd with hdvd | hdvd
      · -- left
        have hqeq : q = 2 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hdvd)
        subst hqeq
        decide
      · -- right
        have hqeq : q = 3 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (Nat.Prime.dvd_of_dvd_pow hq hdvd)
        subst hqeq
        decide
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · refine ⟨0, 4, by decide, ?_⟩
    apply orderOf_eq_of_pow_and_pow_div_prime (by norm_num)
    · decide
    · intro q hq hdvd
      have hfact : (167 - 1 : ℕ) = 2 * 83 := by norm_num
      rw [hfact] at hdvd
      rcases (Nat.Prime.dvd_mul hq).mp hdvd with hdvd | hdvd
      · -- left
        have hqeq : q = 2 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hdvd)
        subst hqeq
        decide
      · -- right
        have hqeq : q = 83 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hdvd)
        subst hqeq
        decide
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · refine ⟨0, 0, by decide, ?_⟩
    apply orderOf_eq_of_pow_and_pow_div_prime (by norm_num)
    · decide
    · intro q hq hdvd
      have hfact : (173 - 1 : ℕ) = 2^2 * 43 := by norm_num
      rw [hfact] at hdvd
      rcases (Nat.Prime.dvd_mul hq).mp hdvd with hdvd | hdvd
      · -- left
        have hqeq : q = 2 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (Nat.Prime.dvd_of_dvd_pow hq hdvd)
        subst hqeq
        decide
      · -- right
        have hqeq : q = 43 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hdvd)
        subst hqeq
        decide
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · refine ⟨0, 0, by decide, ?_⟩
    apply orderOf_eq_of_pow_and_pow_div_prime (by norm_num)
    · decide
    · intro q hq hdvd
      have hfact : (179 - 1 : ℕ) = 2 * 89 := by norm_num
      rw [hfact] at hdvd
      rcases (Nat.Prime.dvd_mul hq).mp hdvd with hdvd | hdvd
      · -- left
        have hqeq : q = 2 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hdvd)
        subst hqeq
        decide
      · -- right
        have hqeq : q = 89 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hdvd)
        subst hqeq
        decide
  · norm_num at hp
  · refine ⟨0, 0, by decide, ?_⟩
    apply orderOf_eq_of_pow_and_pow_div_prime (by norm_num)
    · decide
    · intro q hq hdvd
      have hfact : (181 - 1 : ℕ) = 2^2 * 3^2 * 5 := by norm_num
      rw [hfact] at hdvd
      rcases (Nat.Prime.dvd_mul hq).mp hdvd with hdvd | hdvd
      · -- left
        rcases (Nat.Prime.dvd_mul hq).mp hdvd with hdvd | hdvd
        · -- left
          have hqeq : q = 2 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (Nat.Prime.dvd_of_dvd_pow hq hdvd)
          subst hqeq
          decide
        · -- right
          have hqeq : q = 3 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (Nat.Prime.dvd_of_dvd_pow hq hdvd)
          subst hqeq
          decide
      · -- right
        have hqeq : q = 5 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hdvd)
        subst hqeq
        decide
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · refine ⟨0, 3, by decide, ?_⟩
    apply orderOf_eq_of_pow_and_pow_div_prime (by norm_num)
    · decide
    · intro q hq hdvd
      have hfact : (191 - 1 : ℕ) = 2 * 5 * 19 := by norm_num
      rw [hfact] at hdvd
      rcases (Nat.Prime.dvd_mul hq).mp hdvd with hdvd | hdvd
      · -- left
        rcases (Nat.Prime.dvd_mul hq).mp hdvd with hdvd | hdvd
        · -- left
          have hqeq : q = 2 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hdvd)
          subst hqeq
          decide
        · -- right
          have hqeq : q = 5 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hdvd)
          subst hqeq
          decide
      · -- right
        have hqeq : q = 19 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hdvd)
        subst hqeq
        decide
  · norm_num at hp
  · refine ⟨1, 3, by decide, ?_⟩
    apply orderOf_eq_of_pow_and_pow_div_prime (by norm_num)
    · decide
    · intro q hq hdvd
      have hfact : (193 - 1 : ℕ) = 2^6 * 3 := by norm_num
      rw [hfact] at hdvd
      rcases (Nat.Prime.dvd_mul hq).mp hdvd with hdvd | hdvd
      · -- left
        have hqeq : q = 2 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (Nat.Prime.dvd_of_dvd_pow hq hdvd)
        subst hqeq
        decide
      · -- right
        have hqeq : q = 3 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hdvd)
        subst hqeq
        decide
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · refine ⟨0, 0, by decide, ?_⟩
    apply orderOf_eq_of_pow_and_pow_div_prime (by norm_num)
    · decide
    · intro q hq hdvd
      have hfact : (197 - 1 : ℕ) = 2^2 * 7^2 := by norm_num
      rw [hfact] at hdvd
      rcases (Nat.Prime.dvd_mul hq).mp hdvd with hdvd | hdvd
      · -- left
        have hqeq : q = 2 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (Nat.Prime.dvd_of_dvd_pow hq hdvd)
        subst hqeq
        decide
      · -- right
        have hqeq : q = 7 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (Nat.Prime.dvd_of_dvd_pow hq hdvd)
        subst hqeq
        decide
  · norm_num at hp
  · refine ⟨0, 1, by decide, ?_⟩
    apply orderOf_eq_of_pow_and_pow_div_prime (by norm_num)
    · decide
    · intro q hq hdvd
      have hfact : (199 - 1 : ℕ) = 2 * 3^2 * 11 := by norm_num
      rw [hfact] at hdvd
      rcases (Nat.Prime.dvd_mul hq).mp hdvd with hdvd | hdvd
      · -- left
        rcases (Nat.Prime.dvd_mul hq).mp hdvd with hdvd | hdvd
        · -- left
          have hqeq : q = 2 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hdvd)
          subst hqeq
          decide
        · -- right
          have hqeq : q = 3 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (Nat.Prime.dvd_of_dvd_pow hq hdvd)
          subst hqeq
          decide
      · -- right
        have hqeq : q = 11 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hdvd)
        subst hqeq
        decide
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · refine ⟨0, 0, by decide, ?_⟩
    apply orderOf_eq_of_pow_and_pow_div_prime (by norm_num)
    · decide
    · intro q hq hdvd
      have hfact : (211 - 1 : ℕ) = 2 * 3 * 5 * 7 := by norm_num
      rw [hfact] at hdvd
      rcases (Nat.Prime.dvd_mul hq).mp hdvd with hdvd | hdvd
      · -- left
        rcases (Nat.Prime.dvd_mul hq).mp hdvd with hdvd | hdvd
        · -- left
          rcases (Nat.Prime.dvd_mul hq).mp hdvd with hdvd | hdvd
          · -- left
            have hqeq : q = 2 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hdvd)
            subst hqeq
            decide
          · -- right
            have hqeq : q = 3 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hdvd)
            subst hqeq
            decide
        · -- right
          have hqeq : q = 5 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hdvd)
          subst hqeq
          decide
      · -- right
        have hqeq : q = 7 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hdvd)
        subst hqeq
        decide
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · refine ⟨0, 1, by decide, ?_⟩
    apply orderOf_eq_of_pow_and_pow_div_prime (by norm_num)
    · decide
    · intro q hq hdvd
      have hfact : (223 - 1 : ℕ) = 2 * 3 * 37 := by norm_num
      rw [hfact] at hdvd
      rcases (Nat.Prime.dvd_mul hq).mp hdvd with hdvd | hdvd
      · -- left
        rcases (Nat.Prime.dvd_mul hq).mp hdvd with hdvd | hdvd
        · -- left
          have hqeq : q = 2 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hdvd)
          subst hqeq
          decide
        · -- right
          have hqeq : q = 3 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hdvd)
          subst hqeq
          decide
      · -- right
        have hqeq : q = 37 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hdvd)
        subst hqeq
        decide
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · refine ⟨0, 0, by decide, ?_⟩
    apply orderOf_eq_of_pow_and_pow_div_prime (by norm_num)
    · decide
    · intro q hq hdvd
      have hfact : (227 - 1 : ℕ) = 2 * 113 := by norm_num
      rw [hfact] at hdvd
      rcases (Nat.Prime.dvd_mul hq).mp hdvd with hdvd | hdvd
      · -- left
        have hqeq : q = 2 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hdvd)
        subst hqeq
        decide
      · -- right
        have hqeq : q = 113 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hdvd)
        subst hqeq
        decide
  · norm_num at hp
  · refine ⟨0, 2, by decide, ?_⟩
    apply orderOf_eq_of_pow_and_pow_div_prime (by norm_num)
    · decide
    · intro q hq hdvd
      have hfact : (229 - 1 : ℕ) = 2^2 * 3 * 19 := by norm_num
      rw [hfact] at hdvd
      rcases (Nat.Prime.dvd_mul hq).mp hdvd with hdvd | hdvd
      · -- left
        rcases (Nat.Prime.dvd_mul hq).mp hdvd with hdvd | hdvd
        · -- left
          have hqeq : q = 2 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (Nat.Prime.dvd_of_dvd_pow hq hdvd)
          subst hqeq
          decide
        · -- right
          have hqeq : q = 3 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hdvd)
          subst hqeq
          decide
      · -- right
        have hqeq : q = 19 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hdvd)
        subst hqeq
        decide
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · refine ⟨0, 1, by decide, ?_⟩
    apply orderOf_eq_of_pow_and_pow_div_prime (by norm_num)
    · decide
    · intro q hq hdvd
      have hfact : (233 - 1 : ℕ) = 2^3 * 29 := by norm_num
      rw [hfact] at hdvd
      rcases (Nat.Prime.dvd_mul hq).mp hdvd with hdvd | hdvd
      · -- left
        have hqeq : q = 2 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (Nat.Prime.dvd_of_dvd_pow hq hdvd)
        subst hqeq
        decide
      · -- right
        have hqeq : q = 29 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hdvd)
        subst hqeq
        decide
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · refine ⟨0, 2, by decide, ?_⟩
    apply orderOf_eq_of_pow_and_pow_div_prime (by norm_num)
    · decide
    · intro q hq hdvd
      have hfact : (239 - 1 : ℕ) = 2 * 7 * 17 := by norm_num
      rw [hfact] at hdvd
      rcases (Nat.Prime.dvd_mul hq).mp hdvd with hdvd | hdvd
      · -- left
        rcases (Nat.Prime.dvd_mul hq).mp hdvd with hdvd | hdvd
        · -- left
          have hqeq : q = 2 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hdvd)
          subst hqeq
          decide
        · -- right
          have hqeq : q = 7 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hdvd)
          subst hqeq
          decide
      · -- right
        have hqeq : q = 17 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hdvd)
        subst hqeq
        decide
  · norm_num at hp
  · refine ⟨0, 2, by decide, ?_⟩
    apply orderOf_eq_of_pow_and_pow_div_prime (by norm_num)
    · decide
    · intro q hq hdvd
      have hfact : (241 - 1 : ℕ) = 2^4 * 3 * 5 := by norm_num
      rw [hfact] at hdvd
      rcases (Nat.Prime.dvd_mul hq).mp hdvd with hdvd | hdvd
      · -- left
        rcases (Nat.Prime.dvd_mul hq).mp hdvd with hdvd | hdvd
        · -- left
          have hqeq : q = 2 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (Nat.Prime.dvd_of_dvd_pow hq hdvd)
          subst hqeq
          decide
        · -- right
          have hqeq : q = 3 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hdvd)
          subst hqeq
          decide
      · -- right
        have hqeq : q = 5 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hdvd)
        subst hqeq
        decide
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · refine ⟨0, 4, by decide, ?_⟩
    apply orderOf_eq_of_pow_and_pow_div_prime (by norm_num)
    · decide
    · intro q hq hdvd
      have hfact : (251 - 1 : ℕ) = 2 * 5^3 := by norm_num
      rw [hfact] at hdvd
      rcases (Nat.Prime.dvd_mul hq).mp hdvd with hdvd | hdvd
      · -- left
        have hqeq : q = 2 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hdvd)
        subst hqeq
        decide
      · -- right
        have hqeq : q = 5 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (Nat.Prime.dvd_of_dvd_pow hq hdvd)
        subst hqeq
        decide
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · exact absurd ⟨by norm_num, 8, by norm_num⟩ hexcl
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · refine ⟨0, 2, by decide, ?_⟩
    apply orderOf_eq_of_pow_and_pow_div_prime (by norm_num)
    · decide
    · intro q hq hdvd
      have hfact : (263 - 1 : ℕ) = 2 * 131 := by norm_num
      rw [hfact] at hdvd
      rcases (Nat.Prime.dvd_mul hq).mp hdvd with hdvd | hdvd
      · -- left
        have hqeq : q = 2 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hdvd)
        subst hqeq
        decide
      · -- right
        have hqeq : q = 131 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hdvd)
        subst hqeq
        decide
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · refine ⟨0, 0, by decide, ?_⟩
    apply orderOf_eq_of_pow_and_pow_div_prime (by norm_num)
    · decide
    · intro q hq hdvd
      have hfact : (269 - 1 : ℕ) = 2^2 * 67 := by norm_num
      rw [hfact] at hdvd
      rcases (Nat.Prime.dvd_mul hq).mp hdvd with hdvd | hdvd
      · -- left
        have hqeq : q = 2 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (Nat.Prime.dvd_of_dvd_pow hq hdvd)
        subst hqeq
        decide
      · -- right
        have hqeq : q = 67 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hdvd)
        subst hqeq
        decide
  · norm_num at hp
  · refine ⟨0, 3, by decide, ?_⟩
    apply orderOf_eq_of_pow_and_pow_div_prime (by norm_num)
    · decide
    · intro q hq hdvd
      have hfact : (271 - 1 : ℕ) = 2 * 3^3 * 5 := by norm_num
      rw [hfact] at hdvd
      rcases (Nat.Prime.dvd_mul hq).mp hdvd with hdvd | hdvd
      · -- left
        rcases (Nat.Prime.dvd_mul hq).mp hdvd with hdvd | hdvd
        · -- left
          have hqeq : q = 2 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hdvd)
          subst hqeq
          decide
        · -- right
          have hqeq : q = 3 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (Nat.Prime.dvd_of_dvd_pow hq hdvd)
          subst hqeq
          decide
      · -- right
        have hqeq : q = 5 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hdvd)
        subst hqeq
        decide
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · refine ⟨0, 5, by decide, ?_⟩
    apply orderOf_eq_of_pow_and_pow_div_prime (by norm_num)
    · decide
    · intro q hq hdvd
      have hfact : (277 - 1 : ℕ) = 2^2 * 3 * 23 := by norm_num
      rw [hfact] at hdvd
      rcases (Nat.Prime.dvd_mul hq).mp hdvd with hdvd | hdvd
      · -- left
        rcases (Nat.Prime.dvd_mul hq).mp hdvd with hdvd | hdvd
        · -- left
          have hqeq : q = 2 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (Nat.Prime.dvd_of_dvd_pow hq hdvd)
          subst hqeq
          decide
        · -- right
          have hqeq : q = 3 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hdvd)
          subst hqeq
          decide
      · -- right
        have hqeq : q = 23 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hdvd)
        subst hqeq
        decide
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · refine ⟨0, 1, by decide, ?_⟩
    apply orderOf_eq_of_pow_and_pow_div_prime (by norm_num)
    · decide
    · intro q hq hdvd
      have hfact : (281 - 1 : ℕ) = 2^3 * 5 * 7 := by norm_num
      rw [hfact] at hdvd
      rcases (Nat.Prime.dvd_mul hq).mp hdvd with hdvd | hdvd
      · -- left
        rcases (Nat.Prime.dvd_mul hq).mp hdvd with hdvd | hdvd
        · -- left
          have hqeq : q = 2 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (Nat.Prime.dvd_of_dvd_pow hq hdvd)
          subst hqeq
          decide
        · -- right
          have hqeq : q = 5 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hdvd)
          subst hqeq
          decide
      · -- right
        have hqeq : q = 7 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hdvd)
        subst hqeq
        decide
  · norm_num at hp
  · refine ⟨0, 1, by decide, ?_⟩
    apply orderOf_eq_of_pow_and_pow_div_prime (by norm_num)
    · decide
    · intro q hq hdvd
      have hfact : (283 - 1 : ℕ) = 2 * 3 * 47 := by norm_num
      rw [hfact] at hdvd
      rcases (Nat.Prime.dvd_mul hq).mp hdvd with hdvd | hdvd
      · -- left
        rcases (Nat.Prime.dvd_mul hq).mp hdvd with hdvd | hdvd
        · -- left
          have hqeq : q = 2 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hdvd)
          subst hqeq
          decide
        · -- right
          have hqeq : q = 3 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hdvd)
          subst hqeq
          decide
      · -- right
        have hqeq : q = 47 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hdvd)
        subst hqeq
        decide
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · refine ⟨0, 0, by decide, ?_⟩
    apply orderOf_eq_of_pow_and_pow_div_prime (by norm_num)
    · decide
    · intro q hq hdvd
      have hfact : (293 - 1 : ℕ) = 2^2 * 73 := by norm_num
      rw [hfact] at hdvd
      rcases (Nat.Prime.dvd_mul hq).mp hdvd with hdvd | hdvd
      · -- left
        have hqeq : q = 2 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (Nat.Prime.dvd_of_dvd_pow hq hdvd)
        subst hqeq
        decide
      · -- right
        have hqeq : q = 73 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hdvd)
        subst hqeq
        decide
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp

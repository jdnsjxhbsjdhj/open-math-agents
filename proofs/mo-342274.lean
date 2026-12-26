import OMAStatements.S_mo_342274

open OMA.S_mo_342274 Polynomial

private lemma num_div_iff_of_prime {p : ℕ} (hp : Nat.Prime p) (hp5 : 5 < p) (a : ℤ) :
    (p : ℤ) ∣ (48 * (a : ℚ) / 5).num ↔ (p : ℤ) ∣ a := by
  have hp_int : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
  have hrel : (48 * (a : ℚ) / 5).num * 5 = (48 * a) * ((48 * (a : ℚ) / 5).den : ℤ) := by
    set q : ℚ := 48 * (a : ℚ) / 5
    have hr := Rat.num_div_den q
    have hden_ne : (q.den : ℚ) ≠ 0 := by exact_mod_cast q.den_pos.ne'
    have hq : (q.num : ℚ) * 5 = (48 * (a : ℚ)) * (q.den : ℚ) := by
      have h1 : q * 5 = 48 * (a : ℚ) := by simp only [q]; ring
      rw [← hr] at h1
      field_simp at h1
      linarith
    exact_mod_cast hq
  have hden : ¬ (p : ℤ) ∣ ((48 * (a : ℚ) / 5).den : ℤ) := by
    intro hpd
    set q : ℚ := 48 * (a : ℚ) / 5
    have hd_nat : q.den ∣ 5 := by
      have hdvd_int : (q.den : ℤ) ∣ q.num * 5 := by
        rw [hrel]; exact dvd_mul_left _ _
      have hcop : IsCoprime (q.den : ℤ) q.num :=
        Int.isCoprime_iff_nat_coprime.mpr (by simpa using q.reduced.symm)
      have h5 : (q.den : ℤ) ∣ 5 := hcop.dvd_of_dvd_mul_left hdvd_int
      exact_mod_cast h5
    have h5p : p ∣ 5 := by
      have h1 : p ∣ q.den := by exact_mod_cast hpd
      exact h1.trans hd_nat
    have : p ≤ 5 := Nat.le_of_dvd (by norm_num) h5p
    omega
  have hp_ndvd_5 : ¬ (p : ℤ) ∣ 5 := by
    intro h
    have : p ∣ 5 := by exact_mod_cast h
    have : p ≤ 5 := Nat.le_of_dvd (by norm_num) this
    omega
  have hp_ndvd_48 : ¬ (p : ℤ) ∣ 48 := by
    intro h
    have : p ∣ 48 := by exact_mod_cast h
    have h2 : p ∣ 2 ^ 4 * 3 := by convert this using 1; norm_num
    rcases hp.dvd_mul.mp h2 with h2p | h3p
    · have : p ≤ 2 := Nat.le_of_dvd (by norm_num) (hp.dvd_of_dvd_pow h2p)
      omega
    · have : p ≤ 3 := Nat.le_of_dvd (by norm_num) h3p
      omega
  constructor
  · intro hnum
    have hmul_dvd : (p : ℤ) ∣ (48 * a) * ((48 * (a : ℚ) / 5).den : ℤ) := by
      rw [← hrel]; exact dvd_mul_of_dvd_left hnum 5
    rcases hp_int.dvd_or_dvd hmul_dvd with h48a | hd
    · rcases hp_int.dvd_or_dvd h48a with h48 | ha
      · exact (hp_ndvd_48 h48).elim
      · exact ha
    · exact (hden hd).elim
  · intro ha
    have hmul_dvd : (p : ℤ) ∣ (48 * (a : ℚ) / 5).num * 5 := by
      rw [hrel]
      exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right ha 48) _
    rcases hp_int.dvd_or_dvd hmul_dvd with hnum | h5d
    · exact hnum
    · exact (hp_ndvd_5 h5d).elim

private lemma dvd_sub_of_dvd {p q r : Polynomial ℚ} (h1 : X ^ 11 ∣ p - q) (h2 : X ^ 11 ∣ q - r) :
    X ^ 11 ∣ p - r := by
  have : p - r = (p - q) + (q - r) := by ring
  rw [this]
  exact dvd_add h1 h2

theorem OMA.solution : type_of% @OMA.S_mo_342274.main := by
  intro A B
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · refine ⟨C (-B^4) * X ^ 16 + C (-3*A*B^3) * X ^ 14 + C (-3*A^2*B^2) * X ^ 12 +
      C (-A^3*B - 3*B^3) * X ^ 10 + C (-7*A*B^2) * X ^ 8 + C (-5*A^2*B) * X ^ 6 +
      C (-A^3 - 3*B^2) * X ^ 4 + C (-5*A*B) * X ^ 2 + C (-2*A^2), ?_⟩
    simp only [wPoly, map_sub, map_neg, map_mul, map_pow, map_ofNat, C_1]
    ring
  · refine ⟨C (-18*A^2*B^3) * X ^ 16 + C (-36*A^3*B^2 - 9*B^4) * X ^ 14 +
      C (-18*A^4*B - 24*A*B^3) * X ^ 12 + C (-57*A^2*B^2) * X ^ 10 +
      C (-54*A^3*B - 21*B^3) * X ^ 8 + C (-12*A^4 - 42*A*B^2) * X ^ 6 +
      C (-43*A^2*B) * X ^ 4 + C (-16*A^3 - 15*B^2) * X ^ 2 + C (-20*A*B), ?_⟩
    simp only [omegaPoly, wPoly, map_sub, map_neg, map_mul, map_pow, map_ofNat, C_1]
    ring
  · simp only [logEPoly, omegaPoly, derivative_add, derivative_mul, derivative_C, derivative_X,
      derivative_X_pow, zero_mul, zero_add, C_1]
    have h1 : C (2 * A / 5) * C (5 : ℚ) = C (2 * A) := by
      rw [← map_mul]; congr 1; ring
    have h2 : C (3 * B / 7) * C (7 : ℚ) = C (3 * B) := by
      rw [← map_mul]; congr 1; ring
    have h3 : C (2 * A ^ 2 / 3) * C (9 : ℚ) = C (6 * A ^ 2) := by
      rw [← map_mul]; congr 1; ring
    simp only [Nat.cast_ofNat]
    rw [show (5 - 1 : ℕ) = 4 by rfl, show (7 - 1 : ℕ) = 6 by rfl, show (9 - 1 : ℕ) = 8 by rfl]
    linear_combination h1 * X ^ 4 + h2 * X ^ 6 + h3 * X ^ 8
  · set c1 : Polynomial ℚ := C (2 * A / 5)
    set c2 : Polynomial ℚ := C (3 * B / 7)
    set c3 : Polynomial ℚ := C (2 * A ^ 2 / 15)
    set c4 : Polynomial ℚ := C (2 * A ^ 2 / 3)
    set q : Polynomial ℚ := -c1 - c2 * X ^ 2 + c3 * X ^ 4
    set r : Polynomial ℚ := X ^ 5 * q
    have he_eq : expEPoly A B = X + r := by
      simp only [expEPoly, r, q, c1, c2, c3]
      ring
    have hlog_eq : logEPoly A B = X + c1 * X ^ 5 + c2 * X ^ 7 + c4 * X ^ 9 := rfl
    have h5 : X ^ 11 ∣ (X + r) ^ 5 - (X ^ 5 + (5 : Polynomial ℚ) * X ^ 4 * r) := by
      refine ⟨X ^ 2 * q ^ 2 * (10 + 10 * X ^ 4 * q + 5 * X ^ 8 * q ^ 2 + X ^ 12 * q ^ 3), ?_⟩
      simp only [r]; ring
    have h5b : X ^ 11 ∣ (X ^ 5 + (5 : Polynomial ℚ) * X ^ 4 * r) -
        (X ^ 5 - C (2 * A) * X ^ 9) := by
      have h5c1 : (5 : Polynomial ℚ) * c1 = C (2 * A) := by
        simp only [c1]
        rw [show (5 : Polynomial ℚ) = C 5 by rfl, ← map_mul]
        congr 1; ring
      refine ⟨-(5 : Polynomial ℚ) * c2 + (5 : Polynomial ℚ) * c3 * X ^ 2, ?_⟩
      simp only [r, q]
      linear_combination -h5c1 * X ^ 9
    have h5_all : X ^ 11 ∣ (X + r) ^ 5 - (X ^ 5 - C (2 * A) * X ^ 9) :=
      dvd_sub_of_dvd h5 h5b
    have h7 : X ^ 11 ∣ (X + r) ^ 7 - X ^ 7 := by
      refine ⟨q * (7 + 21 * X ^ 4 * q + 35 * X ^ 8 * q ^ 2 + 35 * X ^ 12 * q ^ 3 +
        21 * X ^ 16 * q ^ 4 + 7 * X ^ 20 * q ^ 5 + X ^ 24 * q ^ 6), ?_⟩
      simp only [r]; ring
    have h9 : X ^ 11 ∣ (X + r) ^ 9 - X ^ 9 := by
      refine ⟨X ^ 2 * q * (9 + 36 * X ^ 4 * q + 84 * X ^ 8 * q ^ 2 + 126 * X ^ 12 * q ^ 3 +
        126 * X ^ 16 * q ^ 4 + 84 * X ^ 20 * q ^ 5 + 36 * X ^ 24 * q ^ 6 +
        9 * X ^ 28 * q ^ 7 + X ^ 32 * q ^ 8), ?_⟩
      simp only [r]; ring
    have hcomp : (logEPoly A B).comp (expEPoly A B) =
        (X + r) + c1 * (X + r) ^ 5 + c2 * (X + r) ^ 7 + c4 * (X + r) ^ 9 := by
      rw [hlog_eq, he_eq]
      simp [add_comp, mul_comp, C_comp, X_comp, pow_comp, c1, c2, c4]
    have hcancel : (X + r) + c1 * (X ^ 5 - C (2 * A) * X ^ 9) + c2 * X ^ 7 + c4 * X ^ 9 = X := by
      have hcoef : c3 - c1 * C (2 * A) + c4 = 0 := by
        simp only [c1, c3, c4, ← map_mul, ← map_sub, ← map_add]
        have : 2 * A ^ 2 / 15 - 2 * A / 5 * (2 * A) + 2 * A ^ 2 / 3 = 0 := by ring
        rw [this, map_zero]
      simp only [r, q]
      linear_combination hcoef * X ^ 9
    rw [hcomp]
    have hdiff : ((X + r) + c1 * (X + r) ^ 5 + c2 * (X + r) ^ 7 + c4 * (X + r) ^ 9) - X =
        c1 * ((X + r) ^ 5 - (X ^ 5 - C (2 * A) * X ^ 9)) +
        c2 * ((X + r) ^ 7 - X ^ 7) +
        c4 * ((X + r) ^ 9 - X ^ 9) := by
      linear_combination hcancel
    rw [hdiff]
    exact dvd_add (dvd_add (dvd_mul_of_dvd_right h5_all _) (dvd_mul_of_dvd_right h7 _))
      (dvd_mul_of_dvd_right h9 _)
  · refine ⟨C (4*A^4/1125) * X ^ 7 + C (8*A^2*B/175) * X ^ 5 +
      C (16*A^3/375 - 9*B^2/49) * X ^ 3 + C (-12*A*B/35) * X, ?_⟩
    have hc9 : -C (2 * A / 5) * C (2 * A / 5) + C (2 * A ^ 2 / 75) + C (2 * A ^ 2 / 15) = 0 := by
      simp only [← map_neg, ← map_mul, ← map_add]
      have : -(2 * A / 5) * (2 * A / 5) + 2 * A ^ 2 / 75 + 2 * A ^ 2 / 15 = 0 := by ring
      rw [this, map_zero]
    have hc11 : -2 * C (2 * A / 5) * C (3 * B / 7) = C (-12 * A * B / 35) := by
      rw [show (-2 : Polynomial ℚ) = C (-2) by simp [map_neg, map_ofNat], ← map_mul, ← map_mul]; congr 1; ring
    have hc13 : C (2 * A / 5) * C (2 * A ^ 2 / 15) - C (2 * A / 5) * C (2 * A ^ 2 / 75) -
        C (3 * B / 7) * C (3 * B / 7) = C (16 * A ^ 3 / 375 - 9 * B ^ 2 / 49) := by
      simp only [← map_mul, ← map_sub]; congr 1; ring
    have hc15 : C (3 * B / 7) * C (2 * A ^ 2 / 15) - C (3 * B / 7) * C (2 * A ^ 2 / 75) =
        C (8 * A ^ 2 * B / 175) := by
      simp only [← map_mul, ← map_sub]; congr 1; ring
    have hc17 : C (2 * A ^ 2 / 75) * C (2 * A ^ 2 / 15) = C (4 * A ^ 4 / 1125) := by
      rw [← map_mul]; congr 1; ring
    simp only [bernEPoly, expEPoly, C_1]
    linear_combination hc9 * X ^ 9 + hc11 * X ^ 11 + hc13 * X ^ 13 + hc15 * X ^ 15 + hc17 * X ^ 17
  · simp [bernEPoly, coeff_add, coeff_C_mul, coeff_C, coeff_X_pow]
  · simp [bernEPoly, coeff_add, coeff_C_mul, coeff_one, coeff_X_pow, Nat.factorial]
    ring
  · simp [bernEPoly, coeff_add, coeff_C_mul, coeff_one, coeff_X_pow, Nat.factorial]
    ring
  · simp [bernEPoly, coeff_add, coeff_C_mul, coeff_one, coeff_X_pow, Nat.factorial]
    ring
  · intro k hk
    simp only [bernEPoly, coeff_add, coeff_C_mul, coeff_C, coeff_X_pow]
    repeat (split_ifs <;> try omega)
    all_goals norm_num
  · intro a p hp hp5
    exact num_div_iff_of_prime hp hp5 a

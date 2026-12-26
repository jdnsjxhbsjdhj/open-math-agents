import OMAReductions.R_AgohGiuga_agoh_giuga_variants_giuga_R1_H3_R2_H1_R1

private lemma card_primeFactors_mul_le_two {p q : ℕ} (hp : p.Prime) (hq : q.Prime) :
    (p * q).primeFactors.card ≤ 2 := by
  have hsub : (p * q).primeFactors ⊆ {p, q} := by
    intro r hr
    rw [Nat.mem_primeFactors] at hr
    rcases hr.1.dvd_mul.mp hr.2.1 with h | h
    · simp [(hp.eq_one_or_self_of_dvd r h).resolve_left hr.1.ne_one]
    · simp [(hq.eq_one_or_self_of_dvd r h).resolve_left hr.1.ne_one]
  exact (Finset.card_le_card hsub).trans Finset.card_le_two

private lemma not_squarefree_of_sq_dvd {n p : ℕ} (hp : 1 < p) (hd : p * p ∣ n) : ¬ Squarefree n := by
  intro hsq
  have hu : IsUnit p := hsq p hd
  rw [Nat.isUnit_iff] at hu
  omega

private lemma bad_giuga {n p : ℕ} (hp : p.Prime) (hd : p ∣ n) (hn : n ≠ 0)
    (hbad : ¬ p ∣ (n / p - 1))
    (hgiuga : ∀ q ∈ n.primeFactors, q ∣ (n / q - 1)) : False :=
  hbad (hgiuga p (Nat.mem_primeFactors.mpr ⟨hp, hd, hn⟩))

theorem OMA.solution : OMA.R_AgohGiuga_agoh_giuga_variants_giuga_R1_H3_R2_H1_R1.H1 := by
  intro n hlo hhi hodd h3 hsq hcard _hcar hgiuga
  have h3mem : 3 ∈ n.primeFactors :=
    Nat.mem_primeFactors.mpr ⟨by norm_num, h3, by omega⟩
  have h3g : 3 ∣ (n / 3 - 1) := hgiuga 3 h3mem
  obtain ⟨k, hk⟩ := hodd
  have hcases :
      n = 111 ∨ n = 129 ∨ n = 147 ∨ n = 165 ∨
      n = 183 ∨ n = 201 ∨ n = 219 ∨ n = 237 ∨
      n = 255 ∨ n = 273 ∨ n = 291 ∨ n = 309 ∨
      n = 327 ∨ n = 345 ∨ n = 363 ∨ n = 381 ∨
      n = 399 := by omega
  rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · have := card_primeFactors_mul_le_two (p := 3) (q := 37) (by norm_num) (by norm_num); norm_num at this; omega
  · have := card_primeFactors_mul_le_two (p := 3) (q := 43) (by norm_num) (by norm_num); norm_num at this; omega
  · exact not_squarefree_of_sq_dvd (p := 7) (by norm_num) (by norm_num) hsq
  · exact bad_giuga (p := 5) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hgiuga
  · have := card_primeFactors_mul_le_two (p := 3) (q := 61) (by norm_num) (by norm_num); norm_num at this; omega
  · have := card_primeFactors_mul_le_two (p := 3) (q := 67) (by norm_num) (by norm_num); norm_num at this; omega
  · have := card_primeFactors_mul_le_two (p := 3) (q := 73) (by norm_num) (by norm_num); norm_num at this; omega
  · have := card_primeFactors_mul_le_two (p := 3) (q := 79) (by norm_num) (by norm_num); norm_num at this; omega
  · exact bad_giuga (p := 17) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hgiuga
  · exact bad_giuga (p := 7) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hgiuga
  · have := card_primeFactors_mul_le_two (p := 3) (q := 97) (by norm_num) (by norm_num); norm_num at this; omega
  · have := card_primeFactors_mul_le_two (p := 3) (q := 103) (by norm_num) (by norm_num); norm_num at this; omega
  · have := card_primeFactors_mul_le_two (p := 3) (q := 109) (by norm_num) (by norm_num); norm_num at this; omega
  · exact bad_giuga (p := 5) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hgiuga
  · exact not_squarefree_of_sq_dvd (p := 11) (by norm_num) (by norm_num) hsq
  · have := card_primeFactors_mul_le_two (p := 3) (q := 127) (by norm_num) (by norm_num); norm_num at this; omega
  · exact bad_giuga (p := 19) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hgiuga

import OMAReductions.R_oeis_a344058_R1_H1_R1

private def S3 : Submonoid ℕ :=
  ⟨⟨{n | ∃ a b : ℕ, n = a ^ 2 + 3 * b ^ 2}, by
    rintro _ _ ⟨a, b, rfl⟩ ⟨c, e, rfl⟩
    exact ⟨a * c + 3 * b * e, (a * e - b * c : ℤ).natAbs, by zify; rw [sq_abs]; ring⟩⟩, ⟨1, 0, rfl⟩⟩

theorem OMA.solution : OMA.R_oeis_a344058_R1_H1_R1.H1 := by
  intro N hN4 he
  obtain ⟨a, b, rfl⟩ : N ∈ S3 := by
    rw [← N.prod_factorization_pow_eq_self (by omega)]
    refine S3.prod_mem fun p hp => ?_
    show p ^ _ ∈ S3
    have hp := Nat.prime_of_mem_primeFactors hp
    by_cases h2 : p % 3 = 2
    · obtain ⟨t, ht⟩ := he p hp h2
      exact ⟨p ^ t, 0, by rw [Nat.factorization_def N hp, ht]; ring⟩
    refine S3.pow_mem ?_ _
    by_cases h3 : p % 3 = 0
    · exact ⟨0, 1, by have := hp.eq_one_or_self_of_dvd 3 (by omega); omega⟩
    have D : ∀ m : ℕ, 0 < m → m < p → ∀ a b : ℤ, a ^ 2 + 3 * b ^ 2 = m * p → p ∈ S3 := by
      intro m
      induction m using Nat.strong_induction_on with
      | h m ih =>
        intro hm hmp a b hab
        by_cases h1 : m = 1
        · subst h1
          exact ⟨a.natAbs, b.natAbs, by zify; simp [hab]⟩
        have e : ∀ a : ℤ, ∃ u q : ℤ, u + m * q = a ∧ (2 * u) ^ 2 ≤ m ^ 2 := fun a =>
          ⟨_, _, Int.bmod_add_bdiv a m, sq_le_sq' (by have := @Int.le_bmod a m hm; omega)
            (by have := @Int.bmod_lt a m hm; omega)⟩
        obtain ⟨u, qa, rfl, hu⟩ := e a
        obtain ⟨v, qb, rfl, hv⟩ := e b
        generalize hk : (p : ℤ) - 2 * (u * qa + 3 * v * qb) - m * (qa ^ 2 + 3 * qb ^ 2) = k
        have hkm : u ^ 2 + 3 * v ^ 2 = m * k := by linear_combination hab + m * hk
        have key : (m : ℤ) ∣ 2 * u → (m : ℤ) ∣ 2 * v → (m : ℤ) ∣ k → False :=
          fun ⟨s, hs⟩ ⟨t, ht⟩ ⟨j, hj⟩ => by
            have := hp.eq_one_or_self_of_dvd m (Int.ofNat_dvd.1
              ⟨j + s * qa + 3 * t * qb + qa ^ 2 + 3 * qb ^ 2,
                by linear_combination hk + hj + qa * hs + 3 * qb * ht⟩)
            omega
        obtain h0 | rfl | ⟨h0, hlt⟩ : k ≤ 0 ∨ k = m ∨ 0 < k ∧ k < m := by
          have : k ≤ m := by nlinarith
          omega
        · exact (key ⟨0, by nlinarith⟩ ⟨0, by nlinarith⟩ ⟨0, by nlinarith⟩).elim
        · exact (key ((Int.pow_dvd_pow_iff two_ne_zero).1 ⟨1, by linarith⟩)
            ((Int.pow_dvd_pow_iff two_ne_zero).1 ⟨1, by linarith⟩) dvd_rfl).elim
        · lift k to ℕ using h0.le
          exact ih k (by omega) (by omega) (by omega) (k + qa * u + 3 * qb * v) (qb * u - qa * v)
            (by linear_combination (qa ^ 2 + 3 * qb ^ 2) * hkm - (k : ℤ) * hk)
    have := Fact.mk hp
    obtain ⟨ω, hω⟩ := exists_prime_orderOf_dvd_card (G := (ZMod p)ˣ) 3 (by rw [ZMod.card_units]; omega)
    have h := (IsPrimitiveRoot.iff_orderOf.2 (orderOf_units.trans hω)).geom_sum_eq_zero (by norm_num)
    simp [Finset.sum_range_succ] at h
    obtain ⟨x, hx, e⟩ : ∃ x : ℕ, x < p ∧ (x : ZMod p) = 2 * ω + 1 :=
      ⟨_, ZMod.val_lt _, ZMod.natCast_zmod_val _⟩
    obtain ⟨m, hm⟩ := (ZMod.natCast_eq_zero_iff (x ^ 2 + 3) p).1
      (by push_cast [e]; linear_combination 4 * h)
    have : 4 ≤ p := by have := hp.two_le; omega
    exact D m (by nlinarith) (by nlinarith) x 1 (by linarith)
  obtain ⟨c, rfl | rfl⟩ := Nat.even_or_odd' b
  · exact ⟨a, c, by ring⟩
  · obtain ⟨d, rfl | rfl⟩ := Nat.even_or_odd' a <;> ring_nf at hN4 <;> omega

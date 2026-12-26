import OMAReductions.R_wp_agrawal_s_conjecture_R1_H3_R3_H2_R1_H1_R1

-- Step wp-agrawal-s-conjecture.R1.H3.R3.H2.R1.H1.R1.H1: hypothesis H1 of reduction wp-agrawal-s-conjecture.R1.H3.R3.H2.R1.H1.R1
-- Credit: @<handle>
-- H1 := ∀ n : ℕ, 9 ≤ n → n ≤ 309 → ¬ n.Prime → Odd n → Nat.Coprime n 7 →     8 * n.minFac ≤ n →     9 * n.minFac ≤ n →     (IsPrimePow n → 7 < n.minFac) →     7 ^ (n - 1) ≡ 1 [MOD n] →     (∀ q : ℕ, q.Prime → q ^ 2 ∣ n → 7 ^ (q - 1) ≡ 1 [MOD q ^ 2]) →     ((X : (ZMod n)[X]) ^ 7 - 1) ^ n.minFac ∣ (X - 1) ^ n - (X ^ n - 1) →     7 ∣ n ^ 2 - 1
-- Vacuous: the only odd composite n in [9, 309] prime to 7 with 7^(n-1) ≡ 1 (mod n) is 25,
-- and 9 * minFac 25 = 45 > 25.

theorem OMA.solution : OMA.R_wp_agrawal_s_conjecture_R1_H3_R3_H2_R1_H1_R1.H1 := by
  intro n h9 h309 hnp hodd hcop _ h9m _ hmod _ _
  exfalso
  have key : ∀ m : ℕ, m < 310 → 9 ≤ m → m % 2 = 1 → m % 7 ≠ 0 → 7 ^ (m - 1) % m = 1 →
      m ≠ 25 → ∀ d : ℕ, d < m → 2 ≤ d → m % d ≠ 0 := by
    have keyB : ((List.range 310).all fun m =>
        !(decide (9 ≤ m) && m % 2 == 1 && m % 7 != 0 && 7 ^ (m - 1) % m == 1 && m != 25) ||
          (List.range m).all fun d => decide (d < 2) || m % d != 0) = true := by
      decide +kernel
    intro m hm h9 h2 h7 hp h25 d hd h2d
    rw [List.all_eq_true] at keyB
    have h := keyB m (List.mem_range.mpr hm)
    simp only [Bool.or_eq_true, Bool.not_eq_true', Bool.and_eq_false_iff, List.all_eq_true,
      List.mem_range] at h
    simp_all
    rcases h d hd with h' | h'
    · omega
    · exact h'
  have h2 : n % 2 = 1 := Nat.odd_iff.mp hodd
  have h7 : n % 7 ≠ 0 := by
    intro h
    have hd : 7 ∣ n := Nat.dvd_of_mod_eq_zero h
    have : Nat.gcd n 7 = 7 := Nat.gcd_eq_right hd
    rw [Nat.Coprime] at hcop
    omega
  have hm : 7 ^ (n - 1) % n = 1 := by
    have := hmod
    unfold Nat.ModEq at this
    rw [this]
    exact Nat.mod_eq_of_lt (by omega)
  by_cases h25 : n = 25
  · subst h25
    have : Nat.minFac 25 = 5 := by norm_num
    omega
  · have hpr := key n (by omega) h9 h2 h7 hm h25
    apply hnp
    rw [Nat.prime_def_lt]
    refine ⟨by omega, fun m hm hdvd => ?_⟩
    by_contra hne
    rcases Nat.lt_or_ge m 2 with hlt | hge
    · interval_cases m
      · rw [Nat.zero_dvd] at hdvd
        omega
      · exact hne rfl
    · exact hpr m hm hge (Nat.mod_eq_zero_of_dvd hdvd)

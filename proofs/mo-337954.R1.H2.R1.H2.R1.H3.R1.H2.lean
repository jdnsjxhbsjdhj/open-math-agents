import OMAReductions.R_mo_337954_R1_H2_R1_H2_R1_H3_R1

theorem OMA.solution : OMA.R_mo_337954_R1_H2_R1_H2_R1_H3_R1.H2 := by
  intro d m b hd1 hd6 hdm heq
  refine ⟨?_, ?_⟩
  · set m₀ : ℕ := 6 * d ^ 2 + 74 * d + 3
    set k : ℕ := d / 3
    have hd_eq : (d : ℤ) = 3 * (k : ℤ) + 1 := by omega
    have hm0_eq : (m₀ : ℤ) = 6 * (d : ℤ) ^ 2 + 74 * (d : ℤ) + 3 := by
      simp [m₀]
    have hk3 : (3 : ℤ) ∣ (k : ℤ) ^ 3 + 2 * (k : ℤ) := by
      set q : ℤ := (k : ℤ) / 3
      have hmod : (k : ℤ) = 3 * q ∨ (k : ℤ) = 3 * q + 1 ∨ (k : ℤ) = 3 * q + 2 := by omega
      rcases hmod with hk' | hk' | hk'
      · exact ⟨9 * q ^ 3 + 2 * q, by rw [hk']; ring⟩
      · exact ⟨9 * q ^ 3 + 9 * q ^ 2 + 5 * q + 1, by rw [hk']; ring⟩
      · exact ⟨9 * q ^ 3 + 18 * q ^ 2 + 14 * q + 4, by rw [hk']; ring⟩
    have hpoly :
        32 * (m₀ : ℤ) ^ 3 - ((d : ℤ) ^ 3 + 12) =
          243 * (20736 * (k : ℤ) ^ 6 + 297216 * (k : ℤ) ^ 5 +
            1515648 * (k : ℤ) ^ 4 + 3175196 * (k : ℤ) ^ 3 +
            2329607 * (k : ℤ) ^ 2 + 702167 * (k : ℤ) + 75297) +
          81 * ((k : ℤ) ^ 3 + 2 * (k : ℤ)) := by
      rw [hm0_eq, hd_eq]; ring
    have hdvd_m0 : (243 : ℤ) ∣ 32 * (m₀ : ℤ) ^ 3 - ((d : ℤ) ^ 3 + 12) := by
      rcases hk3 with ⟨c, hc⟩
      rw [hpoly, hc]
      exact ⟨20736 * (k : ℤ) ^ 6 + 297216 * (k : ℤ) ^ 5 +
        1515648 * (k : ℤ) ^ 4 + 3175196 * (k : ℤ) ^ 3 +
        2329607 * (k : ℤ) ^ 2 + 702167 * (k : ℤ) + 75297 + c, by ring⟩
    have hdvd_m : (243 : ℤ) ∣ 32 * (m : ℤ) ^ 3 - ((d : ℤ) ^ 3 + 12) := by
      refine ⟨(d : ℤ) * (b : ℤ) ^ 2, ?_⟩
      have heqZ : (243 * d * b ^ 2 + d ^ 3 + 12 : ℤ) = 32 * (m : ℤ) ^ 3 := by
        exact_mod_cast heq
      linarith
    have hdvd32 : (243 : ℤ) ∣ 32 * ((m : ℤ) ^ 3 - (m₀ : ℤ) ^ 3) := by
      have hsub := dvd_sub hdvd_m hdvd_m0
      have hring :
          32 * (m : ℤ) ^ 3 - ((d : ℤ) ^ 3 + 12) - (32 * (m₀ : ℤ) ^ 3 - ((d : ℤ) ^ 3 + 12)) =
            32 * ((m : ℤ) ^ 3 - (m₀ : ℤ) ^ 3) := by ring
      rwa [hring] at hsub
    have hdvd_cube : (243 : ℤ) ∣ (m : ℤ) ^ 3 - (m₀ : ℤ) ^ 3 := by
      exact (Int.isCoprime_iff_gcd_eq_one.mpr (by decide : Int.gcd 243 32 = 1)).dvd_of_dvd_mul_left hdvd32
    have hm0_mod3 : (m₀ : ℤ) % 3 = 2 := by
      rw [hm0_eq, hd_eq]; omega
    have hm_mod3 : (m : ℤ) % 3 = 2 := by
      have h3 : (3 : ℤ) ∣ (m : ℤ) ^ 3 - (m₀ : ℤ) ^ 3 := dvd_trans (by decide : (3 : ℤ) ∣ 243) hdvd_cube
      rcases h3 with ⟨c, hc⟩
      set qm : ℤ := (m : ℤ) / 3
      set q0 : ℤ := (m₀ : ℤ) / 3
      have hm0' : (m₀ : ℤ) = 3 * q0 + 2 := by omega
      have hcases : (m : ℤ) = 3 * qm ∨ (m : ℤ) = 3 * qm + 1 ∨ (m : ℤ) = 3 * qm + 2 := by omega
      rcases hcases with hm' | hm' | hm'
      · exfalso
        have h9 : (m : ℤ) ^ 3 - (m₀ : ℤ) ^ 3 =
            3 * (9 * qm ^ 3 - 9 * q0 ^ 3 - 18 * q0 ^ 2 - 12 * q0 - 3) + 1 := by
          rw [hm', hm0']; ring
        omega
      · exfalso
        have h9 : (m : ℤ) ^ 3 - (m₀ : ℤ) ^ 3 =
            3 * (9 * qm ^ 3 + 9 * qm ^ 2 + 3 * qm - 9 * q0 ^ 3 - 18 * q0 ^ 2 - 12 * q0 - 3) + 2 := by
          rw [hm', hm0']; ring
        omega
      · omega
    have hdiff3 : ∃ t : ℤ, (m : ℤ) = (m₀ : ℤ) + 3 * t := by
      exact ⟨((m : ℤ) - (m₀ : ℤ)) / 3, by omega⟩
    rcases hdiff3 with ⟨t, ht⟩
    have hfac : (m : ℤ) ^ 3 - (m₀ : ℤ) ^ 3 =
        3 * ((m : ℤ) - (m₀ : ℤ)) * ((m₀ : ℤ) ^ 2 + 3 * (m₀ : ℤ) * t + 3 * t ^ 2) := by
      rw [ht]; ring
    have hdvd81_mul : (81 : ℤ) ∣ ((m : ℤ) - (m₀ : ℤ)) * ((m₀ : ℤ) ^ 2 + 3 * (m₀ : ℤ) * t + 3 * t ^ 2) := by
      rcases hdvd_cube with ⟨c, hc⟩
      refine ⟨c, ?_⟩
      linarith
    have hcop : IsCoprime (81 : ℤ) ((m₀ : ℤ) ^ 2 + 3 * (m₀ : ℤ) * t + 3 * t ^ 2) := by
      have h3not : ¬ (3 : ℤ) ∣ ((m₀ : ℤ) ^ 2 + 3 * (m₀ : ℤ) * t + 3 * t ^ 2) := by
        intro ⟨c, hc⟩
        set q0 : ℤ := (m₀ : ℤ) / 3
        have hm0' : (m₀ : ℤ) = 3 * q0 + 2 := by omega
        have : (m₀ : ℤ) ^ 2 + 3 * (m₀ : ℤ) * t + 3 * t ^ 2 =
            3 * (3 * q0 ^ 2 + 4 * q0 + 1 + (3 * q0 + 2) * t + t ^ 2) + 1 := by
          rw [hm0']; ring
        omega
      have h3cop : IsCoprime (3 : ℤ) ((m₀ : ℤ) ^ 2 + 3 * (m₀ : ℤ) * t + 3 * t ^ 2) :=
        Int.prime_three.coprime_iff_not_dvd.mpr h3not
      simpa [show (81 : ℤ) = 3 ^ 4 by norm_num] using h3cop.pow_left (m := 4)
    have hdvd81 : (81 : ℤ) ∣ (m : ℤ) - (m₀ : ℤ) := hcop.dvd_of_dvd_mul_right hdvd81_mul
    rcases hdvd81 with ⟨c, hc⟩
    omega
  · refine ⟨b, ?_⟩
    have hsub : 32 * m ^ 3 - (d ^ 3 + 12) = 243 * d * b ^ 2 := by omega
    rw [hsub, Nat.mul_div_cancel_left _ (by omega : 0 < 243 * d), sq]

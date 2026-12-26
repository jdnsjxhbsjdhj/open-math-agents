import OMAReductions.R_mo_337954_R1_H2_R1_H2_R1_H3_R1_H3_R1
import Mathlib

-- Credit: @bigdegenenergy

namespace OMA.P_mo_337954_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2

private lemma dvd_of_cube_mul_four (X B C : ℤ) (hBne : B ≠ 0)
    (heq : 4 * X ^ 3 = B ^ 3 * C) : B ∣ X := by
  set g : ℕ := Int.gcd B X
  have hg_pos : 0 < g := Nat.pos_of_ne_zero (by
    intro hg0
    exact hBne (Int.gcd_eq_zero_iff.mp hg0).1)
  have hg_ne : (g : ℤ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hg_pos)
  obtain ⟨B', hB'⟩ := Int.gcd_dvd_left B X
  obtain ⟨X', hX'⟩ := Int.gcd_dvd_right B X
  have hcop : IsCoprime B' X' := by
    rw [Int.isCoprime_iff_gcd_eq_one]
    set k : ℕ := Int.gcd B' X'
    have hgk_dvd_B : ((g * k : ℕ) : ℤ) ∣ B := by
      obtain ⟨b1, hb1⟩ := Int.gcd_dvd_left B' X'
      refine ⟨b1, ?_⟩
      rw [hB', hb1]
      push_cast
      ring
    have hgk_dvd_X : ((g * k : ℕ) : ℤ) ∣ X := by
      obtain ⟨x1, hx1⟩ := Int.gcd_dvd_right B' X'
      refine ⟨x1, ?_⟩
      rw [hX', hx1]
      push_cast
      ring
    have hgk_dvd_g : g * k ∣ g := Int.dvd_gcd hgk_dvd_B hgk_dvd_X
    have hk_dvd_1 : k ∣ 1 := by
      have h1 : g * k ∣ g * 1 := by simpa using hgk_dvd_g
      exact (Nat.mul_dvd_mul_iff_left hg_pos).mp h1
    exact Nat.dvd_one.mp hk_dvd_1
  have heq' : 4 * X' ^ 3 = B' ^ 3 * C := by
    have hmul : (g : ℤ) ^ 3 * (4 * X' ^ 3) = (g : ℤ) ^ 3 * (B' ^ 3 * C) := by
      calc
        (g : ℤ) ^ 3 * (4 * X' ^ 3) = 4 * ((g : ℤ) * X') ^ 3 := by ring
        _ = 4 * X ^ 3 := by rw [← hX']
        _ = B ^ 3 * C := heq
        _ = ((g : ℤ) * B') ^ 3 * C := by rw [hB']
        _ = (g : ℤ) ^ 3 * (B' ^ 3 * C) := by ring
    exact mul_left_cancel₀ (pow_ne_zero 3 hg_ne) hmul
  have hcop3 : IsCoprime (B' ^ 3) (X' ^ 3) := (hcop.pow_left).pow_right
  have hB'3_dvd_4 : B' ^ 3 ∣ 4 := by
    have hmul_dvd : B' ^ 3 ∣ X' ^ 3 * 4 := ⟨C, by linarith⟩
    exact hcop3.dvd_of_dvd_mul_left hmul_dvd
  have hnat_dvd : B'.natAbs ^ 3 ∣ 4 := by
    have h1 : (B' ^ 3).natAbs ∣ (4 : ℤ).natAbs := Int.natAbs_dvd_natAbs.mpr hB'3_dvd_4
    simpa [Int.natAbs_pow] using h1
  have hle4 : B'.natAbs ^ 3 ≤ 4 := Nat.le_of_dvd (by decide) hnat_dvd
  have hB'ne : B' ≠ 0 := by
    intro h0
    apply hBne
    rw [hB', h0, mul_zero]
  have hnat_pos : 0 < B'.natAbs := Int.natAbs_pos.mpr hB'ne
  have hnat_eq1 : B'.natAbs = 1 := by
    by_contra hne1
    have hge2 : 2 ≤ B'.natAbs := by omega
    have hge8 : 8 ≤ B'.natAbs ^ 3 := by
      calc
        8 = 2 ^ 3 := by norm_num
        _ ≤ B'.natAbs ^ 3 := Nat.pow_le_pow_left hge2 3
    omega
  have hB'sq : B' * B' = 1 := by
    rcases Int.natAbs_eq_iff.mp hnat_eq1 with rfl | rfl <;> norm_num
  refine ⟨B' * X', ?_⟩
  calc
    X = (g : ℤ) * X' := hX'
    _ = (g : ℤ) * ((B' * B') * X') := by rw [hB'sq, one_mul]
    _ = ((g : ℤ) * B') * (B' * X') := by ring
    _ = B * (B' * X') := by rw [← hB']

private lemma even_of_booker_four (q : ℤ) (d b : ℕ) (hodd : Odd d)
    (h4q : 4 * q ^ 3 = (d : ℤ) ^ 3 + 243 * (d : ℤ) * (b : ℤ) ^ 2 + 12) :
    2 ∣ q := by
  rcases hodd with ⟨kd, rfl⟩
  rcases Nat.even_or_odd b with ⟨kb, rfl⟩ | ⟨kb, rfl⟩
  · exfalso
    have hmod2 :
        (2 * (kd : ℤ) + 1) ^ 3 + 243 * (2 * (kd : ℤ) + 1) * ((kb : ℤ) + (kb : ℤ)) ^ 2 + 12 =
          2 * (4 * (kd : ℤ) ^ 3 + 6 * (kd : ℤ) ^ 2 + 3 * (kd : ℤ) +
            486 * (2 * (kd : ℤ) + 1) * (kb : ℤ) ^ 2 + 6) + 1 := by
      ring
    push_cast at h4q
    rw [hmod2] at h4q
    omega
  · have h8 : (8 : ℤ) ∣ 4 * q ^ 3 := by
      rw [h4q]
      push_cast
      have hkd : (2 : ℤ) ∣ (kd : ℤ) * ((kd : ℤ) + 1) := by
        rcases Nat.even_or_odd kd with ⟨a, rfl⟩ | ⟨a, rfl⟩
        · exact ⟨(a : ℤ) * (2 * (a : ℤ) + 1), by push_cast; ring⟩
        · exact ⟨(2 * (a : ℤ) + 1) * ((a : ℤ) + 1), by push_cast; ring⟩
      have hkb : (2 : ℤ) ∣ (kb : ℤ) * ((kb : ℤ) + 1) := by
        rcases Nat.even_or_odd kb with ⟨c, rfl⟩ | ⟨c, rfl⟩
        · exact ⟨(c : ℤ) * (2 * (c : ℤ) + 1), by push_cast; ring⟩
        · exact ⟨(2 * (c : ℤ) + 1) * ((c : ℤ) + 1), by push_cast; ring⟩
      rcases hkd with ⟨sd, hsd⟩
      rcases hkb with ⟨sb, hsb⟩
      refine ⟨(kd : ℤ) ^ 3 + 243 * (2 * (kd : ℤ) + 1) * sb + 3 * sd + 60 * (kd : ℤ) + 32, ?_⟩
      linear_combination 12 * hsd + 972 * (2 * (kd : ℤ) + 1) * hsb
    rcases h8 with ⟨k, hk⟩
    have h2q3 : 2 ∣ q ^ 3 := ⟨k, by linarith⟩
    rcases Int.even_or_odd q with ⟨t, rfl⟩ | ⟨t, rfl⟩
    · exact ⟨t, by ring⟩
    · rcases h2q3 with ⟨m, hm⟩
      have hodd3 : (2 * t + 1) ^ 3 = 2 * (4 * t ^ 3 + 6 * t ^ 2 + 3 * t) + 1 := by ring
      omega

end OMA.P_mo_337954_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2

theorem OMA.solution : OMA.R_mo_337954_R1_H2_R1_H2_R1_H3_R1_H3_R1.H2 := by
  intro X B d b hd1 hodd hdb hBne heq
  obtain ⟨q, hq⟩ :=
    OMA.P_mo_337954_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2.dvd_of_cube_mul_four X B
      ((d : ℤ) ^ 3 + 243 * (d : ℤ) * (b : ℤ) ^ 2 + 12) hBne heq
  have h4q : 4 * q ^ 3 = (d : ℤ) ^ 3 + 243 * (d : ℤ) * (b : ℤ) ^ 2 + 12 := by
    apply mul_left_cancel₀ (pow_ne_zero 3 hBne)
    calc
      B ^ 3 * (4 * q ^ 3) = 4 * (B * q) ^ 3 := by ring
      _ = 4 * X ^ 3 := by rw [← hq]
      _ = B ^ 3 * ((d : ℤ) ^ 3 + 243 * (d : ℤ) * (b : ℤ) ^ 2 + 12) := heq
  have h2q : 2 ∣ q :=
    OMA.P_mo_337954_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2.even_of_booker_four q d b hodd h4q
  rcases h2q with ⟨m_int, rfl⟩
  have hm_pos : 0 < m_int := by
    have hpos : 0 < 4 * (2 * m_int) ^ 3 := by
      rw [h4q]
      positivity
    nlinarith [sq_nonneg m_int]
  set m : ℕ := m_int.toNat
  have hm_cast : (m : ℤ) = m_int := Int.toNat_of_nonneg (le_of_lt hm_pos)
  have hXeq : X = 2 * (m : ℤ) * B := by
    rw [hq, hm_cast]
    ring
  have h4m : 4 * (8 * (m : ℤ) ^ 3 - 3) = (d : ℤ) * ((d : ℤ) ^ 2 + 243 * (b : ℤ) ^ 2) := by
    rw [hm_cast]
    linarith
  have hdm : d < 2 * m := by
    have h32 : 32 * (m : ℤ) ^ 3 = (d : ℤ) ^ 3 + 243 * (d : ℤ) * (b : ℤ) ^ 2 + 12 := by
      linarith
    have hdb_z : (d : ℤ) < 9 * (b : ℤ) := by exact_mod_cast hdb
    have hd_pos : (0 : ℤ) < (d : ℤ) := by omega
    have hsq_lt : (d : ℤ) ^ 2 < 81 * (b : ℤ) ^ 2 := by nlinarith
    have hcube_lt : (d : ℤ) ^ 3 < (2 * (m : ℤ)) ^ 3 := by nlinarith
    by_contra hle
    have hle_z : 2 * (m : ℤ) ≤ (d : ℤ) := by omega
    have hm_nn : (0 : ℤ) ≤ 2 * (m : ℤ) := by positivity
    have hpow : (2 * (m : ℤ)) ^ 3 ≤ (d : ℤ) ^ 3 := pow_le_pow_left₀ hm_nn hle_z 3
    linarith
  exact ⟨m, hdm, hXeq, h4m⟩

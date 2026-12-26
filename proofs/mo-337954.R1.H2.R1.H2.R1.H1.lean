import OMAReductions.R_mo_337954_R1_H2_R1_H2_R1
import Mathlib

-- Credit: @bigdegenenergy

namespace OMA.P_mo_337954_R1_H2_R1_H2_R1_H1

private lemma dvd_three_cube_sub (k : ℤ) : (3 : ℤ) ∣ k ^ 3 - k := by
  set q : ℤ := k / 3
  have h : k % 3 = 0 ∨ k % 3 = 1 ∨ k % 3 = 2 := by omega
  rcases h with h0 | h1 | h2
  · refine ⟨q * (9 * q ^ 2 - 1), ?_⟩
    have hk : k = 3 * q := by omega
    rw [hk]
    ring
  · refine ⟨q * (9 * q ^ 2 + 9 * q + 2), ?_⟩
    have hk : k = 3 * q + 1 := by omega
    rw [hk]
    ring
  · refine ⟨(q + 1) * (9 * q ^ 2 + 9 * q + 2), ?_⟩
    have hk : k = 3 * q + 2 := by omega
    rw [hk]
    ring

private lemma dvd_243_hensel (d m : ℕ) (hd3 : d % 3 = 1)
    (hm81 : m % 81 = (6 * d ^ 2 + 74 * d + 3) % 81) :
    (243 : ℤ) ∣ 32 * (m : ℤ) ^ 3 - ((d : ℤ) ^ 3 + 12) := by
  set k : ℤ := ((d / 3 : ℕ) : ℤ)
  have hd_eq : (d : ℤ) = 3 * k + 1 := by omega
  set m0 : ℤ := 6 * (d : ℤ) ^ 2 + 74 * (d : ℤ) + 3
  have hm81z : (m : ℤ) % 81 = m0 % 81 := by
    have hnat : ((m % 81 : ℕ) : ℤ) = (((6 * d ^ 2 + 74 * d + 3) % 81 : ℕ) : ℤ) :=
      congrArg (fun n : ℕ => (n : ℤ)) hm81
    simpa [m0] using hnat
  set t : ℤ := (m : ℤ) / 81 - m0 / 81
  have hm_eq : (m : ℤ) = m0 + 81 * t := by omega
  obtain ⟨r, hr⟩ := dvd_three_cube_sub k
  refine ⟨32 * (m0 ^ 2 * t + 81 * m0 * t ^ 2 + 2187 * t ^ 3) +
    (20736 * k ^ 6 + 297216 * k ^ 5 + 1515648 * k ^ 4 + 3175196 * k ^ 3 +
      2329607 * k ^ 2 + 702168 * k + 75297) + r, ?_⟩
  have h1 : 32 * (m : ℤ) ^ 3 - 32 * m0 ^ 3 =
      243 * (32 * (m0 ^ 2 * t + 81 * m0 * t ^ 2 + 2187 * t ^ 3)) := by
    rw [hm_eq]
    ring
  have h2 : 32 * m0 ^ 3 - ((d : ℤ) ^ 3 + 12) =
      243 * (20736 * k ^ 6 + 297216 * k ^ 5 + 1515648 * k ^ 4 + 3175196 * k ^ 3 +
        2329607 * k ^ 2 + 702168 * k + 75297) + 81 * (k ^ 3 - k) := by
    dsimp only [m0]
    rw [hd_eq]
    ring
  linear_combination h1 + h2 + 81 * hr

end OMA.P_mo_337954_R1_H2_R1_H2_R1_H1

theorem OMA.solution : OMA.R_mo_337954_R1_H2_R1_H2_R1.H1 := by
  intro d m hd6 hdm hdiv hm81
  have hd1 : 1 ≤ d := by omega
  have hm1 : 1 ≤ m := by omega
  have hle : d ^ 3 + 12 ≤ 32 * m ^ 3 := by
    by_cases hd_eq1 : d = 1
    · subst hd_eq1
      have hm3 : 1 ≤ m ^ 3 := one_le_pow₀ hm1
      omega
    · have hd2 : 2 ≤ d := by omega
      have hpow : d ^ 3 < (2 * m) ^ 3 := Nat.pow_lt_pow_left hdm (by decide)
      have hpow' : d ^ 3 < 8 * m ^ 3 := by linarith [show (2 * m) ^ 3 = 8 * m ^ 3 by ring]
      have hd8 : 8 ≤ d ^ 3 := by nlinarith
      omega
  refine ⟨hle, ?_⟩
  have h243z : (243 : ℤ) ∣ ((32 * m ^ 3 - (d ^ 3 + 12) : ℕ) : ℤ) := by
    rw [Nat.cast_sub hle]
    push_cast
    exact OMA.P_mo_337954_R1_H2_R1_H2_R1_H1.dvd_243_hensel d m (by omega) hm81
  have h243 : 243 ∣ 32 * m ^ 3 - (d ^ 3 + 12) := Int.ofNat_dvd.mp h243z
  have hdz : (d : ℤ) ∣ ((32 * m ^ 3 - (d ^ 3 + 12) : ℕ) : ℤ) := by
    rcases hdiv with ⟨q, hq⟩
    have hm3 : 1 ≤ m ^ 3 := one_le_pow₀ hm1
    have hq_nat : 8 * m ^ 3 = d * q + 3 := by omega
    have hqz : 8 * (m : ℤ) ^ 3 = (d : ℤ) * (q : ℤ) + 3 := by exact_mod_cast hq_nat
    refine ⟨4 * (q : ℤ) - (d : ℤ) ^ 2, ?_⟩
    rw [Nat.cast_sub hle]
    push_cast
    linear_combination 4 * hqz
  have hd_dvd : d ∣ 32 * m ^ 3 - (d ^ 3 + 12) := Int.ofNat_dvd.mp hdz
  have hcop3 : Nat.Coprime 3 d :=
    (Nat.Prime.coprime_iff_not_dvd (by decide)).2 (by omega)
  have hcop : Nat.Coprime 243 d := by
    simpa [show (3 : ℕ) ^ 5 = 243 by norm_num] using hcop3.pow_left 5
  exact hcop.mul_dvd_of_dvd_of_dvd h243 hd_dvd

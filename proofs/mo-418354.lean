import OMAStatements.S_mo_418354
import Mathlib

namespace OMA.P_mo_418354

open OMA.S_mo_418354

private lemma torus_parity (p q : ℕ) (hp : 1 ≤ p) (hq : 1 ≤ q) :
    Nat.gcd p q ≤ (p - 1) * (q - 1) + 1 ∧ 2 ∣ ((p - 1) * (q - 1) + 1 - Nat.gcd p q) := by
  set d := Nat.gcd p q
  have hd_pos : 1 ≤ d := Nat.gcd_pos_of_pos_left q (by omega)
  have hdp : d ∣ p := Nat.gcd_dvd_left p q
  have hdq : d ∣ q := Nat.gcd_dvd_right p q
  have hd_le_p : d ≤ p := Nat.le_of_dvd (by omega) hdp
  have hd_le_q : d ≤ q := Nat.le_of_dvd (by omega) hdq
  have hle : d ≤ (p - 1) * (q - 1) + 1 := by
    by_cases hp1 : p = 1
    · subst hp1; simp [d]
    · by_cases hq1 : q = 1
      · subst hq1; simp [d]
      · obtain ⟨a, ha⟩ := hdp
        obtain ⟨b, hb⟩ := hdq
        have ha1 : 1 ≤ a := by nlinarith
        have hb1 : 1 ≤ b := by nlinarith
        by_cases h1 : a = 1 ∧ b = 1
        · rcases h1 with ⟨rfl, rfl⟩
          have hd2 : 2 ≤ d := by omega
          have hp_eq : p = d := by omega
          have hq_eq : q = d := by omega
          rw [hp_eq, hq_eq]
          have hd1 : d - 1 ≥ 1 := by omega
          have : (d - 1) * 1 ≤ (d - 1) * (d - 1) := Nat.mul_le_mul_left _ hd1
          omega
        · by_cases ha_eq : a = 1
          · have hb2 : 2 ≤ b := by omega
            have hp_eq : p = d := by rw [ha, ha_eq, mul_one]
            rw [hp_eq, hb]
            rcases eq_or_lt_of_le hd_pos with hd1 | hd2
            · rw [← hd1]; simp
            · have hdb : d ≤ d * b - 1 := by
                have : 2 * d ≤ d * b := by rw [mul_comm d b]; exact Nat.mul_le_mul_right d hb2
                omega
              have h1d : 1 ≤ d - 1 := by omega
              have : 1 * d ≤ (d - 1) * (d * b - 1) := Nat.mul_le_mul h1d hdb
              omega
          · have ha2 : 2 ≤ a := by omega
            have hpd : d ≤ p - 1 := by
              have : 2 * d ≤ p := by rw [ha, mul_comm d a]; exact Nat.mul_le_mul_right d ha2
              omega
            have hq1 : 1 ≤ q - 1 := by omega
            have : d * 1 ≤ (p - 1) * (q - 1) := Nat.mul_le_mul hpd hq1
            omega
  refine ⟨hle, ?_⟩
  have hmod : ((p - 1) * (q - 1) + 1 - d) % 2 = 0 := by
    rcases Nat.even_or_odd p with ⟨p', hp'⟩ | ⟨p', hp'⟩ <;>
    rcases Nat.even_or_odd q with ⟨q', hq'⟩ | ⟨q', hq'⟩
    · -- both even => gcd even
      have h2d : 2 ∣ d := Nat.dvd_gcd ⟨p', by omega⟩ ⟨q', by omega⟩
      obtain ⟨d', hd'⟩ := h2d
      have : (p - 1) * (q - 1) = (2 * p' - 1) * (2 * q' - 1) := by
        rw [show p = 2 * p' by omega, show q = 2 * q' by omega]
      have hodd_mul : ((2 * p' - 1) * (2 * q' - 1)) % 2 = 1 := by
        have hp_odd : (2 * p' - 1) % 2 = 1 := by omega
        have hq_odd : (2 * q' - 1) % 2 = 1 := by omega
        rw [Nat.mul_mod, hp_odd, hq_odd]
      omega
    · -- p even, q odd => gcd odd
      have h2nd : ¬(2 ∣ d) := fun h => by
        have h2q : 2 ∣ q := h.trans hdq; omega
      have hq_ev : (q - 1) % 2 = 0 := by omega
      have hev_mul : ((p - 1) * (q - 1)) % 2 = 0 := by rw [Nat.mul_mod, hq_ev]; simp
      omega
    · -- p odd, q even => gcd odd
      have h2nd : ¬(2 ∣ d) := fun h => by
        have h2p : 2 ∣ p := h.trans hdp; omega
      have hp_ev : (p - 1) % 2 = 0 := by omega
      have hev_mul : ((p - 1) * (q - 1)) % 2 = 0 := by rw [Nat.mul_mod, hp_ev]; simp
      omega
    · -- both odd => gcd odd
      have h2nd : ¬(2 ∣ d) := fun h => by
        have h2p : 2 ∣ p := h.trans hdp; omega
      have hp_ev : (p - 1) % 2 = 0 := by omega
      have hev_mul : ((p - 1) * (q - 1)) % 2 = 0 := by rw [Nat.mul_mod, hp_ev]; simp
      omega
  exact Nat.dvd_of_mod_eq_zero hmod

end OMA.P_mo_418354

open OMA.P_mo_418354 OMA.S_mo_418354 in
theorem OMA.solution : type_of% @OMA.S_mo_418354.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro c g r hc hcr
    unfold eulerChar
    omega
  · intro g r hr
    unfold eulerChar
    constructor <;> [omega; (intro g' h; omega)]
  · refine ⟨by unfold eulerChar; norm_num, by unfold eulerChar; norm_num,
      fun r hr => ⟨by unfold eulerChar; omega, by norm_num⟩,
      fun r hr => by unfold eulerChar; omega⟩
  · intro p q hp hq
    obtain ⟨hle, hdvd⟩ := torus_parity p q hp hq
    refine ⟨hdvd, hle, ?_⟩
    unfold eulerChar torusGenus
    obtain ⟨k, hk⟩ := hdvd
    rw [hk, Nat.mul_div_cancel_left _ (by norm_num)]
    have hprod : ((p - 1) * (q - 1) : ℤ) = ((p : ℤ) - 1) * ((q : ℤ) - 1) := rfl
    have hk_z : (2 * k : ℤ) = ((p - 1) * (q - 1) : ℤ) + 1 - Nat.gcd p q := by
      have hsub : (p - 1) * (q - 1) + 1 - Nat.gcd p q = 2 * k := hk
      have h1 : (((p - 1) * (q - 1) + 1 - Nat.gcd p q : ℕ) : ℤ) = ((2 * k : ℕ) : ℤ) :=
        congrArg Nat.cast hsub
      rw [Nat.cast_sub hle, Nat.cast_add, Nat.cast_mul, Nat.cast_sub hp, Nat.cast_sub hq] at h1
      push_cast at h1
      linarith
    have h2g : (2 : ℤ) * (((p - 1) * (q - 1) + 1 - Nat.gcd p q) / 2 : ℕ) =
        ((p - 1) * (q - 1) : ℤ) + 1 - Nat.gcd p q := by
      rw [hk, Nat.mul_div_cancel_left _ (by norm_num)]
      have : ((2 * k : ℕ) : ℤ) = 2 * (k : ℤ) := by push_cast; rfl
      linarith
    have heul : (2 : ℤ) - 2 * (((p - 1) * (q - 1) + 1 - Nat.gcd p q) / 2 : ℕ) - Nat.gcd p q =
        1 - ((p : ℤ) - 1) * ((q : ℤ) - 1) := by linarith
    have hfin : (2 : ℤ) - 2 * (k : ℤ) - (Nat.gcd p q : ℤ) = 1 - ((p : ℤ) - 1) * ((q : ℤ) - 1) := by
      rw [hk, Nat.mul_div_cancel_left _ (by norm_num)] at heul
      exact heul
    have : ((p - 1 : ℕ) : ℤ) = (p : ℤ) - 1 := Nat.cast_sub hp
    have : ((q - 1 : ℕ) : ℤ) = (q : ℤ) - 1 := Nat.cast_sub hq
    linear_combination hfin
  · decide
  · intro c₁ g₁ r₁ c₂ g₂ r₂ hc1 hr1
    unfold eulerChar; omega
  · intro k c g r hk hkc hcr
    unfold eulerChar; omega

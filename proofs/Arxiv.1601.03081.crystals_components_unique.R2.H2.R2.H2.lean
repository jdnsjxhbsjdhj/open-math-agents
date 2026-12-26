import OMAReductions.R_Arxiv_1601_03081_crystals_components_unique_R2_H2_R2
import Mathlib

-- Credit: @bigdegenenergy

/-!
Proof of Arxiv.1601.03081.crystals_components_unique.R2.H2.R2.H2:
the smaller cofactor m cannot be a prime power p^e with p | k + 1 or not p | Q.
-/

namespace OMA.P_Arxiv_1601_03081_crystals_components_unique_R2_H2_R2_H2

private lemma odd_pow_dvd_sub_or_add {p e R : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (hR : 1 < R) (hd : p ^ e ∣ (R - 1) * (R + 1)) :
    p ^ e ∣ (R - 1) ∨ p ^ e ∣ (R + 1) := by
  by_cases h1 : p ∣ (R - 1)
  · left
    have hcop : Nat.Coprime (p ^ e) (R + 1) := by
      apply Nat.Coprime.pow_left
      rw [hp.coprime_iff_not_dvd]
      intro h2
      have hd2 : p ∣ (R + 1) - (R - 1) := Nat.dvd_sub h2 h1
      have hsub : (R + 1) - (R - 1) = 2 := by omega
      rw [hsub] at hd2
      have hle := Nat.le_of_dvd (by decide) hd2
      have := hp.two_le
      omega
    exact hcop.dvd_of_dvd_mul_right hd
  · right
    have hcop : Nat.Coprime (p ^ e) (R - 1) := by
      apply Nat.Coprime.pow_left
      exact hp.coprime_iff_not_dvd.mpr h1
    exact hcop.dvd_of_dvd_mul_left hd

end OMA.P_Arxiv_1601_03081_crystals_components_unique_R2_H2_R2_H2

theorem OMA.solution : OMA.R_Arxiv_1601_03081_crystals_components_unique_R2_H2_R2.H2 := by
  intro N q r t m Q R T k hr ht _ hR _ hTR _ hC hm hk hQ _ hqle hm3 hmk hN hN' _ hnd1 hnd2 _ hex
  obtain ⟨p, e, hp, hme, hcases⟩ := hex
  have hm_odd : Odd m := by
    refine ⟨r * t - 1, ?_⟩
    have hrt : 1 ≤ r * t := Nat.mul_pos (by omega) ht
    have hm' : m + 1 = 2 * (r * t) := by rw [hm]; ring
    omega
  have hk_odd : Odd k := by
    refine ⟨R * T - 1, ?_⟩
    have hRT : 1 ≤ R * T := Nat.mul_pos (by omega) (by omega)
    have hk' : k + 1 = 2 * (R * T) := by rw [hk]; ring
    omega
  have he_ne : e ≠ 0 := by
    intro h0
    rw [h0, pow_zero] at hme
    omega
  have hpm : p ∣ m := hme ▸ dvd_pow_self p he_ne
  have hp2 : p ≠ 2 := by
    intro h2
    subst h2
    exact hm_odd.not_two_dvd_nat hpm
  have hdivN : p ^ e ∣ Q * k * (k + 1) := ⟨q * (m + 1), by rw [← hme, ← hN', hN]; ring⟩
  rcases hcases with hpk1 | hpQ
  · have hnpk : ¬ p ∣ k := by
      intro hpk
      have h1 : p ∣ (k + 1) - k := Nat.dvd_sub hpk1 hpk
      simp only [Nat.add_sub_cancel_left] at h1
      exact hp.not_dvd_one h1
    have hcopk : Nat.Coprime (p ^ e) k := (hp.coprime_iff_not_dvd.mpr hnpk).pow_left e
    have hdiv_Qk1 : p ^ e ∣ Q * (k + 1) := by
      have h1 : p ^ e ∣ k * (Q * (k + 1)) := by
        rw [show k * (Q * (k + 1)) = Q * k * (k + 1) by ring]
        exact hdivN
      exact hcopk.dvd_of_dvd_mul_left h1
    have hcop2 : Nat.Coprime (p ^ e) 2 := by
      apply Nat.Coprime.pow_left
      rw [hp.coprime_iff_not_dvd]
      intro h2
      have hle := Nat.le_of_dvd (by decide) h2
      have := hp.two_le
      omega
    have hdiv_RQT : p ^ e ∣ R * (Q * T) := by
      have h1 : p ^ e ∣ 2 * (R * (Q * T)) := by
        have hid : Q * (k + 1) = 2 * (R * (Q * T)) := by rw [hk]; ring
        rwa [hid] at hdiv_Qk1
      exact hcop2.dvd_of_dvd_mul_left h1
    have hRsq : R ^ 2 - 1 = Q * T * (R - T) := by
      zify [show 1 ≤ R ^ 2 by nlinarith only [hR], hTR.le]
      have hCZ : (R : ℤ) ^ 2 + (Q : ℤ) * (T : ℤ) ^ 2 = (Q : ℤ) * (R : ℤ) * (T : ℤ) + 1 := by
        exact_mod_cast hC
      linarith only [hCZ]
    have hRfac : (R - 1) * (R + 1) = Q * T * (R - T) := by
      have hid : (R - 1) * (R + 1) = R ^ 2 - 1 := by
        zify [show 1 ≤ R by omega, show 1 ≤ R ^ 2 by nlinarith only [hR]]
        ring
      rw [hid, hRsq]
    by_cases hpR : p ∣ R
    · have hnpQT : ¬ p ∣ Q * T := by
        intro hpQT
        have hpR2 : p ∣ R ^ 2 := hpR.trans (dvd_pow_self R (by decide))
        have hpR2sub : p ∣ R ^ 2 - 1 := hRsq ▸ dvd_mul_of_dvd_left hpQT (R - T)
        have h1 : p ∣ R ^ 2 - (R ^ 2 - 1) := Nat.dvd_sub hpR2 hpR2sub
        have hsub : R ^ 2 - (R ^ 2 - 1) = 1 := by
          have : 1 ≤ R ^ 2 := by nlinarith only [hR]
          omega
        rw [hsub] at h1
        exact hp.not_dvd_one h1
      have hcopQT : Nat.Coprime (p ^ e) (Q * T) := (hp.coprime_iff_not_dvd.mpr hnpQT).pow_left e
      have hpeR : p ^ e ∣ R := hcopQT.dvd_of_dvd_mul_right hdiv_RQT
      have hmk1 : m ∣ k + 1 := by
        rw [hme, hk]
        exact hpeR.trans ⟨2 * T, by ring⟩
      exact hnd2 hmk1
    · have hcopR : Nat.Coprime (p ^ e) R := (hp.coprime_iff_not_dvd.mpr hpR).pow_left e
      have hpeQT : p ^ e ∣ Q * T := hcopR.dvd_of_dvd_mul_left hdiv_RQT
      have hpeProd : p ^ e ∣ (R - 1) * (R + 1) := hRfac ▸ dvd_mul_of_dvd_left hpeQT (R - T)
      have hm_le_R1 : m ≤ R + 1 := by
        rw [hme]
        rcases OMA.P_Arxiv_1601_03081_crystals_components_unique_R2_H2_R2_H2.odd_pow_dvd_sub_or_add
            hp hp2 (by omega) hpeProd with hsub | hadd
        · exact (Nat.le_of_dvd (by omega) hsub).trans (by omega)
        · exact Nat.le_of_dvd (by omega) hadd
      obtain ⟨c, hc⟩ := hme ▸ hpeQT
      have hcpos : 0 < c := by
        rcases Nat.eq_zero_or_pos c with rfl | hpos
        · simp at hc
          have : 0 < Q * T := Nat.mul_pos (by omega) (by omega)
          omega
        · exact hpos
      have hcancel : q * (m + 1) = 2 * R * c * k := by
        apply Nat.eq_of_mul_eq_mul_left (by omega : 0 < m)
        calc
          m * (q * (m + 1)) = q * m * (m + 1) := by ring
          _ = Q * k * (k + 1) := hN.symm.trans hN'
          _ = 2 * R * (Q * T) * k := by rw [hk]; ring
          _ = m * (2 * R * c * k) := by rw [hc]; ring
      have hmk1 : m + 1 < k := by
        obtain ⟨u, hu⟩ := hm_odd
        obtain ⟨v, hv⟩ := hk_odd
        omega
      have h2R_lt_q : 2 * R < q := by
        have h1 : 2 * R * (m + 1) ≤ 2 * R * c * (m + 1) := by
          have : 2 * R ≤ 2 * R * c := Nat.le_mul_of_pos_right (2 * R) hcpos
          exact Nat.mul_le_mul_right (m + 1) this
        have h2 : 2 * R * c * (m + 1) < 2 * R * c * k :=
          Nat.mul_lt_mul_of_pos_left hmk1 (Nat.mul_pos (by omega) hcpos)
        have h3 : 2 * R * (m + 1) < q * (m + 1) := by
          calc
            2 * R * (m + 1) ≤ 2 * R * c * (m + 1) := h1
            _ < 2 * R * c * k := h2
            _ = q * (m + 1) := hcancel.symm
        exact Nat.lt_of_mul_lt_mul_right h3
      have hmr : 2 * r ≤ 2 * r * t := by simpa using Nat.mul_le_mul_left (2 * r) ht
      omega
  · have hcopQ : Nat.Coprime (p ^ e) Q := (hp.coprime_iff_not_dvd.mpr hpQ).pow_left e
    have hdiv_kk1 : p ^ e ∣ k * (k + 1) := by
      have h1 : p ^ e ∣ Q * (k * (k + 1)) := by simpa only [mul_assoc] using hdivN
      exact hcopQ.dvd_of_dvd_mul_left h1
    by_cases hpk : p ∣ k
    · have hnpk1 : ¬ p ∣ k + 1 := by
        intro hpk1
        have h1 : p ∣ (k + 1) - k := Nat.dvd_sub hpk1 hpk
        simp only [Nat.add_sub_cancel_left] at h1
        exact hp.not_dvd_one h1
      have hcopk1 : Nat.Coprime (p ^ e) (k + 1) := (hp.coprime_iff_not_dvd.mpr hnpk1).pow_left e
      exact hnd1 (hme ▸ hcopk1.dvd_of_dvd_mul_right hdiv_kk1)
    · have hcopk : Nat.Coprime (p ^ e) k := (hp.coprime_iff_not_dvd.mpr hpk).pow_left e
      exact hnd2 (hme ▸ hcopk.dvd_of_dvd_mul_left hdiv_kk1)

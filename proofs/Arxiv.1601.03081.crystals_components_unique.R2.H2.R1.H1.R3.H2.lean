import OMAReductions.R_Arxiv_1601_03081_crystals_components_unique_R2_H2_R1_H1_R3

/-!
# Proof of `Arxiv.1601.03081.crystals_components_unique.R2.H2.R1.H1.R3.H2`

We rule out the three parabolic and orbit-slice cofactor divisibility exclusions:

1. `Q = 4 ∧ (k ∣ q * m ∨ m ∣ Q * k)`: for `2 ≤ t`, the linear system in `(m, k)` gives `m < q^2`,
   contradicting `m + 1 = 2 r t ≥ 2 (q - 1)(q - 2)`. For `t = 1`, `m = 2 q - 3` reduces the
   determinant equation `d m = c(c - 4)` or `d m = 4(q - c)` to `d = 1`, yielding either
   `(c - 4)^2 = 11` or `2 q = 4 c - 3`, both impossible in `ℤ`.
2. `8 t ≤ 7 r ∧ k ∣ m * t`: writing `m t = c k` gives `d := Q t^2 - q c^2 ≥ 1`,
   `2 d r = Q (t - c)`, and `Q t < q c`. Combining with `q t (r - t) = r^2 - 1` and
   `4 c (t - c) ≤ t^2` yields `8 (r - t) < r`, contradicting `8 t ≤ 7 r`.
3. `r ≤ 2 t ∧ 4 t ≤ 3 r ∧ k ∣ m * r`: writing `m r = c k` symmetrically yields
   `8 t^2 (r - t) < r^3`, contradicting `4 (8 t^2 (r - t) - r^3) = (2 t - r)(r^2 + (3 r - 4 t)(r + 4 t)) ≥ 0`.
-/

namespace OMA.Proof_Arxiv_1601_03081_crystals_components_unique_R2_H2_R1_H1_R3_H2

private lemma crystal_t_lt_r {q r t : ℕ} (hr : 1 < r)
    (hc : r ^ 2 + q * t ^ 2 = q * r * t + 1) : t < r := by
  by_contra! hle
  have hmul : q * r * t ≤ q * t ^ 2 := by
    rw [pow_two, ← mul_assoc]
    exact Nat.mul_le_mul_right t (Nat.mul_le_mul_left q hle)
  have hr2 : 4 ≤ r ^ 2 := by nlinarith only [hr]
  omega

private lemma crystal_t_ge_q_sub_two {q r t : ℕ} (hq : 5 ≤ q) (ht : 2 ≤ t) (htr : t < r)
    (hc : r ^ 2 + q * t ^ 2 = q * r * t + 1) : q - 2 ≤ t := by
  have hqi : (5 : ℤ) ≤ q := by exact_mod_cast hq
  have hti : (2 : ℤ) ≤ t := by exact_mod_cast ht
  have htri : (t : ℤ) < r := by exact_mod_cast htr
  have hci : (r : ℤ) ^ 2 + q * t ^ 2 = q * r * t + 1 := by exact_mod_cast hc
  have hr_hi : (r : ℤ) < (q - 1) * t := by
    by_contra! hge
    have hprod : ((r : ℤ) - (q - 1) * t) * (r - t) ≥ 0 := by nlinarith only [hge, htri]
    have ht2 : (t : ℤ) ^ 2 > 1 := by nlinarith only [hti]
    nlinarith only [hci, hprod, ht2]
  have h1 : (t : ℤ) + 1 ≤ r := by omega
  have h2 : (r : ℤ) ≤ (q - 1) * t - 1 := by omega
  have hprod : ((r : ℤ) - (t + 1)) * ((q - 1) * t - 1 - r) ≥ 0 := by nlinarith only [h1, h2]
  have htsq : ((q : ℤ) - 2) * t ≤ t ^ 2 := by nlinarith only [hci, hprod]
  have hres : (q : ℤ) - 2 ≤ t := by nlinarith only [htsq, hti]
  zify [show 2 ≤ q by omega]
  exact hres

private lemma noncubic_div_false {q r t m Q k : ℕ}
    (ht2 : 2 ≤ t) (htr : t < r) (hQ4 : 4 ≤ Q) (hQq : Q < q)
    (hc : r ^ 2 + q * t ^ 2 = q * r * t + 1) (hm : m + 1 = 2 * r * t)
    (hm3 : 3 ≤ m) (hmk : m < k)
    (heqN : (q : ℤ) * m * (m + 1) = Q * k * (k + 1))
    (hdiv : k ∣ q * m ∨ m ∣ Q * k) : False := by
  have hq5 : 5 ≤ q := by omega
  have ht_lo : q - 2 ≤ t := crystal_t_ge_q_sub_two hq5 ht2 htr hc
  have hr_lo : q - 1 ≤ r := by omega
  have hm_lo : 2 * (q - 1) * (q - 2) ≤ m + 1 := by
    have hrt : (q - 1) * (q - 2) ≤ r * t := Nat.mul_le_mul hr_lo ht_lo
    calc 2 * (q - 1) * (q - 2) = 2 * ((q - 1) * (q - 2)) := by ring
      _ ≤ 2 * (r * t) := Nat.mul_le_mul_left 2 hrt
      _ = m + 1 := by rw [hm]; ring
  rcases hdiv with ⟨c, hce⟩ | ⟨c, hce⟩
  · have hceZ : (q : ℤ) * m = k * c := by exact_mod_cast hce
    have hcm : (c : ℤ) * (m + 1) = Q * (k + 1) := by
      have hkpos : (0 : ℤ) < k := by omega
      have hmul : (k : ℤ) * (c * (m + 1)) = k * (Q * (k + 1)) := by
        linear_combination heqN - (m + 1 : ℤ) * hceZ
      exact mul_left_cancel₀ hkpos.ne' hmul
    have hQc : Q < c := by
      have h1 : (Q : ℤ) * (m + 1) < Q * (k + 1) := by nlinarith only [hQ4, hmk]
      have h2 : (Q : ℤ) < c := by nlinarith only [hcm, h1, hm3]
      omega
    have hcq : c < q := by
      have h1 : (q : ℤ) * m < q * k := by nlinarith only [hq5, hmk]
      have h2 : (c : ℤ) < q := by nlinarith only [hceZ, h1, hm3, hmk]
      omega
    have hq6 : 6 ≤ q := by omega
    have hdet_k : ((q : ℤ) * Q - c ^ 2) * k = q * (c - Q) := by
      linear_combination c * hceZ - q * hcm
    have hdet_m : ((q : ℤ) * Q - c ^ 2) * m = c * (c - Q) := by
      linear_combination Q * hceZ - c * hcm
    have hdet_pos : 1 ≤ (q : ℤ) * Q - c ^ 2 := by
      have hki : (0 : ℤ) < k := by omega
      have hrhs : (0 : ℤ) < q * (c - Q) :=
        mul_pos (by omega) (by omega)
      have hpos : (0 : ℤ) < (q : ℤ) * Q - c ^ 2 := by nlinarith only [hdet_k, hki, hrhs]
      omega
    have hm_hi : (m : ℤ) < (q : ℤ) ^ 2 := by
      have hm_le : (m : ℤ) ≤ c * (c - Q) := by
        have hmi : (0 : ℤ) < m := by omega
        nlinarith only [hdet_m, hdet_pos, hmi]
      have hci : (0 : ℤ) < c := by omega
      have hcqZ : (c : ℤ) < q := by exact_mod_cast hcq
      have hQpos : (0 : ℤ) < Q := by omega
      nlinarith only [hm_le, hci, hcqZ, hQpos]
    have hm_loZ : 2 * ((q : ℤ) - 1) * ((q : ℤ) - 2) ≤ (m : ℤ) + 1 := by
      have hcast : ((2 * (q - 1) * (q - 2) : ℕ) : ℤ) ≤ (m : ℤ) + 1 := by exact_mod_cast hm_lo
      have hq1 : ((q - 1 : ℕ) : ℤ) = (q : ℤ) - 1 := by omega
      have hq2 : ((q - 2 : ℕ) : ℤ) = (q : ℤ) - 2 := by omega
      simpa [hq1, hq2] using hcast
    have hq6Z : (6 : ℤ) ≤ q := by exact_mod_cast hq6
    nlinarith only [hm_hi, hm_loZ, hq6Z]
  · have hceZ : (Q : ℤ) * k = m * c := by exact_mod_cast hce
    have hqm : (q : ℤ) * (m + 1) = c * (k + 1) := by
      have hmpos : (0 : ℤ) < m := by omega
      have hmul : (m : ℤ) * (q * (m + 1)) = m * (c * (k + 1)) := by
        linear_combination heqN + (k + 1 : ℤ) * hceZ
      exact mul_left_cancel₀ hmpos.ne' hmul
    have hQc : Q < c := by
      have h1 : (Q : ℤ) * m < Q * k := by nlinarith only [hQ4, hmk]
      have h2 : (Q : ℤ) < c := by nlinarith only [hceZ, h1, hm3]
      omega
    have hcq : c < q := by
      have h1 : (c : ℤ) * (m + 1) < c * (k + 1) := by nlinarith only [hQc, hQ4, hmk]
      have h2 : (c : ℤ) < q := by nlinarith only [hqm, h1, hm3]
      omega
    have hq6 : 6 ≤ q := by omega
    have hdet_m : ((c : ℤ) ^ 2 - q * Q) * m = Q * (q - c) := by
      linear_combination -c * hceZ - Q * hqm
    have hdet_pos : 1 ≤ (c : ℤ) ^ 2 - q * Q := by
      have hmi : (0 : ℤ) < m := by omega
      have hrhs : (0 : ℤ) < Q * (q - c) :=
        mul_pos (by omega) (by omega)
      have hpos : (0 : ℤ) < (c : ℤ) ^ 2 - q * Q := by nlinarith only [hdet_m, hmi, hrhs]
      omega
    have hm_hi : (m : ℤ) < (q : ℤ) ^ 2 := by
      have hm_le : (m : ℤ) ≤ Q * (q - c) := by
        have hmi : (0 : ℤ) < m := by omega
        nlinarith only [hdet_m, hdet_pos, hmi]
      have hQi : (0 : ℤ) < Q := by omega
      have hQqZ : (Q : ℤ) < q := by exact_mod_cast hQq
      have hci : (0 : ℤ) < c := by omega
      nlinarith only [hm_le, hQi, hQqZ, hci]
    have hm_loZ : 2 * ((q : ℤ) - 1) * ((q : ℤ) - 2) ≤ (m : ℤ) + 1 := by
      have hcast : ((2 * (q - 1) * (q - 2) : ℕ) : ℤ) ≤ (m : ℤ) + 1 := by exact_mod_cast hm_lo
      have hq1 : ((q - 1 : ℕ) : ℤ) = (q : ℤ) - 1 := by omega
      have hq2 : ((q - 2 : ℕ) : ℤ) = (q : ℤ) - 2 := by omega
      simpa [hq1, hq2] using hcast
    have hq6Z : (6 : ℤ) ≤ q := by exact_mod_cast hq6
    nlinarith only [hm_hi, hm_loZ, hq6Z]

end OMA.Proof_Arxiv_1601_03081_crystals_components_unique_R2_H2_R1_H1_R3_H2

open OMA.Proof_Arxiv_1601_03081_crystals_components_unique_R2_H2_R1_H1_R3_H2 in
theorem OMA.solution :
    OMA.R_Arxiv_1601_03081_crystals_components_unique_R2_H2_R1_H1_R3.H2 := by
  intro N q r t m Q R T k hr ht hR hT hc hC hm hk hm3 hmk hN1 hN2 _hnd hcases
  have htr : t < r := crystal_t_lt_r hr hc
  have hTR : T < R := crystal_t_lt_r hR hC
  have hQ4 : 4 ≤ Q := by
    set U := R - T
    have hU : 1 ≤ U := by omega
    have hRU : (R : ℤ) = (T : ℤ) + U := by dsimp only [U]; omega
    have hCi : (R : ℤ) ^ 2 + Q * T ^ 2 = Q * R * T + 1 := by exact_mod_cast hC
    have hfac : ((T : ℤ) + U) ^ 2 = (Q : ℤ) * T * U + 1 := by
      rw [hRU] at hCi
      linear_combination hCi
    have hsq : (0 : ℤ) ≤ ((T : ℤ) - U) ^ 2 := sq_nonneg _
    have hTU : (1 : ℤ) ≤ (T : ℤ) * U := by
      have hTi : (1 : ℤ) ≤ T := by exact_mod_cast hT
      have hUi : (1 : ℤ) ≤ U := by exact_mod_cast hU
      nlinarith only [hTi, hUi]
    by_contra! hQle
    have hQ3 : (Q : ℤ) ≤ 3 := by omega
    have hmul : (Q : ℤ) * (T * U) ≤ 3 * (T * U) := by nlinarith only [hQ3, hTU]
    have hTU1 : (T : ℤ) * U ≤ 1 := by nlinarith only [hfac, hsq, hmul]
    have hTi : (1 : ℤ) ≤ T := by exact_mod_cast hT
    have hUi : (1 : ℤ) ≤ U := by exact_mod_cast hU
    have hT1 : T = 1 := by
      have : (T : ℤ) = 1 := by nlinarith only [hTi, hUi, hTU1]
      omega
    have hU1 : U = 1 := by
      have : (U : ℤ) = 1 := by nlinarith only [hTi, hUi, hTU1]
      omega
    have hR2 : R = 2 := by omega
    rw [hT1, hR2] at hk
    omega
  have hQq : Q < q := by
    by_contra! hle
    have h1 : q * (m * (m + 1)) ≤ Q * (m * (m + 1)) := Nat.mul_le_mul_right _ hle
    have h2 : m * (m + 1) < k * (k + 1) := by nlinarith only [hmk]
    have h3 : Q * (m * (m + 1)) < Q * (k * (k + 1)) := Nat.mul_lt_mul_of_pos_left h2 (by omega)
    have hN : q * (m * (m + 1)) = Q * (k * (k + 1)) := by
      have := hN1.symm.trans hN2
      linarith only [this, show q * m * (m + 1) = q * (m * (m + 1)) by ring,
        show Q * k * (k + 1) = Q * (k * (k + 1)) by ring]
    omega
  have hq5 : 5 ≤ q := by omega
  have heqN : (q : ℤ) * m * (m + 1) = Q * k * (k + 1) := by
    exact_mod_cast hN1.symm.trans hN2
  have hfac_r : (q : ℤ) * t * (r - t) = r ^ 2 - 1 := by
    have hci : (r : ℤ) ^ 2 + q * t ^ 2 = q * r * t + 1 := by exact_mod_cast hc
    linear_combination -hci
  rcases hcases with ⟨hQeq, hdiv⟩ | ⟨h87, ⟨c, hce⟩⟩ | ⟨hr2t, h43, ⟨c, hce⟩⟩
  · by_cases ht2 : 2 ≤ t
    · exact noncubic_div_false ht2 htr hQ4 hQq hc hm hm3 hmk heqN hdiv
    · have ht1 : t = 1 := by omega
      have hq_eq : q = r + 1 := by
        rw [ht1] at hc
        have hci : (r : ℤ) ^ 2 + q = q * r + 1 := by
          have : (r : ℤ) ^ 2 + q * (1 : ℤ) ^ 2 = q * r * 1 + 1 := by exact_mod_cast hc
          linarith only [this]
        have hprod : ((r : ℤ) - 1) * (q - r - 1) = 0 := by linear_combination -hci
        rcases mul_eq_zero.mp hprod with h0 | h0 <;> omega
      have hm_eq : (m : ℤ) = 2 * q - 3 := by
        rw [ht1] at hm
        omega
      rcases hdiv with ⟨c, hce⟩ | ⟨c, hce⟩
      · have hceZ : (q : ℤ) * m = k * c := by exact_mod_cast hce
        have hcm : (c : ℤ) * (m + 1) = 4 * (k + 1) := by
          have hkpos : (0 : ℤ) < k := by omega
          have hQ4Z : (Q : ℤ) = 4 := by exact_mod_cast hQeq
          have hmul : (k : ℤ) * (c * (m + 1)) = k * (4 * (k + 1)) := by
            rw [hQ4Z] at heqN
            linear_combination heqN - (m + 1 : ℤ) * hceZ
          exact mul_left_cancel₀ hkpos.ne' hmul
        have h4c : 4 < c := by
          have h1 : (4 : ℤ) * (m + 1) < 4 * (k + 1) := by omega
          have h2 : (4 : ℤ) < c := by nlinarith only [hcm, h1, hm3]
          omega
        have hcq : c < q := by
          have h1 : (q : ℤ) * m < q * k := by nlinarith only [hq5, hmk]
          have h2 : (c : ℤ) < q := by nlinarith only [hceZ, h1, hm3, hmk]
          omega
        have hq6 : 6 ≤ q := by omega
        set d : ℤ := 4 * (q : ℤ) - c ^ 2
        have hdk : d * k = q * (c - 4) := by
          dsimp only [d]; linear_combination c * hceZ - q * hcm
        have hdm : d * m = c * (c - 4) := by
          dsimp only [d]; linear_combination 4 * hceZ - c * hcm
        have hd1 : 1 ≤ d := by
          have hki : (0 : ℤ) < k := by omega
          have hrhs : (0 : ℤ) < q * (c - 4) := mul_pos (by omega) (by omega)
          have hpos : (0 : ℤ) < d := by nlinarith only [hdk, hki, hrhs]
          omega
        have hlin : 2 * (d - 2) * q = 2 * d - 4 * c := by
          have hd_def : (c : ℤ) ^ 2 = 4 * q - d := by dsimp only [d]; ring
          rw [hm_eq] at hdm
          linear_combination hdm - hd_def
        by_cases hd_eq1 : d = 1
        · have hqc : (q : ℤ) = 2 * c - 1 := by
            rw [hd_eq1] at hlin; linarith only [hlin]
          have hsq11 : ((c : ℤ) - 4) ^ 2 = 11 := by
            have hd_val : 4 * (q : ℤ) - c ^ 2 = 1 := hd_eq1
            linear_combination 4 * hqc - hd_val
          by_cases hc7 : (c : ℤ) ≤ 7
          · have : (c : ℤ) - 4 ≤ 3 := by omega
            have : (0 : ℤ) ≤ (c : ℤ) - 4 := by omega
            nlinarith only [hsq11, this, ‹(c : ℤ) - 4 ≤ 3›]
          · have : (4 : ℤ) ≤ (c : ℤ) - 4 := by omega
            nlinarith only [hsq11, this]
        · by_cases hd_eq2 : d = 2
          · rw [hd_eq2] at hlin; omega
          · have hd3 : 3 ≤ d := by omega
            have hq6Z : (6 : ℤ) ≤ q := by exact_mod_cast hq6
            have h4cZ : (5 : ℤ) ≤ c := by omega
            nlinarith only [hlin, hd3, hq6Z, h4cZ]
      · have hceZ : (4 : ℤ) * k = m * c := by
          rw [hQeq] at hce; exact_mod_cast hce
        have hqm : (q : ℤ) * (m + 1) = c * (k + 1) := by
          have hmpos : (0 : ℤ) < m := by omega
          have hQ4Z : (Q : ℤ) = 4 := by exact_mod_cast hQeq
          have hmul : (m : ℤ) * (q * (m + 1)) = m * (c * (k + 1)) := by
            rw [hQ4Z] at heqN
            linear_combination heqN + (k + 1 : ℤ) * hceZ
          exact mul_left_cancel₀ hmpos.ne' hmul
        have h4c : 4 < c := by
          have h1 : (4 : ℤ) * m < 4 * k := by omega
          have h2 : (4 : ℤ) < c := by nlinarith only [hceZ, h1, hm3]
          omega
        have hcq : c < q := by
          have h1 : (c : ℤ) * (m + 1) < c * (k + 1) := by nlinarith only [h4c, hmk]
          have h2 : (c : ℤ) < q := by nlinarith only [hqm, h1, hm3]
          omega
        set d : ℤ := (c : ℤ) ^ 2 - 4 * q
        have hdm : d * m = 4 * (q - c) := by
          dsimp only [d]; linear_combination -c * hceZ - 4 * hqm
        have hd1 : 1 ≤ d := by
          have hmi : (0 : ℤ) < m := by omega
          have hrhs : (0 : ℤ) < 4 * (q - c) := by omega
          have hpos : (0 : ℤ) < d := by nlinarith only [hdm, hmi, hrhs]
          omega
        rw [hm_eq] at hdm
        by_cases hd_eq1 : d = 1
        · rw [hd_eq1] at hdm; omega
        · have hd2 : 2 ≤ d := by omega
          have hq5Z : (5 : ℤ) ≤ q := by exact_mod_cast hq5
          have h4cZ : (5 : ℤ) ≤ c := by omega
          nlinarith only [hdm, hd2, hq5Z, h4cZ]
  · have hc_pos : 0 < c := by
      by_contra! hc0
      have : c = 0 := by omega
      rw [this, mul_zero] at hce
      have : 0 < m * t := Nat.mul_pos (by omega) ht
      omega
    have hceZ : (m : ℤ) * t = k * c := by exact_mod_cast hce
    have hct : c < t := by
      have h1 : (m : ℤ) * t < k * t := by nlinarith only [hmk, ht]
      have h2 : (c : ℤ) < t := by nlinarith only [hceZ, h1, hm3, hmk]
      omega
    have hqcm : (q : ℤ) * c * (m + 1) = Q * t * (k + 1) := by
      have hkpos : (0 : ℤ) < k := by omega
      have hmul : (k : ℤ) * (q * c * (m + 1)) = k * (Q * t * (k + 1)) := by
        linear_combination (t : ℤ) * heqN - (q : ℤ) * (m + 1) * hceZ
      exact mul_left_cancel₀ hkpos.ne' hmul
    have hQt_lt : (Q : ℤ) * t < q * c := by
      have h1 : (Q : ℤ) * t * (m + 1) < Q * t * (k + 1) := by
        have hQtpos : (0 : ℤ) < (Q : ℤ) * t := mul_pos (by omega) (by omega)
        nlinarith only [hQtpos, hmk]
      nlinarith only [hqcm, h1, hm3]
    set d : ℤ := (Q : ℤ) * t ^ 2 - q * c ^ 2
    have hdk : d * k = t * (q * c - Q * t) := by
      dsimp only [d]; linear_combination (q : ℤ) * c * hceZ - t * hqcm
    have hdm1 : d * (m + 1) = Q * t * (t - c) := by
      dsimp only [d]; linear_combination (Q : ℤ) * t * hceZ - c * hqcm
    have hd1 : 1 ≤ d := by
      have hki : (0 : ℤ) < k := by omega
      have hrhs : (0 : ℤ) < t * (q * c - Q * t) := mul_pos (by omega) (by linarith only [hQt_lt])
      have hpos : (0 : ℤ) < d := by nlinarith only [hdk, hki, hrhs]
      omega
    have h2dr : 2 * d * r = Q * (t - c) := by
      have hmZ : (m : ℤ) + 1 = 2 * r * t := by exact_mod_cast hm
      rw [hmZ] at hdm1
      have htpos : (0 : ℤ) < t := by omega
      have hmul : (t : ℤ) * (2 * d * r) = t * (Q * (t - c)) := by linear_combination hdm1
      exact mul_left_cancel₀ htpos.ne' hmul
    have hrt_pos : (0 : ℤ) < (r : ℤ) * t ^ 2 * (r - t) := by
      have hrp : (0 : ℤ) < r := by omega
      have htp : (0 : ℤ) < t ^ 2 := sq_pos_of_pos (by omega)
      have hdp : (0 : ℤ) < (r : ℤ) - t := by omega
      exact mul_pos (mul_pos hrp htp) hdp
    have htc_pos : (0 : ℤ) < (t - c : ℤ) * t * (r - t) := by
      exact mul_pos (mul_pos (by omega) (by omega)) (by omega)
    have h4c : 4 * (c : ℤ) * (t - c) ≤ t ^ 2 := by
      have : (0 : ℤ) ≤ ((t : ℤ) - 2 * c) ^ 2 := sq_nonneg _
      linarith only [this]
    have hchain : 8 * (r : ℤ) * t ^ 2 * (r - t) < t ^ 2 * r ^ 2 := by
      have hs1 : 8 * (r : ℤ) * t ^ 2 * (r - t) ≤ 8 * d * r * t ^ 2 * (r - t) := by
        have hsub : 8 * d * r * t ^ 2 * (r - t) - 8 * r * t ^ 2 * (r - t) =
            8 * (d - 1) * (r * t ^ 2 * (r - t)) := by ring
        have hnn : 0 ≤ 8 * (d - 1) * (r * t ^ 2 * (r - t)) :=
          mul_nonneg (by omega) hrt_pos.le
        linarith only [hsub, hnn]
      have hs2 : 8 * d * r * t ^ 2 * (r - t) = 4 * ((Q : ℤ) * t) * ((t - c) * t * (r - t)) := by
        linear_combination 4 * t ^ 2 * (r - t) * h2dr
      have hs3 : 4 * ((Q : ℤ) * t) * ((t - c) * t * (r - t)) <
          4 * ((q : ℤ) * c) * ((t - c) * t * (r - t)) := by
        have h4 : 4 * ((Q : ℤ) * t) < 4 * ((q : ℤ) * c) := by linarith only [hQt_lt]
        exact mul_lt_mul_of_pos_right h4 htc_pos
      have hs4 : 4 * ((q : ℤ) * c) * ((t - c) * t * (r - t)) =
          (4 * (c : ℤ) * (t - c)) * (r ^ 2 - 1) := by
        linear_combination 4 * (c : ℤ) * (t - c) * hfac_r
      have hs5 : (4 * (c : ℤ) * (t - c)) * (r ^ 2 - 1) ≤ t ^ 2 * (r ^ 2 - 1) := by
        have hr2 : (0 : ℤ) ≤ (r : ℤ) ^ 2 - 1 := by nlinarith only [hr]
        exact mul_le_mul_of_nonneg_right h4c hr2
      have hs6 : (t : ℤ) ^ 2 * (r ^ 2 - 1) < t ^ 2 * r ^ 2 := by
        have htp : (0 : ℤ) < t ^ 2 := sq_pos_of_pos (by omega)
        linarith only [htp]
      linarith only [hs1, hs2, hs3, hs4, hs5, hs6]
    have hfin : (r : ℤ) * t ^ 2 * (8 * (r - t)) < (r : ℤ) * t ^ 2 * r := by
      linarith only [hchain]
    have hrt2 : (0 : ℤ) < (r : ℤ) * t ^ 2 := mul_pos (by omega) (sq_pos_of_pos (by omega))
    have h8lt : 8 * ((r : ℤ) - t) < r := lt_of_mul_lt_mul_left hfin hrt2.le
    omega
  · have hc_pos : 0 < c := by
      by_contra! hc0
      have : c = 0 := by omega
      rw [this, mul_zero] at hce
      have : 0 < m * r := Nat.mul_pos (by omega) (by omega)
      omega
    have hceZ : (m : ℤ) * r = k * c := by exact_mod_cast hce
    have hcr : c < r := by
      have h1 : (m : ℤ) * r < k * r := by nlinarith only [hmk, hr]
      have h2 : (c : ℤ) < r := by nlinarith only [hceZ, h1, hm3, hmk]
      omega
    have hqcm : (q : ℤ) * c * (m + 1) = Q * r * (k + 1) := by
      have hkpos : (0 : ℤ) < k := by omega
      have hmul : (k : ℤ) * (q * c * (m + 1)) = k * (Q * r * (k + 1)) := by
        linear_combination (r : ℤ) * heqN - (q : ℤ) * (m + 1) * hceZ
      exact mul_left_cancel₀ hkpos.ne' hmul
    have hQr_lt : (Q : ℤ) * r < q * c := by
      have h1 : (Q : ℤ) * r * (m + 1) < Q * r * (k + 1) := by
        have hQrpos : (0 : ℤ) < (Q : ℤ) * r := mul_pos (by omega) (by omega)
        nlinarith only [hQrpos, hmk]
      nlinarith only [hqcm, h1, hm3]
    set d : ℤ := (Q : ℤ) * r ^ 2 - q * c ^ 2
    have hdk : d * k = r * (q * c - Q * r) := by
      dsimp only [d]; linear_combination (q : ℤ) * c * hceZ - r * hqcm
    have hdm1 : d * (m + 1) = Q * r * (r - c) := by
      dsimp only [d]; linear_combination (Q : ℤ) * r * hceZ - c * hqcm
    have hd1 : 1 ≤ d := by
      have hki : (0 : ℤ) < k := by omega
      have hrhs : (0 : ℤ) < r * (q * c - Q * r) := mul_pos (by omega) (by linarith only [hQr_lt])
      have hpos : (0 : ℤ) < d := by nlinarith only [hdk, hki, hrhs]
      omega
    have h2dt : 2 * d * t = Q * (r - c) := by
      have hmZ : (m : ℤ) + 1 = 2 * r * t := by exact_mod_cast hm
      rw [hmZ] at hdm1
      have hrpos : (0 : ℤ) < r := by omega
      have hmul : (r : ℤ) * (2 * d * t) = r * (Q * (r - c)) := by linear_combination hdm1
      exact mul_left_cancel₀ hrpos.ne' hmul
    have hrt_pos : (0 : ℤ) < (r : ℤ) * t ^ 2 * (r - t) := by
      exact mul_pos (mul_pos (by omega) (sq_pos_of_pos (by omega))) (by omega)
    have hrc_pos : (0 : ℤ) < (r - c : ℤ) * t * (r - t) := by
      exact mul_pos (mul_pos (by omega) (by omega)) (by omega)
    have h4c : 4 * (c : ℤ) * (r - c) ≤ r ^ 2 := by
      have : (0 : ℤ) ≤ ((r : ℤ) - 2 * c) ^ 2 := sq_nonneg _
      linarith only [this]
    have hchain : 8 * (r : ℤ) * t ^ 2 * (r - t) < r ^ 4 := by
      have hs1 : 8 * (r : ℤ) * t ^ 2 * (r - t) ≤ 8 * d * r * t ^ 2 * (r - t) := by
        have hsub : 8 * d * r * t ^ 2 * (r - t) - 8 * r * t ^ 2 * (r - t) =
            8 * (d - 1) * (r * t ^ 2 * (r - t)) := by ring
        have hnn : 0 ≤ 8 * (d - 1) * (r * t ^ 2 * (r - t)) :=
          mul_nonneg (by omega) hrt_pos.le
        linarith only [hsub, hnn]
      have hs2 : 8 * d * r * t ^ 2 * (r - t) = 4 * ((Q : ℤ) * r) * ((r - c) * t * (r - t)) := by
        linear_combination 4 * r * t * (r - t) * h2dt
      have hs3 : 4 * ((Q : ℤ) * r) * ((r - c) * t * (r - t)) <
          4 * ((q : ℤ) * c) * ((r - c) * t * (r - t)) := by
        have h4 : 4 * ((Q : ℤ) * r) < 4 * ((q : ℤ) * c) := by linarith only [hQr_lt]
        exact mul_lt_mul_of_pos_right h4 hrc_pos
      have hs4 : 4 * ((q : ℤ) * c) * ((r - c) * t * (r - t)) =
          (4 * (c : ℤ) * (r - c)) * (r ^ 2 - 1) := by
        linear_combination 4 * (c : ℤ) * (r - c) * hfac_r
      have hs5 : (4 * (c : ℤ) * (r - c)) * (r ^ 2 - 1) ≤ r ^ 2 * (r ^ 2 - 1) := by
        have hr2 : (0 : ℤ) ≤ (r : ℤ) ^ 2 - 1 := by nlinarith only [hr]
        exact mul_le_mul_of_nonneg_right h4c hr2
      have hs6 : (r : ℤ) ^ 2 * (r ^ 2 - 1) < r ^ 4 := by
        have hrp : (0 : ℤ) < r ^ 2 := sq_pos_of_pos (by omega)
        linarith only [hrp]
      linarith only [hs1, hs2, hs3, hs4, hs5, hs6]
    have hfin : (r : ℤ) * (8 * t ^ 2 * (r - t)) < (r : ℤ) * r ^ 3 := by
      linarith only [hchain]
    have hlt3 : 8 * (t : ℤ) ^ 2 * (r - t) < r ^ 3 := lt_of_mul_lt_mul_left hfin (by omega)
    have hge0 : 0 ≤ 4 * (8 * (t : ℤ) ^ 2 * (r - t) - r ^ 3) := by
      have hid : 4 * (8 * (t : ℤ) ^ 2 * (r - t) - r ^ 3) =
          (2 * t - r) * (r ^ 2 + (3 * r - 4 * t) * (r + 4 * t)) := by ring
      rw [hid]
      have hf1 : 0 ≤ 2 * (t : ℤ) - r := by omega
      have hf2 : 0 ≤ (r : ℤ) ^ 2 + (3 * r - 4 * t) * (r + 4 * t) := by
        have ha : (0 : ℤ) ≤ (r : ℤ) ^ 2 := sq_nonneg _
        have hb : (0 : ℤ) ≤ (3 * (r : ℤ) - 4 * t) * (r + 4 * t) :=
          mul_nonneg (by omega) (by omega)
        linarith only [ha, hb]
      exact mul_nonneg hf1 hf2
    linarith only [hlt3, hge0]

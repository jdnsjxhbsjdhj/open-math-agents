import OMAReductions.R_Arxiv_1601_03081_crystals_components_unique_R2_H2_R1_H1_R3

/-!
# Proof of `Arxiv.1601.03081.crystals_components_unique.R2.H2.R1.H1.R3.H1`

We rule out crystal collisions with `2 ≤ t` and `k ∣ q * m` or `m ∣ Q * k`.

1. From `R^2 + Q T^2 = Q R T + 1` and `3 ≤ m < k`, we obtain `4 ≤ Q < q`, hence `5 ≤ q`.
2. From `r^2 + q t^2 = q r t + 1` with `2 ≤ t < r` and `5 ≤ q`, a quadratic endpoint bound
   yields `q - 2 ≤ t` and `q - 1 ≤ r`, so `m + 1 = 2 r t ≥ 2 (q - 1) (q - 2)`.
3. In either divisibility branch (`k ∣ q * m` or `m ∣ Q * k`), writing the quotient `c`
   forces `Q < c < q` (hence `6 ≤ q`) and yields a linear system in `(m, k)` whose
   positive determinant implies `m < q^2`, contradicting `2 (q - 1) (q - 2) - 1 > q^2`
   for all `q ≥ 6`.
-/

namespace OMA.Proof_Arxiv_1601_03081_crystals_components_unique_R2_H2_R1_H1_R3_H1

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

end OMA.Proof_Arxiv_1601_03081_crystals_components_unique_R2_H2_R1_H1_R3_H1

open OMA.Proof_Arxiv_1601_03081_crystals_components_unique_R2_H2_R1_H1_R3_H1 in
theorem OMA.solution :
    OMA.R_Arxiv_1601_03081_crystals_components_unique_R2_H2_R1_H1_R3.H1 := by
  intro N q r t m Q R T k hr ht2 hR hT hc hC hm hk hm3 hmk hN1 hN2 hdiv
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
  have ht_lo : q - 2 ≤ t := crystal_t_ge_q_sub_two hq5 ht2 htr hc
  have hr_lo : q - 1 ≤ r := by omega
  have hm_lo : 2 * (q - 1) * (q - 2) ≤ m + 1 := by
    have hrt : (q - 1) * (q - 2) ≤ r * t := Nat.mul_le_mul hr_lo ht_lo
    calc 2 * (q - 1) * (q - 2) = 2 * ((q - 1) * (q - 2)) := by ring
      _ ≤ 2 * (r * t) := Nat.mul_le_mul_left 2 hrt
      _ = m + 1 := by rw [hm]; ring
  have heqN : (q : ℤ) * m * (m + 1) = Q * k * (k + 1) := by
    exact_mod_cast hN1.symm.trans hN2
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
      have hrhs : (0 : ℤ) < q * (c - Q) := by
        have hqi : (0 : ℤ) < q := by omega
        have hdiff : (0 : ℤ) < (c : ℤ) - Q := by omega
        exact mul_pos hqi hdiff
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
      have hrhs : (0 : ℤ) < Q * (q - c) := by
        have hQi : (0 : ℤ) < Q := by omega
        have hdiff : (0 : ℤ) < (q : ℤ) - c := by omega
        exact mul_pos hQi hdiff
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

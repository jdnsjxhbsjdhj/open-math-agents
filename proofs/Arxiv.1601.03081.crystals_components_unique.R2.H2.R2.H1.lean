import OMAReductions.R_Arxiv_1601_03081_crystals_components_unique_R2_H2_R2

-- Credit: @ordinarybob

/-!
# Proof of `Arxiv.1601.03081.crystals_components_unique.R2.H2.R2.H1`

We rule out crystal collisions where the larger cofactor `k = p^e` is a prime power.

1. Since `k = 2 R T - 1 ≥ 11` is odd, `p` is an odd prime and `k ∣ q m (m + 1)`.
   Coprimality with `m < k` and parity (`k ≠ m + 1`) forces `p ∣ q`.
2. Since `r^2 + q t^2 = q r t + 1` implies `gcd(p, r) = 1`, if `¬ p ∣ m` then
   `k ∣ q t ≤ (r + 1) t < 2 r t - 1 = m`, contradicting `m < k`. Thus `p ∣ m`.
3. Hence `k ∣ q m`; writing `q m = k d` gives `d (m + 1) = Q (k + 1)`, `Q < d < q`,
   and `(Q q - d^2) m = d (d - Q) > 0`, forcing `m ≤ (q - 1)(q - 5)`.
4. If `2 ≤ t`, the crystal parabola gives `q - 2 ≤ t < r`, so
   `m = 2 r t - 1 ≥ 2 (q - 1)(q - 2) - 1 > (q - 1)(q - 5)`, contradiction.
5. If `t = 1`, then `q = r + 1` and `m = 2 q - 3`, forcing `p = 3`.
   - If `¬ 9 ∣ q`, then `3^(e - 1) ∣ m < 3^e` with `m` odd forces `m = 3^(e - 1)` and `m ∣ k`.
   - If `9 ∣ q`, then `¬ 9 ∣ m`, so `k ∣ 3 q` with `2 q - 3 < k` forces `k = 3 q`,
     yielding `(2 q - 3)(2 q - 2) = 3 Q (3 q + 1)` and `(3 q + 1) ∣ 88`, impossible for `9 ∣ q`.
-/

namespace OMA.P_Arxiv_1601_03081_crystals_components_unique_R2_H2_R2_H1

/-- Lower bound `q - 2 ≤ t` for any solution of `r^2 + q t^2 = q r t + 1` with `q ≥ 5`, `2 ≤ t < r`. -/
private lemma crystal_t_ge {q r t : ℕ} (hq : 5 ≤ q) (ht : 2 ≤ t) (htr : t < r)
    (hc : r ^ 2 + q * t ^ 2 = q * r * t + 1) : q - 2 ≤ t := by
  have hqi : (5 : ℤ) ≤ q := by exact_mod_cast hq
  have hti : (2 : ℤ) ≤ t := by exact_mod_cast ht
  have htri : (t : ℤ) < r := by exact_mod_cast htr
  have hci : (r : ℤ) ^ 2 + q * t ^ 2 = q * r * t + 1 := by exact_mod_cast hc
  have hr_hi : (r : ℤ) < (q - 1) * t := by
    by_contra! hge
    have hprod : ((r : ℤ) - (q - 1) * t) * (r - t) ≥ 0 := by nlinarith
    have ht2 : (t : ℤ) ^ 2 > 1 := by nlinarith
    nlinarith
  have h1 : (t : ℤ) + 1 ≤ r := by omega
  have h2 : (r : ℤ) ≤ (q - 1) * t - 1 := by omega
  have hprod : ((r : ℤ) - (t + 1)) * ((q - 1) * t - 1 - r) ≥ 0 := by nlinarith
  have htsq : ((q : ℤ) - 2) * t ≤ t ^ 2 := by nlinarith
  have htle : (q : ℤ) - 2 ≤ t := by nlinarith
  zify [show 2 ≤ q by omega]
  exact htle

theorem main_proof : OMA.R_Arxiv_1601_03081_crystals_components_unique_R2_H2_R2.H1 := by
  intro N q r t m Q R T k hr ht htr hR hT hTR hc _hC hm hk hQ4 hQq hqr hm3 hmk hN1 hN2
    _hnsq hmdk _hmdk1 _hmnp ⟨p, e, hp, hke⟩
  have hq5 : 5 ≤ q := by omega
  have hr4 : 4 ≤ r := by omega
  have hk11 : 11 ≤ k := by nlinarith only [hR, hT, hk]
  have he1 : 1 ≤ e := by
    by_contra! he0
    have : e = 0 := by omega
    subst this; simp at hke; omega
  have hpk : p ∣ k := hke ▸ dvd_pow_self p (by omega)
  have hp_ne2 : p ≠ 2 := by
    rintro rfl
    rcases hpk with ⟨c, hkc⟩
    have hpar : 2 * c + 1 = 2 * (R * T) := by rw [← hkc, hk]; ring
    omega
  have hp3 : 3 ≤ p := by have := hp.two_le; omega
  have hnp2 : ¬ p ∣ 2 := Nat.not_dvd_of_pos_of_lt (by decide) (by omega)
  have hdivN : k ∣ q * m * (m + 1) := ⟨Q * (k + 1), by rw [← hN1, hN2]; ring⟩
  -- Step 1: p ∣ q
  have hpq : p ∣ q := by
    by_contra hnpq
    have hcopq : Nat.Coprime (p ^ e) q := (hp.coprime_iff_not_dvd.mpr hnpq).pow_left e
    have hdiv_prod : p ^ e ∣ q * (m * (m + 1)) := by
      rw [← hke, ← mul_assoc]; exact hdivN
    have hdiv_mm1 : p ^ e ∣ m * (m + 1) := hcopq.dvd_of_dvd_mul_left hdiv_prod
    by_cases hpm : p ∣ m
    · have hnpm1 : ¬ p ∣ m + 1 := by
        intro hpm1
        have h1 : p ∣ (m + 1) - m := Nat.dvd_sub hpm1 hpm
        simp at h1; exact hp.ne_one h1
      have hcopm1 : Nat.Coprime (p ^ e) (m + 1) := (hp.coprime_iff_not_dvd.mpr hnpm1).pow_left e
      have hkm : k ∣ m := hke ▸ hcopm1.dvd_of_dvd_mul_right hdiv_mm1
      have := Nat.le_of_dvd (by omega) hkm
      omega
    · have hcopm : Nat.Coprime (p ^ e) m := (hp.coprime_iff_not_dvd.mpr hpm).pow_left e
      have hkm1 : k ∣ m + 1 := hke ▸ hcopm.dvd_of_dvd_mul_left hdiv_mm1
      have hkle : k ≤ m + 1 := Nat.le_of_dvd (by omega) hkm1
      have hkeq : k = m + 1 := by omega
      have hpar : 2 * (r * t) + 1 = 2 * (R * T) := by
        calc 2 * (r * t) + 1 = (m + 1) + 1 := by rw [hm]; ring
          _ = k + 1 := by rw [hkeq]
          _ = 2 * (R * T) := by rw [hk]; ring
      omega
  -- Step 2: p ∣ m
  have hpm : p ∣ m := by
    by_contra hnpm
    have hnpr : ¬ p ∣ r := by
      intro hpr
      have h1 : p ∣ r ^ 2 + q * t ^ 2 :=
        dvd_add (dvd_pow hpr (by decide : 2 ≠ 0)) (dvd_mul_of_dvd_left hpq _)
      have h2 : p ∣ q * r * t := dvd_mul_of_dvd_left (dvd_mul_of_dvd_left hpq r) t
      have h3 : p ∣ (r ^ 2 + q * t ^ 2) - q * r * t := Nat.dvd_sub h1 h2
      rw [hc, Nat.add_sub_cancel_left] at h3
      exact hp.not_dvd_one h3
    have hcop_all : Nat.Coprime (p ^ e) (2 * r * m) :=
      (((hp.coprime_iff_not_dvd.mpr hnp2).pow_left e).mul_right
        ((hp.coprime_iff_not_dvd.mpr hnpr).pow_left e)).mul_right
        ((hp.coprime_iff_not_dvd.mpr hnpm).pow_left e)
    have hdiv_rearr : p ^ e ∣ (2 * r * m) * (q * t) := by
      have heq : (2 * r * m) * (q * t) = q * m * (m + 1) := by rw [hm]; ring
      rw [heq, ← hke]; exact hdivN
    have hk_dvd_qt : k ∣ q * t := hke ▸ hcop_all.dvd_of_dvd_mul_left hdiv_rearr
    have hk_le_qt : k ≤ q * t := Nat.le_of_dvd (by positivity) hk_dvd_qt
    have hqt_le : q * t ≤ (r + 1) * t := Nat.mul_le_mul_right t hqr
    nlinarith only [hk_le_qt, hqt_le, hm, hr4, ht, hmk]
  -- Step 3: k ∣ q * m, write q * m = k * d, deduce m ≤ (q - 1) * (q - 5)
  have hnpm1 : ¬ p ∣ m + 1 := by
    intro hpm1
    have h1 : p ∣ (m + 1) - m := Nat.dvd_sub hpm1 hpm
    simp at h1; exact hp.ne_one h1
  have hcop_m1 : Nat.Coprime (p ^ e) (m + 1) := (hp.coprime_iff_not_dvd.mpr hnpm1).pow_left e
  have hk_dvd_qm : k ∣ q * m := hke ▸ hcop_m1.dvd_of_dvd_mul_right (hke ▸ hdivN)
  obtain ⟨d, hd⟩ := hk_dvd_qm
  have hd_rel : d * (m + 1) = Q * (k + 1) := by
    have hmul : k * (d * (m + 1)) = k * (Q * (k + 1)) := by
      calc k * (d * (m + 1)) = (k * d) * (m + 1) := by ring
        _ = q * m * (m + 1) := by rw [← hd]
        _ = Q * k * (k + 1) := by rw [← hN1, hN2]
        _ = k * (Q * (k + 1)) := by ring
    exact Nat.eq_of_mul_eq_mul_left (by omega) hmul
  have hd_lt_q : d < q := by nlinarith only [hd, hmk, hk11, hq5]
  have hQ_lt_d : Q < d := by nlinarith only [hd_rel, hmk, hm3, hQ4]
  have hm_le_bound : (m : ℤ) ≤ ((q : ℤ) - 1) * ((q : ℤ) - 5) := by
    have hdi : (q : ℤ) * m = k * d := by exact_mod_cast hd
    have hreli : (d : ℤ) * (m + 1) = Q * (k + 1) := by exact_mod_cast hd_rel
    have hquad : ((Q : ℤ) * q - d ^ 2) * m = d * (d - Q) := by
      nlinarith only [hdi, hreli]
    have hQi : (4 : ℤ) ≤ Q := by exact_mod_cast hQ4
    have hQdi : (Q : ℤ) < d := by exact_mod_cast hQ_lt_d
    have hdqi : (d : ℤ) < q := by exact_mod_cast hd_lt_q
    have hddQ : (0 : ℤ) < d * (d - Q) := by nlinarith only [hQi, hQdi]
    have hmi : (0 : ℤ) < m := by exact_mod_cast (by omega : 0 < m)
    have hcoeff : (1 : ℤ) ≤ (Q : ℤ) * q - d ^ 2 := by nlinarith only [hquad, hddQ, hmi]
    nlinarith only [hquad, hcoeff, hmi, hQi, hQdi, hdqi]
  -- Step 4: Split into t ≥ 2 (parabola contradiction) vs t = 1 (p = 3 analysis)
  by_cases ht2 : 2 ≤ t
  · have hq_le_t : q - 2 ≤ t := crystal_t_ge hq5 ht2 htr hc
    have hqi : (5 : ℤ) ≤ q := by exact_mod_cast hq5
    have hti : (q : ℤ) - 2 ≤ t := by
      have : ((q - 2 : ℕ) : ℤ) ≤ t := by exact_mod_cast hq_le_t
      omega
    have hri : (q : ℤ) - 1 ≤ r := by
      have : (t : ℤ) < r := by exact_mod_cast htr
      omega
    have hmi : (m : ℤ) + 1 = 2 * r * t := by exact_mod_cast hm
    nlinarith only [hm_le_bound, hqi, hti, hri, hmi]
  · have ht1 : t = 1 := by omega
    subst ht1
    have hq_eq : q = r + 1 := by nlinarith only [hc, hr]
    have hm_eq : m = 2 * q - 3 := by omega
    -- Since p ∣ q and p ∣ m = 2 * q - 3, we have p ∣ 3, so p = 3!
    have hp3_dvd : p ∣ 3 := by
      have h1 : p ∣ 2 * q := dvd_mul_of_dvd_right hpq 2
      have h2 : p ∣ 2 * q - m := Nat.dvd_sub h1 hpm
      have h3 : 2 * q - m = 3 := by omega
      rwa [h3] at h2
    have hp_eq3 : p = 3 := by
      have := Nat.le_of_dvd (by decide) hp3_dvd
      omega
    subst hp_eq3
    by_cases h9q : 9 ∣ q
    · -- 9 ∣ q implies ¬ 9 ∣ m, so k ∣ 3 * q, forcing k = 3 * q and (3 * q + 1) ∣ 88
      have hn9m : ¬ 9 ∣ m := by
        intro h9m
        have h1 : 9 ∣ 2 * q := dvd_mul_of_dvd_right h9q 2
        have h2 : 9 ∣ 2 * q - m := Nat.dvd_sub h1 h9m
        have h3 : 2 * q - m = 3 := by omega
        rw [h3] at h2
        omega
      rcases hpm with ⟨m', hm'⟩
      have hn3m' : ¬ 3 ∣ m' := by
        intro ⟨u, hu⟩
        exact hn9m ⟨u, by rw [hm', hu]; ring⟩
      have hcop_m' : Nat.Coprime (3 ^ e) m' :=
        ((by decide : Nat.Prime 3).coprime_iff_not_dvd.mpr hn3m').pow_left e
      have hk_dvd_3q : k ∣ 3 * q := by
        have hdiv : 3 ^ e ∣ (3 * q) * m' := by
          have : (3 * q) * m' = q * m := by rw [hm']; ring
          rw [this, ← hke]; exact ⟨d, hd⟩
        exact hke ▸ hcop_m'.dvd_of_dvd_mul_right hdiv
      obtain ⟨c, hc3q⟩ := hk_dvd_3q
      have hc_pos : 1 ≤ c := by
        by_contra! hc0
        have : c = 0 := by omega
        subst this; simp at hc3q; omega
      have hq9 : 9 ≤ q := Nat.le_of_dvd (by omega) h9q
      have hm_add3 : m + 3 = 2 * q := by omega
      have hc1 : c = 1 := by
        by_contra hc_ne1
        have hc2 : 2 ≤ c := by omega
        nlinarith only [hc3q, hmk, hm_add3, hq9, hc2]
      have hk_eq : k = 3 * q := by rw [hc1, mul_one] at hc3q; exact hc3q.symm
      have hQeq : (2 * q - 3) * (2 * q - 2) = 3 * Q * (3 * q + 1) := by
        have hmul : q * ((2 * q - 3) * (2 * q - 2)) = q * (3 * Q * (3 * q + 1)) := by
          have hm1 : m + 1 = 2 * q - 2 := by omega
          calc q * ((2 * q - 3) * (2 * q - 2)) = q * m * (m + 1) := by rw [← hm_eq, ← hm1]; ring
            _ = Q * k * (k + 1) := by rw [← hN1, hN2]
            _ = q * (3 * Q * (3 * q + 1)) := by rw [hk_eq]; ring
        exact Nat.eq_of_mul_eq_mul_left (by omega) hmul
      have hdvd88 : (3 * q + 1) ∣ 88 := by
        have hid : 9 * ((2 * q - 3) * (2 * q - 2)) + 38 * (3 * q + 1) =
            4 * (3 * q + 1) ^ 2 + 88 := by
          zify [show 3 ≤ 2 * q by omega, show 2 ≤ 2 * q by omega]
          ring
        have h1 : (3 * q + 1) ∣ 9 * ((2 * q - 3) * (2 * q - 2)) + 38 * (3 * q + 1) := by
          rw [hQeq]
          exact dvd_add ⟨27 * Q, by ring⟩ ⟨38, by ring⟩
        rw [hid] at h1
        have h2 : (3 * q + 1) ∣ 4 * (3 * q + 1) ^ 2 := ⟨4 * (3 * q + 1), by ring⟩
        have h3 := Nat.dvd_sub h1 h2
        simpa [Nat.add_sub_cancel_left] using h3
      have hq_le29 : q ≤ 29 := by
        have := Nat.le_of_dvd (by decide) hdvd88
        omega
      rcases h9q with ⟨u, hu⟩
      have hu_range : u = 1 ∨ u = 2 ∨ u = 3 := by omega
      rw [hu] at hdvd88
      rcases hu_range with rfl | rfl | rfl <;> norm_num at hdvd88
    · -- ¬ 9 ∣ q implies 3^(e - 1) ∣ m < 3^e with m odd, forcing m = 3^(e - 1) and m ∣ k
      rcases hpq with ⟨q', hq'⟩
      have hn3q' : ¬ 3 ∣ q' := by
        intro ⟨u, hu⟩
        exact h9q ⟨u, by rw [hq', hu]; ring⟩
      have hcop_q' : Nat.Coprime (3 ^ e) q' :=
        ((by decide : Nat.Prime 3).coprime_iff_not_dvd.mpr hn3q').pow_left e
      have hk_dvd_3m : 3 ^ e ∣ 3 * m := by
        have hdiv : 3 ^ e ∣ (3 * m) * q' := by
          have : (3 * m) * q' = q * m := by rw [hq']; ring
          rw [this, ← hke]; exact ⟨d, hd⟩
        exact hcop_q'.dvd_of_dvd_mul_right hdiv
      have hpow_eq : 3 ^ e = 3 * 3 ^ (e - 1) := by
        cases e with
        | zero => omega
        | succ e' => simp [pow_succ, mul_comm]
      have hdvd_m : 3 ^ (e - 1) ∣ m := by
        rw [hpow_eq] at hk_dvd_3m
        exact (Nat.mul_dvd_mul_iff_left (by decide : 0 < 3)).mp hk_dvd_3m
      obtain ⟨c, hcm⟩ := hdvd_m
      have hc_lt3 : c < 3 := by
        by_contra! hc3
        have hpow_pos : 1 ≤ 3 ^ (e - 1) := Nat.one_le_pow (e - 1) 3 (by decide)
        have : 3 ^ e ≤ m := by rw [hpow_eq, hcm]; nlinarith only [hc3, hpow_pos]
        omega
      have hc_pos : 1 ≤ c := by
        by_contra! hc0
        have : c = 0 := by omega
        subst this; simp at hcm; omega
      have hc_ne2 : c ≠ 2 := by
        rintro rfl
        have hpar : 3 ^ (e - 1) * 2 + 1 = 2 * r := by rw [← hcm, hm]; ring
        omega
      have hc1 : c = 1 := by omega
      have hm_pow : m = 3 ^ (e - 1) := by rw [hc1, mul_one] at hcm; exact hcm
      exact hmdk ⟨3, by rw [hke, hpow_eq, hm_pow]; ring⟩

end OMA.P_Arxiv_1601_03081_crystals_components_unique_R2_H2_R2_H1

theorem OMA.solution : OMA.R_Arxiv_1601_03081_crystals_components_unique_R2_H2_R2.H1 :=
  OMA.P_Arxiv_1601_03081_crystals_components_unique_R2_H2_R2_H1.main_proof

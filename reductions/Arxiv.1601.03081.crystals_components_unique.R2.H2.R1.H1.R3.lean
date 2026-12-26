import OMAReductions.R_Arxiv_1601_03081_crystals_components_unique_R2_H2_R1
import Mathlib

-- Credit: @bigdegenenergy

/-! Structural reduction of the multi-prime larger-cofactor crystal collision step.
Separates elementary cofactor-divisibility and orbit-slice exclusions from the residual
cubic (`t = 1`) and non-cubic (`2 ≤ t`) branches, propagating `T ≥ 2`, `Q^2 < 2 * (k + 1)`,
`¬ IsSquare (q * Q)`, universal reduced-cofactor lower bounds `4 * (m + 1) < q * v^2` and
`m + 1 < Q * v^2`, the parabolic cubic congruence `4 ∣ q ∨ 4 ∣ q - 1`, and the existence
of a prime divisor of `k` not dividing `m` in the non-cubic branch. -/

namespace OMA.R_Arxiv_1601_03081_crystals_components_unique_R2_H2_R1_H1_R3

private theorem crystal_bounds {q r t : ℕ} (hr : 1 < r) (ht : 0 < t)
    (h : r^2 + q * t^2 = q * r * t + 1) :
    t < r ∧ 3 ≤ q ∧ q ≤ r + 1 ∧ (4 ≤ q ∨ (q = 3 ∧ r = 2 ∧ t = 1)) := by
  have htr : t < r := by
    by_contra! hle
    have hmul : q * r * t ≤ q * t^2 := by
      rw [pow_two, ← mul_assoc]
      exact Nat.mul_le_mul_right t (Nat.mul_le_mul_left q hle)
    have hr2 : 4 ≤ r^2 := by nlinarith only [hr]
    omega
  set d := r - t with hd_def
  have hd1 : 1 ≤ d := by omega
  have hr_eq : r = t + d := by omega
  have hZ : (r : ℤ)^2 + (q : ℤ) * (t : ℤ)^2 = (q : ℤ) * r * t + 1 := by exact_mod_cast h
  have hrdZ : (r : ℤ) = (t : ℤ) + d := by exact_mod_cast hr_eq
  have hfac : ((r : ℤ) - 1) * ((r : ℤ) + 1) = (q : ℤ) * t * d := by
    rw [hrdZ] at hZ ⊢
    linear_combination hZ
  have htd : (r : ℤ) - 1 ≤ (t : ℤ) * d := by
    have h0 : 0 ≤ ((t : ℤ) - 1) * ((d : ℤ) - 1) := by
      have ht1 : (1 : ℤ) ≤ t := by exact_mod_cast ht
      have hd1Z : (1 : ℤ) ≤ d := by exact_mod_cast hd1
      nlinarith only [ht1, hd1Z]
    nlinarith only [h0, hrdZ]
  have hq_le : q ≤ r + 1 := by
    have hr1 : (0 : ℤ) < (r : ℤ) - 1 := by omega
    have hq0 : (0 : ℤ) ≤ q := by positivity
    have h1 : (q : ℤ) * ((r : ℤ) - 1) ≤ (q : ℤ) * ((t : ℤ) * d) :=
      mul_le_mul_of_nonneg_left htd hq0
    have h2 : (q : ℤ) * ((r : ℤ) - 1) ≤ ((r : ℤ) + 1) * ((r : ℤ) - 1) := by
      nlinarith only [h1, hfac]
    have h3 : (q : ℤ) ≤ (r : ℤ) + 1 := le_of_mul_le_mul_right h2 hr1
    omega
  have hsq : (0 : ℤ) ≤ ((t : ℤ) - d)^2 := sq_nonneg _
  have htd1 : (1 : ℤ) ≤ (t : ℤ) * d := by
    have ht1 : (1 : ℤ) ≤ t := by exact_mod_cast ht
    have hd1Z : (1 : ℤ) ≤ d := by exact_mod_cast hd1
    nlinarith only [ht1, hd1Z]
  have hq_ge3 : 3 ≤ q := by
    by_contra! hlt
    have hq2 : (q : ℤ) ≤ 2 := by omega
    have hmul : (q : ℤ) * ((t : ℤ) * d) ≤ 2 * ((t : ℤ) * d) := by nlinarith only [hq2, htd1]
    nlinarith only [hfac, hrdZ, hsq, htd1, hmul]
  refine ⟨htr, hq_ge3, hq_le, ?_⟩
  by_cases hq4 : 4 ≤ q
  · exact Or.inl hq4
  · right
    have hq3 : q = 3 := by omega
    have htd_le : (t : ℤ) * d ≤ 1 := by
      have hq3Z : (q : ℤ) = 3 := by exact_mod_cast hq3
      nlinarith only [hfac, hrdZ, hsq, hq3Z]
    have ht1Z : (1 : ℤ) ≤ t := by exact_mod_cast ht
    have hd1Z : (1 : ℤ) ≤ d := by exact_mod_cast hd1
    have ht1 : t = 1 := by
      have : (t : ℤ) = 1 := by nlinarith only [ht1Z, hd1Z, htd_le]
      omega
    have hd_eq : d = 1 := by
      have : (d : ℤ) = 1 := by nlinarith only [ht1Z, hd1Z, htd_le]
      omega
    exact ⟨hq3, by omega, ht1⟩

private theorem vieta_min_ge {q r t : ℕ} (hq : 4 ≤ q) (ht2 : 2 ≤ t) (hu2 : 2 ≤ r - t)
    (h : r^2 + q * t^2 = q * r * t + 1) : q - 2 ≤ t ∧ q - 2 ≤ r - t := by
  set u := r - t with hu_def
  have hr_eq : r = t + u := by omega
  have heq : t^2 + u^2 = (q - 2) * t * u + 1 := by
    zify [show 2 ≤ q by omega]
    have hZ : (r : ℤ)^2 + (q : ℤ) * (t : ℤ)^2 = (q : ℤ) * r * t + 1 := by exact_mod_cast h
    have hrZ : (r : ℤ) = (t : ℤ) + u := by exact_mod_cast hr_eq
    rw [hrZ] at hZ
    linear_combination hZ
  have aux : ∀ a b : ℕ, 2 ≤ a → a ≤ b → a^2 + b^2 = (q - 2) * a * b + 1 → q - 2 ≤ a := by
    intro a b ha hab hab_eq
    have heZ : (a : ℤ)^2 + (b : ℤ)^2 = ((q - 2 : ℕ) : ℤ) * a * b + 1 := by exact_mod_cast hab_eq
    set w : ℤ := ((q - 2 : ℕ) : ℤ) * a - b with hw_def
    have hwb : w * (b : ℤ) = (a : ℤ)^2 - 1 := by
      rw [hw_def]
      linear_combination -heZ
    have ha2 : (2 : ℤ) ≤ a := by exact_mod_cast ha
    have habZ : (a : ℤ) ≤ b := by exact_mod_cast hab
    have hw_pos : 1 ≤ w := by
      by_contra! hw0
      have hnon : w * (b : ℤ) ≤ 0 := by nlinarith only [hw0, ha2, habZ]
      nlinarith only [hwb, hnon, ha2]
    have hw_lt : w < a := by
      by_contra! hwa
      have h1 : (a : ℤ) * (a : ℤ) ≤ w * (b : ℤ) := by nlinarith only [hwa, ha2, habZ]
      nlinarith only [hwb, h1]
    have hb_le : (b : ℤ) ≤ (a : ℤ)^2 - 1 := by
      have h1 : (b : ℤ) ≤ w * (b : ℤ) := by nlinarith only [hw_pos, ha2, habZ]
      linarith only [h1, hwb]
    have hsum : ((q - 2 : ℕ) : ℤ) * a < ((a : ℤ) + 1) * a := by
      nlinarith only [hw_def, hw_lt, hb_le, ha2]
    have ha0 : (0 : ℤ) < a := by omega
    have hltZ : ((q - 2 : ℕ) : ℤ) < (a : ℤ) + 1 := lt_of_mul_lt_mul_right hsum ha0.le
    omega
  rcases le_total t u with htu | hut
  · have h1 := aux t u ht2 htu heq
    exact ⟨h1, le_trans h1 htu⟩
  · have h1 := aux u t hu2 hut (by linarith only [heq])
    exact ⟨le_trans h1 hut, h1⟩

private theorem q_sq_lt_two_mul_succ {q r t m : ℕ}
    (hr : 1 < r) (ht2 : 2 ≤ t) (htr : t < r) (hq4 : 4 ≤ q)
    (hc : r^2 + q * t^2 = q * r * t + 1) (hm : m + 1 = 2 * r * t) :
    q^2 < 2 * (m + 1) := by
  by_cases hu1 : r - t = 1
  · have ht_eq : t = r - 1 := by omega
    have hr3 : 3 ≤ r := by omega
    have hq_eq : q = r + 1 := by
      zify [show 1 ≤ r by omega] at hc ht_eq ⊢
      rw [ht_eq] at hc
      have hfac : ((r : ℤ) - 1) * ((q : ℤ) - r - 1) = 0 := by linear_combination -hc
      rcases mul_eq_zero.mp hfac with h0 | h0 <;> omega
    have hm_eq : m + 1 = 2 * r * (r - 1) := by rw [hm, ht_eq]
    zify [show 1 ≤ r by omega] at hm_eq hq_eq hr3 ⊢
    rw [hq_eq]
    nlinarith only [hm_eq, hr3, sq_nonneg ((r : ℤ) - 3)]
  · have hu2 : 2 ≤ r - t := by omega
    obtain ⟨h1, h2⟩ := vieta_min_ge hq4 ht2 hu2 hc
    have hrt : 2 * (q - 2) ≤ r := by omega
    zify [show 2 ≤ q by omega] at h1 hrt hm ⊢
    have hq4Z : (4 : ℤ) ≤ q := by exact_mod_cast hq4
    have hprod : 2 * ((q : ℤ) - 2) * ((q : ℤ) - 2) ≤ (r : ℤ) * t := by
      nlinarith only [h1, hrt, hq4Z]
    nlinarith only [hm, hprod, hq4Z, sq_nonneg ((q : ℤ) - 4)]

private theorem nonsquare_qQ {q Q m k : ℕ} (hQ : 0 < Q) (hQq : Q < q) (hqm : q ≤ m + 1)
    (h : q * m * (m + 1) = Q * k * (k + 1)) : ¬ IsSquare (q * Q) := by
  rintro ⟨s, hs⟩
  let A := q * (2 * m + 1)
  let B := s * (2 * k + 1)
  have he : A^2 + q * Q = B^2 + q * q := by
    dsimp [A, B]
    have h1 := congrArg (fun x : ℕ => 4 * q * x) h
    have h2 := congrArg (fun x : ℕ => x * (2 * k + 1)^2) hs
    nlinarith only [h1, h2]
  have hlt : B < A := by
    by_contra! hle
    have hsq : A^2 ≤ B^2 := Nat.pow_le_pow_left hle 2
    have hqQ : q * Q < q * q := Nat.mul_lt_mul_of_pos_left hQq (by omega)
    omega
  have hAB : A ≤ A^2 - B^2 := by
    have h1 : A * (B + 1) ≤ A * A := Nat.mul_le_mul_left A (by omega)
    have h2 : B * B ≤ A * B := Nat.mul_le_mul_right B hlt.le
    have hsub := Nat.sub_add_cancel (Nat.pow_le_pow_left hlt.le 2)
    nlinarith only [h1, h2, hsub]
  have hq2 : q * q ≤ A := Nat.mul_le_mul_left q (by omega)
  have hpos : 0 < q * Q := Nat.mul_pos (by omega) hQ
  omega

private theorem reduced_cofactor_bounds {q Q m k : ℕ}
    (hQ : 0 < Q) (hm0 : 0 < m) (hmk : m < k)
    (hEq : q * m * (m + 1) = Q * k * (k + 1)) :
    4 * (m + 1) < q * (k / Nat.gcd m k)^2 ∧ m + 1 < Q * (k / Nat.gcd m k)^2 := by
  set g := Nat.gcd m k with hg_def
  have hg_pos : 0 < g := Nat.gcd_pos_of_pos_left k hm0
  set u := m / g with hu_def
  set v := k / g with hv_def
  have hm_eq : m = g * u := (Nat.mul_div_cancel' (Nat.gcd_dvd_left m k)).symm
  have hk_eq : k = g * v := (Nat.mul_div_cancel' (Nat.gcd_dvd_right m k)).symm
  have hu_pos : 0 < u := by
    rcases Nat.eq_zero_or_pos u with hu0 | hpos
    · rw [hu0, mul_zero] at hm_eq
      omega
    · exact hpos
  have huv : u < v := by
    by_contra! hle
    have : g * v ≤ g * u := Nat.mul_le_mul_left g hle
    omega
  have hEq_g : q * u * (m + 1) = Q * v * (k + 1) := by
    apply Nat.eq_of_mul_eq_mul_left hg_pos
    calc
      g * (q * u * (m + 1)) = q * (g * u) * (m + 1) := by ring
      _ = q * m * (m + 1) := by rw [← hm_eq]
      _ = Q * k * (k + 1) := hEq
      _ = g * (Q * v * (k + 1)) := by rw [hk_eq]; ring
  have hQv_lt : Q * v < q * u := by
    by_contra! hle
    have hQv_pos : 0 < Q * v := Nat.mul_pos hQ (by omega)
    have h1 : q * u * (m + 1) < Q * v * (k + 1) :=
      Nat.mul_lt_mul_of_le_of_lt hle (by omega) hQv_pos
    omega
  have hEqZ : (q : ℤ) * u * (g * u + 1) = (Q : ℤ) * v * (g * v + 1) := by
    have hmZ : (m : ℤ) = (g : ℤ) * u := by exact_mod_cast hm_eq
    have hkZ : (k : ℤ) = (g : ℤ) * v := by exact_mod_cast hk_eq
    have h0 : (q : ℤ) * u * ((m : ℤ) + 1) = (Q : ℤ) * v * ((k : ℤ) + 1) := by exact_mod_cast hEq_g
    rwa [hmZ, hkZ] at h0
  set Δ : ℤ := (Q : ℤ) * v^2 - (q : ℤ) * u^2 with hΔ_def
  have hΔg : (q : ℤ) * u - (Q : ℤ) * v = g * Δ := by
    rw [hΔ_def]
    linear_combination hEqZ
  have hΔ1 : 1 ≤ Δ := by
    by_contra! hΔ0
    have hgZ : (0 : ℤ) < g := by exact_mod_cast hg_pos
    have hnon : (g : ℤ) * Δ ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hgZ.le (by omega)
    have hpos : (0 : ℤ) < (q : ℤ) * u - (Q : ℤ) * v := by
      have : (Q : ℤ) * v < (q : ℤ) * u := by exact_mod_cast hQv_lt
      omega
    linarith only [hΔg, hnon, hpos]
  have hΔk : Δ * ((k : ℤ) + 1) = (q : ℤ) * u * ((v : ℤ) - u) := by
    have hkZ : (k : ℤ) = (g : ℤ) * v := by exact_mod_cast hk_eq
    calc
      Δ * ((k : ℤ) + 1) = (g * Δ) * v + Δ := by rw [hkZ]; ring
      _ = ((q : ℤ) * u - (Q : ℤ) * v) * v + ((Q : ℤ) * v^2 - (q : ℤ) * u^2) := by
        rw [← hΔg, hΔ_def]
      _ = (q : ℤ) * u * ((v : ℤ) - u) := by ring
  have hΔm : Δ * ((m : ℤ) + 1) = (Q : ℤ) * v * ((v : ℤ) - u) := by
    have hmZ : (m : ℤ) = (g : ℤ) * u := by exact_mod_cast hm_eq
    calc
      Δ * ((m : ℤ) + 1) = (g * Δ) * u + Δ := by rw [hmZ]; ring
      _ = ((q : ℤ) * u - (Q : ℤ) * v) * u + ((Q : ℤ) * v^2 - (q : ℤ) * u^2) := by
        rw [← hΔg, hΔ_def]
      _ = (Q : ℤ) * v * ((v : ℤ) - u) := by ring
  have hbound1Z : 4 * ((m : ℤ) + 1) < (q : ℤ) * (v : ℤ)^2 := by
    have hmkZ : (m : ℤ) < k := by exact_mod_cast hmk
    have hk0 : (0 : ℤ) ≤ (k : ℤ) + 1 := by positivity
    have hq0 : (0 : ℤ) ≤ q := by positivity
    have hsq : (0 : ℤ) ≤ (2 * (u : ℤ) - v)^2 := sq_nonneg _
    have h1 : 4 * ((k : ℤ) + 1) ≤ 4 * (Δ * ((k : ℤ) + 1)) := by nlinarith only [hΔ1, hk0]
    have h2 : 4 * ((q : ℤ) * u * ((v : ℤ) - u)) ≤ (q : ℤ) * (v : ℤ)^2 := by
      nlinarith only [hsq, hq0]
    linarith only [hmkZ, h1, hΔk, h2]
  have hbound2Z : (m : ℤ) + 1 < (Q : ℤ) * (v : ℤ)^2 := by
    have hm0Z : (0 : ℤ) ≤ (m : ℤ) + 1 := by positivity
    have hQ0 : (0 : ℤ) < Q := by exact_mod_cast hQ
    have hu0 : (0 : ℤ) < u := by exact_mod_cast hu_pos
    have hv0 : (0 : ℤ) < v := by omega
    have h1 : (m : ℤ) + 1 ≤ Δ * ((m : ℤ) + 1) := by nlinarith only [hΔ1, hm0Z]
    have h2 : (Q : ℤ) * v * ((v : ℤ) - u) < (Q : ℤ) * (v : ℤ)^2 := by
      have hQvu : (0 : ℤ) < (Q : ℤ) * v * u := mul_pos (mul_pos hQ0 hv0) hu0
      have hdiff : (Q : ℤ) * (v : ℤ)^2 - (Q : ℤ) * v * ((v : ℤ) - u) = (Q : ℤ) * v * u := by ring
      linarith only [hQvu, hdiff]
    linarith only [h1, hΔm, h2]
  exact ⟨by exact_mod_cast hbound1Z, by exact_mod_cast hbound2Z⟩

private theorem not_dvd_m_add_one {r t m R T k : ℕ}
    (hr : 1 < r) (ht : 0 < t) (hm : m + 1 = 2 * r * t) (hk : k + 1 = 2 * R * T) (hmk : m < k) :
    ¬ k ∣ m + 1 := by
  intro hd
  have hk_odd : Odd k := by
    refine ⟨R * T - 1, ?_⟩
    have h1 : 1 ≤ R * T := by
      by_contra! h0
      have : R * T = 0 := by omega
      rw [mul_assoc, this] at hk
      omega
    rw [show 2 * R * T = 2 * (R * T) by ring] at hk
    omega
  have hcop : Nat.Coprime k 2 :=
    (Nat.prime_two.coprime_iff_not_dvd.mpr hk_odd.not_two_dvd_nat).symm
  have hd' : k ∣ r * t := hcop.dvd_of_dvd_mul_left (by rwa [hm, mul_assoc] at hd)
  have hle : k ≤ r * t := Nat.le_of_dvd (Nat.mul_pos (by omega) ht) hd'
  have hm' : m + 1 = 2 * (r * t) := by rw [hm]; ring
  omega

private theorem not_dvd_q_mul_t {q r t m k : ℕ}
    (ht : 0 < t) (htr : t < r) (hq_pos : 0 < q) (hq_le : q ≤ r + 1)
    (hm : m + 1 = 2 * r * t) (hmk : m < k) : ¬ k ∣ q * t := by
  intro hd
  have hle : k ≤ q * t := Nat.le_of_dvd (Nat.mul_pos hq_pos ht) hd
  have h1 : q * t ≤ (r + 1) * t := Nat.mul_le_mul_right t hq_le
  have h2 : t + 1 ≤ r * t := by
    have hr1 : r ≤ r * t := Nat.le_mul_of_pos_right r ht
    omega
  nlinarith only [hle, h1, h2, hm, hmk]

private theorem not_dvd_q_mul_r_of_two_le_t {q r t m k : ℕ}
    (hq5 : 5 ≤ q) (ht2 : 2 ≤ t) (htr : t < r) (hc : r^2 + q * t^2 = q * r * t + 1)
    (hm : m + 1 = 2 * r * t) (hmk : m < k) : ¬ k ∣ q * r := by
  intro hd
  have hle : k ≤ q * r := Nat.le_of_dvd (Nat.mul_pos (by omega) (by omega)) hd
  have hqr_lt : q * r < m := by
    by_cases hu1 : r - t = 1
    · have ht_eq : t = r - 1 := by omega
      have hq_eq : q = r + 1 := by
        zify [show 1 ≤ r by omega] at hc ht_eq ⊢
        rw [ht_eq] at hc
        have hfac : ((r : ℤ) - 1) * ((q : ℤ) - r - 1) = 0 := by linear_combination -hc
        rcases mul_eq_zero.mp hfac with h0 | h0 <;> omega
      have hr4 : 4 ≤ r := by omega
      have hm_eq : m + 1 = 2 * r * (r - 1) := by rw [hm, ht_eq]
      zify [show 1 ≤ r by omega] at hm_eq hq_eq hr4 ⊢
      rw [hq_eq]
      nlinarith only [hm_eq, hr4]
    · have hu2 : 2 ≤ r - t := by omega
      have hvt := (vieta_min_ge (by omega : 4 ≤ q) ht2 hu2 hc).1
      have hqt : q ≤ 2 * t - 1 := by omega
      have hmul : q * r ≤ (2 * t - 1) * r := Nat.mul_le_mul_right r hqt
      zify [show 1 ≤ 2 * t by omega] at hmul hm ht2 htr ⊢
      nlinarith only [hmul, hm, ht2, htr]
  omega

private theorem exists_prime_dvd_k_not_dvd_m {N q m Q k : ℕ}
    (hN : N = q * m * (m + 1)) (hN' : N = Q * k * (k + 1)) (hnd : ¬ k ∣ q * m) :
    ∃ p : ℕ, p.Prime ∧ p ∣ k ∧ ¬ p ∣ m := by
  by_contra! hall
  have hcop : Nat.Coprime k (m + 1) := by
    rw [Nat.Coprime]
    by_contra hne
    obtain ⟨p, hp, hpd⟩ := Nat.exists_prime_and_dvd hne
    have hpk : p ∣ k := hpd.trans (Nat.gcd_dvd_left k (m + 1))
    have hpm1 : p ∣ m + 1 := hpd.trans (Nat.gcd_dvd_right k (m + 1))
    have hpm : p ∣ m := hall p hp hpk
    have hp1 : p ∣ (m + 1) - m := Nat.dvd_sub hpm1 hpm
    simp only [Nat.add_sub_cancel_left] at hp1
    exact hp.not_dvd_one hp1
  have hkN : k ∣ q * m * (m + 1) := ⟨Q * (k + 1), by rw [← hN, hN']; ring⟩
  exact hnd (hcop.dvd_of_dvd_mul_right hkN)

private theorem cubic_parabolic_mod4 {N q r t m R T k : ℕ}
    (ht1 : t = 1) (hr_eq : r = q - 1) (hm_eq : m = 2 * q - 3) (hq5 : 5 ≤ q)
    (hm : m + 1 = 2 * r * t) (hk : k + 1 = 2 * R * T)
    (hN : N = q * m * (m + 1)) (hN' : N = 4 * k * (k + 1)) :
    4 ∣ q ∨ 4 ∣ q - 1 := by
  have h8N : 8 ∣ N := by
    refine ⟨k * R * T, ?_⟩
    rw [hN', hk]
    ring
  have hN2 : N = 2 * (q * (q - 1) * m) := by
    have hm1 : m + 1 = 2 * (q - 1) := by rw [hm, ht1, hr_eq]; ring
    rw [hN, hm1]
    ring
  have h4prod : 4 ∣ q * (q - 1) * m := by
    have h8' : 2 * 4 ∣ 2 * (q * (q - 1) * m) := by rwa [← hN2]
    exact (Nat.mul_dvd_mul_iff_left (by decide : 0 < 2)).mp h8'
  have hm_odd : Odd m := ⟨q - 2, by omega⟩
  have hcop : Nat.Coprime 4 m := by
    have h2 : Nat.Coprime 2 m := Nat.prime_two.coprime_iff_not_dvd.mpr hm_odd.not_two_dvd_nat
    simpa [show (2 : ℕ)^2 = 4 by decide] using h2.pow_left 2
  have h4qq : 4 ∣ q * (q - 1) := hcop.dvd_of_dvd_mul_right h4prod
  rcases Nat.even_or_odd q with ⟨a, ha⟩ | ⟨a, ha⟩
  · left
    have hodd : Odd (q - 1) := ⟨a - 1, by omega⟩
    have hc4 : Nat.Coprime 4 (q - 1) := by
      have h2 : Nat.Coprime 2 (q - 1) :=
        Nat.prime_two.coprime_iff_not_dvd.mpr hodd.not_two_dvd_nat
      simpa [show (2 : ℕ)^2 = 4 by decide] using h2.pow_left 2
    exact hc4.dvd_of_dvd_mul_right h4qq
  · right
    have hodd : Odd q := ⟨a, ha⟩
    have hc4 : Nat.Coprime 4 q := by
      have h2 : Nat.Coprime 2 q := Nat.prime_two.coprime_iff_not_dvd.mpr hodd.not_two_dvd_nat
      simpa [show (2 : ℕ)^2 = 4 by decide] using h2.pow_left 2
    exact hc4.dvd_of_dvd_mul_left h4qq

/-- Non-cubic cofactor divisibility exclusion: when `2 ≤ t`, neither `k ∣ q * m` nor `m ∣ Q * k`. -/
def H1 : Prop :=
  ∀ N q r t m Q R T k : ℕ,
    1 < r → 2 ≤ t → 1 < R → 0 < T →
    r^2 + q * t^2 = q * r * t + 1 → R^2 + Q * T^2 = Q * R * T + 1 →
    m + 1 = 2 * r * t → k + 1 = 2 * R * T → 3 ≤ m → m < k →
    N = q * m * (m + 1) → N = Q * k * (k + 1) →
    (k ∣ q * m ∨ m ∣ Q * k) →
    False

/-- Parabolic and orbit-slice cofactor divisibility exclusions. -/
def H2 : Prop :=
  ∀ N q r t m Q R T k : ℕ,
    1 < r → 0 < t → 1 < R → 0 < T →
    r^2 + q * t^2 = q * r * t + 1 → R^2 + Q * T^2 = Q * R * T + 1 →
    m + 1 = 2 * r * t → k + 1 = 2 * R * T → 3 ≤ m → m < k →
    N = q * m * (m + 1) → N = Q * k * (k + 1) →
    ¬ m ∣ k →
    ((Q = 4 ∧ (k ∣ q * m ∨ m ∣ Q * k)) ∨
      (8 * t ≤ 7 * r ∧ k ∣ m * t) ∨
      (r ≤ 2 * t ∧ 4 * t ≤ 3 * r ∧ k ∣ m * r)) →
    False

/-- Cubic smaller-cofactor branch (`t = 1`), with parabolic exclusions, `T ≥ 2`, `Q^2 < 2(k+1)`,
and universal reduced-cofactor bounds. -/
def H3 : Prop :=
  ∀ N q r t m Q R T k : ℕ,
    1 < r → t = 1 → r = q - 1 → m = 2 * q - 3 →
    1 < R → 2 ≤ T → T < R → 4 ≤ Q → Q < q →
    r^2 + q * t^2 = q * r * t + 1 → R^2 + Q * T^2 = Q * R * T + 1 →
    m + 1 = 2 * r * t → k + 1 = 2 * R * T → 3 ≤ m → m < k →
    N = q * m * (m + 1) → N = Q * k * (k + 1) →
    Q^2 < 2 * (k + 1) →
    4 * (m + 1) < q * (k / Nat.gcd m k)^2 →
    m + 1 < Q * (k / Nat.gcd m k)^2 →
    ¬ IsSquare (q * Q) →
    ¬ m ∣ k → ¬ k ∣ m + 1 → ¬ k ∣ q * t →
    (Q = 4 → ¬ k ∣ q * m ∧ ¬ m ∣ Q * k ∧ (4 ∣ q ∨ 4 ∣ q - 1)) →
    (∀ p e : ℕ, p.Prime → p^e ∣ k → ¬ p ∣ m → p^e ≤ r + 1) →
    (∃ p l s : ℕ, p.Prime ∧ l.Prime ∧ s.Prime ∧ p ≠ l ∧
      p ∣ k ∧ l ∣ k ∧ s ≠ 2 ∧ s ∣ N ∧ ¬ s ∣ k) →
    False

/-- Non-cubic smaller-cofactor branch (`2 ≤ t`), with quadratic bounds, all divisibility
exclusions, reduced-cofactor bounds, and a prime divisor of `k` missing `m`. -/
def H4 : Prop :=
  ∀ N q r t m Q R T k : ℕ,
    1 < r → 2 ≤ t → t < r → 1 < R → 2 ≤ T → T < R →
    4 ≤ Q → Q < q → q ≤ r + 1 →
    r^2 + q * t^2 = q * r * t + 1 → R^2 + Q * T^2 = Q * R * T + 1 →
    m + 1 = 2 * r * t → k + 1 = 2 * R * T → 3 ≤ m → m < k →
    N = q * m * (m + 1) → N = Q * k * (k + 1) →
    q^2 < 2 * (m + 1) →
    Q^2 < 2 * (k + 1) →
    4 * (m + 1) < q * (k / Nat.gcd m k)^2 →
    m + 1 < Q * (k / Nat.gcd m k)^2 →
    ¬ IsSquare (q * Q) →
    ¬ m ∣ k → ¬ k ∣ q * m → ¬ m ∣ Q * k →
    ¬ k ∣ q * r → ¬ k ∣ q * t → ¬ k ∣ m + 1 →
    (8 * t ≤ 7 * r → ¬ k ∣ m * t) →
    (r ≤ 2 * t → 4 * t ≤ 3 * r → ¬ k ∣ m * r) →
    (∃ p : ℕ, p.Prime ∧ p ∣ k ∧ ¬ p ∣ m) →
    (∀ p e : ℕ, p.Prime → p^e ∣ k → ¬ p ∣ m → p^e ≤ r + 1) →
    (∃ p l s : ℕ, p.Prime ∧ l.Prime ∧ s.Prime ∧ p ≠ l ∧
      p ∣ k ∧ l ∣ k ∧ s ≠ 2 ∧ s ∣ N ∧ ¬ s ∣ k) →
    False

theorem main : H1 → H2 → H3 → H4 →
    OMA.R_Arxiv_1601_03081_crystals_components_unique_R2_H2_R1.H1 := by
  intro h1 h2 h3 h4 N q r t m Q R T k hr ht hR hT hc hC hm hk hm3 hmk hN hN' hnot hbound hex
  obtain ⟨htr, hq3, hq_le, _⟩ := crystal_bounds hr ht hc
  obtain ⟨hTR, _, _, hQ_case⟩ := crystal_bounds hR hT hC
  have hQ4 : 4 ≤ Q := by
    rcases hQ_case with hQ4 | ⟨_, rfl, rfl⟩
    · exact hQ4
    · omega
  have hQq : Q < q := by
    by_contra! hle
    have h1' := Nat.mul_le_mul_right (m * (m + 1)) hle
    have h2' : Q * (m * (m + 1)) < Q * (k * (k + 1)) :=
      Nat.mul_lt_mul_of_pos_left (by nlinarith only [hmk]) (by omega)
    nlinarith only [hN, hN', h1', h2']
  have hm' : m + 1 = 2 * (r * t) := by rw [hm]; ring
  have hr_le : r ≤ r * t := Nat.le_mul_of_pos_right r ht
  have hT2 : 2 ≤ T := by
    by_contra! hlt
    have hT1 : T = 1 := by omega
    have hQR : Q = R + 1 := by
      rw [hT1] at hC
      zify at hC ⊢
      have hfac : ((R : ℤ) - 1) * ((Q : ℤ) - R - 1) = 0 := by linear_combination -hC
      rcases mul_eq_zero.mp hfac with h0 | h0 <;> omega
    have hk_eq : k = 2 * Q - 3 := by rw [hT1] at hk; omega
    omega
  have hqm : q ≤ m + 1 := by omega
  have hQ_sq : Q^2 < 2 * (k + 1) := q_sq_lt_two_mul_succ hR hT2 hTR hQ4 hC hk
  have hnsq : ¬ IsSquare (q * Q) := nonsquare_qQ (by omega) hQq hqm (hN.symm.trans hN')
  obtain ⟨hred1, hred2⟩ := reduced_cofactor_bounds (by omega) (by omega) hmk (hN.symm.trans hN')
  have hnd_m1 : ¬ k ∣ m + 1 := not_dvd_m_add_one hr ht hm hk hmk
  have hnd_qt : ¬ k ∣ q * t := not_dvd_q_mul_t ht htr (by omega) hq_le hm hmk
  by_cases ht1 : t = 1
  · have hqr : q = r + 1 := by
      rw [ht1] at hc
      zify at hc ⊢
      have hfac : ((r : ℤ) - 1) * ((q : ℤ) - r - 1) = 0 := by linear_combination -hc
      rcases mul_eq_zero.mp hfac with h0 | h0 <;> omega
    have hr_eq : r = q - 1 := by omega
    have hm_eq : m = 2 * q - 3 := by rw [ht1] at hm; omega
    have hpara : Q = 4 → ¬ k ∣ q * m ∧ ¬ m ∣ Q * k ∧ (4 ∣ q ∨ 4 ∣ q - 1) := fun hQ4_eq =>
      ⟨fun hd => h2 N q r t m Q R T k hr ht hR hT hc hC hm hk hm3 hmk hN hN' hnot
          (Or.inl ⟨hQ4_eq, Or.inl hd⟩),
       fun hd => h2 N q r t m Q R T k hr ht hR hT hc hC hm hk hm3 hmk hN hN' hnot
          (Or.inl ⟨hQ4_eq, Or.inr hd⟩),
       cubic_parabolic_mod4 ht1 hr_eq hm_eq (by omega) hm hk hN (hQ4_eq ▸ hN')⟩
    exact h3 N q r t m Q R T k hr ht1 hr_eq hm_eq hR hT2 hTR hQ4 hQq hc hC hm hk hm3 hmk
      hN hN' hQ_sq hred1 hred2 hnsq hnot hnd_m1 hnd_qt hpara hbound hex
  · have ht2 : 2 ≤ t := by omega
    have hq_sq : q^2 < 2 * (m + 1) := q_sq_lt_two_mul_succ hr ht2 htr (by omega) hc hm
    have hnd_qm : ¬ k ∣ q * m := fun hd =>
      h1 N q r t m Q R T k hr ht2 hR hT hc hC hm hk hm3 hmk hN hN' (Or.inl hd)
    have hnd_Qk : ¬ m ∣ Q * k := fun hd =>
      h1 N q r t m Q R T k hr ht2 hR hT hc hC hm hk hm3 hmk hN hN' (Or.inr hd)
    have hnd_qr : ¬ k ∣ q * r := not_dvd_q_mul_r_of_two_le_t (by omega) ht2 htr hc hm hmk
    have hnd_mt : 8 * t ≤ 7 * r → ¬ k ∣ m * t := fun hle hd =>
      h2 N q r t m Q R T k hr ht hR hT hc hC hm hk hm3 hmk hN hN' hnot (Or.inr (Or.inl ⟨hle, hd⟩))
    have hnd_mr : r ≤ 2 * t → 4 * t ≤ 3 * r → ¬ k ∣ m * r := fun hle1 hle2 hd =>
      h2 N q r t m Q R T k hr ht hR hT hc hC hm hk hm3 hmk hN hN' hnot
        (Or.inr (Or.inr ⟨hle1, hle2, hd⟩))
    have hnewp : ∃ p : ℕ, p.Prime ∧ p ∣ k ∧ ¬ p ∣ m :=
      exists_prime_dvd_k_not_dvd_m hN hN' hnd_qm
    exact h4 N q r t m Q R T k hr ht2 htr hR hT2 hTR hQ4 hQq hq_le hc hC hm hk hm3 hmk
      hN hN' hq_sq hQ_sq hred1 hred2 hnsq hnot hnd_qm hnd_Qk hnd_qr hnd_qt hnd_m1
      hnd_mt hnd_mr hnewp hbound hex

end OMA.R_Arxiv_1601_03081_crystals_components_unique_R2_H2_R1_H1_R3

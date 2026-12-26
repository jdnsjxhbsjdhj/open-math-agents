import OMAReductions.R_mo_235576_R3_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1
import Mathlib

open ArithmeticFunction

private lemma self_le_sigma_one {n : ℕ} (hn : n ≠ 0) : n ≤ sigma 1 n := by
  rw [ArithmeticFunction.sigma_apply]
  simp only [pow_one]
  exact Finset.single_le_sum (f := fun x : ℕ => x) (fun _ _ => Nat.zero_le _)
    (Nat.mem_divisors.mpr ⟨dvd_rfl, hn⟩)

private lemma mul_sub_one_sigma_prime_pow (p k : ℕ) (hp : p.Prime) :
    (p - 1) * sigma 1 (p ^ k) = p ^ (k + 1) - 1 := by
  rw [ArithmeticFunction.sigma_one_apply_prime_pow hp]
  induction k with
  | zero => simp only [Nat.reduceAdd, Finset.sum_range_one, pow_zero, mul_one, pow_one]
  | succ k ih =>
    rw [Finset.sum_range_succ, mul_add, ih]
    have hp1 : 1 ≤ p := hp.one_le
    have hpk : 1 ≤ p ^ (k + 1) := Nat.one_le_pow _ _ hp.pos
    have hpk2 : 1 ≤ p ^ (k + 2) := Nat.one_le_pow _ _ hp.pos
    zify [hp1, hpk, hpk2]; ring

private lemma sigma_prime_pow_val (p k v : ℕ) (hp : p.Prime)
    (hv : (p - 1) * v = p ^ (k + 1) - 1) : sigma 1 (p ^ k) = v := by
  have hpos : 0 < p - 1 := by have := hp.two_le; omega
  exact Nat.eq_of_mul_eq_mul_left hpos ((mul_sub_one_sigma_prime_pow p k hp).trans hv.symm)

private lemma sigma_prime_pow_mul_sub_lt (p k : ℕ) (hp : p.Prime) :
    sigma 1 (p ^ k) * (p - 1) < p ^ k * p := by
  rw [mul_comm, mul_sub_one_sigma_prime_pow p k hp, pow_succ]
  have hpos : 0 < p ^ k * p := Nat.mul_pos (pow_pos hp.pos k) hp.pos
  omega

private lemma sigma_prime_pow_mul_sub_le (p k : ℕ) (hp : p.Prime) :
    sigma 1 (p ^ k) * (p - 1) ≤ p ^ k * p := (sigma_prime_pow_mul_sub_lt p k hp).le

private lemma sub_one_lt_pow {p k : ℕ} (hp : p.Prime) (hk : 1 ≤ k) : p - 1 < p ^ k := by
  have h1 : p ≤ p ^ k := Nat.le_self_pow (by omega) p
  have h2 : 1 ≤ p := hp.one_le
  omega

private lemma sub_one_le_pow {p k : ℕ} (hp : p.Prime) (hk : 1 ≤ k) : p - 1 ≤ p ^ k :=
  (sub_one_lt_pow hp hk).le

private lemma sigma_prime_pow_mono (p a b : ℕ) (hp : p.Prime) (hab : a ≤ b) :
    sigma 1 (p ^ a) * p ^ b ≤ sigma 1 (p ^ b) * p ^ a := by
  have hpos : 0 < p - 1 := by have := hp.two_le; omega
  apply Nat.le_of_mul_le_mul_left _ hpos
  rw [← mul_assoc, mul_sub_one_sigma_prime_pow p a hp, ← mul_assoc, mul_sub_one_sigma_prime_pow p b hp]
  have hpow_le : p ^ a ≤ p ^ b := Nat.pow_le_pow_right hp.pos hab
  have h1a : 1 ≤ p ^ (a + 1) := Nat.one_le_pow _ _ hp.pos
  have h1b : 1 ≤ p ^ (b + 1) := Nat.one_le_pow _ _ hp.pos
  zify [h1a, h1b]
  have hpow_le_z : (p : ℤ) ^ a ≤ (p : ℤ) ^ b := by exact_mod_cast hpow_le
  have hring : (p : ℤ) ^ (a + 1) * (p : ℤ) ^ b = (p : ℤ) ^ (b + 1) * (p : ℤ) ^ a := by ring
  nlinarith

private def geomS (p : ℕ) : ℕ → ℕ
  | 0 => 1
  | e + 1 => geomS p e * (p * p) + p + 1

private def geomK (p : ℕ) : ℕ → ℕ
  | 0 => 1
  | e + 1 => geomK p e * (p * p)

private lemma geomS_pos (p e : ℕ) : 0 < geomS p e := by cases e <;> simp [geomS]

private lemma geomK_eq_pow (p e : ℕ) : geomK p e = p ^ (2 * e) := by
  induction e with
  | zero => simp [geomK]
  | succ e ih => simp only [geomK, ih]; ring

private lemma geomK_pos {p : ℕ} (hp : p.Prime) (e : ℕ) : 0 < geomK p e := by
  rw [geomK_eq_pow]; exact pow_pos hp.pos _

private lemma geomS_mul_sub_one {p : ℕ} (hp : p.Prime) (e : ℕ) :
    (p - 1) * geomS p e = p ^ (2 * e + 1) - 1 := by
  induction e with
  | zero => simp [geomS]
  | succ e ih =>
    simp only [geomS]
    have hp1 : 1 ≤ p := hp.one_le
    have h1 : 1 ≤ p ^ (2 * e + 1) := Nat.one_le_pow _ _ hp.pos
    have h2 : 1 ≤ p ^ (2 * (e + 1) + 1) := Nat.one_le_pow _ _ hp.pos
    have hpow : (p : ℤ) ^ (2 * (e + 1) + 1) = (p : ℤ) ^ (2 * e + 1) * ((p : ℤ) * (p : ℤ)) := by
      ring
    zify [hp1, h1, h2] at ih ⊢
    rw [hpow]; nlinarith only [ih]

private lemma geom_sigma_eq {p : ℕ} (hp : p.Prime) (e : ℕ) : sigma 1 (p ^ (2 * e)) = geomS p e :=
  sigma_prime_pow_val p (2 * e) (geomS p e) hp (geomS_mul_sub_one hp e)

private lemma geom_lb {p e a : ℕ} (hp : p.Prime) (hae : a ≤ e) :
    geomS p a * p ^ (2 * e) ≤ geomK p a * sigma 1 (p ^ (2 * e)) := by
  have h := sigma_prime_pow_mono p (2 * a) (2 * e) hp (by omega)
  rw [geom_sigma_eq hp a, geomK_eq_pow] at *; linarith only [h]

private lemma geom_ub {p e a : ℕ} (hp : p.Prime) (hae : e = a) :
    sigma 1 (p ^ (2 * e)) * geomK p a ≤ p ^ (2 * e) * geomS p a := by
  subst hae; rw [geom_sigma_eq hp e, geomK_eq_pow, mul_comm]

private lemma geomK_le_pow {p e a : ℕ} (hp : p.Prime) (hae : a ≤ e) :
    geomK p a ≤ p ^ (2 * e) := by
  rw [geomK_eq_pow]; exact Nat.pow_le_pow_right hp.pos (by omega)

private lemma quad_ratio_mono {p u : ℕ} (hpu : p ≤ u) :
    (u * u + u + 1) * (p * p) ≤ (u * u) * (p * p + p + 1) := by
  have hA : u * (p * p) ≤ (u * u) * p := by
    calc u * (p * p) = (u * p) * p := by ring
      _ ≤ (u * p) * u := Nat.mul_le_mul_left _ hpu
      _ = (u * u) * p := by ring
  have hB : p * p ≤ u * u := Nat.mul_le_mul hpu hpu
  linarith only [hA, hB]

private lemma prime_pow_sigma_lower2 {p e : ℕ} (hp : p.Prime) (he : 1 ≤ e) :
    (p * p + p + 1) * p ^ (2 * e) ≤ (p * p) * sigma 1 (p ^ (2 * e)) := by
  simpa [geomS, geomK] using geom_lb hp he

private lemma prime_pow_sigma_lower2_le {p u e : ℕ} (hp : p.Prime) (he : 1 ≤ e) (hpu : p ≤ u) :
    (u * u + u + 1) * p ^ (2 * e) ≤ (u * u) * sigma 1 (p ^ (2 * e)) := by
  have hmul : (u * u + u + 1) * p ^ (2 * e) * (p * p) ≤
      ((u * u) * sigma 1 (p ^ (2 * e))) * (p * p) := by
    calc (u * u + u + 1) * p ^ (2 * e) * (p * p)
        = ((u * u + u + 1) * (p * p)) * p ^ (2 * e) := by ring
      _ ≤ ((u * u) * (p * p + p + 1)) * p ^ (2 * e) := Nat.mul_le_mul_right _ (quad_ratio_mono hpu)
      _ = (u * u) * ((p * p + p + 1) * p ^ (2 * e)) := by ring
      _ ≤ (u * u) * ((p * p) * sigma 1 (p ^ (2 * e))) :=
          Nat.mul_le_mul_left _ (prime_pow_sigma_lower2 hp he)
      _ = ((u * u) * sigma 1 (p ^ (2 * e))) * (p * p) := by ring
  exact Nat.le_of_mul_le_mul_right hmul (Nat.mul_pos hp.pos hp.pos)

private lemma mul_ub {A1 S1 U1 V1 A2 S2 U2 V2 : ℕ}
    (h1 : S1 * V1 ≤ A1 * U1) (h2 : S2 * V2 ≤ A2 * U2) :
    (S1 * S2) * (V1 * V2) ≤ (A1 * A2) * (U1 * U2) := by
  calc (S1 * S2) * (V1 * V2) = (S1 * V1) * (S2 * V2) := by ring
    _ ≤ (A1 * U1) * (A2 * U2) := Nat.mul_le_mul h1 h2
    _ = (A1 * A2) * (U1 * U2) := by ring

private lemma mul_lb {A1 S1 N1 D1 A2 S2 N2 D2 : ℕ}
    (h1 : N1 * A1 ≤ D1 * S1) (h2 : N2 * A2 ≤ D2 * S2) :
    (N1 * N2) * (A1 * A2) ≤ (D1 * D2) * (S1 * S2) := by
  calc (N1 * N2) * (A1 * A2) = (N1 * A1) * (N2 * A2) := by ring
    _ ≤ (D1 * S1) * (D2 * S2) := Nat.mul_le_mul h1 h2
    _ = (D1 * D2) * (S1 * S2) := by ring

private lemma ratio_step {B p : ℕ} (hB : 1 ≤ B) (hp : 1 ≤ p) (h : B ≤ p) :
    (B - 1) * p ≤ B * (p - 1) := by
  zify [hB, hp] at h ⊢; linarith only [h]

private lemma elim_lower_tail {m X SX Y SY N D : ℕ} (hm0 : m ≠ 0)
    (hm2 : m ^ 2 = X * Y) (hsig : sigma 1 (m ^ 2) = SX * SY)
    (heq : 26 * sigma 1 (m ^ 2) = 27 * m ^ 2 - 1)
    (hl : N * X ≤ D * SX) (hy : Y ≤ SY) (hD : 0 < D) (hbig : 27 * D ≤ 26 * N) : False := by
  have hm2_pos : 0 < m ^ 2 := pow_pos (Nat.pos_of_ne_zero hm0) 2
  have hcomb : N * m ^ 2 ≤ D * sigma 1 (m ^ 2) := by
    calc N * m ^ 2 = (N * X) * Y := by rw [hm2]; ring
      _ ≤ (D * SX) * SY := Nat.mul_le_mul hl hy
      _ = D * sigma 1 (m ^ 2) := by rw [hsig]; ring
  have h1 : 26 * N * m ^ 2 ≤ D * (27 * m ^ 2 - 1) := by
    calc 26 * N * m ^ 2 = 26 * (N * m ^ 2) := by ring
      _ ≤ 26 * (D * sigma 1 (m ^ 2)) := Nat.mul_le_mul_left 26 hcomb
      _ = D * (26 * sigma 1 (m ^ 2)) := by ring
      _ = D * (27 * m ^ 2 - 1) := by rw [heq]
  have h2 : D * (27 * m ^ 2 - 1) < 27 * D * m ^ 2 := by
    calc D * (27 * m ^ 2 - 1) < D * (27 * m ^ 2) := Nat.mul_lt_mul_of_pos_left (by omega) hD
      _ = 27 * D * m ^ 2 := by ring
  exact (Nat.lt_of_mul_lt_mul_right (lt_of_le_of_lt h1 h2)).not_ge hbig

private lemma elim_upper_nonstrict {m U V : ℕ} (hm0 : m ≠ 0)
    (heq : 26 * sigma 1 (m ^ 2) = 27 * m ^ 2 - 1)
    (hV : V ≤ m ^ 2) (hub : sigma 1 (m ^ 2) * V ≤ m ^ 2 * U)
    (hbig : 26 * U + 1 < 27 * V) : False := by
  have hm2_pos : 0 < m ^ 2 := pow_pos (Nat.pos_of_ne_zero hm0) 2
  have hm1 : 1 ≤ 27 * m ^ 2 := by omega
  have h1 : V * (27 * m ^ 2 - 1) ≤ 26 * U * m ^ 2 := by
    calc V * (27 * m ^ 2 - 1) = V * (26 * sigma 1 (m ^ 2)) := by rw [heq]
      _ = 26 * (sigma 1 (m ^ 2) * V) := by ring
      _ ≤ 26 * (m ^ 2 * U) := Nat.mul_le_mul_left 26 hub
      _ = 26 * U * m ^ 2 := by ring
  have h2 : 26 * U * m ^ 2 + 2 * m ^ 2 ≤ 27 * V * m ^ 2 := by
    have := Nat.mul_le_mul_right (m ^ 2) (show 26 * U + 2 ≤ 27 * V by omega)
    linarith only [this]
  have hdiff : V * (27 * m ^ 2 - 1) + V = 27 * V * m ^ 2 := by zify [hm1]; ring
  linarith only [h1, h2, hdiff, hV, hm2_pos]

private lemma upper_ratio_of_strict {m M N : ℕ} (hm0 : m ≠ 0)
    (heq : 26 * sigma 1 (m ^ 2) = 27 * m ^ 2 - 1)
    (hM_lt : M < m ^ 2) (hbound : sigma 1 (m ^ 2) * M < m ^ 2 * N) :
    27 * M ≤ 26 * N := by
  have hm1 : 1 ≤ 27 * m ^ 2 := by
    have := Nat.one_le_pow 2 m (Nat.pos_of_ne_zero hm0); omega
  have h1 : M * (27 * m ^ 2 - 1) < 26 * N * m ^ 2 := by
    calc M * (27 * m ^ 2 - 1) = M * (26 * sigma 1 (m ^ 2)) := by rw [heq]
      _ = 26 * (sigma 1 (m ^ 2) * M) := by ring
      _ < 26 * (m ^ 2 * N) := Nat.mul_lt_mul_of_pos_left hbound (by decide)
      _ = 26 * N * m ^ 2 := by ring
  by_contra hbad
  have hge_m : 26 * N * m ^ 2 + m ^ 2 ≤ 27 * M * m ^ 2 := by
    have := Nat.mul_le_mul_right (m ^ 2) (show 26 * N + 1 ≤ 27 * M by omega)
    linarith only [this]
  have hdiff : M * (27 * m ^ 2 - 1) + M = 27 * M * m ^ 2 := by zify [hm1]; ring
  linarith only [h1, hge_m, hdiff, hM_lt]

private lemma upper_ratio_last {m A SA p e U V : ℕ}
    (hm0 : m ≠ 0) (hp : p.Prime) (he : 1 ≤ e)
    (hA : 0 < A) (hU : 0 < U) (hV : V ≤ A)
    (hm2 : m ^ 2 = A * p ^ (2 * e)) (hsig : sigma 1 (m ^ 2) = SA * sigma 1 (p ^ (2 * e)))
    (heq : 26 * sigma 1 (m ^ 2) = 27 * m ^ 2 - 1) (hub : SA * V ≤ A * U) :
    27 * V * (p - 1) ≤ 26 * U * p := by
  have hstrict : sigma 1 (m ^ 2) * (V * (p - 1)) < m ^ 2 * (U * p) := by
    calc sigma 1 (m ^ 2) * (V * (p - 1))
        = (SA * V) * (sigma 1 (p ^ (2 * e)) * (p - 1)) := by rw [hsig]; ring
      _ ≤ (A * U) * (sigma 1 (p ^ (2 * e)) * (p - 1)) := Nat.mul_le_mul_right _ hub
      _ < (A * U) * (p ^ (2 * e) * p) :=
          Nat.mul_lt_mul_of_pos_left (sigma_prime_pow_mul_sub_lt p (2 * e) hp) (Nat.mul_pos hA hU)
      _ = m ^ 2 * (U * p) := by rw [hm2]; ring
  have hMlt : V * (p - 1) < m ^ 2 := by
    calc V * (p - 1) ≤ A * (p - 1) := Nat.mul_le_mul_right _ hV
      _ < A * p ^ (2 * e) := Nat.mul_lt_mul_of_pos_left (sub_one_lt_pow hp (by omega)) hA
      _ = m ^ 2 := hm2.symm
  have hrat := upper_ratio_of_strict hm0 heq hMlt hstrict
  linarith only [hrat]

private def hasForbDiv (v : ℕ) : Bool :=
  v % 3 == 0 || v % 5 == 0 || v % 7 == 0 || v % 17 == 0 || v % 19 == 0 ||
  v % 29 == 0 || v % 31 == 0 || v % 41 == 0 || v % 43 == 0 || v % 53 == 0 || v % 67 == 0

private def forbPrimes : List ℕ := [3, 5, 7, 17, 19, 29, 31, 41, 43, 53, 67]

private lemma exists_dvd_of_hasForbDiv {v : ℕ} (h : hasForbDiv v = true) :
    ∃ q ∈ forbPrimes, q ∣ v := by
  unfold hasForbDiv at h; simp only [Bool.or_eq_true, beq_iff_eq] at h
  rcases h with ((((((((((h3 | h5) | h7) | h17) | h19) | h29) | h31) | h41) | h43) | h53) | h67)
  · exact ⟨3, by decide, Nat.dvd_of_mod_eq_zero h3⟩
  · exact ⟨5, by decide, Nat.dvd_of_mod_eq_zero h5⟩
  · exact ⟨7, by decide, Nat.dvd_of_mod_eq_zero h7⟩
  · exact ⟨17, by decide, Nat.dvd_of_mod_eq_zero h17⟩
  · exact ⟨19, by decide, Nat.dvd_of_mod_eq_zero h19⟩
  · exact ⟨29, by decide, Nat.dvd_of_mod_eq_zero h29⟩
  · exact ⟨31, by decide, Nat.dvd_of_mod_eq_zero h31⟩
  · exact ⟨41, by decide, Nat.dvd_of_mod_eq_zero h41⟩
  · exact ⟨43, by decide, Nat.dvd_of_mod_eq_zero h43⟩
  · exact ⟨53, by decide, Nat.dvd_of_mod_eq_zero h53⟩
  · exact ⟨67, by decide, Nat.dvd_of_mod_eq_zero h67⟩

private def bumpE (p : ℕ) : ℕ → ℕ → ℕ
  | 0, a => a
  | fuel + 1, a => if hasForbDiv (geomS p a) then bumpE p fuel (a + 1) else a

private lemma bumpE_le {m p e : ℕ} (hp : p.Prime)
    (hdvd : sigma 1 (p ^ (2 * e)) ∣ sigma 1 (m ^ 2))
    (hforb : ∀ q ∈ forbPrimes, ¬ q ∣ sigma 1 (m ^ 2)) :
    ∀ fuel a, a ≤ e → bumpE p fuel a ≤ e := by
  intro fuel
  induction fuel with
  | zero => intro a ha; exact ha
  | succ fuel ih =>
    intro a ha; unfold bumpE
    split_ifs with hf
    · apply ih (a + 1); by_contra hlt
      have hea : e = a := by omega
      obtain ⟨q, hqm, hqd⟩ := exists_dvd_of_hasForbDiv hf
      rw [hea, geom_sigma_eq hp a] at hdvd
      exact hforb q hqm (dvd_trans hqd hdvd)
    · exact ha

private lemma not_prime_of_mod_zero {n d : ℕ} (hm : n % d = 0) (hd2 : 2 ≤ d) (hdn : d < n) :
    ¬ n.Prime := by
  intro hp
  rcases hp.eq_one_or_self_of_dvd d (Nat.dvd_of_mod_eq_zero hm) with h1 | hself <;> omega

private def hasSmallDiv3 (n : ℕ) : Bool :=
  n % 3 == 0 || n % 5 == 0 || n % 7 == 0 || n % 11 == 0 || n % 13 == 0 ||
  n % 17 == 0 || n % 19 == 0 || n % 23 == 0 || n % 29 == 0

private lemma not_prime_of_hasSmallDiv3 {n : ℕ} (h : hasSmallDiv3 n = true) (h30 : 30 ≤ n) :
    ¬ n.Prime := by
  unfold hasSmallDiv3 at h; simp only [Bool.or_eq_true, beq_iff_eq] at h
  rcases h with ((((((((h1 | h2) | h3) | h4) | h5) | h6) | h7) | h8) | h9) <;>
    exact not_prime_of_mod_zero (by assumption) (by decide) (by omega)

private def hasSmallDiv4 (n : ℕ) : Bool :=
  hasSmallDiv3 n || n % 31 == 0 || n % 37 == 0 || n % 41 == 0 || n % 43 == 0 || n % 47 == 0

private lemma not_prime_of_hasSmallDiv4 {n : ℕ} (h : hasSmallDiv4 n = true) (h48 : 48 ≤ n) :
    ¬ n.Prime := by
  unfold hasSmallDiv4 at h; simp only [Bool.or_eq_true, beq_iff_eq] at h
  rcases h with (((((h0 | h1) | h2) | h3) | h4) | h5)
  · exact not_prime_of_hasSmallDiv3 h0 (by omega)
  all_goals exact not_prime_of_mod_zero (by assumption) (by decide) (by omega)

private def hasSmallDiv (n : ℕ) : List ℕ → Bool
  | [] => false
  | d :: ds => (d < n && n % d == 0) || hasSmallDiv n ds

private lemma not_prime_of_hasSmallDiv {n : ℕ} {ds : List ℕ}
    (h : hasSmallDiv n ds = true) (hds : ∀ d ∈ ds, 2 ≤ d) : ¬ n.Prime := by
  induction ds with
  | nil => simp [hasSmallDiv] at h
  | cons d ds ih =>
    simp only [hasSmallDiv, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
    rcases h with ⟨hlt, hmod⟩ | hrest
    · exact not_prime_of_mod_zero hmod (hds d (by simp)) hlt
    · exact ih hrest (fun x hx => hds x (by simp [hx]))

private def p5SmallDivs : List ℕ :=
  [3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97]

private lemma p5SmallDivs_ge2 : ∀ d ∈ p5SmallDivs, 2 ≤ d := by decide

private def checkP5Single (U V N D q : ℕ) : Bool :=
  if hasSmallDiv q p5SmallDivs then true
  else
    let e := bumpE q 5 1
    let s := geomS q e
    let k := geomK q e
    if decide (27 * D * k ≤ 26 * N * s) then true
    else if decide (26 * U * s + 1 < 27 * V * k) then
      let e2 := bumpE q 5 (e + 1)
      decide (27 * D * geomK q e2 ≤ 26 * N * geomS q e2)
    else false

private lemma ne_of_checkP5Single {m A SA p5 e5 U V N D q : ℕ}
    (hm0 : m ≠ 0) (hp5 : p5.Prime) (he5 : 1 ≤ e5) (hD : 0 < D) (hV : V ≤ A)
    (hub : SA * V ≤ A * U) (hlb : N * A ≤ D * SA)
    (hm2 : m ^ 2 = A * p5 ^ (2 * e5)) (hsig : sigma 1 (m ^ 2) = SA * sigma 1 (p5 ^ (2 * e5)))
    (heq : 26 * sigma 1 (m ^ 2) = 27 * m ^ 2 - 1)
    (hforb : ∀ r ∈ forbPrimes, ¬ r ∣ sigma 1 (m ^ 2))
    (hcheck : checkP5Single U V N D q = true) : p5 ≠ q := by
  rintro rfl; unfold checkP5Single at hcheck
  by_cases hdiv : hasSmallDiv p5 p5SmallDivs = true
  · exact not_prime_of_hasSmallDiv hdiv p5SmallDivs_ge2 hp5
  rw [Bool.eq_false_iff.mpr hdiv] at hcheck; simp only [Bool.false_eq_true, ↓reduceIte] at hcheck
  have hdvd5 : sigma 1 (p5 ^ (2 * e5)) ∣ sigma 1 (m ^ 2) := by rw [hsig]; exact dvd_mul_left _ _
  set e := bumpE p5 5 1
  have he_le : e ≤ e5 := bumpE_le hp5 hdvd5 hforb 5 1 he5
  by_cases hlo1 : 27 * D * geomK p5 e ≤ 26 * N * geomS p5 e
  · exact elim_lower_tail hm0 (by rw [hm2, mul_one]) (by rw [hsig, mul_one]) heq
      (mul_lb hlb (geom_lb hp5 he_le)) (le_refl 1) (Nat.mul_pos hD (geomK_pos hp5 e))
      (by linarith only [hlo1])
  rw [decide_eq_false hlo1] at hcheck; simp only [Bool.false_eq_true, ↓reduceIte] at hcheck
  by_cases hup1 : 26 * U * geomS p5 e + 1 < 27 * V * geomK p5 e
  · simp only [hup1, decide_true, ↓reduceIte, decide_eq_true_eq] at hcheck
    have hne : e5 ≠ e := by
      intro heq_e
      have hub5 := mul_ub hub (geom_ub hp5 heq_e); rw [← hsig, ← hm2] at hub5
      have hV5 : V * geomK p5 e ≤ m ^ 2 := by rw [hm2]; exact Nat.mul_le_mul hV (geomK_le_pow hp5 he_le)
      exact elim_upper_nonstrict hm0 heq hV5 hub5 (by linarith only [hup1])
    have he2_le : bumpE p5 5 (e + 1) ≤ e5 := bumpE_le hp5 hdvd5 hforb 5 (e + 1) (by omega)
    exact elim_lower_tail hm0 (by rw [hm2, mul_one]) (by rw [hsig, mul_one]) heq
      (mul_lb hlb (geom_lb hp5 he2_le)) (le_refl 1) (Nat.mul_pos hD (geomK_pos hp5 _))
      (by linarith only [hcheck])
  · rw [decide_eq_false hup1] at hcheck; simp at hcheck

private def checkUbLbLoop (U V N D p4 : ℕ) : ℕ → ℕ → Bool
  | 0, _ => false
  | fuel + 1, u =>
    if u < p4 + 2 then true
    else if decide (27 * D * (u * u) ≤ 26 * N * (u * u + u + 1)) then true
    else if checkP5Single U V N D u then
      if u < p4 + 4 then true else checkUbLbLoop U V N D p4 fuel (u - 2)
    else false

private lemma false_of_checkUbLbLoop {m A SA p4 p5 e5 U V N D : ℕ}
    (hm0 : m ≠ 0) (hp5 : p5.Prime) (hp5o : p5 % 2 = 1) (he5 : 1 ≤ e5) (hp45 : p4 + 2 ≤ p5)
    (hD : 0 < D) (hV : V ≤ A) (hub : SA * V ≤ A * U) (hlb : N * A ≤ D * SA)
    (hm2 : m ^ 2 = A * p5 ^ (2 * e5)) (hsig : sigma 1 (m ^ 2) = SA * sigma 1 (p5 ^ (2 * e5)))
    (heq : 26 * sigma 1 (m ^ 2) = 27 * m ^ 2 - 1)
    (hforb : ∀ r ∈ forbPrimes, ¬ r ∣ sigma 1 (m ^ 2)) :
    ∀ fuel u, p5 ≤ u → u % 2 = 1 → checkUbLbLoop U V N D p4 fuel u = true → False := by
  intro fuel
  induction fuel with
  | zero => intro u _ _ h; simp [checkUbLbLoop] at h
  | succ fuel ih =>
    intro u hpu huo hloop; unfold checkUbLbLoop at hloop
    by_cases hlt : u < p4 + 2
    · omega
    simp only [hlt, ↓reduceIte] at hloop
    by_cases hlo : 27 * D * (u * u) ≤ 26 * N * (u * u + u + 1)
    · have hu_pos : 0 < u := lt_of_lt_of_le hp5.pos hpu
      exact elim_lower_tail hm0 (by rw [hm2, mul_one]) (by rw [hsig, mul_one]) heq
        (mul_lb hlb (prime_pow_sigma_lower2_le hp5 he5 hpu)) (le_refl 1)
        (Nat.mul_pos hD (Nat.mul_pos hu_pos hu_pos)) (by linarith only [hlo])
    rw [decide_eq_false hlo] at hloop; simp only [Bool.false_eq_true, ↓reduceIte] at hloop
    by_cases hsing : checkP5Single U V N D u = true
    · simp only [hsing, ↓reduceIte] at hloop
      have hne := ne_of_checkP5Single hm0 hp5 he5 hD hV hub hlb hm2 hsig heq hforb hsing
      by_cases hlt4 : u < p4 + 4
      · omega
      simp only [hlt4, ↓reduceIte] at hloop
      exact ih (u - 2) (by omega) (by omega) hloop
    · rw [Bool.eq_false_iff.mpr hsing] at hloop; simp at hloop

private def checkUbLb (U V N D p4 : ℕ) : Bool :=
  if decide (27 * D ≤ 26 * N) then true
  else
    let num := 27 * V
    let prod := 26 * U
    if num ≤ prod then false
    else
      let den := num - prod
      let u0 := num / den
      let u := if u0 % 2 == 0 then u0 - 1 else u0
      checkUbLbLoop U V N D p4 12 u

private lemma false_of_checkUbLb {m A SA p4 p5 e5 U V N D : ℕ}
    (hm0 : m ≠ 0) (hp5 : p5.Prime) (hp5o : p5 % 2 = 1) (he5 : 1 ≤ e5) (hp45 : p4 + 2 ≤ p5)
    (hA : 0 < A) (hU : 0 < U) (hD : 0 < D) (hV : V ≤ A)
    (hub : SA * V ≤ A * U) (hlb : N * A ≤ D * SA)
    (hm2 : m ^ 2 = A * p5 ^ (2 * e5)) (hsig : sigma 1 (m ^ 2) = SA * sigma 1 (p5 ^ (2 * e5)))
    (heq : 26 * sigma 1 (m ^ 2) = 27 * m ^ 2 - 1)
    (hforb : ∀ r ∈ forbPrimes, ¬ r ∣ sigma 1 (m ^ 2))
    (hcheck : checkUbLb U V N D p4 = true) : False := by
  unfold checkUbLb at hcheck
  by_cases hlb0 : 27 * D ≤ 26 * N
  · exact elim_lower_tail hm0 hm2 hsig heq hlb (self_le_sigma_one (pow_ne_zero _ hp5.ne_zero)) hD hlb0
  rw [decide_eq_false hlb0] at hcheck; simp only [Bool.false_eq_true, ↓reduceIte] at hcheck
  set num := 27 * V; set prod := 26 * U
  by_cases hle : num ≤ prod
  · simp [hle] at hcheck
  simp only [hle, ↓reduceIte] at hcheck
  have hgt : prod < num := Nat.lt_of_not_ge hle
  set den := num - prod
  have hden_pos : 0 < den := by omega
  have hup := upper_ratio_last hm0 hp5 he5 hA hU hV hm2 hsig heq hub
  have hmul : (num - prod) * p5 ≤ num := by
    have hp5_1 : 1 ≤ p5 := hp5.one_le
    have hgt' : 26 * U ≤ 27 * V := hgt.le
    dsimp only [num, prod]; zify [hp5_1, hgt'] at hup ⊢; nlinarith only [hup]
  set u0 := num / den
  have hp5_le_u0 : p5 ≤ u0 := (Nat.le_div_iff_mul_le hden_pos).mpr (by rw [mul_comm]; exact hmul)
  set u := if u0 % 2 == 0 then u0 - 1 else u0
  have hp5_le_u : p5 ≤ u := by
    dsimp only [u]; split_ifs with hev
    · simp only [beq_iff_eq] at hev; omega
    · exact hp5_le_u0
  have hu_odd : u % 2 = 1 := by
    dsimp only [u]; split_ifs with hev
    · simp only [beq_iff_eq] at hev; have : 1 ≤ u0 := le_trans hp5.one_le hp5_le_u0; omega
    · simp only [beq_iff_eq] at hev; omega
  exact false_of_checkUbLbLoop hm0 hp5 hp5o he5 hp45 hD hV hub hlb hm2 hsig heq hforb
    12 u hp5_le_u hu_odd hcheck

private def splitE (cont : ℕ → ℕ → ℕ → ℕ → Bool) (U V N D p : ℕ) : ℕ → ℕ → Bool
  | 0, a => cont (U * p) (V * (p - 1)) (N * geomS p a) (D * geomK p a)
  | fuel + 1, a =>
    let s := geomS p a
    let k := geomK p a
    if cont (U * p) (V * (p - 1)) (N * s) (D * k) then true
    else if cont (U * s) (V * k) (N * s) (D * k) then
      splitE cont U V N D p fuel (bumpE p 5 (a + 1))
    else false

private lemma false_of_splitE {m A SA p e U V N D : ℕ} {cont : ℕ → ℕ → ℕ → ℕ → Bool}
    (hp : p.Prime) (he : 1 ≤ e) (hU : 0 < U) (hD : 0 < D) (hV : V ≤ A)
    (hub : SA * V ≤ A * U) (hlb : N * A ≤ D * SA)
    (hdvd : sigma 1 (p ^ (2 * e)) ∣ sigma 1 (m ^ 2))
    (hforb : ∀ r ∈ forbPrimes, ¬ r ∣ sigma 1 (m ^ 2))
    (hcont : ∀ U' V' N' D',
      0 < U' → 0 < D' → V' ≤ A * p ^ (2 * e) →
      (SA * sigma 1 (p ^ (2 * e))) * V' ≤ (A * p ^ (2 * e)) * U' →
      N' * (A * p ^ (2 * e)) ≤ D' * (SA * sigma 1 (p ^ (2 * e))) →
      cont U' V' N' D' = true → False) :
    ∀ fuel a, a ≤ e → splitE cont U V N D p fuel a = true → False := by
  intro fuel
  induction fuel with
  | zero =>
    intro a ha hc
    exact hcont _ _ _ _ (Nat.mul_pos hU hp.pos) (Nat.mul_pos hD (geomK_pos hp a))
      (Nat.mul_le_mul hV (sub_one_le_pow hp (by omega)))
      (mul_ub hub (sigma_prime_pow_mul_sub_le p (2 * e) hp)) (mul_lb hlb (geom_lb hp ha)) hc
  | succ fuel ih =>
    intro a ha hc; unfold splitE at hc
    by_cases h1 : cont (U * p) (V * (p - 1)) (N * geomS p a) (D * geomK p a) = true
    · exact hcont _ _ _ _ (Nat.mul_pos hU hp.pos) (Nat.mul_pos hD (geomK_pos hp a))
        (Nat.mul_le_mul hV (sub_one_le_pow hp (by omega)))
        (mul_ub hub (sigma_prime_pow_mul_sub_le p (2 * e) hp)) (mul_lb hlb (geom_lb hp ha)) h1
    simp only [Bool.eq_false_iff.mpr h1, Bool.false_eq_true, ↓reduceIte] at hc
    by_cases h2 : cont (U * geomS p a) (V * geomK p a) (N * geomS p a) (D * geomK p a) = true
    · simp only [h2, ↓reduceIte] at hc
      by_cases hea : e = a
      · exact hcont _ _ _ _ (Nat.mul_pos hU (geomS_pos p a)) (Nat.mul_pos hD (geomK_pos hp a))
          (Nat.mul_le_mul hV (geomK_le_pow hp ha))
          (mul_ub hub (geom_ub hp hea)) (mul_lb hlb (geom_lb hp ha)) h2
      · exact ih (bumpE p 5 (a + 1)) (bumpE_le hp hdvd hforb 5 (a + 1) (by omega)) hc
    · rw [Bool.eq_false_iff.mpr h2] at hc; simp at hc

private lemma p4_lt_of_ub {m A SA p4 p5 e4 e5 U V B : ℕ}
    (hm0 : m ≠ 0) (hp4 : p4.Prime) (hp5 : p5.Prime)
    (hp4o : p4 % 2 = 1) (hp5o : p5 % 2 = 1) (h45 : p4 < p5) (he4 : 1 ≤ e4) (he5 : 1 ≤ e5)
    (hA : 0 < A) (hU : 0 < U) (hV : V ≤ A) (hub : SA * V ≤ A * U)
    (hm2 : m ^ 2 = (A * p4 ^ (2 * e4)) * p5 ^ (2 * e5))
    (hsig : sigma 1 (m ^ 2) = (SA * sigma 1 (p4 ^ (2 * e4))) * sigma 1 (p5 ^ (2 * e5)))
    (heq : 26 * sigma 1 (m ^ 2) = 27 * m ^ 2 - 1) (hB : 2 ≤ B)
    (hfail : 26 * U * B * (B + 2) < 27 * V * (B - 1) * (B + 1)) : p4 < B := by
  have hup := upper_ratio_last hm0 hp5 he5 (Nat.mul_pos hA (pow_pos hp4.pos _))
    (Nat.mul_pos hU hp4.pos) (Nat.mul_le_mul hV (sub_one_le_pow hp4 (by omega)))
    hm2 hsig heq (mul_ub hub (sigma_prime_pow_mul_sub_le p4 (2 * e4) hp4))
  by_contra hge
  have r1 : (B - 1) * p4 ≤ B * (p4 - 1) := ratio_step (by omega) hp4.one_le (by omega)
  have r2 : (B + 1) * p5 ≤ (B + 2) * (p5 - 1) := by
    simpa [Nat.add_sub_cancel] using ratio_step (by omega : 1 ≤ B + 2) hp5.one_le (by omega : B + 2 ≤ p5)
  have r12 : (B - 1) * (B + 1) * (p4 * p5) ≤ B * (B + 2) * ((p4 - 1) * (p5 - 1)) := by
    have h := Nat.mul_le_mul r1 r2; linarith only [h]
  have h1 := Nat.mul_le_mul_left (27 * V) r12
  have h2 := Nat.mul_le_mul_left (B * (B + 2)) hup
  have h3 := Nat.mul_lt_mul_of_pos_right hfail (Nat.mul_pos hp4.pos hp5.pos)
  linarith only [h1, h2, h3]

private lemma p4_gt_of_lb {m A SA p4 p5 e4 e5 N D B : ℕ}
    (hm0 : m ≠ 0) (hp4 : p4.Prime) (hp5 : p5.Prime) (he4 : 1 ≤ e4) (hD : 0 < D) (hlb : N * A ≤ D * SA)
    (hm2 : m ^ 2 = (A * p4 ^ (2 * e4)) * p5 ^ (2 * e5))
    (hsig : sigma 1 (m ^ 2) = (SA * sigma 1 (p4 ^ (2 * e4))) * sigma 1 (p5 ^ (2 * e5)))
    (heq : 26 * sigma 1 (m ^ 2) = 27 * m ^ 2 - 1)
    (hfail : 27 * D * (B * B) ≤ 26 * N * (B * B + B + 1)) : B < p4 := by
  by_contra hge
  have hle : p4 ≤ B := by omega
  have hBpos : 0 < B := lt_of_lt_of_le hp4.pos hle
  exact elim_lower_tail hm0 hm2 hsig heq (mul_lb hlb (prime_pow_sigma_lower2_le hp4 he4 hle))
    (self_le_sigma_one (pow_ne_zero _ hp5.ne_zero))
    (Nat.mul_pos hD (Nat.mul_pos hBpos hBpos)) (by linarith only [hfail])

private def p4Tree (U V N D : ℕ) : ℕ → ℕ → Bool
  | 0, lo =>
    if hasSmallDiv4 lo then true
    else if decide (26 * U * lo * (lo + 2) < 27 * V * (lo - 1) * (lo + 1)) then true
    else if decide (27 * D * (lo * lo) ≤ 26 * N * (lo * lo + lo + 1)) then true
    else splitE (fun u v n d => checkUbLb u v n d lo) U V N D lo 2 (bumpE lo 5 1)
  | d + 1, lo =>
    if decide (26 * U * lo * (lo + 2) < 27 * V * (lo - 1) * (lo + 1)) then true
    else
      let hi := lo + 2 ^ (d + 2) - 2
      if decide (27 * D * (hi * hi) ≤ 26 * N * (hi * hi + hi + 1)) then true
      else p4Tree U V N D d lo && p4Tree U V N D d (lo + 2 ^ (d + 1))

private lemma false_of_p4Tree {m A SA p4 p5 e4 e5 U V N D : ℕ}
    (hm0 : m ≠ 0) (hp4 : p4.Prime) (hp5 : p5.Prime)
    (hp4o : p4 % 2 = 1) (hp5o : p5 % 2 = 1) (h45 : p4 < p5) (he4 : 1 ≤ e4) (he5 : 1 ≤ e5)
    (hA : 0 < A) (hU : 0 < U) (hD : 0 < D) (hV : V ≤ A) (hub : SA * V ≤ A * U) (hlb : N * A ≤ D * SA)
    (hm2 : m ^ 2 = (A * p4 ^ (2 * e4)) * p5 ^ (2 * e5))
    (hsig : sigma 1 (m ^ 2) = (SA * sigma 1 (p4 ^ (2 * e4))) * sigma 1 (p5 ^ (2 * e5)))
    (heq : 26 * sigma 1 (m ^ 2) = 27 * m ^ 2 - 1)
    (hforb : ∀ r ∈ forbPrimes, ¬ r ∣ sigma 1 (m ^ 2)) :
    ∀ d lo, 48 ≤ lo → lo % 2 = 1 → lo ≤ p4 → p4 < lo + 2 ^ (d + 1) →
      p4Tree U V N D d lo = true → False := by
  intro d
  induction d with
  | zero =>
    intro lo hlo48 hloo hle hlt htree
    have heqc : p4 = lo := by omega
    subst heqc; unfold p4Tree at htree
    by_cases hdiv : hasSmallDiv4 p4 = true
    · exact not_prime_of_hasSmallDiv4 hdiv hlo48 hp4
    rw [Bool.eq_false_iff.mpr hdiv] at htree; simp only [Bool.false_eq_true, ↓reduceIte] at htree
    by_cases hub' : 26 * U * p4 * (p4 + 2) < 27 * V * (p4 - 1) * (p4 + 1)
    · have := p4_lt_of_ub hm0 hp4 hp5 hp4o hp5o h45 he4 he5 hA hU hV hub hm2 hsig heq (by omega) hub'
      omega
    rw [decide_eq_false hub'] at htree; simp only [Bool.false_eq_true, ↓reduceIte] at htree
    by_cases hlb' : 27 * D * (p4 * p4) ≤ 26 * N * (p4 * p4 + p4 + 1)
    · have := p4_gt_of_lb hm0 hp4 hp5 he4 hD hlb hm2 hsig heq hlb'; omega
    rw [decide_eq_false hlb'] at htree; simp only [Bool.false_eq_true, ↓reduceIte] at htree
    have hdvd4 : sigma 1 (p4 ^ (2 * e4)) ∣ sigma 1 (m ^ 2) := by
      rw [hsig]; exact dvd_mul_of_dvd_left (dvd_mul_left _ _) _
    have hA4 : 0 < A * p4 ^ (2 * e4) := Nat.mul_pos hA (pow_pos hp4.pos _)
    exact false_of_splitE hp4 he4 hU hD hV hub hlb hdvd4 hforb
      (fun U' V' N' D' hU' hD' hV' hub' hlb' hc =>
        false_of_checkUbLb hm0 hp5 hp5o he5 (by omega) hA4 hU' hD' hV' hub' hlb' hm2 hsig heq hforb hc)
      2 (bumpE p4 5 1) (bumpE_le hp4 hdvd4 hforb 5 1 he4) htree
  | succ d ih =>
    intro lo hlo48 hloo hle hlt htree; unfold p4Tree at htree
    by_cases hub' : 26 * U * lo * (lo + 2) < 27 * V * (lo - 1) * (lo + 1)
    · have := p4_lt_of_ub hm0 hp4 hp5 hp4o hp5o h45 he4 he5 hA hU hV hub hm2 hsig heq (by omega) hub'
      omega
    rw [decide_eq_false hub'] at htree; simp only [Bool.false_eq_true, ↓reduceIte] at htree
    set hi := lo + 2 ^ (d + 2) - 2
    by_cases hlb' : 27 * D * (hi * hi) ≤ 26 * N * (hi * hi + hi + 1)
    · have hgt := p4_gt_of_lb hm0 hp4 hp5 he4 hD hlb hm2 hsig heq hlb'
      have hev : 2 ^ (d + 2) = 2 * 2 ^ (d + 1) := by ring
      omega
    rw [decide_eq_false hlb'] at htree
    simp only [Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true] at htree
    by_cases hmid : p4 < lo + 2 ^ (d + 1)
    · exact ih lo hlo48 hloo hle hmid htree.1
    · have h2 : 2 ^ (d + 1 + 1) = 2 ^ (d + 1) + 2 ^ (d + 1) := by ring
      have hev : 2 ^ (d + 1) = 2 * 2 ^ d := by ring
      exact ih (lo + 2 ^ (d + 1)) (by omega) (by omega) (by omega) (by omega) htree.2

private def findD4 (U V lo : ℕ) : ℕ → ℕ → Option ℕ
  | _, 0 => none
  | d, fuel + 1 =>
    let hi := lo + 2 ^ (d + 1)
    if decide (26 * U * hi * (hi + 2) < 27 * V * (hi - 1) * (hi + 1)) then some d
    else findD4 U V lo (d + 1) fuel

private lemma findD4_spec {U V lo : ℕ} :
    ∀ fuel d d', findD4 U V lo d fuel = some d' →
      26 * U * (lo + 2 ^ (d' + 1)) * (lo + 2 ^ (d' + 1) + 2) <
        27 * V * (lo + 2 ^ (d' + 1) - 1) * (lo + 2 ^ (d' + 1) + 1) := by
  intro fuel; induction fuel with
  | zero => intro d d' h; simp [findD4] at h
  | succ fuel ih =>
    intro d d' h; unfold findD4 at h; dsimp only at h
    split_ifs at h with hlt
    · simp only [Option.some.injEq] at h; subst h; exact of_decide_eq_true hlt
    · exact ih (d + 1) d' h

private def p4All (U V N D lo : ℕ) : Bool :=
  if decide (27 * D ≤ 26 * N) then true
  else match findD4 U V lo 0 17 with | none => false | some d => p4Tree U V N D d lo

private lemma false_of_p4All {m A SA p4 p5 e4 e5 U V N D lo : ℕ}
    (hm0 : m ≠ 0) (hp4 : p4.Prime) (hp5 : p5.Prime)
    (hp4o : p4 % 2 = 1) (hp5o : p5 % 2 = 1) (h45 : p4 < p5) (he4 : 1 ≤ e4) (he5 : 1 ≤ e5)
    (hA : 0 < A) (hU : 0 < U) (hD : 0 < D) (hV : V ≤ A) (hub : SA * V ≤ A * U) (hlb : N * A ≤ D * SA)
    (hm2 : m ^ 2 = (A * p4 ^ (2 * e4)) * p5 ^ (2 * e5))
    (hsig : sigma 1 (m ^ 2) = (SA * sigma 1 (p4 ^ (2 * e4))) * sigma 1 (p5 ^ (2 * e5)))
    (heq : 26 * sigma 1 (m ^ 2) = 27 * m ^ 2 - 1)
    (hforb : ∀ r ∈ forbPrimes, ¬ r ∣ sigma 1 (m ^ 2))
    (hlo48 : 48 ≤ lo) (hloo : lo % 2 = 1) (hle : lo ≤ p4)
    (hall : p4All U V N D lo = true) : False := by
  unfold p4All at hall
  by_cases hlb0 : 27 * D ≤ 26 * N
  · have hy := Nat.mul_le_mul (self_le_sigma_one (pow_ne_zero (2 * e4) hp4.ne_zero))
      (self_le_sigma_one (pow_ne_zero (2 * e5) hp5.ne_zero))
    exact elim_lower_tail hm0 (by rw [hm2, mul_assoc]) (by rw [hsig, mul_assoc]) heq hlb hy hD hlb0
  rw [decide_eq_false hlb0] at hall; simp only [Bool.false_eq_true, ↓reduceIte] at hall
  cases hf : findD4 U V lo 0 17 with
  | none => rw [hf] at hall; simp at hall
  | some d =>
    rw [hf] at hall
    have hlt := p4_lt_of_ub hm0 hp4 hp5 hp4o hp5o h45 he4 he5 hA hU hV hub hm2 hsig heq
      (le_trans (by omega : 2 ≤ lo) (Nat.le_add_right _ _)) (findD4_spec 17 0 d hf)
    exact false_of_p4Tree hm0 hp4 hp5 hp4o hp5o h45 he4 he5 hA hU hD hV hub hlb hm2 hsig heq
      hforb d lo hlo48 hloo hle hlt hall

private lemma p3_lt_of_ub {m A SA p3 p4 p5 e3 e4 e5 U V B : ℕ}
    (hm0 : m ≠ 0) (hp3 : p3.Prime) (hp4 : p4.Prime) (hp5 : p5.Prime)
    (hp3o : p3 % 2 = 1) (hp4o : p4 % 2 = 1) (hp5o : p5 % 2 = 1)
    (h34 : p3 < p4) (h45 : p4 < p5) (he3 : 1 ≤ e3) (he4 : 1 ≤ e4) (he5 : 1 ≤ e5)
    (hA : 0 < A) (hU : 0 < U) (hV : V ≤ A) (hub : SA * V ≤ A * U)
    (hm2 : m ^ 2 = ((A * p3 ^ (2 * e3)) * p4 ^ (2 * e4)) * p5 ^ (2 * e5))
    (hsig : sigma 1 (m ^ 2) =
      ((SA * sigma 1 (p3 ^ (2 * e3))) * sigma 1 (p4 ^ (2 * e4))) * sigma 1 (p5 ^ (2 * e5)))
    (heq : 26 * sigma 1 (m ^ 2) = 27 * m ^ 2 - 1) (hB : 2 ≤ B)
    (hfail : 26 * U * B * (B + 2) * (B + 4) < 27 * V * (B - 1) * (B + 1) * (B + 3)) : p3 < B := by
  have hub34 := mul_ub (mul_ub hub (sigma_prime_pow_mul_sub_le p3 (2 * e3) hp3))
    (sigma_prime_pow_mul_sub_le p4 (2 * e4) hp4)
  have hup := upper_ratio_last hm0 hp5 he5
    (Nat.mul_pos (Nat.mul_pos hA (pow_pos hp3.pos _)) (pow_pos hp4.pos _))
    (Nat.mul_pos (Nat.mul_pos hU hp3.pos) hp4.pos)
    (Nat.mul_le_mul (Nat.mul_le_mul hV (sub_one_le_pow hp3 (by omega)))
      (sub_one_le_pow hp4 (by omega)))
    hm2 hsig heq hub34
  by_contra hge
  have r1 : (B - 1) * p3 ≤ B * (p3 - 1) := ratio_step (by omega) hp3.one_le (by omega)
  have r2 : (B + 1) * p4 ≤ (B + 2) * (p4 - 1) := by
    simpa [Nat.add_sub_cancel] using ratio_step (by omega : 1 ≤ B + 2) hp4.one_le (by omega : B + 2 ≤ p4)
  have r3 : (B + 3) * p5 ≤ (B + 4) * (p5 - 1) := by
    simpa [Nat.add_sub_cancel] using ratio_step (by omega : 1 ≤ B + 4) hp5.one_le (by omega : B + 4 ≤ p5)
  have r123 : (B - 1) * (B + 1) * (B + 3) * (p3 * p4 * p5) ≤
      B * (B + 2) * (B + 4) * ((p3 - 1) * (p4 - 1) * (p5 - 1)) := by
    have h := Nat.mul_le_mul (Nat.mul_le_mul r1 r2) r3; linarith only [h]
  have h1 : 27 * V * (B - 1) * (B + 1) * (B + 3) * (p3 * p4 * p5) ≤
      27 * V * B * (B + 2) * (B + 4) * ((p3 - 1) * (p4 - 1) * (p5 - 1)) := by
    have := Nat.mul_le_mul_left (27 * V) r123; linarith only [this]
  have h2 : 27 * V * B * (B + 2) * (B + 4) * ((p3 - 1) * (p4 - 1) * (p5 - 1)) ≤
      26 * U * B * (B + 2) * (B + 4) * (p3 * p4 * p5) := by
    have := Nat.mul_le_mul_left (B * (B + 2) * (B + 4)) hup; linarith only [this]
  have h3 := Nat.mul_lt_mul_of_pos_right hfail (Nat.mul_pos (Nat.mul_pos hp3.pos hp4.pos) hp5.pos)
  exact (lt_of_le_of_lt (le_trans h1 h2) h3).false

private lemma p3_gt_of_lb {m A SA p3 p4 p5 e3 e4 e5 N D B : ℕ}
    (hm0 : m ≠ 0) (hp3 : p3.Prime) (hp4 : p4.Prime) (hp5 : p5.Prime) (he3 : 1 ≤ e3)
    (hD : 0 < D) (hlb : N * A ≤ D * SA)
    (hm2 : m ^ 2 = ((A * p3 ^ (2 * e3)) * p4 ^ (2 * e4)) * p5 ^ (2 * e5))
    (hsig : sigma 1 (m ^ 2) =
      ((SA * sigma 1 (p3 ^ (2 * e3))) * sigma 1 (p4 ^ (2 * e4))) * sigma 1 (p5 ^ (2 * e5)))
    (heq : 26 * sigma 1 (m ^ 2) = 27 * m ^ 2 - 1)
    (hfail : 27 * D * (B * B) ≤ 26 * N * (B * B + B + 1)) : B < p3 := by
  by_contra hge
  have hle : p3 ≤ B := by omega
  have hBpos : 0 < B := lt_of_lt_of_le hp3.pos hle
  have hy := Nat.mul_le_mul (self_le_sigma_one (pow_ne_zero (2 * e4) hp4.ne_zero))
    (self_le_sigma_one (pow_ne_zero (2 * e5) hp5.ne_zero))
  exact elim_lower_tail hm0 (by rw [hm2, mul_assoc]) (by rw [hsig, mul_assoc]) heq
    (mul_lb hlb (prime_pow_sigma_lower2_le hp3 he3 hle)) hy
    (Nat.mul_pos hD (Nat.mul_pos hBpos hBpos)) (by linarith only [hfail])

private def p3Tree (U V N D : ℕ) : ℕ → ℕ → Bool
  | 0, lo =>
    if hasSmallDiv3 lo then true
    else if decide (26 * U * lo * (lo + 2) * (lo + 4) < 27 * V * (lo - 1) * (lo + 1) * (lo + 3)) then true
    else if decide (27 * D * (lo * lo) ≤ 26 * N * (lo * lo + lo + 1)) then true
    else splitE (fun u v n d => p4All u v n d (lo + 2)) U V N D lo 2 (bumpE lo 5 1)
  | d + 1, lo =>
    if decide (26 * U * lo * (lo + 2) * (lo + 4) < 27 * V * (lo - 1) * (lo + 1) * (lo + 3)) then true
    else
      let hi := lo + 2 ^ (d + 2) - 2
      if decide (27 * D * (hi * hi) ≤ 26 * N * (hi * hi + hi + 1)) then true
      else p3Tree U V N D d lo && p3Tree U V N D d (lo + 2 ^ (d + 1))

private lemma false_of_p3Tree {m A SA p3 p4 p5 e3 e4 e5 U V N D : ℕ}
    (hm0 : m ≠ 0) (hp3 : p3.Prime) (hp4 : p4.Prime) (hp5 : p5.Prime)
    (hp3o : p3 % 2 = 1) (hp4o : p4 % 2 = 1) (hp5o : p5 % 2 = 1)
    (h34 : p3 < p4) (h45 : p4 < p5) (he3 : 1 ≤ e3) (he4 : 1 ≤ e4) (he5 : 1 ≤ e5)
    (hA : 0 < A) (hU : 0 < U) (hD : 0 < D) (hV : V ≤ A) (hub : SA * V ≤ A * U) (hlb : N * A ≤ D * SA)
    (hm2 : m ^ 2 = ((A * p3 ^ (2 * e3)) * p4 ^ (2 * e4)) * p5 ^ (2 * e5))
    (hsig : sigma 1 (m ^ 2) =
      ((SA * sigma 1 (p3 ^ (2 * e3))) * sigma 1 (p4 ^ (2 * e4))) * sigma 1 (p5 ^ (2 * e5)))
    (heq : 26 * sigma 1 (m ^ 2) = 27 * m ^ 2 - 1)
    (hforb : ∀ r ∈ forbPrimes, ¬ r ∣ sigma 1 (m ^ 2)) :
    ∀ d lo, 48 ≤ lo → lo % 2 = 1 → lo ≤ p3 → p3 < lo + 2 ^ (d + 1) →
      p3Tree U V N D d lo = true → False := by
  intro d
  induction d with
  | zero =>
    intro lo hlo48 hloo hle hlt htree
    have heqc : p3 = lo := by omega
    subst heqc; unfold p3Tree at htree
    by_cases hdiv : hasSmallDiv3 p3 = true
    · exact not_prime_of_hasSmallDiv3 hdiv (by omega) hp3
    rw [Bool.eq_false_iff.mpr hdiv] at htree; simp only [Bool.false_eq_true, ↓reduceIte] at htree
    by_cases hub' : 26 * U * p3 * (p3 + 2) * (p3 + 4) < 27 * V * (p3 - 1) * (p3 + 1) * (p3 + 3)
    · have := p3_lt_of_ub hm0 hp3 hp4 hp5 hp3o hp4o hp5o h34 h45 he3 he4 he5 hA hU hV hub hm2 hsig
        heq (by omega) hub'
      omega
    rw [decide_eq_false hub'] at htree; simp only [Bool.false_eq_true, ↓reduceIte] at htree
    by_cases hlb' : 27 * D * (p3 * p3) ≤ 26 * N * (p3 * p3 + p3 + 1)
    · have := p3_gt_of_lb hm0 hp3 hp4 hp5 he3 hD hlb hm2 hsig heq hlb'; omega
    rw [decide_eq_false hlb'] at htree; simp only [Bool.false_eq_true, ↓reduceIte] at htree
    have hdvd3 : sigma 1 (p3 ^ (2 * e3)) ∣ sigma 1 (m ^ 2) := by
      rw [hsig]; exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_left _ _) _) _
    have hA3 : 0 < A * p3 ^ (2 * e3) := Nat.mul_pos hA (pow_pos hp3.pos _)
    exact false_of_splitE hp3 he3 hU hD hV hub hlb hdvd3 hforb
      (fun U' V' N' D' hU' hD' hV' hub' hlb' hc =>
        false_of_p4All hm0 hp4 hp5 hp4o hp5o h45 he4 he5 hA3 hU' hD' hV' hub' hlb' hm2 hsig heq
          hforb (by omega) (by omega) (by omega) hc)
      2 (bumpE p3 5 1) (bumpE_le hp3 hdvd3 hforb 5 1 he3) htree
  | succ d ih =>
    intro lo hlo48 hloo hle hlt htree; unfold p3Tree at htree
    by_cases hub' : 26 * U * lo * (lo + 2) * (lo + 4) < 27 * V * (lo - 1) * (lo + 1) * (lo + 3)
    · have := p3_lt_of_ub hm0 hp3 hp4 hp5 hp3o hp4o hp5o h34 h45 he3 he4 he5 hA hU hV hub hm2 hsig
        heq (by omega) hub'
      omega
    rw [decide_eq_false hub'] at htree; simp only [Bool.false_eq_true, ↓reduceIte] at htree
    set hi := lo + 2 ^ (d + 2) - 2
    by_cases hlb' : 27 * D * (hi * hi) ≤ 26 * N * (hi * hi + hi + 1)
    · have hgt := p3_gt_of_lb hm0 hp3 hp4 hp5 he3 hD hlb hm2 hsig heq hlb'
      have hev : 2 ^ (d + 2) = 2 * 2 ^ (d + 1) := by ring
      omega
    rw [decide_eq_false hlb'] at htree
    simp only [Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true] at htree
    by_cases hmid : p3 < lo + 2 ^ (d + 1)
    · exact ih lo hlo48 hloo hle hmid htree.1
    · have h2 : 2 ^ (d + 1 + 1) = 2 ^ (d + 1) + 2 ^ (d + 1) := by ring
      have hev : 2 ^ (d + 1) = 2 * 2 ^ d := by ring
      exact ih (lo + 2 ^ (d + 1)) (by omega) (by omega) (by omega) (by omega) htree.2

private def findD3 (U V lo : ℕ) : ℕ → ℕ → Option ℕ
  | _, 0 => none
  | d, fuel + 1 =>
    let hi := lo + 2 ^ (d + 1)
    if decide (26 * U * hi * (hi + 2) * (hi + 4) < 27 * V * (hi - 1) * (hi + 1) * (hi + 3)) then
      some d
    else findD3 U V lo (d + 1) fuel

private lemma findD3_spec {U V lo : ℕ} :
    ∀ fuel d d', findD3 U V lo d fuel = some d' →
      26 * U * (lo + 2 ^ (d' + 1)) * (lo + 2 ^ (d' + 1) + 2) * (lo + 2 ^ (d' + 1) + 4) <
        27 * V * (lo + 2 ^ (d' + 1) - 1) * (lo + 2 ^ (d' + 1) + 1) * (lo + 2 ^ (d' + 1) + 3) := by
  intro fuel; induction fuel with
  | zero => intro d d' h; simp [findD3] at h
  | succ fuel ih =>
    intro d d' h; unfold findD3 at h; dsimp only at h
    split_ifs at h with hlt
    · simp only [Option.some.injEq] at h; subst h; exact of_decide_eq_true hlt
    · exact ih (d + 1) d' h

private def p3All (U V N D lo : ℕ) : Bool :=
  if decide (27 * D ≤ 26 * N) then true
  else match findD3 U V lo 0 14 with | none => false | some d => p3Tree U V N D d lo

private lemma false_of_p3All {m A SA p3 p4 p5 e3 e4 e5 U V N D lo : ℕ}
    (hm0 : m ≠ 0) (hp3 : p3.Prime) (hp4 : p4.Prime) (hp5 : p5.Prime)
    (hp3o : p3 % 2 = 1) (hp4o : p4 % 2 = 1) (hp5o : p5 % 2 = 1)
    (h34 : p3 < p4) (h45 : p4 < p5) (he3 : 1 ≤ e3) (he4 : 1 ≤ e4) (he5 : 1 ≤ e5)
    (hA : 0 < A) (hU : 0 < U) (hD : 0 < D) (hV : V ≤ A) (hub : SA * V ≤ A * U) (hlb : N * A ≤ D * SA)
    (hm2 : m ^ 2 = ((A * p3 ^ (2 * e3)) * p4 ^ (2 * e4)) * p5 ^ (2 * e5))
    (hsig : sigma 1 (m ^ 2) =
      ((SA * sigma 1 (p3 ^ (2 * e3))) * sigma 1 (p4 ^ (2 * e4))) * sigma 1 (p5 ^ (2 * e5)))
    (heq : 26 * sigma 1 (m ^ 2) = 27 * m ^ 2 - 1)
    (hforb : ∀ r ∈ forbPrimes, ¬ r ∣ sigma 1 (m ^ 2))
    (hlo48 : 48 ≤ lo) (hloo : lo % 2 = 1) (hle : lo ≤ p3)
    (hall : p3All U V N D lo = true) : False := by
  unfold p3All at hall
  by_cases hlb0 : 27 * D ≤ 26 * N
  · have hy := Nat.mul_le_mul (Nat.mul_le_mul (self_le_sigma_one (pow_ne_zero (2 * e3) hp3.ne_zero))
      (self_le_sigma_one (pow_ne_zero (2 * e4) hp4.ne_zero)))
      (self_le_sigma_one (pow_ne_zero (2 * e5) hp5.ne_zero))
    exact elim_lower_tail hm0 (by rw [hm2]; ring) (by rw [hsig]; ring) heq hlb hy hD hlb0
  rw [decide_eq_false hlb0] at hall; simp only [Bool.false_eq_true, ↓reduceIte] at hall
  cases hf : findD3 U V lo 0 14 with
  | none => rw [hf] at hall; simp at hall
  | some d =>
    rw [hf] at hall
    have hlt := p3_lt_of_ub hm0 hp3 hp4 hp5 hp3o hp4o hp5o h34 h45 he3 he4 he5 hA hU hV hub hm2 hsig
      heq (le_trans (by omega : 2 ≤ lo) (Nat.le_add_right _ _)) (findD3_spec 14 0 d hf)
    exact false_of_p3Tree hm0 hp3 hp4 hp5 hp3o hp4o hp5o h34 h45 he3 he4 he5 hA hU hD hV hub hlb
      hm2 hsig heq hforb d lo hlo48 hloo hle hlt hall

private lemma p2_lt_of_ub {m p1 p2 p3 p4 p5 e1 e2 e3 e4 e5 B : ℕ}
    (hm0 : m ≠ 0) (hp1 : p1.Prime) (hp2 : p2.Prime) (hp3 : p3.Prime) (hp4 : p4.Prime) (hp5 : p5.Prime)
    (hp2o : p2 % 2 = 1) (hp3o : p3 % 2 = 1) (hp4o : p4 % 2 = 1) (hp5o : p5 % 2 = 1)
    (h23 : p2 < p3) (h34 : p3 < p4) (h45 : p4 < p5)
    (he1 : 1 ≤ e1) (he2 : 1 ≤ e2) (he3 : 1 ≤ e3) (he4 : 1 ≤ e4) (he5 : 1 ≤ e5)
    (hm2 : m ^ 2 = (((p1 ^ (2 * e1) * p2 ^ (2 * e2)) * p3 ^ (2 * e3)) * p4 ^ (2 * e4)) * p5 ^ (2 * e5))
    (hsig : sigma 1 (m ^ 2) =
      (((sigma 1 (p1 ^ (2 * e1)) * sigma 1 (p2 ^ (2 * e2))) * sigma 1 (p3 ^ (2 * e3))) *
        sigma 1 (p4 ^ (2 * e4))) * sigma 1 (p5 ^ (2 * e5)))
    (heq : 26 * sigma 1 (m ^ 2) = 27 * m ^ 2 - 1) (hB : 2 ≤ B)
    (hfail : 26 * p1 * B * (B + 2) * (B + 4) * (B + 6) <
      27 * (p1 - 1) * (B - 1) * (B + 1) * (B + 3) * (B + 5)) : p2 < B := by
  have hub4 := mul_ub (mul_ub (mul_ub (sigma_prime_pow_mul_sub_le p1 (2 * e1) hp1)
    (sigma_prime_pow_mul_sub_le p2 (2 * e2) hp2))
    (sigma_prime_pow_mul_sub_le p3 (2 * e3) hp3))
    (sigma_prime_pow_mul_sub_le p4 (2 * e4) hp4)
  have hup := upper_ratio_last hm0 hp5 he5
    (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (pow_pos hp1.pos _) (pow_pos hp2.pos _))
      (pow_pos hp3.pos _)) (pow_pos hp4.pos _))
    (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos hp1.pos hp2.pos) hp3.pos) hp4.pos)
    (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (sub_one_le_pow hp1 (by omega))
      (sub_one_le_pow hp2 (by omega))) (sub_one_le_pow hp3 (by omega)))
      (sub_one_le_pow hp4 (by omega)))
    hm2 hsig heq hub4
  by_contra hge
  have r1 : (B - 1) * p2 ≤ B * (p2 - 1) := ratio_step (by omega) hp2.one_le (by omega)
  have r2 : (B + 1) * p3 ≤ (B + 2) * (p3 - 1) := by
    simpa [Nat.add_sub_cancel] using ratio_step (by omega : 1 ≤ B + 2) hp3.one_le (by omega : B + 2 ≤ p3)
  have r3 : (B + 3) * p4 ≤ (B + 4) * (p4 - 1) := by
    simpa [Nat.add_sub_cancel] using ratio_step (by omega : 1 ≤ B + 4) hp4.one_le (by omega : B + 4 ≤ p4)
  have r4 : (B + 5) * p5 ≤ (B + 6) * (p5 - 1) := by
    simpa [Nat.add_sub_cancel] using ratio_step (by omega : 1 ≤ B + 6) hp5.one_le (by omega : B + 6 ≤ p5)
  have r1234 : (B - 1) * (B + 1) * (B + 3) * (B + 5) * (p2 * p3 * p4 * p5) ≤
      B * (B + 2) * (B + 4) * (B + 6) * ((p2 - 1) * (p3 - 1) * (p4 - 1) * (p5 - 1)) := by
    have h := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul r1 r2) r3) r4; linarith only [h]
  have h1 : 27 * (p1 - 1) * (B - 1) * (B + 1) * (B + 3) * (B + 5) * (p2 * p3 * p4 * p5) ≤
      27 * (p1 - 1) * B * (B + 2) * (B + 4) * (B + 6) * ((p2 - 1) * (p3 - 1) * (p4 - 1) * (p5 - 1)) := by
    have := Nat.mul_le_mul_left (27 * (p1 - 1)) r1234; linarith only [this]
  have h2 : 27 * (p1 - 1) * B * (B + 2) * (B + 4) * (B + 6) *
        ((p2 - 1) * (p3 - 1) * (p4 - 1) * (p5 - 1)) ≤
      26 * p1 * B * (B + 2) * (B + 4) * (B + 6) * (p2 * p3 * p4 * p5) := by
    have := Nat.mul_le_mul_left (B * (B + 2) * (B + 4) * (B + 6)) hup; linarith only [this]
  have h3 := Nat.mul_lt_mul_of_pos_right hfail
    (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos hp2.pos hp3.pos) hp4.pos) hp5.pos)
  exact (lt_of_le_of_lt (le_trans h1 h2) h3).false

private def allOddPrimeIn (ps : List ℕ) : ℕ → ℕ → Bool
  | 0, _ => true
  | steps + 1, cur => (ps.contains cur || hasSmallDiv3 cur) && allOddPrimeIn ps steps (cur + 2)

private lemma mem_of_allOddPrimeIn {ps : List ℕ} {p : ℕ} (hp : p.Prime) (hpo : p % 2 = 1) :
    ∀ steps cur, 30 ≤ cur → cur % 2 = 1 → cur ≤ p → p < cur + 2 * steps →
      allOddPrimeIn ps steps cur = true → p ∈ ps := by
  intro steps; induction steps with
  | zero => intro cur _ _ h1 h2 _; omega
  | succ steps ih =>
    intro cur h30 hc hle hlt hall
    unfold allOddPrimeIn at hall
    simp only [Bool.and_eq_true, Bool.or_eq_true, List.contains_eq_mem, decide_eq_true_eq] at hall
    by_cases heq : p = cur
    · subst heq
      rcases hall.1 with hmem | hdiv
      · exact hmem
      · exact absurd hp (not_prime_of_hasSmallDiv3 hdiv h30)
    · exact ih (cur + 2) (by omega) (by omega) (by omega) (by omega) hall.2

private lemma factor_m5 {m p1 p2 p3 p4 p5 : ℕ} (hm0 : m ≠ 0)
    (hp1 : p1.Prime) (hp2 : p2.Prime) (hp3 : p3.Prime) (hp4 : p4.Prime) (hp5 : p5.Prime)
    (h12 : p1 < p2) (h23 : p2 < p3) (h34 : p3 < p4) (h45 : p4 < p5)
    (hpf : m.primeFactors = {p1, p2, p3, p4, p5}) :
    m ^ 2 = (((p1 ^ (2 * m.factorization p1) * p2 ^ (2 * m.factorization p2)) *
      p3 ^ (2 * m.factorization p3)) * p4 ^ (2 * m.factorization p4)) *
      p5 ^ (2 * m.factorization p5) ∧
    sigma 1 (m ^ 2) = (((sigma 1 (p1 ^ (2 * m.factorization p1)) *
      sigma 1 (p2 ^ (2 * m.factorization p2))) * sigma 1 (p3 ^ (2 * m.factorization p3))) *
      sigma 1 (p4 ^ (2 * m.factorization p4))) * sigma 1 (p5 ^ (2 * m.factorization p5)) := by
  have hm_eq : m = p1 ^ m.factorization p1 * p2 ^ m.factorization p2 *
      p3 ^ m.factorization p3 * p4 ^ m.factorization p4 * p5 ^ m.factorization p5 := by
    have hfac : m = ∏ p ∈ m.primeFactors, p ^ m.factorization p :=
      (Nat.prod_factorization_pow_eq_self hm0).symm
    have hn1 : p1 ∉ ({p2, p3, p4, p5} : Finset ℕ) := by simp; omega
    have hn2 : p2 ∉ ({p3, p4, p5} : Finset ℕ) := by simp; omega
    have hn3 : p3 ∉ ({p4, p5} : Finset ℕ) := by simp; omega
    have hn4 : p4 ∉ ({p5} : Finset ℕ) := by simp; omega
    rw [hpf, Finset.prod_insert hn1, Finset.prod_insert hn2, Finset.prod_insert hn3,
      Finset.prod_insert hn4, Finset.prod_singleton] at hfac
    simpa [mul_assoc] using hfac
  have hmsq : m ^ 2 = (((p1 ^ (2 * m.factorization p1) * p2 ^ (2 * m.factorization p2)) *
      p3 ^ (2 * m.factorization p3)) * p4 ^ (2 * m.factorization p4)) *
      p5 ^ (2 * m.factorization p5) := by
    conv_lhs => rw [hm_eq]
    simp only [mul_pow, ← pow_mul, mul_comm _ 2, mul_assoc]
  have hcop : ∀ {a b : ℕ}, a.Prime → b.Prime → a < b → ∀ x y, Nat.Coprime (a ^ x) (b ^ y) :=
    fun ha hb hlt x y => ((ha.coprime_iff_not_dvd.mpr
      (fun hd => by have := (Nat.prime_dvd_prime_iff_eq ha hb).mp hd; omega)).pow x y)
  have h13 := h12.trans h23; have h14 := h13.trans h34; have h15 := h14.trans h45
  have h24 := h23.trans h34; have h25 := h24.trans h45; have h35 := h34.trans h45
  have c1 : Nat.Coprime (p1 ^ (2 * m.factorization p1))
      (p2 ^ (2 * m.factorization p2) * p3 ^ (2 * m.factorization p3) *
        p4 ^ (2 * m.factorization p4) * p5 ^ (2 * m.factorization p5)) :=
    Nat.Coprime.mul_right (Nat.Coprime.mul_right (Nat.Coprime.mul_right
      (hcop hp1 hp2 h12 _ _) (hcop hp1 hp3 h13 _ _)) (hcop hp1 hp4 h14 _ _)) (hcop hp1 hp5 h15 _ _)
  have c2 : Nat.Coprime (p2 ^ (2 * m.factorization p2))
      (p3 ^ (2 * m.factorization p3) * p4 ^ (2 * m.factorization p4) *
        p5 ^ (2 * m.factorization p5)) :=
    Nat.Coprime.mul_right (Nat.Coprime.mul_right (hcop hp2 hp3 h23 _ _) (hcop hp2 hp4 h24 _ _))
      (hcop hp2 hp5 h25 _ _)
  have c3 : Nat.Coprime (p3 ^ (2 * m.factorization p3))
      (p4 ^ (2 * m.factorization p4) * p5 ^ (2 * m.factorization p5)) :=
    Nat.Coprime.mul_right (hcop hp3 hp4 h34 _ _) (hcop hp3 hp5 h35 _ _)
  have c4 : Nat.Coprime (p4 ^ (2 * m.factorization p4)) (p5 ^ (2 * m.factorization p5)) :=
    hcop hp4 hp5 h45 _ _
  refine ⟨hmsq, ?_⟩; rw [hmsq]; simp only [mul_assoc]
  rw [isMultiplicative_sigma.map_mul_of_coprime (by simpa [mul_assoc] using c1),
    isMultiplicative_sigma.map_mul_of_coprime (by simpa [mul_assoc] using c2),
    isMultiplicative_sigma.map_mul_of_coprime (by simpa [mul_assoc] using c3),
    isMultiplicative_sigma.map_mul_of_coprime c4]

private lemma omega5_decompose {m : ℕ} (hcard : m.primeFactors.card = 5) :
    ∃ p1 p2 p3 p4 p5 : ℕ,
      p1 < p2 ∧ p2 < p3 ∧ p3 < p4 ∧ p4 < p5 ∧
      p1.Prime ∧ p2.Prime ∧ p3.Prime ∧ p4.Prime ∧ p5.Prime ∧
      p1 ∣ m ∧ p2 ∣ m ∧ p3 ∣ m ∧ p4 ∣ m ∧ p5 ∣ m ∧
      m.primeFactors = ({p1, p2, p3, p4, p5} : Finset ℕ) := by
  set L := m.primeFactors.sort (· ≤ ·)
  have hlen : L.length = 5 := by rw [Finset.length_sort, hcard]
  have hnd0 : L.Nodup := m.primeFactors.sort_nodup (· ≤ ·)
  have hsorted : L.Pairwise (· ≤ ·) := m.primeFactors.pairwise_sort (· ≤ ·)
  rcases hL : L with _ | ⟨p1, _ | ⟨p2, _ | ⟨p3, _ | ⟨p4, _ | ⟨p5, t⟩⟩⟩⟩⟩
  · simp [hL] at hlen
  · simp [hL] at hlen
  · simp [hL] at hlen
  · simp [hL] at hlen
  · simp [hL] at hlen
  · have ht : t = [] := by
      rw [hL] at hlen; simp only [List.length_cons] at hlen
      exact List.length_eq_zero_iff.mp (by omega)
    subst ht; rw [hL] at hnd0 hsorted
    have h12 : p1 < p2 := lt_of_le_of_ne ((List.pairwise_cons.mp hsorted).1 p2 (by simp))
      (fun h => (List.nodup_cons.mp hnd0).1 (by simp [h]))
    have h23 : p2 < p3 := lt_of_le_of_ne
      ((List.pairwise_cons.mp (List.pairwise_cons.mp hsorted).2).1 p3 (by simp))
      (fun h => (List.nodup_cons.mp (List.nodup_cons.mp hnd0).2).1 (by simp [h]))
    have h34 : p3 < p4 := lt_of_le_of_ne
      ((List.pairwise_cons.mp (List.pairwise_cons.mp (List.pairwise_cons.mp hsorted).2).2).1 p4 (by simp))
      (fun h => (List.nodup_cons.mp (List.nodup_cons.mp (List.nodup_cons.mp hnd0).2).2).1 (by simp [h]))
    have h45 : p4 < p5 := lt_of_le_of_ne
      ((List.pairwise_cons.mp (List.pairwise_cons.mp (List.pairwise_cons.mp (List.pairwise_cons.mp hsorted).2).2).2).1 p5 (by simp))
      (fun h => (List.nodup_cons.mp (List.nodup_cons.mp (List.nodup_cons.mp (List.nodup_cons.mp hnd0).2).2).2).1 (by simp [h]))
    have hmem : ∀ q, q ∈ ({p1, p2, p3, p4, p5} : Finset ℕ) ↔ q ∈ m.primeFactors := by
      intro q
      have hs : q ∈ m.primeFactors ↔ q ∈ [p1, p2, p3, p4, p5] := by
        rw [← hL, Finset.mem_sort (r := (· ≤ ·))]
      rw [hs]; simp [Finset.mem_insert, eq_comm]
    have hpf_eq : m.primeFactors = ({p1, p2, p3, p4, p5} : Finset ℕ) := Finset.ext fun q => (hmem q).symm
    have hpr : ∀ q ∈ ({p1, p2, p3, p4, p5} : Finset ℕ), q.Prime ∧ q ∣ m := fun q hq =>
      ⟨Nat.prime_of_mem_primeFactors ((hmem q).mp hq), Nat.dvd_of_mem_primeFactors ((hmem q).mp hq)⟩
    have h1 := hpr p1 (by simp); have h2 := hpr p2 (by simp)
    have h3 := hpr p3 (by simp); have h4 := hpr p4 (by simp); have h5 := hpr p5 (by simp)
    exact ⟨p1, p2, p3, p4, p5, h12, h23, h34, h45,
      h1.1, h2.1, h3.1, h4.1, h5.1, h1.2, h2.2, h3.2, h4.2, h5.2, hpf_eq⟩

private structure Ctx (m p1 p2 p3 p4 p5 e1 e2 e3 e4 e5 : ℕ) : Prop where
  hm0 : m ≠ 0
  hp1 : p1.Prime
  hp2 : p2.Prime
  hp3 : p3.Prime
  hp4 : p4.Prime
  hp5 : p5.Prime
  hp2o : p2 % 2 = 1
  hp3o : p3 % 2 = 1
  hp4o : p4 % 2 = 1
  hp5o : p5 % 2 = 1
  hp2_48 : 48 ≤ p2
  h23 : p2 < p3
  h34 : p3 < p4
  h45 : p4 < p5
  he1 : 1 ≤ e1
  he2 : 1 ≤ e2
  he3 : 1 ≤ e3
  he4 : 1 ≤ e4
  he5 : 1 ≤ e5
  hm2 : m ^ 2 = (((p1 ^ (2 * e1) * p2 ^ (2 * e2)) * p3 ^ (2 * e3)) * p4 ^ (2 * e4)) * p5 ^ (2 * e5)
  hsig : sigma 1 (m ^ 2) =
    (((sigma 1 (p1 ^ (2 * e1)) * sigma 1 (p2 ^ (2 * e2))) * sigma 1 (p3 ^ (2 * e3))) *
      sigma 1 (p4 ^ (2 * e4))) * sigma 1 (p5 ^ (2 * e5))
  heq : 26 * sigma 1 (m ^ 2) = 27 * m ^ 2 - 1
  hforb : ∀ r ∈ forbPrimes, ¬ r ∣ sigma 1 (m ^ 2)

private lemma Ctx.dvd1 {m p1 p2 p3 p4 p5 e1 e2 e3 e4 e5 : ℕ}
    (c : Ctx m p1 p2 p3 p4 p5 e1 e2 e3 e4 e5) : sigma 1 (p1 ^ (2 * e1)) ∣ sigma 1 (m ^ 2) := by
  rw [c.hsig]
  exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_right _ _) _) _) _

private lemma Ctx.dvd2 {m p1 p2 p3 p4 p5 e1 e2 e3 e4 e5 : ℕ}
    (c : Ctx m p1 p2 p3 p4 p5 e1 e2 e3 e4 e5) : sigma 1 (p2 ^ (2 * e2)) ∣ sigma 1 (m ^ 2) := by
  rw [c.hsig]
  exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_left _ _) _) _) _

private lemma close_p2_ge {m p1 p2 p3 p4 p5 e1 e2 e3 e4 e5 U1 V1 N1 D1 a2 : ℕ}
    (c : Ctx m p1 p2 p3 p4 p5 e1 e2 e3 e4 e5) (hU1 : 0 < U1) (hD1 : 0 < D1)
    (hV1 : V1 ≤ p1 ^ (2 * e1)) (hub1 : sigma 1 (p1 ^ (2 * e1)) * V1 ≤ p1 ^ (2 * e1) * U1)
    (hlb1 : N1 * p1 ^ (2 * e1) ≤ D1 * sigma 1 (p1 ^ (2 * e1))) (hb2 : bumpE p2 5 1 = a2)
    (hc : p3All (U1 * p2) (V1 * (p2 - 1)) (N1 * geomS p2 a2) (D1 * geomK p2 a2) (p2 + 2) = true) :
    False := by
  have ha2 : a2 ≤ e2 := hb2 ▸ bumpE_le c.hp2 c.dvd2 c.hforb 5 1 c.he2
  have hA2 := Nat.mul_pos (pow_pos c.hp1.pos (2 * e1)) (pow_pos c.hp2.pos (2 * e2))
  exact false_of_p3All c.hm0 c.hp3 c.hp4 c.hp5 c.hp3o c.hp4o c.hp5o c.h34 c.h45 c.he3 c.he4 c.he5
    hA2 (Nat.mul_pos hU1 c.hp2.pos) (Nat.mul_pos hD1 (geomK_pos c.hp2 a2))
    (Nat.mul_le_mul hV1 (sub_one_le_pow c.hp2 (by have := c.he2; omega)))
    (mul_ub hub1 (sigma_prime_pow_mul_sub_le p2 (2 * e2) c.hp2))
    (mul_lb hlb1 (geom_lb c.hp2 ha2)) c.hm2 c.hsig c.heq c.hforb
    (by have := c.hp2_48; omega) (by have := c.hp2o; omega)
    (by have := c.h23; have := c.hp2o; have := c.hp3o; omega) hc

private lemma close_p2_s1 {m p1 p2 p3 p4 p5 e1 e2 e3 e4 e5 U1 V1 N1 D1 a2 b2 : ℕ}
    (c : Ctx m p1 p2 p3 p4 p5 e1 e2 e3 e4 e5) (hU1 : 0 < U1) (hD1 : 0 < D1)
    (hV1 : V1 ≤ p1 ^ (2 * e1)) (hub1 : sigma 1 (p1 ^ (2 * e1)) * V1 ≤ p1 ^ (2 * e1) * U1)
    (hlb1 : N1 * p1 ^ (2 * e1) ≤ D1 * sigma 1 (p1 ^ (2 * e1)))
    (hb2a : bumpE p2 5 1 = a2) (hb2b : bumpE p2 5 (a2 + 1) = b2)
    (hc1 : p3All (U1 * geomS p2 a2) (V1 * geomK p2 a2) (N1 * geomS p2 a2) (D1 * geomK p2 a2) (p2 + 2) = true)
    (hc2 : p3All (U1 * p2) (V1 * (p2 - 1)) (N1 * geomS p2 b2) (D1 * geomK p2 b2) (p2 + 2) = true) :
    False := by
  have ha2 : a2 ≤ e2 := hb2a ▸ bumpE_le c.hp2 c.dvd2 c.hforb 5 1 c.he2
  have hA2 := Nat.mul_pos (pow_pos c.hp1.pos (2 * e1)) (pow_pos c.hp2.pos (2 * e2))
  by_cases heq2 : e2 = a2
  · exact false_of_p3All c.hm0 c.hp3 c.hp4 c.hp5 c.hp3o c.hp4o c.hp5o c.h34 c.h45 c.he3 c.he4 c.he5
      hA2 (Nat.mul_pos hU1 (geomS_pos p2 a2)) (Nat.mul_pos hD1 (geomK_pos c.hp2 a2))
      (Nat.mul_le_mul hV1 (geomK_le_pow c.hp2 ha2))
      (mul_ub hub1 (geom_ub c.hp2 heq2)) (mul_lb hlb1 (geom_lb c.hp2 ha2)) c.hm2 c.hsig c.heq c.hforb
      (by have := c.hp2_48; omega) (by have := c.hp2o; omega)
      (by have := c.h23; have := c.hp2o; have := c.hp3o; omega) hc1
  · have hb2 : b2 ≤ e2 := hb2b ▸ bumpE_le c.hp2 c.dvd2 c.hforb 5 (a2 + 1) (by omega)
    exact false_of_p3All c.hm0 c.hp3 c.hp4 c.hp5 c.hp3o c.hp4o c.hp5o c.h34 c.h45 c.he3 c.he4 c.he5
      hA2 (Nat.mul_pos hU1 c.hp2.pos) (Nat.mul_pos hD1 (geomK_pos c.hp2 b2))
      (Nat.mul_le_mul hV1 (sub_one_le_pow c.hp2 (by have := c.he2; omega)))
      (mul_ub hub1 (sigma_prime_pow_mul_sub_le p2 (2 * e2) c.hp2))
      (mul_lb hlb1 (geom_lb c.hp2 hb2)) c.hm2 c.hsig c.heq c.hforb
      (by have := c.hp2_48; omega) (by have := c.hp2o; omega)
      (by have := c.h23; have := c.hp2o; have := c.hp3o; omega) hc2

private lemma close_p2_s2 {m p1 p2 p3 p4 p5 e1 e2 e3 e4 e5 U1 V1 N1 D1 a2 b2 c2 : ℕ}
    (c : Ctx m p1 p2 p3 p4 p5 e1 e2 e3 e4 e5) (hU1 : 0 < U1) (hD1 : 0 < D1)
    (hV1 : V1 ≤ p1 ^ (2 * e1)) (hub1 : sigma 1 (p1 ^ (2 * e1)) * V1 ≤ p1 ^ (2 * e1) * U1)
    (hlb1 : N1 * p1 ^ (2 * e1) ≤ D1 * sigma 1 (p1 ^ (2 * e1)))
    (hb2a : bumpE p2 5 1 = a2) (hb2b : bumpE p2 5 (a2 + 1) = b2) (hb2c : bumpE p2 5 (b2 + 1) = c2)
    (hc1 : p3All (U1 * geomS p2 a2) (V1 * geomK p2 a2) (N1 * geomS p2 a2) (D1 * geomK p2 a2) (p2 + 2) = true)
    (hc2 : p3All (U1 * geomS p2 b2) (V1 * geomK p2 b2) (N1 * geomS p2 b2) (D1 * geomK p2 b2) (p2 + 2) = true)
    (hc3 : p3All (U1 * p2) (V1 * (p2 - 1)) (N1 * geomS p2 c2) (D1 * geomK p2 c2) (p2 + 2) = true) :
    False := by
  have ha2 : a2 ≤ e2 := hb2a ▸ bumpE_le c.hp2 c.dvd2 c.hforb 5 1 c.he2
  have hA2 := Nat.mul_pos (pow_pos c.hp1.pos (2 * e1)) (pow_pos c.hp2.pos (2 * e2))
  by_cases heq2a : e2 = a2
  · exact false_of_p3All c.hm0 c.hp3 c.hp4 c.hp5 c.hp3o c.hp4o c.hp5o c.h34 c.h45 c.he3 c.he4 c.he5
      hA2 (Nat.mul_pos hU1 (geomS_pos p2 a2)) (Nat.mul_pos hD1 (geomK_pos c.hp2 a2))
      (Nat.mul_le_mul hV1 (geomK_le_pow c.hp2 ha2))
      (mul_ub hub1 (geom_ub c.hp2 heq2a)) (mul_lb hlb1 (geom_lb c.hp2 ha2)) c.hm2 c.hsig c.heq c.hforb
      (by have := c.hp2_48; omega) (by have := c.hp2o; omega)
      (by have := c.h23; have := c.hp2o; have := c.hp3o; omega) hc1
  · have hb2 : b2 ≤ e2 := hb2b ▸ bumpE_le c.hp2 c.dvd2 c.hforb 5 (a2 + 1) (by omega)
    by_cases heq2b : e2 = b2
    · exact false_of_p3All c.hm0 c.hp3 c.hp4 c.hp5 c.hp3o c.hp4o c.hp5o c.h34 c.h45 c.he3 c.he4 c.he5
        hA2 (Nat.mul_pos hU1 (geomS_pos p2 b2)) (Nat.mul_pos hD1 (geomK_pos c.hp2 b2))
        (Nat.mul_le_mul hV1 (geomK_le_pow c.hp2 hb2))
        (mul_ub hub1 (geom_ub c.hp2 heq2b)) (mul_lb hlb1 (geom_lb c.hp2 hb2)) c.hm2 c.hsig c.heq c.hforb
        (by have := c.hp2_48; omega) (by have := c.hp2o; omega)
        (by have := c.h23; have := c.hp2o; have := c.hp3o; omega) hc2
    · have hc2le : c2 ≤ e2 := hb2c ▸ bumpE_le c.hp2 c.dvd2 c.hforb 5 (b2 + 1) (by omega)
      exact false_of_p3All c.hm0 c.hp3 c.hp4 c.hp5 c.hp3o c.hp4o c.hp5o c.h34 c.h45 c.he3 c.he4 c.he5
        hA2 (Nat.mul_pos hU1 c.hp2.pos) (Nat.mul_pos hD1 (geomK_pos c.hp2 c2))
        (Nat.mul_le_mul hV1 (sub_one_le_pow c.hp2 (by have := c.he2; omega)))
        (mul_ub hub1 (sigma_prime_pow_mul_sub_le p2 (2 * e2) c.hp2))
        (mul_lb hlb1 (geom_lb c.hp2 hc2le)) c.hm2 c.hsig c.heq c.hforb
        (by have := c.hp2_48; omega) (by have := c.hp2o; omega)
        (by have := c.h23; have := c.hp2o; have := c.hp3o; omega) hc3

private lemma with_e1_ge {m p1 p2 p3 p4 p5 e1 e2 e3 e4 e5 a1 : ℕ}
    (c : Ctx m p1 p2 p3 p4 p5 e1 e2 e3 e4 e5) (ha1 : a1 ≤ e1)
    (h : 0 < p1 → 0 < geomK p1 a1 → p1 - 1 ≤ p1 ^ (2 * e1) →
      sigma 1 (p1 ^ (2 * e1)) * (p1 - 1) ≤ p1 ^ (2 * e1) * p1 →
      geomS p1 a1 * p1 ^ (2 * e1) ≤ geomK p1 a1 * sigma 1 (p1 ^ (2 * e1)) → False) : False :=
  h c.hp1.pos (geomK_pos c.hp1 a1) (sub_one_le_pow c.hp1 (by have := c.he1; omega))
    (sigma_prime_pow_mul_sub_le p1 (2 * e1) c.hp1) (geom_lb c.hp1 ha1)

private lemma with_e1_eq {m p1 p2 p3 p4 p5 e1 e2 e3 e4 e5 a1 : ℕ}
    (c : Ctx m p1 p2 p3 p4 p5 e1 e2 e3 e4 e5) (ha1 : e1 = a1)
    (h : 0 < geomS p1 a1 → 0 < geomK p1 a1 → geomK p1 a1 ≤ p1 ^ (2 * e1) →
      sigma 1 (p1 ^ (2 * e1)) * geomK p1 a1 ≤ p1 ^ (2 * e1) * geomS p1 a1 →
      geomS p1 a1 * p1 ^ (2 * e1) ≤ geomK p1 a1 * sigma 1 (p1 ^ (2 * e1)) → False) : False :=
  h (geomS_pos p1 a1) (geomK_pos c.hp1 a1) (geomK_le_pow c.hp1 (by omega))
    (geom_ub c.hp1 ha1) (geom_lb c.hp1 (by omega))

private lemma h_73_eq2_79_eq2 : p3All (geomS 73 2 * geomS 79 2) (geomK 73 2 * geomK 79 2) (geomS 73 2 * geomS 79 2) (geomK 73 2 * geomK 79 2) 81 = true := by decide
private lemma h_73_eq2_79_ge3 : p3All (geomS 73 2 * 79) (geomK 73 2 * 78) (geomS 73 2 * geomS 79 3) (geomK 73 2 * geomK 79 3) 81 = true := by decide
private lemma h_73_ge3_79_eq2 : p3All (73 * geomS 79 2) (72 * geomK 79 2) (geomS 73 3 * geomS 79 2) (geomK 73 3 * geomK 79 2) 81 = true := by decide
private lemma h_73_ge3_79_ge3 : p3All (73 * 79) (72 * 78) (geomS 73 3 * geomS 79 3) (geomK 73 3 * geomK 79 3) 81 = true := by decide
private lemma h_73_eq2_83_eq2 : p3All (geomS 73 2 * geomS 83 2) (geomK 73 2 * geomK 83 2) (geomS 73 2 * geomS 83 2) (geomK 73 2 * geomK 83 2) 85 = true := by decide
private lemma h_73_eq2_83_ge5 : p3All (geomS 73 2 * 83) (geomK 73 2 * 82) (geomS 73 2 * geomS 83 5) (geomK 73 2 * geomK 83 5) 85 = true := by decide
private lemma h_73_ge3_83_eq2 : p3All (73 * geomS 83 2) (72 * geomK 83 2) (geomS 73 3 * geomS 83 2) (geomK 73 3 * geomK 83 2) 85 = true := by decide
private lemma h_73_ge3_83_ge5 : p3All (73 * 83) (72 * 82) (geomS 73 3 * geomS 83 5) (geomK 73 3 * geomK 83 5) 85 = true := by decide
private lemma h_73_eq2_89_eq1 : p3All (geomS 73 2 * geomS 89 1) (geomK 73 2 * geomK 89 1) (geomS 73 2 * geomS 89 1) (geomK 73 2 * geomK 89 1) 91 = true := by decide
private lemma h_73_eq2_89_eq2 : p3All (geomS 73 2 * geomS 89 2) (geomK 73 2 * geomK 89 2) (geomS 73 2 * geomS 89 2) (geomK 73 2 * geomK 89 2) 91 = true := by decide
private lemma h_73_eq2_89_ge3 : p3All (geomS 73 2 * 89) (geomK 73 2 * 88) (geomS 73 2 * geomS 89 3) (geomK 73 2 * geomK 89 3) 91 = true := by decide
private lemma h_73_ge3_89_eq1 : p3All (73 * geomS 89 1) (72 * geomK 89 1) (geomS 73 3 * geomS 89 1) (geomK 73 3 * geomK 89 1) 91 = true := by decide
private lemma h_73_ge3_89_eq2 : p3All (73 * geomS 89 2) (72 * geomK 89 2) (geomS 73 3 * geomS 89 2) (geomK 73 3 * geomK 89 2) 91 = true := by decide
private lemma h_73_ge3_89_ge3 : p3All (73 * 89) (72 * 88) (geomS 73 3 * geomS 89 3) (geomK 73 3 * geomK 89 3) 91 = true := by decide
private lemma h_73_eq2_97_ge5 : p3All (geomS 73 2 * 97) (geomK 73 2 * 96) (geomS 73 2 * geomS 97 5) (geomK 73 2 * geomK 97 5) 99 = true := by decide
private lemma h_73_ge3_97_ge5 : p3All (73 * 97) (72 * 96) (geomS 73 3 * geomS 97 5) (geomK 73 3 * geomK 97 5) 99 = true := by decide
private lemma h_73_ge2_101_eq1 : p3All (73 * geomS 101 1) (72 * geomK 101 1) (geomS 73 2 * geomS 101 1) (geomK 73 2 * geomK 101 1) 103 = true := by decide
private lemma h_73_ge2_101_ge3 : p3All (73 * 101) (72 * 100) (geomS 73 2 * geomS 101 3) (geomK 73 2 * geomK 101 3) 103 = true := by decide
private lemma h_73_ge2_103_ge2 : p3All (73 * 103) (72 * 102) (geomS 73 2 * geomS 103 2) (geomK 73 2 * geomK 103 2) 105 = true := by decide
private lemma h_73_ge2_107_ge2 : p3All (73 * 107) (72 * 106) (geomS 73 2 * geomS 107 2) (geomK 73 2 * geomK 107 2) 109 = true := by decide
private lemma h_73_eq2_109_ge3 : p3All (geomS 73 2 * 109) (geomK 73 2 * 108) (geomS 73 2 * geomS 109 3) (geomK 73 2 * geomK 109 3) 111 = true := by decide
private lemma h_73_ge3_109_ge3 : p3All (73 * 109) (72 * 108) (geomS 73 3 * geomS 109 3) (geomK 73 3 * geomK 109 3) 111 = true := by decide
private lemma h_73_ge2_113_eq1 : p3All (73 * geomS 113 1) (72 * geomK 113 1) (geomS 73 2 * geomS 113 1) (geomK 73 2 * geomK 113 1) 115 = true := by decide
private lemma h_73_ge2_113_ge2 : p3All (73 * 113) (72 * 112) (geomS 73 2 * geomS 113 2) (geomK 73 2 * geomK 113 2) 115 = true := by decide
private lemma h_73_ge2_127_ge2 : p3All (73 * 127) (72 * 126) (geomS 73 2 * geomS 127 2) (geomK 73 2 * geomK 127 2) 129 = true := by decide
private lemma h_73_ge2_131_eq1 : p3All (73 * geomS 131 1) (72 * geomK 131 1) (geomS 73 2 * geomS 131 1) (geomK 73 2 * geomK 131 1) 133 = true := by decide
private lemma h_73_ge2_131_ge3 : p3All (73 * 131) (72 * 130) (geomS 73 2 * geomS 131 3) (geomK 73 2 * geomK 131 3) 133 = true := by decide
private lemma h_73_ge2_137_ge2 : p3All (73 * 137) (72 * 136) (geomS 73 2 * geomS 137 2) (geomK 73 2 * geomK 137 2) 139 = true := by decide
private lemma h_73_ge2_139_ge5 : p3All (73 * 139) (72 * 138) (geomS 73 2 * geomS 139 5) (geomK 73 2 * geomK 139 5) 141 = true := by decide
private lemma h_73_ge2_149_ge2 : p3All (73 * 149) (72 * 148) (geomS 73 2 * geomS 149 2) (geomK 73 2 * geomK 149 2) 151 = true := by decide
private lemma h_73_ge2_151_ge3 : p3All (73 * 151) (72 * 150) (geomS 73 2 * geomS 151 3) (geomK 73 2 * geomK 151 3) 153 = true := by decide
private lemma h_73_ge2_157_ge3 : p3All (73 * 157) (72 * 156) (geomS 73 2 * geomS 157 3) (geomK 73 2 * geomK 157 3) 159 = true := by decide
private lemma h_73_ge2_163_ge3 : p3All (73 * 163) (72 * 162) (geomS 73 2 * geomS 163 3) (geomK 73 2 * geomK 163 3) 165 = true := by decide
private lemma h_79_eq2_83_ge2 : p3All (geomS 79 2 * 83) (geomK 79 2 * 82) (geomS 79 2 * geomS 83 2) (geomK 79 2 * geomK 83 2) 85 = true := by decide
private lemma h_79_ge3_83_eq2 : p3All (79 * geomS 83 2) (78 * geomK 83 2) (geomS 79 3 * geomS 83 2) (geomK 79 3 * geomK 83 2) 85 = true := by decide
private lemma h_79_ge3_83_ge5 : p3All (79 * 83) (78 * 82) (geomS 79 3 * geomS 83 5) (geomK 79 3 * geomK 83 5) 85 = true := by decide
private lemma h_79_eq2_89_eq1 : p3All (geomS 79 2 * geomS 89 1) (geomK 79 2 * geomK 89 1) (geomS 79 2 * geomS 89 1) (geomK 79 2 * geomK 89 1) 91 = true := by decide
private lemma h_79_eq2_89_ge2 : p3All (geomS 79 2 * 89) (geomK 79 2 * 88) (geomS 79 2 * geomS 89 2) (geomK 79 2 * geomK 89 2) 91 = true := by decide
private lemma h_79_ge3_89_eq1 : p3All (79 * geomS 89 1) (78 * geomK 89 1) (geomS 79 3 * geomS 89 1) (geomK 79 3 * geomK 89 1) 91 = true := by decide
private lemma h_79_ge3_89_ge2 : p3All (79 * 89) (78 * 88) (geomS 79 3 * geomS 89 2) (geomK 79 3 * geomK 89 2) 91 = true := by decide
private lemma h_79_ge2_97_ge5 : p3All (79 * 97) (78 * 96) (geomS 79 2 * geomS 97 5) (geomK 79 2 * geomK 97 5) 99 = true := by decide
private lemma h_79_eq2_101_eq1 : p3All (geomS 79 2 * geomS 101 1) (geomK 79 2 * geomK 101 1) (geomS 79 2 * geomS 101 1) (geomK 79 2 * geomK 101 1) 103 = true := by decide
private lemma h_79_eq2_101_ge3 : p3All (geomS 79 2 * 101) (geomK 79 2 * 100) (geomS 79 2 * geomS 101 3) (geomK 79 2 * geomK 101 3) 103 = true := by decide
private lemma h_79_ge3_101_eq1 : p3All (79 * geomS 101 1) (78 * geomK 101 1) (geomS 79 3 * geomS 101 1) (geomK 79 3 * geomK 101 1) 103 = true := by decide
private lemma h_79_ge3_101_ge3 : p3All (79 * 101) (78 * 100) (geomS 79 3 * geomS 101 3) (geomK 79 3 * geomK 101 3) 103 = true := by decide
private lemma h_79_ge2_103_ge2 : p3All (79 * 103) (78 * 102) (geomS 79 2 * geomS 103 2) (geomK 79 2 * geomK 103 2) 105 = true := by decide
private lemma h_79_eq2_107_eq2 : p3All (geomS 79 2 * geomS 107 2) (geomK 79 2 * geomK 107 2) (geomS 79 2 * geomS 107 2) (geomK 79 2 * geomK 107 2) 109 = true := by decide
private lemma h_79_eq2_107_ge6 : p3All (geomS 79 2 * 107) (geomK 79 2 * 106) (geomS 79 2 * geomS 107 6) (geomK 79 2 * geomK 107 6) 109 = true := by decide
private lemma h_79_ge3_107_ge2 : p3All (79 * 107) (78 * 106) (geomS 79 3 * geomS 107 2) (geomK 79 3 * geomK 107 2) 109 = true := by decide
private lemma h_79_ge2_109_ge3 : p3All (79 * 109) (78 * 108) (geomS 79 2 * geomS 109 3) (geomK 79 2 * geomK 109 3) 111 = true := by decide
private lemma h_79_ge2_113_ge1 : p3All (79 * 113) (78 * 112) (geomS 79 2 * geomS 113 1) (geomK 79 2 * geomK 113 1) 115 = true := by decide
private lemma h_79_ge2_127_ge2 : p3All (79 * 127) (78 * 126) (geomS 79 2 * geomS 127 2) (geomK 79 2 * geomK 127 2) 129 = true := by decide
private lemma h_79_ge2_131_ge1 : p3All (79 * 131) (78 * 130) (geomS 79 2 * geomS 131 1) (geomK 79 2 * geomK 131 1) 133 = true := by decide
private lemma h_79_ge2_137_ge2 : p3All (79 * 137) (78 * 136) (geomS 79 2 * geomS 137 2) (geomK 79 2 * geomK 137 2) 139 = true := by decide
private lemma h_79_ge2_139_ge5 : p3All (79 * 139) (78 * 138) (geomS 79 2 * geomS 139 5) (geomK 79 2 * geomK 139 5) 141 = true := by decide
private lemma h_79_ge2_149_ge2 : p3All (79 * 149) (78 * 148) (geomS 79 2 * geomS 149 2) (geomK 79 2 * geomK 149 2) 151 = true := by decide
private lemma h_79_ge2_151_ge3 : p3All (79 * 151) (78 * 150) (geomS 79 2 * geomS 151 3) (geomK 79 2 * geomK 151 3) 153 = true := by decide
private lemma h_79_ge2_157_ge3 : p3All (79 * 157) (78 * 156) (geomS 79 2 * geomS 157 3) (geomK 79 2 * geomK 157 3) 159 = true := by decide
private lemma h_83_ge2_89_eq1 : p3All (83 * geomS 89 1) (82 * geomK 89 1) (geomS 83 2 * geomS 89 1) (geomK 83 2 * geomK 89 1) 91 = true := by decide
private lemma h_83_ge2_89_ge2 : p3All (83 * 89) (82 * 88) (geomS 83 2 * geomS 89 2) (geomK 83 2 * geomK 89 2) 91 = true := by decide
private lemma h_83_eq2_97_ge5 : p3All (geomS 83 2 * 97) (geomK 83 2 * 96) (geomS 83 2 * geomS 97 5) (geomK 83 2 * geomK 97 5) 99 = true := by decide
private lemma h_83_ge5_97_ge5 : p3All (83 * 97) (82 * 96) (geomS 83 5 * geomS 97 5) (geomK 83 5 * geomK 97 5) 99 = true := by decide
private lemma h_83_eq2_101_eq1 : p3All (geomS 83 2 * geomS 101 1) (geomK 83 2 * geomK 101 1) (geomS 83 2 * geomS 101 1) (geomK 83 2 * geomK 101 1) 103 = true := by decide
private lemma h_83_eq2_101_ge3 : p3All (geomS 83 2 * 101) (geomK 83 2 * 100) (geomS 83 2 * geomS 101 3) (geomK 83 2 * geomK 101 3) 103 = true := by decide
private lemma h_83_ge5_101_eq1 : p3All (83 * geomS 101 1) (82 * geomK 101 1) (geomS 83 5 * geomS 101 1) (geomK 83 5 * geomK 101 1) 103 = true := by decide
private lemma h_83_ge5_101_ge3 : p3All (83 * 101) (82 * 100) (geomS 83 5 * geomS 101 3) (geomK 83 5 * geomK 101 3) 103 = true := by decide
private lemma h_83_eq2_103_eq2 : p3All (geomS 83 2 * geomS 103 2) (geomK 83 2 * geomK 103 2) (geomS 83 2 * geomS 103 2) (geomK 83 2 * geomK 103 2) 105 = true := by decide
private lemma h_83_eq2_103_ge5 : p3All (geomS 83 2 * 103) (geomK 83 2 * 102) (geomS 83 2 * geomS 103 5) (geomK 83 2 * geomK 103 5) 105 = true := by decide
private lemma h_83_ge5_103_eq2 : p3All (83 * geomS 103 2) (82 * geomK 103 2) (geomS 83 5 * geomS 103 2) (geomK 83 5 * geomK 103 2) 105 = true := by decide
private lemma h_83_ge5_103_ge5 : p3All (83 * 103) (82 * 102) (geomS 83 5 * geomS 103 5) (geomK 83 5 * geomK 103 5) 105 = true := by decide
private lemma h_83_eq2_107_ge2 : p3All (geomS 83 2 * 107) (geomK 83 2 * 106) (geomS 83 2 * geomS 107 2) (geomK 83 2 * geomK 107 2) 109 = true := by decide
private lemma h_83_ge5_107_ge2 : p3All (83 * 107) (82 * 106) (geomS 83 5 * geomS 107 2) (geomK 83 5 * geomK 107 2) 109 = true := by decide
private lemma h_83_ge2_109_ge3 : p3All (83 * 109) (82 * 108) (geomS 83 2 * geomS 109 3) (geomK 83 2 * geomK 109 3) 111 = true := by decide
private lemma h_83_ge2_113_ge1 : p3All (83 * 113) (82 * 112) (geomS 83 2 * geomS 113 1) (geomK 83 2 * geomK 113 1) 115 = true := by decide
private lemma h_83_ge2_127_ge2 : p3All (83 * 127) (82 * 126) (geomS 83 2 * geomS 127 2) (geomK 83 2 * geomK 127 2) 129 = true := by decide
private lemma h_83_ge2_131_ge1 : p3All (83 * 131) (82 * 130) (geomS 83 2 * geomS 131 1) (geomK 83 2 * geomK 131 1) 133 = true := by decide
private lemma h_83_ge2_137_ge2 : p3All (83 * 137) (82 * 136) (geomS 83 2 * geomS 137 2) (geomK 83 2 * geomK 137 2) 139 = true := by decide
private lemma h_83_ge2_139_ge5 : p3All (83 * 139) (82 * 138) (geomS 83 2 * geomS 139 5) (geomK 83 2 * geomK 139 5) 141 = true := by decide
private lemma h_83_ge2_149_ge2 : p3All (83 * 149) (82 * 148) (geomS 83 2 * geomS 149 2) (geomK 83 2 * geomK 149 2) 151 = true := by decide
private lemma h_83_ge2_151_ge3 : p3All (83 * 151) (82 * 150) (geomS 83 2 * geomS 151 3) (geomK 83 2 * geomK 151 3) 153 = true := by decide
private lemma h_89_eq1_97_ge5 : p3All (geomS 89 1 * 97) (geomK 89 1 * 96) (geomS 89 1 * geomS 97 5) (geomK 89 1 * geomK 97 5) 99 = true := by decide
private lemma h_89_ge2_97_ge5 : p3All (89 * 97) (88 * 96) (geomS 89 2 * geomS 97 5) (geomK 89 2 * geomK 97 5) 99 = true := by decide
private lemma h_89_eq1_101_eq1 : p3All (geomS 89 1 * geomS 101 1) (geomK 89 1 * geomK 101 1) (geomS 89 1 * geomS 101 1) (geomK 89 1 * geomK 101 1) 103 = true := by decide
private lemma h_89_eq1_101_ge3 : p3All (geomS 89 1 * 101) (geomK 89 1 * 100) (geomS 89 1 * geomS 101 3) (geomK 89 1 * geomK 101 3) 103 = true := by decide
private lemma h_89_eq2_101_eq1 : p3All (geomS 89 2 * geomS 101 1) (geomK 89 2 * geomK 101 1) (geomS 89 2 * geomS 101 1) (geomK 89 2 * geomK 101 1) 103 = true := by decide
private lemma h_89_eq2_101_ge3 : p3All (geomS 89 2 * 101) (geomK 89 2 * 100) (geomS 89 2 * geomS 101 3) (geomK 89 2 * geomK 101 3) 103 = true := by decide
private lemma h_89_eq3_101_eq1 : p3All (geomS 89 3 * geomS 101 1) (geomK 89 3 * geomK 101 1) (geomS 89 3 * geomS 101 1) (geomK 89 3 * geomK 101 1) 103 = true := by decide
private lemma h_89_eq3_101_ge3 : p3All (geomS 89 3 * 101) (geomK 89 3 * 100) (geomS 89 3 * geomS 101 3) (geomK 89 3 * geomK 101 3) 103 = true := by decide
private lemma h_89_ge4_101_eq1 : p3All (89 * geomS 101 1) (88 * geomK 101 1) (geomS 89 4 * geomS 101 1) (geomK 89 4 * geomK 101 1) 103 = true := by decide
private lemma h_89_ge4_101_ge3 : p3All (89 * 101) (88 * 100) (geomS 89 4 * geomS 101 3) (geomK 89 4 * geomK 101 3) 103 = true := by decide
private lemma h_89_eq1_103_ge2 : p3All (geomS 89 1 * 103) (geomK 89 1 * 102) (geomS 89 1 * geomS 103 2) (geomK 89 1 * geomK 103 2) 105 = true := by decide
private lemma h_89_ge2_103_ge2 : p3All (89 * 103) (88 * 102) (geomS 89 2 * geomS 103 2) (geomK 89 2 * geomK 103 2) 105 = true := by decide
private lemma h_89_eq1_107_ge2 : p3All (geomS 89 1 * 107) (geomK 89 1 * 106) (geomS 89 1 * geomS 107 2) (geomK 89 1 * geomK 107 2) 109 = true := by decide
private lemma h_89_ge2_107_ge2 : p3All (89 * 107) (88 * 106) (geomS 89 2 * geomS 107 2) (geomK 89 2 * geomK 107 2) 109 = true := by decide
private lemma h_89_eq1_109_ge3 : p3All (geomS 89 1 * 109) (geomK 89 1 * 108) (geomS 89 1 * geomS 109 3) (geomK 89 1 * geomK 109 3) 111 = true := by decide
private lemma h_89_ge2_109_ge3 : p3All (89 * 109) (88 * 108) (geomS 89 2 * geomS 109 3) (geomK 89 2 * geomK 109 3) 111 = true := by decide
private lemma h_89_eq1_113_ge1 : p3All (geomS 89 1 * 113) (geomK 89 1 * 112) (geomS 89 1 * geomS 113 1) (geomK 89 1 * geomK 113 1) 115 = true := by decide
private lemma h_89_ge2_113_ge1 : p3All (89 * 113) (88 * 112) (geomS 89 2 * geomS 113 1) (geomK 89 2 * geomK 113 1) 115 = true := by decide
private lemma h_89_eq1_127_ge2 : p3All (geomS 89 1 * 127) (geomK 89 1 * 126) (geomS 89 1 * geomS 127 2) (geomK 89 1 * geomK 127 2) 129 = true := by decide
private lemma h_89_ge2_127_ge2 : p3All (89 * 127) (88 * 126) (geomS 89 2 * geomS 127 2) (geomK 89 2 * geomK 127 2) 129 = true := by decide
private lemma h_89_ge1_131_ge1 : p3All (89 * 131) (88 * 130) (geomS 89 1 * geomS 131 1) (geomK 89 1 * geomK 131 1) 133 = true := by decide
private lemma h_89_ge1_137_ge2 : p3All (89 * 137) (88 * 136) (geomS 89 1 * geomS 137 2) (geomK 89 1 * geomK 137 2) 139 = true := by decide
private lemma h_89_ge1_139_ge5 : p3All (89 * 139) (88 * 138) (geomS 89 1 * geomS 139 5) (geomK 89 1 * geomK 139 5) 141 = true := by decide

private lemma h_p1_list : allOddPrimeIn [73, 79, 83, 89] 9 73 = true := by decide
private lemma h_p2_list_73 : allOddPrimeIn [79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163] 45 75 = true := by decide
private lemma h_p2_list_79 : allOddPrimeIn [83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157] 39 81 = true := by decide
private lemma h_p2_list_83 : allOddPrimeIn [89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151] 35 85 = true := by decide
private lemma h_p2_list_89 : allOddPrimeIn [97, 101, 103, 107, 109, 113, 127, 131, 137, 139] 29 91 = true := by decide

private lemma elim_p1_73 {m p2 p3 p4 p5 e1 e2 e3 e4 e5 : ℕ}
    (c : Ctx m 73 p2 p3 p4 p5 e1 e2 e3 e4 e5) (h12 : 73 < p2) : False := by
  have hp2_lt : p2 < 165 := p2_lt_of_ub c.hm0 c.hp1 c.hp2 c.hp3 c.hp4 c.hp5
    c.hp2o c.hp3o c.hp4o c.hp5o c.h23 c.h34 c.h45 c.he1 c.he2 c.he3 c.he4 c.he5
    c.hm2 c.hsig c.heq (by decide) (by norm_num)
  have hp2_mem : p2 ∈ ([79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163] : List ℕ) :=
    mem_of_allOddPrimeIn c.hp2 c.hp2o 45 75 (by decide) (by decide) (by have := c.hp2o; omega) (by omega) h_p2_list_73
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp2_mem
  rcases hp2_mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · have he0 : 2 ≤ e1 := bumpE_le c.hp1 c.dvd1 c.hforb 5 1 c.he1
    by_cases hq0 : e1 = 2
    · exact with_e1_eq c hq0 fun hU1 hD1 hV1 hub1 hlb1 => close_p2_s1 c hU1 hD1 hV1 hub1 hlb1 rfl rfl h_73_eq2_79_eq2 h_73_eq2_79_ge3
    · have he1 : 3 ≤ e1 := bumpE_le c.hp1 c.dvd1 c.hforb 5 3 (by omega)
      exact with_e1_ge c (a1 := 3) he1 fun hU1 hD1 hV1 hub1 hlb1 => close_p2_s1 c hU1 hD1 hV1 hub1 hlb1 rfl rfl h_73_ge3_79_eq2 h_73_ge3_79_ge3
  · have he0 : 2 ≤ e1 := bumpE_le c.hp1 c.dvd1 c.hforb 5 1 c.he1
    by_cases hq0 : e1 = 2
    · exact with_e1_eq c hq0 fun hU1 hD1 hV1 hub1 hlb1 => close_p2_s1 c hU1 hD1 hV1 hub1 hlb1 rfl rfl h_73_eq2_83_eq2 h_73_eq2_83_ge5
    · have he1 : 3 ≤ e1 := bumpE_le c.hp1 c.dvd1 c.hforb 5 3 (by omega)
      exact with_e1_ge c (a1 := 3) he1 fun hU1 hD1 hV1 hub1 hlb1 => close_p2_s1 c hU1 hD1 hV1 hub1 hlb1 rfl rfl h_73_ge3_83_eq2 h_73_ge3_83_ge5
  · have he0 : 2 ≤ e1 := bumpE_le c.hp1 c.dvd1 c.hforb 5 1 c.he1
    by_cases hq0 : e1 = 2
    · exact with_e1_eq c hq0 fun hU1 hD1 hV1 hub1 hlb1 => close_p2_s2 c hU1 hD1 hV1 hub1 hlb1 rfl rfl rfl h_73_eq2_89_eq1 h_73_eq2_89_eq2 h_73_eq2_89_ge3
    · have he1 : 3 ≤ e1 := bumpE_le c.hp1 c.dvd1 c.hforb 5 3 (by omega)
      exact with_e1_ge c (a1 := 3) he1 fun hU1 hD1 hV1 hub1 hlb1 => close_p2_s2 c hU1 hD1 hV1 hub1 hlb1 rfl rfl rfl h_73_ge3_89_eq1 h_73_ge3_89_eq2 h_73_ge3_89_ge3
  · have he0 : 2 ≤ e1 := bumpE_le c.hp1 c.dvd1 c.hforb 5 1 c.he1
    by_cases hq0 : e1 = 2
    · exact with_e1_eq c hq0 fun hU1 hD1 hV1 hub1 hlb1 => close_p2_ge c hU1 hD1 hV1 hub1 hlb1 rfl h_73_eq2_97_ge5
    · have he1 : 3 ≤ e1 := bumpE_le c.hp1 c.dvd1 c.hforb 5 3 (by omega)
      exact with_e1_ge c (a1 := 3) he1 fun hU1 hD1 hV1 hub1 hlb1 => close_p2_ge c hU1 hD1 hV1 hub1 hlb1 rfl h_73_ge3_97_ge5
  · exact with_e1_ge c (a1 := 2) (bumpE_le c.hp1 c.dvd1 c.hforb 5 1 c.he1) fun hU1 hD1 hV1 hub1 hlb1 => close_p2_s1 c hU1 hD1 hV1 hub1 hlb1 rfl rfl h_73_ge2_101_eq1 h_73_ge2_101_ge3
  · exact with_e1_ge c (a1 := 2) (bumpE_le c.hp1 c.dvd1 c.hforb 5 1 c.he1) fun hU1 hD1 hV1 hub1 hlb1 => close_p2_ge c hU1 hD1 hV1 hub1 hlb1 rfl h_73_ge2_103_ge2
  · exact with_e1_ge c (a1 := 2) (bumpE_le c.hp1 c.dvd1 c.hforb 5 1 c.he1) fun hU1 hD1 hV1 hub1 hlb1 => close_p2_ge c hU1 hD1 hV1 hub1 hlb1 rfl h_73_ge2_107_ge2
  · have he0 : 2 ≤ e1 := bumpE_le c.hp1 c.dvd1 c.hforb 5 1 c.he1
    by_cases hq0 : e1 = 2
    · exact with_e1_eq c hq0 fun hU1 hD1 hV1 hub1 hlb1 => close_p2_ge c hU1 hD1 hV1 hub1 hlb1 rfl h_73_eq2_109_ge3
    · have he1 : 3 ≤ e1 := bumpE_le c.hp1 c.dvd1 c.hforb 5 3 (by omega)
      exact with_e1_ge c (a1 := 3) he1 fun hU1 hD1 hV1 hub1 hlb1 => close_p2_ge c hU1 hD1 hV1 hub1 hlb1 rfl h_73_ge3_109_ge3
  · exact with_e1_ge c (a1 := 2) (bumpE_le c.hp1 c.dvd1 c.hforb 5 1 c.he1) fun hU1 hD1 hV1 hub1 hlb1 => close_p2_s1 c hU1 hD1 hV1 hub1 hlb1 rfl rfl h_73_ge2_113_eq1 h_73_ge2_113_ge2
  · exact with_e1_ge c (a1 := 2) (bumpE_le c.hp1 c.dvd1 c.hforb 5 1 c.he1) fun hU1 hD1 hV1 hub1 hlb1 => close_p2_ge c hU1 hD1 hV1 hub1 hlb1 rfl h_73_ge2_127_ge2
  · exact with_e1_ge c (a1 := 2) (bumpE_le c.hp1 c.dvd1 c.hforb 5 1 c.he1) fun hU1 hD1 hV1 hub1 hlb1 => close_p2_s1 c hU1 hD1 hV1 hub1 hlb1 rfl rfl h_73_ge2_131_eq1 h_73_ge2_131_ge3
  · exact with_e1_ge c (a1 := 2) (bumpE_le c.hp1 c.dvd1 c.hforb 5 1 c.he1) fun hU1 hD1 hV1 hub1 hlb1 => close_p2_ge c hU1 hD1 hV1 hub1 hlb1 rfl h_73_ge2_137_ge2
  · exact with_e1_ge c (a1 := 2) (bumpE_le c.hp1 c.dvd1 c.hforb 5 1 c.he1) fun hU1 hD1 hV1 hub1 hlb1 => close_p2_ge c hU1 hD1 hV1 hub1 hlb1 rfl h_73_ge2_139_ge5
  · exact with_e1_ge c (a1 := 2) (bumpE_le c.hp1 c.dvd1 c.hforb 5 1 c.he1) fun hU1 hD1 hV1 hub1 hlb1 => close_p2_ge c hU1 hD1 hV1 hub1 hlb1 rfl h_73_ge2_149_ge2
  · exact with_e1_ge c (a1 := 2) (bumpE_le c.hp1 c.dvd1 c.hforb 5 1 c.he1) fun hU1 hD1 hV1 hub1 hlb1 => close_p2_ge c hU1 hD1 hV1 hub1 hlb1 rfl h_73_ge2_151_ge3
  · exact with_e1_ge c (a1 := 2) (bumpE_le c.hp1 c.dvd1 c.hforb 5 1 c.he1) fun hU1 hD1 hV1 hub1 hlb1 => close_p2_ge c hU1 hD1 hV1 hub1 hlb1 rfl h_73_ge2_157_ge3
  · exact with_e1_ge c (a1 := 2) (bumpE_le c.hp1 c.dvd1 c.hforb 5 1 c.he1) fun hU1 hD1 hV1 hub1 hlb1 => close_p2_ge c hU1 hD1 hV1 hub1 hlb1 rfl h_73_ge2_163_ge3

private lemma elim_p1_79 {m p2 p3 p4 p5 e1 e2 e3 e4 e5 : ℕ}
    (c : Ctx m 79 p2 p3 p4 p5 e1 e2 e3 e4 e5) (h12 : 79 < p2) : False := by
  have hp2_lt : p2 < 159 := p2_lt_of_ub c.hm0 c.hp1 c.hp2 c.hp3 c.hp4 c.hp5
    c.hp2o c.hp3o c.hp4o c.hp5o c.h23 c.h34 c.h45 c.he1 c.he2 c.he3 c.he4 c.he5
    c.hm2 c.hsig c.heq (by decide) (by norm_num)
  have hp2_mem : p2 ∈ ([83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157] : List ℕ) :=
    mem_of_allOddPrimeIn c.hp2 c.hp2o 39 81 (by decide) (by decide) (by have := c.hp2o; omega) (by omega) h_p2_list_79
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp2_mem
  rcases hp2_mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · have he0 : 2 ≤ e1 := bumpE_le c.hp1 c.dvd1 c.hforb 5 1 c.he1
    by_cases hq0 : e1 = 2
    · exact with_e1_eq c hq0 fun hU1 hD1 hV1 hub1 hlb1 => close_p2_ge c hU1 hD1 hV1 hub1 hlb1 rfl h_79_eq2_83_ge2
    · have he1 : 3 ≤ e1 := bumpE_le c.hp1 c.dvd1 c.hforb 5 3 (by omega)
      exact with_e1_ge c (a1 := 3) he1 fun hU1 hD1 hV1 hub1 hlb1 => close_p2_s1 c hU1 hD1 hV1 hub1 hlb1 rfl rfl h_79_ge3_83_eq2 h_79_ge3_83_ge5
  · have he0 : 2 ≤ e1 := bumpE_le c.hp1 c.dvd1 c.hforb 5 1 c.he1
    by_cases hq0 : e1 = 2
    · exact with_e1_eq c hq0 fun hU1 hD1 hV1 hub1 hlb1 => close_p2_s1 c hU1 hD1 hV1 hub1 hlb1 rfl rfl h_79_eq2_89_eq1 h_79_eq2_89_ge2
    · have he1 : 3 ≤ e1 := bumpE_le c.hp1 c.dvd1 c.hforb 5 3 (by omega)
      exact with_e1_ge c (a1 := 3) he1 fun hU1 hD1 hV1 hub1 hlb1 => close_p2_s1 c hU1 hD1 hV1 hub1 hlb1 rfl rfl h_79_ge3_89_eq1 h_79_ge3_89_ge2
  · exact with_e1_ge c (a1 := 2) (bumpE_le c.hp1 c.dvd1 c.hforb 5 1 c.he1) fun hU1 hD1 hV1 hub1 hlb1 => close_p2_ge c hU1 hD1 hV1 hub1 hlb1 rfl h_79_ge2_97_ge5
  · have he0 : 2 ≤ e1 := bumpE_le c.hp1 c.dvd1 c.hforb 5 1 c.he1
    by_cases hq0 : e1 = 2
    · exact with_e1_eq c hq0 fun hU1 hD1 hV1 hub1 hlb1 => close_p2_s1 c hU1 hD1 hV1 hub1 hlb1 rfl rfl h_79_eq2_101_eq1 h_79_eq2_101_ge3
    · have he1 : 3 ≤ e1 := bumpE_le c.hp1 c.dvd1 c.hforb 5 3 (by omega)
      exact with_e1_ge c (a1 := 3) he1 fun hU1 hD1 hV1 hub1 hlb1 => close_p2_s1 c hU1 hD1 hV1 hub1 hlb1 rfl rfl h_79_ge3_101_eq1 h_79_ge3_101_ge3
  · exact with_e1_ge c (a1 := 2) (bumpE_le c.hp1 c.dvd1 c.hforb 5 1 c.he1) fun hU1 hD1 hV1 hub1 hlb1 => close_p2_ge c hU1 hD1 hV1 hub1 hlb1 rfl h_79_ge2_103_ge2
  · have he0 : 2 ≤ e1 := bumpE_le c.hp1 c.dvd1 c.hforb 5 1 c.he1
    by_cases hq0 : e1 = 2
    · exact with_e1_eq c hq0 fun hU1 hD1 hV1 hub1 hlb1 => close_p2_s1 c hU1 hD1 hV1 hub1 hlb1 rfl rfl h_79_eq2_107_eq2 h_79_eq2_107_ge6
    · have he1 : 3 ≤ e1 := bumpE_le c.hp1 c.dvd1 c.hforb 5 3 (by omega)
      exact with_e1_ge c (a1 := 3) he1 fun hU1 hD1 hV1 hub1 hlb1 => close_p2_ge c hU1 hD1 hV1 hub1 hlb1 rfl h_79_ge3_107_ge2
  · exact with_e1_ge c (a1 := 2) (bumpE_le c.hp1 c.dvd1 c.hforb 5 1 c.he1) fun hU1 hD1 hV1 hub1 hlb1 => close_p2_ge c hU1 hD1 hV1 hub1 hlb1 rfl h_79_ge2_109_ge3
  · exact with_e1_ge c (a1 := 2) (bumpE_le c.hp1 c.dvd1 c.hforb 5 1 c.he1) fun hU1 hD1 hV1 hub1 hlb1 => close_p2_ge c hU1 hD1 hV1 hub1 hlb1 rfl h_79_ge2_113_ge1
  · exact with_e1_ge c (a1 := 2) (bumpE_le c.hp1 c.dvd1 c.hforb 5 1 c.he1) fun hU1 hD1 hV1 hub1 hlb1 => close_p2_ge c hU1 hD1 hV1 hub1 hlb1 rfl h_79_ge2_127_ge2
  · exact with_e1_ge c (a1 := 2) (bumpE_le c.hp1 c.dvd1 c.hforb 5 1 c.he1) fun hU1 hD1 hV1 hub1 hlb1 => close_p2_ge c hU1 hD1 hV1 hub1 hlb1 rfl h_79_ge2_131_ge1
  · exact with_e1_ge c (a1 := 2) (bumpE_le c.hp1 c.dvd1 c.hforb 5 1 c.he1) fun hU1 hD1 hV1 hub1 hlb1 => close_p2_ge c hU1 hD1 hV1 hub1 hlb1 rfl h_79_ge2_137_ge2
  · exact with_e1_ge c (a1 := 2) (bumpE_le c.hp1 c.dvd1 c.hforb 5 1 c.he1) fun hU1 hD1 hV1 hub1 hlb1 => close_p2_ge c hU1 hD1 hV1 hub1 hlb1 rfl h_79_ge2_139_ge5
  · exact with_e1_ge c (a1 := 2) (bumpE_le c.hp1 c.dvd1 c.hforb 5 1 c.he1) fun hU1 hD1 hV1 hub1 hlb1 => close_p2_ge c hU1 hD1 hV1 hub1 hlb1 rfl h_79_ge2_149_ge2
  · exact with_e1_ge c (a1 := 2) (bumpE_le c.hp1 c.dvd1 c.hforb 5 1 c.he1) fun hU1 hD1 hV1 hub1 hlb1 => close_p2_ge c hU1 hD1 hV1 hub1 hlb1 rfl h_79_ge2_151_ge3
  · exact with_e1_ge c (a1 := 2) (bumpE_le c.hp1 c.dvd1 c.hforb 5 1 c.he1) fun hU1 hD1 hV1 hub1 hlb1 => close_p2_ge c hU1 hD1 hV1 hub1 hlb1 rfl h_79_ge2_157_ge3

private lemma elim_p1_83 {m p2 p3 p4 p5 e1 e2 e3 e4 e5 : ℕ}
    (c : Ctx m 83 p2 p3 p4 p5 e1 e2 e3 e4 e5) (h12 : 83 < p2) : False := by
  have hp2_lt : p2 < 155 := p2_lt_of_ub c.hm0 c.hp1 c.hp2 c.hp3 c.hp4 c.hp5
    c.hp2o c.hp3o c.hp4o c.hp5o c.h23 c.h34 c.h45 c.he1 c.he2 c.he3 c.he4 c.he5
    c.hm2 c.hsig c.heq (by decide) (by norm_num)
  have hp2_mem : p2 ∈ ([89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151] : List ℕ) :=
    mem_of_allOddPrimeIn c.hp2 c.hp2o 35 85 (by decide) (by decide) (by have := c.hp2o; omega) (by omega) h_p2_list_83
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp2_mem
  rcases hp2_mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact with_e1_ge c (a1 := 2) (bumpE_le c.hp1 c.dvd1 c.hforb 5 1 c.he1) fun hU1 hD1 hV1 hub1 hlb1 => close_p2_s1 c hU1 hD1 hV1 hub1 hlb1 rfl rfl h_83_ge2_89_eq1 h_83_ge2_89_ge2
  · have he0 : 2 ≤ e1 := bumpE_le c.hp1 c.dvd1 c.hforb 5 1 c.he1
    by_cases hq0 : e1 = 2
    · exact with_e1_eq c hq0 fun hU1 hD1 hV1 hub1 hlb1 => close_p2_ge c hU1 hD1 hV1 hub1 hlb1 rfl h_83_eq2_97_ge5
    · have he1 : 5 ≤ e1 := bumpE_le c.hp1 c.dvd1 c.hforb 5 3 (by omega)
      exact with_e1_ge c (a1 := 5) he1 fun hU1 hD1 hV1 hub1 hlb1 => close_p2_ge c hU1 hD1 hV1 hub1 hlb1 rfl h_83_ge5_97_ge5
  · have he0 : 2 ≤ e1 := bumpE_le c.hp1 c.dvd1 c.hforb 5 1 c.he1
    by_cases hq0 : e1 = 2
    · exact with_e1_eq c hq0 fun hU1 hD1 hV1 hub1 hlb1 => close_p2_s1 c hU1 hD1 hV1 hub1 hlb1 rfl rfl h_83_eq2_101_eq1 h_83_eq2_101_ge3
    · have he1 : 5 ≤ e1 := bumpE_le c.hp1 c.dvd1 c.hforb 5 3 (by omega)
      exact with_e1_ge c (a1 := 5) he1 fun hU1 hD1 hV1 hub1 hlb1 => close_p2_s1 c hU1 hD1 hV1 hub1 hlb1 rfl rfl h_83_ge5_101_eq1 h_83_ge5_101_ge3
  · have he0 : 2 ≤ e1 := bumpE_le c.hp1 c.dvd1 c.hforb 5 1 c.he1
    by_cases hq0 : e1 = 2
    · exact with_e1_eq c hq0 fun hU1 hD1 hV1 hub1 hlb1 => close_p2_s1 c hU1 hD1 hV1 hub1 hlb1 rfl rfl h_83_eq2_103_eq2 h_83_eq2_103_ge5
    · have he1 : 5 ≤ e1 := bumpE_le c.hp1 c.dvd1 c.hforb 5 3 (by omega)
      exact with_e1_ge c (a1 := 5) he1 fun hU1 hD1 hV1 hub1 hlb1 => close_p2_s1 c hU1 hD1 hV1 hub1 hlb1 rfl rfl h_83_ge5_103_eq2 h_83_ge5_103_ge5
  · have he0 : 2 ≤ e1 := bumpE_le c.hp1 c.dvd1 c.hforb 5 1 c.he1
    by_cases hq0 : e1 = 2
    · exact with_e1_eq c hq0 fun hU1 hD1 hV1 hub1 hlb1 => close_p2_ge c hU1 hD1 hV1 hub1 hlb1 rfl h_83_eq2_107_ge2
    · have he1 : 5 ≤ e1 := bumpE_le c.hp1 c.dvd1 c.hforb 5 3 (by omega)
      exact with_e1_ge c (a1 := 5) he1 fun hU1 hD1 hV1 hub1 hlb1 => close_p2_ge c hU1 hD1 hV1 hub1 hlb1 rfl h_83_ge5_107_ge2
  · exact with_e1_ge c (a1 := 2) (bumpE_le c.hp1 c.dvd1 c.hforb 5 1 c.he1) fun hU1 hD1 hV1 hub1 hlb1 => close_p2_ge c hU1 hD1 hV1 hub1 hlb1 rfl h_83_ge2_109_ge3
  · exact with_e1_ge c (a1 := 2) (bumpE_le c.hp1 c.dvd1 c.hforb 5 1 c.he1) fun hU1 hD1 hV1 hub1 hlb1 => close_p2_ge c hU1 hD1 hV1 hub1 hlb1 rfl h_83_ge2_113_ge1
  · exact with_e1_ge c (a1 := 2) (bumpE_le c.hp1 c.dvd1 c.hforb 5 1 c.he1) fun hU1 hD1 hV1 hub1 hlb1 => close_p2_ge c hU1 hD1 hV1 hub1 hlb1 rfl h_83_ge2_127_ge2
  · exact with_e1_ge c (a1 := 2) (bumpE_le c.hp1 c.dvd1 c.hforb 5 1 c.he1) fun hU1 hD1 hV1 hub1 hlb1 => close_p2_ge c hU1 hD1 hV1 hub1 hlb1 rfl h_83_ge2_131_ge1
  · exact with_e1_ge c (a1 := 2) (bumpE_le c.hp1 c.dvd1 c.hforb 5 1 c.he1) fun hU1 hD1 hV1 hub1 hlb1 => close_p2_ge c hU1 hD1 hV1 hub1 hlb1 rfl h_83_ge2_137_ge2
  · exact with_e1_ge c (a1 := 2) (bumpE_le c.hp1 c.dvd1 c.hforb 5 1 c.he1) fun hU1 hD1 hV1 hub1 hlb1 => close_p2_ge c hU1 hD1 hV1 hub1 hlb1 rfl h_83_ge2_139_ge5
  · exact with_e1_ge c (a1 := 2) (bumpE_le c.hp1 c.dvd1 c.hforb 5 1 c.he1) fun hU1 hD1 hV1 hub1 hlb1 => close_p2_ge c hU1 hD1 hV1 hub1 hlb1 rfl h_83_ge2_149_ge2
  · exact with_e1_ge c (a1 := 2) (bumpE_le c.hp1 c.dvd1 c.hforb 5 1 c.he1) fun hU1 hD1 hV1 hub1 hlb1 => close_p2_ge c hU1 hD1 hV1 hub1 hlb1 rfl h_83_ge2_151_ge3

private lemma elim_p1_89 {m p2 p3 p4 p5 e1 e2 e3 e4 e5 : ℕ}
    (c : Ctx m 89 p2 p3 p4 p5 e1 e2 e3 e4 e5) (h12 : 89 < p2) : False := by
  have hp2_lt : p2 < 149 := p2_lt_of_ub c.hm0 c.hp1 c.hp2 c.hp3 c.hp4 c.hp5
    c.hp2o c.hp3o c.hp4o c.hp5o c.h23 c.h34 c.h45 c.he1 c.he2 c.he3 c.he4 c.he5
    c.hm2 c.hsig c.heq (by decide) (by norm_num)
  have hp2_mem : p2 ∈ ([97, 101, 103, 107, 109, 113, 127, 131, 137, 139] : List ℕ) :=
    mem_of_allOddPrimeIn c.hp2 c.hp2o 29 91 (by decide) (by decide) (by have := c.hp2o; omega) (by omega) h_p2_list_89
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp2_mem
  rcases hp2_mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · have he0 : 1 ≤ e1 := bumpE_le c.hp1 c.dvd1 c.hforb 5 1 c.he1
    by_cases hq0 : e1 = 1
    · exact with_e1_eq c hq0 fun hU1 hD1 hV1 hub1 hlb1 => close_p2_ge c hU1 hD1 hV1 hub1 hlb1 rfl h_89_eq1_97_ge5
    · have he1 : 2 ≤ e1 := bumpE_le c.hp1 c.dvd1 c.hforb 5 2 (by omega)
      exact with_e1_ge c (a1 := 2) he1 fun hU1 hD1 hV1 hub1 hlb1 => close_p2_ge c hU1 hD1 hV1 hub1 hlb1 rfl h_89_ge2_97_ge5
  · have he0 : 1 ≤ e1 := bumpE_le c.hp1 c.dvd1 c.hforb 5 1 c.he1
    by_cases hq0 : e1 = 1
    · exact with_e1_eq c hq0 fun hU1 hD1 hV1 hub1 hlb1 => close_p2_s1 c hU1 hD1 hV1 hub1 hlb1 rfl rfl h_89_eq1_101_eq1 h_89_eq1_101_ge3
    · have he1 : 2 ≤ e1 := bumpE_le c.hp1 c.dvd1 c.hforb 5 2 (by omega)
      by_cases hq1 : e1 = 2
      · exact with_e1_eq c hq1 fun hU1 hD1 hV1 hub1 hlb1 => close_p2_s1 c hU1 hD1 hV1 hub1 hlb1 rfl rfl h_89_eq2_101_eq1 h_89_eq2_101_ge3
      · have he2 : 3 ≤ e1 := bumpE_le c.hp1 c.dvd1 c.hforb 5 3 (by omega)
        by_cases hq2 : e1 = 3
        · exact with_e1_eq c hq2 fun hU1 hD1 hV1 hub1 hlb1 => close_p2_s1 c hU1 hD1 hV1 hub1 hlb1 rfl rfl h_89_eq3_101_eq1 h_89_eq3_101_ge3
        · have he3 : 4 ≤ e1 := bumpE_le c.hp1 c.dvd1 c.hforb 5 4 (by omega)
          exact with_e1_ge c (a1 := 4) he3 fun hU1 hD1 hV1 hub1 hlb1 => close_p2_s1 c hU1 hD1 hV1 hub1 hlb1 rfl rfl h_89_ge4_101_eq1 h_89_ge4_101_ge3
  · have he0 : 1 ≤ e1 := bumpE_le c.hp1 c.dvd1 c.hforb 5 1 c.he1
    by_cases hq0 : e1 = 1
    · exact with_e1_eq c hq0 fun hU1 hD1 hV1 hub1 hlb1 => close_p2_ge c hU1 hD1 hV1 hub1 hlb1 rfl h_89_eq1_103_ge2
    · have he1 : 2 ≤ e1 := bumpE_le c.hp1 c.dvd1 c.hforb 5 2 (by omega)
      exact with_e1_ge c (a1 := 2) he1 fun hU1 hD1 hV1 hub1 hlb1 => close_p2_ge c hU1 hD1 hV1 hub1 hlb1 rfl h_89_ge2_103_ge2
  · have he0 : 1 ≤ e1 := bumpE_le c.hp1 c.dvd1 c.hforb 5 1 c.he1
    by_cases hq0 : e1 = 1
    · exact with_e1_eq c hq0 fun hU1 hD1 hV1 hub1 hlb1 => close_p2_ge c hU1 hD1 hV1 hub1 hlb1 rfl h_89_eq1_107_ge2
    · have he1 : 2 ≤ e1 := bumpE_le c.hp1 c.dvd1 c.hforb 5 2 (by omega)
      exact with_e1_ge c (a1 := 2) he1 fun hU1 hD1 hV1 hub1 hlb1 => close_p2_ge c hU1 hD1 hV1 hub1 hlb1 rfl h_89_ge2_107_ge2
  · have he0 : 1 ≤ e1 := bumpE_le c.hp1 c.dvd1 c.hforb 5 1 c.he1
    by_cases hq0 : e1 = 1
    · exact with_e1_eq c hq0 fun hU1 hD1 hV1 hub1 hlb1 => close_p2_ge c hU1 hD1 hV1 hub1 hlb1 rfl h_89_eq1_109_ge3
    · have he1 : 2 ≤ e1 := bumpE_le c.hp1 c.dvd1 c.hforb 5 2 (by omega)
      exact with_e1_ge c (a1 := 2) he1 fun hU1 hD1 hV1 hub1 hlb1 => close_p2_ge c hU1 hD1 hV1 hub1 hlb1 rfl h_89_ge2_109_ge3
  · have he0 : 1 ≤ e1 := bumpE_le c.hp1 c.dvd1 c.hforb 5 1 c.he1
    by_cases hq0 : e1 = 1
    · exact with_e1_eq c hq0 fun hU1 hD1 hV1 hub1 hlb1 => close_p2_ge c hU1 hD1 hV1 hub1 hlb1 rfl h_89_eq1_113_ge1
    · have he1 : 2 ≤ e1 := bumpE_le c.hp1 c.dvd1 c.hforb 5 2 (by omega)
      exact with_e1_ge c (a1 := 2) he1 fun hU1 hD1 hV1 hub1 hlb1 => close_p2_ge c hU1 hD1 hV1 hub1 hlb1 rfl h_89_ge2_113_ge1
  · have he0 : 1 ≤ e1 := bumpE_le c.hp1 c.dvd1 c.hforb 5 1 c.he1
    by_cases hq0 : e1 = 1
    · exact with_e1_eq c hq0 fun hU1 hD1 hV1 hub1 hlb1 => close_p2_ge c hU1 hD1 hV1 hub1 hlb1 rfl h_89_eq1_127_ge2
    · have he1 : 2 ≤ e1 := bumpE_le c.hp1 c.dvd1 c.hforb 5 2 (by omega)
      exact with_e1_ge c (a1 := 2) he1 fun hU1 hD1 hV1 hub1 hlb1 => close_p2_ge c hU1 hD1 hV1 hub1 hlb1 rfl h_89_ge2_127_ge2
  · exact with_e1_ge c (a1 := 1) (bumpE_le c.hp1 c.dvd1 c.hforb 5 1 c.he1) fun hU1 hD1 hV1 hub1 hlb1 => close_p2_ge c hU1 hD1 hV1 hub1 hlb1 rfl h_89_ge1_131_ge1
  · exact with_e1_ge c (a1 := 1) (bumpE_le c.hp1 c.dvd1 c.hforb 5 1 c.he1) fun hU1 hD1 hV1 hub1 hlb1 => close_p2_ge c hU1 hD1 hV1 hub1 hlb1 rfl h_89_ge1_137_ge2
  · exact with_e1_ge c (a1 := 1) (bumpE_le c.hp1 c.dvd1 c.hforb 5 1 c.he1) fun hU1 hD1 hV1 hub1 hlb1 => close_p2_ge c hU1 hD1 hV1 hub1 hlb1 rfl h_89_ge1_139_ge5

theorem OMA.solution : OMA.R_mo_235576_R3_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1.H2 := by
  intro m hodd hc5 hge73 hle89 _hm3 _hm7 _hs_e
    hs3 hs5 hs7 hs17 hs19 hs29 hs31 hs41 hs43 hs53 hs67 _h13 _h4 heq_raw
  have hm0 : m ≠ 0 := by rintro rfl; simp at hodd
  have hm1 : 1 ≤ m ^ 2 := Nat.one_le_pow 2 m (Nat.pos_of_ne_zero hm0)
  have h27m : 1 ≤ 27 * m ^ 2 := by omega
  have hsig_ge : m ^ 2 ≤ sigma 1 (m ^ 2) := self_le_sigma_one (pow_ne_zero 2 hm0)
  have heq : 26 * sigma 1 (m ^ 2) = 27 * m ^ 2 - 1 := by
    zify [hm1, h27m, hsig_ge] at heq_raw ⊢; linarith only [heq_raw]
  have hforb : ∀ q ∈ forbPrimes, ¬ q ∣ sigma 1 (m ^ 2) := by
    intro q hq
    simp only [forbPrimes, List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption
  obtain ⟨p1, p2, p3, p4, p5, h12, h23, h34, h45, hp1, hp2, hp3, hp4, hp5,
      h1d, h2d, h3d, h4d, h5d, hpf⟩ := omega5_decompose hc5
  have hodd_p : ∀ {p : ℕ}, p.Prime → p ∣ m → p % 2 = 1 := fun hp hd =>
    Nat.odd_iff.mp (Odd.of_dvd_nat hodd hd)
  have hp1_o := hodd_p hp1 h1d; have hp2_o := hodd_p hp2 h2d
  have hp3_o := hodd_p hp3 h3d; have hp4_o := hodd_p hp4 h4d; have hp5_o := hodd_p hp5 h5d
  have hp1_ge : 73 ≤ p1 := hge73 p1 hp1 h1d
  have hp1_le : p1 ≤ 89 := by
    obtain ⟨q, hqp, hqd, hq89⟩ := hle89
    have hqm : q ∈ m.primeFactors := Nat.mem_primeFactors.mpr ⟨hqp, hqd, hm0⟩
    rw [hpf] at hqm; simp only [Finset.mem_insert, Finset.mem_singleton] at hqm
    rcases hqm with rfl | rfl | rfl | rfl | rfl <;> omega
  have ⟨hm2, hsig⟩ := factor_m5 hm0 hp1 hp2 hp3 hp4 hp5 h12 h23 h34 h45 hpf
  have he_pos : ∀ {p : ℕ}, p.Prime → p ∣ m → 1 ≤ m.factorization p := fun hp hd =>
    Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp (Nat.mem_primeFactors.mpr ⟨hp, hd, hm0⟩))
  have c : Ctx m p1 p2 p3 p4 p5 (m.factorization p1) (m.factorization p2)
      (m.factorization p3) (m.factorization p4) (m.factorization p5) :=
    ⟨hm0, hp1, hp2, hp3, hp4, hp5, hp2_o, hp3_o, hp4_o, hp5_o, by omega, h23, h34, h45,
      he_pos hp1 h1d, he_pos hp2 h2d, he_pos hp3 h3d, he_pos hp4 h4d, he_pos hp5 h5d,
      hm2, hsig, heq, hforb⟩
  have hp1_mem : p1 ∈ ([73, 79, 83, 89] : List ℕ) :=
    mem_of_allOddPrimeIn hp1 hp1_o 9 73 (by decide) (by decide) hp1_ge (by omega) h_p1_list
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp1_mem
  rcases hp1_mem with rfl | rfl | rfl | rfl
  · exact elim_p1_73 c h12
  · exact elim_p1_79 c h12
  · exact elim_p1_83 c h12
  · exact elim_p1_89 c h12

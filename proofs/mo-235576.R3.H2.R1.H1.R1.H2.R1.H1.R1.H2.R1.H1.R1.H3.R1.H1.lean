import OMAReductions.R_mo_235576_R3_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1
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
  | zero =>
    simp only [Nat.reduceAdd, Finset.sum_range_one, pow_zero, mul_one, pow_one]
  | succ k ih =>
    rw [Finset.sum_range_succ, mul_add, ih]
    have hp1 : 1 ≤ p := hp.one_le
    have hpk : 1 ≤ p ^ (k + 1) := Nat.one_le_pow _ _ hp.pos
    have hpk2 : 1 ≤ p ^ (k + 2) := Nat.one_le_pow _ _ hp.pos
    zify [hp1, hpk, hpk2]
    ring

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
    sigma 1 (p ^ k) * (p - 1) ≤ p ^ k * p :=
  (sigma_prime_pow_mul_sub_lt p k hp).le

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
  have ha : (p - 1) * sigma 1 (p ^ a) = p ^ (a + 1) - 1 := mul_sub_one_sigma_prime_pow p a hp
  have hb : (p - 1) * sigma 1 (p ^ b) = p ^ (b + 1) - 1 := mul_sub_one_sigma_prime_pow p b hp
  rw [← mul_assoc, ha, ← mul_assoc, hb]
  have hpow_le : p ^ a ≤ p ^ b := Nat.pow_le_pow_right hp.pos hab
  have h1a : 1 ≤ p ^ (a + 1) := Nat.one_le_pow _ _ hp.pos
  have h1b : 1 ≤ p ^ (b + 1) := Nat.one_le_pow _ _ hp.pos
  zify [h1a, h1b]
  have hpow_le_z : (p : ℤ) ^ a ≤ (p : ℤ) ^ b := by exact_mod_cast hpow_le
  have hring : (p : ℤ) ^ (a + 1) * (p : ℤ) ^ b = (p : ℤ) ^ (b + 1) * (p : ℤ) ^ a := by ring
  nlinarith

private lemma prime_pow_sigma_lb {p e a v : ℕ} (hp : p.Prime) (hae : a ≤ e)
    (hv : (p - 1) * v = p ^ (2 * a + 1) - 1) :
    v * p ^ (2 * e) ≤ p ^ (2 * a) * sigma 1 (p ^ (2 * e)) := by
  have h := sigma_prime_pow_mono p (2 * a) (2 * e) hp (by omega)
  rw [sigma_prime_pow_val p (2 * a) v hp hv] at h
  linarith only [h]

private lemma prime_pow_sigma_ub_exact {p e a v : ℕ} (hp : p.Prime) (hae : e = a)
    (hv : (p - 1) * v = p ^ (2 * a + 1) - 1) :
    sigma 1 (p ^ (2 * e)) * p ^ (2 * a) ≤ p ^ (2 * e) * v := by
  subst hae
  rw [sigma_prime_pow_val p (2 * e) v hp hv, mul_comm]

private lemma prime_pow_sigma_lower2 {p e : ℕ} (hp : p.Prime) (he : 1 ≤ e) :
    (p ^ 2 + p + 1) * p ^ (2 * e) ≤ p ^ 2 * sigma 1 (p ^ (2 * e)) := by
  refine prime_pow_sigma_lb hp he ?_
  have hp1 : 1 ≤ p := hp.one_le
  have hp3 : 1 ≤ p ^ 3 := Nat.one_le_pow 3 p hp.pos
  zify [hp1, hp3]
  ring

private lemma prime_pow_sigma_lower4 {p e : ℕ} (hp : p.Prime) (he : 2 ≤ e) :
    (p ^ 4 + p ^ 3 + p ^ 2 + p + 1) * p ^ (2 * e) ≤ p ^ 4 * sigma 1 (p ^ (2 * e)) := by
  refine prime_pow_sigma_lb hp he ?_
  have hp1 : 1 ≤ p := hp.one_le
  have hp5 : 1 ≤ p ^ 5 := Nat.one_le_pow 5 p hp.pos
  zify [hp1, hp5]
  ring

private lemma prime_pow_sigma_lower6 {p e : ℕ} (hp : p.Prime) (he : 3 ≤ e) :
    (p ^ 6 + p ^ 5 + p ^ 4 + p ^ 3 + p ^ 2 + p + 1) * p ^ (2 * e) ≤
      p ^ 6 * sigma 1 (p ^ (2 * e)) := by
  refine prime_pow_sigma_lb hp he ?_
  have hp1 : 1 ≤ p := hp.one_le
  have hp7 : 1 ≤ p ^ 7 := Nat.one_le_pow 7 p hp.pos
  zify [hp1, hp7]
  ring

private lemma prime_pow_sigma_ub1 {p e : ℕ} (hp : p.Prime) (he : e = 1) :
    sigma 1 (p ^ (2 * e)) * p ^ 2 ≤ p ^ (2 * e) * (p ^ 2 + p + 1) := by
  refine prime_pow_sigma_ub_exact hp he ?_
  have hp1 : 1 ≤ p := hp.one_le
  have hp3 : 1 ≤ p ^ 3 := Nat.one_le_pow 3 p hp.pos
  zify [hp1, hp3]
  ring

private lemma prime_pow_sigma_ub2 {p e : ℕ} (hp : p.Prime) (he : e = 2) :
    sigma 1 (p ^ (2 * e)) * p ^ 4 ≤ p ^ (2 * e) * (p ^ 4 + p ^ 3 + p ^ 2 + p + 1) := by
  refine prime_pow_sigma_ub_exact hp he ?_
  have hp1 : 1 ≤ p := hp.one_le
  have hp5 : 1 ≤ p ^ 5 := Nat.one_le_pow 5 p hp.pos
  zify [hp1, hp5]
  ring

private lemma quad_ratio_mono {p u : ℕ} (hpu : p ≤ u) :
    (u ^ 2 + u + 1) * p ^ 2 ≤ u ^ 2 * (p ^ 2 + p + 1) := by
  have hA : u * p ^ 2 ≤ u ^ 2 * p := by
    calc u * p ^ 2 = (u * p) * p := by ring
      _ ≤ (u * p) * u := Nat.mul_le_mul_left _ hpu
      _ = u ^ 2 * p := by ring
  have hB : p ^ 2 ≤ u ^ 2 := Nat.pow_le_pow_left hpu 2
  linarith only [hA, hB]

private lemma prime_pow_sigma_lower2_le {p u e : ℕ} (hp : p.Prime) (he : 1 ≤ e) (hpu : p ≤ u) :
    (u ^ 2 + u + 1) * p ^ (2 * e) ≤ u ^ 2 * sigma 1 (p ^ (2 * e)) := by
  have hmono := quad_ratio_mono hpu
  have hmul : (u ^ 2 + u + 1) * p ^ (2 * e) * p ^ 2 ≤ (u ^ 2 * sigma 1 (p ^ (2 * e))) * p ^ 2 := by
    calc (u ^ 2 + u + 1) * p ^ (2 * e) * p ^ 2
        = ((u ^ 2 + u + 1) * p ^ 2) * p ^ (2 * e) := by ring
      _ ≤ (u ^ 2 * (p ^ 2 + p + 1)) * p ^ (2 * e) := Nat.mul_le_mul_right _ hmono
      _ = u ^ 2 * ((p ^ 2 + p + 1) * p ^ (2 * e)) := by ring
      _ ≤ u ^ 2 * (p ^ 2 * sigma 1 (p ^ (2 * e))) :=
          Nat.mul_le_mul_left _ (prime_pow_sigma_lower2 hp he)
      _ = (u ^ 2 * sigma 1 (p ^ (2 * e))) * p ^ 2 := by ring
  exact Nat.le_of_mul_le_mul_right hmul (pow_pos hp.pos 2)

private lemma force_exp_succ {m p e a q v : ℕ} (hp : p.Prime) (ha : a ≤ e)
    (hdvd_sig : sigma 1 (p ^ (2 * e)) ∣ sigma 1 (m ^ 2))
    (hnot : ¬ q ∣ sigma 1 (m ^ 2))
    (hv : (p - 1) * v = p ^ (2 * a + 1) - 1)
    (hqv : q ∣ v) : a + 1 ≤ e := by
  by_contra hlt
  have hea : e = a := by omega
  rw [hea, sigma_prime_pow_val p (2 * a) v hp hv] at hdvd_sig
  exact hnot (dvd_trans hqv hdvd_sig)

private lemma upper_ratio_of_strict {m M N : ℕ} (hm0 : m ≠ 0)
    (heq : 26 * sigma 1 (m ^ 2) = 27 * m ^ 2 - 1)
    (hM_lt : M < m ^ 2)
    (hbound : sigma 1 (m ^ 2) * M < m ^ 2 * N) :
    27 * M ≤ 26 * N := by
  have hm1 : 1 ≤ 27 * m ^ 2 := by
    have := Nat.one_le_pow 2 m (Nat.pos_of_ne_zero hm0); omega
  have h1 : M * (27 * m ^ 2 - 1) < 26 * N * m ^ 2 := by
    calc M * (27 * m ^ 2 - 1) = M * (26 * sigma 1 (m ^ 2)) := by rw [heq]
      _ = 26 * (sigma 1 (m ^ 2) * M) := by ring
      _ < 26 * (m ^ 2 * N) := Nat.mul_lt_mul_of_pos_left hbound (by decide)
      _ = 26 * N * m ^ 2 := by ring
  by_contra hbad
  have hge : 26 * N + 1 ≤ 27 * M := by omega
  have hge_m : 26 * N * m ^ 2 + m ^ 2 ≤ 27 * M * m ^ 2 := by
    have := Nat.mul_le_mul_right (m ^ 2) hge
    linarith only [this]
  have hdiff : M * (27 * m ^ 2 - 1) + M = 27 * M * m ^ 2 := by
    zify [hm1]
    ring
  linarith only [h1, hge_m, hdiff, hM_lt]

private lemma elim_lower_3 {m A SA p3 p4 e3 e4 L0 D0 L3 D3 L4 D4 : ℕ}
    (hm0 : m ≠ 0)
    (hm2 : m ^ 2 = A * p3 ^ (2 * e3) * p4 ^ (2 * e4))
    (hsig : sigma 1 (m ^ 2) =
      SA * sigma 1 (p3 ^ (2 * e3)) * sigma 1 (p4 ^ (2 * e4)))
    (heq : 26 * sigma 1 (m ^ 2) = 27 * m ^ 2 - 1)
    (hl0 : L0 * A ≤ D0 * SA)
    (hl3 : L3 * p3 ^ (2 * e3) ≤ D3 * sigma 1 (p3 ^ (2 * e3)))
    (hl4 : L4 * p4 ^ (2 * e4) ≤ D4 * sigma 1 (p4 ^ (2 * e4)))
    (hDpos : 0 < D0 * D3 * D4)
    (hbig : 27 * (D0 * D3 * D4) ≤ 26 * (L0 * L3 * L4)) : False := by
  have hm2_pos : 0 < m ^ 2 := pow_pos (Nat.pos_of_ne_zero hm0) 2
  have h123 : (L0 * A) * (L3 * p3 ^ (2 * e3)) * (L4 * p4 ^ (2 * e4)) ≤
      (D0 * SA) * (D3 * sigma 1 (p3 ^ (2 * e3))) * (D4 * sigma 1 (p4 ^ (2 * e4))) :=
    Nat.mul_le_mul (Nat.mul_le_mul hl0 hl3) hl4
  have hcomb : (L0 * L3 * L4) * m ^ 2 ≤ (D0 * D3 * D4) * sigma 1 (m ^ 2) := by
    calc (L0 * L3 * L4) * m ^ 2
        = (L0 * A) * (L3 * p3 ^ (2 * e3)) * (L4 * p4 ^ (2 * e4)) := by rw [hm2]; ring
      _ ≤ _ := h123
      _ = (D0 * D3 * D4) * sigma 1 (m ^ 2) := by rw [hsig]; ring
  have h1 : 26 * (L0 * L3 * L4) * m ^ 2 ≤ (D0 * D3 * D4) * (27 * m ^ 2 - 1) := by
    have hm := Nat.mul_le_mul_left 26 hcomb
    calc 26 * (L0 * L3 * L4) * m ^ 2 = 26 * ((L0 * L3 * L4) * m ^ 2) := by ring
      _ ≤ 26 * ((D0 * D3 * D4) * sigma 1 (m ^ 2)) := hm
      _ = (D0 * D3 * D4) * (26 * sigma 1 (m ^ 2)) := by ring
      _ = (D0 * D3 * D4) * (27 * m ^ 2 - 1) := by rw [heq]
  have h2 : (D0 * D3 * D4) * (27 * m ^ 2 - 1) < 27 * (D0 * D3 * D4) * m ^ 2 := by
    have hlt : 27 * m ^ 2 - 1 < 27 * m ^ 2 := by omega
    calc (D0 * D3 * D4) * (27 * m ^ 2 - 1)
        < (D0 * D3 * D4) * (27 * m ^ 2) := Nat.mul_lt_mul_of_pos_left hlt hDpos
      _ = 27 * (D0 * D3 * D4) * m ^ 2 := by ring
  have h3 := Nat.lt_of_mul_lt_mul_right (lt_of_le_of_lt h1 h2)
  exact h3.not_ge hbig

private lemma upper_ratio_3 {m A SA p3 p4 e3 e4 U0 V0 U3 V3 : ℕ}
    (hm0 : m ≠ 0) (hp3 : p3.Prime) (hp4 : p4.Prime) (he4 : 1 ≤ e4)
    (hA : 0 < A) (hU0 : 0 < U0) (hV0 : V0 ≤ A) (hU3 : 0 < U3) (hV3 : V3 ≤ p3 ^ (2 * e3))
    (hm2 : m ^ 2 = A * p3 ^ (2 * e3) * p4 ^ (2 * e4))
    (hsig : sigma 1 (m ^ 2) =
      SA * sigma 1 (p3 ^ (2 * e3)) * sigma 1 (p4 ^ (2 * e4)))
    (heq : 26 * sigma 1 (m ^ 2) = 27 * m ^ 2 - 1)
    (hub0 : SA * V0 ≤ A * U0)
    (hub3 : sigma 1 (p3 ^ (2 * e3)) * V3 ≤ p3 ^ (2 * e3) * U3) :
    27 * (V0 * V3) * (p4 - 1) ≤ 26 * (U0 * U3) * p4 := by
  have hlt4 := sigma_prime_pow_mul_sub_lt p4 (2 * e4) hp4
  have h03 : (SA * V0) * (sigma 1 (p3 ^ (2 * e3)) * V3) ≤ (A * U0) * (p3 ^ (2 * e3) * U3) :=
    Nat.mul_le_mul hub0 hub3
  have hpos03 : 0 < (A * U0) * (p3 ^ (2 * e3) * U3) :=
    Nat.mul_pos (Nat.mul_pos hA hU0) (Nat.mul_pos (pow_pos hp3.pos _) hU3)
  have hstrict : sigma 1 (m ^ 2) * (V0 * V3 * (p4 - 1)) < m ^ 2 * (U0 * U3 * p4) := by
    calc sigma 1 (m ^ 2) * (V0 * V3 * (p4 - 1))
        = ((SA * V0) * (sigma 1 (p3 ^ (2 * e3)) * V3)) *
            (sigma 1 (p4 ^ (2 * e4)) * (p4 - 1)) := by rw [hsig]; ring
      _ ≤ ((A * U0) * (p3 ^ (2 * e3) * U3)) *
            (sigma 1 (p4 ^ (2 * e4)) * (p4 - 1)) := Nat.mul_le_mul_right _ h03
      _ < ((A * U0) * (p3 ^ (2 * e3) * U3)) * (p4 ^ (2 * e4) * p4) :=
          Nat.mul_lt_mul_of_pos_left hlt4 hpos03
      _ = m ^ 2 * (U0 * U3 * p4) := by rw [hm2]; ring
  have hMlt : V0 * V3 * (p4 - 1) < m ^ 2 := by
    have h4lt : p4 - 1 < p4 ^ (2 * e4) := sub_one_lt_pow hp4 (by omega)
    have h03' : V0 * V3 ≤ A * p3 ^ (2 * e3) := Nat.mul_le_mul hV0 hV3
    have h03_pos : 0 < A * p3 ^ (2 * e3) := Nat.mul_pos hA (pow_pos hp3.pos _)
    calc V0 * V3 * (p4 - 1) ≤ (A * p3 ^ (2 * e3)) * (p4 - 1) := Nat.mul_le_mul_right _ h03'
      _ < (A * p3 ^ (2 * e3)) * p4 ^ (2 * e4) := Nat.mul_lt_mul_of_pos_left h4lt h03_pos
      _ = m ^ 2 := hm2.symm
  have hrat := upper_ratio_of_strict hm0 heq hMlt hstrict
  linarith only [hrat]

private def hasSmallDiv (n : ℕ) : List ℕ → Bool
  | [] => false
  | d :: ds => (d < n && n % d == 0) || hasSmallDiv n ds

private lemma not_prime_of_hasSmallDiv {n : ℕ} {ds : List ℕ}
    (h : hasSmallDiv n ds = true) (hds : ∀ d ∈ ds, 2 ≤ d) : ¬ n.Prime := by
  induction ds with
  | nil => simp [hasSmallDiv] at h
  | cons d ds ih =>
    simp only [hasSmallDiv, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq,
      beq_iff_eq] at h
    rcases h with ⟨hlt, hmod⟩ | hrest
    · intro hp
      have hd2 : 2 ≤ d := hds d (by simp)
      have hdvd : d ∣ n := Nat.dvd_of_mod_eq_zero hmod
      rcases hp.eq_one_or_self_of_dvd d hdvd with h1 | hself <;> omega
    · exact ih hrest (fun x hx => hds x (by simp [hx]))

private def p2SmallDivs : List ℕ := [2, 3, 5, 7, 11, 13]
private def p3SmallDivs : List ℕ := [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37]
private def p4SmallDivs : List ℕ := [3, 5, 7, 11, 13, 17, 19, 23, 29, 31]

private lemma p2SmallDivs_ge2 : ∀ d ∈ p2SmallDivs, 2 ≤ d := by decide
private lemma p3SmallDivs_ge2 : ∀ d ∈ p3SmallDivs, 2 ≤ d := by decide
private lemma p4SmallDivs_ge2 : ∀ d ∈ p4SmallDivs, 2 ≤ d := by decide

private def checkUbLb (U V N D : ℕ) : Bool :=
  let num := 27 * V
  let prod := 26 * U
  if num ≤ prod then false
  else
    let den := num - prod
    let u0 := num / den
    let u := if u0 % 2 == 0 then u0 - 1 else u0
    if u == 0 then false
    else if decide (27 * D * u ^ 2 ≤ 26 * N * (u ^ 2 + u + 1)) then true
    else if hasSmallDiv u p4SmallDivs && decide (2 < u) &&
            decide (27 * D * (u - 2) ^ 2 ≤ 26 * N * ((u - 2) ^ 2 + (u - 2) + 1)) then true
    else false

private lemma false_of_checkUbLb {U V N D p4 : ℕ}
    (hp4 : p4.Prime) (hp4o : p4 % 2 = 1)
    (hup : 27 * V * (p4 - 1) ≤ 26 * U * p4)
    (hlo : 26 * N * (p4 ^ 2 + p4 + 1) < 27 * D * p4 ^ 2)
    (hcheck : checkUbLb U V N D = true) : False := by
  unfold checkUbLb at hcheck
  set num := 27 * V
  set prod := 26 * U
  by_cases hle : num ≤ prod
  · simp [hle] at hcheck
  simp only [hle, ↓reduceIte] at hcheck
  have hgt : prod < num := Nat.lt_of_not_ge hle
  set den := num - prod
  have hden_pos : 0 < den := by omega
  have hmul : den * p4 ≤ num := by
    have hp4_1 : 1 ≤ p4 := hp4.one_le
    have hmul' : (num - prod) * p4 ≤ num := by
      zify [hp4_1, hgt.le] at hup ⊢
      nlinarith only [hup]
    exact hmul'
  set u0 := num / den
  have hp4_le_u0 : p4 ≤ u0 := (Nat.le_div_iff_mul_le hden_pos).mpr (by rw [mul_comm]; exact hmul)
  set u := if u0 % 2 == 0 then u0 - 1 else u0
  have hp4_le_u : p4 ≤ u := by
    dsimp only [u]
    split_ifs with hev
    · simp only [beq_iff_eq] at hev
      omega
    · exact hp4_le_u0
  have hu_odd : u % 2 = 1 := by
    dsimp only [u]
    split_ifs with hev
    · simp only [beq_iff_eq] at hev
      have : 1 ≤ u0 := le_trans hp4.one_le hp4_le_u0
      omega
    · simp only [beq_iff_eq] at hev
      omega
  have hu_ne : (u == 0) = false := by
    by_contra h0
    simp only [Bool.not_eq_false] at h0
    simp [h0] at hcheck
  simp only [hu_ne, Bool.false_eq_true, ↓reduceIte] at hcheck
  have hmono_fail : ∀ w : ℕ, p4 ≤ w → ¬ (27 * D * w ^ 2 ≤ 26 * N * (w ^ 2 + w + 1)) := by
    intro w hpw
    apply not_le_of_gt
    have hq := quad_ratio_mono hpw
    have h1 : 26 * N * (w ^ 2 + w + 1) * p4 ^ 2 ≤ 26 * N * (p4 ^ 2 + p4 + 1) * w ^ 2 := by
      calc 26 * N * (w ^ 2 + w + 1) * p4 ^ 2
          = (26 * N) * ((w ^ 2 + w + 1) * p4 ^ 2) := by ring
        _ ≤ (26 * N) * (w ^ 2 * (p4 ^ 2 + p4 + 1)) := Nat.mul_le_mul_left _ hq
        _ = 26 * N * (p4 ^ 2 + p4 + 1) * w ^ 2 := by ring
    have h2 : 26 * N * (p4 ^ 2 + p4 + 1) * w ^ 2 < 27 * D * p4 ^ 2 * w ^ 2 :=
      Nat.mul_lt_mul_of_pos_right hlo (pow_pos (lt_of_lt_of_le hp4.pos hpw) 2)
    have h3 : 26 * N * (w ^ 2 + w + 1) * p4 ^ 2 < 27 * D * w ^ 2 * p4 ^ 2 := by
      have : 27 * D * p4 ^ 2 * w ^ 2 = 27 * D * w ^ 2 * p4 ^ 2 := by ring
      exact lt_of_le_of_lt h1 (this ▸ h2)
    exact Nat.lt_of_mul_lt_mul_right h3
  have hfail_u : decide (27 * D * u ^ 2 ≤ 26 * N * (u ^ 2 + u + 1)) = false :=
    decide_eq_false (hmono_fail u hp4_le_u)
  rw [hfail_u] at hcheck
  simp only [Bool.false_eq_true, ↓reduceIte] at hcheck
  have hcond : (hasSmallDiv u p4SmallDivs && decide (2 < u) &&
      decide (27 * D * (u - 2) ^ 2 ≤ 26 * N * ((u - 2) ^ 2 + (u - 2) + 1))) = true := by
    by_contra hf
    simp only [Bool.not_eq_true] at hf
    rw [hf] at hcheck
    simp at hcheck
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
  rcases hcond with ⟨⟨hdiv4, h2u⟩, hlb2⟩
  have hne_u : p4 ≠ u := fun h => not_prime_of_hasSmallDiv hdiv4 p4SmallDivs_ge2 (h ▸ hp4)
  have hp4_le_u2 : p4 ≤ u - 2 := by omega
  exact hmono_fail (u - 2) hp4_le_u2 hlb2

private def expGe2Mod (p : ℕ) : Bool :=
  (p % 3 == 1) || (p % 7 == 2) || (p % 7 == 4)

private def p3Elim (U0 V0 N0 D0 p3 : ℕ) : Bool :=
  if hasSmallDiv p3 p3SmallDivs then true
  else
    let s1 := p3 ^ 2 + p3 + 1
    let k1 := p3 ^ 2
    if checkUbLb (U0 * p3) (V0 * (p3 - 1)) (N0 * s1) (D0 * k1) then true
    else if !(expGe2Mod p3 || checkUbLb (U0 * s1) (V0 * k1) (N0 * s1) (D0 * k1)) then false
    else
      let s2 := p3 ^ 4 + p3 ^ 3 + p3 ^ 2 + p3 + 1
      let k2 := p3 ^ 4
      if checkUbLb (U0 * p3) (V0 * (p3 - 1)) (N0 * s2) (D0 * k2) then true
      else
        let s3 := p3 ^ 6 + p3 ^ 5 + p3 ^ 4 + p3 ^ 3 + p3 ^ 2 + p3 + 1
        let k3 := p3 ^ 6
        checkUbLb (U0 * s2) (V0 * k2) (N0 * s2) (D0 * k2) &&
        checkUbLb (U0 * p3) (V0 * (p3 - 1)) (N0 * s3) (D0 * k3)

private lemma false_of_p3Elim {m A SA p3 p4 e3 e4 U0 V0 N0 D0 : ℕ}
    (hm0 : m ≠ 0) (hp3 : p3.Prime) (hp4 : p4.Prime) (hp4o : p4 % 2 = 1)
    (he3 : 1 ≤ e3) (he4 : 1 ≤ e4)
    (hge2_3 : expGe2Mod p3 = true → 2 ≤ e3)
    (hA : 0 < A) (hU0 : 0 < U0) (hD0 : 0 < D0) (hV0 : V0 ≤ A)
    (hub0 : SA * V0 ≤ A * U0) (hlb0 : N0 * A ≤ D0 * SA)
    (hm2 : m ^ 2 = A * p3 ^ (2 * e3) * p4 ^ (2 * e4))
    (hsig : sigma 1 (m ^ 2) =
      SA * sigma 1 (p3 ^ (2 * e3)) * sigma 1 (p4 ^ (2 * e4)))
    (heq : 26 * sigma 1 (m ^ 2) = 27 * m ^ 2 - 1)
    (hcheck : p3Elim U0 V0 N0 D0 p3 = true) : False := by
  unfold p3Elim at hcheck
  by_cases hdiv3 : hasSmallDiv p3 p3SmallDivs = true
  · exact absurd hp3 (not_prime_of_hasSmallDiv hdiv3 p3SmallDivs_ge2)
  have hdiv3' : hasSmallDiv p3 p3SmallDivs = false := Bool.eq_false_iff.mpr hdiv3
  rw [hdiv3'] at hcheck
  simp only [Bool.false_eq_true, ↓reduceIte] at hcheck
  have hup_gen : 27 * (V0 * (p3 - 1)) * (p4 - 1) ≤ 26 * (U0 * p3) * p4 :=
    upper_ratio_3 hm0 hp3 hp4 he4 hA hU0 hV0 hp3.pos (sub_one_le_pow hp3 (by omega))
      hm2 hsig heq hub0 (sigma_prime_pow_mul_sub_le p3 (2 * e3) hp3)
  have hlo_of : ∀ L3 D3 : ℕ, 0 < D3 →
      L3 * p3 ^ (2 * e3) ≤ D3 * sigma 1 (p3 ^ (2 * e3)) →
      26 * (N0 * L3) * (p4 ^ 2 + p4 + 1) < 27 * (D0 * D3) * p4 ^ 2 := by
    intro L3 D3 hD3 hL3
    by_contra hge
    have hDpos : 0 < D0 * D3 * p4 ^ 2 := Nat.mul_pos (Nat.mul_pos hD0 hD3) (pow_pos hp4.pos 2)
    exact elim_lower_3 hm0 hm2 hsig heq hlb0 hL3 (prime_pow_sigma_lower2 hp4 he4) hDpos
      (by linarith only [Nat.le_of_not_lt hge])
  have hlo1 := hlo_of (p3 ^ 2 + p3 + 1) (p3 ^ 2) (pow_pos hp3.pos 2) (prime_pow_sigma_lower2 hp3 he3)
  by_cases hfast : checkUbLb (U0 * p3) (V0 * (p3 - 1)) (N0 * (p3 ^ 2 + p3 + 1)) (D0 * p3 ^ 2) = true
  · exact false_of_checkUbLb hp4 hp4o hup_gen hlo1 hfast
  have hfast' : checkUbLb (U0 * p3) (V0 * (p3 - 1)) (N0 * (p3 ^ 2 + p3 + 1)) (D0 * p3 ^ 2) = false :=
    Bool.eq_false_iff.mpr hfast
  simp only [hfast', Bool.false_eq_true, ↓reduceIte] at hcheck
  have hcond1 : (expGe2Mod p3 || checkUbLb (U0 * (p3 ^ 2 + p3 + 1)) (V0 * p3 ^ 2)
      (N0 * (p3 ^ 2 + p3 + 1)) (D0 * p3 ^ 2)) = true := by
    by_contra hf
    simp only [Bool.not_eq_true] at hf
    simp [hf] at hcheck
  simp only [hcond1, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hcheck
  by_cases he3_1 : e3 = 1
  · simp only [Bool.or_eq_true] at hcond1
    rcases hcond1 with hmod | hchk1
    · have := hge2_3 hmod; omega
    · have hup1 : 27 * (V0 * p3 ^ 2) * (p4 - 1) ≤ 26 * (U0 * (p3 ^ 2 + p3 + 1)) * p4 :=
        upper_ratio_3 hm0 hp3 hp4 he4 hA hU0 hV0 (by positivity) (by rw [he3_1])
          hm2 hsig heq hub0 (prime_pow_sigma_ub1 hp3 he3_1)
      exact false_of_checkUbLb hp4 hp4o hup1 hlo1 hchk1
  · have he3_2 : 2 ≤ e3 := by omega
    have hlo2 := hlo_of (p3 ^ 4 + p3 ^ 3 + p3 ^ 2 + p3 + 1) (p3 ^ 4) (pow_pos hp3.pos 4)
      (prime_pow_sigma_lower4 hp3 he3_2)
    by_cases hfast2 : checkUbLb (U0 * p3) (V0 * (p3 - 1))
        (N0 * (p3 ^ 4 + p3 ^ 3 + p3 ^ 2 + p3 + 1)) (D0 * p3 ^ 4) = true
    · exact false_of_checkUbLb hp4 hp4o hup_gen hlo2 hfast2
    have hfast2' : checkUbLb (U0 * p3) (V0 * (p3 - 1))
        (N0 * (p3 ^ 4 + p3 ^ 3 + p3 ^ 2 + p3 + 1)) (D0 * p3 ^ 4) = false :=
      Bool.eq_false_iff.mpr hfast2
    simp only [hfast2', Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true] at hcheck
    by_cases he3_eq2 : e3 = 2
    · have hup2 : 27 * (V0 * p3 ^ 4) * (p4 - 1) ≤
          26 * (U0 * (p3 ^ 4 + p3 ^ 3 + p3 ^ 2 + p3 + 1)) * p4 :=
        upper_ratio_3 hm0 hp3 hp4 he4 hA hU0 hV0 (by positivity) (by rw [he3_eq2])
          hm2 hsig heq hub0 (prime_pow_sigma_ub2 hp3 he3_eq2)
      exact false_of_checkUbLb hp4 hp4o hup2 hlo2 hcheck.1
    · have he3_3 : 3 ≤ e3 := by omega
      have hlo3 := hlo_of (p3 ^ 6 + p3 ^ 5 + p3 ^ 4 + p3 ^ 3 + p3 ^ 2 + p3 + 1) (p3 ^ 6)
        (pow_pos hp3.pos 6) (prime_pow_sigma_lower6 hp3 he3_3)
      exact false_of_checkUbLb hp4 hp4o hup_gen hlo3 hcheck.2

private def allP3ElimOdd (U0 V0 N0 D0 hi : ℕ) : ℕ → ℕ → Bool
  | 0, lo => if lo < hi then p3Elim U0 V0 N0 D0 lo else true
  | d + 1, lo =>
    if hi ≤ lo then true
    else allP3ElimOdd U0 V0 N0 D0 hi d lo &&
      allP3ElimOdd U0 V0 N0 D0 hi d (lo + 2 ^ (d + 1))

private lemma p3Elim_of_allP3ElimOdd {U0 V0 N0 D0 hi : ℕ} :
    ∀ (d lo p3 : ℕ), allP3ElimOdd U0 V0 N0 D0 hi d lo = true →
      lo ≤ p3 → p3 < lo + 2 ^ (d + 1) → lo % 2 = p3 % 2 → p3 < hi →
      p3Elim U0 V0 N0 D0 p3 = true := by
  intro d
  induction d with
  | zero =>
    intro lo p3 h hlo hpow hpar hhi
    have heq : p3 = lo := by omega
    subst heq
    simp only [allP3ElimOdd, hhi, ↓reduceIte] at h
    exact h
  | succ d ih =>
    intro lo p3 h hlo hpow hpar hhi
    have hnot : ¬ hi ≤ lo := by omega
    simp only [allP3ElimOdd, hnot, ↓reduceIte, Bool.and_eq_true] at h
    by_cases hlt : p3 < lo + 2 ^ (d + 1)
    · exact ih lo p3 h.1 hlo hlt hpar hhi
    · have hpow' : p3 < (lo + 2 ^ (d + 1)) + 2 ^ (d + 1) := by
        have : 2 ^ (d + 1 + 1) = 2 ^ (d + 1) + 2 ^ (d + 1) := by ring
        omega
      have hpar' : (lo + 2 ^ (d + 1)) % 2 = p3 % 2 := by
        have h2 : 2 ^ (d + 1) = 2 * 2 ^ d := by ring
        omega
      exact ih (lo + 2 ^ (d + 1)) p3 h.2 (by omega) hpow' hpar' hhi

private lemma p3_gt_of_lb {m A SA p3 p4 e3 e4 N0 D0 B : ℕ}
    (hm0 : m ≠ 0) (hp3 : p3.Prime) (hp4 : p4.Prime) (he3 : 1 ≤ e3)
    (hm2 : m ^ 2 = A * p3 ^ (2 * e3) * p4 ^ (2 * e4))
    (hsig : sigma 1 (m ^ 2) =
      SA * sigma 1 (p3 ^ (2 * e3)) * sigma 1 (p4 ^ (2 * e4)))
    (heq : 26 * sigma 1 (m ^ 2) = 27 * m ^ 2 - 1)
    (hl0 : N0 * A ≤ D0 * SA)
    (hDpos : 0 < D0 * B ^ 2 * 1)
    (hfail : 27 * (D0 * B ^ 2 * 1) ≤ 26 * (N0 * (B ^ 2 + B + 1) * 1)) :
    B + 1 ≤ p3 := by
  by_contra hlt
  have hle : p3 ≤ B := by omega
  have hl4 : 1 * p4 ^ (2 * e4) ≤ 1 * sigma 1 (p4 ^ (2 * e4)) := by
    simp only [one_mul]
    exact self_le_sigma_one (pow_ne_zero _ hp4.ne_zero)
  exact elim_lower_3 hm0 hm2 hsig heq hl0 (prime_pow_sigma_lower2_le hp3 he3 hle) hl4 hDpos hfail

private lemma p3_lt_of_ub {U0 V0 p3 p4 B : ℕ}
    (hp3 : p3.Prime) (hp4 : p4.Prime)
    (h34 : p3 < p4) (hp3o : p3 % 2 = 1) (hp4o : p4 % 2 = 1)
    (hup : 27 * (V0 * (p3 - 1)) * (p4 - 1) ≤ 26 * (U0 * p3) * p4)
    (hB : 2 ≤ B)
    (hfail : 26 * U0 * B * (B + 2) < 27 * V0 * (B - 1) * (B + 1)) :
    p3 < B := by
  by_contra hge
  have hp3B : B ≤ p3 := by omega
  have hp4B : B + 2 ≤ p4 := by omega
  have r1 : (B - 1) * p3 ≤ B * (p3 - 1) := by
    zify [show 1 ≤ B by omega, hp3.one_le]
    nlinarith
  have r2 : (B + 1) * p4 ≤ (B + 2) * (p4 - 1) := by
    zify [hp4.one_le]
    nlinarith
  have r12 : (B - 1) * (B + 1) * (p3 * p4) ≤ B * (B + 2) * ((p3 - 1) * (p4 - 1)) := by
    have h := Nat.mul_le_mul r1 r2
    linarith only [h]
  have h1 : 27 * V0 * (B - 1) * (B + 1) * (p3 * p4) ≤
      27 * V0 * B * (B + 2) * ((p3 - 1) * (p4 - 1)) := by
    have := Nat.mul_le_mul_left (27 * V0) r12
    linarith only [this]
  have h2 : 27 * V0 * B * (B + 2) * ((p3 - 1) * (p4 - 1)) ≤
      26 * U0 * B * (B + 2) * (p3 * p4) := by
    have := Nat.mul_le_mul_left (B * (B + 2)) hup
    linarith only [this]
  have h3 : 26 * U0 * B * (B + 2) * (p3 * p4) <
      27 * V0 * (B - 1) * (B + 1) * (p3 * p4) :=
    Nat.mul_lt_mul_of_pos_right hfail (Nat.mul_pos hp3.pos hp4.pos)
  linarith only [h1, h2, h3]

private def checkP3Range (U0 V0 N0 D0 p2 : ℕ) : Bool :=
  if decide (27 * D0 ≤ 26 * N0) then true
  else if decide (27 * V0 ≤ 26 * U0) then false
  else
    let g := 27 * D0 - 26 * N0
    let B0 := (26 * N0) / g
    let B_lo := if decide (27 * D0 * (B0 + 1) ^ 2 ≤ 26 * N0 * ((B0 + 1) ^ 2 + (B0 + 1) + 1))
                then B0 + 1 else B0
    let lo0 := max (p2 + 2) (B_lo + 1)
    let lo := if lo0 % 2 == 0 then lo0 + 1 else lo0
    let h := 27 * V0 - 26 * U0
    let hi0 := (52 * U0) / h + 2
    let hi := if decide (26 * U0 * hi0 * (hi0 + 2) < 27 * V0 * (hi0 - 1) * (hi0 + 1))
              then hi0 else hi0 + 1
    (B_lo == 0 || decide (27 * D0 * B_lo ^ 2 ≤ 26 * N0 * (B_lo ^ 2 + B_lo + 1))) &&
    decide (2 ≤ hi) &&
    decide (26 * U0 * hi * (hi + 2) < 27 * V0 * (hi - 1) * (hi + 1)) &&
    decide (hi ≤ lo + 2 ^ 10) &&
    allP3ElimOdd U0 V0 N0 D0 hi 9 lo

private lemma false_of_checkP3Range {m A SA p2 p3 p4 e3 e4 U0 V0 N0 D0 : ℕ}
    (hm0 : m ≠ 0) (hp3 : p3.Prime) (hp4 : p4.Prime)
    (hp2o : p2 % 2 = 1) (hp3o : p3 % 2 = 1) (hp4o : p4 % 2 = 1)
    (h23 : p2 < p3) (h34 : p3 < p4)
    (he3 : 1 ≤ e3) (he4 : 1 ≤ e4)
    (hge2_3 : expGe2Mod p3 = true → 2 ≤ e3)
    (hA : 0 < A) (hU0 : 0 < U0) (hD0 : 0 < D0) (hV0 : V0 ≤ A)
    (hub0 : SA * V0 ≤ A * U0) (hlb0 : N0 * A ≤ D0 * SA)
    (hm2 : m ^ 2 = A * p3 ^ (2 * e3) * p4 ^ (2 * e4))
    (hsig : sigma 1 (m ^ 2) =
      SA * sigma 1 (p3 ^ (2 * e3)) * sigma 1 (p4 ^ (2 * e4)))
    (heq : 26 * sigma 1 (m ^ 2) = 27 * m ^ 2 - 1)
    (hcheck : checkP3Range U0 V0 N0 D0 p2 = true) : False := by
  unfold checkP3Range at hcheck
  by_cases hlb_imm : 27 * D0 ≤ 26 * N0
  · have hl3 : 1 * p3 ^ (2 * e3) ≤ 1 * sigma 1 (p3 ^ (2 * e3)) := by
      simp only [one_mul]; exact self_le_sigma_one (pow_ne_zero _ hp3.ne_zero)
    have hl4 : 1 * p4 ^ (2 * e4) ≤ 1 * sigma 1 (p4 ^ (2 * e4)) := by
      simp only [one_mul]; exact self_le_sigma_one (pow_ne_zero _ hp4.ne_zero)
    exact elim_lower_3 hm0 hm2 hsig heq hlb0 hl3 hl4 (by simpa using hD0) (by simpa using hlb_imm)
  have hlb_imm' : decide (27 * D0 ≤ 26 * N0) = false := decide_eq_false hlb_imm
  rw [hlb_imm'] at hcheck
  simp only [Bool.false_eq_true, ↓reduceIte] at hcheck
  by_cases hub_bad : 27 * V0 ≤ 26 * U0
  · simp [hub_bad] at hcheck
  have hub_bad' : decide (27 * V0 ≤ 26 * U0) = false := decide_eq_false hub_bad
  rw [hub_bad'] at hcheck
  simp only [Bool.false_eq_true, ↓reduceIte] at hcheck
  set g := 27 * D0 - 26 * N0
  set B0 := (26 * N0) / g
  set B_lo := if decide (27 * D0 * (B0 + 1) ^ 2 ≤ 26 * N0 * ((B0 + 1) ^ 2 + (B0 + 1) + 1))
              then B0 + 1 else B0
  set lo0 := max (p2 + 2) (B_lo + 1)
  set lo := if lo0 % 2 == 0 then lo0 + 1 else lo0
  set h := 27 * V0 - 26 * U0
  set hi0 := (52 * U0) / h + 2
  set hi := if decide (26 * U0 * hi0 * (hi0 + 2) < 27 * V0 * (hi0 - 1) * (hi0 + 1))
            then hi0 else hi0 + 1
  simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq] at hcheck
  rcases hcheck with ⟨⟨⟨⟨hBlo, hhi2⟩, hfail_hi⟩, hcov⟩, hall⟩
  have hB_le : B_lo + 1 ≤ p3 := by
    by_cases hBpos : 0 < B_lo
    · rcases hBlo with hB0 | hBfail
      · omega
      · have hDpos : 0 < D0 * B_lo ^ 2 * 1 := by
          simpa using Nat.mul_pos hD0 (pow_pos hBpos 2)
        exact p3_gt_of_lb hm0 hp3 hp4 he3 hm2 hsig heq hlb0 hDpos (by linarith only [hBfail])
    · have := hp3.one_le; omega
  have hp2_le : p2 + 2 ≤ p3 := by omega
  have hlo0_le : lo0 ≤ p3 := max_le hp2_le hB_le
  have hlo_le : lo ≤ p3 := by
    dsimp only [lo]
    split_ifs with hev
    · simp only [beq_iff_eq] at hev; omega
    · exact hlo0_le
  have hlo_odd : lo % 2 = 1 := by
    dsimp only [lo]
    split_ifs with hev
    · simp only [beq_iff_eq] at hev; omega
    · simp only [beq_iff_eq] at hev; omega
  have hup_gen : 27 * (V0 * (p3 - 1)) * (p4 - 1) ≤ 26 * (U0 * p3) * p4 :=
    upper_ratio_3 hm0 hp3 hp4 he4 hA hU0 hV0 hp3.pos (sub_one_le_pow hp3 (by omega))
      hm2 hsig heq hub0 (sigma_prime_pow_mul_sub_le p3 (2 * e3) hp3)
  have hhi_p3 := p3_lt_of_ub hp3 hp4 h34 hp3o hp4o hup_gen hhi2 hfail_hi
  have helim := p3Elim_of_allP3ElimOdd 9 lo p3 hall hlo_le
    (lt_of_lt_of_le hhi_p3 hcov) (by omega) hhi_p3
  exact false_of_p3Elim hm0 hp3 hp4 hp4o he3 he4 hge2_3 hA hU0 hD0 hV0 hub0 hlb0 hm2 hsig heq helim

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

private def p2Elim (U1 V1 N1 D1 p2 : ℕ) : Bool :=
  if hasSmallDiv p2 p2SmallDivs then true
  else
    let s1 := p2 ^ 2 + p2 + 1
    let k1 := p2 ^ 2
    if checkP3Range (U1 * p2) (V1 * (p2 - 1)) (N1 * s1) (D1 * k1) p2 then true
    else if !(expGe2Mod p2 || checkP3Range (U1 * s1) (V1 * k1) (N1 * s1) (D1 * k1) p2) then false
    else
      let s2 := p2 ^ 4 + p2 ^ 3 + p2 ^ 2 + p2 + 1
      let k2 := p2 ^ 4
      if checkP3Range (U1 * p2) (V1 * (p2 - 1)) (N1 * s2) (D1 * k2) p2 then true
      else
        let s3 := p2 ^ 6 + p2 ^ 5 + p2 ^ 4 + p2 ^ 3 + p2 ^ 2 + p2 + 1
        let k3 := p2 ^ 6
        checkP3Range (U1 * s2) (V1 * k2) (N1 * s2) (D1 * k2) p2 &&
        checkP3Range (U1 * p2) (V1 * (p2 - 1)) (N1 * s3) (D1 * k3) p2

private lemma false_of_p2Elim {m p1 p2 p3 p4 e1 e2 e3 e4 U1 V1 N1 D1 : ℕ}
    (hm0 : m ≠ 0) (hp1 : p1.Prime) (hp2 : p2.Prime) (hp3 : p3.Prime) (hp4 : p4.Prime)
    (hp2o : p2 % 2 = 1) (hp3o : p3 % 2 = 1) (hp4o : p4 % 2 = 1)
    (h23 : p2 < p3) (h34 : p3 < p4)
    (he2 : 1 ≤ e2) (he3 : 1 ≤ e3) (he4 : 1 ≤ e4)
    (hge2_2 : expGe2Mod p2 = true → 2 ≤ e2)
    (hge2_3 : expGe2Mod p3 = true → 2 ≤ e3)
    (hU1 : 0 < U1) (hD1 : 0 < D1) (hV1 : V1 ≤ p1 ^ (2 * e1))
    (hub1 : sigma 1 (p1 ^ (2 * e1)) * V1 ≤ p1 ^ (2 * e1) * U1)
    (hlb1 : N1 * p1 ^ (2 * e1) ≤ D1 * sigma 1 (p1 ^ (2 * e1)))
    (hm2 : m ^ 2 = (p1 ^ (2 * e1) * p2 ^ (2 * e2)) * p3 ^ (2 * e3) * p4 ^ (2 * e4))
    (hsig : sigma 1 (m ^ 2) =
      (sigma 1 (p1 ^ (2 * e1)) * sigma 1 (p2 ^ (2 * e2))) *
      sigma 1 (p3 ^ (2 * e3)) * sigma 1 (p4 ^ (2 * e4)))
    (heq : 26 * sigma 1 (m ^ 2) = 27 * m ^ 2 - 1)
    (hcheck : p2Elim U1 V1 N1 D1 p2 = true) : False := by
  unfold p2Elim at hcheck
  by_cases hdiv2 : hasSmallDiv p2 p2SmallDivs = true
  · exact absurd hp2 (not_prime_of_hasSmallDiv hdiv2 p2SmallDivs_ge2)
  have hdiv2' : hasSmallDiv p2 p2SmallDivs = false := Bool.eq_false_iff.mpr hdiv2
  rw [hdiv2'] at hcheck
  simp only [Bool.false_eq_true, ↓reduceIte] at hcheck
  have hA : 0 < p1 ^ (2 * e1) * p2 ^ (2 * e2) :=
    Nat.mul_pos (pow_pos hp1.pos _) (pow_pos hp2.pos _)
  have hub2_gen : sigma 1 (p2 ^ (2 * e2)) * (p2 - 1) ≤ p2 ^ (2 * e2) * p2 :=
    sigma_prime_pow_mul_sub_le p2 (2 * e2) hp2
  have hV2_gen : p2 - 1 ≤ p2 ^ (2 * e2) := sub_one_le_pow hp2 (by omega)
  have hlb2_1 := prime_pow_sigma_lower2 hp2 he2
  by_cases hfast1 : checkP3Range (U1 * p2) (V1 * (p2 - 1))
      (N1 * (p2 ^ 2 + p2 + 1)) (D1 * p2 ^ 2) p2 = true
  · exact false_of_checkP3Range hm0 hp3 hp4 hp2o hp3o hp4o h23 h34 he3 he4 hge2_3 hA
      (Nat.mul_pos hU1 hp2.pos) (Nat.mul_pos hD1 (pow_pos hp2.pos 2))
      (Nat.mul_le_mul hV1 hV2_gen) (mul_ub hub1 hub2_gen) (mul_lb hlb1 hlb2_1)
      hm2 hsig heq hfast1
  have hfast1' : checkP3Range (U1 * p2) (V1 * (p2 - 1))
      (N1 * (p2 ^ 2 + p2 + 1)) (D1 * p2 ^ 2) p2 = false := Bool.eq_false_iff.mpr hfast1
  simp only [hfast1', Bool.false_eq_true, ↓reduceIte] at hcheck
  have hcond1 : (expGe2Mod p2 || checkP3Range (U1 * (p2 ^ 2 + p2 + 1)) (V1 * p2 ^ 2)
      (N1 * (p2 ^ 2 + p2 + 1)) (D1 * p2 ^ 2) p2) = true := by
    by_contra hf
    simp only [Bool.not_eq_true] at hf
    simp [hf] at hcheck
  simp only [hcond1, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hcheck
  by_cases he2_1 : e2 = 1
  · simp only [Bool.or_eq_true] at hcond1
    rcases hcond1 with hmod | hchk1
    · have := hge2_2 hmod; omega
    · exact false_of_checkP3Range hm0 hp3 hp4 hp2o hp3o hp4o h23 h34 he3 he4 hge2_3 hA
        (Nat.mul_pos hU1 (by positivity)) (Nat.mul_pos hD1 (pow_pos hp2.pos 2))
        (Nat.mul_le_mul hV1 (by rw [he2_1])) (mul_ub hub1 (prime_pow_sigma_ub1 hp2 he2_1))
        (mul_lb hlb1 hlb2_1) hm2 hsig heq hchk1
  · have he2_2 : 2 ≤ e2 := by omega
    have hlb2_2 := prime_pow_sigma_lower4 hp2 he2_2
    by_cases hfast2 : checkP3Range (U1 * p2) (V1 * (p2 - 1))
        (N1 * (p2 ^ 4 + p2 ^ 3 + p2 ^ 2 + p2 + 1)) (D1 * p2 ^ 4) p2 = true
    · exact false_of_checkP3Range hm0 hp3 hp4 hp2o hp3o hp4o h23 h34 he3 he4 hge2_3 hA
        (Nat.mul_pos hU1 hp2.pos) (Nat.mul_pos hD1 (pow_pos hp2.pos 4))
        (Nat.mul_le_mul hV1 hV2_gen) (mul_ub hub1 hub2_gen) (mul_lb hlb1 hlb2_2)
        hm2 hsig heq hfast2
    have hfast2' : checkP3Range (U1 * p2) (V1 * (p2 - 1))
        (N1 * (p2 ^ 4 + p2 ^ 3 + p2 ^ 2 + p2 + 1)) (D1 * p2 ^ 4) p2 = false :=
      Bool.eq_false_iff.mpr hfast2
    simp only [hfast2', Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true] at hcheck
    by_cases he2_eq2 : e2 = 2
    · exact false_of_checkP3Range hm0 hp3 hp4 hp2o hp3o hp4o h23 h34 he3 he4 hge2_3 hA
        (Nat.mul_pos hU1 (by positivity)) (Nat.mul_pos hD1 (pow_pos hp2.pos 4))
        (Nat.mul_le_mul hV1 (by rw [he2_eq2])) (mul_ub hub1 (prime_pow_sigma_ub2 hp2 he2_eq2))
        (mul_lb hlb1 hlb2_2) hm2 hsig heq hcheck.1
    · have he2_3 : 3 ≤ e2 := by omega
      have hlb2_3 := prime_pow_sigma_lower6 hp2 he2_3
      exact false_of_checkP3Range hm0 hp3 hp4 hp2o hp3o hp4o h23 h34 he3 he4 hge2_3 hA
        (Nat.mul_pos hU1 hp2.pos) (Nat.mul_pos hD1 (pow_pos hp2.pos 6))
        (Nat.mul_le_mul hV1 hV2_gen) (mul_ub hub1 hub2_gen) (mul_lb hlb1 hlb2_3)
        hm2 hsig heq hcheck.2

private def allP2ElimOdd (U1 V1 N1 D1 hi : ℕ) : ℕ → ℕ → Bool
  | 0, lo => if lo < hi then p2Elim U1 V1 N1 D1 lo else true
  | d + 1, lo =>
    if hi ≤ lo then true
    else allP2ElimOdd U1 V1 N1 D1 hi d lo &&
      allP2ElimOdd U1 V1 N1 D1 hi d (lo + 2 ^ (d + 1))

private lemma p2Elim_of_allP2ElimOdd {U1 V1 N1 D1 hi : ℕ} :
    ∀ (d lo p2 : ℕ), allP2ElimOdd U1 V1 N1 D1 hi d lo = true →
      lo ≤ p2 → p2 < lo + 2 ^ (d + 1) → lo % 2 = p2 % 2 → p2 < hi →
      p2Elim U1 V1 N1 D1 p2 = true := by
  intro d
  induction d with
  | zero =>
    intro lo p2 h hlo hpow hpar hhi
    have heq : p2 = lo := by omega
    subst heq
    simp only [allP2ElimOdd, hhi, ↓reduceIte] at h
    exact h
  | succ d ih =>
    intro lo p2 h hlo hpow hpar hhi
    have hnot : ¬ hi ≤ lo := by omega
    simp only [allP2ElimOdd, hnot, ↓reduceIte, Bool.and_eq_true] at h
    by_cases hlt : p2 < lo + 2 ^ (d + 1)
    · exact ih lo p2 h.1 hlo hlt hpar hhi
    · have hpow' : p2 < (lo + 2 ^ (d + 1)) + 2 ^ (d + 1) := by
        have : 2 ^ (d + 1 + 1) = 2 ^ (d + 1) + 2 ^ (d + 1) := by ring
        omega
      have hpar' : (lo + 2 ^ (d + 1)) % 2 = p2 % 2 := by
        have h2 : 2 ^ (d + 1) = 2 * 2 ^ d := by ring
        omega
      exact ih (lo + 2 ^ (d + 1)) p2 h.2 (by omega) hpow' hpar' hhi

private lemma factor_m4 {m p1 p2 p3 p4 : ℕ} (hm0 : m ≠ 0)
    (hp1 : p1.Prime) (hp2 : p2.Prime) (hp3 : p3.Prime) (hp4 : p4.Prime)
    (h12 : p1 < p2) (h23 : p2 < p3) (h34 : p3 < p4)
    (hpf : m.primeFactors = {p1, p2, p3, p4}) :
    m ^ 2 = (p1 ^ (2 * m.factorization p1) * p2 ^ (2 * m.factorization p2)) *
      p3 ^ (2 * m.factorization p3) * p4 ^ (2 * m.factorization p4) ∧
    sigma 1 (m ^ 2) =
      (sigma 1 (p1 ^ (2 * m.factorization p1)) * sigma 1 (p2 ^ (2 * m.factorization p2))) *
      sigma 1 (p3 ^ (2 * m.factorization p3)) * sigma 1 (p4 ^ (2 * m.factorization p4)) := by
  have hm_eq : m = p1 ^ m.factorization p1 * p2 ^ m.factorization p2 *
      p3 ^ m.factorization p3 * p4 ^ m.factorization p4 := by
    have hfac : m = ∏ p ∈ m.primeFactors, p ^ m.factorization p :=
      (Nat.prod_factorization_pow_eq_self hm0).symm
    have hn1 : p1 ∉ ({p2, p3, p4} : Finset ℕ) := by simp; omega
    have hn2 : p2 ∉ ({p3, p4} : Finset ℕ) := by simp; omega
    have hn3 : p3 ∉ ({p4} : Finset ℕ) := by simp; omega
    rw [hpf, Finset.prod_insert hn1, Finset.prod_insert hn2, Finset.prod_insert hn3, Finset.prod_singleton] at hfac
    simpa [mul_assoc] using hfac
  have hmsq : m ^ 2 = (p1 ^ (2 * m.factorization p1) * p2 ^ (2 * m.factorization p2)) *
      p3 ^ (2 * m.factorization p3) * p4 ^ (2 * m.factorization p4) := by
    conv_lhs => rw [hm_eq]
    simp only [mul_pow, ← pow_mul, mul_comm _ 2, mul_assoc]
  have hcop : ∀ {a b : ℕ}, a.Prime → b.Prime → a < b → ∀ x y, Nat.Coprime (a ^ x) (b ^ y) :=
    fun ha hb hlt x y => ((ha.coprime_iff_not_dvd.mpr
      (fun hd => by have := (Nat.prime_dvd_prime_iff_eq ha hb).mp hd; omega)).pow x y)
  have h13 : p1 < p3 := h12.trans h23
  have h14 : p1 < p4 := h13.trans h34
  have h24 : p2 < p4 := h23.trans h34
  have c1 : Nat.Coprime (p1 ^ (2 * m.factorization p1))
      (p2 ^ (2 * m.factorization p2) * p3 ^ (2 * m.factorization p3) * p4 ^ (2 * m.factorization p4)) :=
    Nat.Coprime.mul_right (Nat.Coprime.mul_right (hcop hp1 hp2 h12 _ _) (hcop hp1 hp3 h13 _ _)) (hcop hp1 hp4 h14 _ _)
  have c2 : Nat.Coprime (p2 ^ (2 * m.factorization p2))
      (p3 ^ (2 * m.factorization p3) * p4 ^ (2 * m.factorization p4)) :=
    Nat.Coprime.mul_right (hcop hp2 hp3 h23 _ _) (hcop hp2 hp4 h24 _ _)
  have c3 : Nat.Coprime (p3 ^ (2 * m.factorization p3)) (p4 ^ (2 * m.factorization p4)) :=
    hcop hp3 hp4 h34 _ _
  refine ⟨hmsq, ?_⟩
  rw [hmsq]
  simp only [mul_assoc]
  rw [isMultiplicative_sigma.map_mul_of_coprime (by simpa [mul_assoc] using c1),
    isMultiplicative_sigma.map_mul_of_coprime (by simpa [mul_assoc] using c2),
    isMultiplicative_sigma.map_mul_of_coprime c3]

private lemma omega4_decompose {m : ℕ} (hcard : m.primeFactors.card = 4) :
    ∃ p1 p2 p3 p4 : ℕ,
      p1 < p2 ∧ p2 < p3 ∧ p3 < p4 ∧
      p1.Prime ∧ p2.Prime ∧ p3.Prime ∧ p4.Prime ∧
      p1 ∣ m ∧ p2 ∣ m ∧ p3 ∣ m ∧ p4 ∣ m ∧
      m.primeFactors = ({p1, p2, p3, p4} : Finset ℕ) := by
  set L := m.primeFactors.sort (· ≤ ·)
  have hlen : L.length = 4 := by rw [Finset.length_sort, hcard]
  have hnd0 : L.Nodup := m.primeFactors.sort_nodup (· ≤ ·)
  have hsorted : L.Pairwise (· ≤ ·) := m.primeFactors.pairwise_sort (· ≤ ·)
  rcases hL : L with _ | ⟨p1, _ | ⟨p2, _ | ⟨p3, _ | ⟨p4, t⟩⟩⟩⟩
  · simp [hL] at hlen
  · simp [hL] at hlen
  · simp [hL] at hlen
  · simp [hL] at hlen
  · have ht : t = [] := by
      rw [hL] at hlen; simp only [List.length_cons] at hlen
      exact List.length_eq_zero_iff.mp (by omega)
    subst ht
    rw [hL] at hnd0 hsorted
    have h12 : p1 < p2 := lt_of_le_of_ne ((List.pairwise_cons.mp hsorted).1 p2 (by simp))
      (fun h => (List.nodup_cons.mp hnd0).1 (by simp [h]))
    have h23 : p2 < p3 := lt_of_le_of_ne
      ((List.pairwise_cons.mp (List.pairwise_cons.mp hsorted).2).1 p3 (by simp))
      (fun h => (List.nodup_cons.mp (List.nodup_cons.mp hnd0).2).1 (by simp [h]))
    have h34 : p3 < p4 := lt_of_le_of_ne
      ((List.pairwise_cons.mp (List.pairwise_cons.mp (List.pairwise_cons.mp hsorted).2).2).1 p4 (by simp))
      (fun h => (List.nodup_cons.mp (List.nodup_cons.mp (List.nodup_cons.mp hnd0).2).2).1 (by simp [h]))
    have hmem : ∀ q, q ∈ ({p1, p2, p3, p4} : Finset ℕ) ↔ q ∈ m.primeFactors := by
      intro q
      have hs : q ∈ m.primeFactors ↔ q ∈ [p1, p2, p3, p4] := by
        rw [← hL, Finset.mem_sort (r := (· ≤ ·))]
      rw [hs]; simp [Finset.mem_insert, eq_comm]
    have hpf_eq : m.primeFactors = ({p1, p2, p3, p4} : Finset ℕ) :=
      Finset.ext fun q => (hmem q).symm
    have hpr : ∀ q ∈ ({p1, p2, p3, p4} : Finset ℕ), q.Prime ∧ q ∣ m := fun q hq =>
      ⟨Nat.prime_of_mem_primeFactors ((hmem q).mp hq),
       Nat.dvd_of_mem_primeFactors ((hmem q).mp hq)⟩
    have h1 := hpr p1 (by simp); have h2 := hpr p2 (by simp)
    have h3 := hpr p3 (by simp); have h4 := hpr p4 (by simp)
    exact ⟨p1, p2, p3, p4, h12, h23, h34,
      h1.1, h2.1, h3.1, h4.1, h1.2, h2.2, h3.2, h4.2, hpf_eq⟩

private lemma p2_lt_185 {m p2 p3 p4 e1 e2 e3 e4 : ℕ}
    (hm0 : m ≠ 0) (hp1 : Nat.Prime 47) (hp2 : p2.Prime) (hp3 : p3.Prime) (hp4 : p4.Prime)
    (hp2o : p2 % 2 = 1) (hp3o : p3 % 2 = 1) (hp4o : p4 % 2 = 1)
    (h23 : p2 < p3) (h34 : p3 < p4)
    (he1 : 1 ≤ e1) (he2 : 1 ≤ e2) (he3 : 1 ≤ e3) (he4 : 1 ≤ e4)
    (hm2 : m ^ 2 = (47 ^ (2 * e1) * p2 ^ (2 * e2)) * p3 ^ (2 * e3) * p4 ^ (2 * e4))
    (hsig : sigma 1 (m ^ 2) =
      (sigma 1 (47 ^ (2 * e1)) * sigma 1 (p2 ^ (2 * e2))) *
      sigma 1 (p3 ^ (2 * e3)) * sigma 1 (p4 ^ (2 * e4)))
    (heq : 26 * sigma 1 (m ^ 2) = 27 * m ^ 2 - 1) : p2 < 185 := by
  have hub1 := sigma_prime_pow_mul_sub_le 47 (2 * e1) hp1
  have hub2 := sigma_prime_pow_mul_sub_le p2 (2 * e2) hp2
  have hub3 := sigma_prime_pow_mul_sub_le p3 (2 * e3) hp3
  have hlt4 := sigma_prime_pow_mul_sub_lt p4 (2 * e4) hp4
  have h123 : (sigma 1 (47 ^ (2 * e1)) * 46) * (sigma 1 (p2 ^ (2 * e2)) * (p2 - 1)) *
      (sigma 1 (p3 ^ (2 * e3)) * (p3 - 1)) ≤
      (47 ^ (2 * e1) * 47) * (p2 ^ (2 * e2) * p2) * (p3 ^ (2 * e3) * p3) :=
    Nat.mul_le_mul (Nat.mul_le_mul hub1 hub2) hub3
  have hpos123 : 0 < (47 ^ (2 * e1) * 47) * (p2 ^ (2 * e2) * p2) * (p3 ^ (2 * e3) * p3) :=
    Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (pow_pos hp1.pos _) hp1.pos)
      (Nat.mul_pos (pow_pos hp2.pos _) hp2.pos)) (Nat.mul_pos (pow_pos hp3.pos _) hp3.pos)
  have hstrict : sigma 1 (m ^ 2) * (46 * (p2 - 1) * (p3 - 1) * (p4 - 1)) <
      m ^ 2 * (47 * p2 * p3 * p4) := by
    calc sigma 1 (m ^ 2) * (46 * (p2 - 1) * (p3 - 1) * (p4 - 1))
        = ((sigma 1 (47 ^ (2 * e1)) * 46) * (sigma 1 (p2 ^ (2 * e2)) * (p2 - 1)) *
            (sigma 1 (p3 ^ (2 * e3)) * (p3 - 1))) *
            (sigma 1 (p4 ^ (2 * e4)) * (p4 - 1)) := by rw [hsig]; ring
      _ ≤ ((47 ^ (2 * e1) * 47) * (p2 ^ (2 * e2) * p2) * (p3 ^ (2 * e3) * p3)) *
            (sigma 1 (p4 ^ (2 * e4)) * (p4 - 1)) := Nat.mul_le_mul_right _ h123
      _ < ((47 ^ (2 * e1) * 47) * (p2 ^ (2 * e2) * p2) * (p3 ^ (2 * e3) * p3)) *
            (p4 ^ (2 * e4) * p4) := Nat.mul_lt_mul_of_pos_left hlt4 hpos123
      _ = m ^ 2 * (47 * p2 * p3 * p4) := by rw [hm2]; ring
  have hMlt : 46 * (p2 - 1) * (p3 - 1) * (p4 - 1) < m ^ 2 := by
    have h1 := sub_one_le_pow hp1 (show 1 ≤ 2 * e1 by omega)
    have h2 := sub_one_le_pow hp2 (show 1 ≤ 2 * e2 by omega)
    have h3 := sub_one_le_pow hp3 (show 1 ≤ 2 * e3 by omega)
    have h4 := sub_one_lt_pow hp4 (show 1 ≤ 2 * e4 by omega)
    have h123' : 46 * (p2 - 1) * (p3 - 1) ≤ 47 ^ (2 * e1) * p2 ^ (2 * e2) * p3 ^ (2 * e3) :=
      Nat.mul_le_mul (Nat.mul_le_mul h1 h2) h3
    have hpos' : 0 < 47 ^ (2 * e1) * p2 ^ (2 * e2) * p3 ^ (2 * e3) :=
      Nat.mul_pos (Nat.mul_pos (pow_pos hp1.pos _) (pow_pos hp2.pos _)) (pow_pos hp3.pos _)
    calc 46 * (p2 - 1) * (p3 - 1) * (p4 - 1)
        ≤ (47 ^ (2 * e1) * p2 ^ (2 * e2) * p3 ^ (2 * e3)) * (p4 - 1) := Nat.mul_le_mul_right _ h123'
      _ < (47 ^ (2 * e1) * p2 ^ (2 * e2) * p3 ^ (2 * e3)) * p4 ^ (2 * e4) :=
          Nat.mul_lt_mul_of_pos_left h4 hpos'
      _ = m ^ 2 := by rw [hm2]
  have hup := upper_ratio_of_strict hm0 heq hMlt hstrict
  by_contra hge
  have hp2_ge : 185 ≤ p2 := by omega
  have hp3_ge : 187 ≤ p3 := by omega
  have hp4_ge : 189 ≤ p4 := by omega
  have r2 : 184 * p2 ≤ 185 * (p2 - 1) := by omega
  have r3 : 186 * p3 ≤ 187 * (p3 - 1) := by omega
  have r4 : 188 * p4 ≤ 189 * (p4 - 1) := by omega
  have r234 : (184 * 186 * 188) * (p2 * p3 * p4) ≤
      (185 * 187 * 189) * ((p2 - 1) * (p3 - 1) * (p4 - 1)) := by
    calc (184 * 186 * 188) * (p2 * p3 * p4)
        = (184 * p2) * (186 * p3) * (188 * p4) := by ring
      _ ≤ (185 * (p2 - 1)) * (187 * (p3 - 1)) * (189 * (p4 - 1)) :=
          Nat.mul_le_mul (Nat.mul_le_mul r2 r3) r4
      _ = (185 * 187 * 189) * ((p2 - 1) * (p3 - 1) * (p4 - 1)) := by ring
  have h1 : 27 * 46 * (184 * 186 * 188) * (p2 * p3 * p4) ≤
      27 * 46 * (185 * 187 * 189) * ((p2 - 1) * (p3 - 1) * (p4 - 1)) := by
    calc 27 * 46 * (184 * 186 * 188) * (p2 * p3 * p4)
        = (27 * 46) * ((184 * 186 * 188) * (p2 * p3 * p4)) := by ring
      _ ≤ (27 * 46) * ((185 * 187 * 189) * ((p2 - 1) * (p3 - 1) * (p4 - 1))) :=
          Nat.mul_le_mul_left _ r234
      _ = 27 * 46 * (185 * 187 * 189) * ((p2 - 1) * (p3 - 1) * (p4 - 1)) := by ring
  have h2 : 27 * 46 * (185 * 187 * 189) * ((p2 - 1) * (p3 - 1) * (p4 - 1)) ≤
      26 * 47 * (185 * 187 * 189) * (p2 * p3 * p4) := by
    calc 27 * 46 * (185 * 187 * 189) * ((p2 - 1) * (p3 - 1) * (p4 - 1))
        = (185 * 187 * 189) * (27 * (46 * (p2 - 1) * (p3 - 1) * (p4 - 1))) := by ring
      _ ≤ (185 * 187 * 189) * (26 * (47 * p2 * p3 * p4)) := Nat.mul_le_mul_left _ hup
      _ = 26 * 47 * (185 * 187 * 189) * (p2 * p3 * p4) := by ring
  have h3 : 26 * 47 * (185 * 187 * 189) * (p2 * p3 * p4) <
      27 * 46 * (184 * 186 * 188) * (p2 * p3 * p4) :=
    Nat.mul_lt_mul_of_pos_right (by norm_num) (Nat.mul_pos (Nat.mul_pos hp2.pos hp3.pos) hp4.pos)
  exact Nat.lt_irrefl _ (lt_of_le_of_lt (h1.trans h2) h3)

private lemma hall_47_1 : allP2ElimOdd 2257 2209 2257 2209 185 6 63 = true := by decide

private lemma hall_47_3 :
    allP2ElimOdd 47 46 11013546097 10779215329 185 6 63 = true := by decide

theorem OMA.solution : OMA.R_mo_235576_R3_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.H1 := by
  intro m hodd hc4 hge47 h47d hm3 hm7 _hs_e
    _hs3 _hs5 _hs7 _hs17 _hs19 _hs29 hs31 _hs41 _hs43 _hs53 _hs67 _h13 _h4 heq_raw
  have hm0 : m ≠ 0 := by rintro rfl; simp at hodd
  have hm1 : 1 ≤ m ^ 2 := Nat.one_le_pow 2 m (Nat.pos_of_ne_zero hm0)
  have h27m : 1 ≤ 27 * m ^ 2 := by omega
  have hsig_ge : m ^ 2 ≤ sigma 1 (m ^ 2) := self_le_sigma_one (pow_ne_zero 2 hm0)
  have heq : 26 * sigma 1 (m ^ 2) = 27 * m ^ 2 - 1 := by
    zify [hm1, h27m, hsig_ge] at heq_raw ⊢
    linarith only [heq_raw]
  obtain ⟨p1, p2, p3, p4, h12, h23, h34, hp1, hp2, hp3, hp4, h1d, h2d, h3d, h4d, hpf⟩ :=
    omega4_decompose hc4
  have hodd_p : ∀ {p : ℕ}, p.Prime → p ∣ m → p % 2 = 1 := fun hp hd =>
    Nat.odd_iff.mp (Odd.of_dvd_nat hodd hd)
  have hp2_o := hodd_p hp2 h2d
  have hp3_o := hodd_p hp3 h3d
  have hp4_o := hodd_p hp4 h4d
  have hp1_eq : p1 = 47 := by
    have hmem : 47 ∈ m.primeFactors := Nat.mem_primeFactors.mpr ⟨by norm_num, h47d, hm0⟩
    rw [hpf] at hmem; simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
    have hle : p1 ≤ 47 := by rcases hmem with rfl | rfl | rfl | rfl <;> omega
    have hge : 47 ≤ p1 := hge47 p1 hp1 h1d
    omega
  subst hp1_eq
  have ⟨hm2, hsig⟩ := factor_m4 hm0 hp1 hp2 hp3 hp4 h12 h23 h34 hpf
  have he1_1 : 1 ≤ m.factorization 47 :=
    Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp (Nat.mem_primeFactors.mpr ⟨hp1, h1d, hm0⟩))
  have he2_1 : 1 ≤ m.factorization p2 :=
    Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp (Nat.mem_primeFactors.mpr ⟨hp2, h2d, hm0⟩))
  have he3_1 : 1 ≤ m.factorization p3 :=
    Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp (Nat.mem_primeFactors.mpr ⟨hp3, h3d, hm0⟩))
  have he4_1 : 1 ≤ m.factorization p4 :=
    Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp (Nat.mem_primeFactors.mpr ⟨hp4, h4d, hm0⟩))
  have hge2_of_mod : ∀ {p : ℕ}, p.Prime → p ∣ m → expGe2Mod p = true → 2 ≤ m.factorization p := by
    intro p hp hd hmod
    simp only [expGe2Mod, Bool.or_eq_true, beq_iff_eq] at hmod
    have hsq : p ^ 2 ∣ m := by
      rcases hmod with (h3 | h72) | h74
      · exact hm3 p hp hd h3
      · exact hm7 p hp hd (Or.inl h72)
      · exact hm7 p hp hd (Or.inr h74)
    exact (hp.pow_dvd_iff_le_factorization hm0).mp hsq
  have hp2_ge63 : 63 ≤ p2 := by
    by_contra hlt
    have hle : p2 ≤ 62 := by omega
    have hl1 := prime_pow_sigma_lower2 hp1 he1_1
    have hl2 := prime_pow_sigma_lower2_le hp2 he2_1 hle
    have hl3 : 1 * p3 ^ (2 * m.factorization p3) ≤ 1 * sigma 1 (p3 ^ (2 * m.factorization p3)) := by
      simp only [one_mul]; exact self_le_sigma_one (pow_ne_zero _ hp3.ne_zero)
    have hl4 : 1 * p4 ^ (2 * m.factorization p4) ≤ 1 * sigma 1 (p4 ^ (2 * m.factorization p4)) := by
      simp only [one_mul]; exact self_le_sigma_one (pow_ne_zero _ hp4.ne_zero)
    exact elim_lower_3 hm0 hm2 hsig heq (mul_lb hl1 hl2) hl3 hl4 (by norm_num) (by norm_num)
  have hp2_lt185 := p2_lt_185 hm0 hp1 hp2 hp3 hp4 hp2_o hp3_o hp4_o h23 h34
    he1_1 he2_1 he3_1 he4_1 hm2 hsig heq
  by_cases he1_eq1 : m.factorization 47 = 1
  · have hub1 : sigma 1 (47 ^ (2 * m.factorization 47)) * 2209 ≤
        47 ^ (2 * m.factorization 47) * 2257 := by
      simpa using prime_pow_sigma_ub1 hp1 he1_eq1
    have hlb1 : 2257 * 47 ^ (2 * m.factorization 47) ≤
        2209 * sigma 1 (47 ^ (2 * m.factorization 47)) := by
      simpa using prime_pow_sigma_lower2 hp1 he1_1
    have hV1 : 2209 ≤ 47 ^ (2 * m.factorization 47) := by rw [he1_eq1]; norm_num
    have hchk := p2Elim_of_allP2ElimOdd 6 63 p2 hall_47_1 hp2_ge63 (by omega) (by omega) hp2_lt185
    exact false_of_p2Elim hm0 hp1 hp2 hp3 hp4 hp2_o hp3_o hp4_o h23 h34 he2_1 he3_1 he4_1
      (hge2_of_mod hp2 h2d) (hge2_of_mod hp3 h3d) (by decide) (by decide) hV1 hub1 hlb1
      hm2 hsig heq hchk
  · have he1_2 : 2 ≤ m.factorization 47 := by omega
    have hd1 : sigma 1 (47 ^ (2 * m.factorization 47)) ∣ sigma 1 (m ^ 2) := by
      rw [hsig]
      exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_right _ _) _) _
    have he1_3 : 3 ≤ m.factorization 47 := force_exp_succ hp1 he1_2 hd1 hs31
      (v := 4985761) (by norm_num) ⟨160831, by norm_num⟩
    have hub1 : sigma 1 (47 ^ (2 * m.factorization 47)) * 46 ≤
        47 ^ (2 * m.factorization 47) * 47 :=
      sigma_prime_pow_mul_sub_le 47 (2 * m.factorization 47) hp1
    have hlb1 : 11013546097 * 47 ^ (2 * m.factorization 47) ≤
        10779215329 * sigma 1 (47 ^ (2 * m.factorization 47)) := by
      simpa using prime_pow_sigma_lb hp1 he1_3 (v := 11013546097) (by norm_num)
    have hV1 : 46 ≤ 47 ^ (2 * m.factorization 47) := sub_one_le_pow hp1 (by omega)
    have hchk := p2Elim_of_allP2ElimOdd 6 63 p2 hall_47_3 hp2_ge63 (by omega) (by omega) hp2_lt185
    exact false_of_p2Elim hm0 hp1 hp2 hp3 hp4 hp2_o hp3_o hp4_o h23 h34 he2_1 he3_1 he4_1
      (hge2_of_mod hp2 h2d) (hge2_of_mod hp3 h3d) (by decide) (by decide) hV1 hub1 hlb1
      hm2 hsig heq hchk

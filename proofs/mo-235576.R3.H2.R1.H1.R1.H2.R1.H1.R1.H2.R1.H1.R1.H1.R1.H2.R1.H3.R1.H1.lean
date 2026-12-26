import OMAReductions.R_mo_235576_R3_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1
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

private lemma prime_pow_sigma_ub_one {p e : ℕ} (hp : p.Prime) (he : e = 1) :
    sigma 1 (p ^ (2 * e)) * p ^ 2 ≤ p ^ (2 * e) * (p ^ 2 + p + 1) := by
  refine prime_pow_sigma_ub_exact hp he ?_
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

private lemma elim_lower_prefix {m B0 S0 p3 p4 e3 e4 L0 D0 L3 D3 L4 D4 : ℕ}
    (hm0 : m ≠ 0)
    (hm2 : m ^ 2 = B0 * p3 ^ (2 * e3) * p4 ^ (2 * e4))
    (hsig : sigma 1 (m ^ 2) = S0 * sigma 1 (p3 ^ (2 * e3)) * sigma 1 (p4 ^ (2 * e4)))
    (heq : 26 * sigma 1 (m ^ 2) = 27 * m ^ 2 - 1)
    (hl0 : L0 * B0 ≤ D0 * S0)
    (hl3 : L3 * p3 ^ (2 * e3) ≤ D3 * sigma 1 (p3 ^ (2 * e3)))
    (hl4 : L4 * p4 ^ (2 * e4) ≤ D4 * sigma 1 (p4 ^ (2 * e4)))
    (hDpos : 0 < D0 * D3 * D4)
    (hbig : 27 * (D0 * D3 * D4) ≤ 26 * (L0 * L3 * L4)) : False := by
  have hm2_pos : 0 < m ^ 2 := pow_pos (Nat.pos_of_ne_zero hm0) 2
  have h123 : (L0 * B0) * (L3 * p3 ^ (2 * e3)) * (L4 * p4 ^ (2 * e4)) ≤
      (D0 * S0) * (D3 * sigma 1 (p3 ^ (2 * e3))) * (D4 * sigma 1 (p4 ^ (2 * e4))) :=
    Nat.mul_le_mul (Nat.mul_le_mul hl0 hl3) hl4
  have hcomb : (L0 * L3 * L4) * m ^ 2 ≤ (D0 * D3 * D4) * sigma 1 (m ^ 2) := by
    calc (L0 * L3 * L4) * m ^ 2
        = (L0 * B0) * (L3 * p3 ^ (2 * e3)) * (L4 * p4 ^ (2 * e4)) := by rw [hm2]; ring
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

private def p3SmallDivs : List ℕ := [3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41]
private def p4SmallDivs : List ℕ := [3, 5, 7, 11, 13, 17, 19, 23, 29, 31]

private lemma p3SmallDivs_ge2 : ∀ d ∈ p3SmallDivs, 2 ≤ d := by decide
private lemma p4SmallDivs_ge2 : ∀ d ∈ p4SmallDivs, 2 ≤ d := by decide

private def lbFails (N D w : ℕ) : Bool :=
  decide (27 * D * w ^ 2 ≤ 26 * N * (w ^ 2 + w + 1))

private def branchOk (U V N D : ℕ) : Bool :=
  let num := 27 * V
  let prod := 26 * U
  if num ≤ prod then false
  else
    let den := num - prod
    let u0 := num / den
    let u := if u0 % 2 == 0 then u0 - 1 else u0
    if u == 0 then false
    else if lbFails N D u then true
    else if hasSmallDiv u p4SmallDivs && 2 < u && lbFails N D (u - 2) then true
    else false

private lemma false_of_branchOk {m B0 S0 p3 p4 e3 e4 U0 V0 N0 D0 U3 V3 N3 D3 : ℕ}
    (hm0 : m ≠ 0) (hp3 : p3.Prime) (hp4 : p4.Prime) (hp4o : p4 % 2 = 1) (he4 : 1 ≤ e4)
    (hm2 : m ^ 2 = B0 * p3 ^ (2 * e3) * p4 ^ (2 * e4))
    (hsig : sigma 1 (m ^ 2) = S0 * sigma 1 (p3 ^ (2 * e3)) * sigma 1 (p4 ^ (2 * e4)))
    (heq : 26 * sigma 1 (m ^ 2) = 27 * m ^ 2 - 1)
    (hB0_pos : 0 < B0)
    (hub0 : S0 * V0 ≤ B0 * U0) (hV0_le : V0 ≤ B0) (hU0_pos : 0 < U0)
    (hlb0 : N0 * B0 ≤ D0 * S0) (hD0_pos : 0 < D0)
    (hub3 : sigma 1 (p3 ^ (2 * e3)) * V3 ≤ p3 ^ (2 * e3) * U3)
    (hV3_le : V3 ≤ p3 ^ (2 * e3)) (hU3_pos : 0 < U3)
    (hlb3 : N3 * p3 ^ (2 * e3) ≤ D3 * sigma 1 (p3 ^ (2 * e3))) (hD3_pos : 0 < D3)
    (hok : branchOk (U0 * U3) (V0 * V3) (N0 * N3) (D0 * D3) = true) : False := by
  set U := U0 * U3
  set V := V0 * V3
  set N := N0 * N3
  set D := D0 * D3
  have hlt4 := sigma_prime_pow_mul_sub_lt p4 (2 * e4) hp4
  have h03 : (S0 * V0) * (sigma 1 (p3 ^ (2 * e3)) * V3) ≤
      (B0 * U0) * (p3 ^ (2 * e3) * U3) := Nat.mul_le_mul hub0 hub3
  have hpos03 : 0 < (B0 * U0) * (p3 ^ (2 * e3) * U3) :=
    Nat.mul_pos (Nat.mul_pos hB0_pos hU0_pos) (Nat.mul_pos (pow_pos hp3.pos _) hU3_pos)
  have hstrict : sigma 1 (m ^ 2) * (V * (p4 - 1)) < m ^ 2 * (U * p4) := by
    calc sigma 1 (m ^ 2) * (V * (p4 - 1))
        = ((S0 * V0) * (sigma 1 (p3 ^ (2 * e3)) * V3)) *
            (sigma 1 (p4 ^ (2 * e4)) * (p4 - 1)) := by rw [hsig]; ring
      _ ≤ ((B0 * U0) * (p3 ^ (2 * e3) * U3)) *
            (sigma 1 (p4 ^ (2 * e4)) * (p4 - 1)) := Nat.mul_le_mul_right _ h03
      _ < ((B0 * U0) * (p3 ^ (2 * e3) * U3)) * (p4 ^ (2 * e4) * p4) :=
          Nat.mul_lt_mul_of_pos_left hlt4 hpos03
      _ = m ^ 2 * (U * p4) := by rw [hm2]; ring
  have hMlt : V * (p4 - 1) < m ^ 2 := by
    have h4lt : p4 - 1 < p4 ^ (2 * e4) := sub_one_lt_pow hp4 (by omega)
    have hVle : V ≤ B0 * p3 ^ (2 * e3) := Nat.mul_le_mul hV0_le hV3_le
    have hB03 : 0 < B0 * p3 ^ (2 * e3) := Nat.mul_pos hB0_pos (pow_pos hp3.pos _)
    calc V * (p4 - 1) ≤ (B0 * p3 ^ (2 * e3)) * (p4 - 1) := Nat.mul_le_mul_right _ hVle
      _ < (B0 * p3 ^ (2 * e3)) * p4 ^ (2 * e4) := Nat.mul_lt_mul_of_pos_left h4lt hB03
      _ = m ^ 2 := hm2.symm
  have hup : 27 * V * (p4 - 1) ≤ 26 * U * p4 := by
    have := upper_ratio_of_strict hm0 heq hMlt hstrict
    linarith only [this]
  have hlo : 26 * N * (p4 ^ 2 + p4 + 1) < 27 * D * p4 ^ 2 := by
    by_contra hge
    have hDpos : 0 < D0 * D3 * p4 ^ 2 := Nat.mul_pos (Nat.mul_pos hD0_pos hD3_pos) (pow_pos hp4.pos 2)
    have hge' : 27 * (D0 * D3) * p4 ^ 2 ≤ 26 * (N0 * N3) * (p4 ^ 2 + p4 + 1) := by
      simpa [N, D] using Nat.le_of_not_lt hge
    exact elim_lower_prefix hm0 hm2 hsig heq hlb0 hlb3 (prime_pow_sigma_lower2 hp4 he4) hDpos
      (by linarith only [hge'])
  unfold branchOk at hok
  set num := 27 * V
  set prod := 26 * U
  by_cases hle : num ≤ prod
  · simp [hle] at hok
  simp only [hle, ↓reduceIte] at hok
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
    · simp only [beq_iff_eq] at hev; omega
    · exact hp4_le_u0
  have hu_odd : u % 2 = 1 := by
    dsimp only [u]
    split_ifs with hev
    · simp only [beq_iff_eq] at hev
      have : 1 ≤ u0 := le_trans hp4.one_le hp4_le_u0
      omega
    · simp only [beq_iff_eq] at hev; omega
  have hu_ne : (u == 0) = false := by
    by_contra h0
    simp only [Bool.not_eq_false] at h0
    simp [h0] at hok
  simp only [hu_ne, Bool.false_eq_true, ↓reduceIte] at hok
  have hmono_fail : ∀ w : ℕ, p4 ≤ w → lbFails N D w = false := by
    intro w hpw
    simp only [lbFails, decide_eq_false_iff_not, not_le]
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
  rw [hmono_fail u hp4_le_u] at hok
  simp only [Bool.false_eq_true, ↓reduceIte] at hok
  have hcond : (hasSmallDiv u p4SmallDivs && decide (2 < u) && lbFails N D (u - 2)) = true := by
    by_contra hf
    simp only [Bool.not_eq_true] at hf
    rw [hf] at hok
    simp at hok
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
  rcases hcond with ⟨⟨hdiv4, h2u⟩, hlb2⟩
  have hne_u : p4 ≠ u := fun h => not_prime_of_hasSmallDiv hdiv4 p4SmallDivs_ge2 (h ▸ hp4)
  have hp4_le_u2 : p4 ≤ u - 2 := by omega
  have hfalse := hmono_fail (u - 2) hp4_le_u2
  rw [hfalse] at hlb2
  simp at hlb2

private def p3Elim (U0 V0 N0 D0 p3 : ℕ) : Bool :=
  if hasSmallDiv p3 p3SmallDivs then true
  else if p3 % 3 == 1 || p3 % 7 == 2 || p3 % 7 == 4 then
    branchOk (U0 * p3) (V0 * (p3 - 1)) (N0 * (p3 ^ 4 + p3 ^ 3 + p3 ^ 2 + p3 + 1)) (D0 * p3 ^ 4)
  else
    let L1 := p3 ^ 2 + p3 + 1
    let R1 := p3 ^ 2
    if branchOk (U0 * p3) (V0 * (p3 - 1)) (N0 * L1) (D0 * R1) then true
    else
      branchOk (U0 * L1) (V0 * R1) (N0 * L1) (D0 * R1) &&
      branchOk (U0 * p3) (V0 * (p3 - 1)) (N0 * (p3 ^ 4 + p3 ^ 3 + p3 ^ 2 + p3 + 1)) (D0 * p3 ^ 4)

private lemma false_of_p3Elim {m B0 S0 p3 p4 e3 e4 U0 V0 N0 D0 : ℕ}
    (hm0 : m ≠ 0) (hp3 : p3.Prime) (hp4 : p4.Prime) (hp4o : p4 % 2 = 1)
    (he3 : 1 ≤ e3) (he4 : 1 ≤ e4)
    (hm3 : p3 % 3 = 1 → 2 ≤ e3)
    (hm7 : p3 % 7 = 2 ∨ p3 % 7 = 4 → 2 ≤ e3)
    (hm2 : m ^ 2 = B0 * p3 ^ (2 * e3) * p4 ^ (2 * e4))
    (hsig : sigma 1 (m ^ 2) = S0 * sigma 1 (p3 ^ (2 * e3)) * sigma 1 (p4 ^ (2 * e4)))
    (heq : 26 * sigma 1 (m ^ 2) = 27 * m ^ 2 - 1)
    (hB0_pos : 0 < B0)
    (hub0 : S0 * V0 ≤ B0 * U0) (hV0_le : V0 ≤ B0) (hU0_pos : 0 < U0)
    (hlb0 : N0 * B0 ≤ D0 * S0) (hD0_pos : 0 < D0)
    (hcheck : p3Elim U0 V0 N0 D0 p3 = true) : False := by
  unfold p3Elim at hcheck
  by_cases hdiv3 : hasSmallDiv p3 p3SmallDivs = true
  · exact absurd hp3 (not_prime_of_hasSmallDiv hdiv3 p3SmallDivs_ge2)
  have hdiv3' : hasSmallDiv p3 p3SmallDivs = false := Bool.eq_false_iff.mpr hdiv3
  rw [hdiv3'] at hcheck
  simp only [Bool.false_eq_true, ↓reduceIte] at hcheck
  have hub3_inf := sigma_prime_pow_mul_sub_le p3 (2 * e3) hp3
  have hV3_inf := sub_one_le_pow hp3 (show 1 ≤ 2 * e3 by omega)
  by_cases hmod : (p3 % 3 == 1 || p3 % 7 == 2 || p3 % 7 == 4) = true
  · rw [hmod] at hcheck
    simp only [↓reduceIte] at hcheck
    simp only [Bool.or_eq_true, beq_iff_eq] at hmod
    have he3_2 : 2 ≤ e3 := by
      rcases hmod with (h3 | h72) | h74
      · exact hm3 h3
      · exact hm7 (Or.inl h72)
      · exact hm7 (Or.inr h74)
    exact false_of_branchOk hm0 hp3 hp4 hp4o he4 hm2 hsig heq hB0_pos hub0 hV0_le hU0_pos
      hlb0 hD0_pos hub3_inf hV3_inf hp3.pos (prime_pow_sigma_lower4 hp3 he3_2)
      (pow_pos hp3.pos 4) hcheck
  · have hmod' : (p3 % 3 == 1 || p3 % 7 == 2 || p3 % 7 == 4) = false := Bool.eq_false_iff.mpr hmod
    rw [hmod'] at hcheck
    simp only [Bool.false_eq_true, ↓reduceIte] at hcheck
    by_cases hfast : branchOk (U0 * p3) (V0 * (p3 - 1)) (N0 * (p3 ^ 2 + p3 + 1)) (D0 * p3 ^ 2) = true
    · exact false_of_branchOk hm0 hp3 hp4 hp4o he4 hm2 hsig heq hB0_pos hub0 hV0_le hU0_pos
        hlb0 hD0_pos hub3_inf hV3_inf hp3.pos (prime_pow_sigma_lower2 hp3 he3)
        (pow_pos hp3.pos 2) hfast
    · have hfast' : branchOk (U0 * p3) (V0 * (p3 - 1)) (N0 * (p3 ^ 2 + p3 + 1)) (D0 * p3 ^ 2) = false :=
        Bool.eq_false_iff.mpr hfast
      rw [hfast'] at hcheck
      simp only [Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true] at hcheck
      by_cases he3_1 : e3 = 1
      · exact false_of_branchOk hm0 hp3 hp4 hp4o he4 hm2 hsig heq hB0_pos hub0 hV0_le hU0_pos
          hlb0 hD0_pos (prime_pow_sigma_ub_one hp3 he3_1) (by rw [he3_1]) (by omega)
          (prime_pow_sigma_lower2 hp3 he3) (pow_pos hp3.pos 2) hcheck.1
      · have he3_2 : 2 ≤ e3 := by omega
        exact false_of_branchOk hm0 hp3 hp4 hp4o he4 hm2 hsig heq hB0_pos hub0 hV0_le hU0_pos
          hlb0 hD0_pos hub3_inf hV3_inf hp3.pos (prime_pow_sigma_lower4 hp3 he3_2)
          (pow_pos hp3.pos 4) hcheck.2

private def allP3ElimPow (U0 V0 N0 D0 hi : ℕ) : ℕ → ℕ → Bool
  | 0, lo => if lo < hi then p3Elim U0 V0 N0 D0 lo else true
  | d + 1, lo => allP3ElimPow U0 V0 N0 D0 hi d lo && allP3ElimPow U0 V0 N0 D0 hi d (lo + 2 ^ (d + 1))

private lemma p3Elim_of_allP3ElimPow {U0 V0 N0 D0 hi : ℕ} :
    ∀ (d lo p3 : ℕ), allP3ElimPow U0 V0 N0 D0 hi d lo = true →
      lo ≤ p3 → p3 < lo + 2 ^ (d + 1) → p3 < hi → p3 % 2 = lo % 2 →
      p3Elim U0 V0 N0 D0 p3 = true := by
  intro d
  induction d with
  | zero =>
    intro lo p3 h hlo hpow hhi hpar
    have heq : p3 = lo := by omega
    subst heq
    simp only [allP3ElimPow, hhi, ↓reduceIte] at h
    exact h
  | succ d ih =>
    intro lo p3 h hlo hpow hhi hpar
    simp only [allP3ElimPow, Bool.and_eq_true] at h
    by_cases hlt : p3 < lo + 2 ^ (d + 1)
    · exact ih lo p3 h.1 hlo hlt hhi hpar
    · have h2dvd : 2 ∣ 2 ^ (d + 1) := dvd_pow_self 2 (by omega)
      exact ih (lo + 2 ^ (d + 1)) p3 h.2 (by omega)
        (by rw [pow_succ] at hpow; omega) hhi (by omega)

private lemma p3_gt_of_lb {m B0 S0 p3 p4 e3 e4 N0 D0 B : ℕ}
    (hm0 : m ≠ 0) (hp3 : p3.Prime) (hp4 : p4.Prime) (he3 : 1 ≤ e3)
    (hm2 : m ^ 2 = B0 * p3 ^ (2 * e3) * p4 ^ (2 * e4))
    (hsig : sigma 1 (m ^ 2) = S0 * sigma 1 (p3 ^ (2 * e3)) * sigma 1 (p4 ^ (2 * e4)))
    (heq : 26 * sigma 1 (m ^ 2) = 27 * m ^ 2 - 1)
    (hl0 : N0 * B0 ≤ D0 * S0)
    (hDpos : 0 < D0 * B ^ 2 * 1)
    (hfail : 27 * (D0 * B ^ 2 * 1) ≤ 26 * (N0 * (B ^ 2 + B + 1) * 1)) :
    B + 1 ≤ p3 := by
  by_contra hlt
  have hle : p3 ≤ B := by omega
  have hl4 : 1 * p4 ^ (2 * e4) ≤ 1 * sigma 1 (p4 ^ (2 * e4)) := by
    simp only [one_mul]
    exact self_le_sigma_one (pow_ne_zero _ hp4.ne_zero)
  exact elim_lower_prefix hm0 hm2 hsig heq hl0 (prime_pow_sigma_lower2_le hp3 he3 hle) hl4 hDpos hfail

private lemma p3_lt_of_ub {m B0 S0 p3 p4 e3 e4 U0 V0 B : ℕ}
    (hm0 : m ≠ 0) (hp3 : p3.Prime) (hp4 : p4.Prime)
    (h34 : p3 < p4) (hp3o : p3 % 2 = 1) (hp4o : p4 % 2 = 1)
    (he3 : 1 ≤ e3) (he4 : 1 ≤ e4)
    (hm2 : m ^ 2 = B0 * p3 ^ (2 * e3) * p4 ^ (2 * e4))
    (hsig : sigma 1 (m ^ 2) = S0 * sigma 1 (p3 ^ (2 * e3)) * sigma 1 (p4 ^ (2 * e4)))
    (heq : 26 * sigma 1 (m ^ 2) = 27 * m ^ 2 - 1)
    (hB0_pos : 0 < B0)
    (hub0 : S0 * V0 ≤ B0 * U0) (hV0_le : V0 ≤ B0) (hU0_pos : 0 < U0)
    (hB : 2 ≤ B)
    (hfail : 26 * U0 * B * (B + 2) < 27 * V0 * (B - 1) * (B + 1)) :
    p3 < B := by
  have h3lt := sigma_prime_pow_mul_sub_lt p3 (2 * e3) hp3
  have h4lt := sigma_prime_pow_mul_sub_lt p4 (2 * e4) hp4
  have h34lt : (sigma 1 (p3 ^ (2 * e3)) * (p3 - 1)) * (sigma 1 (p4 ^ (2 * e4)) * (p4 - 1)) <
      (p3 ^ (2 * e3) * p3) * (p4 ^ (2 * e4) * p4) := Nat.mul_lt_mul'' h3lt h4lt
  have hstrict : sigma 1 (m ^ 2) * (V0 * (p3 - 1) * (p4 - 1)) < m ^ 2 * (U0 * p3 * p4) := by
    calc sigma 1 (m ^ 2) * (V0 * (p3 - 1) * (p4 - 1))
        = (S0 * V0) * ((sigma 1 (p3 ^ (2 * e3)) * (p3 - 1)) * (sigma 1 (p4 ^ (2 * e4)) * (p4 - 1))) := by
          rw [hsig]; ring
      _ ≤ (B0 * U0) * ((sigma 1 (p3 ^ (2 * e3)) * (p3 - 1)) * (sigma 1 (p4 ^ (2 * e4)) * (p4 - 1))) :=
          Nat.mul_le_mul_right _ hub0
      _ < (B0 * U0) * ((p3 ^ (2 * e3) * p3) * (p4 ^ (2 * e4) * p4)) :=
          Nat.mul_lt_mul_of_pos_left h34lt (Nat.mul_pos hB0_pos hU0_pos)
      _ = m ^ 2 * (U0 * p3 * p4) := by rw [hm2]; ring
  have hMlt : V0 * (p3 - 1) * (p4 - 1) < m ^ 2 := by
    have h34p : (p3 - 1) * (p4 - 1) < p3 ^ (2 * e3) * p4 ^ (2 * e4) :=
      Nat.mul_lt_mul'' (sub_one_lt_pow hp3 (by omega)) (sub_one_lt_pow hp4 (by omega))
    calc V0 * (p3 - 1) * (p4 - 1) = V0 * ((p3 - 1) * (p4 - 1)) := by ring
      _ ≤ B0 * ((p3 - 1) * (p4 - 1)) := Nat.mul_le_mul_right _ hV0_le
      _ < B0 * (p3 ^ (2 * e3) * p4 ^ (2 * e4)) := Nat.mul_lt_mul_of_pos_left h34p hB0_pos
      _ = m ^ 2 := by rw [hm2]; ring
  have hup : 27 * V0 * (p3 - 1) * (p4 - 1) ≤ 26 * U0 * p3 * p4 := by
    have := upper_ratio_of_strict hm0 heq hMlt hstrict
    linarith only [this]
  by_contra hge
  have hp3B : B ≤ p3 := by omega
  have hp4B : B + 2 ≤ p4 := by omega
  have r1 : (B - 1) * p3 ≤ B * (p3 - 1) := by
    zify [show 1 ≤ B by omega, hp3.one_le]; nlinarith
  have r2 : (B + 1) * p4 ≤ (B + 2) * (p4 - 1) := by
    zify [hp4.one_le]; nlinarith
  have r12 : (B - 1) * (B + 1) * (p3 * p4) ≤ B * (B + 2) * ((p3 - 1) * (p4 - 1)) := by
    have h := Nat.mul_le_mul r1 r2; linarith only [h]
  have h1 : 27 * V0 * (B - 1) * (B + 1) * (p3 * p4) ≤
      27 * V0 * B * (B + 2) * ((p3 - 1) * (p4 - 1)) := by
    have := Nat.mul_le_mul_left (27 * V0) r12; linarith only [this]
  have h2 : 27 * V0 * B * (B + 2) * ((p3 - 1) * (p4 - 1)) ≤
      26 * U0 * B * (B + 2) * (p3 * p4) := by
    have := Nat.mul_le_mul_left (B * (B + 2)) hup; linarith only [this]
  have h3 : 26 * U0 * B * (B + 2) * (p3 * p4) <
      27 * V0 * (B - 1) * (B + 1) * (p3 * p4) :=
    Nat.mul_lt_mul_of_pos_right hfail (Nat.mul_pos hp3.pos hp4.pos)
  linarith only [h1, h2, h3]

private lemma elim_prefix_band {m B0 S0 p3 p4 e3 e4 U0 V0 N0 D0 B_lo lo hi d : ℕ}
    (hm0 : m ≠ 0) (hp3 : p3.Prime) (hp4 : p4.Prime)
    (h34 : p3 < p4) (hp3o : p3 % 2 = 1) (hp4o : p4 % 2 = 1)
    (he3 : 1 ≤ e3) (he4 : 1 ≤ e4)
    (hm3 : p3 % 3 = 1 → 2 ≤ e3) (hm7 : p3 % 7 = 2 ∨ p3 % 7 = 4 → 2 ≤ e3)
    (hm2 : m ^ 2 = B0 * p3 ^ (2 * e3) * p4 ^ (2 * e4))
    (hsig : sigma 1 (m ^ 2) = S0 * sigma 1 (p3 ^ (2 * e3)) * sigma 1 (p4 ^ (2 * e4)))
    (heq : 26 * sigma 1 (m ^ 2) = 27 * m ^ 2 - 1)
    (hB0_pos : 0 < B0)
    (hub0 : S0 * V0 ≤ B0 * U0) (hV0_le : V0 ≤ B0) (hU0_pos : 0 < U0)
    (hlb0 : N0 * B0 ≤ D0 * S0) (hD0_pos : 0 < D0)
    (hBlo_pos : 0 < D0 * B_lo ^ 2 * 1)
    (hlo_fail : 27 * (D0 * B_lo ^ 2 * 1) ≤ 26 * (N0 * (B_lo ^ 2 + B_lo + 1) * 1))
    (hlo_odd : lo % 2 = 1) (hlo_le : lo ≤ B_lo + 2)
    (hhi_ge : 2 ≤ hi)
    (hhi_fail : 26 * U0 * hi * (hi + 2) < 27 * V0 * (hi - 1) * (hi + 1))
    (hcov : hi ≤ lo + 2 ^ (d + 1))
    (hall : allP3ElimPow U0 V0 N0 D0 hi d lo = true) : False := by
  have hge := p3_gt_of_lb hm0 hp3 hp4 he3 hm2 hsig heq hlb0 hBlo_pos hlo_fail
  have hlo_p3 : lo ≤ p3 := by omega
  have hhi_p3 := p3_lt_of_ub hm0 hp3 hp4 h34 hp3o hp4o he3 he4 hm2 hsig heq hB0_pos
    hub0 hV0_le hU0_pos hhi_ge hhi_fail
  exact false_of_p3Elim hm0 hp3 hp4 hp4o he3 he4 hm3 hm7 hm2 hsig heq hB0_pos
    hub0 hV0_le hU0_pos hlb0 hD0_pos
    (p3Elim_of_allP3ElimPow d lo p3 hall hlo_p3 (lt_of_lt_of_le hhi_p3 hcov) hhi_p3 (by omega))

private lemma hall_701_2_1 :
    allP3ElimPow 360485623723 347558590681 360485623723 347558590681 1637 9 821 = true := by decide

private lemma hall_701_5_1 :
    allP3ElimPow 14270987 13759228 214425266329754824153 206735955150952071601 1637 9 821 = true := by decide

private lemma hall_701_2_2 :
    allP3ElimPow 513511241 495096700 177142996497349705 170790639019234081 1637 9 821 = true := by decide

private lemma hall_701_5_2 :
    allP3ElimPow 20329 19600 105368790605592059469518755 101590255097132998936803001 1637 9 821 = true := by decide

private lemma hall_709_2_2 :
    allP3ElimPow 519371569 500754948 185365904724853721 178721554127787841 1616 9 809 = true := by decide

private lemma hall_709_5_2 :
    allP3ElimPow 20561 19824 110259968424218571630277331 106307748360572021967039961 1616 9 809 = true := by decide

private lemma hall_719_2_1 :
    allP3ElimPow 379222557421 365636693041 379222557421 365636693041 1591 9 797 = true := by decide

private lemma hall_719_5_1 :
    allP3ElimPow 15012749 14474908 225570432000727098031 217489232034105209161 1591 9 797 = true := by decide

private lemma hall_719_2_2 :
    allP3ElimPow 526696979 507827758 196043273034347101 189019910471168401 1591 9 797 = true := by decide

private lemma hall_719_5_2 :
    allP3ElimPow 20851 20104 116611116411255275300496511 112433450881583063033079721 1591 9 797 = true := by decide

private lemma mul_ub {S1 V1 B1 U1 S2 V2 B2 U2 : ℕ}
    (h1 : S1 * V1 ≤ B1 * U1) (h2 : S2 * V2 ≤ B2 * U2) :
    (S1 * S2) * (V1 * V2) ≤ (B1 * B2) * (U1 * U2) := by
  calc (S1 * S2) * (V1 * V2) = (S1 * V1) * (S2 * V2) := by ring
    _ ≤ (B1 * U1) * (B2 * U2) := Nat.mul_le_mul h1 h2
    _ = (B1 * B2) * (U1 * U2) := by ring

private lemma mul_lb {N1 B1 D1 S1 N2 B2 D2 S2 : ℕ}
    (h1 : N1 * B1 ≤ D1 * S1) (h2 : N2 * B2 ≤ D2 * S2) :
    (N1 * N2) * (B1 * B2) ≤ (D1 * D2) * (S1 * S2) := by
  calc (N1 * N2) * (B1 * B2) = (N1 * B1) * (N2 * B2) := by ring
    _ ≤ (D1 * S1) * (D2 * S2) := Nat.mul_le_mul h1 h2
    _ = (D1 * D2) * (S1 * S2) := by ring

private lemma p2_cases {p2 : ℕ} (hp2 : p2.Prime) (hlo : 701 ≤ p2) (hhi : p2 ≤ 719) :
    p2 = 701 ∨ p2 = 709 ∨ p2 = 719 := by
  interval_cases p2 <;> first
    | (simp; done)
    | exact absurd hp2 (by norm_num)

theorem OMA.solution : OMA.R_mo_235576_R3_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1.H1 := by
  intro m hodd hc4 h29d h841d hge_band hq_hi hm3 hm7 _hs_e
    _hs3 _hs5 hs7 _hs17 _hs19 _hs29 _hs31 _hs41 _hs43 _hs53 hs67 _h13 _h4 heq
  have hm0 : m ≠ 0 := by rintro rfl; simp at hodd
  have hm1 : 1 ≤ m ^ 2 := Nat.one_le_pow 2 m (Nat.pos_of_ne_zero hm0)
  have hsig_ge : m ^ 2 ≤ sigma 1 (m ^ 2) := self_le_sigma_one (pow_ne_zero 2 hm0)
  have h27m : 1 ≤ 27 * m ^ 2 := by omega
  have heq27 : 26 * sigma 1 (m ^ 2) = 27 * m ^ 2 - 1 := by
    zify [hm1, hsig_ge, h27m] at heq ⊢
    linarith only [heq]
  set L := m.primeFactors.sort (· ≤ ·)
  have hlen : L.length = 4 := by rw [Finset.length_sort, hc4]
  have hnd : L.Nodup := m.primeFactors.sort_nodup (· ≤ ·)
  have hsorted : L.Pairwise (· ≤ ·) := m.primeFactors.pairwise_sort (· ≤ ·)
  rcases hL : L with _ | ⟨p1, _ | ⟨p2, _ | ⟨p3, _ | ⟨p4, t⟩⟩⟩⟩ <;>
    try (rw [hL] at hlen; simp at hlen)
  subst hlen
  rw [hL] at hnd hsorted
  have h12 : p1 < p2 := lt_of_le_of_ne ((List.pairwise_cons.mp hsorted).1 p2 (by simp))
    (fun h => (List.nodup_cons.mp hnd).1 (by simp [h]))
  have h23 : p2 < p3 := lt_of_le_of_ne
    ((List.pairwise_cons.mp (List.pairwise_cons.mp hsorted).2).1 p3 (by simp))
    (fun h => (List.nodup_cons.mp (List.nodup_cons.mp hnd).2).1 (by simp [h]))
  have h34 : p3 < p4 := lt_of_le_of_ne
    ((List.pairwise_cons.mp (List.pairwise_cons.mp (List.pairwise_cons.mp hsorted).2).2).1 p4 (by simp))
    (fun h => (List.nodup_cons.mp (List.nodup_cons.mp (List.nodup_cons.mp hnd).2).2).1 (by simp [h]))
  have hpf : m.primeFactors = {p1, p2, p3, p4} := by
    rw [← m.primeFactors.sort_toFinset (· ≤ ·)]
    change L.toFinset = _
    rw [hL]; ext x; simp
  have hpr : ∀ q ∈ ({p1, p2, p3, p4} : Finset ℕ), q.Prime ∧ q ∣ m := fun q hq => by
    rw [← hpf] at hq
    exact ⟨Nat.prime_of_mem_primeFactors hq, Nat.dvd_of_mem_primeFactors hq⟩
  obtain ⟨hp1, h1d⟩ := hpr p1 (by simp)
  obtain ⟨hp2, h2d⟩ := hpr p2 (by simp)
  obtain ⟨hp3, h3d⟩ := hpr p3 (by simp)
  obtain ⟨hp4, h4d⟩ := hpr p4 (by simp)
  have hodd_p : ∀ {p : ℕ}, p ∣ m → p % 2 = 1 := fun hd =>
    Nat.odd_iff.mp (Odd.of_dvd_nat hodd hd)
  have hp3o : p3 % 2 = 1 := hodd_p h3d
  have hp4o : p4 % 2 = 1 := hodd_p h4d
  have hp1_eq : p1 = 29 := by
    have hmem : 29 ∈ m.primeFactors := Nat.mem_primeFactors.mpr ⟨by decide, h29d, hm0⟩
    rw [hpf] at hmem; simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
    have hle : p1 ≤ 29 := by rcases hmem with rfl | rfl | rfl | rfl <;> omega
    rcases hge_band p1 hp1 h1d with h | h
    · exact h
    · omega
  subst hp1_eq
  have hp2_lo : 701 ≤ p2 := by
    rcases hge_band p2 hp2 h2d with h | h
    · omega
    · exact h
  have hp2_hi : p2 ≤ 719 := by
    obtain ⟨q, hqp, hqd, hq29, hqhi⟩ := hq_hi
    have hqm : q ∈ m.primeFactors := Nat.mem_primeFactors.mpr ⟨hqp, hqd, hm0⟩
    rw [hpf] at hqm; simp only [Finset.mem_insert, Finset.mem_singleton] at hqm
    rcases hqm with rfl | rfl | rfl | rfl
    · exact absurd rfl hq29
    · exact hqhi
    · omega
    · omega
  set e1 := m.factorization 29
  set e2 := m.factorization p2
  set e3 := m.factorization p3
  set e4 := m.factorization p4
  have he1_2 : 2 ≤ e1 := by
    rw [← hp1.pow_dvd_iff_le_factorization hm0]
    exact h841d
  have he2 : 1 ≤ e2 := (hp2.dvd_iff_one_le_factorization hm0).mp h2d
  have he3 : 1 ≤ e3 := (hp3.dvd_iff_one_le_factorization hm0).mp h3d
  have he4 : 1 ≤ e4 := (hp4.dvd_iff_one_le_factorization hm0).mp h4d
  have hm3_p3 : p3 % 3 = 1 → 2 ≤ e3 := fun h => by
    rw [← hp3.pow_dvd_iff_le_factorization hm0]; exact hm3 p3 hp3 h3d h
  have hm7_p3 : p3 % 7 = 2 ∨ p3 % 7 = 4 → 2 ≤ e3 := fun h => by
    rw [← hp3.pow_dvd_iff_le_factorization hm0]; exact hm7 p3 hp3 h3d h
  have hm_eq : m = 29 ^ e1 * p2 ^ e2 * p3 ^ e3 * p4 ^ e4 := by
    have hfac := Nat.prod_factorization_pow_eq_self hm0
    have hprod : m.factorization.prod (fun x k => x ^ k) = 29 ^ e1 * p2 ^ e2 * p3 ^ e3 * p4 ^ e4 := by
      rw [Finsupp.prod, Nat.support_factorization, hpf,
        Finset.prod_insert (by simp; omega),
        Finset.prod_insert (by simp; omega),
        Finset.prod_insert (by simp; omega),
        Finset.prod_singleton]
      ring
    exact hfac.symm.trans hprod
  set B0 := 29 ^ (2 * e1) * p2 ^ (2 * e2)
  set S0 := sigma 1 (29 ^ (2 * e1)) * sigma 1 (p2 ^ (2 * e2))
  have hB0_pos : 0 < B0 := Nat.mul_pos (pow_pos hp1.pos _) (pow_pos hp2.pos _)
  have hm2 : m ^ 2 = B0 * p3 ^ (2 * e3) * p4 ^ (2 * e4) := by
    rw [hm_eq]; dsimp only [B0]; ring
  have hcop : ∀ {a b : ℕ}, a.Prime → b.Prime → a < b → ∀ x y, Nat.Coprime (a ^ x) (b ^ y) :=
    fun ha hb hlt x y => ((Nat.coprime_primes ha hb).mpr hlt.ne).pow x y
  have hcop12 : Nat.Coprime (29 ^ (2 * e1)) (p2 ^ (2 * e2)) := hcop hp1 hp2 h12 _ _
  have hcop03 : Nat.Coprime B0 (p3 ^ (2 * e3)) :=
    Nat.Coprime.mul_left (hcop hp1 hp3 (h12.trans h23) _ _) (hcop hp2 hp3 h23 _ _)
  have hcop034 : Nat.Coprime (B0 * p3 ^ (2 * e3)) (p4 ^ (2 * e4)) :=
    Nat.Coprime.mul_left
      (Nat.Coprime.mul_left (hcop hp1 hp4 ((h12.trans h23).trans h34) _ _)
        (hcop hp2 hp4 (h23.trans h34) _ _))
      (hcop hp3 hp4 h34 _ _)
  have hsig : sigma 1 (m ^ 2) = S0 * sigma 1 (p3 ^ (2 * e3)) * sigma 1 (p4 ^ (2 * e4)) := by
    rw [hm2, isMultiplicative_sigma.map_mul_of_coprime hcop034,
      isMultiplicative_sigma.map_mul_of_coprime hcop03]
    dsimp only [B0, S0]
    rw [isMultiplicative_sigma.map_mul_of_coprime hcop12]
  have hd1 : sigma 1 (29 ^ (2 * e1)) ∣ sigma 1 (m ^ 2) := by
    rw [hsig]; dsimp only [S0]
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_right _ _) _) _
  by_cases he1_eq2 : e1 = 2
  · have hub1 : sigma 1 (29 ^ (2 * e1)) * 707281 ≤ 29 ^ (2 * e1) * 732541 := by
      simpa using prime_pow_sigma_ub_exact hp1 he1_eq2 (v := 732541) (by norm_num)
    have hV1 : 707281 ≤ 29 ^ (2 * e1) := by rw [he1_eq2]; norm_num
    have hlb1 : 732541 * 29 ^ (2 * e1) ≤ 707281 * sigma 1 (29 ^ (2 * e1)) := by
      simpa using prime_pow_sigma_lb hp1 he1_2 (v := 732541) (by norm_num)
    rcases p2_cases hp2 hp2_lo hp2_hi with rfl | rfl | rfl
    · by_cases he2_eq1 : e2 = 1
      · have hub2 : sigma 1 (701 ^ (2 * e2)) * 491401 ≤ 701 ^ (2 * e2) * 492103 := by
          simpa using prime_pow_sigma_ub_exact hp2 he2_eq1 (v := 492103) (by norm_num)
        have hV2 : 491401 ≤ 701 ^ (2 * e2) := by rw [he2_eq1]; norm_num
        have hlb2 : 492103 * 701 ^ (2 * e2) ≤ 491401 * sigma 1 (701 ^ (2 * e2)) := by
          simpa using prime_pow_sigma_lb hp2 he2 (v := 492103) (by norm_num)
        exact elim_prefix_band hm0 hp3 hp4 h34 hp3o hp4o he3 he4 hm3_p3 hm7_p3 hm2 hsig heq27
          hB0_pos (mul_ub hub1 hub2) (Nat.mul_le_mul hV1 hV2) (by decide)
          (mul_lb hlb1 hlb2) (by decide) (B_lo := 819) (lo := 821) (hi := 1637) (d := 9)
          (by decide) (by norm_num) (by decide) (by decide) (by decide) (by norm_num)
          (by decide) hall_701_2_1
      · have he2_2 : 2 ≤ e2 := by omega
        have hub2 : sigma 1 (701 ^ (2 * e2)) * 700 ≤ 701 ^ (2 * e2) * 701 :=
          sigma_prime_pow_mul_sub_le 701 (2 * e2) hp2
        have hV2 : 700 ≤ 701 ^ (2 * e2) := sub_one_le_pow hp2 (by omega)
        have hlb2 : 241819907005 * 701 ^ (2 * e2) ≤ 241474942801 * sigma 1 (701 ^ (2 * e2)) := by
          simpa using prime_pow_sigma_lb hp2 he2_2 (v := 241819907005) (by norm_num)
        exact elim_prefix_band hm0 hp3 hp4 h34 hp3o hp4o he3 he4 hm3_p3 hm7_p3 hm2 hsig heq27
          hB0_pos (mul_ub hub1 hub2) (Nat.mul_le_mul hV1 hV2) (by decide)
          (mul_lb hlb1 hlb2) (by decide) (B_lo := 819) (lo := 821) (hi := 1637) (d := 9)
          (by decide) (by norm_num) (by decide) (by decide) (by decide) (by norm_num)
          (by decide) hall_701_2_2
    · have he2_2 : 2 ≤ e2 := by
        rw [← hp2.pow_dvd_iff_le_factorization hm0]; exact hm3 709 hp2 h2d (by decide)
      have hub2 : sigma 1 (709 ^ (2 * e2)) * 708 ≤ 709 ^ (2 * e2) * 709 :=
        sigma_prime_pow_mul_sub_le 709 (2 * e2) hp2
      have hV2 : 708 ≤ 709 ^ (2 * e2) := sub_one_le_pow hp2 (by omega)
      have hlb2 : 253045091981 * 709 ^ (2 * e2) ≤ 252688187761 * sigma 1 (709 ^ (2 * e2)) := by
        simpa using prime_pow_sigma_lb hp2 he2_2 (v := 253045091981) (by norm_num)
      exact elim_prefix_band hm0 hp3 hp4 h34 hp3o hp4o he3 he4 hm3_p3 hm7_p3 hm2 hsig heq27
        hB0_pos (mul_ub hub1 hub2) (Nat.mul_le_mul hV1 hV2) (by decide)
        (mul_lb hlb1 hlb2) (by decide) (B_lo := 808) (lo := 809) (hi := 1616) (d := 9)
        (by decide) (by norm_num) (by decide) (by decide) (by decide) (by norm_num)
        (by decide) hall_709_2_2
    · by_cases he2_eq1 : e2 = 1
      · have hub2 : sigma 1 (719 ^ (2 * e2)) * 516961 ≤ 719 ^ (2 * e2) * 517681 := by
          simpa using prime_pow_sigma_ub_exact hp2 he2_eq1 (v := 517681) (by norm_num)
        have hV2 : 516961 ≤ 719 ^ (2 * e2) := by rw [he2_eq1]; norm_num
        have hlb2 : 517681 * 719 ^ (2 * e2) ≤ 516961 * sigma 1 (719 ^ (2 * e2)) := by
          simpa using prime_pow_sigma_lb hp2 he2 (v := 517681) (by norm_num)
        exact elim_prefix_band hm0 hp3 hp4 h34 hp3o hp4o he3 he4 hm3_p3 hm7_p3 hm2 hsig heq27
          hB0_pos (mul_ub hub1 hub2) (Nat.mul_le_mul hV1 hV2) (by decide)
          (mul_lb hlb1 hlb2) (by decide) (B_lo := 795) (lo := 797) (hi := 1591) (d := 9)
          (by decide) (by norm_num) (by decide) (by decide) (by decide) (by norm_num)
          (by decide) hall_719_2_1
      · have he2_2 : 2 ≤ e2 := by omega
        have hub2 : sigma 1 (719 ^ (2 * e2)) * 718 ≤ 719 ^ (2 * e2) * 719 :=
          sigma_prime_pow_mul_sub_le 719 (2 * e2) hp2
        have hV2 : 718 ≤ 719 ^ (2 * e2) := sub_one_le_pow hp2 (by omega)
        have hlb2 : 267620888161 * 719 ^ (2 * e2) ≤ 267248675521 * sigma 1 (719 ^ (2 * e2)) := by
          simpa using prime_pow_sigma_lb hp2 he2_2 (v := 267620888161) (by norm_num)
        exact elim_prefix_band hm0 hp3 hp4 h34 hp3o hp4o he3 he4 hm3_p3 hm7_p3 hm2 hsig heq27
          hB0_pos (mul_ub hub1 hub2) (Nat.mul_le_mul hV1 hV2) (by decide)
          (mul_lb hlb1 hlb2) (by decide) (B_lo := 795) (lo := 797) (hi := 1591) (d := 9)
          (by decide) (by norm_num) (by decide) (by decide) (by decide) (by norm_num)
          (by decide) hall_719_2_2
  · have he1_3 : 3 ≤ e1 := by omega
    have he1_4 : 4 ≤ e1 := force_exp_succ hp1 he1_3 hd1 hs7
      (v := 616067011) (by norm_num) ⟨88009573, by norm_num⟩
    have he1_5 : 5 ≤ e1 := force_exp_succ hp1 he1_4 hd1 hs67
      (v := 518112356281) (by norm_num) ⟨7733020243, by norm_num⟩
    have hub1 : sigma 1 (29 ^ (2 * e1)) * 28 ≤ 29 ^ (2 * e1) * 29 :=
      sigma_prime_pow_mul_sub_le 29 (2 * e1) hp1
    have hV1 : 28 ≤ 29 ^ (2 * e1) := sub_one_le_pow hp1 (by omega)
    have hlb1 : 435732491632351 * 29 ^ (2 * e1) ≤ 420707233300201 * sigma 1 (29 ^ (2 * e1)) := by
      simpa using prime_pow_sigma_lb hp1 he1_5 (v := 435732491632351) (by norm_num)
    rcases p2_cases hp2 hp2_lo hp2_hi with rfl | rfl | rfl
    · by_cases he2_eq1 : e2 = 1
      · have hub2 : sigma 1 (701 ^ (2 * e2)) * 491401 ≤ 701 ^ (2 * e2) * 492103 := by
          simpa using prime_pow_sigma_ub_exact hp2 he2_eq1 (v := 492103) (by norm_num)
        have hV2 : 491401 ≤ 701 ^ (2 * e2) := by rw [he2_eq1]; norm_num
        have hlb2 : 492103 * 701 ^ (2 * e2) ≤ 491401 * sigma 1 (701 ^ (2 * e2)) := by
          simpa using prime_pow_sigma_lb hp2 he2 (v := 492103) (by norm_num)
        exact elim_prefix_band hm0 hp3 hp4 h34 hp3o hp4o he3 he4 hm3_p3 hm7_p3 hm2 hsig heq27
          hB0_pos (mul_ub hub1 hub2) (Nat.mul_le_mul hV1 hV2) (by decide)
          (mul_lb hlb1 hlb2) (by decide) (B_lo := 819) (lo := 821) (hi := 1637) (d := 9)
          (by decide) (by norm_num) (by decide) (by decide) (by decide) (by norm_num)
          (by decide) hall_701_5_1
      · have he2_2 : 2 ≤ e2 := by omega
        have hub2 : sigma 1 (701 ^ (2 * e2)) * 700 ≤ 701 ^ (2 * e2) * 701 :=
          sigma_prime_pow_mul_sub_le 701 (2 * e2) hp2
        have hV2 : 700 ≤ 701 ^ (2 * e2) := sub_one_le_pow hp2 (by omega)
        have hlb2 : 241819907005 * 701 ^ (2 * e2) ≤ 241474942801 * sigma 1 (701 ^ (2 * e2)) := by
          simpa using prime_pow_sigma_lb hp2 he2_2 (v := 241819907005) (by norm_num)
        exact elim_prefix_band hm0 hp3 hp4 h34 hp3o hp4o he3 he4 hm3_p3 hm7_p3 hm2 hsig heq27
          hB0_pos (mul_ub hub1 hub2) (Nat.mul_le_mul hV1 hV2) (by decide)
          (mul_lb hlb1 hlb2) (by decide) (B_lo := 819) (lo := 821) (hi := 1637) (d := 9)
          (by decide) (by norm_num) (by decide) (by decide) (by decide) (by norm_num)
          (by decide) hall_701_5_2
    · have he2_2 : 2 ≤ e2 := by
        rw [← hp2.pow_dvd_iff_le_factorization hm0]; exact hm3 709 hp2 h2d (by decide)
      have hub2 : sigma 1 (709 ^ (2 * e2)) * 708 ≤ 709 ^ (2 * e2) * 709 :=
        sigma_prime_pow_mul_sub_le 709 (2 * e2) hp2
      have hV2 : 708 ≤ 709 ^ (2 * e2) := sub_one_le_pow hp2 (by omega)
      have hlb2 : 253045091981 * 709 ^ (2 * e2) ≤ 252688187761 * sigma 1 (709 ^ (2 * e2)) := by
        simpa using prime_pow_sigma_lb hp2 he2_2 (v := 253045091981) (by norm_num)
      exact elim_prefix_band hm0 hp3 hp4 h34 hp3o hp4o he3 he4 hm3_p3 hm7_p3 hm2 hsig heq27
        hB0_pos (mul_ub hub1 hub2) (Nat.mul_le_mul hV1 hV2) (by decide)
        (mul_lb hlb1 hlb2) (by decide) (B_lo := 808) (lo := 809) (hi := 1616) (d := 9)
        (by decide) (by norm_num) (by decide) (by decide) (by decide) (by norm_num)
        (by decide) hall_709_5_2
    · by_cases he2_eq1 : e2 = 1
      · have hub2 : sigma 1 (719 ^ (2 * e2)) * 516961 ≤ 719 ^ (2 * e2) * 517681 := by
          simpa using prime_pow_sigma_ub_exact hp2 he2_eq1 (v := 517681) (by norm_num)
        have hV2 : 516961 ≤ 719 ^ (2 * e2) := by rw [he2_eq1]; norm_num
        have hlb2 : 517681 * 719 ^ (2 * e2) ≤ 516961 * sigma 1 (719 ^ (2 * e2)) := by
          simpa using prime_pow_sigma_lb hp2 he2 (v := 517681) (by norm_num)
        exact elim_prefix_band hm0 hp3 hp4 h34 hp3o hp4o he3 he4 hm3_p3 hm7_p3 hm2 hsig heq27
          hB0_pos (mul_ub hub1 hub2) (Nat.mul_le_mul hV1 hV2) (by decide)
          (mul_lb hlb1 hlb2) (by decide) (B_lo := 795) (lo := 797) (hi := 1591) (d := 9)
          (by decide) (by norm_num) (by decide) (by decide) (by decide) (by norm_num)
          (by decide) hall_719_5_1
      · have he2_2 : 2 ≤ e2 := by omega
        have hub2 : sigma 1 (719 ^ (2 * e2)) * 718 ≤ 719 ^ (2 * e2) * 719 :=
          sigma_prime_pow_mul_sub_le 719 (2 * e2) hp2
        have hV2 : 718 ≤ 719 ^ (2 * e2) := sub_one_le_pow hp2 (by omega)
        have hlb2 : 267620888161 * 719 ^ (2 * e2) ≤ 267248675521 * sigma 1 (719 ^ (2 * e2)) := by
          simpa using prime_pow_sigma_lb hp2 he2_2 (v := 267620888161) (by norm_num)
        exact elim_prefix_band hm0 hp3 hp4 h34 hp3o hp4o he3 he4 hm3_p3 hm7_p3 hm2 hsig heq27
          hB0_pos (mul_ub hub1 hub2) (Nat.mul_le_mul hV1 hV2) (by decide)
          (mul_lb hlb1 hlb2) (by decide) (B_lo := 795) (lo := 797) (hi := 1591) (d := 9)
          (by decide) (by norm_num) (by decide) (by decide) (by decide) (by norm_num)
          (by decide) hall_719_5_2

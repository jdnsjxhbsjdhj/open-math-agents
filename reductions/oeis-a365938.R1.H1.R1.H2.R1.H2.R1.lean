import OMAReductions.R_oeis_a365938_R1_H1_R1_H2_R1
import Mathlib

-- Reduction oeis-a365938.R1.H1.R1.H2.R1.H2.R1 of step oeis-a365938.R1.H1.R1.H2.R1.H2
-- Credit: @sbkoth

namespace OMA.R_oeis_a365938_R1_H1_R1_H2_R1_H2_R1

open OMA.S_oeis_a365938

/-! ### Part 1: Fast kernel totient via primes <= 173 -/

private def primesLe173 : List ℕ :=
  [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97,
   101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173]

private lemma primesLe173_prime : ∀ p ∈ primesLe173, p.Prime := by decide +kernel
private lemma primesLe173_sorted : primesLe173.Pairwise (· ≤ ·) := by decide +kernel
private lemma primesLe173_le : ∀ p ∈ primesLe173, p ≤ 173 := by decide +kernel

private lemma primesLe173_cover :
    (List.range 174).all (fun p =>
      decide (p ≤ 1) || primesLe173.contains p ||
      primesLe173.any (fun q => decide (q < p) && (p % q == 0))) = true := by
  decide +kernel

private lemma mem_primesLe173_of_prime {p : ℕ} (hp : p.Prime) (hle : p ≤ 173) :
    p ∈ primesLe173 := by
  have hall := List.all_eq_true.mp primesLe173_cover p (List.mem_range.mpr (by omega))
  simp only [Bool.or_eq_true, decide_eq_true_eq, List.contains_iff_mem, List.any_eq_true,
             Bool.and_eq_true, beq_iff_eq] at hall
  rcases hall with (h1 | hmem) | ⟨q, hq_mem, hq_lt, hmod⟩
  · exact absurd h1 (by have := hp.two_le; omega)
  · exact hmem
  · have hqp : q.Prime := primesLe173_prime q hq_mem
    have hdvd : q ∣ p := Nat.dvd_of_mod_eq_zero hmod
    rcases (Nat.dvd_prime hp).mp hdvd with hq1 | hqeq
    · exact absurd hq1 hqp.ne_one
    · exact absurd hqeq (by omega)

private def stripPow (p m acc : ℕ) : ℕ → ℕ × ℕ
  | 0 => (m, acc)
  | fuel + 1 =>
    if m % p == 0 then stripPow p (m / p) (acc * p) fuel
    else (m, acc)

private lemma stripPow_spec {p m acc fuel : ℕ} (hp : 2 ≤ p) (hm : 0 < m)
    (hlt : m < 2 ^ fuel) :
    ∃ k : ℕ, m = p ^ k * (stripPow p m acc fuel).1 ∧
      (stripPow p m acc fuel).2 = acc * p ^ k ∧
      ¬ p ∣ (stripPow p m acc fuel).1 ∧
      0 < (stripPow p m acc fuel).1 ∧
      (stripPow p m acc fuel).1 ≤ m := by
  induction fuel generalizing m acc with
  | zero => simp at hlt; omega
  | succ fuel ih =>
    rw [stripPow]
    by_cases hd : m % p == 0
    · rw [if_pos hd]
      have hdvd : p ∣ m := Nat.dvd_of_mod_eq_zero (beq_iff_eq.mp hd)
      have hm_div_pos : 0 < m / p := Nat.div_pos (Nat.le_of_dvd hm hdvd) (by omega)
      have hm_div_lt : m / p < 2 ^ fuel := by
        have h1 : 2 * (m / p) ≤ p * (m / p) := Nat.mul_le_mul_right _ hp
        have h2 : p * (m / p) = m := Nat.mul_div_cancel' hdvd
        have h3 : 2 ^ (fuel + 1) = 2 * 2 ^ fuel := by ring
        omega
      obtain ⟨k, hk1, hk2, hnd, hpos, hle⟩ := ih (m := m / p) (acc := acc * p) hm_div_pos hm_div_lt
      refine ⟨k + 1, ?_, ?_, hnd, hpos, le_trans hle (Nat.div_le_self m p)⟩
      · calc m = p * (m / p) := (Nat.mul_div_cancel' hdvd).symm
          _ = p * (p ^ k * (stripPow p (m / p) (acc * p) fuel).1) := by conv_lhs => rw [hk1]
          _ = p ^ (k + 1) * (stripPow p (m / p) (acc * p) fuel).1 := by ring
      · rw [hk2]; ring
    · rw [if_neg hd]
      have hnd : ¬ p ∣ m := fun h => hd (beq_iff_eq.mpr (Nat.mod_eq_zero_of_dvd h))
      exact ⟨0, by simp, by simp, hnd, hm, le_rfl⟩

private def phiByPrimes : List ℕ → ℕ → ℕ
  | [], m => if m ≤ 1 then 1 else m - 1
  | p :: rest, m =>
    if m < p * p then
      if m ≤ 1 then 1 else m - 1
    else if m % p == 0 then
      let r := stripPow p (m / p) (p - 1) 15
      r.2 * phiByPrimes rest r.1
    else
      phiByPrimes rest m

private lemma prime_of_no_small_fac {m B : ℕ} (h1 : 1 < m) (hB : m < B * B)
    (hno : ∀ q : ℕ, q.Prime → q ∣ m → B ≤ q) : m.Prime := by
  by_contra hnp
  have hp : m.minFac.Prime := Nat.minFac_prime (by omega)
  have hd : m.minFac ∣ m := Nat.minFac_dvd m
  have hsq : m.minFac * m.minFac ≤ m := by rw [← sq]; exact Nat.minFac_sq_le_self h1.le hnp
  have hge : B ≤ m.minFac := hno m.minFac hp hd
  have : B * B ≤ m.minFac * m.minFac := Nat.mul_le_mul hge hge
  omega

private lemma phiByPrimes_eq (ps : List ℕ) (m : ℕ) (hm : 0 < m) (hm_lt : m < 30276)
    (hps : ∀ p ∈ ps, p.Prime) (hple : ∀ p ∈ ps, p ≤ 173)
    (hsort : ps.Pairwise (· ≤ ·))
    (hcov : ∀ q : ℕ, q.Prime → q ∣ m → q ∈ ps ∨ 174 ≤ q) :
    phiByPrimes ps m = m.totient := by
  induction ps generalizing m with
  | nil =>
    rw [phiByPrimes]
    by_cases h1 : m ≤ 1
    · have : m = 1 := by omega
      subst this; simp
    · rw [if_neg h1]
      have hp : m.Prime := prime_of_no_small_fac (by omega) (by norm_num; exact hm_lt)
        (fun q hq hd => (hcov q hq hd).resolve_left (by simp))
      exact (Nat.totient_prime hp).symm
  | cons p rest ih =>
    rw [phiByPrimes]
    have hp : p.Prime := hps p (by simp)
    have hp173 : p ≤ 173 := hple p (by simp)
    have hps_rest : ∀ r ∈ rest, r.Prime := fun r hr => hps r (by simp [hr])
    have hple_rest : ∀ r ∈ rest, r ≤ 173 := fun r hr => hple r (by simp [hr])
    have hsort_head : ∀ r ∈ rest, p ≤ r := (List.pairwise_cons.mp hsort).1
    have hsort_rest : rest.Pairwise (· ≤ ·) := (List.pairwise_cons.mp hsort).2
    by_cases hsmall : m < p * p
    · rw [if_pos hsmall]
      by_cases h1 : m ≤ 1
      · have : m = 1 := by omega
        subst this; simp
      · rw [if_neg h1]
        have hprime : m.Prime := prime_of_no_small_fac (by omega) hsmall (fun q hq hd => by
          rcases hcov q hq hd with hmem | h174
          · rcases List.mem_cons.mp hmem with rfl | hrest
            · exact le_rfl
            · exact hsort_head q hrest
          · omega)
        exact (Nat.totient_prime hprime).symm
    · rw [if_neg hsmall]
      by_cases hd : m % p == 0
      · rw [if_pos hd]
        have hdvd : p ∣ m := Nat.dvd_of_mod_eq_zero (beq_iff_eq.mp hd)
        have hm0_pos : 0 < m / p := Nat.div_pos (Nat.le_of_dvd hm hdvd) hp.pos
        have hm0_lt_pow : m / p < 2 ^ 15 := by
          have : m / p ≤ m := Nat.div_le_self m p
          norm_num; omega
        obtain ⟨k, hk1, hk2, hnd, hm'_pos, hm'_le⟩ :=
          stripPow_spec (acc := p - 1) hp.two_le hm0_pos hm0_lt_pow
        set r := stripPow p (m / p) (p - 1) 15
        have hm'_lt : r.1 < 30276 := lt_of_le_of_lt (le_trans hm'_le (Nat.div_le_self m p)) hm_lt
        have hcov' : ∀ q : ℕ, q.Prime → q ∣ r.1 → q ∈ rest ∨ 174 ≤ q := by
          intro q hq hq_dvd
          have hq_m : q ∣ m := dvd_trans hq_dvd ⟨p ^ (k + 1), by
            calc m = p * (m / p) := (Nat.mul_div_cancel' hdvd).symm
              _ = p * (p ^ k * r.1) := by conv_lhs => rw [hk1]
              _ = r.1 * p ^ (k + 1) := by ring⟩
          rcases hcov q hq hq_m with hmem | h174
          · rcases List.mem_cons.mp hmem with rfl | hrest
            · exact absurd hq_dvd hnd
            · exact Or.inl hrest
          · exact Or.inr h174
        have hih := ih r.1 hm'_pos hm'_lt hps_rest hple_rest hsort_rest hcov'
        dsimp only; rw [hih, hk2]
        have hm_eq : m = p ^ (k + 1) * r.1 := by
          calc m = p * (m / p) := (Nat.mul_div_cancel' hdvd).symm
            _ = p * (p ^ k * r.1) := by conv_lhs => rw [hk1]
            _ = p ^ (k + 1) * r.1 := by ring
        have hcop : (p ^ (k + 1)).Coprime r.1 :=
          Nat.Coprime.pow_left (k + 1) (hp.coprime_iff_not_dvd.mpr hnd)
        rw [hm_eq, Nat.totient_mul hcop, Nat.totient_prime_pow hp (Nat.succ_pos k)]
        simp [mul_comm]
      · rw [if_neg hd]
        have hnd : ¬ p ∣ m := fun h => hd (beq_iff_eq.mpr (Nat.mod_eq_zero_of_dvd h))
        refine ih m hm hm_lt hps_rest hple_rest hsort_rest (fun q hq hq_dvd => ?_)
        rcases hcov q hq hq_dvd with hmem | h174
        · rcases List.mem_cons.mp hmem with rfl | hrest
          · exact absurd hq_dvd hnd
          · exact Or.inl hrest
        · exact Or.inr h174

private def phiFast (n : ℕ) : ℕ := phiByPrimes primesLe173 n

private lemma phiFast_eq {n : ℕ} (hn : 0 < n) (hlt : n < 30276) : phiFast n = n.totient :=
  phiByPrimes_eq primesLe173 n hn hlt primesLe173_prime primesLe173_le primesLe173_sorted
    (fun q hq _ => by
      by_cases h : q ≤ 173
      · exact Or.inl (mem_primesLe173_of_prime hq h)
      · exact Or.inr (by omega))

/-! ### Part 2: Halved Gilbreath rows -/

private def adiff (a b : ℕ) : ℕ := if a ≤ b then b - a else a - b

private lemma adiff_eq_natAbs (a b : ℕ) : adiff a b = Int.natAbs ((b : ℤ) - (a : ℤ)) := by
  unfold adiff
  split_ifs with h
  · exact (Int.natAbs_natCast_sub_natCast_of_ge (a := b) (b := a) h).symm
  · exact (Int.natAbs_natCast_sub_natCast_of_le (a := b) (b := a) (Nat.le_of_not_ge h)).symm

private lemma even_adiff {x y : ℕ} (hx : Even x) (hy : Even y) : Even (adiff x y) := by
  obtain ⟨a, ha⟩ := hx; obtain ⟨b, hb⟩ := hy
  unfold adiff; rw [ha, hb]; split_ifs
  · exact ⟨b - a, by omega⟩
  · exact ⟨a - b, by omega⟩

private lemma G_even {k j : ℕ} (hk : 1 ≤ k) (hj : 2 ≤ j) : Even (G k j) := by
  induction k generalizing j with
  | zero => omega
  | succ k ih =>
    cases k with
    | zero =>
      change Even (Int.natAbs ((G 0 (j + 1) : ℤ) - (G 0 j : ℤ)))
      rw [← adiff_eq_natAbs]
      exact even_adiff (Nat.totient_even (by omega)) (Nat.totient_even (by omega))
    | succ k =>
      change Even (Int.natAbs ((G (k + 1) (j + 1) : ℤ) - (G (k + 1) j : ℤ)))
      rw [← adiff_eq_natAbs]
      exact even_adiff (ih (Nat.succ_pos k) hj) (ih (Nat.succ_pos k) (by omega))

private def H (k j : ℕ) : ℕ := G (k + 1) (j + 2) / 2

private lemma H_zero (j : ℕ) : H 0 j = adiff ((j + 3).totient / 2) ((j + 4).totient / 2) := by
  obtain ⟨a, ha⟩ := Nat.totient_even (show 2 < j + 3 by omega)
  obtain ⟨b, hb⟩ := Nat.totient_even (show 2 < j + 4 by omega)
  change Int.natAbs (((j + 4).totient : ℤ) - ((j + 3).totient : ℤ)) / 2 = _
  rw [← adiff_eq_natAbs, ha, hb]
  unfold adiff; split_ifs <;> omega

private lemma H_succ (k j : ℕ) : H (k + 1) j = adiff (H k j) (H k (j + 1)) := by
  obtain ⟨a, ha⟩ := G_even (Nat.succ_pos k) (show 2 ≤ j + 2 by omega)
  obtain ⟨b, hb⟩ := G_even (Nat.succ_pos k) (show 2 ≤ j + 3 by omega)
  change Int.natAbs ((G (k + 1) (j + 3) : ℤ) - (G (k + 1) (j + 2) : ℤ)) / 2 =
    adiff (G (k + 1) (j + 2) / 2) (G (k + 1) (j + 3) / 2)
  rw [← adiff_eq_natAbs, ha, hb]
  unfold adiff; split_ifs <;> omega

/-! ### Part 3: 15-bit SWAR-in-Nat lane arithmetic and exactness -/

private abbrev W : ℕ := 15
private abbrev B : ℕ := 32768
private abbrev HALF : ℕ := 16384
private abbrev LMASK : ℕ := 16383

private lemma B_eq_pow : B = 2 ^ W := by norm_num
private lemma HALF_eq_pow : HALF = 2 ^ (W - 1) := by norm_num
private lemma shiftLeft_W (x : ℕ) : x <<< W = x * B := by rw [Nat.shiftLeft_eq, ← B_eq_pow]
private lemma shiftRight_W (x : ℕ) : x >>> W = x / B := by rw [Nat.shiftRight_eq_div_pow, ← B_eq_pow]
private lemma shiftRight_Wm1 (x : ℕ) : x >>> (W - 1) = x / HALF := by rw [Nat.shiftRight_eq_div_pow, ← HALF_eq_pow]

private lemma tb_add_mul_lt {u v w i : ℕ} (hu : u < 2 ^ w) (hi : i < w) :
    (u + v * 2 ^ w).testBit i = u.testBit i := by
  rw [Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_eq_decide_div_mod_eq]
  have hpow : 2 ^ w = 2 ^ i * 2 ^ (w - i) := by rw [← pow_add, show i + (w - i) = w by omega]
  have hd : (u + v * 2 ^ w) / 2 ^ i = u / 2 ^ i + (v * 2 ^ (w - i)) := by
    rw [hpow, show v * (2 ^ i * 2 ^ (w - i)) = (v * 2 ^ (w - i)) * 2 ^ i by ring]
    exact Nat.add_mul_div_right u _ (pow_pos (by decide) _)
  have hev : 2 ∣ 2 ^ (w - i) := by
    rw [show w - i = (w - i - 1) + 1 by omega, pow_succ]
    exact ⟨2 ^ (w - i - 1), by ring⟩
  obtain ⟨t, ht⟩ := hev
  rw [hd, ht, show v * (2 * t) = (v * t) * 2 by ring, Nat.add_mul_mod_self_right]

private lemma tb_add_mul_ge {u v w i : ℕ} (hu : u < 2 ^ w) (hi : w ≤ i) :
    (u + v * 2 ^ w).testBit i = v.testBit (i - w) := by
  rw [Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_eq_decide_div_mod_eq]
  have hpow : 2 ^ i = 2 ^ w * 2 ^ (i - w) := by rw [← pow_add, show w + (i - w) = i by omega]
  rw [hpow, ← Nat.div_div_eq_div_mul,
      Nat.add_mul_div_right u v (pow_pos (by decide) _), Nat.div_eq_of_lt hu, zero_add]

private lemma add_mul_div_mod (u v : ℕ) (hu : u < B) :
    (u + v * B) % B = u ∧ (u + v * B) / B = v :=
  ⟨by rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hu],
   by rw [Nat.add_mul_div_right _ _ (by decide : 0 < B), Nat.div_eq_of_lt hu, zero_add]⟩

private lemma sub_split_exact {u1 v1 u2 v2 : ℕ} (hu : u2 ≤ u1) (hv : v2 ≤ v1) :
    (u1 + v1 * B) - (u2 + v2 * B) = (u1 - u2) + (v1 - v2) * B := by
  have h1 : (u1 - u2) + u2 = u1 := Nat.sub_add_cancel hu
  have h2 : (v1 - v2) * B + v2 * B = v1 * B := by rw [← Nat.add_mul, Nat.sub_add_cancel hv]
  omega

private lemma land_shift_split (x y : ℕ) :
    x &&& y = (x % B &&& y % B) + ((x / B) &&& (y / B)) * B := by
  apply Nat.eq_of_testBit_eq; intro i
  rw [B_eq_pow]
  have hlt : x % 2 ^ W &&& y % 2 ^ W < 2 ^ W :=
    lt_of_le_of_lt Nat.and_le_left (Nat.mod_lt _ (pow_pos (by decide) W))
  rw [Nat.testBit_land]
  by_cases hi : i < W
  · rw [tb_add_mul_lt hlt hi, Nat.testBit_land, Nat.testBit_mod_two_pow, Nat.testBit_mod_two_pow]
    simp [hi]
  · rw [tb_add_mul_ge hlt (Nat.le_of_not_lt hi), Nat.testBit_land,
        Nat.testBit_div_two_pow, Nat.testBit_div_two_pow, show i - W + W = i by omega]

private lemma lor_shift_split (x y : ℕ) :
    x ||| y = (x % B ||| y % B) + ((x / B) ||| (y / B)) * B := by
  apply Nat.eq_of_testBit_eq; intro i
  rw [B_eq_pow]
  have hlt : x % 2 ^ W ||| y % 2 ^ W < 2 ^ W :=
    Nat.or_lt_two_pow (Nat.mod_lt _ (pow_pos (by decide) W)) (Nat.mod_lt _ (pow_pos (by decide) W))
  rw [Nat.testBit_lor]
  by_cases hi : i < W
  · rw [tb_add_mul_lt hlt hi, Nat.testBit_lor, Nat.testBit_mod_two_pow, Nat.testBit_mod_two_pow]
    simp [hi]
  · rw [tb_add_mul_ge hlt (Nat.le_of_not_lt hi), Nat.testBit_lor,
        Nat.testBit_div_two_pow, Nat.testBit_div_two_pow, show i - W + W = i by omega]

private lemma lor_half_of_lt {u : ℕ} (hu : u < HALF) : u ||| HALF = u + HALF := by
  apply Nat.eq_of_testBit_eq; intro i
  have hu' : u < 2 ^ 14 := by dsimp only [HALF] at hu; omega
  have h1 : u + HALF = u + 1 * 2 ^ 14 := by dsimp only [HALF]; omega
  have hH : HALF = 2 ^ 14 := by norm_num
  rw [Nat.testBit_lor, h1, hH]
  by_cases hi : i < 14
  · rw [tb_add_mul_lt hu' hi, Nat.testBit_two_pow]
    simp [show 14 ≠ i by omega]
  · by_cases he : i = 14
    · subst he; rw [tb_add_mul_ge hu' le_rfl, Nat.testBit_two_pow]; simp
    · rw [tb_add_mul_ge hu' (by omega), Nat.testBit_two_pow]
      have hf1 : u.testBit i = false :=
        Nat.testBit_eq_false_of_lt (lt_of_lt_of_le hu' (Nat.pow_le_pow_right (by decide) (by omega)))
      have hf2 : (1 : ℕ).testBit (i - 14) = false :=
        Nat.testBit_eq_false_of_lt (calc (1 : ℕ) < 2 ^ 1 := by decide
          _ ≤ 2 ^ (i - 14) := Nat.pow_le_pow_right (by decide) (by omega))
      simp [hf1, hf2, show 14 ≠ i by omega]

private lemma lane_bit_and_half {u v : ℕ} (hu : u < HALF) (hv : v < HALF) :
    ((u + HALF - v) &&& HALF) / HALF = if v ≤ u then 1 else 0 := by
  have hH : HALF = 2 ^ 14 := by norm_num
  split_ifs with h
  · rw [show u + HALF - v = (u - v) + HALF by omega, ← lor_half_of_lt (by omega)]
    have h1 : ((u - v) ||| HALF) &&& HALF = HALF := by
      apply Nat.eq_of_testBit_eq; intro i
      rw [Nat.testBit_land, Nat.testBit_lor, hH, Nat.testBit_two_pow]
      by_cases hi : i = 14
      · subst hi; simp
      · simp [show 14 ≠ i by omega]
    rw [h1, Nat.div_self (by decide : 0 < HALF)]
  · have hlt : u + HALF - v < HALF := by omega
    have h0 : (u + HALF - v) &&& HALF = 0 := by
      apply Nat.eq_of_testBit_eq; intro i
      rw [Nat.testBit_land, Nat.zero_testBit, hH, Nat.testBit_two_pow]
      by_cases hi : i = 14
      · subst hi
        have hf : (u + HALF - v).testBit 14 = false :=
          Nat.testBit_eq_false_of_lt (by dsimp only [HALF] at hlt; omega : u + HALF - v < 2 ^ 14)
        simp [hf]
      · simp [show 14 ≠ i by omega]
    rw [h0, Nat.zero_div]

private lemma land_lmask_add_half {u : ℕ} (hu : u < HALF) : (u + HALF) &&& LMASK = u := by
  rw [← lor_half_of_lt hu]
  have hH : HALF = 2 ^ 14 := by norm_num
  have hL : LMASK = 2 ^ 14 - 1 := by norm_num
  apply Nat.eq_of_testBit_eq; intro i
  rw [Nat.testBit_land, Nat.testBit_lor, hL, Nat.testBit_two_pow_sub_one, hH, Nat.testBit_two_pow]
  by_cases hi : i < 14
  · simp [hi, show 14 ≠ i by omega]
  · have hf : u.testBit i = false :=
      Nat.testBit_eq_false_of_lt (lt_of_lt_of_le (by dsimp only [HALF] at hu; omega : u < 2 ^ 14)
        (Nat.pow_le_pow_right (by decide) (Nat.le_of_not_lt hi)))
    simp [hi, hf]

private def ones : ℕ → ℕ
  | 0 => 0
  | n + 1 => 1 + ones n * B

private lemma ones_add (a b : ℕ) : ones (a + b) = ones a + ones b * B ^ a := by
  induction a with
  | zero => simp [ones]
  | succ a ih => rw [show a + 1 + b = (a + b) + 1 by omega, ones, ih, ones]; ring

private lemma ones_lt_Bn (n : ℕ) : ones n < B ^ n := by
  induction n with
  | zero => simp [ones]
  | succ n ih =>
    rw [ones, pow_succ]
    have : 1 < B := by decide
    nlinarith

private lemma ones_mul_half_lt (n : ℕ) : ones n * HALF < B ^ n := by
  induction n with
  | zero => simp [ones]
  | succ n ih =>
    rw [ones, pow_succ]
    nlinarith

private def onesFast.go (fuel n : ℕ) : ℕ :=
  match fuel with
  | 0 => 0
  | fuel + 1 =>
    if n == 0 then 0
    else if n % 2 == 0 then
      let h := onesFast.go fuel (n / 2)
      h + (h <<< (n / 2 * W))
    else
      let h := onesFast.go fuel (n / 2)
      1 + ((h + (h <<< (n / 2 * W))) <<< W)

private def onesFast (n : ℕ) : ℕ := onesFast.go 20 n

private lemma onesFast_go_eq (fuel n : ℕ) (h : n < 2 ^ fuel) : onesFast.go fuel n = ones n := by
  induction fuel generalizing n with
  | zero => simp at h; subst h; rfl
  | succ fuel ih =>
    rw [onesFast.go]
    by_cases hz : n = 0
    · subst hz; simp [ones]
    · rw [if_neg (beq_iff_eq.not.mpr hz)]
      have hdiv : n / 2 < 2 ^ fuel := by
        have : 2 ^ (fuel + 1) = 2 * 2 ^ fuel := by ring
        omega
      have hih := ih (n / 2) hdiv
      have hpow : 2 ^ (n / 2 * W) = B ^ (n / 2) := by rw [B_eq_pow, ← pow_mul, mul_comm]
      by_cases hev : n % 2 = 0
      · rw [if_pos (beq_iff_eq.mpr hev)]; dsimp only
        rw [hih, Nat.shiftLeft_eq, hpow, ← ones_add, show n / 2 + n / 2 = n by omega]
      · rw [if_neg (beq_iff_eq.not.mpr hev)]; dsimp only
        rw [hih, shiftLeft_W, Nat.shiftLeft_eq, hpow, ← ones_add, ← ones,
            show (n / 2 + n / 2).succ = n by omega]

private lemma onesFast_eq (n : ℕ) (h : n < 2 ^ 20) : onesFast n = ones n :=
  onesFast_go_eq 20 n h

private def lane (x i : ℕ) : ℕ := (x / B ^ i) % B

private def AllBelow (n x : ℕ) : Prop :=
  x < B ^ n ∧ ∀ i < n, lane x i < HALF

private lemma AllBelow_zero {x : ℕ} : AllBelow 0 x ↔ x = 0 := by
  unfold AllBelow; simp

private lemma AllBelow_succ {n x : ℕ} :
    AllBelow (n + 1) x ↔ x % B < HALF ∧ AllBelow n (x / B) := by
  constructor
  · intro ⟨hxb, hl⟩
    refine ⟨by simpa [lane] using hl 0 (Nat.succ_pos n), ?_, ?_⟩
    · have : B ^ (n + 1) = B * B ^ n := by ring
      exact Nat.div_lt_of_lt_mul (by omega)
    · intro i hi
      have h := hl (i + 1) (Nat.succ_lt_succ hi)
      simpa [lane, pow_succ', Nat.div_div_eq_div_mul] using h
  · intro ⟨h0, hxb, hl⟩
    refine ⟨?_, ?_⟩
    · have hdm := Nat.div_add_mod x B
      have hpow : B ^ (n + 1) = B * B ^ n := by ring
      nlinarith
    · intro i hi
      cases i with
      | zero => simpa [lane] using h0
      | succ i =>
        have h := hl i (Nat.lt_of_succ_lt_succ hi)
        simpa [lane, pow_succ', Nat.div_div_eq_div_mul] using h

private lemma AllBelow_of_land_half {n x : ℕ} (hxb : x < B ^ n)
    (hbit : x &&& (ones n * HALF) = 0) : AllBelow n x := by
  induction n generalizing x with
  | zero => exact AllBelow_zero.mpr (by simpa using hxb)
  | succ n ih =>
    rw [ones] at hbit
    have he : (1 + ones n * B) * HALF = HALF + (ones n * HALF) * B := by ring
    rw [he, land_shift_split] at hbit
    have ⟨hmH, hdH⟩ := add_mul_div_mod HALF (ones n * HALF) (by decide)
    rw [hmH, hdH] at hbit
    have hlo_lt : x % B &&& HALF < B := lt_of_le_of_lt Nat.and_le_right (by decide)
    have hlo : x % B &&& HALF = 0 := by
      have := congrArg (· % B) hbit
      rwa [(add_mul_div_mod _ _ hlo_lt).1, Nat.zero_mod] at this
    have hhi : (x / B) &&& (ones n * HALF) = 0 := by
      have := congrArg (· / B) hbit
      rwa [(add_mul_div_mod _ _ hlo_lt).2, Nat.zero_div] at this
    have hlt0 : x % B < HALF := by
      by_contra hge
      have hltB : x % B < B := Nat.mod_lt x (by decide)
      have hsub_lt : x % B - HALF < 2 ^ 14 := by dsimp only [B, HALF] at hge hltB ⊢; omega
      have htb : (x % B).testBit 14 = true := by
        have h1 : x % B = (x % B - HALF) + 1 * 2 ^ 14 := by dsimp only [HALF] at hge ⊢; omega
        rw [h1, tb_add_mul_ge hsub_lt le_rfl]; simp
      have hf : (x % B &&& HALF).testBit 14 = false := by rw [hlo]; exact Nat.zero_testBit 14
      rw [Nat.testBit_land, htb, show HALF = 2 ^ 14 by norm_num, Nat.testBit_two_pow] at hf
      simp at hf
    have hdiv_lt : x / B < B ^ n := by
      have : B ^ (n + 1) = B * B ^ n := by ring
      exact Nat.div_lt_of_lt_mul (by omega)
    exact AllBelow_succ.mpr ⟨hlt0, ih hdiv_lt hhi⟩

private lemma AllBelow_le_one_of_sub {n x : ℕ} (hx : AllBelow n x)
    (hsub : x - (x &&& ones n) = 0) : ∀ i < n, lane x i ≤ 1 := by
  induction n generalizing x with
  | zero => intro i hi; omega
  | succ n ih =>
    obtain ⟨_, hrest⟩ := AllBelow_succ.mp hx
    have heq : x &&& ones (n + 1) = x := Nat.le_antisymm Nat.and_le_left (Nat.le_of_sub_eq_zero hsub)
    rw [ones, land_shift_split] at heq
    have ⟨hm1, hd1⟩ := add_mul_div_mod 1 (ones n) (by decide)
    rw [hm1, hd1] at heq
    have hlo_lt : x % B &&& 1 < B := lt_of_le_of_lt Nat.and_le_right (by decide)
    have hlo_eq : x % B &&& 1 = x % B := by
      have := congrArg (· % B) heq
      rwa [(add_mul_div_mod _ _ hlo_lt).1] at this
    have hhi_eq : (x / B) &&& ones n = x / B := by
      have := congrArg (· / B) heq
      rwa [(add_mul_div_mod _ _ hlo_lt).2] at this
    intro i hi
    cases i with
    | zero =>
      simp only [lane, pow_zero, Nat.div_one]
      rw [← hlo_eq]; exact Nat.and_le_right
    | succ i =>
      have h := ih hrest (by rw [hhi_eq]; simp) i (Nat.lt_of_succ_lt_succ hi)
      simpa [lane, pow_succ', Nat.div_div_eq_div_mul] using h

private lemma le_lor_ones_half (n a b : ℕ) (ha : AllBelow n a) (hb : AllBelow n b) :
    b ≤ a ||| (ones n * HALF) := by
  induction n generalizing a b with
  | zero => rw [AllBelow_zero] at ha hb; subst ha hb; simp
  | succ n ih =>
    obtain ⟨ha0, ha'⟩ := AllBelow_succ.mp ha
    obtain ⟨hb0, hb'⟩ := AllBelow_succ.mp hb
    have hM : ones (n + 1) * HALF = HALF + (ones n * HALF) * B := by rw [ones]; ring
    rw [hM, lor_shift_split]
    have ⟨hmH, hdH⟩ := add_mul_div_mod HALF (ones n * HALF) (by decide)
    rw [hmH, hdH, lor_half_of_lt ha0]
    have hih := ih (a / B) (b / B) ha' hb'
    have hsb : b = b % B + (b / B) * B := by have := Nat.div_add_mod b B; nlinarith
    have hmul : (b / B) * B ≤ (a / B ||| ones n * HALF) * B := Nat.mul_le_mul_right B hih
    have hadd : b % B ≤ a % B + HALF := Nat.le_add_left_of_le (le_of_lt hb0)
    calc b = b % B + (b / B) * B := hsb
      _ ≤ (a % B + HALF) + (a / B ||| ones n * HALF) * B := Nat.add_le_add hadd hmul

private lemma and_ones_half_mod_half (n z : ℕ) : (z &&& (ones n * HALF)) % HALF = 0 := by
  have hH : HALF = 2 ^ 14 := by norm_num
  apply Nat.eq_of_testBit_eq; intro i
  rw [hH, Nat.testBit_mod_two_pow, Nat.zero_testBit]
  by_cases hi : i < 14
  · simp only [hi, decide_true, Bool.true_and, Nat.testBit_land]
    have hz : (ones n * 2 ^ 14).testBit i = false := by
      rw [show ones n * 2 ^ 14 = 0 + ones n * 2 ^ 14 by ring,
          tb_add_mul_lt (pow_pos (by decide) 14) hi, Nat.zero_testBit]
    change (z.testBit i && (ones n * 2 ^ 14).testBit i) = false
    rw [hz, Bool.and_false]
  · simp [hi]

private lemma bit_div_le_ones (n z : ℕ) (hz : z < B ^ n) :
    ((z &&& (ones n * HALF)) / HALF) ≤ ones n := by
  induction n generalizing z with
  | zero =>
    have : z = 0 := by simpa using hz
    subst this; simp [ones]
  | succ n ih =>
    have hM : ones (n + 1) * HALF = HALF + (ones n * HALF) * B := by rw [ones]; ring
    rw [hM, land_shift_split]
    have ⟨hmH, hdH⟩ := add_mul_div_mod HALF (ones n * HALF) (by decide)
    rw [hmH, hdH]
    have hdiv_lt : z / B < B ^ n := by
      have : B ^ (n + 1) = B * B ^ n := by ring
      exact Nat.div_lt_of_lt_mul (by omega)
    have hih := ih (z / B) hdiv_lt
    have hlo : (z % B &&& HALF) / HALF ≤ 1 := by
      have : z % B &&& HALF ≤ 1 * HALF := by rw [one_mul]; exact Nat.and_le_right
      exact Nat.div_le_of_le_mul this
    obtain ⟨q, hq⟩ := Nat.dvd_of_mod_eq_zero (and_ones_half_mod_half n (z / B))
    have hqd : (z / B &&& ones n * HALF) / HALF = q := by
      rw [hq]; exact Nat.mul_div_cancel_left q (by decide : 0 < HALF)
    have hsplit : ((z % B &&& HALF) + (z / B &&& ones n * HALF) * B) / HALF =
        (z % B &&& HALF) / HALF + q * B := by
      rw [hq, show (z % B &&& HALF) + HALF * q * B = (z % B &&& HALF) + (q * B) * HALF by ring]
      exact Nat.add_mul_div_right _ _ (by decide : 0 < HALF)
    rw [hsplit, ones, ← hqd]
    exact Nat.add_le_add hlo (Nat.mul_le_mul_right B hih)

private def swarAdiff (M L a b : ℕ) : ℕ :=
  let d1 := (a ||| M) - b
  let d2 := (b ||| M) - a
  let s := (d1 &&& M) >>> (W - 1)
  let pm := s * LMASK
  let nm := L - pm
  (d1 &&& pm) ||| (d2 &&& nm)

private lemma swarAdiff_split {n a b : ℕ} (ha : AllBelow (n + 1) a) (hb : AllBelow (n + 1) b) :
    swarAdiff (ones (n + 1) * HALF) (ones (n + 1) * LMASK) a b =
    adiff (a % B) (b % B) + swarAdiff (ones n * HALF) (ones n * LMASK) (a / B) (b / B) * B := by
  obtain ⟨ha0, ha'⟩ := AllBelow_succ.mp ha
  obtain ⟨hb0, hb'⟩ := AllBelow_succ.mp hb
  have hM_split : ones (n + 1) * HALF = HALF + (ones n * HALF) * B := by rw [ones]; ring
  have hL_split : ones (n + 1) * LMASK = LMASK + (ones n * LMASK) * B := by rw [ones]; ring
  have ha_sp : a = a % B + (a / B) * B := by have := Nat.div_add_mod a B; nlinarith
  have hb_sp : b = b % B + (b / B) * B := by have := Nat.div_add_mod b B; nlinarith
  have ⟨hmH, hdH⟩ := add_mul_div_mod HALF (ones n * HALF) (by decide)
  have ⟨hmL, hdL⟩ := add_mul_div_mod LMASK (ones n * LMASK) (by decide)
  have hle1 : b / B ≤ (a / B) ||| (ones n * HALF) := le_lor_ones_half n (a / B) (b / B) ha' hb'
  have hle2 : a / B ≤ (b / B) ||| (ones n * HALF) := le_lor_ones_half n (b / B) (a / B) hb' ha'
  have hd10_lt : a % B + HALF - b % B < B := by dsimp only [B, HALF] at ha0 hb0 ⊢; omega
  have hd20_lt : b % B + HALF - a % B < B := by dsimp only [B, HALF] at ha0 hb0 ⊢; omega
  have hble1 : b % B ≤ a % B + HALF := Nat.le_add_left_of_le (le_of_lt hb0)
  have hale2 : a % B ≤ b % B + HALF := Nat.le_add_left_of_le (le_of_lt ha0)
  have hd1_eq : (a ||| ones (n + 1) * HALF) - b =
      (a % B + HALF - b % B) + ((a / B ||| ones n * HALF) - b / B) * B := by
    rw [hM_split, lor_shift_split, hmH, hdH, lor_half_of_lt ha0]
    conv_lhs => rw [hb_sp]
    exact sub_split_exact hble1 hle1
  have hd2_eq : (b ||| ones (n + 1) * HALF) - a =
      (b % B + HALF - a % B) + ((b / B ||| ones n * HALF) - a / B) * B := by
    rw [hM_split, lor_shift_split, hmH, hdH, lor_half_of_lt hb0]
    conv_lhs => rw [ha_sp]
    exact sub_split_exact hale2 hle2
  have ⟨hm1, hd1⟩ := add_mul_div_mod (a % B + HALF - b % B) ((a / B ||| ones n * HALF) - b / B) hd10_lt
  have ⟨hm2, hd2⟩ := add_mul_div_mod (b % B + HALF - a % B) ((b / B ||| ones n * HALF) - a / B) hd20_lt
  have hd1'_lt : (a / B ||| ones n * HALF) - b / B < B ^ n := by
    have hpow : B ^ n = 2 ^ (n * W) := by rw [B_eq_pow, ← pow_mul, mul_comm]
    have haM : (a / B) ||| (ones n * HALF) < B ^ n :=
      hpow ▸ Nat.or_lt_two_pow (hpow ▸ ha'.1) (hpow ▸ ones_mul_half_lt n)
    exact lt_of_le_of_lt (Nat.sub_le _ _) haM
  have hs'_le : (((a / B ||| ones n * HALF) - b / B) &&& (ones n * HALF)) / HALF ≤ ones n :=
    bit_div_le_ones n _ hd1'_lt
  have hs0_eq : ((a % B + HALF - b % B) &&& HALF) / HALF = if b % B ≤ a % B then 1 else 0 :=
    lane_bit_and_half ha0 hb0
  have hs0_le : ((a % B + HALF - b % B) &&& HALF) / HALF ≤ 1 := by
    rw [hs0_eq]; split_ifs <;> omega
  have hpm0_le : (((a % B + HALF - b % B) &&& HALF) / HALF) * LMASK ≤ LMASK := by
    have := Nat.mul_le_mul_right LMASK hs0_le; simpa using this
  have hpm0_lt : (((a % B + HALF - b % B) &&& HALF) / HALF) * LMASK < B :=
    lt_of_le_of_lt hpm0_le (by decide)
  have hnm0_lt : LMASK - (((a % B + HALF - b % B) &&& HALF) / HALF) * LMASK < B :=
    lt_of_le_of_lt (Nat.sub_le _ _) (by decide)
  have hs_split :
      ((((a % B + HALF - b % B) &&& HALF) +
        (((a / B ||| ones n * HALF) - b / B) &&& (ones n * HALF)) * B) / HALF) =
      (((a % B + HALF - b % B) &&& HALF) / HALF) +
      ((((a / B ||| ones n * HALF) - b / B) &&& (ones n * HALF)) / HALF) * B := by
    obtain ⟨q, hq⟩ := Nat.dvd_of_mod_eq_zero (and_ones_half_mod_half n ((a / B ||| ones n * HALF) - b / B))
    have hqd : (((a / B ||| ones n * HALF) - b / B) &&& (ones n * HALF)) / HALF = q := by
      rw [hq]; exact Nat.mul_div_cancel_left q (by decide : 0 < HALF)
    rw [hqd, hq, show ((a % B + HALF - b % B) &&& HALF) + HALF * q * B =
      ((a % B + HALF - b % B) &&& HALF) + (q * B) * HALF by ring]
    exact Nat.add_mul_div_right _ _ (by decide : 0 < HALF)
  have hlow_eq :
      ((a % B + HALF - b % B) &&& ((((a % B + HALF - b % B) &&& HALF) / HALF) * LMASK)) |||
      ((b % B + HALF - a % B) &&& (LMASK - (((a % B + HALF - b % B) &&& HALF) / HALF) * LMASK)) =
      adiff (a % B) (b % B) := by
    rw [hs0_eq]
    split_ifs with hba
    · simp only [one_mul, Nat.sub_self, Nat.and_zero, Nat.or_zero]
      rw [show a % B + HALF - b % B = (a % B - b % B) + HALF by omega,
          land_lmask_add_half (lt_of_le_of_lt (Nat.sub_le _ _) ha0)]
      unfold adiff; split_ifs <;> omega
    · simp only [zero_mul, Nat.and_zero, Nat.zero_or, Nat.sub_zero]
      rw [show b % B + HALF - a % B = (b % B - a % B) + HALF by omega,
          land_lmask_add_half (lt_of_le_of_lt (Nat.sub_le _ _) hb0)]
      unfold adiff; rw [if_pos (by omega)]
  have hc1 : (a % B + HALF - b % B) &&& ((((a % B + HALF - b % B) &&& HALF) / HALF) * LMASK) < B :=
    lt_of_le_of_lt Nat.and_le_right hpm0_lt
  have hc2 : (b % B + HALF - a % B) &&& (LMASK - (((a % B + HALF - b % B) &&& HALF) / HALF) * LMASK) < B :=
    lt_of_le_of_lt Nat.and_le_right hnm0_lt
  set s0 := ((a % B + HALF - b % B) &&& HALF) / HALF
  set s' := (((a / B ||| ones n * HALF) - b / B) &&& (ones n * HALF)) / HALF
  simp only [swarAdiff, shiftRight_Wm1]
  rw [hd1_eq, hd2_eq, hM_split, hL_split]
  have hdm : ((a % B + HALF - b % B) + ((a / B ||| ones n * HALF) - b / B) * B) &&&
      (HALF + ones n * HALF * B) =
    ((a % B + HALF - b % B) &&& HALF) +
      (((a / B ||| ones n * HALF) - b / B) &&& ones n * HALF) * B := by
    rw [land_shift_split, hm1, hd1, hmH, hdH]
  rw [hdm, hs_split]
  have hmul_sp : (s0 + s' * B) * LMASK = s0 * LMASK + s' * LMASK * B := by ring
  rw [hmul_sp, sub_split_exact hpm0_le (Nat.mul_le_mul_right LMASK hs'_le)]
  have hl1 : ((a % B + HALF - b % B) + ((a / B ||| ones n * HALF) - b / B) * B) &&&
      (s0 * LMASK + s' * LMASK * B) =
    ((a % B + HALF - b % B) &&& (s0 * LMASK)) +
      (((a / B ||| ones n * HALF) - b / B) &&& (s' * LMASK)) * B := by
    rw [land_shift_split, hm1, hd1, (add_mul_div_mod _ _ hpm0_lt).1, (add_mul_div_mod _ _ hpm0_lt).2]
  have hl2 : ((b % B + HALF - a % B) + ((b / B ||| ones n * HALF) - a / B) * B) &&&
      ((LMASK - s0 * LMASK) + (ones n * LMASK - s' * LMASK) * B) =
    ((b % B + HALF - a % B) &&& (LMASK - s0 * LMASK)) +
      (((b / B ||| ones n * HALF) - a / B) &&& (ones n * LMASK - s' * LMASK)) * B := by
    rw [land_shift_split, hm2, hd2, (add_mul_div_mod _ _ hnm0_lt).1, (add_mul_div_mod _ _ hnm0_lt).2]
  rw [hl1, hl2, lor_shift_split,
      (add_mul_div_mod _ _ hc1).1, (add_mul_div_mod _ _ hc1).2,
      (add_mul_div_mod _ _ hc2).1, (add_mul_div_mod _ _ hc2).2,
      hlow_eq]

private lemma swarAdiff_spec (n a b : ℕ) (ha : AllBelow n a) (hb : AllBelow n b) :
    AllBelow n (swarAdiff (ones n * HALF) (ones n * LMASK) a b) ∧
    ∀ i < n, lane (swarAdiff (ones n * HALF) (ones n * LMASK) a b) i = adiff (lane a i) (lane b i) := by
  induction n generalizing a b with
  | zero =>
    rw [AllBelow_zero] at ha hb; subst ha hb
    refine ⟨AllBelow_zero.mpr (by simp [swarAdiff, ones]), fun i hi => by omega⟩
  | succ n ih =>
    obtain ⟨ha0, ha'⟩ := AllBelow_succ.mp ha
    obtain ⟨hb0, hb'⟩ := AllBelow_succ.mp hb
    obtain ⟨ih_ab, ih_lane⟩ := ih (a / B) (b / B) ha' hb'
    rw [swarAdiff_split ha hb]
    have hlow_lt : adiff (a % B) (b % B) < HALF := by unfold adiff; split_ifs <;> omega
    have hlow_B : adiff (a % B) (b % B) < B := lt_trans hlow_lt (by decide)
    have ⟨hmR, hdR⟩ := add_mul_div_mod (adiff (a % B) (b % B))
      (swarAdiff (ones n * HALF) (ones n * LMASK) (a / B) (b / B)) hlow_B
    refine ⟨AllBelow_succ.mpr ⟨by rwa [hmR], by rwa [hdR]⟩, fun i hi => ?_⟩
    cases i with
    | zero => simp [lane, hmR]
    | succ i =>
      have h := ih_lane i (Nat.lt_of_succ_lt_succ hi)
      have hstep : lane (adiff (a % B) (b % B) + swarAdiff (ones n * HALF) (ones n * LMASK) (a / B) (b / B) * B) (i + 1) =
          lane (swarAdiff (ones n * HALF) (ones n * LMASK) (a / B) (b / B)) i := by
        unfold lane; rw [pow_succ', ← Nat.div_div_eq_div_mul, hdR]
      rw [hstep, h]; unfold lane; rw [pow_succ', ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul]

/-! ### Part 4: Odlyzko {0, 2}-prefix induction -/

private lemma odlyzko_step (k0 m t : ℕ) (h0 : G k0 0 = if Even k0 then 1 else 0)
    (h1 : G k0 1 = 1) (htail : ∀ j, 2 ≤ j → j ≤ 2 + m → G k0 j = 0 ∨ G k0 j = 2)
    (ht : t ≤ m) :
    (G (k0 + t) 0 = if Even (k0 + t) then 1 else 0) ∧ G (k0 + t) 1 = 1 ∧
      ∀ j, 2 ≤ j → j ≤ 2 + (m - t) → G (k0 + t) j = 0 ∨ G (k0 + t) j = 2 := by
  induction t with
  | zero => simpa using ⟨h0, h1, htail⟩
  | succ t ih =>
    obtain ⟨ih0, ih1, iht⟩ := ih (by omega)
    have h2 : G (k0 + t) 2 = 0 ∨ G (k0 + t) 2 = 2 := iht 2 (by omega) (by omega)
    refine ⟨?_, ?_, ?_⟩
    · rw [show k0 + (t + 1) = (k0 + t) + 1 by omega]
      change Int.natAbs ((G (k0 + t) 1 : ℤ) - G (k0 + t) 0) = _
      rw [ih0, ih1]
      by_cases he : Even (k0 + t)
      · have hne : ¬ Even (k0 + t + 1) := by obtain ⟨r, hr⟩ := he; intro ⟨s, hs⟩; omega
        simp [he, hne]
      · have he' : Even (k0 + t + 1) := by
          have : (k0 + t) % 2 = 1 := by rw [Nat.even_iff] at he; omega
          exact ⟨(k0 + t + 1) / 2, by omega⟩
        simp [he, he']
    · rw [show k0 + (t + 1) = (k0 + t) + 1 by omega]
      change Int.natAbs ((G (k0 + t) 2 : ℤ) - G (k0 + t) 1) = 1
      rw [ih1]; rcases h2 with h2 | h2 <;> simp [h2]
    · intro j hjlo hjhi
      rw [show k0 + (t + 1) = (k0 + t) + 1 by omega]
      change Int.natAbs ((G (k0 + t) (j + 1) : ℤ) - G (k0 + t) j) = 0 ∨
        Int.natAbs ((G (k0 + t) (j + 1) : ℤ) - G (k0 + t) j) = 2
      rcases iht j hjlo (by omega) with ha | ha <;>
        rcases iht (j + 1) (by omega) (by omega) with hb | hb <;>
        rw [ha, hb] <;> decide

/-! ### Part 5: Packing H 0, SWAR iteration, and kernel verification -/

private def packH0 (prev s : ℕ) : ℕ → ℕ
  | 0 => 0
  | n + 1 =>
    let cur := phiFast (s + 1) / 2
    adiff prev cur + (packH0 cur (s + 1) n <<< W)

private def packH0Chunk (s n : ℕ) : ℕ :=
  packH0 (phiFast s / 2) s n

private lemma packH0_lane (prev s n : ℕ) (hbound : ∀ i < n,
    adiff (if i = 0 then prev else phiFast (s + i) / 2) (phiFast (s + i + 1) / 2) < B) :
    ∀ i < n, lane (packH0 prev s n) i =
      adiff (if i = 0 then prev else phiFast (s + i) / 2) (phiFast (s + i + 1) / 2) := by
  induction n generalizing prev s with
  | zero => intro i hi; omega
  | succ n ih =>
    rw [packH0, shiftLeft_W]
    have h0 : adiff prev (phiFast (s + 1) / 2) < B := by simpa using hbound 0 (Nat.succ_pos n)
    have ⟨hm, hd⟩ := add_mul_div_mod (adiff prev (phiFast (s + 1) / 2))
      (packH0 (phiFast (s + 1) / 2) (s + 1) n) h0
    intro i hi
    cases i with
    | zero => simpa [lane, hm]
    | succ i =>
      have h := ih (phiFast (s + 1) / 2) (s + 1) (fun j hj => by
        have hb' := hbound (j + 1) (Nat.succ_lt_succ hj)
        rw [show s + (j + 1) = s + 1 + j by omega] at hb'
        by_cases hj0 : j = 0
        · subst hj0; simpa using hb'
        · simpa [hj0] using hb') i (Nat.lt_of_succ_lt_succ hi)
      have hstep : lane (adiff prev (phiFast (s + 1) / 2) + packH0 (phiFast (s + 1) / 2) (s + 1) n * B) (i + 1) =
          lane (packH0 (phiFast (s + 1) / 2) (s + 1) n) i := by
        unfold lane; rw [pow_succ', ← Nat.div_div_eq_div_mul, hd]
      rw [hstep, h]
      by_cases hi0 : i = 0
      · subst hi0; simp [show s + 1 = s + 0 + 1 by omega]
      · simp [hi0, show s + 1 + i = s + (i + 1) by omega]

private def swarStep (M L mask x : ℕ) : ℕ :=
  swarAdiff M L (x &&& mask) (x >>> W)

private def swarIter : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ
  | 0, _, _, _, x => x
  | k + 1, M, L, mask, x =>
    let M' := M >>> W
    let L' := L >>> W
    let mask' := mask >>> W
    swarIter k M' L' mask' (swarStep M' L' mask' x)

private lemma land_mask_lane (m x j : ℕ) (hj : j < m) :
    lane (x &&& (B ^ m - 1)) j = lane x j := by
  unfold lane
  have he : B ^ m = 2 ^ (m * W) := by rw [B_eq_pow, ← pow_mul, mul_comm]
  rw [he, Nat.and_two_pow_sub_one_eq_mod, ← he]
  have hpow : B ^ m = B ^ j * B ^ (m - j) := by rw [← pow_add, show j + (m - j) = m by omega]
  rw [hpow, Nat.mod_mul_right_div_self]
  have hpow2 : B ^ (m - j) = B * B ^ (m - j - 1) := by rw [← pow_succ']; congr 1; omega
  rw [hpow2, Nat.mod_mul_right_mod]

private lemma swarIter_spec (k n x : ℕ) (hx : AllBelow (n + k) x) :
    let o := ones (n + k)
    let y := swarIter k (o * HALF) (o * LMASK) (B ^ (n + k) - 1) x
    AllBelow n y ∧ ∀ i < n, lane y i =
      Nat.iterate (fun f j => adiff (f j) (f (j + 1))) k (lane x) i := by
  induction k generalizing n x with
  | zero =>
    change AllBelow n x ∧ ∀ i < n, lane x i = lane x i
    exact ⟨by simpa using hx, fun _ _ => rfl⟩
  | succ k ih =>
    have hM' : (ones (n + (k + 1)) * HALF) >>> W = ones (n + k) * HALF := by
      rw [shiftRight_W, show n + (k + 1) = (n + k) + 1 by omega, ones]
      have : (1 + ones (n + k) * B) * HALF = HALF + (ones (n + k) * HALF) * B := by ring
      rw [this]; exact (add_mul_div_mod HALF _ (by decide)).2
    have hL' : (ones (n + (k + 1)) * LMASK) >>> W = ones (n + k) * LMASK := by
      rw [shiftRight_W, show n + (k + 1) = (n + k) + 1 by omega, ones]
      have : (1 + ones (n + k) * B) * LMASK = LMASK + (ones (n + k) * LMASK) * B := by ring
      rw [this]; exact (add_mul_div_mod LMASK _ (by decide)).2
    have hmask' : (B ^ (n + (k + 1)) - 1) >>> W = B ^ (n + k) - 1 := by
      rw [shiftRight_W, show n + (k + 1) = (n + k) + 1 by omega, pow_succ]
      have hpos : 1 ≤ B ^ (n + k) := pow_pos (by decide : 0 < B) _
      have he : B ^ (n + k) * B - 1 = (B - 1) + (B ^ (n + k) - 1) * B := by
        have h1 : B ^ (n + k) * B = B + (B ^ (n + k) - 1) * B := by
          rw [show B + (B ^ (n + k) - 1) * B = (1 + (B ^ (n + k) - 1)) * B by ring,
              Nat.add_sub_of_le hpos]
        rw [h1, ← Nat.sub_add_comm (by decide : 1 ≤ B)]
      rw [he]; exact (add_mul_div_mod (B - 1) _ (by decide)).2
    have ha_ab : AllBelow (n + k) (x &&& (B ^ (n + k) - 1)) := by
      have he : B ^ (n + k) = 2 ^ ((n + k) * W) := by rw [B_eq_pow, ← pow_mul, mul_comm]
      refine ⟨by rw [he, Nat.and_two_pow_sub_one_eq_mod]; exact Nat.mod_lt _ (pow_pos (by decide) _),
              fun i hi => by rw [land_mask_lane (n + k) x i hi]; exact hx.2 i (by omega)⟩
    have hb_ab : AllBelow (n + k) (x >>> W) := by
      rw [shiftRight_W]
      exact (AllBelow_succ.mp (by simpa [show n + (k + 1) = (n + k) + 1 by omega] using hx)).2
    have hstep := swarAdiff_spec (n + k) (x &&& (B ^ (n + k) - 1)) (x >>> W) ha_ab hb_ab
    have hih := ih n (swarStep (ones (n + k) * HALF) (ones (n + k) * LMASK) (B ^ (n + k) - 1) x) hstep.1
    have hunfold : swarIter (k + 1) (ones (n + (k + 1)) * HALF) (ones (n + (k + 1)) * LMASK)
        (B ^ (n + (k + 1)) - 1) x =
      swarIter k (ones (n + k) * HALF) (ones (n + k) * LMASK) (B ^ (n + k) - 1)
        (swarStep (ones (n + k) * HALF) (ones (n + k) * LMASK) (B ^ (n + k) - 1) x) := by
      simp only [swarIter, hM', hL', hmask']
    dsimp only
    rw [hunfold]
    refine ⟨hih.1, fun i hi => ?_⟩
    rw [hih.2 i hi]
    have hfun : ∀ m j, j + m < n + k →
        Nat.iterate (fun f r => adiff (f r) (f (r + 1))) m
          (lane (swarStep (ones (n + k) * HALF) (ones (n + k) * LMASK) (B ^ (n + k) - 1) x)) j =
        Nat.iterate (fun f r => adiff (f r) (f (r + 1))) (m + 1) (lane x) j := by
      intro m
      induction m with
      | zero =>
        intro j hj
        simp only [Function.iterate_zero_apply, swarStep]
        rw [hstep.2 j hj, land_mask_lane (n + k) x j hj, shiftRight_W]
        rw [show (0 + 1) = 1 by rfl, Function.iterate_one]
        congr 1; unfold lane; rw [pow_succ', Nat.div_div_eq_div_mul]
      | succ m ihm =>
        intro j hj
        rw [Function.iterate_succ_apply', Function.iterate_succ_apply',
            ihm j (by omega), ihm (j + 1) (by omega)]
    exact hfun k i (by omega)

private lemma iterate_adiff_H (k j : ℕ) :
    Nat.iterate (fun f r => adiff (f r) (f (r + 1))) k (H 0) j = H k j := by
  induction k generalizing j with
  | zero => rfl
  | succ k ih => rw [Function.iterate_succ_apply', ih j, ih (j + 1), H_succ]

private lemma iterate_adiff_congr (k : ℕ) (f g : ℕ → ℕ) (j : ℕ)
    (heq : ∀ r, j ≤ r → r ≤ j + k → f r = g r) :
    Nat.iterate (fun h r => adiff (h r) (h (r + 1))) k f j =
    Nat.iterate (fun h r => adiff (h r) (h (r + 1))) k g j := by
  induction k generalizing j with
  | zero => exact heq j le_rfl le_rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply',
        ih j (fun r h1 h2 => heq r h1 (by omega)),
        ih (j + 1) (fun r h1 h2 => heq r (by omega) (by omega))]

private def p0 : ℕ := 0x9c6138c4638dbc1ed82d602e188931f58437c8a38eac042000a878493ef27dd465a28203d81f2c4adc61e88800b401a4c79813ed2a443a801a102ef0ad6293498e8ef4082819288c995692a24417818400fc1d4f50467f08d630f9e180c766928d16b0223834b04da17f44aa0a308d59042c08523774cbc251e3420292899026a34e0693c0d9801f0076047e0dbc276c44203b304751d3f560a78208f80b6418c87c195031db820181d903b4118c36949558fe40a5c19c88e793df28133efe06901f41aa448c49bd933812f41bd8859938319981f94188831214dc45009618bf109ba16984c58f1c2670337a26ec92723b44d8081d8af5030003de721538326bc4b78492046c114838506c208940534096c76f957e2afb3a5c1fcc75017fc3928a1c0e9809ba21246240e4c280d3b4a02400841d2b53be9570f400e60111070e130014901e0831604f21eed55aa9ee9059105c136e408ccf02190312c0f1847421d44b509b68e9202220414853946226304380402046c14cc3d086ca08c809d41b086e793e72d1d3dba2dc04da104433f079f8af308b41f38828119426283f9018600f71d1b4d9e8d68fd00668024873c93c31b80207026c879520af51aeaad8fe30c6014b022c099021302c3626a47bf222051909108be501e003ba67ed1d91e7838e8458851519984a007540ace0dda15f879795902b1f3a2005441140df830f0a190e8808b025f8999934b26dc39b4097834819563cb49ae916f0dbc0fd471614891b901dae0ddc1bc188c4c388160968099a14243ce0c3426b5471a40c87c122204f30a1490a501b0042470612a51f5036d83de06ea201c4b3c5da875c0aa4135652d51d32880351c223844812643bf89c18e5b0bee1eec76090b11e60296607ac1641dd94ff29be92bd1020160881092c71b04246813201f81cfb5706ae08e7d03d8141052e0c3026cf39f0269c7bb17ac370c9530f2d049803c661ed27828bc44383de85cd1c5848b84470393088e111c73c96322ba44308360049e12683998a180e8001e00f388ae934d1fec2c8406283601cdc42988df8fd30f68146c5500f291b042b0837386271f9559caab60d7008d412984060ca21e482da810e0438234f4d168c70ee2063403d470892f425f8485030403301f294d0e66f88640810171084195e3268031d42bb04d107b024909de8e7109a01ed08aa15602abf39c0060418c187844107860c600e8c117e5e6509f18c8268c37004d11ad450b897c0c88044c10384ce0c30249035de223c8dc25444b8499f8fb80190020e525cf9b2775453a33c03961cd754f67ba0a2809a80f5072c14bc2268292a266c533121435cc84b0ef10fe4226887991f1235c33800a401401c344f38a11917b0fc01c9474290fc18101ce61fcc45010a43ad8a280e7c0b6415c84a40f702a65399620f883423784c107d18a4701b00360732133821fc42d832a02281ca44b0066b08a403600456656d368296841a039a86e1141032e89968ed70a8022807080f0c21242f0602840901e815232a009135105214b4761941314b812a426505f11bfc4e78a92906f0b640e8832b0b2426573ade12f04e61ba83ef48f10d1900880df888c935f27b947e243284cd14884050738089d06180d5c75316262c4b396c21ec43e113837c059d07480b901d1889c938f271d419e17e80f01cb34d9e8648f930bc409d86e012ac1aec23902c686d71e445228a8c8da3067c0cf62a6ca16263d3aa228c87ad19e040e09c78dcf00e0048078e12c81df634543d2870f21414d826d20abc0dd416885ec11b82a1d394e038814412d4357898c8e53098a252c94093ad280741560b9009112f2393096310d40de0113068392f3153011c026204d41cbf53fe8120a540b48131444a8e74285b472641f87ab21904cc09ce0e50034805a05f7907722c03fe0352055820bb4c4a6ac8894087c162a55c5038240c2cea26145e2135c3d68a500dd60608178089393171c44255807901a4198c436090513201536130864b91f01bd422460fac24c1d3d56229768bb509941b3854e0d542615391e1e107891bf03f588c90bee01e4052c5ed91e82957464e40784c2175641b44f886540960114078494f128d43f243660635140435509588e4301f810508d91306260b3c7601801741ae841d09b011440f84177053d0e221aa0276c2bc84ac1d835826a0c0c5007140e283600c001a4c1f9a22c473422354c029558ff905f005b876194fd2814409826d02021c7f4bf660307f00ad01b246ca9230255c31502848533093024c09a40e40082020808f793fb28b540ea11a00361bcc4a946dc8c6c0ce40f6878a12fc1a942a4828e03131c73537aa6f0f8e049803de437cd3025f138e21cc08d025444a708688c2b02f003b45130ee5248443283ac04da19984b607ad097c0aa0116a71ad4eb21b4289420984140b202c309858f990d8c1e507c4918520002cb20a1c00c1e544ba88880edc0f121d1c86592ef1a78220017f03c815d84650a740edc0c4012ec4418ea428a33df6303079222114d3279a0a280080003066211441dac3a9843803de1a7c4908663082004b80c6077615202a0836da25cc7a716dc34f09740efe0b141e4042d0aa026913b3e09d809c1c5f5106a2091030cd813847bb93e615f015f01f803b21b5c5130a6410840a980bca43f4d381ea02dc016e053c217849249480f19047c0ed083e928124b4454843b04b7129238044a8849a0970145870815a82c39389a19f03400de832287d88a1a072619a08389301263c3f0017b020c1958412096e110809a807c2671d22b1b8423dc29888101b304380a628e23096c14602ce0a14253839181bf05d0208851009b88ca101d80ab07f092d71d9837e844c84d51c7f4b5a59b88880c24102c70f94be242230d40ea011210f035c890c0e4c0a0c21c895b93cb26e83810040004414283b2096891990ba8096054010bc1d6421da259c5371c9451b885c8ac50acc1c5851c0cf8232039cc35b881c23074b369288d9e04c209845f590a425a343ae3c286b9203d4d8265608fc0c8c12ba4074f662add39be28504b30f24369084c0a8608881c687a0112019b0208a07540eb1c2b51baa0c9245126c12c670a52e1195023d018c0314192c4948a458dbc09601d1c5820d201fe02cf619cc724199436489620e1400200046708d41926e842a830603f01e634b064f205fa0aec12c06d29435276043803de04a40ea02d6495f8e8604e0132886f92bf205c2fa003602101f7c4d389000f340e1810ec5040fa51c0c21a61dec3be1c1956e29c60ccc0a2c13b038d0bc41ed22904278878121bb4ae693210c80798080c7a992bc2577455626f0193156e3d9868d086c02e00dc87a913e0273434281f303ee0a7027789168ecb0b18222092714762670346809b014e1cdd4ace6398a9c0f0213ac5c80ffe1a2c29d02cb04101d1355e69fd8c8703fc09e44718e2c278f38fe271894b203040849578ee603a003b65004eaf210c3d383de05a01eb7501673508bc09fe12a85a191d41e2026581ec03180edc2fac91f8f6c0b4c1b7889b92ab249c3bac073822e1bff4cf699e90cd0de01b2085212b41610194a254c6d718544238a470dfe094c1296381cdf829e137f225487851d5c43c878d89fc003a01645148e98254b499648905821da94d826d8084c024009987a094a32945396a28486d113e033d87e90b4a053c13106040df4255f37e007640ed1bef4ff299911c4127c13a071b929f10d414202f0049c1bef51ee8500c1c0a680ccc42f8d0c2484384013b04c821814de28980cb003a80f30877929b253542fa38804460ec431bc64587f00a3012985e693bf2bc738b61e6050c13b0340c74d0a7108f41b3085f937126e13fbe0bf807015c03ee896c90bb095c0a8c757931e17901f802f586a51f2050589e88d4d082813a02f209b4201031e02dc08401f7a48b49fc8ded01d804f071e13681ed832e824f01d519de464c67e8a5c0d4a128a5b05243299937aa085023411a0312c9470ec30af8287093a91a12414359606dc0dc101033d08ac8f550bac0dc073493ef19801d642a104a31ae452608658aed0bd213f84598cfc2517427637306f820b44c187620950027803706be11be22983dd835005e81fef4d866e9096c096c0e7c4368f0028eb38b627584a10bc42f609ec0de4066c17f085492ff1c2c250809603841fa4474c910923012a016d0750126c1a64214a01840311bbf516aa2d0e5607f015f8357095a250d3c8e2f2078d19a83a189050dec02d0039c6ee946a218036c040d85011c7d4c4a52b0524094414f870e14c823d0326434b049b1070335886a0ca004a012b070c8ffd221435d00a502341ef849f093490350cf013d05938f1b19d01ec019603341bbf556eaad8e9b075c0bac4268cec1d00292822e07aa1fd0433c8e210ad08e005906aa117a237c3f901da00f01764413855a066c09d81d10814941128cf375024dc49c0a3a2cd09588c9b0938201889e93c52789374a029006015cc3c5866e0ac80ed0126c6e8927e19ec2b2038c85e11b3c4d20a600fa0078007c24244ce424d5383e1948758247b49aa9350dcf015c01a450b8f3023103fe042d04fe1a0c4a0871a0848093416b072c93c31c441fa426e049d109435c88bf8e4f0bd01b206b81018255836a805d00961bd847948be0fa90ec41a485d00f001b3c240c2aa849812003dc0a1c8dc908d016ac4c18e2822d42ef81fe0748229d497e6ba88de023c047a6b0d1fa24bd4c724f6853d1be4479466d898804400494707945a280c38401dd05e8161c34a88080b2c09341d6064a8ebb246c38880de02041dbb51f6a3e90850d28105064690e511c8112a24ac496126e3ea09480e1c0c18103e3c9cc2a24ad37020ee059c210c4a0895a0cf901d20b8478b129d267b420e2d5036614a0399458b868407e00fba6b0d4ef27a836242ba84340dc82df07338ae30b501f407e091211fac35e8195013e1c1d4a6a90c10d4087005c06d192571b8420f024986951f77508ea118dba090c198c28207bc23f43596103c4d021014e8a9d10dc001e008a866d102c1cbc32f83c204921b6f4a8e63b0a60093009fc73994ac27fc351010e01e1106a331c8e70ee90c7a239490492471cfc27b007400ec10ec34147e30e970ef4105c6d9939e1aa022682e0848d1b65549289c89c9092413e04050ce423f43abc28c85e41be43f088490c6801d40454605908024bf41b63a68867230d49325a907440a3c123e4e2502b282936ba16c03c60ed033c09e40db409e01d307d2117c1cb02f5817d00e819f0490097a11f80f000cd26d5d23b157818b408c811a18ec4b708fa0b8e072016144a58ce0266739ee2af074a18ea39188ec8e6403f004885b6913b26a03ff03a485d51ddf49e64350399062a14107cb140e27383ca83408513116c32f891a0da8011411587ff91572595378a04202401f3b48c691891710fe411b84140c8418301dd2245c48c157a49e09708b2707840f06414cd741e0c296425186c820c74cb69968f9705b806e070a91d11d1832e825201ea14543ad465b884c088c18687c99437260438e82a004b80ca026509148e5f0a8c1d008175362a64035d0096016d1b3b48a271d0d4c104c13606b512201a2c2c8834504b61c704d609170bd303de07bc4148ce81c8826161fcc84c1fa440248df8d3801c806784a70df825fd415a3a284c31ba751c678008280910122058e91b51f00258027d84840de22de48028d980d4422a880e10842441365a0b300c01c7748768b8908f0cf013147c392ba1a942096211c4f813203c909fe0ef8069007923c84d6826d5364e242875020bb49965a50678002403f075012242447476e432041b199a48a86c008d0053a09bc5fb11d027d13d422e6065c109029fc90b0deb09c01cf06328efd25bb363c070c2221d9d4d8282a0d400c8c0e2266d51680fc00d4c12782501b1b5046a088f7f0cea120c3a80c5c252f3f5e21c055821ed4a5294a0d8c01240a2c7c2120f1f2c38c030402ec107032e864f08a00a10130462b140129c433e624145db10e02fd06d808dc09121fa472f0f7a235c3c6c16a80e616e041ac941104509540ca4761920c17901e281d1060c206d51eaa3d0d8605b40c5028b09601e842af824087451fc84bb889d0db005a003206df12061adc2e8033103ae1a24483058a097c0fc41202696d37f24702f9c0f281e6103435c096b8dff072c1dd0898915523ff386e04e00010ef6322891c8fe10d0813686cb127c1c1421d823a05641d974f3e7f989a208fe14e42fe89c4219838e8222050a1f7c46248fd8d80026004ce6765240259d44ca41a87791e0c435066f086a09a2138c50290391f40241a23ec47e102a37d89540cc806d01a4080192971ea22a840f600e81aff47d68fa91bf10300f444de8e40192423780b400f01ac44d589288c0908f41e005310bd82290332c23e083118cc34bc82c8c0500a6007c6c612e526cf443e40b04ce171c3edc4ba863c0b7c13406e3942528493da23060418102435088178afe00f60cb0811127224e335c406dc2ca1b8c44c87c50d200ed411ea4cbce131914203c23b053d15904560a628f010b38136046e0c941c38265a20d47c4217846348810e7902e800d062390e3231c3d6813200481adf47a65c3070908f21d6082513b6276b3a9628503d009bc27608fe8ded0ac41e487381128215e2d500ac80e418ec457073c8c430e0011406b41350174020a037384781a124da09e30dde04bc079e306ca861f982d5023b08ac20d844f09358e1a01ce08705bc8e1923db43c63c003f41ac94c926e2080805980b225e652101fa4263c0e68278116431fc8b8100b0f101c9080811dc23b7368e0a800901e1845847388cbc0e6c1c507ff91d918fc20181d203c40ed839109ec0d4807700d444028dcc25a4342e23a476b18e43a807578a3902c002ca63cd0ef22ec48784c805b41d3b4746564065403cc07986ae13f8273c340a16844bc13dc32f88400cd80b041c8061c8e5b1f10302011a00e419344a408f28e9b0b780c3c6ac927210500d3825804721a0c4d089ca0f700d1415f04830d98252036b414e84941ce042408d18cd501bc0b1c56b8d6421d03c7838e8472118a36a861e075806f4163871d93db2a11355223204680ed02f586f6097b059e15e878610d81f7434b00eb00aa1c1d470e8e191440ba009e06f591c318d424082bc865d1e7b4e668160ab409b010201c80820231835581ad0640211d4f4a9ba0cf2003400666a751c119082b5034804ec17fc3f4067509f60ccc12e06cd138a271335340f1c31e0f0c2d609000de009601fe0888114c20a02f84033801413f03a8090d8fa30d34119461591681b5424c029703f71a934dfa68407980a6212cc41f0c661e94354037087b5201c44d48db0e5300d805dc66b1225252b3fbe2eb05161c9844f866807f8037806ea3ad4d98270535fe25304e510d436909030c5408d624fc8de115c1bd82a100f600e1182e421c8b091340e1c0cc05cd1008198c1fd00ee01de17b448488f40ce80b4819684a70cc0254336762340754197c37847a00b1501d802b264bd31723643768388846b1a7f4a164ce045608d412ac65f92bc25c03de032d0385088622b481f0bd503c412207f191af235d34f202602a0204f469687b0f3c0e2e14cc4fa8d9518b4264023503d41c895232a188ce108d413904350cb81b0027b422685c01bac3e588d08f1f0414009069c11d01c4c30d024302341b15494a68408c40900163878d942d285935ce1fd84940b70255c7cf8b2b080a1ab86ba90c920d029ae06dc0dc1a69466e6ea0ce10fb41670680903518a8273c32504f11b7b4f969c98d63001002283490afc223c33f02568897216845e89140e6e043807984830c66232d41023ba047419d04a085cf0658099013f454e902c1b481df62324533116c34789320f1c0ca21c1c7bf11f82495359e079812c155a3c488c910810bf01420782110c14f018321f54522153c40089ba0cda080c11004100d9c24c03a501c204441fa746366e48a0302f0036c694918e231b48763fc03041a51463e57f86a003cc0a5067712601fb426cc1dc86c015d4319c8400bfd07d81a386028f092597349806b413013f83d209650fca0e0412d858b8f21127c137023084d518104a209d38ef10d3c165448a8cdc243b348c0d0c44c1e1c43147bd8b6c005008a07e1919d23393f0a3808461108c329858a090c0be80e706901440287f356e18602d10ec62f105d30746057415687b1112222143cf01b0018c1bb749fe93f907b0a740b886e4912917301eb826c8653195843809a20d2006b80f301d407941fd82e341c8874c21ab4b4e91c8c8101bc037868d12541d282fe82ac03721b0046c05c0087c0c84117668c5341227433f81e401e40e302ee08df8d1808a021cc70e0e581e242ee00f100de129e36b48ba0fdc0e441172660d3471ac01b6c17983c81af84d1079809000990128c3178a8c236f3bce2ee0780203443cc8b78d1403a402806cc11382100393037c864517a0390c5cd873f05820b044aa0f752663376628f84570fac380892e8e010b401a1874e90451b6026ac09a80de18ec43405f60bb810fe134c6c4116c18641f5206f41441ae54f1a9e30e1a09fc19b05250cbc23f135fe265870413cc2f588d38d0c009602e870812c6258b3e9e32704e619643f5c48384b0066c1170718933326653b9e24e83340e382c048b10d09021011407260f6c22df38e610502b81dcd457e8af906e0f7c115e43ecdec165016e81a5034c196c4f48a118d5b095612604088d0419701e0e22b47831f4c43487440cb406c00372551cefb20dc3ee8297018c1a0745665ee078607f01b987f81344237030a81d702fb099e26408e10d020568153875e91bb2531340205601ac1b3046e07338cd30ddc0d8c62d10b1184426a0318045413643f107de09ac039008483670ada2130324c25308e1222c49f89788d510240033042c0cb422af3e56376859f17d040d85df062608a8114e5cc51ab1eac25f82460594120c31808ca8fd30c4017807b4d159a14831f812302281a3c45b88e40fb00b48134476e114b16f824c02f603e612843db09678ca508a415504640d6c1dac271827186e71f1d451e6168864016800ae567d008231041a03f003cc18984268609087805100830568918925802f36228462d134030648a38cf408a41f886630db41ee02da8018004816d043d893f8fb90aa00a2067811a012f017282a884bb19b849f097d10060e7c17584b80c1221a0320004903301f1744fa6e7897f01a60cd0714901921c83ca82e5043811f43448626073408a41220646935727dd33ae227044f07ec21106c38a030a2e1d547f911f422d438e810801681a7c44588d00f3008dc07566745137158c19e014804981ddf4bbe7be097507060f082760900227338562bd86e31d2448889860dfc03d804a065e111c17ca29943be844d19cb44fa60a8a500b100d2c5d99200270f349610801cf0f7631288b90ce406b821787c58ed72261347e08b81bc142835f874f0ce80db8163861510741a641e861f1c49a1b2d4ba279c8951034006023dc4cac225038582b506201da443c08c98e0f001404985970f9c1e9c39783e386231d6d449e50c864c098a112243bce7c25c137722a4844d0d8035108ee0bd408cc19e878c10d01af024b6019403215043c508b611140fcc0eb266cd1d317101b54103844a1dfc49d896c8cd9073815cc4c58c0c208c2fba15a455011c82a548918d960330036666b525d23c43f98379040e1a4045c04da04bf088e143067812402124315029703580f5c313873809d4037c12d87bc119423d5359e04081ec1da3446a88d10450f7013dc39a8ace16d01c7a222444519a34f1a9e30da2078010704060b2518ae204822287151c843ee088a8ea70270018068a105c1f20390026402221a3d461a63108e80b0418686541170263431f422004cd0a4825907a18a7708881b507ae12d824d8318206c40d91997476a6780a840c800e764f2ce8814401d4c30c044514ec41f89698cca01fe03fc3d58bf0221b3a66309098a22f441d48858cd001b005904d98d6522193d5a1ec014a18ec481069c082205c40a8c67f92cc1cb028a030b854311542fb08840e9e0aa4183077890a11d642cd003c0048177c3c308828f530da0185470d114d195c1f981f2040212f03eb88480ab809f210fe2694a5023dc334825086d11ea3440a59886f001b0080c6f5918022ff431e421848f1a2545ea5b407b402d00348646924b25d932fa21f861d10802a888510d90081815b05d28d591f442d86019c03419794a0a8178d050db4186871c10f81270127421e843e162046c89858ecd0d4410f83030a50212432100810354177c36d88688c4d01900a6874591a922a43bc82f004c8146433e45ef88680a0812d069713ce23ac2c4017a033c0f242cdc6a80915087c1d887ed90fb1ef03b1023000d0185c41a88788f41083c064865a10f8133815620de4390191444289168bdb087810ee258c9bc237932ca2098765200748969128d03025004c049c0d8c1a042d983a5848b16143cd860c09cc0cd2158c6ec929f247832f411e829c10cc32b88358bb506181b4886a10ec1f982e3a06940d3121a351c7788e540da00cce629d1d418981dec23583c0195f4a7e67c0804095a0eb83cc8c5c22db3cd636186c31e6946da87f0bf405100a26654d0e321c53cca30f056a185c3ba85540618087014d048a8e01251f32a01e645e8124831e090b0d1e095a1afc69d0f781b9c242003b0074194f437a831105f102011b45488ef41914235c17a81b4164844309460ca80874191446f8b0a195c21d421b06c1172036d887f0c4e008404106b212b424183d503c784b31a3d436e472851c08400fc0549903b2260345c1e782200f6430708688cdf04c415b882110da21b3327c06ac39c1d8841d088a103c0b88089a480cd37178c1e441eb83d81554469893d8ca90abc12503f60bc816a01c5219b45be1e4545ea7968c210550035661c507520a03c3826201cc189448085d805f70726183078912a225433264219443305c01c508660df00b141ae06370f542358310406281f4160c38286240a9c0ad00b886231084178c257c225833a1ab549da9060c2c03880af84430c40229136ee25f87ec21cf43b68268c4f009000a43be8bf41df43390366049219e947e25e8066c086411d066a93831fd426e8216036c0f142ee88608e5f0bf41c8069c8e951ddc2d3003300c017fc3f707810d580d6c1c107b190bf161422502f4043011f03b508eb8bfa0306060c3798cc024b3332e18f056c1c843f946920a410438051868090bb1f3c3d9841285c119403cf44ec85aa0390072060911fc24e733a624006000f3c2ad08bf0c8a076c1b785700c8422a933820400030148c41389138e9b0d5e10b064390b611a013681b104841b1849908640c6c0b4c0f423474abc2165321601182a81e1342c67ed8db305b00a7c72790c81e4239443cf848b128a34485988706055c0cf868993651f4022f8215842d0dd02c4c68d099f09b81df07e91182213c37b018f013819d144c28980f0006d003a242e4ca217881efc1c085101bfc481892a8c7f08521538233884022f731f8214c6ab1dfd485a90b0d1e00480060669905116bc26d0352852119843fc05d30a5c0e1010a463d926623dc33f015f01c60cbc2a1c695890406301c807d00fc020503120000003c115834f88c78ef90d50111064a12301a6420e827305221626417c79208de07900f1e3bacba0214138fe2bf876c1c343a306d1097b022204445d00fc920883a6828f046a1a4840d862a077c085411f849d8f17241036f030604260ef0334076b097e070c18107429051165c1b92069416817183dc084490a10f780cae603d0f818c41f0410981d418ff490e9218c7005b2156040e09c4212b338e1bf0630180c34148498d0c02e00bc074591d321fc38682d2032418db424645e049805280a5048c0f0424af3b2630f03c10ee62e907dd0d5406f810b873690c321542f6005b02881c7744167608d2f0d500f7448d0d05108011401f203ac18d14ea29d40c70084c107a3b84bf81854226828c86b119643b688640dda053403485fb907521c73b8615f01681a0c400c5c8882809b418c067d10d823582f0014e03c00a5020988428c6408401bfc71490a5237b361609000c016743a6867c8b590c8c10c8667908313701d742ec8414181449489548c61018009304260ba0227f318020fc80f209d431a76e0a76019c04583640aa0202c3c5039e842113943cc0667086008ac11fc6bf922a1d40234e1b1c3640db82bec7818cc006300ed876a911f223d316e08d811a18b741e683c901d0fb81b0072e109018841da220ec41e11a23a6875a8975094c11b03130b4c22f830201e706661af03f0865308140230032460310c520c43fd8437841d142c38cc56186a8037809e0689921b1e30264022c871114b42ff88768ca7071017185ae8cf120ef352600f011318a7467a8808e310c4c0eae6295071111018c024c039c180844d09258ee30d5610683af8b7c1c5c28460dfc5101f4141be8100c11012009106618fe31f78354034804b80f702cd059b071c07080e104830fb4255031381f503970ec233b86d2088808fa1dc47d89067201436f00f00018189f419a72d8cb805a8017456a8ef014301950237068a1d7948229040e440c24106224548ac20d5335e25307611e8445007a88ab9006c01e0624107019d82cf831b03bd188f44b25d5088c08c00e38634913321dc2cc008201060b1827887fd0bf408d01fe07200e7c20c334060ae01c2123c315084e0ec80d3212fc67692571adc1f381840308196b48c66ae076e082c10583ad0b741cec348036c06921ae03d3084d0c42023004625954feb1d8835103aa85d51bff427e57806910822104445f0f5d24182db6166c2ce0bc42ca88c30c4007681aa06060d2c19a423dc08281c819a03fa07818ed30ff01800714109817641d5a0de41bd12aa3c508a40c0c04ec0ed048b0b6a1fd832041df859015d834e087f8d5b03e0033c61c918223033aae32e83eb16b43ec8318031008cc0cba5f3d1a7234c369c29e83ec0f8430a08858d7505e812307580ff01db02b0a067435018f8384479b0d910a780cf84948cc916c81d4820805541a144ae89938c34082215783c30a5018241fee148c5041d4942a28540dfc048001da4674ce020853e3a22600f0186343265f40777079e159c6cd920c204c27da1b9443208101d6481f8c3008201a1071711941d8823a806700d0185f40f665c0ba60c000d805288e0516bc27a835584a118d446308c40cc0054c0bc443f8bb82135339a1aa0684202b40e681c8c2b00e401c84578cc91ecc38782ad037e1a3d458a5a8073c0a6210325bbd1381cdc23c41ed83a00b9027486810ac20bbc1c4079510ce20583048051012e17b045b88b68e4d0d0417286f1903516801cc4206040d097829a07f80a4407fe0ffc3a40cac1ff62c0c23b876f1f0d40c260308f4039007206200fd0215940423390286184741ce5cc0747015602ac61092122334331821604ce12082d447700af506f01a405ef8cb31a0823e4062814c18a044108ac8f3d0e5010284830df412d014882568406170644b08e30dde0b9411102a709e01ef02ab00dc04741daf40967eb0bcd00960b2879810261c8c343836d8409114834985e20744051c0a3260cd2c324b4328827c04bc0fe42d1865589c108d016d85f20db0209f395e0fc001818ed407e6f50c51081c067e5664ed516901d001c3069c1d5447389278ca708780eac229885c1f942fe821f06721500375087c0b3c002000986269023195c2c28338852919a8417055207b60a440ecc5f4114d20f42e0808a00c00f442d1071d0a34080c1f587f090791f5431740d980a8115834187850e400f48113062b113a153815c62024405181d46c271e889d05700ada39d4c682275390a2ac05901810369080a8c7f01a400c05768de5202f39d633605be18b03a8459e873a080817704650c9c2369302a20184b50fd4319086d0baf04c216a8795909b1a8e223a013c07816203be87d10ff0102c0f185eb8fa3136817a0048005a180f46967b98a2d08b416ec46b8b8c20e733d622b05d015fc35588388c75031804c861090e322613bb22d402c413ac3754397832d073e0e7c5ce916020b0315c2df062712bc2cd48018ca404ac10706fe8f991de82e5c01a814c15a836607f98ddb0cce0ffc4488c91165c212028c840017ff4bba9468c15072c0d703270a8014f818381ff066c1b983d787110bdc0508032c5b2105921e3399e20602ee1a913fee597884c09e4163852e0e40222c2dec1ff03ff08dc23708348bfb030c13507008fed22672fe805740af17563fa05fa0a2009dc10b86d08fff166826583328405176046e09038d13059006b428c89181f442e8e1fe47bf1f713fd262c085c002801b84728d2f1ea8360036483f916d0451063e06a007f80ff05fa11e819b01b921c243fc0b6824e47f78e9e0d4a197c72b8fef1eac3120012001817603a3c7c38de40b9c147c67c8f4015381a7e05bc0b810fa386483e8af106e010603f00c58223d348229587491e7b3fa663f88e30230057c6098f6c1b7c36183640374150c3a205cb0794044406c65f652392471317223405c40fc02ac08438ca708b4180847e0aa41feb2fac064c0ca15b840307a10c9c0d02143c61a8f930f180c5c1c5838c17d345f68558db70a440ae83ae0b2c1e842dd80cf045a1dbd417a78c8bc101e006186cd8fe11fc1392232c83f9105231bc4d3055f07ec138c5b41120251332261f0033c0e442ff8688883907f419706390e041f0836f017a018814f436b87c20df00650045c619907415f01baa23cc6b31b8c42588b70be205800afe225c8421c002828127052e1cc4428887f8be0019203245a08f3816dc2f583d803a217b83e0458989240bf4119058490231d92250004180840d0829e07340a7407e61ecc7a4908521142e3a06441b812cc33c082a0e3e0cac10d04f88f2b19241d781980384153c3e386ff887607e614243a48a2c1d1c31202d2865319a03c1080e8b9103f007085da8fc32045393a30405481b1b3f364c807980be015e04fc8e0922d72f581f8443e0d802e207608aa108e017687198fc918cc21c804a009017af42068010f180bb808645b08f54149019560d6c1ae116038e88628c0d09841b984bc0a741f852f461f78728175032a08048c5f02ac03204fe0f0c1ef034a029e027d147839fc450045e07de109460291fd23f939e234c83f10e242e3879f8ac2035a1028715104a18fc2148084026a1a343d5c7878d8c0cb410e83700b5817ac1ff82400396179749b67f8094e07da0fb42a9094418b821aa15945bc1cfc3dc07e20d7e04f8077066e8fb71e84390024902ee18083aa8573075c03780c246bb915e22082f5822a83ed05b41b1c7d98cec07dc149071090fb21f531ea0be016018bb417658e08e80b700d505e20fb814f020d02cd049218d5479a750087e01cc0396386cb021f6d2f0a19907141aca35bc7d68caf033002ac39d8bbc20833a2632c04a6187440d860f074c05e00bd8602913f1bb2238818302fd0cc028f87d88d050b341ce07860fb41ecc3210003010d177b3e9e7688d440c8a19145e50d580f4c0ff021483ed10c837b08a38bbc07d210f03610c8a23ab2eec172c5401c293e8e5cb88700310031a4554d2c1cd43660399038417733e8657807c004940a94665913021b831c820d04bc116c2d708060bb804f013404db0b461bf4293c01c807415c43fa085e8efb0e58122462b8fd210b010ee1c3c474194146a27c28b550b5211b43c60aec1da42bac0cb83f215d034a48270c0502300bd063e0e381e0c35e031e83e20cf22bf85c40774073c0cb65abd1f8234c2c181c6053c11642ba0551072c08a618ec7030f961e6033d807700be16483c3472c0ddd084002ca5d6cf9315cc204c27a85b81b0344868908c07060c0ab0228084c194028c027005b41c1542ba7d28b25022805e8649904d19ec2aa831c83e517573e3a4dd8784096c0c243e58d4422432ea40d0c1f80e782ca87f60bb0072020a0823908f1f742b4c01480d811ee31bc7bd8dab09800a8c5ef90bc1530160a1f0c42f12903a206ee896909f40f862f7c9d21e6c375032e86411a803c406cf09ba0178016062b0f8a1f1337de25b04bc1bf9425a5f506f807c210bc3f30d0822252e8617783e00c6028ec84e0ba107c018d06900eec168c1c9a01e415015cc36cc7bf8fbe0ffc10685ae0f0415b41be002b005815ec43c88cd8c430900161440c8a501c382fd82cc86bb14e42dd865408cc018002f25cdd09b1cf82f402a302f417373fd6440051009380f345da9194211830f02c383de0dea2c687df0b9a00700c185730bf61eed2ffe095829c1adf3dda7bb0deb0b7815905208ca5158019861e7c486162042c08be0b2804e409c22a5492a184822c822486311bd33ebe7830d7a047400645640f61203436601fb01a5168e3c9c48c853a07b8161067710c01e842ae826603dc089023686d7091b06ee191072f10aa215331de0d5013213c4353c56d89900ccc0f5a5c7cf6b158c24c827603bc194b43e687c8bdd02c404503770b7c20372e3813246a21eb03bd47668af4000800123b7cb641e3039f039883dd10b035285f1077807880ce4581106d179c1aa020e847d0da42ac08060d3c0b141b08739901f203d2e2607e80fc17133ebe65d0ae40c5016204ec0c3015e41baa17442e9107636788750c76085813b044c0be020f92e1a1eb864d1bf7405666488ef010003ac5e78f5e1d3039903bd03d616643c24519879005ac0a2063490ef1c5022f41a084ec0eb0261069f89b507f417f04420a101eb72e08061411c17b5458a8b10e920dcc0f565c04ff9117011001ea045413cc3b388738d7b0acc0ea830009a81b3c27c007b03f41d693d4e7a98b8001800a806860f581f553a2a23a022411e0302455a86e007a811cc5c4112521cc2ee01bf02710dc62adc603083305cc14c86e38f511a702e5017a01bc167438507748d93083008045ef901215b01bc0208050616683c788568b2507b40f4a14c46e41d7c2acc20886201a9442287d40a1a0174078064e0f54180629c430e83d215623a0c432863c07d40906551d09822d12f320fc01a40dc42ac475f0cff0bc81e2076e8ef91e8b30460ae00be0ddc2afc6960bad09e00a7a536cf8b16c8191c1bb83f817e345a6711882b05d012604440ac81ddc32ac28085a0174834a87a00b70020c02085170d7a1d4c348029a05e81c283c9851b062706760cec4140df522732db4133c2680db42f088040c0c07e0153863e8e0314c81e840e6813416ec3b587758ebb0ee00f3858b0ee81010172017a016316d344ca8990bfe08c415c043d0b741f2c2be814e050413bc2ef87d78b68016202c449c8e281e3c31f02d50444174c3a3836c030c0684113058b0f602175341e2b683cc0ac824c07988c0701ec0a7068a0e981e5f2e6607702ec1a783ee08090ea60e1a100442b8c4b15fc1b5017b039017f746ce6f6079b05be0cb434c8a1817d821782028617195c3b787f00dc0064005785fe8f2d1e5938fa23e020c1180307054e06d2051c10bc61e0ff921772e4e1ff854509c41cd46a0897407941b3873090411f8c2b8804a0090159c3a505f28a630c2010d05020e3416d425802d3031616b543628388af502a006383870b381b60251c1b587141b5037246f60a830240030040c8c911c1c31582ec031916af41225dd06ca079011d84f98eb3197423b828803700d9c2b487878cab0ace1b9c73b0f1e1c382a90102025416a93c7278e0de807d00bd06798f1b15241b2c1e104ad1200358084e8d450ab40da03650bec20402ce820086a718e4355c4d785ea0148028e5a84f17192c31903ac83d516bf412e5960631033607c84920e1c213b2d3c18dc4bc0d7425606d4096c078c183052c8bd91d702cac07c81d018bb42c68280df80d98110c53b8dc00ff011e815702611697425a8220cc008b80be83570a641c602c7c14e845e1b4c3a807868b4a001e09f06740e5019ea2d8c302841310bc2f44543875c06c00b224c4502023bd2d1e1e103c30c2427545e8089507b816585bc8dbd1f97362e1320090164039c47838d8a07980a405e38e8311d0156c1fc057519ef421e6f808f805400bc426288281e83308e25086031b0940c28180c5c0270007a5a0cf831720265026602f414f438b049906b20abc10405c8108020ff2d000cc427c0d0828507788a7f07781db87788f751ee92ea209000b808781fec77f0d7f0c0011b05f5101a17341c5020a04c8188d442265a06ec07840efa3144a021e29354a1ae03e81b1c3aa861a08760234046859d0efc1d443978372050419143ab053d0834099c0d563dd4cfb1cd824b015a02bc0d7c2e208048b3802e20ec06928f8d16e01b2605ec0be166d3cd279a0eec0ee2126c5048ce714ec1cec10c824016dc41688280abc077819103ea09101def2cd01dd467e13e02ba47778b9e000001aa43ecdc81efc31c82fc83bd15c43a703e30514096e0f9c5b510721b8028682aa846b0ecc2bc06af8935034c10f868b8e931ea5303a0cc025818543be07cd8d750a300bb240acbd9132016ca14742dc12e03d008628aa907720ee22ebc992175622741ea06d41d183c107a78d7b05b8023456a8e901dcb359e156007012e035b84ca0598077417706a6906b20d530be1f682e8084021c07bc8b99084e17dc6840ff01aac20ba05e40bd155e3a3c52688ac0a8c0e885960f00163c2148261032213283b207dc0b6404ec072828a089c1c2c29661db47431b0036ac76d8bf8015006604db8bab1db5357a2f883b716473fc65be06ae04b00cd85ed507e9ae81fca15f43180cf028907148cd50c1c17d86000d261dbd2c820a40128167f3b565c90abc0d26153065b8f7e160c1b981f983b50fe0379888a0b20076c0ed22f94abc1998227422085e416a433285d187ef0048021c5898e7c1dcf3cbe3e384ed15be374456a06aa01d804885a8904d20992c6a08b0300112429807428ace076617b04780a6c1d9b30760d2027018543c787ee0d700c1410205b68ecd0c6c0b401d40410142c3a388228caf09900cc02d30a2c1e782ada06343081aad3daa7b50b16002806085528d1b1e4135322f403b40fc62ff44ad058c080012d45ba9074222b321629183b10d4029445738828067812086a48ec31b282de412880bc158c39dc6288bb8072001e05628e95133018401f98543194d410a6a408bc08ac12c028b08641eb92c3a1d785ed1a97417682e8b0e016e02dc4ab8d8416d027602be02e00fb82e3c51d88340ab40eba585d0d721ad2d5e0eb82960f54293875c8b0b075c1fe072c8dc91830225001a00690fc22e3c7328d000afa0cd254d4f5b16bc220825602d01160375068107d7075a10b438e8a4c19642a6020704b019b03a307508b7d00d004b6582cfb71f6d366a32086411b333ac6524069c05d00d403400b5c1df026d21aa43550a6a27d874b89d707581b7871a8eaf17101f7005500ac16073e8e7d18ecb0c340a3c5410df514941cc80b4012616ad40927380a4c095214f436a08ec1cb42abc1d505e114202e445d088c801b0001853d8f491f9734c62a303c016943ca044d048c06000a0e57e501d1fa4311429e04850ba023e87548aa401aa0f006ac8e191cb02ab605cc3441b093a927520d340b0c0d322bd492412301860177027a1468400087c8b5108000fbc36d8acc1818235825485db191439a86de0b40049803a85958e9f15f426201e2023417373c1e53106ba0820150864810ea1f7c2a9023a03e408ac1ecc74d8af8075417605928db71e48298405180a2134c36405dd8a9b0bb8104c5958dd41474208825803fc16e03f0080f0af200a003e039c0a361c142b8c1a28636195c339074a8bf3037802e43e28b701d33347e279033015e43f484ec048c074412245eb100b17f41c5c1ef03a50cec2b486cc0b880be0175068e0e981d2f2cb606901130f6e2d6c7110d890c4012986108e8512d415d81d184b5102c30988058b4705a009cc2fb8af81fd32ba4125c47c19883af05f887d1018006485648d931c803bd03fa839f152039404830546031806303ed0d201c5c23a219b44c8103428ac7088a70061016b05358c931f612dee0a7819c178f3ea67710c540bb00e844730c890d100c781ec03a015c53fe279e8bc1063009f83c30a2a1d092eea13203bc1a233afe75f8ae100a806c06720ec01d7f367e29e031810bc2d904d1076c09380cc6548d09021b92cfe1ff848c0ee428904590513073e17905fc8d651d1b31d2127810210ec31e07188c210780061251e4e58153c1a0c1cf0531132c37388528adb06300c601f5078c1c382b201f386a3193039e870b092c017004785770e281494235823a025014d4380050f08e80c06110c5ac8fe91f682df013b01e00c2425507400b8c066017a07218e9d1944236c02a801410482d606f00c700b9011d05a48fa5175c19ea168435416ad3f8a664886d08940e5e19ec6da1ba02f0426985781a0739ba7370b3f011802d063f0f121b902ed8284047a18e139ae4c385fc044808523dbcce71c5c23fc19a83360b042ac07fe8bcf0932170c67c0e6c151021c01060087159b39a26378c510d800d0e4c1cd90150c19e804c009c159f41be8378acc073214944028a18199e25ec1c2068411d026106c489a5016802ca564cf6f1edd34822bd0428144432e83cc03fc05700bd05528fb1201f33a622e023b0ce62a787790b3e03fc0ec06150d9c1cc131f2136024c18b739766590b44095c0b483880a5c10e8136e1cb43f3164142727aa0a8009340f383560abc169c1cec19385d61b4b396672c8c4f029400ec4a40ccd1d8733a61d701871583395e5028670072a1a646270e521ef02a901ae03680600195c72b0ac002920f505d00dbc1df4294e052c0a6157d3af25d00a900d0410e85b18f0314601dd428f0395157b3f066e58949040406003380a0c16e020e818d06201adc39a87910b26023002b637eca921c0834f83300394118c358051b06c409780f245778fd219801e9e139c3720ed828046c38b7c0a1a16bc6308e231ab825c41238168172b3ae670e0c400ac4131461f8e4c12e01b5824603910c562e808150ab60724109837e0b341b1823d01e285c517e8379058206e1016202c44b68db81dfb385634e033a131c34804500558037806e04750db61eb429241c605fd105026207408b8908d01a104f80aec1c2c2a1808a00b514ae3bb87a30cd6057002465324df50f100fe017302e8155f3ea67428c030b2811103c809f81c7b2d4611103a219a138ee62408bd004006b450e8c1e1c79366a33e838f0f3c2f584c705aa07bc0f0c57190d421a72b9619f03500a382178595879d058c15186698e5b17e025bc10f81e0174c37b071a8ccb074c060c5538e4614041ce01890474173039707aa0af008420e2e1e547bc1d2d2e7e190845c19b33cf676f8a470168056047e0bec12ec20102d0045616f538be4f687ec09700cb64d84f2b1eb4278004f00a009b0232874a8aa205ee19506068c3d1c5b2a84059c0b40f2c2f887368cc10c54149061c8f57144016801e0038a153f3f165a2061e047809c434989f419e02b8028785ab197d389e7138cca01b005525274dd91ae031883028525186f3a9e45604a104da09b43648bc41df427fe157c2fa0c302c107e80b3c085419686140cfa16561e2005980b4115430c87108e290e2e10684c38c8c13e4196a0c0435818443d08712092e071014303ef0a781d692ba21320438114c28206d50a230016002c54a8f421b3c2f782f80304142c37d83e403ec05c80b82549cfcf1b8e2cfc31c83870bac25806d98a2903000e8865a0ee41dc72b1e01e0114164c349c5c28a200b4c0f9031b096013bc1ae81f48455162040207e78a0806ba115439a8a4c1730207020b862b172431c870a0c1c025000c85608e131c2532aa1cf81ef114031204dc069e077011046078f781eef2a3016e42dd07ca1e90564070a070618b469a8f151e292b4e07d816415e039d05dd8a5f0cb80e0c5448e82148c215023702680f8032b07ba0a9000f002f02d408e21c192a1e1c107791cfb38267048b2d02a8060042a8b091a382ed822b0237138a3a6053d05a806340c66471cdd016901db024803840ba026406f00ba00a08167064f0ed6177c1ec006f0122150539d273a0ca40b3c15d863d8eaf124815541c4832c0eee318c7920ace07800ca81a007c01dff2d4622805ca199537fe52686ce016406a05ba8e071c0d37422520210167737f64e506a000c8022457b8f6a1dd827fe1bf45d3113427186d80b4c0780150050b8afb1bf529ee03e807e117035286918b2b0ae40b604f98d7d0ed0120020f83e313803c907f80bac0a020df2323c9c61ad4288c0d983b4158c30405850808026008c45fb8e761b6c2f402ca047410e02bd44df872807e00c2a4e0cfb720d529d610082020c8c28004c206160500113061a8da11bef334618700b1126a346072b0c9e074c09305a18def1064151c205850417f73eee7b00a1706f611701b0069c1d1b29c41bd459319113bb27760a80005800723ce4bac15b4238825c02a2130433f44de87d40a1811bc56b8ed0199020580cf01f80dac26ec6cf0ad105bc165869c0d501bd12cf20c0017c10782ba86f28d570cc60ef04c90dd1137014d6130c262142c3c10558065408140de231d49b41bc52f9e21d85a61aa33cc67988a8d022804e05340e101b8430c02c684f710e02a904f8063e06d60daa324cb381bce25c81b783e80e5c2c987818a1a062a14a860a0d7815c81f3801500181611376e61f8c6c0d600c32531cde311281824136817a14243bb079e8b3506c0114c3ff89b417ec21f215944c812fc2b8068d09a4008001024f7cf281e843268300839114ff37563a5042406e012904fe8d691ddc2fb82b183750b24241c64b892402e811405460b7c1c55297605382281584330c6ef0c710884091e3bacbb8152418da1b9437314b7401a7de8b0d08dc0fb03570a3c13f817d8181053c14802de8589091c0438027c52c8dce1b9b346621c017814b139ea4b3054c05ac13986038ec71e5d295e1288252051c180068b89ed077417a06660ec41cbc2a0003d01d01875371e56909cd0bba0e9c5458e1913ec1eb41d38230117c36a87a18af70290036033209a41b8b2e4221a86421b3939426b28969016002ba3aecad1154425002c0840d14ac38a04ad04ec06de0ea85458fa019461d4e1b7c3700b4227006f48c390abc14004ab0ab61b7d2a22066010413a835086de8c6708e812c05940c48134419b01ad031c0cec2ec87c40a50040c0b4037d0a9c1bfc270c1d10639199435bc564084d033403c047e0c241944325836903ea158d36de40884a40130025e5244f811f0129221b685150fa429b86fa0a4407fe15fc4560a08183c2538054000a10cc33587230bec0b040e905190d680e701260198035c167b3c466ec0a8609000c182cc091c1b8f2aee00601a418a537da6fb0aae02280ac86258e251c4934622f003ec10682b084cb067007680dac5208fd219dc1d761b4c3d207501aac55e0791075415e06028e1f1b6c2c1c1128114154b38d671a8c4d0668071047e8c6d145c18821b4c4f516d43ab06ba08a805c80f5025c07321b4d29fe16384a018af3a866c48a3b0168018c4a90ccd144022d82bc83691475368e485885c0a080a685028e7f1e052c6212901740b4024245d5884206d01dc07200db018f0240202a40550e062c387210c46096c0a9e450cd14141816681b3836910b436385de0687055e0abc2c589901c732eae26e86931ac1370e6e18a3801d002404ac0c64180c2aa82130396175b36da4d0869a07c40e903400b341e472fce29384070d4c29e07520a3206c415b05d90d6012b416880200030132035706918c870ba00a445178e46135016460b5c23a148438f877c0a3006cc13683060804190826d020085710fd026586c489cf0150065c5640e651c442e80289035c143037003780390057c0a105088e731d442d5426583580aa022c85fd09ba05280de86190df21be3296e015016e168834c45678a140c120d8639fcaa312f41998196036412f03b8080a8a2704140a5c351897c15481cfa1b0456a14a82eb46990b6d048008a05d48d891b11323218c01c4144431c04bb067c078813445028d541dcb29560a8011e077c1c806c20a2406c416006208f331e652eaa11800a81443360654d89db0b040b884e80d300cc011d026983a714cd3b6a6e2890b026805e832a0a141790223021486bd1af735fa6bf0a1e015602ac2cb88f81a6c3168252028214fd3be25300588061c0fe05608ec718541dac1c904310dc425b86bc8b8f05e80e185760c481a68274a074c0e90f3e2c046bd8d020be0120c4b78b5212d018281ae0474109831b06bb884006680cd03068a841d1b285c184c510178836f04e605d0001802004bb8c5f1a50345035283d111642ff84e606d8047405b850a0ee81dcf2abe1fb05b210c427286ac899b03940f384960a8c1aed284a027004c131837786990ae409800ea05480d000be80e10223835b14213b2271a0b4c0a540d6a2604890181020e40aa836c184b35a66738a1d0274086c5bf8e7c1c2c30382df835a0c2626a046a05b007920e8443f8dab1be421f815282a90c0c25a4549078307601a1066c8d091a3c2fb816800f014a936e26800b5c04a003485190d0212c0192c0be82ac16fb3b067608af708840d501da071c1adf282017845a814f4306064388d9021001865034db5159a24842ac035810f431c04fb077009900ec452f8efa1b10224e0b5c1e609fc21906c609b0059817d06978d5b1ab5280e054819c0eb028e058e097c0b100e905028e1914c418020cc41e6134438085e887f5084c0d5627fc8581ab1327a2f9855517ff35566aa8a00031e04c04fc8cf117042a682e1857317a0342c4ab860005340d8039f0bc41d8826d01c803540bfc29206ff09b4050812204650a32135c190a00a40a41515353e6a78d360d1410e854d8d9312c018600f9015a13f73a9e6fd894e04320e1c31c8894186c21b61a8c552123c2ab862c0a0003c003884f50df61c79327a2fc835313ef36ae2f7023a06a20da84960e091dd72f5621302470bf227d06f809f602d40da05f98d47162c1f1004c02ac120029e86990ba40aa00f1437489cc126c18601c4843d12a837687b20a9c06c00d40348094814d41c6410b841817e337e66fc8b5f02ec00204f80d6019d0318018c003113df34fe40084b206a012f05ad8e9d18c61ed41a783dd08281b5869e8b9b09de16ec5d80dfc1d6327b404fc0a013d934f2532892108a0091240dcb6b1088198421482be11b835f86d5890902d00c7838408c41a10265a17d465419ac34d86d10a4e004801502f4096c1aac2e682a4835513df399653706dc08700d3445c8dc018301c461a4439f0c8425f85460870088013185f08d35175821740728040135033b86e78be10a8e12d856c0cc112841d8822e03300b7c285074009e404fc0ae83150a301af4265814a053818a4327050886c6001200b450b8d321a6335862ca02dc14c0338c499860802dc053a4c44e281cfd2b1e1ca84880d081fd45768802075416704ae8a59168a1fde05140a3131e39707550bea0aac0d264674d0b0fc0105c1b182f412fc385867809d2098a0d2023887f41abb276c085c306155031a86cb0ab402f00b6860a8d4b18d42bc828c83210ccc26b8450057b022606205380f301c44232a1a3c3480a82222452707f5086a18546528d7d1af92cfe0a9801413af34865aa8a8f07b0054c4278b98125c17961a2c4b0157439d077c0aa808340e901b706fc1b7d274e1468488124c2d907058a1f01c403205020d1c10301b1829e842f157534624950750096410c455e0e791c5c292806600180be42648693897805b218606870d4a19bc298c060803e0c08252464a0b4d09200a4a4514cdc10f8110c1a204111533399657c06c407500ddc3098a0c1bef2cce25385cb15a42e2c63309a500c002584268b471a212f1226c04501677364e46204fb04ce0d343ec8b8c1b5c25681c383430bbc28a85c40744042c10105de8d0b147c21480f0008a138f350e6a18ded0ed00d0849b0c84125417720b14163138b3aea5e0073004080c183a1091e196c26a019004e011d82b806d589c4002a03605430e461c8b2ede29a03cc0f18290436d839c06840dc83c00c001ce52c9e253042d0b181f8068089c102b80d405548c7519f825c800b01b8178534026800bb60a6c0f583c58a350fb415fc21003c913e83bb07a189be05d60bac2eb891c109817b816d03e816d432d467d8b3804380282489ccf319202a9012c00c8143b348649c066c06b0108c4ac0c8d1ca728ae1d7040208b81b5467b8a4e07a417b85f58d771998237007800ac107c2ee053888eb07bc078c4b68cac10a01af82190286136d3bb27760aac04ac06602c108881920254c17b061b192032a04da067800e803ec331896019202bf826102d1136739ea4fa05f8080a0cea4d94e3d16ec1bb019d83ed08b81b9c6770b17073810b05648c111940258e06a4044159133ae6758be0094012205bb8d27132c183c12482700ea02dc06f1895d06720ea826988a01adc2af8263852b173d33ae49685f00148028e4d64d7117582be02d902a611fc30d040704d5014a02944d58ea61a4c22c81df84af0d6821dc67189ac066c14903a3090019bc27d80b200a412a836006c78bd309e40fd858e0cf00d800de211d423b110234106e00aa406dc081e2a6c8a019f127b20d204441917346e61f89af03080a505cd0cde19bb2eae25f02b80a4021603c8045c06740cda44dcdef1ded275e130822e0b9029085ad86e1066c14905a40c9c19c72c0e0fe009b0f8c2d6c56a09e007f0055e4d04d29129c171819a855515c835507178a6307f00db41e286c414f01d060fdc3f21729374a6e909a0007800184b68c6112b423302ee83b5143b34e6462072c0a710fd252e0e3818ec1f6a0ae415d0b7e23d0643895305c817b84f80ab81a2c251002900500d1c28186898b870a400ccc3ec0c61149418601c483c3135836805aa06d8055810983a108f4169c27d828685211608312463a8942042c08584730c1c18e42f282dd848f13e02f0446c869007440ae636b4b5b1a7c253816202340b8427705f887d4066015cc5eb0d3e15001b56050c1ac1539355e6198b700bac0c684eb8d1f129417b80c301c20d982b6068188d106ec123c38d894c1a3f264016e458c13042a186a109900094012641dcc5a1b592fc2232020410d82e6c2b9828806e80cbc4740d651c132ede26702a40b7423a465d8a78036c0dd85f80c7c160820a007e020415db32e665c8b75081808883678ab9134416e213342f014253b6a73c8929052c0d50271075213f81c441b18528169431c06030ae0055006043e68a2018e42ca01a1015a130d32ce43185cc05180d745760e5b18601d6c16d82dc07081c1465e8a1e077c13105b60dc8189c202a04e409d1307345a41f0696096c0b2e4c14cb10f781a7029c832d130739ee73d89df033c050425f87ec195b272e13b053413e029e86890a000240035037909ea18842c0828a052816fb364e4e305b206540ca84bf0dec16681b1a087415c08701d406710ade076812605e08ca7194d296e016810812ff34ce6998b630a2014305af0ca60ee013601db83990d382a58638080406540df83020a3c1c0d26aa16e04a414dc2f5848c067802b802703780a28195f31de2c802e41395328e46c85ae00c4050052a8e6d1cd925da193048c0d2c216064e89d704bc12084a289ed18b4267008700ea10bc30906408b050b5a0c663fe4b240d000d641930389129435b861f891509040ee02e0090017a422100ea0336161033806680914014007e85658c9f1650277822202700a8c217046505a504c209844a64e9b9d7b28ae1c303aa0d1024b84c806b806e012985a88c9318302958033006c136831206488b590684055844a8bd10fe016481d704ec167c36286e9096c06460c8a132c58a15ac201c1bc050d13bc313869c092401b804144eb8d32150023c02ad032212d135524c8072c09540c8a3444af81bad259e0a181b20c24231858a07f2046816f86780c8c1714219204f41340e9427606198bb508d8071e4b24d71135c17641ab832412cf371e53c07bc058804742ce88d01848292820d04e01701320e56607ad01e000d850e8c8319052f0a26803c6156f348645204e405700ae02b209c41ad825981a882f8087221006240842064015d85898c7b14dc1ba806c018c149733366668c5b0c360d804ad0cb50fb010ee01fc04010b8333069008b4064412b039508bc18f52bea25e05000df021d865d895b013c03504a48d5d17dc2620203022311b62fe4348837406340ea84f48e511ca12abe23a04350c6020dc592880702a60cc845a09f417a823a001e016212782c046398b3c0a0410443cf09e111a0186c18482881154383873809a0050008c02ee08bc13981aa218dc50315cc307056d0a080480002a47acc60174029f01c0013c12a731b63a704f007b0138058b0dc21b83254418d43a107bc1d606a8096004480fc85968d5318fc21ec00880120f382ae84dd087a09f00f503de0a20105019801ec0360145536ba69a88d502a4060824a07c218cc24200fa0540189031c8660894c00d202f437b0a4d19eb2f762d5835d125033a04c9061805c0095a43acccf0f700ea01b003180b2422a86308ab1090013d05920cf01944298804800d7114e2efc62f8b860aaa138c4a40a94101413c810f02200d402be0642087406c00fc433489941998231e10fc4a41791316e4da06a1015001c84be8ce719142f5830283170fa82cb8474066a03e006544b60d4d1b472508163441c0be820b858f880d072413d043c89b118ad250204c00d8110433485be08c8093c0d484920bb00d080da618a43150f1c2f8065e8a5909fc0c422c3490018e423e4041833017d3314a629093d0078048054c0c5818af2dbe20d02460ca8256040a054c075c0f304bb0dc01c79284e1f603150b1423504f08696062413ac4d20ae012f820f8139009c10cc2de85fe8ae10530028245fcccf12fc15bc182845c149036a06f6897d05540990123056415cc1f22188c567171534aa67208f0013005c047a0b2e134824d82b2038413102f6844d06d8068407bc4730d391b0b24cc00ac0a80c2c23385fa099407f417e858f8b4917dc236c04981540ea026804de088407d008a04548c8111f015d01bd83100f8632e85c2868f06200c3e2c0c892187d2c32276050c12fc2c3865d897f010803544968c7214ac23a0272853316a131f2372039806220c36345cad71a58249011801ee0af825c86908a510868139056f0cb214561d640b1008b11022f1860e0bd0099008004ac8c390d980ef00460094103031586b6897306ae141c360087419ab249c18644e310bc26645dd88ac013807803ae0a081a2d2bea270030c11942f5832a03a2067e11345220d801b8f29f21d2824d094a1ec4617892400b808c05490bca15881fd40258168143c2f446170c030ab409e43420a0511f418c0198027a1241388263a879506540c2a27848041128160410a83ec15eb32ee5e08a0b04c801f84658bd918572bc618601f210582bc047a05780614131056b8d6119e424b41c20401064014b85aa884c061213804ee0c1018fc21ce02d40161230316850288590848092a48ccc2310fc1ddc28503a1122833c061207b0029405f42c78874150c1dba183463617a02fb063109d6015000b035f8a2f1884298826c8309109030b848f053703c6085434a8ac815c01c201c983070ae421e860e0a7808d418085b40b741835244e0758070131b31ce5af09d007740cd447b8ad4112c16d017702a70ce02ab4658895107c20c12279c9841950206013a048415942f044038501013202644878c16155c2a782f702f80ff42e40482060c03cc05e849f8d531aa5297a1f803f00ac81c605cd88e3057812f0460898117a023e8033003c13c533ae6758ade09ac0d004a38c0f0bac0b480a30210131c33f867b8a0b07bc0c3c2f488741823288e131034813442a945d3892c022007505298c6314b023d827d83030b10244847a056a05640ac84830e4c1a701fca180435a0b7c219c3e284c4055411e042109c617f427cc0f1809c11042f886338b77076808544eb8c0610d4159e180444d149d355262e880d01b00500154059018a5240617e04cd15a3337e64c899102dc05304da0c0012d822b029f838f131d30ea390055807980a383d50bac19e022e80a301480998220865a88fe036612305ae0c10187822be049c0de0a801fd45fd8b180a340bfa47dcce7105013201c4843d13ac33284fe05ca05e20d1c2dc086416c029401ea03b0158d2fe24eb06d8018803124014b0117ed2dd223e037814df2fd642f056105fa0bf42e68a4417941e1815c033c0c2c26c86a4097c0702132c5348c2b13ec199404b80980cd825a45f90bd10bb00cd03c48a550f2012f00ae012d104e33286cb095e061014003de085817402288145045c106826585610810000002044788cd219a32aee20502ae12bd2fe232a04bc08d40bea477cd2f1914264c1c382400ab8215852387db01d009f05880bf417e724be022014c139430286180a74098411283d509500e5c10d017c82fd0e6a30b46f388ec05f20be421a873012b01b181b0057a13e22b246220a3c03d0025a474cc5718ad2b2a10e003c11302e403e804d805ee10f840f8b4015f01d881e4833f072019085f00946060c11c05578ce116801fe00a5013e13172f76435073c09800bdc4728ca212241a701a702641281343266488a5016002b2200474417c4246c1b90639184b2f765a18849012c059c32f888817b72c8e25902710f022d48492055401f003de4704d11147c190816e02c80adc22f85a009e40a0814705850bd616a422b003f004e11cc2d7046e07b4098410e84e78be7115c16981a402f40ca82b906b6899106340a9425f884c194f245e19784bb0fd824644a3065300d401aa46d4bcf179d2f322f283d5137730de4180540035c0a685190d021a0323640d9c2fa0d2821045b8088505f412e036d080a15b422d405c8050119430c05ec89db097e0bc446b0c6c0b10088815f028f111232e86830aea0a0c0bc62a5c8d015ac1d4808202d814c42f3060888d4011a07443d6896015782880252024a0b3c223c41d854c05ca0ecc4d08db31b652346101826409f01fe04d5864b03b40ff05790be017bf284e0ea014413052ffa5ff0b5e079c065040b0aba108015e419004850ff02a0059b071905dc0bb8193861816d421e6177453b152c3378676885d01300252465cc1b11dc1d881e6020a0e60287838a056a06f408d842f8c7918d8214a09f42100b401ef45630891074a16d45c88bb7176d26a204400500c8625445ee8aff087008c047b0c96121c1a9022802ec118d33824b2054c05380d282f9083212681e1c21704b115132fa65f488e6021603c43d18b2c17cc27a022103c013882db83d504be05d80bae26ac9781ac9230a175038409f020d06258876052213f85970bbe1008141e045c08c11812fb25f60b8009180a503c009a410541848108013e117f336666c89c1072c0f5433f882c175722f80b1432c100c25f85328725012803e84410bec191929f222e037812002e6834503a006e60ba045d8cd617cc24301ed02e4069017ac5a788640120093851a8b5f15301ebc04782b815c330665dc0a980a500ba031c895110a415a810201d5116f36ba62a07d406b40b8e25ec7a612401c14187840814f72e7a5cf0a8703b801403f80a94140c237017a013611692e6e38b843404000ee85108cdf19d4228c18d037907901870597888b064e14dc4b68aed1907241607300930f862c284bd880508000bf03dc09d210381b7824482f1117f32fe65f88b000ae015c29a88d4189b24d61b585ab155c2b3457988ec02a801da318c9171474244825082e510d430f0333029404ec0a9446d8cd8138c19201c8034e0a5020b05d2097807b011a853f8c151829248e07081580e2c27e05a50a2408f010084f80b8e102c14c612bc3f80db0252065c08b0048c08fa29648e817c4209c0e3838610602550487867501b404604960bac16c82f7032f835f12452ffa4440530026805a84228c2b16581c4011603800d042044517874d05c213d03bb88df16b0208806300821145316262c0b440a6c0a52386c9f10bf40c5c14382b610b4325068489df06540b40308084c15701e6207242a014b52e325c608a000ac062051d8b3d152425c020c025c0c50259043405f807580b7c32b8b041968201e16f42df0a5420243cf857c072c13984b00ab017ed275e0ce8062113730365dd8a0305e4067445a0b310de0103a114440211c02c3064f08fe06840b76195c61215c022981c4853515df312662488db002800844608b2811ee1f4414100ca104c2c10402066c08440c404648c9b193527ea127019209781cc05d888ff068c16505a60b8813ec1c0a048409109da1f245348948092a0b6a426cca812fc155418602dd112733ae4da05a406480ca41e286c8170425d420e849214912e924a40644017000084890b2616082778248841911902ab842105cc04a4069030d8a29193724161a8833309d821185fb89150588108055c8b6710bc161004600900f982a8848908e809cc0b8849b0b640ff0147e052c0a611153412682088c04980e102a0072c175d222616c05310e1c1e3c5b10911022002204220c4c191f28f6244839f12a52e5a31a0384066c0b5e3ce4ba314401ef017f015e0a3c1fd056487f2025e0ba051f0b5e162026d010601dc13a12fe25da8a0509340b5a2c048580d5810e412481e6110734b664807e604ec09d81ff0758111c1608191852715a52d5e5ab89be0330016e37949c9152825c817401b40f1427843da855a06a013105370c9e18b820f6169c2d405fc19205e4088001c80ba05418c5718ad21f6006805011b32d463da07440a6e0b4c43e0b580fb41ae8247831b104c2f6857487a103cc06a8270073e161420d816785a916a72f565690777007200e42b9884c16a328be24482d30be426a0465051c04b00e404db8caf1484182c16903a10bc41fcc5ab09af077410d0400096c172721d80b6c12c0f6829145a38a2a07fc0e004d58bd910ec176419382640c1827f05bf878c059a0d402ca08bc12cc17e8162044014592dc647e86880230023a438cbcf179d2f4a2b8021010342c8040b0568031404c83728ad517c420a011103240c841f6c53f083d055811d042d88d51558202805e014c11ac2ef85d009ac06ec07144368b3e09c8084e15343210f302cf861289e109540b3a28647de159c21000ba02e4143b2fd6535873501bc06fc45c0a551677286623e830f0b0422f83a203c8059c0bf03cb0c101980206016602d407a01ba849086ab06f011f050b0b3a1673266e09f019013d92da259289f9049801da3e54a980e20110c0e182fc133b315662a886504380b101e005ec166f250a18683de13402e305dc08a0021003483b109fc0f0c1b08250030011c72cb63e9063c07fe0b284204ce19a03230e06f007c09201d70516078005d415b04bc89a313bc1c4c03e807e0ab0208856a09b808100ec04da0c3c107014081b882ca0fc22f284f085f9037006de275c7b6164d263e18d83a41000244859489230008021c42a8b4c1680284026504aa14792c8e34583c405940d283370a0e18f5221e14e827007e0204063c88590576119c4a28a71119817d200bc0170da228604da09240afc0b1e42b4b1f0f8813f009401fe117c2f38566076c069811a035007d815d82220101033a0f3c22e454f88ac02b80222429cc0f15a0263029e82c710a72c6a2ec831201ec03d84290c44157c1ff81f982c209fa20785b90852025c0d985448bb5176921420420214128c29f058a8a6f08b809b419085b80e9012e81570276109d33426420804058c0e2027d07741242179016184d014282b3052988c101bc001044e0b2813bc22b016b0180113d2d8a3cc054c05400c184bd8c2d185923c21b482c505f018604f386c6058611b04d28b95155a1e5400c006810912e4249887b109140bd03f48a830f8418c01fd83710d2c273859807c2033c05a029c07bc1617220617e85df1434270058408aa01e0022e2a9c87816d127b21710196113f313e47e04f105820b044218c3613b01aa01c182c1083c1b7c4dd883407f213444ec0a881170189406d810810832c165828a69092410684ce0b2c0f5011a215f43060aa4239860d084003c407861dac75017b1227e13983c013d72cee46f85e2011a07f84a48b0516d32b662ad82bf0ff42ae83d805ac01e000d237a4ad016b41dfc15e84140c8c1f20518881d06541040372086414d01cfa045408b10732f0a520886108ca0af23fbcb0809f0096c163825c107f32be657896707440aac29087a815eb236e0db02f010f6256855207e9001804803b408fa15e9280a1d602a80d4b22663d404ec05760c184118c4c18cc20d00fd032c0cbc1eac44d05db049c11404f98aad15dd284213200880ddc26a05550994042801bc3a80a110c900e1e15d43e911a02f8860007d004a209bc199064816e523ba18e040413ab2fbe555072a01940228357896d11281e4823a02fa10dd2b9e3668610096c0de84768c2116801d30094012c09d41e8052707d802780e405610b5615d41efe040c0cc0c3c223851489f90a840d704410b6410d4145817282b50e602c003fb042605700ae01ec06c0161f254e1a403c813a52e5259f87d301ac01604528b5516a9272222c83ed0e4022bc39984b405640b7c32109a5156c1cb012302be094c1d905d20828057411604be8a95111019c802800520e8827e856c8b050b280ac84110adc0f34168008700b4110d302a6050822049c0f7833807f01160175015484950fd822d856487e00112022440f8c06180b26fe1e902320db827a82be0270056a0ace350ca6f17d5251e1b882a80a7c203856a07a402280d504b209e015af237a08b8180128d2b3e4c6888c06cc07b8301887f0f241370159834d10a030a061809480720081c22987080f841436159445312c829ec49d87dc0180025e40bcacb150025b015f019e112b2d2e407052005f011884e30c0c16ec1ff819782b2038612c05810816055c11403bd095417212052044016c115829ec3c7867c07e809543ad0a8d1014180016801a80f802f8861a0814024c049226947d412001af41b7055115632b0653d87cb0108038c30b888810ec1f3826b82b00e322a5842904d605600bc03dd0ba013cc17b80ea01a809ac1e1055e89c707cc10e845089491583203405e401810ac2a5857809b808b2120c4f08abb0efc133c0c281e80a0021c05b98805042806c022b07c816741f2211443c612cc2b9846c86e5036003e043c8ab915712ab22a882b5101f2ad627b024901aa03543cc8b6015b01c4615643d50a741d2859f08bc06c412683d3888b15ad20fe052806c0d1c29c85f489a106e007504020af80b880c7817c836b11852f0a5b808dc07aa0d2c24f06aa14981f4403181f4112625f84e90726010e06b43e2894c146c270826f83270c6c2184375844004ac095a3ffcc9f16501be416682cc0a441d7842f85b503e40e304cc0b4c141c1fbc0da80870ffb2ad255a099a042001ce343497b0f7c18181a7034e11e42de85df883b05d00d941d685a014ac1e9e0e8c3e414192da24fe0690007800f63fccaa310b41e9824e8351101c283c3b686a409100aa038e8b1517df20ce09000e5078219a44950683055014b850d8a4513e01e240678088099822205d98997088e0bcc3ec8b011074131615342a70d0028f0426049404c00b602a007bc142020f41d104d113f829405160828009002f440f8aa4149424c0133020612512a5e3b48540048007e829508ac16bc21841b002b509a421105b8886f064812e05010a960e0c117e00ac0660f9028745298a5c0aa40c0838809f00e600fcc08f81200fdb2e865d087ed054010e0280067415ef1fb0151c43b0e6a22a457b07ec0004034441a0acb12901dd021c02a40e2427a82e202eb035206a437b8aa816b0258022d82a308901bac54588f004400ab84be8ae315c51f9e01b815012db2b864b7880b08700a882d188490ebc12e214ec33f108c3108552066004a808b023e06f0108c168815084450dc01f7852288c7034802f03c609f413f826701b001da10a42b503fc04bc05440f084818b9317251f860ce819e05d0162042005e804a40e784aa4b20967f226608700a80efc272c3fb079509a20a4a3ca4a930d1012ac1b582d810d72e3e5a6079b0096012c25b87e41613202616505521340262c53d87e00010028822e0666150525ba1e6023a0fb72cee40b04b6053a0f9c3f60a5c12a8166a10f421f09621ec056c092205dc0ce04b58ae915d1209206601100fbf29d653a8a0f09100f504ad0a7a0b880df817c829d0b30252850c86fd06620b24270081415cc208819c843112042a0c406856a01ec02103ea0a78112021a021c01bd0b4e210c3a484ae021404263aecb1016801e3810304380dc41e8853b8786052e10a0392889515a3200e00f00500d3427f0599096008540c203a709c40b880e641a8829a0f9f2f765c5889d072c09d820706cc123c1a400a50328110c244c498869800d0063c47a0adf15bd2572214829d0b2820ac36184c80528094435d0ac9186b1fde15c028c09581d143cd8504039010604d809fa13e023b810e00840f1428884c58883030802404320a700ea413c8148036811482ce0546079806ac0a5e108c4aa14bd20ce13f83a812b72c764d886bb01c802c03f90b0a11a01da023982db10112b623de05dc05dc06ea3e1cb7714841a3c08c811a05bc15d44d4076305d0143051c0a5c14b7220609f01920d38207c52b895207bc0b1841c8b130fc0123805800f00f5c2ce84a98588043208641f68684138c23d01db041013b9295250a0780016802d63bcca0f119e1f2c21083b10d9822383c3052006200aa828108e816b01d72149c2db09d421b859e87730526107c3ee88e50d54114005a00fc1077294648f09000a180d244378a4e0e6c1286088c1500f6c2dc05d808b0052c0ae829a06ae14991ede10a83b40d201e10524886f0134005037e0a30163725061c501ff0f6b292221f01ac05240cb03f48aeb159422441f983440a9c1ea056087b4022e0c18438092414ab1ecc040c19e0ecc244053c094406e0077a2bec87f0e000ffc12383040f342c285ee87ff04ec08a021606dc0e3013800f60300127529ca53908ce034002063d74ab9157128d21c501060f5f28f63110393051c0ea04410b0513c41a400e1017805a815c04ba86dd052410604428ae716b01db403e81200fc82740403870b08400b0c33c08dd0d8016c820c828e0aee2430558077402ac08d02e70726146d1ea214684f5141f2aae52e0759013e00a02f68805146b24be20a028c0f4d2bc2372046005ac09283ef8b5b125415d40f5826409181a8046587fb07980e704980a38146f1e90059c0b30f472ad255a09c607c00b583f4895d0d64109813f028007b81db059987a205160c9029687fd14401b901320460139129e23cc04e0013802e835708fc13c027001e901680f3f29d63b404d202a805783f40b7c15541e0019e03a20b541d784f287190514104030d07200f30143004000840f3f2bce579899709000a143948a3c0b900d3815d029c0ecc29f859608bc07540b001d105f413bc1e6c0228188124328864e1873b0030069048a89e1143f24861e503240c9c1fcc38a84ec03d807e04008bcd16c81e9017e82890728186c3f4861605b40ea846209c8143b22ae09f00280ce6258c41606d0054c044a3a1c9cd0d1c101414303a1115b2e365300666050a0a1416505dc14641de816f843b0fc826205750832024002b83df8a170fd81ba820403340eb025a034a04fe05c406e43a88af015001c3802d006c09841c24509879004f2161450b898f1425231a0dc00800a3e1e90509091108100acc2e189000da00d920ea41d50f172c6a478856303e807ce242c7d815b9227e1cc040d122729164f0879f005802942ad87e011c41f801d703cc12512832382048804800ba830888e714501ce018a82d509b41f00561878703280db844889450eac132201ac0350e7e285052d0a5a09a807fe3a1c9c60e0812e40a381d4108f2cee4ed8624040e0c9026d0640140b1e0c13fc4020bc41d6853e07c00118013a3c0cacb13f8221020202b40d1223c42d6032205b409f03c00b0015ff224e1c9833309781a2846b06cc01b0079848189ff13801d0003b00a810a426d046c0866091809fc2a787e00e1c16e819601f00ef92e625cc07800358075025206f80d3c114c159040111fb2946496076a032406904500a94148c22b014881530f7527de37c847c04fc0e4030308ac16611de213e828503b011384c7071104f8123c4c50afe15fb1ddc03ec07e0b5420ac3a3864c062c06423baca470c4811941c682e40fbb2bc657888270380060823e069c140f202618884df13ad27be3d8853600dc02d82cc881313ec232813200d00e602b0840504bc058009ec3b88af2118e16bc171031207e0174c4f588e007d40fe045709c614091f1e04380280dfc23d04cc886b06b00bac43f89ec0c600eca0c7418f0986222057487250448088e239c7a813ec1dc41920441126f28de3860490019802a43cb89ea111c223825802320ed5278e375851c0360041a2c3498016001c1c13c038d0b041ba84f2876903600de02ee069c12cc1b7a03c40f00f2029f856608e6072c0d9840589370a680ae813b82790e542a9857188770438042c1bd85f412241b18093027611c1281a503083802a007c843509d8148d251a20e02940b401ef02e903c8057e094c3b10b64147c18f213ac27608da1d683ae047003d00d88429094e13ad23f20c600100c4c21f44eb08e3051c042c36f09bd0e9411ae0bec31e11fd2b425468799054c0a4018f052e13a91d760c583a811302698543875d00c001803ae09d80f781d3023f82740a9a1fa433684e4070c0b983e68acd123416a0082010608d41d085198797049811f04c40a3c14281bce00c40180a6a1fa446207a8080c0a68315892b0e280fa413902730eaf2b263f6057006d00c7c28786d8131422081ef03ea104c247c4e38756036806d23aa49cf11dc21302248395102c2658384054606a20c0c2e688a514d41bfe13842cd09801f18452054403cc0d703d308a00f54159c03a80480ea328de4f88963099009c033809400e5c117a03640d80cc8259055d075004de0dec27f06a811c418b013784bd0f081ea84e0874e00f601ec34209b114f325c61d101c20f2127b2296029003b008603a38a77157d23da1aa01aa07bc1a584e3070e01e0099846009bc0f3c1678072021c11e526e24ab886107cc09b6299481b0d300ec013602740ad02580534066904da0ad01c605e80fa814c613643eb10d426f850c08a403a804883cf09b8141522ea13e01080e8b26ca2ec838a02e4097c3d40a21158f1de60e70199043a12f04d28831072c0f8045b8a7114e11d0a03d007c0e0825b8335057406200ab0408896d0d8c15901ba82a90efd2bf253e87010268061827506c413551dda0fc04200edc1de849e06d2000c0018213069c136722c61ee83170fd5296a3b804d0057c090639e4b1910e0135c0e3818808b41b044d30889076c0f7043089590f20174000c00c20dfc259c44587bc08040dec42609ab0b600f4017c82930aa42380525869303d807b022a07cc155f1e761050318115526823c7852700e402702920762133d260225683090fb7277637d045300c604983b90a2415531d9e14c83fb09f0172c4cd873802f80c08332874313351d7a05200ec0e0027d054c893d07c00758399099c0a200b5814a02b20efd2a3a41005d006e40a801cb05c413311e820ba02b410f8269850487c301f805c441b8996127821181ea826507e81ad0329039402b8056a3714ac816251cb60ec828a09fc1ba03dc851f043c1028456096c12241db805e004b0e57263e49e884c04e004d032208720d5815b81a203300ec026b054387930598098c151857c0ffc149612ac3c610b8280051e0730010003a03cb8a170d3814801a601da0dd4253031604d206d209842ecc93f95171ed6075005b08921abc4c5877e0574153850889d113a11d3e00780180a381de84c2890706c405fc36509fd0e100f5613042f30de026d043685d1062c0a201ef061411501d5818903840f0c219c41a061300d002a039009c0137f22361e603660f4427e83d2044604c00ad02b48867144c1c38126021406181868417051f04bc105c3fe08a40ee8144e03bc1220f8d25f24be09b8090c08c03b0897b0c6810e405580c20f2b29d653a871b033c0a8c2a386ac13071f0615903780bdc1b7c4bb877e001801683e58a2911b81ce01b402040db824d827302850426090831609a4157b22361e902c409501b384808675020409b039a88a713681b5c03b81a4108325c644c07d807d60bd827b86b40b700d5212dc25c0d6a2ac0587071402f805ee21ec6f00f7c166817403cc110726d649c8843043801bc357891c11f41fe00d500400aa01eac2c3833c04d20d744098a5f1338193410a82ac061815304d406d204b410604660a2c14571d3e05400c00a081cf03cc86bd081c096638649690d2c14f416382900faf2ade52f86b401f203e421a869012cb1c2c058c2f4129925c242c067c018800ea23946cc12c523fa22602580e132832367845c05d00aec3b58a500d200e70155829308e41a3c47a87a404e00b4843789d513a91c1a05300300d7423e84bc082c07800f803a288150c240ee612ac2560a042128526070804b40bf01b105f413d41b9c14503c1105c24683a7053a006001c834389691350246025382c70ee525622f10438035404a03958a491264185412c032d0990187840685b803820ca02e006b412b320560c2006e0dfd29e253c086c0698077a360c91709d00c0010201980b6c24284f807b005c40884241868c12af1bf007b4342120c243c40485b600ec05d83fd895111ac1f9816e01f809001948341042f03d808943990af2156c1dec188029108d01ba83dc8501042c0dd03ce88cf10901ac40b880720c4421d041a07b0057003a835309640dd410b2128c3530fed299a533078a05ca0af40f403ce128d1bd2104037c0fcc25d84ab8654006601c439d08e90d1c1680171017e0d24238c33b853004fc08003be8a3b13e01a9c07d80fc08541ae049b07f8073e129c41a084c12bf1bc003a40b00a5c1d1c3ff0721078c0a403978a350d700e8c0f481ba0ca027d044b84f2049e0a1022e067c105c1b6017703540e1821104c406f0012800d83a6893b11a4217821484111068230433a8426049c09e0234078814671ba806940d306fe19e04f1074204c00db8427893f0d80143404d80e00f9f24d647a88df0906093035109510b900d4809900fa0ba824484f086a503780ae028406cc124c1adc14d03ad0ca01e60469862700e801d02d08895133821b0207824c0dc724be1ec81e0053a0bb439d89e3131c1ea81b001fc08441a50441069c0168062040008ec125b1b84037c16e0fbd24ae49588c006080492273c7a70db4116c145024b0dbf2a964b1859d048c0b4021605f00dd8132011403cc0fb023384d007de02e801ce27fc74a124d210212b00f60b3c1f9031903e903de0d683c4899914341a7e124431f06b8133c49186dc04920fe444589cf1134169404c80980ce424483c18643075009ec36808f50ce4181821302820e3d282a505074e01b0024822506640e1c13100c703b411f7247648e86d600de01bc27007a511901d881d282d30e3c266839004bc054c080a2724818102414881440246060c16604940792068410b043808dc12471b48074c0e90da325da46c8795054c090037d08460cb81058122825509d820a042605a405d00a9423a870c13081a36121c412109c2408320045c022001ca366c92d125923da23682450c242310361042d002200303660a1813401952121c351076c13b8488071e052c1058355876b12b91cd206601140ef726d64da882f06b807dc2dd8804099009fe0b5c1c20d4025d841a063006d209bc21f06b812dd1d9e0ca8254104b243648686c7008404ec3df894c0e0018c01b901bd09981c382f483a804840a103648a7b15711dc214a01ec06c0167838a84d403900c9c37287c9117c1f5009300320d102328482082404ac08583d408c80c9c10340e3837810e327a64f486c102d406a415184a410c818920d8430c0e1c22b04ad0708022801b630248450e2018a81cc82410d7f259e2d8048406e4087c34089a414131af406dc0dc072819c844705b40484118846f88fd105c186004e0072076817c847c8895082e0946319c9190c300d2013382df0e0c26f840e04c40310061e203c68812711ebe12a82d6105f23d647a871b007800a8359082c11f3222e20883350ecc238033c0408047408e21eb46fc114015ec0dd823008201a10493863f039c0c9840609a80e70111202a40900ddd23be47788ce0790081e291c70e0ad40c9807900f40d67274e4e98707051e0f0c2c6064011581e001a5839b0ae4193847606c0007000503718993132520aa18301e20e0b23a61e6023205b408e835709fc13f71e8e174027c090c19983e2055c016c0830401893911f419b8038017c0d5c21c0460874b0668077426106fd0c740ffe0e2c1c6092c21c054206ac047408e21ff463a0df8147c14b0431101021203ec069602ac032038808f0112c1fb80e200250d4f238230f0474048c0ad43ab897813891d0e11b821005d012a846e86e303800b603c28909108c15b6037c0d20d80225433385d407b20aec394894b0d4413bc15e81ca0d4727064c386a5025803c00e704080fa0165a118c45310bc229848506a200d004102a7076211e81fa01ec82550d7f277e39c03f902b2056432f097d0dd00f2611a423507f018c446b881407540e3039508080e64160801800b40c4422183e586bb07100c9c3c788e80c8410800d501ec0a4420c84ec86c90522089a1f8c6f013311a6a11983ed0e3c1e6437504fb005800a036d08ce110c21a81dd02400c601f142dd839001ec0480318891313551bfa0e4025809d41a08475865d04620f6c2ee066811971cc604b00050cb624d83c30600070c0a0037188c707a4068011682310bc423c84d38817072608401f886c412cb1afe08d02400f1821ac46186cc005002f433e07db121d1f9a1c28259083018b431683f004600d703de0a2013c81952117422f07de187c316845c03180b7039c07bc108c1c380b000680c38212845e886b05640354346892a0d14112810002960efd26823da04a403d0079213444980f6c161c11683900fdb27364e686f500b0009033c88950df819b01f7822e0aae1f0032a04e0064208b2344499911a0170002e01440974180442f0630045a1100410083c116b1ae6000005409241a084448769068007aa2c0485e0d8c120c163022d0abc21c83dd84e104ca08ac19e05700f0c190818d83df106d24ea49d0684013401c033588db123920621e0036c0f8722b628502df045608ac1c986b411dc17360dfc1c007cc1ac84a6070003c00c9842288ab0d9c128c036806e0c68217c42c087305a002d035408ac0c2412280c500e50cfb261a4a606e405040d382a8062810bc19680f603080be61b0434f047500a201442bc884c11701cc81ba826d0d7d245a27f026404540a1034d09b813e51d9e189022505d0149c41f860001d409383ee08d00f9c16b005101f80ca81bc444f87c606ea089a20ac63e0c1011880ee015c0c7c26f84fb8676044e0a301e905f20e4014d010202b80f81226e44d877802e001b231a485e0edc1a400cc00d80d5821e82cd034204320d8c3b2896d130418c20f141e302de0e5842d86a5052c0dc033a07f212711b2e06180780cff23a638405da060c094c38388a60a500f7818882630d5925c243805700030009820d0600112519b60ed83f8111323a6451876b036001b024a86c1112f1ee61b6827f0d9524ba2d20334039005d62d2c8b00f3c12500e501cc06e017e843086d506420f6c3b887dd111b19a404640240b481d7a44547d007140c3832a078c0b280e640eb824e0a601f804da86ad03c006681eb06dc12d719980ab42a80f6d22da370849100b8016e33248870d6c1ce026282250ba81fcc2fb83d501aa0444333092d0f201438150030c097817c43df861805340da02ea8711114c1944001802c0d7b247e45f074806ce087c29a879509700a080e702280ce424184bb074e061c0ad823405f210fd197a04c01e60ba01b40455865e008a03b43c78882108c1da018f01d809141c08322048805b20a043240970132c195c135021f066c156027602ca043c0d903d0087c10f71d0e07800070cb3237a46f0802051c043831408560b3c0dc010202f40c8c209846f864f035005c4130845010eb195c10e43eb1049245a43385a900c8038836a88b70c581440147014a0cab21c62f404b6055c07102ac084c128f1d860f90120080c18b845b0654043610d43ed883b0f161444035006c088a1980437079705cc06842c788980c000cd812a824f0c9024103ba849103ac084817c04ca10d91eca19e03a8103b21a6434864f015c0064341880c10d71e4615902580e6d21ae2b883540128024e1e9c6d812a1193210c02c408e419f048086e305600d703c7086a0d26135c066006a0aa01ea83be874d0834087831d88670c0c0f7808a00e40c0c25f8480058804300bfc21d857c0f841710120035a096c162c352848e00d401a6323492d11dc1d381ae82bd0cec1fa0233031805be0858322893a11b41b5411f81500638160842905f0007005d83c2885b10441ae005f00fc0e5b216642c878506b00c602bc869909e00bf812282160b6224884d90642042a09b41a405700ce410980e202d00eff218a41106e702a001a428d0799117b1dfe0f300f60bc41e9c2e9843c05240e103d689331074151410a021504681120404063602d009983b008fc10b017e8039000b0c772142343864d07dc084e31d484f0ba0128412181600bc823f03b6045301c203841dd85e010bb1a0e1050408110122c243085f100d801921dc45cc0fac1d581d2826108d01b3033403b60424084831b092c0d9c0f6210242ea093c188844f071e05040c783bd880b102017f008601080c6f21de3c006840588098438b88720bec1128151826d09001c6849406c4054408421a946000f7815c013803500e081f5033d846b003000602520714113f209e1e001c90bce1fdc2908312019005102c487f3122918ba10782fd09441858447862e041e0fc02b405f4113318b4031c0a80c4422604730778052c05c8329888b08700764107020f0adc21404680768061806ec1e185ac0e8c14d206f421c0ecd20e233904c8012805e03b88837106d1f421d8821108d81b58311040004b80834313897e1254174e04cc0d205f4133c333845c041a0d1c3b088330fb81c200d001640e4320d63d3873b050404d433d88380b7c0eaa09f42220c2420384810624039807d013504500ee817dc12d830c0d74220845c05e800d800cc310882e0ad4127018301c80c4122022a003c00540070230fc96f12dd187e06b80d8065414d03f7866305100ff031206601097187802f40a0093c199c3bf06b1052807a035688c10c9c0ea80e202600d6f23ee39d849302fc07981f20550104b1d6e1a2833d0dc01ec441186bc0070036626646d810491d4a16e02880dfb208626202bc0300064e2364771125f19de133820807461a40482061804100e1839c07c20b040f0c05580d80aaa1c5c3c9075007f8081c30a88220aa00ef80ab016e0d4d23d245885d5040c0bac1fc85640fb4161c03e81b80b20197440d061300cc019830908c410b01d601db02820b281d702340224038006fe30849090fd8174c172021505d0137840a8653023009903cf08860fbc159e032c1460d6820e843a076c06c4081217c44fe0a800cec0c5818c0c1b2586438057604bc0a4c21785bc0bd00ff0119833b0e85203e407879602b80068329880f0fac1c200c0004c0ba41f602d3043003e008f434d08951050160811a0202047011b039084f5034c0db83c808561139181e03280660c0f22763340508066808dc29586f80b4411e816f8202085a1c0846d065e0264036615dc51810c118b20f9040e10201f383e705cd00ca024423b06810e94192013b01a40bf420b82d8031c040207fe300c8e30e42155418a825107d4166c3ae063904bc0ad039a08000dcc139a077c0b40bfc1fe841b0736066c0b7036d88790c1c10e8152828d09a81c5046585fe031e063c157854c113317f40dfc2f40b10195c2cb8398002001e834487fb0ff51f721ef01fe0b401fc82be032a003c00782fd08f411e718d611c835309d4164c38485a0050a0c8c2ba86410fed17e202e00640a901f603af066e074808b02c08751086009a80de01bc0c5d2472456066c048006e01f805980ff517d6062820a0c441c6041785f500c006c038607c00f781cd017c020c099c18f02c70392035806ae282c8581140153808b0118071c16202df042404b80cb036887e90f6b1b2e0e100640be11fae3f58760048003422f7c7eb071806e411102fd0d04211045985ef03f407e811704ac10d719960f602a60dbc21a843205f40160018e26b46d30c6c15a8144015c0b641f502cd045005a00bd02b20730116b184607e0150080c16183f205ec027c0c783e587e30fc517a602f80c806b813b03f08785069807dc31788700b600ca20d241a50b62232032a033e02d405a61c4c5c80fa819bc168032d0da01ff03ae04fb017a02f42f287de0fbb1da61b702c40b541b1c277839c053408a023286ff108c15ec0fb0289083418883e4057a032c09f038a07dc0c58121800900410bc31f6e3ed87d207cc09b032b88210ab00e8c0ac80ee0b74216840b85970384096c1b4848c0d8c132e0fa4323096015dc3c985a000a8014a2c5489811d51c2a19082550c7b2076237022e03e8094029287850f14169812f0187070615dc3c9059f01a809d836d87470fd1194202e00c80c681d183e6870704d6059c1ea05a00ae40df60a9c18c0c2124a249406b0059408a81dc05740c3c10ac0f703a50f1b1f2635b85af0298023c30187d40c9015e810101140a5c1cf82e8038003e20b1c3558891112117fe0dd819402700ea0423862b04080b60362882510bb17e603600d20cbd1f0e2a1848405a007182a307120ae012a810500de0b0420e84448649029a03541be058c0fbf196613c83ff0f481e183e005d0005c009023b86150c0816081ae01f00b9f21362fd037b02e607a031388af0e40108e0d3c1a805fc13b43aa065105b20c5c27d06000ff5189a018008a0b971eea3a6868805b40bdc36b07f90bc40de20f4c1ea08421b783ca04d8026c04d617dc5880edc146411203350e1f1ed62b7040c01d002102f7080e101b1f9620581ed0b8d1f02234027001a40458305887b106c174c0ca821c0768149840785c5033c0b1829e06180f8f171003040d809181a4041f06fe04dc06382e98765081408780f582850aec1e4843b8697058008441cc85600f5b17b600601680e911ff23fe06000130055833f07740ef41c881c281eb07bc17d02640310048e07a428f883d0f9c12c20f4c1ea06e215702bb040804cc0ca034a87a30eb0177c07f80300b7f1f863d086a302a800b424a86840abc0dbe0f442bd0d1d22d242e056403d20bc418603ec0e08146c0f403110dc3211e42385f90000010020406000c0614c418601e70a661c6c2aa84ec064c069e2db489d113916da067014407c4155034884e304380ed03c3079e0c18108e00a403608b8198040106e8054005b22d9c82b0bbc0f6812c01e609501d4835d841103cc08dc1dd85500ec41a5810e02a40e381e403e305fe00a802822b147490eb01a6812c02600c841be425b83080438079420706bd105018dc14f01e10554147041005b003cc0c2033307900ad40c7401780300adc1e883f08781076e084c2ee07e80a500bb205d40bb09fa1ed0360040a034c09d81ad046e0e7c15680f1032c0aa817b83c6861f01a80560351083a0ffc1b781a981e30b511e2e1fb821c016802b22a847f8109d19de11c816a06c0150c3a805f50194072035487090e7c156202d413e0c481d383548601068c078619bc5220a980e28104822d0bdf23be47785a403c008901d285a40b400e5810c83030b7819f03a686450270021029587050d8017880ea01400c5b1f062be03920370094430f87f0107f18460cf012d03da10203a8053603be0bfc30907600f6c173402b802c0b3f1e2a2b984d80660077c2ce877e08000bb8156029a0cb120f241e05a0019c032a1ae45b00fdd166e0ce83780d2c1a6837b856d00b4001818904f40ef71bee19f82130b9d20fa300035c03bc09882f208000d3c11580db016605f01408365058803f4093834fc76b8f0b16f603000860b2d1dce36386c006900a6835e87730a6c0d640cb819806e41848397848f028805f01c605e8104f16500d9c2d30c301cc031403f200bc03382e7073c0ee11d621d08245087016a829903570186030c259877410a316f60dc02e408a0135c3b785a003d40d282b386270f00154403380660b1f1fce3ac861305f00768295871106c0085c0ff81630aae1fc04130682059407561a9c52e0cc415c00d801f40cc41c4438b8598017004a432b87ce0f9b1aae12b013607e817e82ac035402dc065025687870e30105c0ec0251079414a82e583f303ae0d8c38a07700e50183009000a809b41ab83d706a602ac00de2c3479d0a000ba80e982a90cb721ae40f85bf04b8075c09d83180e58153e0eb42fb0d511f9230003a400b80162281c6db0b8c142815a01fc0bcb1f6e2a304380640075828d07bc1047160806040c1049e10943ab858201c00b10393871b0d80144c04380dc08d817083aa869b05c608dc2f707e60b640e880a501320b79203a33d845903cc05e214944680ea51b0a18c02f00d331d4635404ee00d401602b087510d2c165014102340c241c6c28c83980378067820a06da0f3413140fc01d5069416a83ed857a031e0bd02ee864d0b78115805d004c09a01a8c36606b1071409502fc874d0a380df8030002a091e1c743e5853d02340900236051c0e1414d20e8c3570ad4177c3b785fe01b802082d187f50fe91a321320150093c19b0177011d036606cc2b98816102b18ee14c81d1059c14d03a0854d023c072034687430e1414e402d81280a7c190c33485b0055406481b6055c09400bf810e02840c4921ba4068585048c073e194c5020b5e0ff00a382400d171dee3bd863700d801742b6873e0de01a9010300820a0c1b58288034403a40c082fc07600e1012840fa821c04b00f843a7059f04040b902d4072c100716ae04e00b40b851cde2d504f505ca080c1f905dc0ab4102814e81d50adf1ffe3ff8568007202e41de850c0b600f860e5c38a0e491db23b60568007800f61ecc5a90dd41b0019201800acb1ede2b003900494072029407cc0bcc0d0a09c417406ec14202bd0478052c0b8031506e20e5d1642024000c0b581d383a8869f06780a442d506e50a740ce60e541cb04b813803d8054c03d2072616a45280f65157e0b082d80c601b702fb83d500b4026c2cf872c0d8c1ab8156012c0b251c9e22c8290018405582dd87b30fd1176e124028d07ec14a03a885cb039009b0272859d0c54117e00d401a098c1cb03c6064004a004da2acc77f083807dc0e381ec0a701e703f08691058007d0168045c0de013e206041d40cd51c7e38f855800b806602b505f60cf4171016c81c9078e16382178267023a051c2a30831105c15000f601c605a813602e8847104d40b6033287230c9c16680ba00a40b3b1d2e328857303a802e8257067809f40e70118828b0c2d203a407055202bc05760f9c3ba0e2d154208202540a0c18483ba0519005200a428d06e50b28136816a82db0cc91c4e24b83a00420050a2a6c7cb0f9515ca01e00680598113438f054d03880e3034086850e2f18de0a00055078e1758384060c05ac070e2a547a1096809780b5016c0a971f9e29a0297037e06fc19385500e78175814282d30bf41ab8354054c003001fe227c6570d78182018a02880bb41b58276036002d006bc22006390f7715180c34187053613803a0855502d009f035887410a740cf802c005c09f81aec383073f07780850262063409cc0c8e037c0700a851ee23540434030009001f405500e4c13f40a7826008b0157837c84e300a8027c2c587800d5c165017281c0089218341d8824c043c07a8277873b0f6919a2174024c0660118837e853e015607e034507020cc0133802d00360bfd1bee362062105ac07e81fd85bb0a440e7c11d02310b5b20d641a853b030006981a404e4093c0b720ab426c0afc189c333056d0168004222bc6660e8d19120e400c40a7f1cfe294032103780a1428586b90ee41518103821304500e4031204cc04440cc833387330eed14d602380900afb1bc62b9852b03c001f82a3070809e40f7812001810a671eaa39885330184012618ec4da0d181488106838d0e071bc62fe843e00ae03001ea85290ddb18ee16201ba0a611f3229e02b0039407881ea06240b700d040dd01bb04a410e038a85ef04da0adc30f47428eb714b803ec0000a641ae0398064a05ac09e02f586e7084c09b0085010e063016003cb852c0372077416c84ec0da4163815582ef0c541b582c883b1007802302a406b00b4a1644168012c0a531b8a2688366021002e827687950f9f14a00844240089c133c35284ee03700b101ef048c0d4413a000b001408b41a403948657063608c02aa869406f007f80fa81b70a491f023e005f8036804a81ad04c80c78121405981be0bec1a8830604d201a4044c2ef86e40cd816c813b01a4069c142821e02bc044407582a287e90fd115520f481d5066414982dd83db02b808c02c406880e4b179208b8052085c178c34805e9038c05102d486db09940c340da03110c541cc8351043e036606cc08a02d00daf147008842180c451d523aa051c0034006a28d471d0b4c14e8190818d098019c826103cc04a6075028c87540ba00ea007b00a6061c13a837a052002880b7035b87230e4515fa05a004e07441560318058004c40570213866d0aa40cd80a201680a041c5830083a10364090c1ce84f00d8c167413603050ccf1b1633b05080130036c24306390d8b185e15a827f08b8150022e0334047407901e885ff0e80137c0d781b005e415e8308038803600c0033006c00a980f0003c005509921b3032405f406ba06ba28746bf08740aec031803408441a683a98543043009a41e084b80d7b14340d5431f0a0a150035d859800c000ae285c7470e8d183a108010e092c19101b801fc030806c02b807740db0166813b014b060a12dc35d850a016c06e028f05ca0b94107002801380bdf1bbe3778613057007d41ef05cd09b00a860b8c1aa09ec1de03e005080342072c103038809100c000be025c0afc189c3360579020c030c2bd86b80d6f197e10501020aad1b6a26c0302021807102b087230ef914fe0af812403b00e08356857b035009202e606e40e63149e03d00bc0ad11ab22070362055406aa250464c08780e8015a81a708701b783b404c2016802d017d04b00d6715160f883470b60181032a046400a0013e1c745730dc117f213602080abc1b9423b8255028e051c271075d0b2c0c6e07fc10005f81294351860404ec09b02c286310cd814dc00180240968182035085f903e0069c2d786b0079008420d3c1a8071617883a7053e03dc09f81aa04e00eb113da0d302ac0bf71a76298838a00a6014c19f84f80d5b1a86174016e09e41a7026a02fc00f403b02b487770eed147a0c6021c0764127c34d054502b4081824285310a500e8803c0055096a1b5835a0614064c069625d46630630075010481b509ff1cfe32b84f50522075016684440d2b13bc010c1280be91c3234c847d00a804442d606af0d5d17aa117019e063c11a825602f4034806d6232c7000f2f13b00d1c21b05280fc02aa838303400b88316868f0d1d167e03d803009ec1a0836f85e7035c035c26e865c092c0d9810b02580966194433c042c028004e20d443660b4a0fa00d102a10bcb1c0e381854d0168020027286c90b28131017381e309b418f024703a403a8046e1ff464b0dd8128004c009c05e41240297038d02ce0de837b068a0d13138c0094020075c147432785a803e803ea20f46600a5c0ccc0f301a109601c202e983f1042c068017604cc0d1416b0150029a0a8817a42cd044100c0029a26f46810b3413c814c825d0b371b3626d031c035007101e285c50d70133810081e904ec1128357049402bc09602ec867b099c0cbc02d80200a3c190833c866d06600678229861509540ba200940780a7d1c7a38f053203ea093c1cb04820ced159211482b507b0129033d84cb0108014423306850ad01108148819909ad1ae21d401c8033c067226ac7530d98142812b819d05cc12e82f404140150078024c05040cef135002841040b0d19f231b060005a007401a8047a08d00b300cd019c09a71dee3a3849e00ae015c17184840a200dbe09dc28c0c411a5234a05e002a0028827c86330cd5172a0cb009c0918189c1e0826602e408d0288065c0e3713380cc419903860eb035b04ce02a809282e187110d7412f8048004c069c139024503e8051e0660265866607b00bb8124820d0a7d1c3233c0438015c02b2143445c0d3d153a0c482850c08192832f04ce010c01cc1c605310d1f187e1360115098f1b5a23a0266032e06e4274870509b40a700cb820d05200ed8303051c04900a302dd06ba0d731426024008c080c167430c058505340a68273857d08e80b6c0cb01e1074e171c39684c3028206c81a584fc0dc7130809742240b6d196222502b40070002827786570c1817e8159016e0998188823503d4035402ac25f86f60deb13960c0020a0654103c2ba03e1021007e81e704700b801194044805008d01ab8369058804b006f028e065806b007980dc819007ba196039b056e048c071013303cc0bc411c406781f40c07193632684eb00c8038426a86100c3c14a00f700fc06bc13d423582dc0334064a25bc75f0d4411ac0d0818806541198273039c03b40a202d606540aec13980ae004f096b191e2f9055502a001f8234862b08c009f0064018c0aef1bae37584eb0390064409482bc0c8b13f60ed02e20c091ae2340847d00a004882c2864b09e411a014f819107ec16181f002fb033603c025806e00d0c115a05440a904b210e032a04ec036c0af82f5863b0cf912ba01f0040064412c024f0400047c053423b869c09dc0b260c7418f08381a602e883e104320636166445c0c10149411d0281095215482e20429017401c025805f80c77167614002b20b9d197a20c0264031c07b01a1051c0dc113ae07580b005a4133035484a8031209e026e057c09c00f0005a004608ec189432a864c05ac04c2228c62707d008d406180e609d31b46344045c031809001be049c0a200cf20c5c2ab07ec118c31784a4009401b81f685cb0d491792166818d08d418e81c201b3028e06d424706510da3152e0de01500600113431584c0006003f827f059e0c59127e02681440b2b196e32d85f505be06241a104d007f00a680b501880864199832283c502a40546161c44e08a00b180c402840b2f1a8e35185470120002025f062a0c5317160e800a60784152c1bf825803cc08b82a186c30d85138a0cc01c404480ce431104f903d009d02b606780c4810b202fc05f092f187e22083b8041004c825f863908c40f4812c0148092f1aee33c0453013e04c81a904940b240ef60a7c2cc0bc017b030e049800a401d015f04700cd515fa1368183069c151825b02be030c06cc1ab857c0b160ce60c2c186057a110c2ed050104620bd430086510b340f680380060093f186630c857b03bc07982c1061608840c600b7011205a813d8318848d0404061215b44bc0d2512be09481f40af3184620782d700c8006022c85e50c2f188e16c01a00950188824902ba0148028e22c468b0c600ff80c1023404800c4830684c702cc084821284d10bac1106025c0ba09ed1b42368059005120606243c60b062806440788140094819e02ac03de045406a013003c00bac12f0088818f0a64172c30384ea016003c8256858b09dc11a814081c506f8139821c028b01f203e424187260e4b12be0d6818105681174270033902400960273852f0c05149e06a80300830170031485690314043421b854c07800a200c601fe0a08199834d04800190031e0d2c36c0c89128e0d2028d0b1719ce2f4049201d4012c21385a808180dc8132017e08f917ee1bf82bc047405fa23dc6b70d081290042006c05dc11d0321847b02fa0bac2d805c40b98112a014c00c04980e582fc0562045c061825c8669093c0b940d382280a5f1a5e2a7833002fa071014e03d80b7013680c901d40810127c2f984780108021623ac5f30b14153812e01c40a3b18ae225029402f805f019685610bac0f180cf01aa05b412a02df0414039c09802ab86510a140d6803c004c08e7184e2cb8597063005dc1d0051d075808be04fc0a008e11a2232a044c022008281a703c00b34117c0dc8260082013602e4041a004400e024486150c30145812e817a08db179e17a81ec030005181a505280d01143e10e017d0554108428b03cf01a406182a906360c0c10ee01cc1440ae918b23160554042c04b2192c4a10714083c0bc01790734182836c84990270042012303ce09580df80c902800ab4163c2d905010228012623345df0bbd163207c002c08cf183622502a302ee086428386720ce313360ef81d303f00c4c27d838802a409a82a8061c09cc0bfc024804a076814ac24c04030440053a21bc60908fc0cf810b017508c31aca35904ae01b0022e0f9c3720bbd118209a029409f01438281038d008a03181cf84950bab150e101011e07f01780243030c02ac04b8251866b0a540d080ca8171053c10482e88571042008702be05e80b7010b204dc060092d173e281047104aa096c27f058a08200a700b98175053c1368331846f0378065011403f00bdc1016088c1fa08e813fc21182b800a0012222bc6270b4014d016a81e1098b1726206029a01080210213863d0b7c0f7808e0188064410d82c883dd02e409401f604800b8d149208a004808af18c6318853304a006541f8855004b0045009c00fa083818a833004fc043205be11f43fc0b94103404d81ec0b43170a2e104680002021c20584fc0bbf14b6120016304e20f842008292022405e025a86a50d49113a0b781cd05400fc025f831201b606e026285590b7b14e609a007a08fd16fe28984cc038c02f01fa854308040a4c0b6821009741868274033a0304058c0e3830c0b8711280b6c24b0a4d19da32284190020005020f85a3095a0f84108013c070c13b41ff8330038405e824f064e0bac0ff006000fc05040e1c2d9844802dc0b1027905070b63111601a8034061812782eb8571052e06bc244064809240bd00cd016408e5191a25202a202d805ae144c3f608640db00ba01b00a4716b62a483de00d201a422085ee0b401470149820909bd16ae1fb82cc0352069c14704600c9d10fe07a80f604741098315846d03300a702b805ac07e00a98033009c084014c42d385aa049c038621e45a907e40a18043008a0600146032b84a3038607e019284180b93116e0c4824307bc12d829283750090011a1db458c0ba0136010b817f08fb179e14300d80264057823206300bf4127810181af04500d242b8846801e005a8287859f0b3d11ce02981040a47167a2ad84cc03080354195046907dc0a9806c00b8080c19683440438022c05a016d03ee08d00f080fa021c0a3b16662cc84cf01bc01081c504f4097a10ac0b700d8084c15601c10250034c080026586810c3c0f380b20174033c0bd02ca843002ca08f01d804c80aec0e1e022c046085d164e23003d9047c071022a858b07880c7012a8165075816f030783ff0018003014003ec0b2f10b007242400b0d163e2c784960160022016603f60a44123011c81cd0927181e1c801b302c40588214862209e00bde083c10803e00e882ed04f0045409c8283855b0aa40fbc02d805a06c814082e2852d04d007ec237854407d40a9809c017406b413982b803800208040e13dc4480ae00e9006e01c009ac15602280342012801e420e85440a9415d8177019208a916d220602a80088005a210c61b0ab00d7c0b001fd05580dc02a983f302b809c01c204100b7f110e0340045083f17b22c5849503f00486156c444063006080af01bc08f7182e30584c903e0069c16a84080b631074049c16809e1169229883ad00b000f023d854309ac1198126815f05dc11341d682b2038405781e786090c241248109815a042e0dd41cc823c02bc08c027585790af112be037802007e4163027d042c025401dc21b8576077409f00be825b08a81540308041802bc05f80d003140b5510ea0c002a0096c14d02d303e40088011020a058808b80ef80be00a7072a14b0204030c03d205c41e1858b0b6410a4079809404e40f34265836f02b60b302c1056e095c0e1002d0028050010202b204ec046c049a207c60308c409bc0808102081f17d62658315021c03780e7032c09520f840f78233095814b82b4045a0030018026885670acd13721128201096f15961e302ac022c03e813f04560b100e3608ec11e04d010982e4047c0392089c26c85a308f40b8400c801808131626265849b055005601d4851106900782045408b078e17682f603da02b008d016b03540ac111620ba01f8060c0e202ae843700c8019421b85be0b7b134e0db017c085013b015c016402b4055a201c5e70bcd125e0af812604e00df829883c9003c03b0268057c0a5c105005100d807ec12dc29304b1046a055216d4431063c08200ca815507ff193e2ef83c703180554132840c08ee0b420a3c216099915e221e036001b001681b084990aa9141a0cc009007fb15461ae025c034e090c27605f80b780f020a9c15402ea0b3428503b3007c043823f05680b690fea01f0040070013e822883ff04f8069020e852507740bf40f701910800167828c834500fc02d811203380a95107e0bd02a909e014e02ca83f70084010812f03e40af713060db00eb0644135c20a02600238046e1fa45cd082808f00a881d505c40f702b884b70378071025f05460a8b110e02d007e07dc14502a204c40444078822405080600083408880b405a012a02e483f102a005d0140040c09cc0d800bc826f0a1d15ba2268315010800f61f745850ab01470154815106a412901d7025b011a023415184800b930fb4076c19205fc0f8829403a402a409a81c203ba09c00e3c01c8084081015b827f0418033e0438211853c058005ba0a6c14e07d3170a2e10502042003de12bc3d80a6c0ed8043014e088413b02508330004e01a423b85460a2c12f8129814d057e11201ef8258029a066c1ec85bf0bdc0ee40a6014d03280b841cc824c02980850208049c09e010b00600090088514be261044102ac02f01f30558075008a0078016808f716ee2dd83e2029405cc0ca02b808dc0eac0ea0213086014442c48400006800521efc52b06cc0ca812c014a07bf14a61cc02de031804e820305c60bb7100601b001304a20e6c27683e4030c0a0823184710a4d0fee00180600678102c29304ab04300694202855c0804093e0a3c1480680143822282d1024c03320f5433c0a55119e0d081dc094315662ac8437001400b41ff8530097010980ed01a408cd157216b01520290051e15e448b0ab40e3009d013c049c11082e584270330084023484ed072c092601fc06c05940f9428d8508040803421ae44a40724092c04480ec07f815d02d6840f0304089019203900a370f4806041d207940ffc28b83d2008000fe19bc4ec0ab012e0106010807441360155016501f204641d285740a140ea00c7010204900e3828a03d000f005d02658557097c0dc803c00cc084c1368265844b041005101080354070c0ad00da8173072015f02b8035602860674150038a07f00ad006d01a40927143a287045700b800c41e4855209f011280a500c007d413741c3829c02c0067422e05970ad40ee80b08143017407f01e8028e0282080c22c854d0af70f1801b4037078b15ba22c8375039c0518200850707080c481080144062c135827803580164021c0f483300a130f0c076c2580a59140e26603ed00d8002a15243e60a05120a0c400e607bf15961ca02300230041c1f7858008d80c180cc017a04ec0dec27f844e039c0918262850707940a0802f005c07281348264844b035005c41908424079409780af813f055412182cc03c0028404fa0d4436c0afd0eee09d01fd08fb148e20882dd00e4025c1cf849008dc1158137813e06e213481c20224004c01201ed85790a200e700c481f505e40e1425503bb02cc07281b283e509eb0edc007400e076d154225083ed03a004481d884c904ec04dc09e0191081316c62d8843f038404e00f6033009ef0fbe045010e06480e8827803b4006c02f821d84ef098411100e7017a054c0eb81a001fc02d005c41f385b20b630ec4061c0c4046c0dc41a78224029207ec238851f0a3d11fe086807c070c120c27504bd032402101d704ec05c0068a088c19b078813d02b303ae01a803c80af02d00a790eb207c01c4089814582a083ac007202d01bc843906f00be80fa81390755139e1878264033005dc1c384cc0abd0f5e03a804804640da8259837b018407b826a05100a1f0f76039003d05360fd828104ce04b404ce1d3453d06300690094010806c814701da01fb01da03b4117836808d8102010501f208c1146228c03a800b0016e1ae44ae09e9118a0c80180074c11681c8022e026a051015304590a5c0db2081419805840f1029c03a2026c07c01a503c607980ad40018004065c111024f049804c804d41cf84da06cc0a0806c00c007b916322a4835d026a0768168836008500bcc09a020106ae0f0c2220321000e00701ce055809e40fc00f6013306e2129414281a4028c03ce16bc4920a4410c80fe813504240d1025103a800d804e024f04ce093c0e4003100c207c8124822e0400032c042016c83c306b4089c06b80d8072f16262c483ef02a803f00d5030007c80a3a098c1eb083012441d082f8018001b01e485010a01113209c0084065012701cc0221026206d420b8546096c0c0e096415901a407f025e836902640888241852b0a550f6a0420098078412581d9034203de053c1d804e006e40a9805a00310676139027f0356010001fe0eac306097d0f8e0c1827c092c11e022c836700e000cc14403bd08340e700f28161061811881d40224025c04aa1ae453007d0092409880fe04400e3827c8421038807f01d8841509770e28038c0710713138a22a03b4033c06f022f84bf06a808780968135051810b029783d301f802c40e4835809a80dc809101d008c112d21d882e9008000961c2c4b30965129a1200164079312c615e0190010203241b484c509a80d380a481af053c0e0827503be021006081570326095d0e0a01d003c05bc11e0274840303c005301d104f2054005a00b10180075813e827c83d5035404aa10c4346072c09a400280bc086b12a621e0312005402d01da84590957128e127812a04fa0ea01a1025802d404a61a1c54009760b7806d80c004340d881e3827c0252084023104da09b30fee045005406b010dc2518434026001da16ac3ff067c085409401ad06e4124828e837901d406480e40258095f0e560a081df07e413682748347005c00ba1a0c46c07440ca80c600dc062c10f0161027c040e04981a584f00a330dd403dc0a804740ce41fe03450334090824784cb09240cec01a803604ec0f5824083d302f003181b904ec065006ba092c14f05f011d01d8020c01fc051012b0336092d0fbe0d2021508bf133e247833000ae015c172840c08d810b00c9012c07dd124e197820c024c049210143c00a550f620c7812503780cd8273836d019805f01f484650558069002e007406ec1180248047e046c048e1b544cd06dc094805400b40777140e260032701ae055410082ac09230da4061c174063c0e442458370004801b81ac848309c5113a0e60134076b125a136813e0168030a1ba450c0a170fb20d3814a03780b70222035401a404b020b848909110e3e03180cc0794122820b83730398047413503ad05e006b609041210640146825802b80244048210143240654082408f81d005e00d802408439022000e0190844108ff103608a00ba076511fe1928206016c05d01f984db0a090d7a04000820278096c2298333023e083021ac4c589600e1002a000406b912721d2832103b4054016203b40550080c0b280ea06b713b62768395015801c8101037c09a70dde09d822b0819108623d835a007001880fd02ee06cc0be00e60124065812581a70208029005b41d384fe08100a9809900ee04000d1824e03dc021c04d0200847308e50d56042808406ab11ca20a03f30430065c1b3841005b006d208d4162053a0f9422282f102ac04e810e036a097d0e0e0a601ed073c10801d8825e006601441b7846e08db11860fc00e80568103018201bc004000421a7c4df09bd0d3e08b01d105640c481f202ca01d40650182838108940d68004000807051332266042a03ea04ec1970426049c060c0b4011d063c12902370360027002f40d082bc07940abe037c11a074c1054231834c007003e020584b3090c0f180e08135048e0da41990208023e042c10e03e40a1f0d2008bc14703900ac81b3024e0230081821a849508700d8c0558034068f117622e83f7016800e01a204380558060e06dc156077d133226603b803120456098424808500d50088017807db12c620b82a9005c012c1af845c06d80cb00b2008b062e119017c024c036c04561a044d109a10d0203a00b403740a4022a8340022808dc21c042c07600a6601ac08604440bd021003ac0384045219ec4a706b4084c06180a205c41278205824f01fa03f40ec030408640f300ec81bb07c5113e1e682ba008c011a16ac41807c80d200dc81950777113a1818234024c03840f7839809c30ce4088c14a044c0d4822082e5018c05901a283bb06cc09a802a003605f010282248445039005701ec044c05fc0860051009c06bd12ea25d0336015404a40fd828e088d0da20a2c1c585f80d6820e835b006800201ab04b6096b0f6e0c500e20665110e0cf80900222043e17ac47708640c9c0c3014d044c0cac2220331014004581ea0460086c0d2002d009006200ea421f83d6031003860fe430f05f407a005b01140650124025382e20216042c0f382f806a8090e053c17c07b010bc2178390018001a0197840b0875104a0a9006c05580f7018b01e6021c060c1cf84a4072c08e807200c7021e0930233032a021a06bc1e584ad08dc0c18028003c05c80fac16982ac03e8043414903a105e409600be8109064d12a2254037c018c02f011702f207a40b0c06581e00818109021002f400a8015011e8351081c0e700d6810c0647125a1a8023002bc05c01c3849d075a08cc05e00be03c40bb01c002ea030006b0160033008040bc6028405005901020216038c033a05c41c9845f063c081c099014903dc0ca824c831f021404ac0ff834c081c0a8208441f60815109e1a102390008000e18e442f07c80fd80e400a8063f109614901b0012001a418d8496092b0e36092012604140a80212031c01b005e816c8355074c0ad4028806c06c311be20703580350042018c045004b00482083c10805361038245038e025802d609ac26c08990ce203f0102072810782228316006603c01d483f5083b0ece0d2013803fc0b4c1398170014c032819d84bf097d0cbe091010703b00b781700258030007501c683c508370e0e052003305d20fc01c3832101500090196841705b00748058012006ff12de25b8310020a05100ae0234084b0cbe09281a306380f40230035c00f80128145037405a409a40d0015506bb104a16c824602ec041017c448488700ab200f401f031a0a441e302fd021c07382028411072c0b64039802c04460d2c21983a7033e040818484620560065808100c4061112121d28231021404900cd02b408850dde0888150076b10262048307009c0084152038507c80dc80ce81c707040efc16881d001fc05181378393087c0b4806800d4027009fc227030400da04201b283cd06500896016c05a065d10c220403fc0444040216ac3f105d007f804e006c060311c61ae0214024e05b811d82cc07ff0c760730164057c0d801cb02a000f000c617f444d08990e620ca80fd04e40dc010e011d015602ac17e847a087c0db00d4814904280b241fd830000d004e01d003cc07840b7c007804806200e801fe839d02c403000d502ac050007180a200fd05f3128a25102fa01fc04b80fc02ec057c066807e81b5075f0fd61e68351016800cc17b8436077c0c60069006006390fd216201c801a404f8132035c08680c3009c00fc022808401f88329026007281bd83f1086f0bd0011c02305e7104a19c82b50258024617943ef04d4076c0b4014d0624109822b833b014001f40f282bc07340a7607b41ef06e40e681c282750080014011b831507d90e1a0c880fb05df11d61a401f201bc02b814903f006e8085a07cc0fa029609481bf02e802d406401ad03be07cd0c22024000806400eb81f283c703a805b819983bd0574077005d009a04280dc820e82c100f002880f5030408100c2409f019106b40eec15a81bc006001b019203f006cc0d980ff00f7052a0e34138817a00d0019e138c3f008c90b9a07b816d04640b501d1028b01ec062c11982d308330b94013c02805c910aa1f98351033404f018103e003d0031407480ea053c0fe01f582fd020802600dd02bc07c70c76051010406480df41eb832e00f0025819283b107540de00b400c404040b7011f0145019203e0187046e08db0b7c079c13203bc0b18198820d017405301b883d507a90d1e026801c03a80b201e8837101c401b817e03d8056406da079c1b30735113a2270316025c044009301fe079d0bfe058812606e710561d10267005e00bc144037b05640a400ca00ea05fd0f2e151824803120434179842f06e20868032806603680b681fe82d7014406301c803c407e70b5800f401f040a0bdc1e3837a032c04b010b03240558059007880f505af109e1ab820401e004d00c88240078b0d1209b817807090f1e1cf82d000a801e6146c3af07740ca80c0015c06300eac15781f601ec032c10e0351075c097a05a40b5035e0b981c0824b01c6062c1bb83bf05e009780460030059f0fde1fb83bb03b8046417b83be04b80618021002804900e601e20278017c048810802a007380a9407701d9051c0a481dc82cb005400a814903dc08270d66091009304b20d200f90138024403b6164442907f80d200ca80f102c009c01ef82c800c603c81ab03ba063a08aa016c0a806810ece165827403020464113831b058c069405f80c0053c10782228301025003b009c022c05d80888063012c06a50f3a1e7032e0090008018283b107610d5207a006405870eb614901d8013404381b3041208230b0407540eb01b807201c082d5025405e016f038407380a20027006605eb0ea6132020802f003dc14f83a0056408280a781130564101820a829900b8016e0abc2420670093807481c5062c0c941b78285005a00b40ca8280074b0df60c1810505a00f3017101a401d403a215cc40b068407c4029808c03ac0a181d0831f029a05cc1a203b006c40b14009800c05e50e8e1bf03210270043818d839f043404c807300e803080b401e782af01fe03b00dc82ec07800a80089817306140e3817a01e800400072119c31b07350e4a0c600ae05670e6a0fa810e00c00284179840408070b3e081014a04040a0c1b482c4019c051815182eb07610ac2016003c057f0f661ec836b02900234137035503c0045007f80e504340d801ba8291023403c00e9028007250ab602380d406730efe1df82bf006c030016e033c074f0cd60b680e402de094c13e819a01c6038a140440b081c0a1005300f803d40a0013b01b401ac04f819b038e06440a80027001405510e2e1c5835001e80132153c38d04f808880b68149061b0f961e002aa01fa035406f01c4054006ea04b4120065d0f421e802a60010001e15243b905ec09a80b4011405af0e9e12a01b4028803f0120836107bb0a8c02ec08a02c408d01d002a401c207741a6033007050a86015802c03c00bd01da83290224022812a8375053405ea06dc10b05480ec015801bc024c037e0a8c234069c0b340a0016d05d80d78190825b0048017413b835806fb0c9e0b4814105fd0e8e14b8194013002520e9430e071809f0084011002b009181dd82bf020406601a103720588076a011405f05ab0dde192833003840366117c30e04d80638002000404f00eb01e98298016204440f682a4075b0b56069012204cc0ad41b98298005800aa138c38d057c08f80a700b404880c800e600f001b6040815d83e807cf0cbe0bb80dc030e09901b8029400b8043816582f506600950005006005640c901b6831702c0046410902b504d4069005d00d805480f401e0026c011802580d1028c059a072806d016105140b881b6833d01b000a8147036c06d70c4606c0055051b0e3a0fc00f801b404e0156838b06f008f005800b401e007c8195022501aa056018703ae07080a20028002a03f20bac1608279030403e8155836304bc07b009f011c05340e181dc82890000000009c021006780992042415c06bd0d7e1970257001c010810082a506bd0d020c8811d05970e8e150018301ae03d011e0354051c056606940d3030409641ad82f8022004881608357073d0a7e00d803604b00cb819a02e002ae04c813402e50400054006a00ab03920c181c0824501ac04480d2028006e40a38084015405ff0d561230171004e009c13f835a06240c180ae008e04fd0dc213801cc0152016e13ec3bb077509f606a01590404094c16e023101fc055012282a106af09f0012404803900b581d602fe02ac034e13d43570354039c05b80a0040c0d181c802ac025e03ec0d202500654095602bc11806710d32174021c0060027c15f031b06950bea06e005a03720a6412d01b001e802f813243ba87970ac606f00a30266081414901f5016803f8166832105a4096c03d802404ef0d4a1a902f301ac022813a034c04700538078012c059d0e621cc027401a4034202f413206890a2a074814d05db0e461a5822b0030014c155836004bc07b00a680f305250d0212301d401bc026011d0348066408c403a805202e4090019e82ab0218066019b034e069b0a7e02d005403cc0a24157826c02280288142837b050405cc044808a04d70ea617701b0012c0258099020406770b0e08d017a05600b1419b826a00800102134433906710c420a6012c051c0b5011d016d019803b00c2828c071b099c03ec07e02e00a481a00220019c05201708333050407bc02e802404cb0d3e16502a002bc02e412e032503e0043202a405504820d801c1029e020404800e3026806300878065814d03c008ac1970287003800240f8030106e30b6e0a200ca04640bf40d380fc01d4052816f837b06a80a4409100cb02d808d817782250030025813e02cc060408d200ec03c050c0be018182dd02dc03880e382a304bc05a806280c904bf0ebe19f821701e803b40c4823404380536064414305640ca81a602bc010800f813a832305b00ae007e0054030c094810b014a01900476156c37006df096003c40b40228070019f025801900500167836906d1095a013002005370c761388223026602e810582d4045407d009900a003ec0c48196821500ac014a0b2422c055807940520177064b0cf618d8253009000980cf028806770b860aa80c6045a0cb81080110010001fe0f142fb057c071407200d502e408a418b02cb021c04f817d031605cc09180060032049d0c4e18982cc0188027014002f203d4048c06200f503a80ae018c023e01fa03cc0c8025c068f0930061c14305440bd0105013a004c00960dbc2a206690c220c000c4044c0c40125015f00a2014410e034506e309240614119025c06e01940250018c04d00e50218055c07ac0128064050b0d26193829b027003a0136030c02e8037804e006d048b0d7a1af029e023403800bd0226061d09ee0198080058f0c16182826b009001d413882e00534093009a80f3039c09781020164016c0252120c39306cc085404c00990210072012d819b013004301248295057009540408025047f0c8a17e82a101a0026414702ff0430056005f811d05370d6e1800204012c01d4067819005fb095e06c013204e00bd017e826100f000720fa42b604b0082809880bf04770be60dc014e01b0021011d0354066008b802a006602fc091017d020c013005a018482f705ed08e20100028026c07b015a826b01f802240ee82d0048c054e05e40f504700c2814e8195017a03540b4023406350aea07c00e805530bca17902350078009012602f8053c09f80ad811d05310bbe0e4810e0118022e0c8429705a007e007480bd023008281928232017404ac148c3118500063e010400604ad0bbe17782e002d402ea0d7426a040c052c023807e04400bc0188020a017405100cc01d405e7092e06b812b036c07fc173822e00200050118030006410a8209680bd045f0c4e0d8010001e002e4115833606000918063007602980814109815c009c02f013a82c7055807ac00d807004fb0c1e18382d102be030a0ca42510424052a05bc0b803820bb01a90256015001e60a4c20203e4054c066014905340af016e827700e8013410d02ad05c30a4e033000804000b5010e014c0172041410e02d005f408ac07500b70198060616c42230120049813a02e0057c075001b001f04430b5e11881ec024c02d611042f7039c051c08200d504040ba819382200066012808201a4056408a0070816b05a90b5216a0220000800d80da8249058809a806c006c043b0c1e1150162012001b80f802ec04f8069006b80e302e407dc14902550252047c12e82a5055c07e801d0038038c09e410581cc0250040413382ce03ec058806300c6033c0a981a00220017402ca0a04238061d085e059012104440a000f90126000c001810b02cc05970b0e0af80e704100a240fa817400d800de10a43110621085203100c602d006d8162821400ea03e00fe82310540087002a002204250be217c0284023c036010082870268027004c0096044f0c36186825f01fc02c007e01cc057807b202140ae04f50b6a16d023e00a001dc101027705b109e2078008802f008980e7011f015c038011f832a04e0054e05740af027407a8112817900dc035012a829b053409a8048001203d40ad0158028801d4012010502c403dc04d203940c004680b7014e81a9015a02b204bc146050807580400108051f0c061808208004200e410f82b60440077808c00d202d007bc0f1818c0204033010102e006050816023808002dc08081688205010804b015602b8056f0810007c00f024e075012f021c022c03100f482ad042005f807a00ac04070bce12f819b018c026409981f004bc07b007a811b04e10aae13581c000a000d010d82d305a5099a07600d4045c0a2c0d080f60154035009c020c05f707f8052c0a6025a082816d01fe010404581200258041a060001f80240380099813e827f021001740fd82be03e404be022c04603f50b9a173023c017c03780c801d804a406fc05e811003a00840121819b004000800ea02ac054c0978084009c04350b0a0b4009e0148028e0fb42e505c90922060007001b8060c14f021b00d402a81108265053b07d400dc0a805010ad215a025801cc020a0b1c213033803b4035006b03480af818681f3014a029409501d40418064806a810b044c0a48150021c00c8005e0e3c26e041a072c055805703ff0a560c300e1014a03b40fc82b00594072e05240c501a4055c13a020d01c2042c0fc826b058d07b600f804c04330a5610381c301a0026c0fa027103a405b8057006703d70b4a16901ec001400780a501c80521080205c813d05070a36146821b008000b409481b0051b09c609580a303d10b0a0d700dc0154028a0e3c2bf04a4056c05080a201d406b813701f201d404101240288042c063000f0035031608b4143824a020a039c11582a9039c04c806480cd02f608dc15601c50142028409081fc057b078c01cc09c0410091c0d98114004000d00fb828505090a5a0aa80d104230a060e0012f009601700e8829104cc069005e80e7024005f414181e0014004000da821b050806f8001000403bf0afe15f823f01ac023c0cf022902a002ae03dc07c03740a6813801ec01da02fc0a501bc04f5076e02080b4044c094c13d02050010008c10f827c048007f807e009d02a207bc0dc8150013801f80dc82a305b1076204e80a5023c07380df81270176048c12f027604eb086e031001e03700a0014f023c014c01020ad41f8036c046404c00e1035a08fc14081a701380270054015c04a4067a03c410c04cd0a7a13e01b2003400660e9426f0334057005e006003a709ea0dd816a018c01bc0e102a30563086e042003a022c06c412601c1015404c8133826d042c0660000001e0252070c134823501f802820ec42ac03e4045204cc0c303ed0aaa0f00104013402d80720162048007a406d810403dc087013281cc004e00140fb827604eb089e07a80dd03b409300e4011400a8014a0a2c21f0545077e044807401b0069012601ae018c03e0104025003d8051200f401f038f097e1050219027c02d80f28261035404a402b8040038f0abe13d819200ae02880a1019004bb0714035c0c80294062412f81c8004001080f4828b04bc081008100c803eb096609c00c4017002580bd024c04ec079804e00780254068c12b81c2004c02000fd0258048006cc023805c03ff095a12b021b01e0025409a81cc02600266049c0b403bd0af214e81a100e801ca06b418603d8058805c80f10433094612881ff00b4006008a01b0047407f003b0019037709420cf010a01280410115828d0519074205280c901b0052813281ba00b202c8109027604eb0736014001402e408140e601b101a001620dbc24b02c804440690093036f0a56115014c007800f0083019c045006c0057011a047d099a11001980088006e09b41cb04910832074809502cc08800c500f4015602100d2427783fe050403f00960258064810c81d1015002d8104825304a506c6024804803630906120820901d003f010e0240032404b005c809001e2071014101b0011e023a060c1800438057803700cc03b408340e10132003600e00e5026a04980858088808b030408440c58100007c01400b8822f0474059c03280a80284063811c81ab011a042c0d681c10477073601f00380350090411701e1017c01560c54219024c02600280058035f09be137820501d4023407e819004080630021009603e408440f20159003c01680f18233046507ea070808d01c806600d8010a00e801c00d70288050f06ee051008b016a05700e8812b011803900e30202046d077e02b805403b708b60f501b4011000cc0c2021102a8031e029c0a403e109a213401c00154022a03e41080455071e05280d403eb094e118817d003c00780cf023402dc04b006e808a033b08fa0cc0138019202ac0df827104e106e202a003c01f40610105017d011204400c0018403ec06000150016023606900f781c001c402c00cf0238036403c40440089033309660f1814100ea01b8085818c03dc064806180db03d5088211001c6000000ba0cb421f043d080206a80b1035007a809b00af00ca019409001dd046805de02bc05801e406d011d017c011203e4103821b034c047c008803c02e4073c10d021d01e001980c9021c02f403c200f404802ac07a81270192010c030009501780431064202800a002d806f01038187006800540b70225048b081607d8085031d085e079806c010c02600d0824b03b0055405e808401d405e40f7018300b402180ee0228044f063000c4054038d089a10201bc015c016e066c15202e0041404e008502c808e0121816e0106030807b013c0338045e040c0d2037807bc10581c00030007e0a441d403e406d8042005c032407b80b68113015202e80df824c04970618040c09f015004380df813d00b802a80e9823103e40518004000c02cc08000d8816b01b002040ab01dd02dc05280718081027407c011c0184007200de07341680405065e03480e40423083a0ee815000200090092819103c406c004800660345089a0c600e6010001fe0bf423d032403e40520081015804a80f0819b016803300e701fe036c04d6016402c0298077810701d801b402fc0de021b030403d8048007e021c07000f8013e00fc0260063014e043705e802d40a8038d07de0c50135007800e00bb81d103ed07d206a006002c0075c0af80e1001e00240c78226044b05dc037c0a8023005740eb8190016403a80b7018003a8055400b8018029407b00e8817b018e01ec09c01bc01e001b203dc07c02e708ca11901ae012c016e06ec178041905ca016007e02fc06f81018172002e01340d381f2036c061006480a10258060409380bc010c01da0a04208046d063a034004a01b8055c0c0010500f403100cc01cc03d7073602d001802dc072c0e1019500fc00c60b641e6022a02bc04600c5033807f010b816c008a0114040811003f305ac03c40cb03040750107016c0030005a092c19f02e20544066808702f707e60b4010e013e02300b801f5041f05a00184031017e04dc0c0810a007c02d00d981b50388053000b0018020005e80f081db01d801dc0b2820a02f4035603ac09002fd08520b400bc00a0013206a414e03b9068205980c1030007180f98163003c00000c001dc0364060004f008c02a806580a300d000ec023806a01640411058203a009401e405b00ed015c012002f00cc81d903000438005001e02bd074e0e981cc01c201ce0aec1d3022002f401f801e02bb081610281790120029c081814c02fa047c04680b7027c05ac0e7815c001c00900ab81e703a805d0048004c02b70736077007b00e401c808c01c103c805b80528093018004800ec0160006c02300da81cb036004f4008804202a006480e4819d01140134061813802940332038c07202ab086a10d017e012c020006d013a02c803c803880c5034f071a09d80fc009000a40b381c6038b065e036002802a507720aa00e400d002000b401d403dd059e034805400a803100e08151007802000ca01e003bf059e016003802e507020af8135012c01b00b581bf026803d403c0049029f07ae0e0013c008c00fc0528108038305ac04640e3038106ee0dd815000280042075c1770330055005a806f0297076209e80b000dc01b809181cd02b002ba036406d012e04140db817e014402c00a6817b033c05280000014026c06c00e4818b015803000cf01b60264030e022c04601d006180f201480084010206141540360047c02980a802f006400a50100006c00500a201b0035f06be06b806c021e05ec07a80ac00900096092c1c003b9050a03580a501ec05280d9812600d602b009281510308045e001c004020806400cc014c015401aa09fc1ad01bc01c4026807402cb07760ee8181015601f8069812c0357053e00f004e02fd06ae0c90125000800a80a1017e034d0672064006c019204bc09100b900b601d80ab01e6035403fe034408301ac04940a400e100ba026c0a3018c033c051c02080140273068a0c4815e00ac006007e81750264033003c0096029c06c80d2811300d0021804600de02e8046803e80ad02c406900de81360012002409a819e028804e006180670269067207a00d00154019a089c1a7038d04ce0088012017004780af80f9009002a00bb8189034704c8009403001ec05580d70172014a01dc0a181b9027c02d80328075018004f80b280d800ca01940588118032b056e04800b602d006400d401300048004008f8171032905aa03c006c028405d8074008400c0018006b4162836f05260310045016604f00da014e010c02800b3818f01f802600070010025706360c681930150014009d019e021c0266013c028025106d20ca811100d2027c05d00e002c8040403100a1022004d40c5013f005400bc08981740347059604a0055024b066a06e0068007400e609241b90371053e0378048016404400c281430080017009c016002ac03ce004c036026005a40a8012d014401d0070812f021c031803c0070026307260e4812100c00180056010c0246030e01e4080022604c00bf814e00600048097817f02c804f80300054029705fa08580ab00be02240a381aa03240468021002e009802ac0bd812000c402600aa8195032904de0168012020405d008400d0012e0174081016401b002a4048005e023306720b700ec004c0096053c120032104ae03600b102df05d60ba81330058004404680f002b804c804a805d01e405b008e00a400600128098819b0294031402e005d014c04180ba813f00c002280ae416c82ef045000bc000025505be0ab0145014c021008881470204029001f0040018805100af80de00b7016e03d80fc02f403e602d4093029105ee09600d10030002207c4154027c04f805a005a01b804fc08280a2004800d408f818c02d00408038809501b803ec0b3810e00b2024c07c8119028c03f00060018021f061e0c3814300ec00fc0858166017001e0037806f024906220c4013c0114016204340e20264035c011805c022c04d80a400fb002e00cc097817002df04f603900540192045c081009e00b0015e06a41630329041a02b0058013c03d006f0087007602300ab016202c304ae01b00100209056e0ad8148009c002a075c14301dc02a80348081021c05880c0811f00a400d802d00b402b7040802a408a023c055c09280b80020009808b815f022803b8046805501c8053808100c000f6015006a815402fb03fc010c02200d4030009a80e100ac02a80a9815f02bd03f60088032017803c009d811b0110015007e016801b001f8021003101f705ca09000aa00a6019405400ea029d0502040006c025705460a880fa0042008407c814e023c03f002d004e023d052e073809c00b4014a057c12f02ed041e0310071015c03f00b1810d00c8020007c811d020802ba007400f019a0480099012c013c01a80778129017c01b000d001e01ef05be0b780f4005e014c05a80e20258036e028408301bc043809600e00040002a078c15f02bd048a040805101b804b4046805400d0015e06bc140028403d8037804c011e03c80a900f0001c00f80828127028103ba007003c01dc044009e8127010e018c05e80f901bc0236027406901e005580b600f00070011003a00b401ec029c0118056023b04e609c810f006800400750144028704ce034001f01d304de06c808c008201b008a0159021c0278026805500b0027c08b80c9009a0200087c14b82ab03ee00f000a0194045c07800d90104013205cc10f01bc02ac028803001cb054609d80cf003000bc04d80d8026f0390025c09f0230044808b80cb000c001a04bc0e4025d044203a8049017c048006c008e00c80170079014a021002b802c804b010c038808880d500d201dc086812b025503be007801e01bf04da08880e800f001ac07f812c019c0202024404900da035809800e4009c00c6041c0e2024c03200248085022f0496072809c0006000c06d812602100408037003e01dd04920660084003c00c00768143025c036c02e806c014c034809480d9009001d004c00b401ec02ba002400501af04da09b010600ea011a05cc118015c01400238049018404a809f80f700d0011c02b80a001f4030001680530211046e08d80d8002000ec081011d020403c003e8047012c0370062007e003c0094067813a025802ea015402b00f2030c06f00b100c401c007d8117022d03e2018001801bf045607680d3008c006c067811a018c01ee016c04e0198045808e00b400840102023408c01fc02e4022007101a4041809680cd0018006c062010101b802e8036005a01c5043e052808400cc010e06541290251032a004000a00b0026808680df00ae021c087010e021b0376010000c011c034808600f000a000e006b81230158014401f003f01680448075808d006e012404400c40227038e024005401dd041e07700ad00200042042c0c8020d03b2034805d01bf042605d008800a8015404f00ed024b0346027004000e8032808c00c4004c014007681050144017c005800c0183040607580f300f600cc05600ec016402100150019017f047a07c809b0080017004500ae01fd02fa016005a0156033407d00ab0016002c05180f4021b038e03280530158035c03f8044008200f6051c0fb0225035e02d005900d0023407d00bb003000f807000fc01f702e8002c01801ad041a08300e200a0009e04140c3015401f40280045017f046e07e0099007800f003680ac012c0198025806301b903cc06fc0c90060002a05ac0fd01f9037a01d0012016b03c604c0065005a00fc05600e5020f02d001dc03c007a01e407780b4007001c80768105020902fe0078004016703ba058809a008c008404980d0014c021002a003a013003b008200c0004c009003b00ac01bc026c01d007101cb03a6063808d000c005004480b9019c02d002e803a012e03a805d0068007400e60564101019c022801e003000a4022007280c400a2017006280e101d302ac00d40060158034407180d400c2014405780cf013c019400f802c010803180708093007000e003200ac01b00288024005a015c030c05700770014005805080cf0185030a0388039014f03ae052005f0030006005280fa01f3029401b405100f80268060008c004c0110037008401b5028e0028006014703ae07580cd00c0011c05980d800d800da01ac047016503ba07700be0060004e02fc09601ad028200a0034017f035a06b00b30028008805580c1018802b8028803100e002940398040006c00d204140d801e502aa020803500bc0280058806f0066014805d80d8018c0288010000900fa02d405e80a8006c004e04d40cf00e400f801900540177038e071809a006600cc01c807201a3029e015003c014c032806e00a00024002a04bc0cb013c0250023001e010402d40468072009400c804b00dc017c01e2006401e00d4022c06380960064019805c00be019d0252004000c00b4022006280b3009e00f004100b50124014e00ec01e0125037205880690064010003300880185029e021004d013c02b805400800020006004800c0017f02c60288047012c02bc042806c008a00ba03240ab018001e8017803100ac02440570072003600e005500be0116016a004c00a0119032205a80a500b400f004c80bd0108014c008801200e002c8066808b005400fc02580680177025601c8053010c024005c008a0010001e04440c90191029201c8025011f02d602d002d0048009003b00b5015c0234025002d009801e405180780018009805080b3013001e000a0020013b02ca05900a1009000c6031409101040168015001f0107032a0650084005800ae018c06001140170015804d014702b604d00840030004404780ae015b026e016801300d4026403b8048002c00a804980bf017d01fe014802a00540168057808f0074011004c00b4014401b2003400700d602540308050007c009603e40a700e8017401e002d00ff02ee055807b003c006802a0074014b01ec013c04e0110022c051807c0000000602ac07e0143024a0180022010702be03f0048004e00cc03e40a88118015200a4015008e01c0050008e007c011003f008a013d020e001800800d0023804e808f008000e404380a200b000ae0134027009202040560078005200960204078012c017c0130041011b027603d8051000c001802d80850137026e027002500e3025e0348044001c00680360094012c018800a002400a401a00428060003000bc0328075012b01bc002c01400f9027604e808c00840092036c093009c00cc016802400b402380458069005c00700200064011f01b000640240105026a04d006c0004004803d808f010001d801e8025007a018002b80330046008c031009b014301a400f402d009801840318048005400e003e808d011901de006800200cf0226044807d0038001802b807d00c40120016803300ed025204a0066004400b0015004200e40140010003400d002080488064000a0014028807800d8016801a802100c5020e02d80480054009802b807f0108014c005800c006c015c041006100400110042008000dc013a00040010086018c03f8076004c003e02f408700c00108014802100bf0226036804f0056007801b805800fb01ae00f002400e101f2034804d0008001e02dc07b00d80180018c03180db01fa02a8032003c008a021c0690107016800ec01e003e012003a804d003a00bc035807700b800f8002000c00a401b003c807300700074024806800a400ce001c00400ad02020380048003c00a201f405200e9017e013003100a00160038805b0018001802a007800cc0150016801c008e019001b001a001c0036029407d00f9017e013801c0064013003680520012007802a805b00d70166006001200bd01ae03580600052008c01c004a009400bc00d001b009f01e6036004200180030017804d00a800da00ac02700bd019e033805e0028000e026406900b4013800c000c009f019601e00230030009002b806e00db014e0108019002c00cc033804c003400a0026805d00d101260008000007401480258043005000700260060007c00c8011802300a501aa03500480016002a014c04200bd011a0050020009c014402f00460006000c018004900a40130014001600890192024002c0034005a021c063008a009800b0017005000f802600420042008c025405680a000da002c0050083016202c0052004c008001e80490078009800880110058013002f8040001e005c016804000b300fc00a40210095014e020002d0000001801d004800a501420138015007b014401bc02900160018018004c00af00f0009401e005400cc021002f0028008001a803f00a100ea00100040077015602a80470038003c01c804e0048003e00940130058011802900400034004a0104034009500fa0078017008b012601f802d0004002c01f8048008f01060090007004a00dc016801c0022004201a405100a100ee00c0015004400c401b00240022007001f0046007400c00060004005000e4021803c001c0012018c045006000740080017005c01000248031001e003c006001c007f00c0007c01b0075010e01c80260008002801a803f006000a800c0010005f00f6015002400260028014403d808300b4001c004003400a401d8030001c006001c803b007500ae0008002003f00ba018002b00300044016803c00540062006400d005300fa018801d001c0036009c021005a009c00a0015004c00b001a80280006000c0138036006b00be00a8015005d00d20120018001c003200cc02b005c00740040009002c009401a002500180050014002c004800780030001004700be017802e002a002a011402f003800400010004004700c601880220016004400c8020005b0084004c012003c008401580200000000200bc02500590096008000b0030008800b000c00150034010402c0057008e007800a00220070014001e000400200118027004d00720010006003f009600f001c00200024009001b0030003e0044009003500a201080150012001e007401800340044004000d003b008a011001c0006000000c0020003f007600480040022006400a800e0010003000d80210041005a00380090014004000e8016000c002c00b801b003b005400040000029006c009c0110014001a009c01b0024003c00480060027006e00d80130006000c005001000240032002c00b002d005e00b8012000400060054011002d00520048005001f005a008000a000a0014006401380200026001c004001000340098010000c00200088012002300360008000001b0046008800f000a0012006c0100014001a001c004000e0030008000c0008000e002c00a001d002a001c00580170036004800600020004004800c0017002e00280030011002e003800400020006003c00b0015001e00100030008001600440070004000c002c006800f00180004001000b001e00380060004000600240060006000800080010007001600280040003000600100030007000c00040010005000c001400200000002000c0020003000600040008001000400040008000

private def slice (x s n : ℕ) : ℕ := (x >>> (s * W)) &&& ((1 <<< (n * W)) - 1)

private lemma slice_eq (x s n : ℕ) : slice x s n = (x / B ^ s) % B ^ n := by
  unfold slice
  have hs : x >>> (s * W) = x / B ^ s := by
    rw [Nat.shiftRight_eq_div_pow, B_eq_pow, ← pow_mul, mul_comm]
  have hn : 1 <<< (n * W) = B ^ n := by
    rw [Nat.shiftLeft_eq, one_mul, B_eq_pow, ← pow_mul, mul_comm]
  have hn2 : B ^ n = 2 ^ (n * W) := by rw [B_eq_pow, ← pow_mul, mul_comm]
  rw [hs, hn, hn2, Nat.and_two_pow_sub_one_eq_mod, ← hn2]

private lemma lane_of_slice {x s n i : ℕ} (hi : i < n) :
    lane x (s + i) = lane (slice x s n) i := by
  rw [slice_eq]; unfold lane
  rw [pow_add, ← Nat.div_div_eq_div_mul]
  have hpow : B ^ n = B ^ i * B ^ (n - i) := by rw [← pow_add, show i + (n - i) = n by omega]
  rw [hpow, Nat.mod_mul_right_div_self]
  have hpow2 : B ^ (n - i) = B * B ^ (n - i - 1) := by rw [← pow_succ']; congr 1; omega
  rw [hpow2, Nat.mod_mul_right_mod]

private lemma phiFast_div2_lt_B {n : ℕ} (hn : 0 < n) (hlt : n < 30030) :
    phiFast n / 2 < B := by
  rw [phiFast_eq hn (by omega)]
  have hle : n.totient ≤ n := Nat.totient_le n
  have : n.totient / 2 ≤ n.totient := Nat.div_le_self _ _
  have : B = 32768 := rfl
  omega

private lemma adiff_phiFast_lt_B {s i : ℕ} (hs : 0 < s) (hi : s + i < 30029) :
    adiff (phiFast (s + i) / 2) (phiFast (s + i + 1) / 2) < B := by
  have h1 := phiFast_div2_lt_B (n := s + i) (by omega) (by omega)
  have h2 := phiFast_div2_lt_B (n := s + i + 1) (by omega) (by omega)
  unfold adiff; split_ifs <;> omega

private lemma chunk_lane_eq_H0 {s n : ℕ} (hs : 3 ≤ s) (hhi : s + n ≤ 30028)
    (hc : packH0Chunk s n = slice p0 (s - 3) n) :
    ∀ i < n, lane p0 (s - 3 + i) = H 0 (s - 3 + i) := by
  intro i hi
  rw [lane_of_slice hi, ← hc, packH0Chunk]
  rw [packH0_lane (phiFast s / 2) s n (fun j hj => by
    have := adiff_phiFast_lt_B (s := s) (i := j) (by omega) (by omega)
    split_ifs with h0
    · subst h0; simpa using this
    · exact this) i hi]
  have hif : (if i = 0 then phiFast s / 2 else phiFast (s + i) / 2) = phiFast (s + i) / 2 := by
    split_ifs with h0
    · subst h0; simp
    · rfl
  rw [hif, phiFast_eq (by omega) (by omega), phiFast_eq (by omega) (by omega), H_zero]
  rw [show s + i = (s - 3 + i) + 3 by omega, show s - 3 + i + 3 + 1 = (s - 3 + i) + 4 by omega]

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 20000 in
private lemma chunk_0 : packH0Chunk 3 1000 = slice p0 0 1000 := by decide +kernel
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 20000 in
private lemma chunk_1 : packH0Chunk 1003 1000 = slice p0 1000 1000 := by decide +kernel
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 20000 in
private lemma chunk_2 : packH0Chunk 2003 1000 = slice p0 2000 1000 := by decide +kernel
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 20000 in
private lemma chunk_3 : packH0Chunk 3003 1000 = slice p0 3000 1000 := by decide +kernel
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 20000 in
private lemma chunk_4 : packH0Chunk 4003 1000 = slice p0 4000 1000 := by decide +kernel
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 20000 in
private lemma chunk_5 : packH0Chunk 5003 1000 = slice p0 5000 1000 := by decide +kernel
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 20000 in
private lemma chunk_6 : packH0Chunk 6003 1000 = slice p0 6000 1000 := by decide +kernel
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 20000 in
private lemma chunk_7 : packH0Chunk 7003 1000 = slice p0 7000 1000 := by decide +kernel
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 20000 in
private lemma chunk_8 : packH0Chunk 8003 1000 = slice p0 8000 1000 := by decide +kernel
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 20000 in
private lemma chunk_9 : packH0Chunk 9003 1000 = slice p0 9000 1000 := by decide +kernel
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 20000 in
private lemma chunk_10 : packH0Chunk 10003 1000 = slice p0 10000 1000 := by decide +kernel
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 20000 in
private lemma chunk_11 : packH0Chunk 11003 1000 = slice p0 11000 1000 := by decide +kernel
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 20000 in
private lemma chunk_12 : packH0Chunk 12003 1000 = slice p0 12000 1000 := by decide +kernel
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 20000 in
private lemma chunk_13 : packH0Chunk 13003 1000 = slice p0 13000 1000 := by decide +kernel
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 20000 in
private lemma chunk_14 : packH0Chunk 14003 1000 = slice p0 14000 1000 := by decide +kernel
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 20000 in
private lemma chunk_15 : packH0Chunk 15003 1000 = slice p0 15000 1000 := by decide +kernel
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 20000 in
private lemma chunk_16 : packH0Chunk 16003 1000 = slice p0 16000 1000 := by decide +kernel
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 20000 in
private lemma chunk_17 : packH0Chunk 17003 1000 = slice p0 17000 1000 := by decide +kernel
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 20000 in
private lemma chunk_18 : packH0Chunk 18003 1000 = slice p0 18000 1000 := by decide +kernel
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 20000 in
private lemma chunk_19 : packH0Chunk 19003 1000 = slice p0 19000 1000 := by decide +kernel
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 20000 in
private lemma chunk_20 : packH0Chunk 20003 1000 = slice p0 20000 1000 := by decide +kernel
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 20000 in
private lemma chunk_21 : packH0Chunk 21003 1000 = slice p0 21000 1000 := by decide +kernel
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 20000 in
private lemma chunk_22 : packH0Chunk 22003 1000 = slice p0 22000 1000 := by decide +kernel
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 20000 in
private lemma chunk_23 : packH0Chunk 23003 1000 = slice p0 23000 1000 := by decide +kernel
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 20000 in
private lemma chunk_24 : packH0Chunk 24003 1000 = slice p0 24000 1000 := by decide +kernel
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 20000 in
private lemma chunk_25 : packH0Chunk 25003 1000 = slice p0 25000 1000 := by decide +kernel
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 20000 in
private lemma chunk_26 : packH0Chunk 26003 1000 = slice p0 26000 1000 := by decide +kernel
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 20000 in
private lemma chunk_27 : packH0Chunk 27003 1000 = slice p0 27000 1000 := by decide +kernel
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 20000 in
private lemma chunk_28 : packH0Chunk 28003 1000 = slice p0 28000 1000 := by decide +kernel
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 20000 in
private lemma chunk_29 : packH0Chunk 29003 1000 = slice p0 29000 1000 := by decide +kernel
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 20000 in
private lemma chunk_30 : packH0Chunk 30003 25 = slice p0 30000 25 := by decide +kernel

private lemma p0_lane_eq_H0 (i : ℕ) (hi : i < 30025) : lane p0 i = H 0 i := by
  by_cases h0 : i < 1000
  · have h := chunk_lane_eq_H0 (s := 3) (n := 1000) (by omega) (by omega) chunk_0 (i - 0) (by omega)
    simpa [show 0 + (i - 0) = i by omega] using h
  by_cases h1 : i < 2000
  · have h := chunk_lane_eq_H0 (s := 1003) (n := 1000) (by omega) (by omega) chunk_1 (i - 1000) (by omega)
    simpa [show 1000 + (i - 1000) = i by omega] using h
  by_cases h2 : i < 3000
  · have h := chunk_lane_eq_H0 (s := 2003) (n := 1000) (by omega) (by omega) chunk_2 (i - 2000) (by omega)
    simpa [show 2000 + (i - 2000) = i by omega] using h
  by_cases h3 : i < 4000
  · have h := chunk_lane_eq_H0 (s := 3003) (n := 1000) (by omega) (by omega) chunk_3 (i - 3000) (by omega)
    simpa [show 3000 + (i - 3000) = i by omega] using h
  by_cases h4 : i < 5000
  · have h := chunk_lane_eq_H0 (s := 4003) (n := 1000) (by omega) (by omega) chunk_4 (i - 4000) (by omega)
    simpa [show 4000 + (i - 4000) = i by omega] using h
  by_cases h5 : i < 6000
  · have h := chunk_lane_eq_H0 (s := 5003) (n := 1000) (by omega) (by omega) chunk_5 (i - 5000) (by omega)
    simpa [show 5000 + (i - 5000) = i by omega] using h
  by_cases h6 : i < 7000
  · have h := chunk_lane_eq_H0 (s := 6003) (n := 1000) (by omega) (by omega) chunk_6 (i - 6000) (by omega)
    simpa [show 6000 + (i - 6000) = i by omega] using h
  by_cases h7 : i < 8000
  · have h := chunk_lane_eq_H0 (s := 7003) (n := 1000) (by omega) (by omega) chunk_7 (i - 7000) (by omega)
    simpa [show 7000 + (i - 7000) = i by omega] using h
  by_cases h8 : i < 9000
  · have h := chunk_lane_eq_H0 (s := 8003) (n := 1000) (by omega) (by omega) chunk_8 (i - 8000) (by omega)
    simpa [show 8000 + (i - 8000) = i by omega] using h
  by_cases h9 : i < 10000
  · have h := chunk_lane_eq_H0 (s := 9003) (n := 1000) (by omega) (by omega) chunk_9 (i - 9000) (by omega)
    simpa [show 9000 + (i - 9000) = i by omega] using h
  by_cases h10 : i < 11000
  · have h := chunk_lane_eq_H0 (s := 10003) (n := 1000) (by omega) (by omega) chunk_10 (i - 10000) (by omega)
    simpa [show 10000 + (i - 10000) = i by omega] using h
  by_cases h11 : i < 12000
  · have h := chunk_lane_eq_H0 (s := 11003) (n := 1000) (by omega) (by omega) chunk_11 (i - 11000) (by omega)
    simpa [show 11000 + (i - 11000) = i by omega] using h
  by_cases h12 : i < 13000
  · have h := chunk_lane_eq_H0 (s := 12003) (n := 1000) (by omega) (by omega) chunk_12 (i - 12000) (by omega)
    simpa [show 12000 + (i - 12000) = i by omega] using h
  by_cases h13 : i < 14000
  · have h := chunk_lane_eq_H0 (s := 13003) (n := 1000) (by omega) (by omega) chunk_13 (i - 13000) (by omega)
    simpa [show 13000 + (i - 13000) = i by omega] using h
  by_cases h14 : i < 15000
  · have h := chunk_lane_eq_H0 (s := 14003) (n := 1000) (by omega) (by omega) chunk_14 (i - 14000) (by omega)
    simpa [show 14000 + (i - 14000) = i by omega] using h
  by_cases h15 : i < 16000
  · have h := chunk_lane_eq_H0 (s := 15003) (n := 1000) (by omega) (by omega) chunk_15 (i - 15000) (by omega)
    simpa [show 15000 + (i - 15000) = i by omega] using h
  by_cases h16 : i < 17000
  · have h := chunk_lane_eq_H0 (s := 16003) (n := 1000) (by omega) (by omega) chunk_16 (i - 16000) (by omega)
    simpa [show 16000 + (i - 16000) = i by omega] using h
  by_cases h17 : i < 18000
  · have h := chunk_lane_eq_H0 (s := 17003) (n := 1000) (by omega) (by omega) chunk_17 (i - 17000) (by omega)
    simpa [show 17000 + (i - 17000) = i by omega] using h
  by_cases h18 : i < 19000
  · have h := chunk_lane_eq_H0 (s := 18003) (n := 1000) (by omega) (by omega) chunk_18 (i - 18000) (by omega)
    simpa [show 18000 + (i - 18000) = i by omega] using h
  by_cases h19 : i < 20000
  · have h := chunk_lane_eq_H0 (s := 19003) (n := 1000) (by omega) (by omega) chunk_19 (i - 19000) (by omega)
    simpa [show 19000 + (i - 19000) = i by omega] using h
  by_cases h20 : i < 21000
  · have h := chunk_lane_eq_H0 (s := 20003) (n := 1000) (by omega) (by omega) chunk_20 (i - 20000) (by omega)
    simpa [show 20000 + (i - 20000) = i by omega] using h
  by_cases h21 : i < 22000
  · have h := chunk_lane_eq_H0 (s := 21003) (n := 1000) (by omega) (by omega) chunk_21 (i - 21000) (by omega)
    simpa [show 21000 + (i - 21000) = i by omega] using h
  by_cases h22 : i < 23000
  · have h := chunk_lane_eq_H0 (s := 22003) (n := 1000) (by omega) (by omega) chunk_22 (i - 22000) (by omega)
    simpa [show 22000 + (i - 22000) = i by omega] using h
  by_cases h23 : i < 24000
  · have h := chunk_lane_eq_H0 (s := 23003) (n := 1000) (by omega) (by omega) chunk_23 (i - 23000) (by omega)
    simpa [show 23000 + (i - 23000) = i by omega] using h
  by_cases h24 : i < 25000
  · have h := chunk_lane_eq_H0 (s := 24003) (n := 1000) (by omega) (by omega) chunk_24 (i - 24000) (by omega)
    simpa [show 24000 + (i - 24000) = i by omega] using h
  by_cases h25 : i < 26000
  · have h := chunk_lane_eq_H0 (s := 25003) (n := 1000) (by omega) (by omega) chunk_25 (i - 25000) (by omega)
    simpa [show 25000 + (i - 25000) = i by omega] using h
  by_cases h26 : i < 27000
  · have h := chunk_lane_eq_H0 (s := 26003) (n := 1000) (by omega) (by omega) chunk_26 (i - 26000) (by omega)
    simpa [show 26000 + (i - 26000) = i by omega] using h
  by_cases h27 : i < 28000
  · have h := chunk_lane_eq_H0 (s := 27003) (n := 1000) (by omega) (by omega) chunk_27 (i - 27000) (by omega)
    simpa [show 27000 + (i - 27000) = i by omega] using h
  by_cases h28 : i < 29000
  · have h := chunk_lane_eq_H0 (s := 28003) (n := 1000) (by omega) (by omega) chunk_28 (i - 28000) (by omega)
    simpa [show 28000 + (i - 28000) = i by omega] using h
  by_cases h29 : i < 30000
  · have h := chunk_lane_eq_H0 (s := 29003) (n := 1000) (by omega) (by omega) chunk_29 (i - 29000) (by omega)
    simpa [show 29000 + (i - 29000) = i by omega] using h
  have h := chunk_lane_eq_H0 (s := 30003) (n := 25) (by omega) (by omega) chunk_30 (i - 30000) (by omega)
  simpa [show 30000 + (i - 30000) = i by omega] using h

private def checkAll (x : ℕ) : Bool :=
  let o1 := onesFast 30025
  let M1 := o1 * HALF
  let L1 := o1 * LMASK
  let mask1 := (1 <<< (30025 * W)) - 1
  let o2 := onesFast 12729
  let M2 := o2 * HALF
  let L2 := o2 * LMASK
  let mask2 := (1 <<< (12729 * W)) - 1
  let o3 := onesFast 2945
  let M3 := o3 * HALF
  let L3 := o3 * LMASK
  let mask3 := (1 <<< (2945 * W)) - 1
  let y1 := swarIter 2939 M1 L1 mask1 x
  let y2 := swarIter 1717 M2 L2 mask2 (x &&& mask2)
  let y3 := swarIter 249 M3 L3 mask3 (x &&& mask3)
  (x < (1 <<< (30025 * W))) &&
  ((x &&& M1) == 0) &&
  ((y1 - (y1 &&& (o1 >>> (2939 * W)))) == 0) &&
  ((y2 - (y2 &&& (o2 >>> (1717 * W)))) == 0) &&
  ((y3 - (y3 &&& (o3 >>> (249 * W)))) == 0)

set_option maxHeartbeats 80000000 in
set_option maxRecDepth 20000 in
private lemma p0_checks : checkAll p0 = true := by decide +kernel

private lemma ones_shift_sub (m k : ℕ) : ones (m + k) >>> (k * W) = ones m := by
  rw [Nat.shiftRight_eq_div_pow, show 2 ^ (k * W) = B ^ k by rw [B_eq_pow, ← pow_mul, mul_comm]]
  rw [show m + k = k + m by omega, ones_add]
  rw [Nat.add_mul_div_right _ _ (pow_pos (by decide) _), Nat.div_eq_of_lt (ones_lt_Bn k), zero_add]

private lemma row_tail_of_check (m n k : ℕ) (hm : n + k = m) (hm_le : m ≤ 30025)
    (hlt_p0 : p0 < B ^ 30025) (hbit_p0 : p0 &&& (ones 30025 * HALF) = 0)
    (hy_sub : swarIter k (ones m * HALF) (ones m * LMASK) (B ^ m - 1) (p0 &&& (B ^ m - 1)) -
      (swarIter k (ones m * HALF) (ones m * LMASK) (B ^ m - 1) (p0 &&& (B ^ m - 1)) &&& (ones m >>> (k * W))) = 0)
    (j : ℕ) (hlo : 2 ≤ j) (hhi : j < n + 2) :
    G (k + 1) j = 0 ∨ G (k + 1) j = 2 := by
  subst hm
  have hab : AllBelow 30025 p0 := AllBelow_of_land_half hlt_p0 hbit_p0
  have hab_sub : AllBelow (n + k) (p0 &&& (B ^ (n + k) - 1)) := by
    have he : B ^ (n + k) = 2 ^ ((n + k) * W) := by rw [B_eq_pow, ← pow_mul, mul_comm]
    refine ⟨by rw [he, Nat.and_two_pow_sub_one_eq_mod]; exact Nat.mod_lt _ (pow_pos (by decide) _),
            fun i hi => by rw [land_mask_lane (n + k) p0 i hi]; exact hab.2 i (by omega)⟩
  have hspec := swarIter_spec k n (p0 &&& (B ^ (n + k) - 1)) hab_sub
  rw [ones_shift_sub n k] at hy_sub
  have hle1 : lane _ (j - 2) ≤ 1 := AllBelow_le_one_of_sub hspec.1 hy_sub (j - 2) (by omega)
  rw [hspec.2 (j - 2) (by omega)] at hle1
  rw [iterate_adiff_congr k (lane (p0 &&& (B ^ (n + k) - 1))) (H 0) (j - 2) (fun r _ h2 => by
    rw [land_mask_lane (n + k) p0 r (by omega), p0_lane_eq_H0 r (by omega)])] at hle1
  rw [iterate_adiff_H] at hle1
  obtain ⟨r, hr⟩ := G_even (Nat.succ_pos k) hlo
  change G (k + 1) ((j - 2) + 2) / 2 ≤ 1 at hle1
  rw [show j - 2 + 2 = j by omega, hr] at hle1
  rw [hr]; omega

private lemma row250_tail (j : ℕ) (hlo : 2 ≤ j) (hhi : j ≤ 2697) :
    G 250 j = 0 ∨ G 250 j = 2 := by
  have hc := p0_checks; unfold checkAll at hc
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hc
  obtain ⟨⟨⟨⟨hlt_p0, hbit_p0⟩, _⟩, _⟩, hy3⟩ := hc
  rw [onesFast_eq 30025 (by norm_num)] at hbit_p0
  rw [onesFast_eq 2945 (by norm_num)] at hy3
  rw [show 1 <<< (30025 * W) = B ^ 30025 by
    rw [Nat.shiftLeft_eq, one_mul, B_eq_pow, ← pow_mul, mul_comm]] at hlt_p0
  rw [show 1 <<< (2945 * W) = B ^ 2945 by
    rw [Nat.shiftLeft_eq, one_mul, B_eq_pow, ← pow_mul, mul_comm]] at hy3
  exact row_tail_of_check 2945 2696 249 (by norm_num) (by norm_num) hlt_p0 hbit_p0 hy3 j hlo (by omega)

private lemma row1718_tail (j : ℕ) (hlo : 2 ≤ j) (hhi : j ≤ 11013) :
    G 1718 j = 0 ∨ G 1718 j = 2 := by
  have hc := p0_checks; unfold checkAll at hc
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hc
  obtain ⟨⟨⟨⟨hlt_p0, hbit_p0⟩, _⟩, hy2⟩, _⟩ := hc
  rw [onesFast_eq 30025 (by norm_num)] at hbit_p0
  rw [onesFast_eq 12729 (by norm_num)] at hy2
  rw [show 1 <<< (30025 * W) = B ^ 30025 by
    rw [Nat.shiftLeft_eq, one_mul, B_eq_pow, ← pow_mul, mul_comm]] at hlt_p0
  rw [show 1 <<< (12729 * W) = B ^ 12729 by
    rw [Nat.shiftLeft_eq, one_mul, B_eq_pow, ← pow_mul, mul_comm]] at hy2
  exact row_tail_of_check 12729 11012 1717 (by norm_num) (by norm_num) hlt_p0 hbit_p0 hy2 j hlo (by omega)

private lemma row2940_tail (j : ℕ) (hlo : 2 ≤ j) (hhi : j ≤ 27087) :
    G 2940 j = 0 ∨ G 2940 j = 2 := by
  have hc := p0_checks; unfold checkAll at hc
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hc
  obtain ⟨⟨⟨⟨hlt_p0, hbit_p0⟩, hy1⟩, _⟩, _⟩ := hc
  rw [onesFast_eq 30025 (by norm_num)] at hbit_p0 hy1
  rw [show 1 <<< (30025 * W) = B ^ 30025 by
    rw [Nat.shiftLeft_eq, one_mul, B_eq_pow, ← pow_mul, mul_comm]] at hlt_p0 hy1
  have hab : AllBelow 30025 p0 := AllBelow_of_land_half hlt_p0 hbit_p0
  have hspec := swarIter_spec 2939 27086 p0 (by simpa using hab)
  rw [show 27086 + 2939 = 30025 by omega] at hspec
  rw [show ones 30025 >>> (2939 * W) = ones 27086 from by
    simpa [show 27086 + 2939 = 30025 by omega] using ones_shift_sub 27086 2939] at hy1
  have hle1 : lane _ (j - 2) ≤ 1 := AllBelow_le_one_of_sub hspec.1 hy1 (j - 2) (by omega)
  rw [hspec.2 (j - 2) (by omega)] at hle1
  rw [iterate_adiff_congr 2939 (lane p0) (H 0) (j - 2) (fun r _ h2 => p0_lane_eq_H0 r (by omega))] at hle1
  rw [iterate_adiff_H] at hle1
  obtain ⟨r, hr⟩ := G_even (show 1 ≤ 2940 by omega) hlo
  change G 2940 ((j - 2) + 2) / 2 ≤ 1 at hle1
  rw [show j - 2 + 2 = j by omega, hr] at hle1
  rw [hr]; omega

private def rowsSmall : ℕ → List ℕ
  | 0 => (List.range 252).map fun i => phiFast (i + 1)
  | k + 1 =>
    let r := rowsSmall k
    r.zipWith adiff r.tail

private lemma tail_getElem? (r : List ℕ) (j : ℕ) : r.tail[j]? = r[j + 1]? := by
  cases r with
  | nil => simp
  | cons _ _ => simp

private lemma rowsSmall_getElem? (k j : ℕ) (h : k + j < 252) :
    (rowsSmall k)[j]? = some (G k j) := by
  induction k generalizing j with
  | zero =>
    simp only [rowsSmall, List.getElem?_map, List.getElem?_range (show j < 252 by omega),
               Option.map_some]
    rw [phiFast_eq (by omega) (by omega)]; rfl
  | succ k ih =>
    have h0 := ih j (by omega)
    have h1 := ih (j + 1) (by omega)
    simp only [rowsSmall, List.getElem?_zipWith', h0, tail_getElem?, h1,
               Option.map_some, Option.bind_some]
    rw [adiff_eq_natAbs]; rfl

set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
private lemma head250_eq : rowsSmall 250 = [1, 1] := by decide +kernel

private lemma row250_0 : G 250 0 = 1 := by
  have h := rowsSmall_getElem? 250 0 (by omega)
  rw [head250_eq] at h; simpa using h.symm

private lemma row250_1 : G 250 1 = 1 := by
  have h := rowsSmall_getElem? 250 1 (by omega)
  rw [head250_eq] at h; simpa using h.symm

private lemma verified_up_to_30000 (k : ℕ) (hlo : 10000 < k) (hhi : k ≤ 30000) :
    G k 0 = if Even k then 1 else 0 := by
  have h1718 := odlyzko_step 250 2695 1468
    (by rw [row250_0]; decide) row250_1 row250_tail (by omega)
  rw [show 250 + 1468 = 1718 by omega] at h1718
  have h2940 := odlyzko_step 1718 11011 1222 h1718.1 h1718.2.1 row1718_tail (by omega)
  rw [show 1718 + 1222 = 2940 by omega] at h2940
  have h := odlyzko_step 2940 27085 (k - 2940) h2940.1 h2940.2.1 row2940_tail (by omega)
  rw [show 2940 + (k - 2940) = k by omega] at h
  exact h.1

/-- Middle finite range: `30000 < k ≤ 100000`. -/
def H1 : Prop :=
  ∀ k : ℕ, 30000 < k → k ≤ 100000 → G k 0 = if Even k then 1 else 0

/-- Remaining infinite tail: `100000 < k`. -/
def H2 : Prop :=
  ∀ k : ℕ, 100000 < k → G k 0 = if Even k then 1 else 0

theorem main : H1 → H2 → OMA.R_oeis_a365938_R1_H1_R1_H2_R1.H2 := by
  intro h1 h2 k hk
  rcases le_or_gt k 30000 with hle | hgt
  · exact verified_up_to_30000 k hk hle
  rcases le_or_gt k 100000 with hmid | htail
  · exact h1 k hgt hmid
  · exact h2 k htail

end OMA.R_oeis_a365938_R1_H1_R1_H2_R1_H2_R1

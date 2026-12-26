import OMAReductions.R_mo_235576_R3_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H3_R1_H1_R1_H3_R1_H1_R1_H3_R1_H2_R1_H1_R1
import Mathlib

-- Source: reductions/mo-235576.R3.H2.R1.H1.R1.H2.R1.H1.R1.H2.R1.H3.R1.H1.R1.H3.R1.H1.R1.H3.R1.H2.R1.H1.R1.lean

/-
# Elimination of `mo-235576` leaf `H1.R1.H3.R1.H2.R1.H1.R1.H1` via mod-12 quadratic reciprocity and O(1) `p6` window

Since `26 * sigma 1 (m ^ 2) + 1 = 27 * m ^ 2`, every prime factor `q ∣ sigma 1 (m ^ 2)` satisfies
`(9 * m) ^ 2 ≡ 3 (mod q)`, so `q % 12 = 1 ∨ q % 12 = 11` by quadratic reciprocity, hence every
divisor `sigma 1 (p ^ (2 * e))` satisfies `sigma 1 (p ^ (2 * e)) % 12 ∈ {1, 11}` and avoids
`{5, 7, 17, 19, 29, 31, 41, 43, 67}`. Together with `SCALE = 10 ^ 20` fixed-point bounds,
an O(1) `[p_lo, p_hi]` window for `p6`, and recursive exponent splitting `e = ec` vs `e > ec`,
all prime 6-tuples in this leaf are eliminated by `decide +kernel`.
-/

namespace MO235576Mod12_H1_R1_H3_R1_H2_R1_H1_R1_H1

open ArithmeticFunction Finset

private def SCALE : ℕ := 10 ^ 20

private lemma scale_pos : 0 < SCALE := by decide

private lemma le_sigma_self (n : ℕ) (hn : n ≠ 0) : n ≤ sigma 1 n := by
  simpa [sigma_one_apply] using
    Finset.single_le_sum (f := id) (fun _ _ => Nat.zero_le _) (Nat.mem_divisors_self n hn)

private def ubStep (U num den : ℕ) : ℕ := (U * num + den - 1) / den
private def lbStep (L num den : ℕ) : ℕ := (L * num) / den

private lemma ubStep_spec {U SA A s a num den : ℕ}
    (hU : SA * SCALE ≤ U * A) (hs : s * den ≤ num * a) (hden : 0 < den) :
    (SA * s) * SCALE ≤ ubStep U num den * (A * a) := by
  have h1 : (SA * s) * SCALE * den ≤ (U * num) * (A * a) := by
    calc (SA * s) * SCALE * den
        = (SA * SCALE) * (s * den) := by ring
      _ ≤ (U * A) * (num * a) := Nat.mul_le_mul hU hs
      _ = (U * num) * (A * a) := by ring
  have h2 : U * num ≤ ubStep U num den * den := by
    unfold ubStep
    have hdiv := Nat.div_add_mod (U * num + den - 1) den
    have hmod := Nat.mod_lt (U * num + den - 1) hden
    have hmul : den * ((U * num + den - 1) / den) = ((U * num + den - 1) / den) * den := mul_comm _ _
    omega
  have h3 : (SA * s) * SCALE * den ≤ (ubStep U num den * (A * a)) * den := by
    calc (SA * s) * SCALE * den
        ≤ (U * num) * (A * a) := h1
      _ ≤ (ubStep U num den * den) * (A * a) := Nat.mul_le_mul_right _ h2
      _ = (ubStep U num den * (A * a)) * den := by ring
  exact Nat.le_of_mul_le_mul_right h3 hden

private lemma lbStep_spec {L SA A s a num den : ℕ}
    (hL : L * A ≤ SA * SCALE) (hs : num * a ≤ s * den) (hden : 0 < den) :
    lbStep L num den * (A * a) ≤ (SA * s) * SCALE := by
  have h1 : lbStep L num den * den ≤ L * num := by
    unfold lbStep; rw [mul_comm]; exact Nat.mul_div_le (L * num) den
  have h2 : lbStep L num den * (A * a) * den ≤ (SA * s) * SCALE * den := by
    calc lbStep L num den * (A * a) * den
        = (lbStep L num den * den) * (A * a) := by ring
      _ ≤ (L * num) * (A * a) := Nat.mul_le_mul_right _ h1
      _ = (L * A) * (num * a) := by ring
      _ ≤ (SA * SCALE) * (s * den) := Nat.mul_le_mul hL hs
      _ = (SA * s) * SCALE * den := by ring
  exact Nat.le_of_mul_le_mul_right h2 hden

private lemma sigma_prime_pow_mul_sub_le (p k : ℕ) (hp : p.Prime) :
    sigma 1 (p ^ k) * (p - 1) ≤ p * p ^ k := by
  rw [sigma_one_apply_prime_pow hp]
  have hp1 : 1 ≤ p := hp.one_le
  have hgeom : (∑ i ∈ range (k + 1), p ^ i) * (p - 1) + 1 = p ^ (k + 1) := by
    induction k with
    | zero => simp; omega
    | succ k ih =>
      rw [Finset.sum_range_succ, add_mul, add_right_comm, ih]
      zify [hp1]; ring
  rw [pow_succ'] at hgeom
  omega

private lemma sigma_prime_pow_mul_sub_le_of_ge {p q k : ℕ} (hp : p.Prime)
    (hq : 2 ≤ q) (hqp : q ≤ p) :
    sigma 1 (p ^ k) * (q - 1) ≤ q * p ^ k := by
  have h1 := sigma_prime_pow_mul_sub_le p k hp
  have hqp' : p * (q - 1) ≤ q * (p - 1) := by
    zify [hp.one_le, (show 1 ≤ q by omega)]; nlinarith
  have h4 : sigma 1 (p ^ k) * (q - 1) * p ≤ (q * p ^ k) * p := by
    calc sigma 1 (p ^ k) * (q - 1) * p
        = sigma 1 (p ^ k) * (p * (q - 1)) := by ring
      _ ≤ sigma 1 (p ^ k) * (q * (p - 1)) := Nat.mul_le_mul_left _ hqp'
      _ = (sigma 1 (p ^ k) * (p - 1)) * q := by ring
      _ ≤ (p * p ^ k) * q := Nat.mul_le_mul_right _ h1
      _ = (q * p ^ k) * p := by ring
  exact Nat.le_of_mul_le_mul_right h4 hp.pos

private def sigmaPow (p : ℕ) : ℕ → ℕ
  | 0 => 1
  | e + 1 => sigmaPow p e * p * p + p + 1

private lemma sigmaPow_eq (p e : ℕ) (hp : p.Prime) :
    sigma 1 (p ^ (2 * e)) = sigmaPow p e := by
  rw [sigma_one_apply_prime_pow hp]
  have hshift : ∀ n : ℕ, (∑ i ∈ range (n + 1), p ^ i) * p * p + p + 1 =
      ∑ i ∈ range (n + 3), p ^ i := by
    intro n
    induction n with
    | zero => simp [Finset.sum_range_succ]; ring
    | succ k ih =>
      have hl : (∑ i ∈ range (k + 1 + 1), p ^ i) * p * p + p + 1 =
          ((∑ i ∈ range (k + 1), p ^ i) * p * p + p + 1) + p ^ (k + 1) * p * p := by
        rw [Finset.sum_range_succ]; ring
      have hr : ∑ i ∈ range (k + 1 + 3), p ^ i =
          (∑ i ∈ range (k + 3), p ^ i) + p ^ (k + 3) := Finset.sum_range_succ _ _
      have hp3 : p ^ (k + 1) * p * p = p ^ (k + 3) := by ring
      rw [hl, ih, hr, hp3]
  induction e with
  | zero => simp [sigmaPow]
  | succ k ih =>
    have hsplit : 2 * (k + 1) + 1 = (2 * k) + 3 := by omega
    rw [hsplit, ← hshift (2 * k), ih]
    rfl

private lemma sigmaPow_mono_le {p k e : ℕ} (hp : p.Prime) (hke : k ≤ e) :
    sigmaPow p k * p ^ (2 * e) ≤ sigma 1 (p ^ (2 * e)) * p ^ (2 * k) := by
  rw [sigmaPow_eq p e hp]
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hke
  clear hke
  induction d with
  | zero => simp
  | succ d ih =>
    have hstep : sigmaPow p (k + d) * p * p ≤ sigmaPow p (k + d + 1) := by
      simp only [sigmaPow]; omega
    calc sigmaPow p k * p ^ (2 * (k + (d + 1)))
        = (sigmaPow p k * p ^ (2 * (k + d))) * p * p := by
          have : 2 * (k + (d + 1)) = 2 * (k + d) + 2 := by omega
          rw [this, pow_add]; ring
      _ ≤ (sigmaPow p (k + d) * p ^ (2 * k)) * p * p :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ ih)
      _ = (sigmaPow p (k + d) * p * p) * p ^ (2 * k) := by ring
      _ ≤ sigmaPow p (k + d + 1) * p ^ (2 * k) := Nat.mul_le_mul_right _ hstep

private lemma sigma_prime_pow_lower_of_le {p q e : ℕ} (hp : p.Prime) (he : 1 ≤ e)
    (hpq : p ≤ q) :
    (q * q + q + 1) * p ^ (2 * e) ≤ sigma 1 (p ^ (2 * e)) * (q * q) := by
  have h1 : sigmaPow p 1 * p ^ (2 * e) ≤ sigma 1 (p ^ (2 * e)) * p ^ (2 * 1) :=
    sigmaPow_mono_le hp he
  have hsp1 : sigmaPow p 1 = p * p + p + 1 := by simp [sigmaPow]
  rw [hsp1] at h1
  have hcomp : (q * q + q + 1) * (p * p) ≤ (p * p + p + 1) * (q * q) := by
    have : (p * p + p + 1) * (q * q) = (q * q + q + 1) * (p * p) + (q - p) * (p * q + p + q) := by
      zify [hpq]; ring
    omega
  have hp2 : 0 < p ^ (2 * 1) := pow_pos hp.pos _
  have h3 : (q * q + q + 1) * p ^ (2 * e) * p ^ (2 * 1) ≤
      sigma 1 (p ^ (2 * e)) * (q * q) * p ^ (2 * 1) := by
    calc (q * q + q + 1) * p ^ (2 * e) * p ^ (2 * 1)
        = ((q * q + q + 1) * (p * p)) * p ^ (2 * e) := by ring
      _ ≤ ((p * p + p + 1) * (q * q)) * p ^ (2 * e) := Nat.mul_le_mul_right _ hcomp
      _ = ((p * p + p + 1) * p ^ (2 * e)) * (q * q) := by ring
      _ ≤ (sigma 1 (p ^ (2 * e)) * p ^ (2 * 1)) * (q * q) := Nat.mul_le_mul_right _ h1
      _ = sigma 1 (p ^ (2 * e)) * (q * q) * p ^ (2 * 1) := by ring
  exact Nat.le_of_mul_le_mul_right h3 hp2

private lemma zmod3_two_not_sq : ∀ y : ZMod 3, (2 : ZMod 3) ≠ y * y := by decide

-- Mod-12 quadratic reciprocity lemma: every prime q | sigma 1 (m^2) has q % 12 = 1 or 11.
private lemma prime_mod12_of_isSquare_three {q : ℕ} (hq : q.Prime) (hq2 : q ≠ 2) (hq3 : q ≠ 3)
    (hsq : IsSquare (3 : ZMod q)) : q % 12 = 1 ∨ q % 12 = 11 := by
  have : Fact q.Prime := ⟨hq⟩
  have : Fact (Nat.Prime 3) := ⟨by decide⟩
  have h3ne : ((3 : ℤ) : ZMod q) ≠ 0 := by
    intro h0
    have hd : q ∣ 3 := (ZMod.natCast_eq_zero_iff 3 q).mp (by simpa using h0)
    have hle : q ≤ 3 := Nat.le_of_dvd (by decide) hd
    have := hq.two_le
    omega
  have hleg : legendreSym q 3 = 1 := by
    rw [legendreSym.eq_one_iff q h3ne]
    simpa using hsq
  have hq_odd : q % 2 = 1 := by
    rcases Nat.mod_two_eq_zero_or_one q with h0 | h1
    · exfalso; have := (Nat.prime_dvd_prime_iff_eq Nat.prime_two hq).mp (Nat.dvd_of_mod_eq_zero h0)
      exact hq2 this.symm
    · exact h1
  have hq3_ne : q % 3 ≠ 0 := by
    intro h0
    have := (Nat.prime_dvd_prime_iff_eq (by decide) hq).mp (Nat.dvd_of_mod_eq_zero h0)
    exact hq3 this.symm
  rcases (show q % 4 = 1 ∨ q % 4 = 3 by omega) with h4 | h4
  · have hqr := legendreSym.quadratic_reciprocity_one_mod_four h4 (show (3 : ℕ) ≠ 2 by decide)
    simp only [Nat.cast_ofNat] at hqr
    rw [hleg] at hqr
    have hmod3 : q % 3 = 1 ∨ q % 3 = 2 := by omega
    rcases hmod3 with hm3 | hm3
    · left; omega
    · exfalso
      have hl : legendreSym 3 (q : ℤ) = legendreSym 3 2 := by
        rw [legendreSym.mod 3 (q : ℤ)]
        simp only [Nat.cast_ofNat]
        have : (q : ℤ) % 3 = 2 := by omega
        rw [this]
      have hl2 : legendreSym 3 2 = -1 := by
        rw [legendreSym.eq_neg_one_iff]
        intro ⟨x, hx⟩
        exact zmod3_two_not_sq x (by simpa using hx)
      rw [hl, hl2] at hqr
      norm_num at hqr
  · have hqr := legendreSym.quadratic_reciprocity_three_mod_four h4 (show (3 : ℕ) % 4 = 3 by decide)
    simp only [Nat.cast_ofNat] at hqr
    rw [hleg] at hqr
    have hmod3 : q % 3 = 1 ∨ q % 3 = 2 := by omega
    rcases hmod3 with hm3 | hm3
    · exfalso
      have hl : legendreSym 3 (q : ℤ) = legendreSym 3 1 := by
        rw [legendreSym.mod 3 (q : ℤ)]
        simp only [Nat.cast_ofNat]
        have : (q : ℤ) % 3 = 1 := by omega
        rw [this]
      have hl1 : legendreSym 3 1 = 1 := legendreSym.at_one 3
      rw [hl, hl1] at hqr
      norm_num at hqr
    · right; omega

private lemma dvd_sigma_mod12 {m d : ℕ} (hm_odd : Odd m) (hm0 : m ≠ 0)
    (hs3 : ¬ 3 ∣ sigma 1 (m ^ 2)) (h4 : 4 ∣ sigma 1 (m ^ 2) - m ^ 2)
    (heq : 26 * (sigma 1 (m ^ 2) - m ^ 2) = m ^ 2 - 1)
    (hd : d ∣ sigma 1 (m ^ 2)) : d % 12 = 1 ∨ d % 12 = 11 := by
  have hm2_ge : 1 ≤ m ^ 2 := Nat.one_le_pow 2 m (Nat.pos_of_ne_zero hm0)
  have hsig_ge : m ^ 2 ≤ sigma 1 (m ^ 2) := le_sigma_self (m ^ 2) (by omega)
  have h26 : 26 * sigma 1 (m ^ 2) + 1 = 27 * m ^ 2 := by omega
  have hsig_odd : sigma 1 (m ^ 2) % 2 = 1 := by
    obtain ⟨k, hk⟩ := hm_odd
    have hm2_odd : m ^ 2 % 2 = 1 := by rw [hk]; ring_nf; omega
    obtain ⟨t, ht⟩ := h4
    omega
  have hsig_pos : 0 < sigma 1 (m ^ 2) := by omega
  have hd_pos : 0 < d := Nat.pos_of_dvd_of_pos hd hsig_pos
  have hprime_mod12 : ∀ q : ℕ, q.Prime → q ∣ sigma 1 (m ^ 2) → q % 12 = 1 ∨ q % 12 = 11 := by
    intro q hq hqd
    have hq2 : q ≠ 2 := by
      rintro rfl; obtain ⟨t, ht⟩ := hqd; omega
    have hq3 : q ≠ 3 := by
      rintro rfl; exact hs3 hqd
    have hsq : IsSquare (3 : ZMod q) := by
      refine ⟨(9 * m : ZMod q), ?_⟩
      have hnat : (9 * m) ^ 2 = 78 * sigma 1 (m ^ 2) + 3 := by
        calc (9 * m) ^ 2 = 3 * (27 * m ^ 2) := by ring
          _ = 3 * (26 * sigma 1 (m ^ 2) + 1) := by rw [← h26]
          _ = 78 * sigma 1 (m ^ 2) + 3 := by ring
      have hcast : ((9 * m : ℕ) : ZMod q) * ((9 * m : ℕ) : ZMod q) =
          ((78 * sigma 1 (m ^ 2) + 3 : ℕ) : ZMod q) := by
        rw [← sq, ← Nat.cast_pow, hnat]
      have h0 : (sigma 1 (m ^ 2) : ZMod q) = 0 := (ZMod.natCast_eq_zero_iff _ _).mpr hqd
      push_cast [h0] at hcast
      simpa using hcast.symm
    exact prime_mod12_of_isSquare_three hq hq2 hq3 hsq
  -- Strong induction on d
  induction d using Nat.strong_induction_on with
  | h d ih =>
    rcases eq_or_lt_of_le (Nat.succ_le_of_lt hd_pos) with rfl | hd1
    · left; decide
    · have hq : d.minFac.Prime := Nat.minFac_prime (by omega)
      have hqd : d.minFac ∣ d := Nat.minFac_dvd d
      have hq_sig : d.minFac ∣ sigma 1 (m ^ 2) := dvd_trans hqd hd
      have hqm := hprime_mod12 d.minFac hq hq_sig
      obtain ⟨k, hk⟩ := hqd
      have hk_pos : 0 < k := by
        rcases Nat.eq_zero_or_pos k with rfl | hpos
        · simp at hk; omega
        · exact hpos
      have hk_lt : k < d := by
        have h2 := hq.two_le
        nlinarith
      have hkd : k ∣ sigma 1 (m ^ 2) := dvd_trans ⟨d.minFac, by linarith [hk]⟩ hd
      have hkm := ih k hk_lt hkd hk_pos
      rw [hk, Nat.mul_mod]
      rcases hqm with h1 | h1 <;> rcases hkm with h2 | h2 <;> simp [h1, h2]

private def eAllowed (p e : ℕ) : Bool :=
  let s := sigmaPow p e
  (s % 12 == 1 || s % 12 == 11) &&
    s % 5 != 0 && s % 7 != 0 && s % 17 != 0 && s % 19 != 0 &&
    s % 29 != 0 && s % 31 != 0 && s % 41 != 0 && s % 43 != 0 && s % 67 != 0

private def nextAllowed (p e0 : ℕ) : ℕ :=
  if eAllowed p e0 then e0
  else if eAllowed p (e0 + 1) then e0 + 1
  else if eAllowed p (e0 + 2) then e0 + 2
  else if eAllowed p (e0 + 3) then e0 + 3
  else if eAllowed p (e0 + 4) then e0 + 4
  else if eAllowed p (e0 + 5) then e0 + 5
  else e0 + 6

private lemma nextAllowed_le {p e0 e : ℕ} (hle : e0 ≤ e) (hok : eAllowed p e = true) :
    nextAllowed p e0 ≤ e := by
  unfold nextAllowed
  split_ifs with h0 h1 h2 h3 h4 h5
  · exact hle
  · by_contra hlt; have : e = e0 := by omega
    subst this; exact h0 hok
  · by_contra hlt
    have : e = e0 ∨ e = e0 + 1 := by omega
    rcases this with rfl | rfl
    · exact h0 hok
    · exact h1 hok
  · by_contra hlt
    have : e = e0 ∨ e = e0 + 1 ∨ e = e0 + 2 := by omega
    rcases this with rfl | rfl | rfl
    · exact h0 hok
    · exact h1 hok
    · exact h2 hok
  · by_contra hlt
    have : e = e0 ∨ e = e0 + 1 ∨ e = e0 + 2 ∨ e = e0 + 3 := by omega
    rcases this with rfl | rfl | rfl | rfl
    · exact h0 hok
    · exact h1 hok
    · exact h2 hok
    · exact h3 hok
  · by_contra hlt
    have : e = e0 ∨ e = e0 + 1 ∨ e = e0 + 2 ∨ e = e0 + 3 ∨ e = e0 + 4 := by omega
    rcases this with rfl | rfl | rfl | rfl | rfl
    · exact h0 hok
    · exact h1 hok
    · exact h2 hok
    · exact h3 hok
    · exact h4 hok
  · by_contra hlt
    have : e = e0 ∨ e = e0 + 1 ∨ e = e0 + 2 ∨ e = e0 + 3 ∨ e = e0 + 4 ∨ e = e0 + 5 := by omega
    rcases this with rfl | rfl | rfl | rfl | rfl | rfl
    · exact h0 hok
    · exact h1 hok
    · exact h2 hok
    · exact h3 hok
    · exact h4 hok
    · exact h5 hok

private lemma eAllowed_of_dvd {m p : ℕ} (hm_odd : Odd m) (hm0 : m ≠ 0) (hp : p.Prime)
    (hs3 : ¬ 3 ∣ sigma 1 (m ^ 2)) (hs5 : ¬ 5 ∣ sigma 1 (m ^ 2))
    (hs7 : ¬ 7 ∣ sigma 1 (m ^ 2)) (hs17 : ¬ 17 ∣ sigma 1 (m ^ 2))
    (hs19 : ¬ 19 ∣ sigma 1 (m ^ 2)) (hs29 : ¬ 29 ∣ sigma 1 (m ^ 2))
    (hs31 : ¬ 31 ∣ sigma 1 (m ^ 2)) (hs41 : ¬ 41 ∣ sigma 1 (m ^ 2))
    (hs43 : ¬ 43 ∣ sigma 1 (m ^ 2)) (hs67 : ¬ 67 ∣ sigma 1 (m ^ 2))
    (h4 : 4 ∣ sigma 1 (m ^ 2) - m ^ 2)
    (heq : 26 * (sigma 1 (m ^ 2) - m ^ 2) = m ^ 2 - 1)
    (hdvd : sigma 1 (p ^ (2 * m.factorization p)) ∣ sigma 1 (m ^ 2)) :
    eAllowed p (m.factorization p) = true := by
  have hs_eq : sigmaPow p (m.factorization p) = sigma 1 (p ^ (2 * m.factorization p)) :=
    (sigmaPow_eq p _ hp).symm
  have h12 := dvd_sigma_mod12 hm_odd hm0 hs3 h4 heq hdvd
  have hnot : ∀ r : ℕ, ¬ r ∣ sigma 1 (m ^ 2) → sigmaPow p (m.factorization p) % r ≠ 0 := by
    intro r hnr h0
    exact hnr (dvd_trans (by rw [← hs_eq]; exact Nat.dvd_of_mod_eq_zero h0) hdvd)
  have h5 := hnot 5 hs5
  have h7 := hnot 7 hs7
  have h17 := hnot 17 hs17
  have h19 := hnot 19 hs19
  have h29 := hnot 29 hs29
  have h31 := hnot 31 hs31
  have h41 := hnot 41 hs41
  have h43 := hnot 43 hs43
  have h67 := hnot 67 hs67
  rw [← hs_eq] at h12
  unfold eAllowed
  simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, bne_iff_ne, ne_eq]
  exact ⟨⟨⟨⟨⟨⟨⟨⟨⟨h12, h5⟩, h7⟩, h17⟩, h19⟩, h29⟩, h31⟩, h41⟩, h43⟩, h67⟩

private def hasDivOdd (n d : ℕ) : ℕ → Bool
  | 0 => false
  | f + 1 =>
    if d * d > n then false
    else if n % d == 0 then true
    else hasDivOdd n (d + 2) f

private lemma hasDivOdd_false_of_prime {n d fuel : ℕ} (hn : n.Prime) (hd : 2 ≤ d) :
    hasDivOdd n d fuel = false := by
  induction fuel generalizing d with
  | zero => rfl
  | succ f ih =>
    unfold hasDivOdd
    split_ifs with h1 h2
    · rfl
    · exfalso
      have hdiv : d ∣ n := Nat.dvd_of_mod_eq_zero (by simpa using h2)
      rcases hn.eq_one_or_self_of_dvd d hdiv with h | h
      · omega
      · subst h; nlinarith
    · exact ih (by omega)

private def isPrimeOdd (n : ℕ) : Bool :=
  if n < 3 then false
  else if n % 2 == 0 then false
  else !hasDivOdd n 3 (n / 2 + 1)

private lemma isPrimeOdd_of_prime {n : ℕ} (hn : n.Prime) (h3 : 3 ≤ n) (hodd : n % 2 = 1) :
    isPrimeOdd n = true := by
  unfold isPrimeOdd
  have h1 : ¬ n < 3 := by omega
  have h2 : ¬ (n % 2 == 0) := by simp [hodd]
  rw [if_neg h1, if_neg h2, hasDivOdd_false_of_prime hn (by decide)]
  rfl

private lemma false_of_bounds {m U L : ℕ} (hm_gt : SCALE < m ^ 2)
    (hU : sigma 1 (m ^ 2) * SCALE ≤ U * m ^ 2)
    (hL : L * m ^ 2 ≤ sigma 1 (m ^ 2) * SCALE)
    (heq : 26 * (sigma 1 (m ^ 2) - m ^ 2) = m ^ 2 - 1)
    (hbad : 27 * SCALE ≤ 26 * L ∨ 26 * U < 27 * SCALE) : False := by
  have hm2_ge : 1 ≤ m ^ 2 := by have := scale_pos; omega
  have hsig_ge : m ^ 2 ≤ sigma 1 (m ^ 2) := le_sigma_self (m ^ 2) (by omega)
  have h26 : 26 * sigma 1 (m ^ 2) + 1 = 27 * m ^ 2 := by omega
  rcases hbad with hLbad | hUbad
  · have h1 : 27 * SCALE * m ^ 2 ≤ 26 * sigma 1 (m ^ 2) * SCALE := by
      calc 27 * SCALE * m ^ 2
          ≤ (26 * L) * m ^ 2 := Nat.mul_le_mul_right _ hLbad
        _ = 26 * (L * m ^ 2) := by ring
        _ ≤ 26 * (sigma 1 (m ^ 2) * SCALE) := Nat.mul_le_mul_left _ hL
        _ = 26 * sigma 1 (m ^ 2) * SCALE := by ring
    have h2 : 26 * sigma 1 (m ^ 2) * SCALE + SCALE = 27 * SCALE * m ^ 2 := by
      calc 26 * sigma 1 (m ^ 2) * SCALE + SCALE
          = (26 * sigma 1 (m ^ 2) + 1) * SCALE := by ring
        _ = (27 * m ^ 2) * SCALE := by rw [h26]
        _ = 27 * SCALE * m ^ 2 := by ring
    have := scale_pos
    omega
  · have hUle : 26 * U + 1 ≤ 27 * SCALE := hUbad
    have h1 : 26 * sigma 1 (m ^ 2) * SCALE + m ^ 2 ≤ 27 * SCALE * m ^ 2 := by
      calc 26 * sigma 1 (m ^ 2) * SCALE + m ^ 2
          = 26 * (sigma 1 (m ^ 2) * SCALE) + m ^ 2 := by ring
        _ ≤ 26 * (U * m ^ 2) + m ^ 2 := Nat.add_le_add_right (Nat.mul_le_mul_left _ hU) _
        _ = (26 * U + 1) * m ^ 2 := by ring
        _ ≤ (27 * SCALE) * m ^ 2 := Nat.mul_le_mul_right _ hUle
    have h2 : 26 * sigma 1 (m ^ 2) * SCALE + SCALE = 27 * SCALE * m ^ 2 := by
      calc 26 * sigma 1 (m ^ 2) * SCALE + SCALE
          = (26 * sigma 1 (m ^ 2) + 1) * SCALE := by ring
        _ = (27 * m ^ 2) * SCALE := by rw [h26]
        _ = 27 * SCALE * m ^ 2 := by ring
    omega

-- O(1) p6 window checker!
private def findHi (U q : ℕ) : ℕ → ℕ
  | 0 => q
  | f + 1 => if 26 * ubStep U q (q - 1) < 27 * SCALE then q else findHi U (q + 1) f

private def findLo (L prev q : ℕ) : ℕ → ℕ
  | 0 => q
  | f + 1 =>
    if q ≤ prev then prev
    else if 27 * SCALE ≤ 26 * lbStep L (q * q + q + 1) (q * q) then q
    else findLo L prev (q - 1) f

private def checkP6At (q : ℕ) : ℕ → ℕ → ℕ → ℕ → Bool
  | 0, _, _, _ => false
  | f + 1, ec, U, L =>
    let sp := sigmaPow q ec
    let den := q ^ (2 * ec)
    if 27 * SCALE ≤ 26 * lbStep L sp den then true
    else if 26 * ubStep U sp den < 27 * SCALE then
      checkP6At q f (nextAllowed q (ec + 1)) U L
    else false

private lemma false_of_checkP6At {m A5 SA5 p6 fuel ec U L : ℕ}
    (hm_gt : SCALE < m ^ 2) (hp6 : p6.Prime)
    (he6_ge : ec ≤ m.factorization p6) (he6_ok : eAllowed p6 (m.factorization p6) = true)
    (hU5 : SA5 * SCALE ≤ U * A5) (hL5 : L * A5 ≤ SA5 * SCALE)
    (hm2 : m ^ 2 = A5 * p6 ^ (2 * m.factorization p6))
    (hsig : sigma 1 (m ^ 2) = SA5 * sigma 1 (p6 ^ (2 * m.factorization p6)))
    (heq : 26 * (sigma 1 (m ^ 2) - m ^ 2) = m ^ 2 - 1)
    (hchk : checkP6At p6 fuel ec U L = true) : False := by
  induction fuel generalizing ec with
  | zero => simp [checkP6At] at hchk
  | succ f ih =>
    simp only [checkP6At] at hchk
    have hden_pos : 0 < p6 ^ (2 * ec) := pow_pos hp6.pos _
    split_ifs at hchk with hLbad hUbad
    · have hL6 := lbStep_spec hL5 (sigmaPow_mono_le hp6 he6_ge) hden_pos
      rw [← hm2, ← hsig] at hL6
      have hU6 := ubStep_spec hU5 (sigma_prime_pow_mul_sub_le p6 (2 * m.factorization p6) hp6)
        (by have := hp6.two_le; omega)
      rw [← hm2, ← hsig] at hU6
      exact false_of_bounds hm_gt hU6 hL6 heq (Or.inl hLbad)
    · rcases eq_or_lt_of_le he6_ge with he_eq | hgt
      · have hL6 := lbStep_spec hL5 (sigmaPow_mono_le hp6 he6_ge) hden_pos
        have hsp : sigma 1 (p6 ^ (2 * m.factorization p6)) * p6 ^ (2 * ec) ≤ sigmaPow p6 ec * p6 ^ (2 * m.factorization p6) := by
          rw [← he_eq, sigmaPow_eq p6 ec hp6]
        have hU6 := ubStep_spec hU5 hsp hden_pos
        rw [← hm2, ← hsig] at hL6 hU6
        exact false_of_bounds hm_gt hU6 hL6 heq (Or.inr hUbad)
      · exact ih (nextAllowed_le hgt he6_ok) hchk

private def checkP6Loop : ℕ → ℕ → ℕ → ℕ → ℕ → Bool
  | 0, _, _, _, _ => false
  | f + 1, q, p_hi, U, L =>
    if q ≥ p_hi then true
    else if !isPrimeOdd q then checkP6Loop f (q + 2) p_hi U L
    else checkP6At q 3 (nextAllowed q 1) U L && checkP6Loop f (q + 2) p_hi U L

private lemma checkP6Loop_sound {fuel q p_hi U L p6 : ℕ}
    (hchk : checkP6Loop fuel q p_hi U L = true) (hq_odd : q % 2 = 1) (hp6_odd : p6 % 2 = 1)
    (hqp : q ≤ p6) (hp6_lt : p6 < p_hi) (hp6_pr : isPrimeOdd p6 = true) :
    checkP6At p6 3 (nextAllowed p6 1) U L = true := by
  induction fuel generalizing q with
  | zero => simp [checkP6Loop] at hchk
  | succ f ih =>
    unfold checkP6Loop at hchk
    split_ifs at hchk with hge hnp
    · omega
    · rcases eq_or_lt_of_le hqp with rfl | hlt
      · simp [hp6_pr] at hnp
      · exact ih hchk (by omega) (by omega)
    · simp only [Bool.and_eq_true] at hchk
      rcases eq_or_lt_of_le hqp with rfl | hlt
      · exact hchk.1
      · exact ih hchk.2 (by omega) (by omega)

private def checkP6 (prev_p U L : ℕ) : Bool :=
  if 27 * SCALE ≤ 26 * L then true
  else if 27 * SCALE ≤ 26 * U then false
  else
    let D_u := 27 * SCALE - 26 * U
    let p_hi0 := max (prev_p + 1) ((27 * SCALE) / D_u)
    let p_hi := findHi U p_hi0 8
    let D_l := 27 * SCALE - 26 * L
    let p_lo0 := max prev_p ((26 * L) / D_l)
    let p_lo := findLo L prev_p p_lo0 8
    if !(26 * ubStep U p_hi (p_hi - 1) < 27 * SCALE) then false
    else if p_lo > prev_p && !(27 * SCALE ≤ 26 * lbStep L (p_lo * p_lo + p_lo + 1) (p_lo * p_lo)) then false
    else if p_lo + 1 ≥ p_hi then true
    else
      let q0 := if (p_lo + 1) % 2 == 1 then p_lo + 1 else p_lo + 2
      checkP6Loop (p_hi - q0 + 1) q0 p_hi U L

private lemma false_of_checkP6 {m A5 SA5 prev_p p6 U L : ℕ}
    (hm_gt : SCALE < m ^ 2) (hprev : 2 ≤ prev_p)
    (hp6 : p6.Prime) (hp6_odd : p6 % 2 = 1) (h56 : prev_p < p6)
    (he6_1 : 1 ≤ m.factorization p6) (he6_ok : eAllowed p6 (m.factorization p6) = true)
    (hU5 : SA5 * SCALE ≤ U * A5) (hL5 : L * A5 ≤ SA5 * SCALE)
    (hm2 : m ^ 2 = A5 * p6 ^ (2 * m.factorization p6))
    (hsig : sigma 1 (m ^ 2) = SA5 * sigma 1 (p6 ^ (2 * m.factorization p6)))
    (heq : 26 * (sigma 1 (m ^ 2) - m ^ 2) = m ^ 2 - 1)
    (hchk : checkP6 prev_p U L = true) : False := by
  unfold checkP6 at hchk
  have hp6_ge3 : 3 ≤ p6 := by omega
  have hsig_p6_ge : p6 ^ (2 * m.factorization p6) ≤ sigma 1 (p6 ^ (2 * m.factorization p6)) :=
    le_sigma_self _ (pow_ne_zero _ hp6.ne_zero)
  have hU6_gen := ubStep_spec hU5 (sigma_prime_pow_mul_sub_le p6 (2 * m.factorization p6) hp6)
    (by omega)
  rw [← hm2, ← hsig] at hU6_gen
  by_cases hL5bad : 27 * SCALE ≤ 26 * L
  · have hL6_triv : L * m ^ 2 ≤ sigma 1 (m ^ 2) * SCALE := by
      rw [hsig, hm2]
      calc L * (A5 * p6 ^ (2 * m.factorization p6))
          = (L * A5) * p6 ^ (2 * m.factorization p6) := by ring
        _ ≤ (SA5 * SCALE) * sigma 1 (p6 ^ (2 * m.factorization p6)) :=
            Nat.mul_le_mul hL5 hsig_p6_ge
        _ = (SA5 * sigma 1 (p6 ^ (2 * m.factorization p6))) * SCALE := by ring
    exact false_of_bounds hm_gt hU6_gen hL6_triv heq (Or.inl hL5bad)
  rw [if_neg hL5bad] at hchk
  by_cases hU5bad : 27 * SCALE ≤ 26 * U
  · rw [if_pos hU5bad] at hchk; simp at hchk
  rw [if_neg hU5bad] at hchk
  dsimp only at hchk
  set p_hi := findHi U (max (prev_p + 1) (27 * SCALE / (27 * SCALE - 26 * U))) 8
  set p_lo := findLo L prev_p (max prev_p (26 * L / (27 * SCALE - 26 * L))) 8
  have hphi_ge : prev_p + 1 ≤ p_hi := by
    have haux : ∀ (U q f : ℕ), q ≤ findHi U q f := by
      intro U q f
      induction f generalizing q with
      | zero => exact le_rfl
      | succ f ih =>
        unfold findHi; split_ifs
        · exact le_rfl
        · exact le_trans (Nat.le_succ q) (ih (q + 1))
    exact le_trans (le_max_left _ _) (haux _ _ _)
  have hplo_ge : prev_p ≤ p_lo := by
    have haux : ∀ (L prev q f : ℕ), prev ≤ q → prev ≤ findLo L prev q f := by
      intro L prev q f hle
      induction f generalizing q with
      | zero => exact hle
      | succ f ih =>
        unfold findLo; split_ifs with h1 h2
        · exact le_rfl
        · exact hle
        · exact ih (q - 1) (by omega)
    exact haux _ _ _ _ (le_max_left _ _)
  by_cases hphi_ok : 26 * ubStep U p_hi (p_hi - 1) < 27 * SCALE
  · have h1 : (!decide (26 * ubStep U p_hi (p_hi - 1) < 27 * SCALE)) = false := by simp [hphi_ok]
    rw [h1] at hchk; simp only [Bool.false_eq_true, ↓reduceIte] at hchk
    by_cases hplo_bad : (decide (p_lo > prev_p) && !decide (27 * SCALE ≤ 26 * lbStep L (p_lo * p_lo + p_lo + 1) (p_lo * p_lo))) = true
    · rw [if_pos hplo_bad] at hchk; simp at hchk
    rw [if_neg hplo_bad] at hchk
    have hplo_impl : prev_p < p_lo → 27 * SCALE ≤ 26 * lbStep L (p_lo * p_lo + p_lo + 1) (p_lo * p_lo) := by
      intro hgt
      by_contra hnot
      apply hplo_bad
      simp [hgt, hnot]
    rcases le_or_gt p_hi p6 with hge_hi | hlt_hi
    · have hU6 := ubStep_spec hU5
        (sigma_prime_pow_mul_sub_le_of_ge (k := 2 * m.factorization p6) hp6 (by omega) hge_hi) (by omega)
      have hL6 := lbStep_spec hL5 (sigmaPow_mono_le hp6 he6_1) (pow_pos hp6.pos _)
      rw [← hm2, ← hsig] at hU6 hL6
      exact false_of_bounds hm_gt hU6 hL6 heq (Or.inr hphi_ok)
    · rcases le_or_gt p6 p_lo with hle_lo | hgt_lo
      · have hplo_ok := hplo_impl (by omega)
        have hL6 := lbStep_spec hL5 (sigma_prime_pow_lower_of_le hp6 he6_1 hle_lo)
          (Nat.mul_pos (by omega) (by omega))
        rw [← hm2, ← hsig] at hL6
        exact false_of_bounds hm_gt hU6_gen hL6 heq (Or.inl hplo_ok)
      · have hngap : ¬ (p_lo + 1 ≥ p_hi) := by omega
        rw [if_neg hngap] at hchk
        set q0 := if (p_lo + 1) % 2 == 1 then p_lo + 1 else p_lo + 2
        have hq0_odd : q0 % 2 = 1 := by
          simp only [q0]; split_ifs with h
          · simpa using h
          · simp at h; omega
        have hq0_le : q0 ≤ p6 := by
          simp only [q0]; split_ifs with h
          · omega
          · simp at h; omega
        have hAt := checkP6Loop_sound hchk hq0_odd hp6_odd hq0_le hlt_hi
          (isPrimeOdd_of_prime hp6 hp6_ge3 hp6_odd)
        exact false_of_checkP6At hm_gt hp6 (nextAllowed_le he6_1 he6_ok) he6_ok
          hU5 hL5 hm2 hsig heq hAt
  · have h1 : (!decide (26 * ubStep U p_hi (p_hi - 1) < 27 * SCALE)) = true := by simp [hphi_ok]
    rw [h1] at hchk; simp at hchk

-- p5 loop with recursive exponent splitting!
private def ubPow (U p : ℕ) : ℕ → ℕ
  | 0 => U
  | k + 1 => ubPow (ubStep U p (p - 1)) p k

private def checkP5At (p : ℕ) : ℕ → ℕ → ℕ → ℕ → Bool
  | 0, _, _, _ => false
  | f + 1, ec, U, L =>
    let sp := sigmaPow p ec
    let den := p ^ (2 * ec)
    let U_gen := ubStep U p (p - 1)
    let L_ge := lbStep L sp den
    if checkP6 p U_gen L_ge then true
    else
      checkP6 p (ubStep U sp den) L_ge &&
      checkP5At p f (nextAllowed p (ec + 1)) U L

private lemma false_of_checkP5At {m A4 SA4 p5 p6 fuel ec U L : ℕ}
    (hm_gt : SCALE < m ^ 2) (hp5 : p5.Prime) (hp6 : p6.Prime)
    (hp6_odd : p6 % 2 = 1) (h56 : p5 < p6)
    (he5_ge : ec ≤ m.factorization p5) (he5_ok : eAllowed p5 (m.factorization p5) = true)
    (he6_1 : 1 ≤ m.factorization p6) (he6_ok : eAllowed p6 (m.factorization p6) = true)
    (hU4 : SA4 * SCALE ≤ U * A4) (hL4 : L * A4 ≤ SA4 * SCALE)
    (hm2 : m ^ 2 = A4 * p5 ^ (2 * m.factorization p5) * p6 ^ (2 * m.factorization p6))
    (hsig : sigma 1 (m ^ 2) = SA4 * sigma 1 (p5 ^ (2 * m.factorization p5)) *
      sigma 1 (p6 ^ (2 * m.factorization p6)))
    (heq : 26 * (sigma 1 (m ^ 2) - m ^ 2) = m ^ 2 - 1)
    (hchk : checkP5At p5 fuel ec U L = true) : False := by
  induction fuel generalizing ec with
  | zero => simp [checkP5At] at hchk
  | succ f ih =>
    simp only [checkP5At] at hchk
    have hden_pos : 0 < p5 ^ (2 * ec) := pow_pos hp5.pos _
    have hL5 := lbStep_spec hL4 (sigmaPow_mono_le hp5 he5_ge) hden_pos
    split_ifs at hchk with hgen
    · have hU5 := ubStep_spec hU4 (sigma_prime_pow_mul_sub_le p5 (2 * m.factorization p5) hp5)
        (by have := hp5.two_le; omega)
      exact false_of_checkP6 hm_gt hp5.two_le hp6 hp6_odd h56 he6_1 he6_ok hU5 hL5 hm2 hsig heq hgen
    · simp only [Bool.and_eq_true] at hchk
      rcases eq_or_lt_of_le he5_ge with he_eq | hgt
      · have hsp : sigma 1 (p5 ^ (2 * m.factorization p5)) * p5 ^ (2 * ec) ≤ sigmaPow p5 ec * p5 ^ (2 * m.factorization p5) := by
          rw [← he_eq, sigmaPow_eq p5 ec hp5]
        have hU5 := ubStep_spec hU4 hsp hden_pos
        exact false_of_checkP6 hm_gt hp5.two_le hp6 hp6_odd h56 he6_1 he6_ok
          hU5 hL5 hm2 hsig heq hchk.1
      · exact ih (nextAllowed_le hgt he5_ok) hchk.2

private def checkP5Loop : ℕ → ℕ → ℕ → ℕ → ℕ → Bool
  | 0, _, _, _, _ => false
  | f + 1, p, p_hi, U, L =>
    if p ≥ p_hi then true
    else if !isPrimeOdd p then checkP5Loop f (p + 2) p_hi U L
    else checkP5At p 3 (nextAllowed p 1) U L && checkP5Loop f (p + 2) p_hi U L

private lemma checkP5Loop_sound {fuel p p_hi U L p5 : ℕ}
    (hchk : checkP5Loop fuel p p_hi U L = true) (hp_odd : p % 2 = 1) (hp5_odd : p5 % 2 = 1)
    (hpp : p ≤ p5) (hp5_lt : p5 < p_hi) (hp5_pr : isPrimeOdd p5 = true) :
    checkP5At p5 3 (nextAllowed p5 1) U L = true := by
  induction fuel generalizing p with
  | zero => simp [checkP5Loop] at hchk
  | succ f ih =>
    unfold checkP5Loop at hchk
    split_ifs at hchk with hge hnp
    · omega
    · rcases eq_or_lt_of_le hpp with rfl | hlt
      · simp [hp5_pr] at hnp
      · exact ih hchk (by omega) (by omega)
    · simp only [Bool.and_eq_true] at hchk
      rcases eq_or_lt_of_le hpp with rfl | hlt
      · exact hchk.1
      · exact ih hchk.2 (by omega) (by omega)

private def findHiK (k U q : ℕ) : ℕ → ℕ
  | 0 => q
  | f + 1 => if 26 * ubPow U q k < 27 * SCALE then q else findHiK k U (q + 2) f

private def checkP5 (prev_p U L : ℕ) : Bool :=
  if 27 * SCALE ≤ 26 * L then true
  else if 27 * SCALE ≤ 26 * U then false
  else
    let D_u := 27 * SCALE - 26 * U
    let p_hi0 := max (prev_p + 2) ((54 * SCALE) / D_u + 2)
    let p_hi := findHiK 2 U (if p_hi0 % 2 == 1 then p_hi0 else p_hi0 + 1) 20
    if !(26 * ubPow U p_hi 2 < 27 * SCALE) then false
    else
      let p0 := if (prev_p + 1) % 2 == 1 then prev_p + 1 else prev_p + 2
      checkP5Loop (p_hi - p0 + 1) p0 p_hi U L

private lemma false_of_checkP5 {m A4 SA4 prev_p p5 p6 U L : ℕ}
    (hm_gt : SCALE < m ^ 2) (hprev : 2 ≤ prev_p)
    (hp5 : p5.Prime) (hp6 : p6.Prime) (hp5_odd : p5 % 2 = 1) (hp6_odd : p6 % 2 = 1)
    (h45 : prev_p < p5) (h56 : p5 < p6)
    (he5_1 : 1 ≤ m.factorization p5) (he5_ok : eAllowed p5 (m.factorization p5) = true)
    (he6_1 : 1 ≤ m.factorization p6) (he6_ok : eAllowed p6 (m.factorization p6) = true)
    (hU4 : SA4 * SCALE ≤ U * A4) (hL4 : L * A4 ≤ SA4 * SCALE)
    (hm2 : m ^ 2 = A4 * p5 ^ (2 * m.factorization p5) * p6 ^ (2 * m.factorization p6))
    (hsig : sigma 1 (m ^ 2) = SA4 * sigma 1 (p5 ^ (2 * m.factorization p5)) *
      sigma 1 (p6 ^ (2 * m.factorization p6)))
    (heq : 26 * (sigma 1 (m ^ 2) - m ^ 2) = m ^ 2 - 1)
    (hchk : checkP5 prev_p U L = true) : False := by
  unfold checkP5 at hchk
  have hsig5 := le_sigma_self (p5 ^ (2 * m.factorization p5)) (pow_ne_zero _ hp5.ne_zero)
  have hsig6 := le_sigma_self (p6 ^ (2 * m.factorization p6)) (pow_ne_zero _ hp6.ne_zero)
  have hU5_gen := ubStep_spec hU4 (sigma_prime_pow_mul_sub_le p5 (2 * m.factorization p5) hp5)
    (by have := hp5.two_le; omega)
  have hU6_gen := ubStep_spec hU5_gen (sigma_prime_pow_mul_sub_le p6 (2 * m.factorization p6) hp6)
    (by have := hp6.two_le; omega)
  rw [← hm2, ← hsig] at hU6_gen
  by_cases hL4bad : 27 * SCALE ≤ 26 * L
  · have hL6_triv : L * m ^ 2 ≤ sigma 1 (m ^ 2) * SCALE := by
      rw [hsig, hm2]
      calc L * (A4 * p5 ^ (2 * m.factorization p5) * p6 ^ (2 * m.factorization p6))
          = (L * A4) * (p5 ^ (2 * m.factorization p5) * p6 ^ (2 * m.factorization p6)) := by ring
        _ ≤ (SA4 * SCALE) * (sigma 1 (p5 ^ (2 * m.factorization p5)) *
              sigma 1 (p6 ^ (2 * m.factorization p6))) :=
            Nat.mul_le_mul hL4 (Nat.mul_le_mul hsig5 hsig6)
        _ = (SA4 * sigma 1 (p5 ^ (2 * m.factorization p5)) *
              sigma 1 (p6 ^ (2 * m.factorization p6))) * SCALE := by ring
    exact false_of_bounds hm_gt hU6_gen hL6_triv heq (Or.inl hL4bad)
  rw [if_neg hL4bad] at hchk
  by_cases hU4bad : 27 * SCALE ≤ 26 * U
  · rw [if_pos hU4bad] at hchk; simp at hchk
  rw [if_neg hU4bad] at hchk
  dsimp only at hchk
  set p_hi0 := max (prev_p + 2) (54 * SCALE / (27 * SCALE - 26 * U) + 2)
  set p_hi := findHiK 2 U (if p_hi0 % 2 == 1 then p_hi0 else p_hi0 + 1) 20
  have hphi_ge : 2 ≤ p_hi := by
    have haux : ∀ (k U q f : ℕ), q ≤ findHiK k U q f := by
      intro k U q f
      induction f generalizing q with
      | zero => exact le_rfl
      | succ f ih =>
        unfold findHiK; split_ifs
        · exact le_rfl
        · exact le_trans (by omega) (ih (q + 2))
    have h1 : prev_p + 2 ≤ p_hi0 := le_max_left _ _
    have h2 : p_hi0 ≤ (if p_hi0 % 2 == 1 then p_hi0 else p_hi0 + 1) := by split_ifs <;> omega
    exact le_trans (by omega) (le_trans h2 (haux _ _ _ _))
  by_cases hphi_ok : 26 * ubPow U p_hi 2 < 27 * SCALE
  · have h1 : (!decide (26 * ubPow U p_hi 2 < 27 * SCALE)) = false := by simp [hphi_ok]
    rw [h1] at hchk; simp only [Bool.false_eq_true, ↓reduceIte] at hchk
    rcases le_or_gt p_hi p5 with hge_hi | hlt_hi
    · have hU5 := ubStep_spec hU4
        (sigma_prime_pow_mul_sub_le_of_ge (k := 2 * m.factorization p5) hp5 hphi_ge hge_hi) (by omega)
      have hU6 := ubStep_spec hU5
        (sigma_prime_pow_mul_sub_le_of_ge (k := 2 * m.factorization p6) hp6 hphi_ge (le_trans hge_hi (le_of_lt h56))) (by omega)
      have hL5 := lbStep_spec hL4 (sigmaPow_mono_le hp5 he5_1) (pow_pos hp5.pos _)
      have hL6 := lbStep_spec hL5 (sigmaPow_mono_le hp6 he6_1) (pow_pos hp6.pos _)
      rw [← hm2, ← hsig] at hU6 hL6
      exact false_of_bounds hm_gt hU6 hL6 heq (Or.inr hphi_ok)
    · set p0 := if (prev_p + 1) % 2 == 1 then prev_p + 1 else prev_p + 2
      have hp0_odd : p0 % 2 = 1 := by
        simp only [p0]; split_ifs with h
        · simpa using h
        · simp at h; omega
      have hp0_le : p0 ≤ p5 := by
        simp only [p0]; split_ifs with h
        · omega
        · simp at h; omega
      have hp5_ge3 : 3 ≤ p5 := by omega
      have hAt := checkP5Loop_sound hchk hp0_odd hp5_odd hp0_le hlt_hi
        (isPrimeOdd_of_prime hp5 hp5_ge3 hp5_odd)
      exact false_of_checkP5At hm_gt hp5 hp6 hp6_odd h56
        (nextAllowed_le he5_1 he5_ok) he5_ok he6_1 he6_ok hU4 hL4 hm2 hsig heq hAt
  · have h1 : (!decide (26 * ubPow U p_hi 2 < 27 * SCALE)) = true := by simp [hphi_ok]
    rw [h1] at hchk; simp at hchk

-- p4 loop with recursive exponent splitting!
private def checkP4At (p : ℕ) : ℕ → ℕ → ℕ → ℕ → Bool
  | 0, _, _, _ => false
  | f + 1, ec, U, L =>
    let sp := sigmaPow p ec
    let den := p ^ (2 * ec)
    let U_gen := ubStep U p (p - 1)
    let L_ge := lbStep L sp den
    if checkP5 p U_gen L_ge then true
    else
      checkP5 p (ubStep U sp den) L_ge &&
      checkP4At p f (nextAllowed p (ec + 1)) U L

private lemma false_of_checkP4At {m A3 SA3 p4 p5 p6 fuel ec U L : ℕ}
    (hm_gt : SCALE < m ^ 2) (hp4 : p4.Prime) (hp5 : p5.Prime) (hp6 : p6.Prime)
    (hp5_odd : p5 % 2 = 1) (hp6_odd : p6 % 2 = 1) (h45 : p4 < p5) (h56 : p5 < p6)
    (he4_ge : ec ≤ m.factorization p4) (he4_ok : eAllowed p4 (m.factorization p4) = true)
    (he5_1 : 1 ≤ m.factorization p5) (he5_ok : eAllowed p5 (m.factorization p5) = true)
    (he6_1 : 1 ≤ m.factorization p6) (he6_ok : eAllowed p6 (m.factorization p6) = true)
    (hU3 : SA3 * SCALE ≤ U * A3) (hL3 : L * A3 ≤ SA3 * SCALE)
    (hm2 : m ^ 2 = A3 * p4 ^ (2 * m.factorization p4) * p5 ^ (2 * m.factorization p5) *
      p6 ^ (2 * m.factorization p6))
    (hsig : sigma 1 (m ^ 2) = SA3 * sigma 1 (p4 ^ (2 * m.factorization p4)) *
      sigma 1 (p5 ^ (2 * m.factorization p5)) * sigma 1 (p6 ^ (2 * m.factorization p6)))
    (heq : 26 * (sigma 1 (m ^ 2) - m ^ 2) = m ^ 2 - 1)
    (hchk : checkP4At p4 fuel ec U L = true) : False := by
  induction fuel generalizing ec with
  | zero => simp [checkP4At] at hchk
  | succ f ih =>
    simp only [checkP4At] at hchk
    have hden_pos : 0 < p4 ^ (2 * ec) := pow_pos hp4.pos _
    have hL4 := lbStep_spec hL3 (sigmaPow_mono_le hp4 he4_ge) hden_pos
    split_ifs at hchk with hgen
    · have hU4 := ubStep_spec hU3 (sigma_prime_pow_mul_sub_le p4 (2 * m.factorization p4) hp4)
        (by have := hp4.two_le; omega)
      exact false_of_checkP5 hm_gt hp4.two_le hp5 hp6 hp5_odd hp6_odd h45 h56
        he5_1 he5_ok he6_1 he6_ok hU4 hL4 hm2 hsig heq hgen
    · simp only [Bool.and_eq_true] at hchk
      rcases eq_or_lt_of_le he4_ge with he_eq | hgt
      · have hsp : sigma 1 (p4 ^ (2 * m.factorization p4)) * p4 ^ (2 * ec) ≤ sigmaPow p4 ec * p4 ^ (2 * m.factorization p4) := by
          rw [← he_eq, sigmaPow_eq p4 ec hp4]
        have hU4 := ubStep_spec hU3 hsp hden_pos
        exact false_of_checkP5 hm_gt hp4.two_le hp5 hp6 hp5_odd hp6_odd h45 h56
          he5_1 he5_ok he6_1 he6_ok hU4 hL4 hm2 hsig heq hchk.1
      · exact ih (nextAllowed_le hgt he4_ok) hchk.2

private def checkP4Loop : ℕ → ℕ → ℕ → ℕ → ℕ → Bool
  | 0, _, _, _, _ => false
  | f + 1, p, p_hi, U, L =>
    if p ≥ p_hi then true
    else if !isPrimeOdd p then checkP4Loop f (p + 2) p_hi U L
    else checkP4At p 3 (nextAllowed p 1) U L && checkP4Loop f (p + 2) p_hi U L

private lemma checkP4Loop_sound {fuel p p_hi U L p4 : ℕ}
    (hchk : checkP4Loop fuel p p_hi U L = true) (hp_odd : p % 2 = 1) (hp4_odd : p4 % 2 = 1)
    (hpp : p ≤ p4) (hp4_lt : p4 < p_hi) (hp4_pr : isPrimeOdd p4 = true) :
    checkP4At p4 3 (nextAllowed p4 1) U L = true := by
  induction fuel generalizing p with
  | zero => simp [checkP4Loop] at hchk
  | succ f ih =>
    unfold checkP4Loop at hchk
    split_ifs at hchk with hge hnp
    · omega
    · rcases eq_or_lt_of_le hpp with rfl | hlt
      · simp [hp4_pr] at hnp
      · exact ih hchk (by omega) (by omega)
    · simp only [Bool.and_eq_true] at hchk
      rcases eq_or_lt_of_le hpp with rfl | hlt
      · exact hchk.1
      · exact ih hchk.2 (by omega) (by omega)

private def checkP4 (prev_p U L : ℕ) : Bool :=
  if 27 * SCALE ≤ 26 * L then true
  else if 27 * SCALE ≤ 26 * U then false
  else
    let D_u := 27 * SCALE - 26 * U
    let p_hi0 := max (prev_p + 2) ((81 * SCALE) / D_u + 2)
    let p_hi := findHiK 3 U (if p_hi0 % 2 == 1 then p_hi0 else p_hi0 + 1) 20
    if !(26 * ubPow U p_hi 3 < 27 * SCALE) then false
    else
      let p0 := if (prev_p + 1) % 2 == 1 then prev_p + 1 else prev_p + 2
      checkP4Loop (p_hi - p0 + 1) p0 p_hi U L

private lemma false_of_checkP4 {m A3 SA3 prev_p p4 p5 p6 U L : ℕ}
    (hm_gt : SCALE < m ^ 2) (hprev : 2 ≤ prev_p)
    (hp4 : p4.Prime) (hp5 : p5.Prime) (hp6 : p6.Prime)
    (hp4_odd : p4 % 2 = 1) (hp5_odd : p5 % 2 = 1) (hp6_odd : p6 % 2 = 1)
    (h34 : prev_p < p4) (h45 : p4 < p5) (h56 : p5 < p6)
    (he4_1 : 1 ≤ m.factorization p4) (he4_ok : eAllowed p4 (m.factorization p4) = true)
    (he5_1 : 1 ≤ m.factorization p5) (he5_ok : eAllowed p5 (m.factorization p5) = true)
    (he6_1 : 1 ≤ m.factorization p6) (he6_ok : eAllowed p6 (m.factorization p6) = true)
    (hU3 : SA3 * SCALE ≤ U * A3) (hL3 : L * A3 ≤ SA3 * SCALE)
    (hm2 : m ^ 2 = A3 * p4 ^ (2 * m.factorization p4) * p5 ^ (2 * m.factorization p5) *
      p6 ^ (2 * m.factorization p6))
    (hsig : sigma 1 (m ^ 2) = SA3 * sigma 1 (p4 ^ (2 * m.factorization p4)) *
      sigma 1 (p5 ^ (2 * m.factorization p5)) * sigma 1 (p6 ^ (2 * m.factorization p6)))
    (heq : 26 * (sigma 1 (m ^ 2) - m ^ 2) = m ^ 2 - 1)
    (hchk : checkP4 prev_p U L = true) : False := by
  unfold checkP4 at hchk
  have hsig4 := le_sigma_self (p4 ^ (2 * m.factorization p4)) (pow_ne_zero _ hp4.ne_zero)
  have hsig5 := le_sigma_self (p5 ^ (2 * m.factorization p5)) (pow_ne_zero _ hp5.ne_zero)
  have hsig6 := le_sigma_self (p6 ^ (2 * m.factorization p6)) (pow_ne_zero _ hp6.ne_zero)
  have hU4_gen := ubStep_spec hU3 (sigma_prime_pow_mul_sub_le p4 (2 * m.factorization p4) hp4)
    (by have := hp4.two_le; omega)
  have hU5_gen := ubStep_spec hU4_gen (sigma_prime_pow_mul_sub_le p5 (2 * m.factorization p5) hp5)
    (by have := hp5.two_le; omega)
  have hU6_gen := ubStep_spec hU5_gen (sigma_prime_pow_mul_sub_le p6 (2 * m.factorization p6) hp6)
    (by have := hp6.two_le; omega)
  rw [← hm2, ← hsig] at hU6_gen
  by_cases hL3bad : 27 * SCALE ≤ 26 * L
  · have hL6_triv : L * m ^ 2 ≤ sigma 1 (m ^ 2) * SCALE := by
      rw [hsig, hm2]
      calc L * (A3 * p4 ^ (2 * m.factorization p4) * p5 ^ (2 * m.factorization p5) *
              p6 ^ (2 * m.factorization p6))
          = (L * A3) * (p4 ^ (2 * m.factorization p4) * p5 ^ (2 * m.factorization p5) *
              p6 ^ (2 * m.factorization p6)) := by ring
        _ ≤ (SA3 * SCALE) * (sigma 1 (p4 ^ (2 * m.factorization p4)) *
              sigma 1 (p5 ^ (2 * m.factorization p5)) *
              sigma 1 (p6 ^ (2 * m.factorization p6))) :=
            Nat.mul_le_mul hL3 (Nat.mul_le_mul (Nat.mul_le_mul hsig4 hsig5) hsig6)
        _ = (SA3 * sigma 1 (p4 ^ (2 * m.factorization p4)) *
              sigma 1 (p5 ^ (2 * m.factorization p5)) *
              sigma 1 (p6 ^ (2 * m.factorization p6))) * SCALE := by ring
    exact false_of_bounds hm_gt hU6_gen hL6_triv heq (Or.inl hL3bad)
  rw [if_neg hL3bad] at hchk
  by_cases hU3bad : 27 * SCALE ≤ 26 * U
  · rw [if_pos hU3bad] at hchk; simp at hchk
  rw [if_neg hU3bad] at hchk
  dsimp only at hchk
  set p_hi0 := max (prev_p + 2) (81 * SCALE / (27 * SCALE - 26 * U) + 2)
  set p_hi := findHiK 3 U (if p_hi0 % 2 == 1 then p_hi0 else p_hi0 + 1) 20
  have hphi_ge : 2 ≤ p_hi := by
    have haux : ∀ (k U q f : ℕ), q ≤ findHiK k U q f := by
      intro k U q f
      induction f generalizing q with
      | zero => exact le_rfl
      | succ f ih =>
        unfold findHiK; split_ifs
        · exact le_rfl
        · exact le_trans (by omega) (ih (q + 2))
    have h1 : prev_p + 2 ≤ p_hi0 := le_max_left _ _
    have h2 : p_hi0 ≤ (if p_hi0 % 2 == 1 then p_hi0 else p_hi0 + 1) := by split_ifs <;> omega
    exact le_trans (by omega) (le_trans h2 (haux _ _ _ _))
  by_cases hphi_ok : 26 * ubPow U p_hi 3 < 27 * SCALE
  · have h1 : (!decide (26 * ubPow U p_hi 3 < 27 * SCALE)) = false := by simp [hphi_ok]
    rw [h1] at hchk; simp only [Bool.false_eq_true, ↓reduceIte] at hchk
    rcases le_or_gt p_hi p4 with hge_hi | hlt_hi
    · have hU4 := ubStep_spec hU3
        (sigma_prime_pow_mul_sub_le_of_ge (k := 2 * m.factorization p4) hp4 hphi_ge hge_hi) (by omega)
      have hU5 := ubStep_spec hU4
        (sigma_prime_pow_mul_sub_le_of_ge (k := 2 * m.factorization p5) hp5 hphi_ge (le_trans hge_hi (le_of_lt h45))) (by omega)
      have hU6 := ubStep_spec hU5
        (sigma_prime_pow_mul_sub_le_of_ge (k := 2 * m.factorization p6) hp6 hphi_ge
          (le_trans hge_hi (le_of_lt (lt_trans h45 h56)))) (by omega)
      have hL4 := lbStep_spec hL3 (sigmaPow_mono_le hp4 he4_1) (pow_pos hp4.pos _)
      have hL5 := lbStep_spec hL4 (sigmaPow_mono_le hp5 he5_1) (pow_pos hp5.pos _)
      have hL6 := lbStep_spec hL5 (sigmaPow_mono_le hp6 he6_1) (pow_pos hp6.pos _)
      rw [← hm2, ← hsig] at hU6 hL6
      exact false_of_bounds hm_gt hU6 hL6 heq (Or.inr hphi_ok)
    · set p0 := if (prev_p + 1) % 2 == 1 then prev_p + 1 else prev_p + 2
      have hp0_odd : p0 % 2 = 1 := by
        simp only [p0]; split_ifs with h
        · simpa using h
        · simp at h; omega
      have hp0_le : p0 ≤ p4 := by
        simp only [p0]; split_ifs with h
        · omega
        · simp at h; omega
      have hp4_ge3 : 3 ≤ p4 := by omega
      have hAt := checkP4Loop_sound hchk hp0_odd hp4_odd hp0_le hlt_hi
        (isPrimeOdd_of_prime hp4 hp4_ge3 hp4_odd)
      exact false_of_checkP4At hm_gt hp4 hp5 hp6 hp5_odd hp6_odd h45 h56
        (nextAllowed_le he4_1 he4_ok) he4_ok he5_1 he5_ok he6_1 he6_ok hU3 hL3 hm2 hsig heq hAt
  · have h1 : (!decide (26 * ubPow U p_hi 3 < 27 * SCALE)) = true := by simp [hphi_ok]
    rw [h1] at hchk; simp at hchk

-- p3At / p3 loop for (p1, p2) or (p1, p2, p3 in [a, b]) leaves!
private def checkP3At (p : ℕ) : ℕ → ℕ → ℕ → ℕ → Bool
  | 0, _, _, _ => false
  | f + 1, ec, U, L =>
    let sp := sigmaPow p ec
    let den := p ^ (2 * ec)
    let U_gen := ubStep U p (p - 1)
    let L_ge := lbStep L sp den
    if checkP4 p U_gen L_ge then true
    else
      checkP4 p (ubStep U sp den) L_ge &&
      checkP3At p f (nextAllowed p (ec + 1)) U L

private lemma false_of_checkP3At {m A2 SA2 p3 p4 p5 p6 fuel ec U L : ℕ}
    (hm_gt : SCALE < m ^ 2) (hp3 : p3.Prime) (hp4 : p4.Prime) (hp5 : p5.Prime) (hp6 : p6.Prime)
    (hp4_odd : p4 % 2 = 1) (hp5_odd : p5 % 2 = 1) (hp6_odd : p6 % 2 = 1)
    (h34 : p3 < p4) (h45 : p4 < p5) (h56 : p5 < p6)
    (he3_ge : ec ≤ m.factorization p3) (he3_ok : eAllowed p3 (m.factorization p3) = true)
    (he4_1 : 1 ≤ m.factorization p4) (he4_ok : eAllowed p4 (m.factorization p4) = true)
    (he5_1 : 1 ≤ m.factorization p5) (he5_ok : eAllowed p5 (m.factorization p5) = true)
    (he6_1 : 1 ≤ m.factorization p6) (he6_ok : eAllowed p6 (m.factorization p6) = true)
    (hU2 : SA2 * SCALE ≤ U * A2) (hL2 : L * A2 ≤ SA2 * SCALE)
    (hm2 : m ^ 2 = A2 * p3 ^ (2 * m.factorization p3) * p4 ^ (2 * m.factorization p4) *
      p5 ^ (2 * m.factorization p5) * p6 ^ (2 * m.factorization p6))
    (hsig : sigma 1 (m ^ 2) = SA2 * sigma 1 (p3 ^ (2 * m.factorization p3)) *
      sigma 1 (p4 ^ (2 * m.factorization p4)) * sigma 1 (p5 ^ (2 * m.factorization p5)) *
      sigma 1 (p6 ^ (2 * m.factorization p6)))
    (heq : 26 * (sigma 1 (m ^ 2) - m ^ 2) = m ^ 2 - 1)
    (hchk : checkP3At p3 fuel ec U L = true) : False := by
  induction fuel generalizing ec with
  | zero => simp [checkP3At] at hchk
  | succ f ih =>
    simp only [checkP3At] at hchk
    have hden_pos : 0 < p3 ^ (2 * ec) := pow_pos hp3.pos _
    have hL3 := lbStep_spec hL2 (sigmaPow_mono_le hp3 he3_ge) hden_pos
    split_ifs at hchk with hgen
    · have hU3 := ubStep_spec hU2 (sigma_prime_pow_mul_sub_le p3 (2 * m.factorization p3) hp3)
        (by have := hp3.two_le; omega)
      exact false_of_checkP4 hm_gt hp3.two_le hp4 hp5 hp6 hp4_odd hp5_odd hp6_odd h34 h45 h56
        he4_1 he4_ok he5_1 he5_ok he6_1 he6_ok hU3 hL3 hm2 hsig heq hgen
    · simp only [Bool.and_eq_true] at hchk
      rcases eq_or_lt_of_le he3_ge with he_eq | hgt
      · have hsp : sigma 1 (p3 ^ (2 * m.factorization p3)) * p3 ^ (2 * ec) ≤ sigmaPow p3 ec * p3 ^ (2 * m.factorization p3) := by
          rw [← he_eq, sigmaPow_eq p3 ec hp3]
        have hU3 := ubStep_spec hU2 hsp hden_pos
        exact false_of_checkP4 hm_gt hp3.two_le hp4 hp5 hp6 hp4_odd hp5_odd hp6_odd h34 h45 h56
          he4_1 he4_ok he5_1 he5_ok he6_1 he6_ok hU3 hL3 hm2 hsig heq hchk.1
      · exact ih (nextAllowed_le hgt he3_ok) hchk.2

private def checkP3Loop : ℕ → ℕ → ℕ → ℕ → ℕ → Bool
  | 0, _, _, _, _ => false
  | f + 1, p, p_hi, U, L =>
    if p ≥ p_hi then true
    else if !isPrimeOdd p then checkP3Loop f (p + 2) p_hi U L
    else checkP3At p 3 (nextAllowed p 1) U L && checkP3Loop f (p + 2) p_hi U L

private lemma checkP3Loop_sound {fuel p p_hi U L p3 : ℕ}
    (hchk : checkP3Loop fuel p p_hi U L = true) (hp_odd : p % 2 = 1) (hp3_odd : p3 % 2 = 1)
    (hpp : p ≤ p3) (hp3_lt : p3 < p_hi) (hp3_pr : isPrimeOdd p3 = true) :
    checkP3At p3 3 (nextAllowed p3 1) U L = true := by
  induction fuel generalizing p with
  | zero => simp [checkP3Loop] at hchk
  | succ f ih =>
    unfold checkP3Loop at hchk
    split_ifs at hchk with hge hnp
    · omega
    · rcases eq_or_lt_of_le hpp with rfl | hlt
      · simp [hp3_pr] at hnp
      · exact ih hchk (by omega) (by omega)
    · simp only [Bool.and_eq_true] at hchk
      rcases eq_or_lt_of_le hpp with rfl | hlt
      · exact hchk.1
      · exact ih hchk.2 (by omega) (by omega)

private def checkP3 (prev_p U L : ℕ) : Bool :=
  if 27 * SCALE ≤ 26 * L then true
  else if 27 * SCALE ≤ 26 * U then false
  else
    let D_u := 27 * SCALE - 26 * U
    let p_hi0 := max (prev_p + 2) ((108 * SCALE) / D_u + 2)
    let p_hi := findHiK 4 U (if p_hi0 % 2 == 1 then p_hi0 else p_hi0 + 1) 20
    if !(26 * ubPow U p_hi 4 < 27 * SCALE) then false
    else
      let p0 := if (prev_p + 1) % 2 == 1 then prev_p + 1 else prev_p + 2
      checkP3Loop (p_hi - p0 + 1) p0 p_hi U L

private lemma false_of_checkP3 {m A2 SA2 prev_p p3 p4 p5 p6 U L : ℕ}
    (hm_gt : SCALE < m ^ 2) (hprev : 2 ≤ prev_p)
    (hp3 : p3.Prime) (hp4 : p4.Prime) (hp5 : p5.Prime) (hp6 : p6.Prime)
    (hp3_odd : p3 % 2 = 1) (hp4_odd : p4 % 2 = 1) (hp5_odd : p5 % 2 = 1) (hp6_odd : p6 % 2 = 1)
    (h23 : prev_p < p3) (h34 : p3 < p4) (h45 : p4 < p5) (h56 : p5 < p6)
    (he3_1 : 1 ≤ m.factorization p3) (he3_ok : eAllowed p3 (m.factorization p3) = true)
    (he4_1 : 1 ≤ m.factorization p4) (he4_ok : eAllowed p4 (m.factorization p4) = true)
    (he5_1 : 1 ≤ m.factorization p5) (he5_ok : eAllowed p5 (m.factorization p5) = true)
    (he6_1 : 1 ≤ m.factorization p6) (he6_ok : eAllowed p6 (m.factorization p6) = true)
    (hU2 : SA2 * SCALE ≤ U * A2) (hL2 : L * A2 ≤ SA2 * SCALE)
    (hm2 : m ^ 2 = A2 * p3 ^ (2 * m.factorization p3) * p4 ^ (2 * m.factorization p4) *
      p5 ^ (2 * m.factorization p5) * p6 ^ (2 * m.factorization p6))
    (hsig : sigma 1 (m ^ 2) = SA2 * sigma 1 (p3 ^ (2 * m.factorization p3)) *
      sigma 1 (p4 ^ (2 * m.factorization p4)) * sigma 1 (p5 ^ (2 * m.factorization p5)) *
      sigma 1 (p6 ^ (2 * m.factorization p6)))
    (heq : 26 * (sigma 1 (m ^ 2) - m ^ 2) = m ^ 2 - 1)
    (hchk : checkP3 prev_p U L = true) : False := by
  unfold checkP3 at hchk
  have hsig3 := le_sigma_self (p3 ^ (2 * m.factorization p3)) (pow_ne_zero _ hp3.ne_zero)
  have hsig4 := le_sigma_self (p4 ^ (2 * m.factorization p4)) (pow_ne_zero _ hp4.ne_zero)
  have hsig5 := le_sigma_self (p5 ^ (2 * m.factorization p5)) (pow_ne_zero _ hp5.ne_zero)
  have hsig6 := le_sigma_self (p6 ^ (2 * m.factorization p6)) (pow_ne_zero _ hp6.ne_zero)
  have hU3_gen := ubStep_spec hU2 (sigma_prime_pow_mul_sub_le p3 (2 * m.factorization p3) hp3)
    (by have := hp3.two_le; omega)
  have hU4_gen := ubStep_spec hU3_gen (sigma_prime_pow_mul_sub_le p4 (2 * m.factorization p4) hp4)
    (by have := hp4.two_le; omega)
  have hU5_gen := ubStep_spec hU4_gen (sigma_prime_pow_mul_sub_le p5 (2 * m.factorization p5) hp5)
    (by have := hp5.two_le; omega)
  have hU6_gen := ubStep_spec hU5_gen (sigma_prime_pow_mul_sub_le p6 (2 * m.factorization p6) hp6)
    (by have := hp6.two_le; omega)
  rw [← hm2, ← hsig] at hU6_gen
  by_cases hL2bad : 27 * SCALE ≤ 26 * L
  · have hL6_triv : L * m ^ 2 ≤ sigma 1 (m ^ 2) * SCALE := by
      rw [hsig, hm2]
      calc L * (A2 * p3 ^ (2 * m.factorization p3) * p4 ^ (2 * m.factorization p4) *
              p5 ^ (2 * m.factorization p5) * p6 ^ (2 * m.factorization p6))
          = (L * A2) * (p3 ^ (2 * m.factorization p3) * p4 ^ (2 * m.factorization p4) *
              p5 ^ (2 * m.factorization p5) * p6 ^ (2 * m.factorization p6)) := by ring
        _ ≤ (SA2 * SCALE) * (sigma 1 (p3 ^ (2 * m.factorization p3)) *
              sigma 1 (p4 ^ (2 * m.factorization p4)) *
              sigma 1 (p5 ^ (2 * m.factorization p5)) *
              sigma 1 (p6 ^ (2 * m.factorization p6))) :=
            Nat.mul_le_mul hL2 (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul hsig3 hsig4) hsig5) hsig6)
        _ = (SA2 * sigma 1 (p3 ^ (2 * m.factorization p3)) *
              sigma 1 (p4 ^ (2 * m.factorization p4)) *
              sigma 1 (p5 ^ (2 * m.factorization p5)) *
              sigma 1 (p6 ^ (2 * m.factorization p6))) * SCALE := by ring
    exact false_of_bounds hm_gt hU6_gen hL6_triv heq (Or.inl hL2bad)
  rw [if_neg hL2bad] at hchk
  by_cases hU2bad : 27 * SCALE ≤ 26 * U
  · rw [if_pos hU2bad] at hchk; simp at hchk
  rw [if_neg hU2bad] at hchk
  dsimp only at hchk
  set p_hi0 := max (prev_p + 2) (108 * SCALE / (27 * SCALE - 26 * U) + 2)
  set p_hi := findHiK 4 U (if p_hi0 % 2 == 1 then p_hi0 else p_hi0 + 1) 20
  have hphi_ge : 2 ≤ p_hi := by
    have haux : ∀ (k U q f : ℕ), q ≤ findHiK k U q f := by
      intro k U q f
      induction f generalizing q with
      | zero => exact le_rfl
      | succ f ih =>
        unfold findHiK; split_ifs
        · exact le_rfl
        · exact le_trans (by omega) (ih (q + 2))
    have h1 : prev_p + 2 ≤ p_hi0 := le_max_left _ _
    have h2 : p_hi0 ≤ (if p_hi0 % 2 == 1 then p_hi0 else p_hi0 + 1) := by split_ifs <;> omega
    exact le_trans (by omega) (le_trans h2 (haux _ _ _ _))
  by_cases hphi_ok : 26 * ubPow U p_hi 4 < 27 * SCALE
  · have hphi_neg : (!decide (26 * ubPow U p_hi 4 < 27 * SCALE)) = false := by simp [hphi_ok]
    rw [hphi_neg] at hchk; simp only [Bool.false_eq_true, ↓reduceIte] at hchk
    rcases le_or_gt p_hi p3 with hge_hi | hlt_hi
    · have hU3 := ubStep_spec hU2
        (sigma_prime_pow_mul_sub_le_of_ge (k := 2 * m.factorization p3) hp3 hphi_ge hge_hi) (by omega)
      have hU4 := ubStep_spec hU3
        (sigma_prime_pow_mul_sub_le_of_ge (k := 2 * m.factorization p4) hp4 hphi_ge (le_trans hge_hi (le_of_lt h34))) (by omega)
      have hU5 := ubStep_spec hU4
        (sigma_prime_pow_mul_sub_le_of_ge (k := 2 * m.factorization p5) hp5 hphi_ge
          (le_trans hge_hi (le_of_lt (lt_trans h34 h45)))) (by omega)
      have hU6 := ubStep_spec hU5
        (sigma_prime_pow_mul_sub_le_of_ge (k := 2 * m.factorization p6) hp6 hphi_ge
          (le_trans hge_hi (le_of_lt (lt_trans h34 (lt_trans h45 h56))))) (by omega)
      have hL3 := lbStep_spec hL2 (sigmaPow_mono_le hp3 he3_1) (pow_pos hp3.pos _)
      have hL4 := lbStep_spec hL3 (sigmaPow_mono_le hp4 he4_1) (pow_pos hp4.pos _)
      have hL5 := lbStep_spec hL4 (sigmaPow_mono_le hp5 he5_1) (pow_pos hp5.pos _)
      have hL6 := lbStep_spec hL5 (sigmaPow_mono_le hp6 he6_1) (pow_pos hp6.pos _)
      rw [← hm2, ← hsig] at hU6 hL6
      exact false_of_bounds hm_gt hU6 hL6 heq (Or.inr hphi_ok)
    · set p0 := if (prev_p + 1) % 2 == 1 then prev_p + 1 else prev_p + 2
      have hp0_odd : p0 % 2 = 1 := by
        simp only [p0]; split_ifs with h
        · simpa using h
        · simp at h; omega
      have hp0_le : p0 ≤ p3 := by
        simp only [p0]; split_ifs with h
        · omega
        · simp at h; omega
      have hp3_ge3 : 3 ≤ p3 := by omega
      have hAt := checkP3Loop_sound hchk hp0_odd hp3_odd hp0_le hlt_hi
        (isPrimeOdd_of_prime hp3 hp3_ge3 hp3_odd)
      exact false_of_checkP3At hm_gt hp3 hp4 hp5 hp6 hp4_odd hp5_odd hp6_odd h34 h45 h56
        (nextAllowed_le he3_1 he3_ok) he3_ok he4_1 he4_ok he5_1 he5_ok he6_1 he6_ok
        hU2 hL2 hm2 hsig heq hAt
  · have hphi_pos : (!decide (26 * ubPow U p_hi 4 < 27 * SCALE)) = true := by simp [hphi_ok]
    rw [hphi_pos] at hchk; simp at hchk

-- p2At / p1At wrappers for clean 1-line top-level dispatch!
private def checkP2At (p : ℕ) : ℕ → ℕ → ℕ → ℕ → Bool
  | 0, _, _, _ => false
  | f + 1, ec, U, L =>
    let sp := sigmaPow p ec
    let den := p ^ (2 * ec)
    let U_gen := ubStep U p (p - 1)
    let L_ge := lbStep L sp den
    if checkP3 p U_gen L_ge then true
    else
      checkP3 p (ubStep U sp den) L_ge &&
      checkP2At p f (nextAllowed p (ec + 1)) U L

private lemma false_of_checkP2At {m A1 SA1 p2 p3 p4 p5 p6 fuel ec U L : ℕ}
    (hm_gt : SCALE < m ^ 2) (hp2 : p2.Prime) (hp3 : p3.Prime) (hp4 : p4.Prime)
    (hp5 : p5.Prime) (hp6 : p6.Prime)
    (hp3_odd : p3 % 2 = 1) (hp4_odd : p4 % 2 = 1) (hp5_odd : p5 % 2 = 1) (hp6_odd : p6 % 2 = 1)
    (h23 : p2 < p3) (h34 : p3 < p4) (h45 : p4 < p5) (h56 : p5 < p6)
    (he2_ge : ec ≤ m.factorization p2) (he2_ok : eAllowed p2 (m.factorization p2) = true)
    (he3_1 : 1 ≤ m.factorization p3) (he3_ok : eAllowed p3 (m.factorization p3) = true)
    (he4_1 : 1 ≤ m.factorization p4) (he4_ok : eAllowed p4 (m.factorization p4) = true)
    (he5_1 : 1 ≤ m.factorization p5) (he5_ok : eAllowed p5 (m.factorization p5) = true)
    (he6_1 : 1 ≤ m.factorization p6) (he6_ok : eAllowed p6 (m.factorization p6) = true)
    (hU1 : SA1 * SCALE ≤ U * A1) (hL1 : L * A1 ≤ SA1 * SCALE)
    (hm2 : m ^ 2 = A1 * p2 ^ (2 * m.factorization p2) * p3 ^ (2 * m.factorization p3) *
      p4 ^ (2 * m.factorization p4) * p5 ^ (2 * m.factorization p5) *
      p6 ^ (2 * m.factorization p6))
    (hsig : sigma 1 (m ^ 2) = SA1 * sigma 1 (p2 ^ (2 * m.factorization p2)) *
      sigma 1 (p3 ^ (2 * m.factorization p3)) * sigma 1 (p4 ^ (2 * m.factorization p4)) *
      sigma 1 (p5 ^ (2 * m.factorization p5)) * sigma 1 (p6 ^ (2 * m.factorization p6)))
    (heq : 26 * (sigma 1 (m ^ 2) - m ^ 2) = m ^ 2 - 1)
    (hchk : checkP2At p2 fuel ec U L = true) : False := by
  induction fuel generalizing ec with
  | zero => simp [checkP2At] at hchk
  | succ f ih =>
    simp only [checkP2At] at hchk
    have hden_pos : 0 < p2 ^ (2 * ec) := pow_pos hp2.pos _
    have hL2 := lbStep_spec hL1 (sigmaPow_mono_le hp2 he2_ge) hden_pos
    split_ifs at hchk with hgen
    · have hU2 := ubStep_spec hU1 (sigma_prime_pow_mul_sub_le p2 (2 * m.factorization p2) hp2)
        (by have := hp2.two_le; omega)
      exact false_of_checkP3 hm_gt hp2.two_le hp3 hp4 hp5 hp6 hp3_odd hp4_odd hp5_odd hp6_odd
        h23 h34 h45 h56 he3_1 he3_ok he4_1 he4_ok he5_1 he5_ok he6_1 he6_ok
        hU2 hL2 hm2 hsig heq hgen
    · simp only [Bool.and_eq_true] at hchk
      rcases eq_or_lt_of_le he2_ge with he_eq | hgt
      · have hsp : sigma 1 (p2 ^ (2 * m.factorization p2)) * p2 ^ (2 * ec) ≤ sigmaPow p2 ec * p2 ^ (2 * m.factorization p2) := by
          rw [← he_eq, sigmaPow_eq p2 ec hp2]
        have hU2 := ubStep_spec hU1 hsp hden_pos
        exact false_of_checkP3 hm_gt hp2.two_le hp3 hp4 hp5 hp6 hp3_odd hp4_odd hp5_odd hp6_odd
          h23 h34 h45 h56 he3_1 he3_ok he4_1 he4_ok he5_1 he5_ok he6_1 he6_ok
          hU2 hL2 hm2 hsig heq hchk.1
      · exact ih (nextAllowed_le hgt he2_ok) hchk.2

private def checkP2P3Range (p2 lo hi : ℕ) : ℕ → ℕ → ℕ → ℕ → Bool
  | 0, _, _, _ => false
  | f + 1, ec, U, L =>
    let sp := sigmaPow p2 ec
    let den := p2 ^ (2 * ec)
    let U_gen := ubStep U p2 (p2 - 1)
    let L_ge := lbStep L sp den
    let q0 := if lo % 2 == 1 then lo else lo + 1
    if checkP3Loop (hi + 1 - q0 + 1) q0 (hi + 1) U_gen L_ge then true
    else
      checkP3Loop (hi + 1 - q0 + 1) q0 (hi + 1) (ubStep U sp den) L_ge &&
      checkP2P3Range p2 lo hi f (nextAllowed p2 (ec + 1)) U L

private lemma false_of_checkP2P3Range {m A1 SA1 p2 p3 p4 p5 p6 lo hi fuel ec U L : ℕ}
    (hm_gt : SCALE < m ^ 2) (hp2 : p2.Prime) (hp3 : p3.Prime) (hp4 : p4.Prime)
    (hp5 : p5.Prime) (hp6 : p6.Prime)
    (hp3_odd : p3 % 2 = 1) (hp4_odd : p4 % 2 = 1) (hp5_odd : p5 % 2 = 1) (hp6_odd : p6 % 2 = 1)
    (hlo : lo ≤ p3) (hhi : p3 ≤ hi) (hp3_ge3 : 3 ≤ p3)
    (h34 : p3 < p4) (h45 : p4 < p5) (h56 : p5 < p6)
    (he2_ge : ec ≤ m.factorization p2) (he2_ok : eAllowed p2 (m.factorization p2) = true)
    (he3_1 : 1 ≤ m.factorization p3) (he3_ok : eAllowed p3 (m.factorization p3) = true)
    (he4_1 : 1 ≤ m.factorization p4) (he4_ok : eAllowed p4 (m.factorization p4) = true)
    (he5_1 : 1 ≤ m.factorization p5) (he5_ok : eAllowed p5 (m.factorization p5) = true)
    (he6_1 : 1 ≤ m.factorization p6) (he6_ok : eAllowed p6 (m.factorization p6) = true)
    (hU1 : SA1 * SCALE ≤ U * A1) (hL1 : L * A1 ≤ SA1 * SCALE)
    (hm2 : m ^ 2 = A1 * p2 ^ (2 * m.factorization p2) * p3 ^ (2 * m.factorization p3) *
      p4 ^ (2 * m.factorization p4) * p5 ^ (2 * m.factorization p5) *
      p6 ^ (2 * m.factorization p6))
    (hsig : sigma 1 (m ^ 2) = SA1 * sigma 1 (p2 ^ (2 * m.factorization p2)) *
      sigma 1 (p3 ^ (2 * m.factorization p3)) * sigma 1 (p4 ^ (2 * m.factorization p4)) *
      sigma 1 (p5 ^ (2 * m.factorization p5)) * sigma 1 (p6 ^ (2 * m.factorization p6)))
    (heq : 26 * (sigma 1 (m ^ 2) - m ^ 2) = m ^ 2 - 1)
    (hchk : checkP2P3Range p2 lo hi fuel ec U L = true) : False := by
  induction fuel generalizing ec with
  | zero => simp [checkP2P3Range] at hchk
  | succ f ih =>
    simp only [checkP2P3Range] at hchk
    have hden_pos : 0 < p2 ^ (2 * ec) := pow_pos hp2.pos _
    have hL2 := lbStep_spec hL1 (sigmaPow_mono_le hp2 he2_ge) hden_pos
    set q0 := if lo % 2 == 1 then lo else lo + 1
    have hq0_odd : q0 % 2 = 1 := by
      simp only [q0]; split_ifs with h
      · simpa using h
      · simp at h; omega
    have hq0_le : q0 ≤ p3 := by
      simp only [q0]; split_ifs with h
      · omega
      · simp at h; omega
    split_ifs at hchk with hgen
    · have hU2 := ubStep_spec hU1 (sigma_prime_pow_mul_sub_le p2 (2 * m.factorization p2) hp2)
        (by have := hp2.two_le; omega)
      have hAt := checkP3Loop_sound hgen hq0_odd hp3_odd hq0_le (by omega)
        (isPrimeOdd_of_prime hp3 hp3_ge3 hp3_odd)
      exact false_of_checkP3At hm_gt hp3 hp4 hp5 hp6 hp4_odd hp5_odd hp6_odd h34 h45 h56
        (nextAllowed_le he3_1 he3_ok) he3_ok he4_1 he4_ok he5_1 he5_ok he6_1 he6_ok
        hU2 hL2 hm2 hsig heq hAt
    · simp only [Bool.and_eq_true] at hchk
      rcases eq_or_lt_of_le he2_ge with he_eq | hgt
      · have hsp : sigma 1 (p2 ^ (2 * m.factorization p2)) * p2 ^ (2 * ec) ≤ sigmaPow p2 ec * p2 ^ (2 * m.factorization p2) := by
          rw [← he_eq, sigmaPow_eq p2 ec hp2]
        have hU2 := ubStep_spec hU1 hsp hden_pos
        have hAt := checkP3Loop_sound hchk.1 hq0_odd hp3_odd hq0_le (by omega)
          (isPrimeOdd_of_prime hp3 hp3_ge3 hp3_odd)
        exact false_of_checkP3At hm_gt hp3 hp4 hp5 hp6 hp4_odd hp5_odd hp6_odd h34 h45 h56
          (nextAllowed_le he3_1 he3_ok) he3_ok he4_1 he4_ok he5_1 he5_ok he6_1 he6_ok
          hU2 hL2 hm2 hsig heq hAt
      · exact ih (nextAllowed_le hgt he2_ok) hchk.2

private def checkP1P2 (p1 p2 : ℕ) : ℕ → ℕ → Bool
  | 0, _ => false
  | f + 1, ec =>
    let sp := sigmaPow p1 ec
    let den := p1 ^ (2 * ec)
    let U_gen := ubStep SCALE p1 (p1 - 1)
    let L_ge := lbStep SCALE sp den
    if checkP2At p2 3 (nextAllowed p2 1) U_gen L_ge then true
    else
      checkP2At p2 3 (nextAllowed p2 1) (ubStep SCALE sp den) L_ge &&
      checkP1P2 p1 p2 f (nextAllowed p1 (ec + 1))

private lemma false_of_checkP1P2 {m p1 p2 p3 p4 p5 p6 fuel ec : ℕ}
    (hm_gt : SCALE < m ^ 2)
    (hp1 : p1.Prime) (hp2 : p2.Prime) (hp3 : p3.Prime) (hp4 : p4.Prime)
    (hp5 : p5.Prime) (hp6 : p6.Prime)
    (hp3_odd : p3 % 2 = 1) (hp4_odd : p4 % 2 = 1) (hp5_odd : p5 % 2 = 1) (hp6_odd : p6 % 2 = 1)
    (h23 : p2 < p3) (h34 : p3 < p4) (h45 : p4 < p5) (h56 : p5 < p6)
    (he1_ge : ec ≤ m.factorization p1) (he1_ok : eAllowed p1 (m.factorization p1) = true)
    (he2_1 : 1 ≤ m.factorization p2) (he2_ok : eAllowed p2 (m.factorization p2) = true)
    (he3_1 : 1 ≤ m.factorization p3) (he3_ok : eAllowed p3 (m.factorization p3) = true)
    (he4_1 : 1 ≤ m.factorization p4) (he4_ok : eAllowed p4 (m.factorization p4) = true)
    (he5_1 : 1 ≤ m.factorization p5) (he5_ok : eAllowed p5 (m.factorization p5) = true)
    (he6_1 : 1 ≤ m.factorization p6) (he6_ok : eAllowed p6 (m.factorization p6) = true)
    (hm2 : m ^ 2 = p1 ^ (2 * m.factorization p1) * p2 ^ (2 * m.factorization p2) *
      p3 ^ (2 * m.factorization p3) * p4 ^ (2 * m.factorization p4) *
      p5 ^ (2 * m.factorization p5) * p6 ^ (2 * m.factorization p6))
    (hsig : sigma 1 (m ^ 2) = sigma 1 (p1 ^ (2 * m.factorization p1)) *
      sigma 1 (p2 ^ (2 * m.factorization p2)) * sigma 1 (p3 ^ (2 * m.factorization p3)) *
      sigma 1 (p4 ^ (2 * m.factorization p4)) * sigma 1 (p5 ^ (2 * m.factorization p5)) *
      sigma 1 (p6 ^ (2 * m.factorization p6)))
    (heq : 26 * (sigma 1 (m ^ 2) - m ^ 2) = m ^ 2 - 1)
    (hchk : checkP1P2 p1 p2 fuel ec = true) : False := by
  have hU0 : 1 * SCALE ≤ SCALE * 1 := by simp
  have hL0 : SCALE * 1 ≤ 1 * SCALE := by simp
  induction fuel generalizing ec with
  | zero => simp [checkP1P2] at hchk
  | succ f ih =>
    simp only [checkP1P2] at hchk
    have hden_pos : 0 < p1 ^ (2 * ec) := pow_pos hp1.pos _
    have hL1 := lbStep_spec hL0 (sigmaPow_mono_le hp1 he1_ge) hden_pos
    simp only [one_mul] at hL1
    split_ifs at hchk with hgen
    · have hU1 := ubStep_spec hU0 (sigma_prime_pow_mul_sub_le p1 (2 * m.factorization p1) hp1)
        (by have := hp1.two_le; omega)
      simp only [one_mul] at hU1
      exact false_of_checkP2At hm_gt hp2 hp3 hp4 hp5 hp6 hp3_odd hp4_odd hp5_odd hp6_odd
        h23 h34 h45 h56 (nextAllowed_le he2_1 he2_ok) he2_ok
        he3_1 he3_ok he4_1 he4_ok he5_1 he5_ok he6_1 he6_ok
        hU1 hL1 hm2 hsig heq hgen
    · simp only [Bool.and_eq_true] at hchk
      rcases eq_or_lt_of_le he1_ge with he_eq | hgt
      · have hsp : sigma 1 (p1 ^ (2 * m.factorization p1)) * p1 ^ (2 * ec) ≤ sigmaPow p1 ec * p1 ^ (2 * m.factorization p1) := by
          rw [← he_eq, sigmaPow_eq p1 ec hp1]
        have hU1 := ubStep_spec hU0 hsp hden_pos
        simp only [one_mul] at hU1
        exact false_of_checkP2At hm_gt hp2 hp3 hp4 hp5 hp6 hp3_odd hp4_odd hp5_odd hp6_odd
          h23 h34 h45 h56 (nextAllowed_le he2_1 he2_ok) he2_ok
          he3_1 he3_ok he4_1 he4_ok he5_1 he5_ok he6_1 he6_ok
          hU1 hL1 hm2 hsig heq hchk.1
      · exact ih (nextAllowed_le hgt he1_ok) hchk.2

private def checkP1P2P3Range (p1 p2 lo hi : ℕ) : ℕ → ℕ → Bool
  | 0, _ => false
  | f + 1, ec =>
    let sp := sigmaPow p1 ec
    let den := p1 ^ (2 * ec)
    let U_gen := ubStep SCALE p1 (p1 - 1)
    let L_ge := lbStep SCALE sp den
    if checkP2P3Range p2 lo hi 3 (nextAllowed p2 1) U_gen L_ge then true
    else
      checkP2P3Range p2 lo hi 3 (nextAllowed p2 1) (ubStep SCALE sp den) L_ge &&
      checkP1P2P3Range p1 p2 lo hi f (nextAllowed p1 (ec + 1))

private lemma false_of_checkP1P2P3Range {m p1 p2 p3 p4 p5 p6 lo hi fuel ec : ℕ}
    (hm_gt : SCALE < m ^ 2)
    (hp1 : p1.Prime) (hp2 : p2.Prime) (hp3 : p3.Prime) (hp4 : p4.Prime)
    (hp5 : p5.Prime) (hp6 : p6.Prime)
    (hp3_odd : p3 % 2 = 1) (hp4_odd : p4 % 2 = 1) (hp5_odd : p5 % 2 = 1) (hp6_odd : p6 % 2 = 1)
    (hlo : lo ≤ p3) (hhi : p3 ≤ hi) (hp3_ge3 : 3 ≤ p3)
    (h34 : p3 < p4) (h45 : p4 < p5) (h56 : p5 < p6)
    (he1_ge : ec ≤ m.factorization p1) (he1_ok : eAllowed p1 (m.factorization p1) = true)
    (he2_1 : 1 ≤ m.factorization p2) (he2_ok : eAllowed p2 (m.factorization p2) = true)
    (he3_1 : 1 ≤ m.factorization p3) (he3_ok : eAllowed p3 (m.factorization p3) = true)
    (he4_1 : 1 ≤ m.factorization p4) (he4_ok : eAllowed p4 (m.factorization p4) = true)
    (he5_1 : 1 ≤ m.factorization p5) (he5_ok : eAllowed p5 (m.factorization p5) = true)
    (he6_1 : 1 ≤ m.factorization p6) (he6_ok : eAllowed p6 (m.factorization p6) = true)
    (hm2 : m ^ 2 = p1 ^ (2 * m.factorization p1) * p2 ^ (2 * m.factorization p2) *
      p3 ^ (2 * m.factorization p3) * p4 ^ (2 * m.factorization p4) *
      p5 ^ (2 * m.factorization p5) * p6 ^ (2 * m.factorization p6))
    (hsig : sigma 1 (m ^ 2) = sigma 1 (p1 ^ (2 * m.factorization p1)) *
      sigma 1 (p2 ^ (2 * m.factorization p2)) * sigma 1 (p3 ^ (2 * m.factorization p3)) *
      sigma 1 (p4 ^ (2 * m.factorization p4)) * sigma 1 (p5 ^ (2 * m.factorization p5)) *
      sigma 1 (p6 ^ (2 * m.factorization p6)))
    (heq : 26 * (sigma 1 (m ^ 2) - m ^ 2) = m ^ 2 - 1)
    (hchk : checkP1P2P3Range p1 p2 lo hi fuel ec = true) : False := by
  have hU0 : 1 * SCALE ≤ SCALE * 1 := by simp
  have hL0 : SCALE * 1 ≤ 1 * SCALE := by simp
  induction fuel generalizing ec with
  | zero => simp [checkP1P2P3Range] at hchk
  | succ f ih =>
    simp only [checkP1P2P3Range] at hchk
    have hden_pos : 0 < p1 ^ (2 * ec) := pow_pos hp1.pos _
    have hL1 := lbStep_spec hL0 (sigmaPow_mono_le hp1 he1_ge) hden_pos
    simp only [one_mul] at hL1
    split_ifs at hchk with hgen
    · have hU1 := ubStep_spec hU0 (sigma_prime_pow_mul_sub_le p1 (2 * m.factorization p1) hp1)
        (by have := hp1.two_le; omega)
      simp only [one_mul] at hU1
      exact false_of_checkP2P3Range hm_gt hp2 hp3 hp4 hp5 hp6 hp3_odd hp4_odd hp5_odd hp6_odd
        hlo hhi hp3_ge3 h34 h45 h56 (nextAllowed_le he2_1 he2_ok) he2_ok
        he3_1 he3_ok he4_1 he4_ok he5_1 he5_ok he6_1 he6_ok
        hU1 hL1 hm2 hsig heq hgen
    · simp only [Bool.and_eq_true] at hchk
      rcases eq_or_lt_of_le he1_ge with he_eq | hgt
      · have hsp : sigma 1 (p1 ^ (2 * m.factorization p1)) * p1 ^ (2 * ec) ≤ sigmaPow p1 ec * p1 ^ (2 * m.factorization p1) := by
          rw [← he_eq, sigmaPow_eq p1 ec hp1]
        have hU1 := ubStep_spec hU0 hsp hden_pos
        simp only [one_mul] at hU1
        exact false_of_checkP2P3Range hm_gt hp2 hp3 hp4 hp5 hp6 hp3_odd hp4_odd hp5_odd hp6_odd
          hlo hhi hp3_ge3 h34 h45 h56 (nextAllowed_le he2_1 he2_ok) he2_ok
          he3_1 he3_ok he4_1 he4_ok he5_1 he5_ok he6_1 he6_ok
          hU1 hL1 hm2 hsig heq hchk.1
      · exact ih (nextAllowed_le hgt he1_ok) hchk.2

-- Extract the 6 sorted prime factors of m and factorize m^2 and sigma 1 (m^2).
private lemma six_sorted_primes {m : ℕ} (hm0 : m ≠ 0) (hcard : m.primeFactors.card = 6) :
    ∃ p1 p2 p3 p4 p5 p6 : ℕ,
      p1.Prime ∧ p2.Prime ∧ p3.Prime ∧ p4.Prime ∧ p5.Prime ∧ p6.Prime ∧
      p1 < p2 ∧ p2 < p3 ∧ p3 < p4 ∧ p4 < p5 ∧ p5 < p6 ∧
      m.primeFactors = {p1, p2, p3, p4, p5, p6} ∧
      m ^ 2 = p1 ^ (2 * m.factorization p1) * p2 ^ (2 * m.factorization p2) *
        p3 ^ (2 * m.factorization p3) * p4 ^ (2 * m.factorization p4) *
        p5 ^ (2 * m.factorization p5) * p6 ^ (2 * m.factorization p6) ∧
      sigma 1 (m ^ 2) = sigma 1 (p1 ^ (2 * m.factorization p1)) *
        sigma 1 (p2 ^ (2 * m.factorization p2)) * sigma 1 (p3 ^ (2 * m.factorization p3)) *
        sigma 1 (p4 ^ (2 * m.factorization p4)) * sigma 1 (p5 ^ (2 * m.factorization p5)) *
        sigma 1 (p6 ^ (2 * m.factorization p6)) := by
  let L := m.primeFactors.sort (· ≤ ·)
  have hlen : L.length = 6 := by simp [L, hcard]
  have hnd : L.Pairwise (· ≠ ·) := m.primeFactors.sort_nodup (· ≤ ·)
  have hst : L.Pairwise (· ≤ ·) := Finset.pairwise_sort _ _
  have hstrict : L.Pairwise (· < ·) := by
    rw [List.pairwise_iff_getElem] at hst hnd ⊢
    intro i j hi hj hij
    exact lt_of_le_of_ne (hst i j hi hj hij) (hnd i j hi hj hij)
  have hex6 : ∃ p1 p2 p3 p4 p5 p6 : ℕ, L = [p1, p2, p3, p4, p5, p6] := by
    match hL : L with
    | [p1, p2, p3, p4, p5, p6] => exact ⟨p1, p2, p3, p4, p5, p6, rfl⟩
    | [] | [_] | [_, _] | [_, _, _] | [_, _, _, _] | [_, _, _, _, _] | _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ =>
      simp at hlen
  rcases hex6 with ⟨p1, p2, p3, p4, p5, p6, hL⟩
  rw [hL] at hstrict
  simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false,
    forall_eq_or_imp, forall_eq, List.Pairwise.nil, and_true] at hstrict
  obtain ⟨⟨h12, h13, h14, h15, h16⟩, ⟨h23, h24, h25, h26⟩, ⟨h34, h35, h36⟩, ⟨h45, h46⟩, h56, _⟩ := hstrict
  have hmem : ∀ p, p ∈ m.primeFactors ↔ p ∈ [p1, p2, p3, p4, p5, p6] := by
    intro p; rw [← hL]; exact (Finset.mem_sort (· ≤ ·)).symm
  have hset : m.primeFactors = {p1, p2, p3, p4, p5, p6} := by
    ext p; rw [hmem]; simp
  have hpr : ∀ p ∈ ({p1, p2, p3, p4, p5, p6} : Finset ℕ), p.Prime := by
    intro p hp; rw [← hset] at hp; exact Nat.prime_of_mem_primeFactors hp
  have hp1 : p1.Prime := hpr p1 (by simp)
  have hp2 : p2.Prime := hpr p2 (by simp)
  have hp3 : p3.Prime := hpr p3 (by simp)
  have hp4 : p4.Prime := hpr p4 (by simp)
  have hp5 : p5.Prime := hpr p5 (by simp)
  have hp6 : p6.Prime := hpr p6 (by simp)
  have hm_prod : m = ∏ p ∈ m.primeFactors, p ^ m.factorization p := by
    have := Nat.prod_factorization_pow_eq_self hm0
    simpa [Finsupp.prod, Nat.support_factorization] using this.symm
  have hm_eq : m = p1 ^ m.factorization p1 * p2 ^ m.factorization p2 * p3 ^ m.factorization p3 *
      p4 ^ m.factorization p4 * p5 ^ m.factorization p5 * p6 ^ m.factorization p6 := by
    conv_lhs => rw [hm_prod, hset]
    rw [Finset.prod_insert (by simp; omega), Finset.prod_insert (by simp; omega),
      Finset.prod_insert (by simp; omega), Finset.prod_insert (by simp; omega),
      Finset.prod_insert (by simp; omega), Finset.prod_singleton]
    ring
  have hm2 : m ^ 2 = p1 ^ (2 * m.factorization p1) * p2 ^ (2 * m.factorization p2) *
      p3 ^ (2 * m.factorization p3) * p4 ^ (2 * m.factorization p4) *
      p5 ^ (2 * m.factorization p5) * p6 ^ (2 * m.factorization p6) := by
    conv_lhs => rw [hm_eq]
    simp only [mul_pow, ← pow_mul, mul_comm 2]
  have hcop : ∀ a b : ℕ, a.Prime → b.Prime → a < b →
      Nat.Coprime (a ^ (2 * m.factorization a)) (b ^ (2 * m.factorization b)) := by
    intro a b ha hb hab
    exact ((Nat.coprime_primes ha hb).mpr (ne_of_lt hab)).pow _ _
  have hsig : sigma 1 (m ^ 2) = sigma 1 (p1 ^ (2 * m.factorization p1)) *
      sigma 1 (p2 ^ (2 * m.factorization p2)) * sigma 1 (p3 ^ (2 * m.factorization p3)) *
      sigma 1 (p4 ^ (2 * m.factorization p4)) * sigma 1 (p5 ^ (2 * m.factorization p5)) *
      sigma 1 (p6 ^ (2 * m.factorization p6)) := by
    rw [hm2]
    have hmul := ArithmeticFunction.isMultiplicative_sigma (k := 1)
    have c12 := hcop p1 p2 hp1 hp2 h12
    have c123 : Nat.Coprime (p1 ^ (2 * m.factorization p1) * p2 ^ (2 * m.factorization p2))
        (p3 ^ (2 * m.factorization p3)) :=
      (hcop p1 p3 hp1 hp3 h13).mul_left (hcop p2 p3 hp2 hp3 h23)
    have c1234 : Nat.Coprime (p1 ^ (2 * m.factorization p1) * p2 ^ (2 * m.factorization p2) *
        p3 ^ (2 * m.factorization p3)) (p4 ^ (2 * m.factorization p4)) :=
      ((hcop p1 p4 hp1 hp4 h14).mul_left (hcop p2 p4 hp2 hp4 h24)).mul_left
        (hcop p3 p4 hp3 hp4 h34)
    have c12345 : Nat.Coprime (p1 ^ (2 * m.factorization p1) * p2 ^ (2 * m.factorization p2) *
        p3 ^ (2 * m.factorization p3) * p4 ^ (2 * m.factorization p4))
        (p5 ^ (2 * m.factorization p5)) :=
      (((hcop p1 p5 hp1 hp5 h15).mul_left (hcop p2 p5 hp2 hp5 h25)).mul_left
        (hcop p3 p5 hp3 hp5 h35)).mul_left (hcop p4 p5 hp4 hp5 h45)
    have c123456 : Nat.Coprime (p1 ^ (2 * m.factorization p1) * p2 ^ (2 * m.factorization p2) *
        p3 ^ (2 * m.factorization p3) * p4 ^ (2 * m.factorization p4) *
        p5 ^ (2 * m.factorization p5)) (p6 ^ (2 * m.factorization p6)) :=
      ((((hcop p1 p6 hp1 hp6 h16).mul_left (hcop p2 p6 hp2 hp6 h26)).mul_left
        (hcop p3 p6 hp3 hp6 h36)).mul_left (hcop p4 p6 hp4 hp6 h46)).mul_left
        (hcop p5 p6 hp5 hp6 h56)
    rw [hmul.map_mul_of_coprime c123456, hmul.map_mul_of_coprime c12345,
      hmul.map_mul_of_coprime c1234, hmul.map_mul_of_coprime c123, hmul.map_mul_of_coprime c12]
  exact ⟨p1, p2, p3, p4, p5, p6, hp1, hp2, hp3, hp4, hp5, hp6, h12, h23, h34, h45, h56,
    hset, hm2, hsig⟩


private lemma h_chk : checkP1P2P3Range 103 127 131 131 3 (nextAllowed 103 1) = true := by decide +kernel

private lemma solution_impl : OMA.R_mo_235576_R3_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H3_R1_H1_R1_H3_R1_H1_R1_H3_R1_H2_R1_H1_R1.H1 := by
  intro m hm_odd hcard hge1 h1d hge2 h2d hge3 hex3 _ _ _ _ _ hs3 hs5 hs7 hs17 hs19 hs29 hs31 hs41 hs43 _ hs67 _ h4 heq
  have hm0 : m ≠ 0 := by rintro rfl; simp at hm_odd
  obtain ⟨p1, p2, p3, p4, p5, p6, hp1, hp2, hp3, hp4, hp5, hp6,
    h12, h23, h34, h45, h56, hset, hm2, hsig⟩ := six_sorted_primes hm0 hcard
  have hp1_eq : p1 = 103 := by
    have h1mem : 103 ∈ m.primeFactors := Nat.mem_primeFactors.mpr ⟨by decide, h1d, hm0⟩
    rw [hset] at h1mem
    have h1ge : 103 ≤ p1 := hge1 p1 hp1 (Nat.dvd_of_mem_primeFactors (by rw [hset]; simp))
    simp only [Finset.mem_insert, Finset.mem_singleton] at h1mem
    omega
  subst hp1_eq
  have hp2_eq : p2 = 127 := by
    have h2mem : 127 ∈ m.primeFactors := Nat.mem_primeFactors.mpr ⟨by decide, h2d, hm0⟩
    rw [hset] at h2mem
    have h2ge : 127 ≤ p2 := hge2 p2 hp2 (Nat.dvd_of_mem_primeFactors (by rw [hset]; simp)) h12
    simp only [Finset.mem_insert, Finset.mem_singleton] at h2mem
    omega
  subst hp2_eq
  have hp3_lo : 131 ≤ p3 := hge3 p3 hp3 (Nat.dvd_of_mem_primeFactors (by rw [hset]; simp)) h23
  have hp3_hi : p3 ≤ 131 := by
    obtain ⟨q, hq, hqd, hqgt, hqle⟩ := hex3
    have hqmem : q ∈ m.primeFactors := Nat.mem_primeFactors.mpr ⟨hq, hqd, hm0⟩
    rw [hset] at hqmem
    simp only [Finset.mem_insert, Finset.mem_singleton] at hqmem
    omega
  have hp3_odd : p3 % 2 = 1 := Nat.odd_iff.mp (hp3.odd_of_ne_two (by omega))
  have hp4_odd : p4 % 2 = 1 := Nat.odd_iff.mp (hp4.odd_of_ne_two (by omega))
  have hp5_odd : p5 % 2 = 1 := Nat.odd_iff.mp (hp5.odd_of_ne_two (by omega))
  have hp6_odd : p6 % 2 = 1 := Nat.odd_iff.mp (hp6.odd_of_ne_two (by omega))
  have he_pos : ∀ p ∈ m.primeFactors, 1 ≤ m.factorization p := fun p hp =>
    Nat.succ_le_of_lt (Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp
      (by rwa [Nat.support_factorization])))
  have he1_1 : 1 ≤ m.factorization 103 := he_pos 103 (by rw [hset]; simp)
  have he2_1 : 1 ≤ m.factorization 127 := he_pos 127 (by rw [hset]; simp)
  have he3_1 : 1 ≤ m.factorization p3 := he_pos p3 (by rw [hset]; simp)
  have he4_1 : 1 ≤ m.factorization p4 := he_pos p4 (by rw [hset]; simp)
  have he5_1 : 1 ≤ m.factorization p5 := he_pos p5 (by rw [hset]; simp)
  have he6_1 : 1 ≤ m.factorization p6 := he_pos p6 (by rw [hset]; simp)
  have hd1 : sigma 1 (103 ^ (2 * m.factorization 103)) ∣ sigma 1 (m ^ 2) := by
    rw [hsig]; exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
      (dvd_mul_of_dvd_left (dvd_mul_right _ _) _) _) _) _
  have hd2 : sigma 1 (127 ^ (2 * m.factorization 127)) ∣ sigma 1 (m ^ 2) := by
    rw [hsig]; exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
      (dvd_mul_of_dvd_left (dvd_mul_left _ _) _) _) _) _
  have hd3 : sigma 1 (p3 ^ (2 * m.factorization p3)) ∣ sigma 1 (m ^ 2) := by
    rw [hsig]; exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
      (dvd_mul_left _ _) _) _) _
  have hd4 : sigma 1 (p4 ^ (2 * m.factorization p4)) ∣ sigma 1 (m ^ 2) := by
    rw [hsig]; exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_left _ _) _) _
  have hd5 : sigma 1 (p5 ^ (2 * m.factorization p5)) ∣ sigma 1 (m ^ 2) := by
    rw [hsig]; exact dvd_mul_of_dvd_left (dvd_mul_left _ _) _
  have hd6 : sigma 1 (p6 ^ (2 * m.factorization p6)) ∣ sigma 1 (m ^ 2) := by
    rw [hsig]; exact dvd_mul_left _ _
  have he1_ok := eAllowed_of_dvd hm_odd hm0 hp1 hs3 hs5 hs7 hs17 hs19 hs29 hs31 hs41 hs43 hs67 h4 heq hd1
  have he2_ok := eAllowed_of_dvd hm_odd hm0 hp2 hs3 hs5 hs7 hs17 hs19 hs29 hs31 hs41 hs43 hs67 h4 heq hd2
  have he3_ok := eAllowed_of_dvd hm_odd hm0 hp3 hs3 hs5 hs7 hs17 hs19 hs29 hs31 hs41 hs43 hs67 h4 heq hd3
  have he4_ok := eAllowed_of_dvd hm_odd hm0 hp4 hs3 hs5 hs7 hs17 hs19 hs29 hs31 hs41 hs43 hs67 h4 heq hd4
  have he5_ok := eAllowed_of_dvd hm_odd hm0 hp5 hs3 hs5 hs7 hs17 hs19 hs29 hs31 hs41 hs43 hs67 h4 heq hd5
  have he6_ok := eAllowed_of_dvd hm_odd hm0 hp6 hs3 hs5 hs7 hs17 hs19 hs29 hs31 hs41 hs43 hs67 h4 heq hd6
  have hm_gt : SCALE < m ^ 2 := by
    have hpow : ∀ q e : ℕ, 1 ≤ e → 100 ≤ q → 100 ^ 2 ≤ q ^ (2 * e) := by
      intro q e he hq
      exact le_trans (Nat.pow_le_pow_left hq 2) (Nat.pow_le_pow_right (by omega) (by omega))
    have h1 := hpow 103 (m.factorization 103) he1_1 (by omega)
    have h2 := hpow 127 (m.factorization 127) he2_1 (by omega)
    have h3 := hpow p3 (m.factorization p3) he3_1 (by omega)
    have h4p := hpow p4 (m.factorization p4) he4_1 (by omega)
    have h5p := hpow p5 (m.factorization p5) he5_1 (by omega)
    have h6p := hpow p6 (m.factorization p6) he6_1 (by omega)
    rw [hm2]
    have hmul : (100 ^ 2) ^ 6 ≤ 103 ^ (2 * m.factorization 103) *
        127 ^ (2 * m.factorization 127) * p3 ^ (2 * m.factorization p3) *
        p4 ^ (2 * m.factorization p4) * p5 ^ (2 * m.factorization p5) *
        p6 ^ (2 * m.factorization p6) := by
      have : (100 ^ 2) ^ 6 = 100 ^ 2 * 100 ^ 2 * 100 ^ 2 * 100 ^ 2 * 100 ^ 2 * 100 ^ 2 := by ring
      rw [this]
      exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
        (Nat.mul_le_mul h1 h2) h3) h4p) h5p) h6p
    have hsc : SCALE < (100 ^ 2) ^ 6 := by decide
    omega
  exact false_of_checkP1P2P3Range hm_gt hp1 hp2 hp3 hp4 hp5 hp6
    hp3_odd hp4_odd hp5_odd hp6_odd hp3_lo hp3_hi (by omega) h34 h45 h56
    (nextAllowed_le he1_1 he1_ok) he1_ok he2_1 he2_ok he3_1 he3_ok
    he4_1 he4_ok he5_1 he5_ok he6_1 he6_ok hm2 hsig heq h_chk

end MO235576Mod12_H1_R1_H3_R1_H2_R1_H1_R1_H1

theorem OMA.solution : OMA.R_mo_235576_R3_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H3_R1_H1_R1_H3_R1_H1_R1_H3_R1_H2_R1_H1_R1.H1 := MO235576Mod12_H1_R1_H3_R1_H2_R1_H1_R1_H1.solution_impl

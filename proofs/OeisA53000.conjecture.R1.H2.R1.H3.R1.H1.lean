import OMAReductions.R_OeisA53000_conjecture_R1_H2_R1_H3_R1

/-
For every `n` with `11489125293 ≤ n ≤ 11489126293` (1,001 integers), we exhibit a prime
`p = 2 * k * q + 1 ∈ (n ^ 2, (n + 1) ^ 2)` where `q` is one of 99 primes of the form
`2 * c * 120011 + 1` with `11489126294 < q < 120011 ^ 2`. Primality of `s = 120011`, every `q`,
and every `p` is certified by 1-step Pocklington (with base `a = 2` for every `p`) via `decide +kernel`.
-/

namespace OMA.Proof_OeisA53000_R1_H2_R1_H3_R1_H1

private def modPow (a e m : ℕ) : ℕ :=
  match e with
  | 0 => 1 % m
  | e' + 1 =>
    let half := modPow a ((e' + 1) / 2) m
    let sq := (half * half) % m
    if (e' + 1) % 2 == 0 then sq else (sq * (a % m)) % m
termination_by e

private lemma modPow_eq (a e m : ℕ) : modPow a e m = a ^ e % m := by
  induction e using Nat.strong_induction_on with
  | h e ih =>
    cases e with
    | zero => simp [modPow]
    | succ e' =>
      rw [modPow]
      have hlt : (e' + 1) / 2 < e' + 1 := Nat.div_lt_self (Nat.succ_pos e') (by decide)
      rw [ih _ hlt]
      set k := (e' + 1) / 2
      have hsq : (a ^ k % m) * (a ^ k % m) % m = a ^ (2 * k) % m := by
        rw [← Nat.mul_mod, ← pow_add, two_mul]
      by_cases hev : (e' + 1) % 2 = 0
      · simp only [hev, beq_self_eq_true, ↓reduceIte]
        rw [hsq, show 2 * k = e' + 1 by omega]
      · simp only [beq_iff_eq, hev, ↓reduceIte]
        rw [hsq, Nat.mod_mul_mod, Nat.mul_mod_mod, ← pow_succ, show 2 * k + 1 = e' + 1 by omega]

private lemma pocklington_prime {p q k a : ℕ} (hp : 2 ≤ p) (hq : q.Prime)
    (hfac : p - 1 = k * q) (hgt : p < q * q)
    (hferm : modPow a (p - 1) p = 1)
    (hgcd : Nat.gcd (modPow a k p - 1) p = 1)
    (hpos : 0 < modPow a k p) : p.Prime := by
  rw [Nat.prime_def_lt']
  refine ⟨hp, fun d hd2 hdlt hdvd => ?_⟩
  have hr : ∃ r : ℕ, r.Prime ∧ r ∣ p ∧ r * r ≤ p := by
    let r := p.minFac
    have hrp : r.Prime := Nat.minFac_prime (by omega)
    have hrd : r ∣ p := Nat.minFac_dvd p
    have hrle : r * r ≤ p := by
      have h1 : d.minFac ∣ p := (Nat.minFac_dvd d).trans hdvd
      have h2 : r ≤ d := Nat.minFac_le_of_dvd hd2 hdvd
      have h3 : r ≤ p / d := by
        have hpd : p / d ∣ p := Nat.div_dvd_of_dvd hdvd
        have hpd2 : 2 ≤ p / d := by
          by_contra hlt2
          have h0 : p / d ≤ 1 := by omega
          have hmul := Nat.div_mul_cancel hdvd
          nlinarith
        exact Nat.minFac_le_of_dvd hpd2 hpd
      have hmul := Nat.div_mul_cancel hdvd
      nlinarith
    exact ⟨r, hrp, hrd, hrle⟩
  obtain ⟨r, hrp, hrd, hrle⟩ := hr
  have : Fact r.Prime := ⟨hrp⟩
  have ha_ferm : a ^ (p - 1) % p = 1 := by rw [← modPow_eq]; exact hferm
  have ha_ferm_r : (a : ZMod r) ^ (p - 1) = 1 := by
    have h1 : r ∣ a ^ (p - 1) - 1 := by
      have : p ∣ a ^ (p - 1) - 1 := ⟨a ^ (p - 1) / p, by have := Nat.div_add_mod (a ^ (p - 1)) p; omega⟩
      exact hrd.trans this
    have hpos1 : 1 ≤ a ^ (p - 1) := by
      by_contra h0
      have hz : a ^ (p - 1) = 0 := by omega
      rw [hz, Nat.zero_mod] at ha_ferm; omega
    have hcast : ((a ^ (p - 1) - 1 : ℕ) : ZMod r) = 0 := (ZMod.natCast_eq_zero_iff _ _).mpr h1
    rw [Nat.cast_sub hpos1, Nat.cast_pow, Nat.cast_one, sub_eq_zero] at hcast
    exact hcast
  have ha_ne : (a : ZMod r) ^ k ≠ 1 := by
    intro heq
    have h1 : r ∣ a ^ k - 1 := by
      have hposk : 1 ≤ a ^ k := by
        by_contra h0
        have hz : a ^ k = 0 := by omega
        have hmp : modPow a k p = 0 := by rw [modPow_eq, hz, Nat.zero_mod]
        omega
      rw [← ZMod.natCast_eq_zero_iff, Nat.cast_sub hposk, Nat.cast_pow, Nat.cast_one, sub_eq_zero]
      exact heq
    have hmod_le : modPow a k p ≤ a ^ k := by rw [modPow_eq]; exact Nat.mod_le _ _
    have hsub_dvd : r ∣ modPow a k p - 1 := by
      rw [modPow_eq] at hpos ⊢
      have hqdiv : p * (a ^ k / p) + a ^ k % p = a ^ k := Nat.div_add_mod _ _
      have hrp' : r ∣ p * (a ^ k / p) := dvd_mul_of_dvd_left hrd _
      have hdiff : (a ^ k - 1) = p * (a ^ k / p) + (a ^ k % p - 1) := by omega
      rw [hdiff] at h1
      exact (Nat.dvd_add_right hrp').mp h1
    have hgd : r ∣ Nat.gcd (modPow a k p - 1) p := Nat.dvd_gcd hsub_dvd hrd
    rw [hgcd] at hgd
    have := Nat.le_of_dvd (by decide) hgd
    have := hrp.two_le
    omega
  have hord_dvd : orderOf (a : ZMod r) ∣ k * q := by
    rw [orderOf_dvd_iff_pow_eq_one, ← hfac]; exact ha_ferm_r
  have hord_ndvd : ¬ orderOf (a : ZMod r) ∣ k := by
    intro h; exact ha_ne (orderOf_dvd_iff_pow_eq_one.mp h)
  have hq_dvd_ord : q ∣ orderOf (a : ZMod r) := by
    have hcop : ¬ q.Coprime (orderOf (a : ZMod r)) := by
      intro hcop
      exact hord_ndvd (hcop.symm.dvd_of_dvd_mul_right hord_dvd)
    exact not_not.mp (hq.coprime_iff_not_dvd.not.mp hcop)
  have ha0 : (a : ZMod r) ≠ 0 := by
    intro h0
    rw [h0, zero_pow (by omega)] at ha_ferm_r
    exact zero_ne_one ha_ferm_r
  have hord_r : orderOf (a : ZMod r) ∣ r - 1 := by
    rw [orderOf_dvd_iff_pow_eq_one]
    exact ZMod.pow_card_sub_one_eq_one ha0
  have hq_le : q ≤ r - 1 := Nat.le_of_dvd (by have := hrp.two_le; omega) (hq_dvd_ord.trans hord_r)
  have hqr : q < r := by have := hrp.two_le; omega
  nlinarith

private lemma modPow_mul_eq (a k q p : ℕ) (h : modPow (modPow a k p) q p = 1) :
    modPow a (k * q) p = 1 := by
  rw [modPow_eq, modPow_eq] at h
  rw [modPow_eq, pow_mul, Nat.pow_mod]
  exact h

private lemma base_s_prime : Nat.Prime 120011 := by norm_num

private def qTable : List (ℕ × ℕ) :=
  [
    (48219, 2), (47953, 2), (48459, 2), (48565, 2), (47926, 2), (48444, 2), (47880, 2), (48058, 2),
    (47901, 2), (48198, 2), (48190, 2), (48573, 2), (48015, 2), (47940, 2), (47968, 2), (48046, 2),
    (47919, 2), (48184, 2), (47875, 2), (48480, 2), (47989, 2), (48384, 2), (48109, 2), (48024, 2),
    (47898, 2), (48316, 2), (48153, 2), (48418, 2), (48106, 2), (48244, 2), (48379, 2), (48648, 2),
    (48358, 2), (48781, 2), (48030, 2), (48193, 2), (48018, 2), (48204, 2), (48151, 2), (48576, 2),
    (48135, 2), (48535, 2), (48081, 2), (48040, 2), (48246, 2), (48369, 2), (48391, 2), (48544, 2),
    (48345, 2), (48285, 2), (48289, 2), (48643, 2), (49321, 2), (48864, 2), (48136, 2), (48076, 2),
    (48498, 2), (48201, 2), (48250, 2), (48990, 2), (48199, 2), (48618, 2), (48745, 2), (48181, 2),
    (48424, 2), (48279, 2), (48678, 2), (48736, 2), (48475, 2), (49003, 2), (48850, 2), (48466, 2),
    (48694, 2), (48600, 2), (48538, 2), (48726, 2), (48331, 2), (48463, 2), (48540, 2), (48711, 2),
    (48564, 2), (48729, 2), (49810, 2), (48268, 2), (48628, 2), (48804, 2), (49044, 2), (48916, 2),
    (49249, 2), (48645, 2), (48421, 2), (48411, 2), (48516, 2), (48738, 2), (49188, 2), (48838, 2),
    (48708, 2), (48523, 2), (48661, 2)
  ]

private def checkQ (cb : ℕ × ℕ) : Bool :=
  let c := cb.1
  let b := cb.2
  let q := 2 * c * 120011 + 1
  let mk := modPow b (2 * c) q
  decide (11489126294 < q) && decide (q < 120011 * 120011) &&
  decide (0 < mk) && (modPow mk 120011 q == 1) && (Nat.gcd (mk - 1) q == 1)

private lemma all_q_ok : qTable.all checkQ = true := by decide +kernel

private lemma q_prime_of_mem {c b : ℕ} (hmem : (c, b) ∈ qTable) :
    (2 * c * 120011 + 1).Prime ∧ 11489126294 < 2 * c * 120011 + 1 := by
  have h := List.all_eq_true.mp all_q_ok (c, b) hmem
  unfold checkQ at h
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
  obtain ⟨⟨⟨⟨hlo, hhi⟩, hpos⟩, hferm'⟩, hgcd⟩ := h
  set q := 2 * c * 120011 + 1
  have hfac : q - 1 = (2 * c) * 120011 := Nat.add_sub_cancel (2 * c * 120011) 1
  have hferm : modPow b (q - 1) q = 1 := by
    rw [hfac]
    exact modPow_mul_eq b (2 * c) 120011 q hferm'
  exact ⟨pocklington_prime (by omega) base_s_prime hfac hhi hferm hgcd hpos, hlo⟩

private def qVal (idx : ℕ) : ℕ :=
  match qTable[idx]? with
  | some (c, _) => 2 * c * 120011 + 1
  | none => 0

private lemma qVal_prime {idx : ℕ} (hidx : idx < qTable.length) :
    (qVal idx).Prime ∧ 11489126294 < qVal idx := by
  unfold qVal
  have hget : qTable[idx]? = some qTable[idx] := List.getElem?_eq_getElem hidx
  rw [hget]
  exact q_prime_of_mem (List.getElem_mem hidx)

private def witIdx : List ℕ :=
  [
    0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 6, 11, 12, 12, 13, 14, 15, 16, 17, 18, 19, 15, 20, 21,
    22, 18, 23, 8, 24, 23, 25, 26, 18, 14, 27, 28, 4, 20, 20, 24, 7, 29, 8, 30, 31, 25, 24, 29, 26,
    18, 28, 24, 32, 33, 34, 12, 35, 36, 24, 28, 12, 23, 16, 25, 20, 37, 34, 20, 36, 13, 38, 16, 0, 19,
    13, 5, 39, 9, 14, 40, 20, 10, 8, 13, 29, 41, 16, 0, 42, 18, 8, 24, 43, 44, 37, 18, 8, 16, 7,
    4, 45, 46, 21, 42, 6, 8, 31, 47, 29, 48, 6, 49, 22, 1, 43, 22, 50, 12, 51, 14, 43, 52, 18, 13,
    22, 33, 38, 53, 18, 37, 42, 16, 15, 24, 19, 23, 6, 43, 9, 0, 18, 43, 54, 14, 43, 16, 28, 55, 36,
    23, 45, 56, 40, 13, 11, 20, 54, 40, 48, 38, 41, 16, 36, 51, 18, 57, 43, 49, 17, 25, 14, 20, 8, 14,
    58, 18, 15, 4, 1, 42, 59, 36, 16, 42, 21, 16, 42, 8, 15, 55, 54, 20, 36, 26, 55, 29, 36, 13, 24,
    17, 60, 36, 61, 54, 58, 7, 4, 57, 6, 34, 24, 28, 22, 23, 5, 12, 2, 8, 18, 42, 62, 38, 63, 12,
    6, 8, 8, 16, 1, 24, 58, 64, 36, 34, 63, 40, 6, 8, 65, 23, 13, 36, 66, 4, 22, 26, 32, 31, 26,
    10, 18, 67, 8, 24, 63, 46, 8, 42, 36, 6, 12, 42, 16, 6, 4, 16, 40, 13, 15, 66, 24, 17, 22, 24,
    18, 68, 36, 63, 22, 20, 69, 10, 60, 70, 23, 57, 6, 15, 10, 44, 16, 8, 18, 7, 34, 24, 16, 43, 71,
    15, 60, 7, 4, 14, 21, 29, 42, 8, 15, 72, 8, 6, 58, 8, 6, 14, 17, 13, 63, 34, 66, 4, 37, 15,
    11, 12, 6, 63, 12, 68, 1, 1, 16, 55, 73, 40, 37, 74, 4, 75, 24, 15, 13, 56, 65, 24, 45, 42, 76,
    36, 32, 14, 16, 18, 2, 38, 6, 55, 34, 28, 54, 9, 18, 8, 24, 77, 43, 16, 0, 7, 8, 6, 34, 18,
    23, 14, 8, 7, 13, 34, 12, 37, 34, 32, 23, 29, 20, 4, 34, 26, 23, 15, 51, 42, 18, 18, 43, 16, 61,
    24, 58, 45, 34, 1, 12, 42, 8, 13, 4, 34, 61, 7, 17, 12, 34, 78, 6, 60, 23, 27, 38, 17, 65, 1,
    1, 79, 40, 18, 45, 1, 36, 38, 42, 24, 4, 55, 8, 13, 13, 18, 6, 24, 78, 36, 15, 58, 9, 4, 58,
    4, 13, 16, 57, 1, 24, 36, 14, 10, 44, 60, 49, 54, 22, 55, 16, 1, 6, 58, 34, 80, 12, 4, 55, 43,
    30, 81, 6, 28, 43, 20, 23, 24, 13, 23, 1, 80, 12, 70, 43, 82, 28, 63, 26, 8, 12, 64, 24, 18, 24,
    40, 18, 83, 76, 46, 26, 24, 55, 10, 18, 84, 12, 26, 8, 34, 85, 15, 14, 35, 36, 9, 0, 37, 26, 18,
    8, 12, 24, 77, 23, 34, 60, 20, 28, 15, 4, 28, 12, 14, 60, 16, 9, 20, 2, 19, 16, 5, 12, 32, 8,
    15, 6, 8, 14, 21, 37, 13, 43, 17, 1, 8, 12, 22, 36, 36, 26, 20, 86, 20, 8, 15, 29, 13, 83, 4,
    34, 60, 13, 14, 43, 1, 11, 79, 34, 6, 5, 26, 8, 16, 13, 18, 87, 40, 54, 6, 88, 23, 55, 22, 8,
    25, 28, 8, 15, 40, 18, 83, 13, 16, 10, 40, 18, 25, 54, 6, 6, 14, 13, 16, 13, 40, 34, 23, 20, 55,
    39, 44, 4, 12, 18, 8, 29, 8, 15, 13, 6, 38, 9, 89, 34, 20, 16, 10, 54, 7, 6, 12, 24, 90, 9,
    60, 42, 23, 46, 15, 14, 14, 8, 7, 60, 15, 1, 17, 38, 27, 8, 18, 54, 43, 6, 15, 20, 91, 7, 40,
    42, 67, 5, 49, 9, 36, 34, 89, 4, 36, 14, 24, 24, 7, 23, 16, 1, 25, 8, 50, 40, 15, 63, 28, 76,
    20, 34, 23, 9, 18, 21, 10, 43, 8, 17, 28, 22, 9, 14, 60, 76, 23, 12, 43, 6, 34, 37, 34, 55, 15,
    20, 34, 20, 92, 18, 4, 14, 90, 7, 13, 64, 12, 54, 24, 41, 40, 55, 12, 63, 22, 4, 42, 65, 30, 7,
    78, 36, 54, 26, 60, 22, 6, 38, 58, 93, 12, 23, 94, 38, 42, 23, 4, 0, 25, 38, 16, 31, 13, 24, 35,
    44, 18, 8, 7, 18, 22, 27, 20, 43, 51, 13, 43, 14, 16, 36, 43, 24, 16, 49, 22, 24, 20, 15, 40, 4,
    14, 1, 20, 57, 9, 14, 50, 54, 14, 18, 26, 43, 25, 18, 13, 8, 7, 14, 32, 95, 46, 60, 42, 55, 42,
    24, 63, 30, 43, 4, 34, 6, 73, 83, 14, 44, 49, 16, 71, 34, 24, 36, 54, 96, 43, 35, 6, 83, 16, 55,
    4, 32, 21, 10, 38, 0, 73, 24, 55, 97, 49, 24, 36, 4, 74, 29, 14, 78, 6, 27, 6, 42, 23, 6, 0,
    35, 28, 13, 18, 34, 46, 18, 54, 28, 18, 36, 55, 14, 20, 4, 18, 36, 40, 9, 18, 35, 38, 40, 10, 63,
    1, 0, 24, 57, 10, 24, 36, 17, 44, 14, 43, 7, 34, 12, 12, 28, 43, 38, 32, 33, 92, 83, 36, 65, 55,
    6, 11, 74, 58, 12, 36, 10, 38, 43, 15, 15, 50, 6, 1, 8, 15, 18, 40, 6, 35, 23, 98, 20, 24, 16,
    83, 24, 6, 89, 9, 28, 18, 36, 26, 49, 40, 4, 13, 18, 13, 18, 91, 12, 30, 38, 6, 1, 36, 54, 38,
    7, 0, 27, 32, 13, 15, 73, 13, 24, 9, 48, 18, 38, 42, 55, 36, 13, 10, 63, 55, 7, 36, 17, 18, 16,
    17
  ]

private def checkAt (i : ℕ) : Bool :=
  let n := 11489125293 + i
  let idx := witIdx.getD i 0
  let q := qVal idx
  let lo := n * n
  let hi := (n + 1) * (n + 1)
  let k := lo / (2 * q) + 1
  let p := 2 * k * q + 1
  let mk := modPow 2 (2 * k) p
  decide (idx < qTable.length) && decide (lo < p) && decide (p < hi) &&
  decide (0 < mk) && (modPow mk q p == 1) && (Nat.gcd (mk - 1) p == 1)

private def checkRange (start : ℕ) : ℕ → Bool
  | 0 => true
  | len + 1 => checkAt start && checkRange (start + 1) len

private lemma checkRange_spec (start len : ℕ) (h : checkRange start len = true) :
    ∀ i, start ≤ i → i < start + len → checkAt i = true := by
  induction len generalizing start with
  | zero => intro i h1 h2; omega
  | succ len ih =>
    rw [checkRange, Bool.and_eq_true] at h
    intro i h1 h2
    by_cases heq : i = start
    · subst heq; exact h.1
    · exact ih (start + 1) h.2 i (by omega) (by omega)

private lemma chunk0 : checkRange 0 200 = true := by decide +kernel
private lemma chunk1 : checkRange 200 200 = true := by decide +kernel
private lemma chunk2 : checkRange 400 200 = true := by decide +kernel
private lemma chunk3 : checkRange 600 200 = true := by decide +kernel
private lemma chunk4 : checkRange 800 201 = true := by decide +kernel

private lemma all_checkAt (i : ℕ) (hi : i ≤ 1000) : checkAt i = true := by
  by_cases h0 : i < 200
  · exact checkRange_spec 0 200 chunk0 i (by omega) h0
  by_cases h1 : i < 400
  · exact checkRange_spec 200 200 chunk1 i (by omega) h1
  by_cases h2 : i < 600
  · exact checkRange_spec 400 200 chunk2 i (by omega) h2
  by_cases h3 : i < 800
  · exact checkRange_spec 600 200 chunk3 i (by omega) h3
  exact checkRange_spec 800 201 chunk4 i (by omega) (by omega)

end OMA.Proof_OeisA53000_R1_H2_R1_H3_R1_H1

open OMA.Proof_OeisA53000_R1_H2_R1_H3_R1_H1 in
theorem OMA.solution : OMA.R_OeisA53000_conjecture_R1_H2_R1_H3_R1.H1 := by
  intro n hlo hhi
  set i := n - 11489125293
  have hn : 11489125293 + i = n := by omega
  have hok := all_checkAt i (by omega)
  unfold checkAt at hok
  rw [hn] at hok
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hok
  obtain ⟨⟨⟨⟨⟨hidx, hp_lo⟩, hp_hi⟩, hpos⟩, hferm'⟩, hgcd⟩ := hok
  set idx := witIdx.getD i 0
  set q := qVal idx
  set k := n * n / (2 * q) + 1
  set p := 2 * k * q + 1
  have ⟨hq_prime, hq_gt⟩ := qVal_prime hidx
  have hp_lt_qsq : p < q * q := by
    have hlt : n + 1 < q := lt_of_le_of_lt (by omega : n + 1 ≤ 11489126294) hq_gt
    exact lt_trans hp_hi (Nat.mul_lt_mul'' hlt hlt)
  have hfac : p - 1 = (2 * k) * q := Nat.add_sub_cancel (2 * k * q) 1
  have hferm : modPow 2 (p - 1) p = 1 := by
    rw [hfac]
    exact modPow_mul_eq 2 (2 * k) q p hferm'
  have hp2 : 2 ≤ p := by
    have hq2 := hq_prime.two_le
    have hk1 : 1 ≤ k := Nat.succ_le_succ (Nat.zero_le _)
    dsimp only [p]
    nlinarith
  have hp_prime : p.Prime :=
    pocklington_prime hp2 hq_prime hfac hp_lt_qsq hferm hgcd hpos
  refine ⟨p, hp_prime, ?_, ?_⟩
  · simpa [sq] using hp_lo
  · simpa [sq] using hp_hi

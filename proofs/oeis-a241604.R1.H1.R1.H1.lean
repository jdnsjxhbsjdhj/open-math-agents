import OMAReductions.R_oeis_a241604_R1_H1_R1
import Mathlib.FieldTheory.Finite.Basic

-- Step oeis-a241604.R1.H1.R1.H1: hypothesis H1 of reduction oeis-a241604.R1.H1.R1
-- Credit: @chrisneeley

open OMA.S_oeis_a241604

private def trialOdd : ℕ → ℕ → ℕ → Bool
  | 0, _, _ => false
  | fuel + 1, n, d =>
    if d * d > n then true
    else if n % d == 0 then false
    else trialOdd fuel n (d + 2)

private def fastPrime (n : ℕ) : Bool :=
  if n < 2 then false
  else if n == 2 then true
  else if n % 2 == 0 then false
  else trialOdd 25 n 3

private lemma trialOdd_true (fuel n d : ℕ) (hd : 3 ≤ d) (hodd : d % 2 = 1)
    (h : trialOdd fuel n d = true) :
    ∀ k, d ≤ k → k % 2 = 1 → k * k ≤ n → ¬ k ∣ n := by
  induction fuel generalizing d with
  | zero => simp [trialOdd] at h
  | succ fuel ih =>
    simp only [trialOdd] at h
    split_ifs at h with h1 h2
    · intro k hk1 _ hk2
      have : d * d ≤ k * k := Nat.mul_le_mul hk1 hk1
      omega
    · intro k hk1 hkodd hk2
      rcases eq_or_lt_of_le hk1 with rfl | hlt
      · intro hdvd
        have hmod : n % d = 0 := Nat.mod_eq_zero_of_dvd hdvd
        simp [hmod] at h2
      · exact ih (d + 2) (by omega) (by omega) h k (by omega) hkodd hk2

private lemma fastPrime_sound (n : ℕ) (h : fastPrime n = true) : n.Prime := by
  unfold fastPrime at h
  split_ifs at h with h1 h2 h3
  · have : n = 2 := by simpa using h2
    subst this; decide
  · have hall := trialOdd_true 25 n 3 (by omega) (by omega) h
    have hn2 : 2 < n := by
      have : n ≠ 2 := by simpa using h2
      omega
    have hnodd : n % 2 ≠ 0 := by simpa using h3
    rw [Nat.prime_def_lt]
    refine ⟨by omega, fun m hmlt hm => ?_⟩
    by_contra hne
    rcases lt_or_gt_of_ne hne with hm0 | hm1
    · have : m = 0 := by omega
      subst this; simp at hm; omega
    · obtain ⟨q, hq⟩ := hm
      have hq2 : 2 ≤ q := by nlinarith
      have hmodd : m % 2 = 1 := by
        by_contra hev
        have h2m : 2 ∣ m := Nat.dvd_of_mod_eq_zero (by omega)
        have h2n : 2 ∣ n := h2m.trans ⟨q, hq⟩
        exact hnodd (Nat.mod_eq_zero_of_dvd h2n)
      have hqodd : q % 2 = 1 := by
        by_contra hev
        have h2q : 2 ∣ q := Nat.dvd_of_mod_eq_zero (by omega)
        have h2n : 2 ∣ n := h2q.trans ⟨m, by rw [Nat.mul_comm]; exact hq⟩
        exact hnodd (Nat.mod_eq_zero_of_dvd h2n)
      rcases le_or_gt (m * m) n with hmm | hmm
      · exact hall m (by omega) hmodd hmm ⟨q, hq⟩
      · have hqq : q * q ≤ n := by nlinarith
        exact hall q (by omega) hqodd hqq ⟨m, by rw [Nat.mul_comm]; exact hq⟩

private lemma fastPrime_complete (n : ℕ) (hlt : n < 2000) (hp : n.Prime) : fastPrime n = true := by
  have h1 : ¬ n < 2 := by have := hp.two_le; omega
  unfold fastPrime
  rw [if_neg h1]
  by_cases h2 : n = 2
  · subst h2; simp
  · have h2b : (n == 2) = false := beq_false_of_ne h2
    rw [if_neg (by simp [h2b])]
    have hodd : n % 2 ≠ 0 := by
      have := hp.eq_two_or_odd; omega
    have h3b : (n % 2 == 0) = false := beq_false_of_ne hodd
    rw [if_neg (by simp [h3b])]
    have haux : ∀ fuel d, 3 ≤ d → d % 2 = 1 → (d + 2 * fuel) * (d + 2 * fuel) > n →
        trialOdd (fuel + 1) n d = true := by
      intro fuel
      induction fuel with
      | zero =>
        intro d _ _ hgt
        simp only [trialOdd, mul_zero, add_zero] at hgt ⊢
        rw [if_pos hgt]
      | succ fuel ih =>
        intro d hd hdo hgt
        rw [trialOdd]
        split_ifs with hsq hdvd
        · rfl
        · exfalso
          have hmod0 : n % d = 0 := by simpa using hdvd
          have hdvd' : d ∣ n := Nat.dvd_of_mod_eq_zero hmod0
          rcases hp.eq_one_or_self_of_dvd d hdvd' with rfl | rfl
          · omega
          · nlinarith
        · exact ih (d + 2) (by omega) (by omega) (by nlinarith)
    exact haux 24 3 (by omega) (by omega) (by omega)

private def modPow : ℕ → ℕ → ℕ → ℕ → ℕ
  | 0, _, _, _ => 1
  | fuel + 1, a, e, m =>
    if e == 0 then 1 % m
    else
      let half := modPow fuel ((a * a) % m) (e / 2) m
      if e % 2 == 1 then (half * (a % m)) % m else half

private lemma modPow_lt (fuel a e m : ℕ) (hm : 2 ≤ m) (hfuel : e < 2 ^ fuel) :
    modPow fuel a e m < m := by
  induction fuel generalizing a e with
  | zero => simp [modPow]; omega
  | succ fuel ih =>
    simp only [modPow]
    by_cases he : e = 0
    · subst he; simp; exact Nat.mod_lt 1 (by omega)
    · have hbeq : (e == 0) = false := beq_false_of_ne he
      simp only [hbeq, Bool.false_eq_true, ↓reduceIte]
      have hlt : e / 2 < 2 ^ fuel := by
        have : 2 ^ (fuel + 1) = 2 * 2 ^ fuel := by ring
        omega
      by_cases hodd : e % 2 = 1
      · have hbeqo : (e % 2 == 1) = true := by simp [hodd]
        simp only [hbeqo, ↓reduceIte]
        exact Nat.mod_lt _ (by omega)
      · have hbeqo : (e % 2 == 1) = false := beq_false_of_ne hodd
        simp only [hbeqo, Bool.false_eq_true, ↓reduceIte]
        exact ih _ _ hlt

private lemma modPow_zmod (fuel a e m : ℕ) (hfuel : e < 2 ^ fuel) :
    ((modPow fuel a e m : ℕ) : ZMod m) = ((a : ZMod m) ^ e) := by
  induction fuel generalizing a e with
  | zero =>
    have he : e = 0 := by omega
    subst he; simp [modPow]
  | succ fuel ih =>
    simp only [modPow]
    by_cases he : e = 0
    · subst he; simp
    · have hbeq : (e == 0) = false := beq_false_of_ne he
      simp only [hbeq, Bool.false_eq_true, ↓reduceIte]
      have hlt : e / 2 < 2 ^ fuel := by
        have : 2 ^ (fuel + 1) = 2 * 2 ^ fuel := by ring
        omega
      have ih1 := ih ((a * a) % m) (e / 2) hlt
      have hcast_aa : (((a * a) % m : ℕ) : ZMod m) = (a : ZMod m) * (a : ZMod m) := by
        rw [ZMod.natCast_mod]; push_cast; rfl
      rw [hcast_aa] at ih1
      by_cases hodd : e % 2 = 1
      · have hbeqo : (e % 2 == 1) = true := by simp [hodd]
        simp only [hbeqo, ↓reduceIte]
        rw [ZMod.natCast_mod]; push_cast
        rw [ih1, ZMod.natCast_mod]
        have hdecomp : e = 2 * (e / 2) + 1 := by omega
        conv_rhs => rw [hdecomp]
        rw [pow_add, pow_one, pow_mul, sq]
      · have hbeqo : (e % 2 == 1) = false := beq_false_of_ne hodd
        simp only [hbeqo, Bool.false_eq_true, ↓reduceIte]
        rw [ih1]
        have hdecomp : e = 2 * (e / 2) := by omega
        conv_rhs => rw [hdecomp]
        rw [pow_mul, sq]

private lemma not_isSquare_of_modPow (p a : ℕ) (hp : p.Prime) (hp2 : 2 < p)
    (ha0 : a % p ≠ 0) (hlt : (p - 1) / 2 < 2 ^ 12)
    (hmp : modPow 12 a ((p - 1) / 2) p ≠ 1) : ¬ IsSquare ((a : ℕ) : ZMod p) := by
  have : Fact p.Prime := ⟨hp⟩
  rintro ⟨x, hx⟩
  have hane : ((a : ℕ) : ZMod p) ≠ 0 := by
    intro h0; rw [ZMod.natCast_eq_zero_iff] at h0; exact ha0 (Nat.mod_eq_zero_of_dvd h0)
  have hxne : x ≠ 0 := by intro h0; subst h0; simp at hx; exact hane hx
  have hflt : x ^ (p - 1) = 1 := ZMod.pow_card_sub_one_eq_one hxne
  have heven : 2 * ((p - 1) / 2) = p - 1 := by
    have := hp.eq_two_or_odd; omega
  have hsq : ((a : ℕ) : ZMod p) ^ ((p - 1) / 2) = 1 := by
    rw [hx, ← sq, ← pow_mul, heven, hflt]
  rw [← modPow_zmod 12 a ((p - 1) / 2) p hlt] at hsq
  have hmlt := modPow_lt 12 a ((p - 1) / 2) p (by omega) hlt
  have hval := congrArg ZMod.val hsq
  rw [ZMod.val_natCast_of_lt hmlt, ZMod.val_one] at hval
  exact hmp hval

private def primes302 : List ℕ := [
  2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 241, 251, 257, 263, 269, 271, 277, 281, 283, 293, 307, 311, 313, 317, 331, 337, 347, 349, 353, 359, 367, 373, 379, 383, 389, 397, 401, 409, 419, 421, 431, 433, 439, 443, 449, 457, 461, 463, 467, 479, 487, 491, 499, 503, 509, 521, 523, 541, 547, 557, 563, 569, 571, 577, 587, 593, 599, 601, 607, 613, 617, 619, 631, 641, 643, 647, 653, 659, 661, 673, 677, 683, 691, 701, 709, 719, 727, 733, 739, 743, 751, 757, 761, 769, 773, 787, 797, 809, 811, 821, 823, 827, 829, 839, 853, 857, 859, 863, 877, 881, 883, 887, 907, 911, 919, 929, 937, 941, 947, 953, 967, 971, 977, 983, 991, 997, 1009, 1013, 1019, 1021, 1031, 1033, 1039, 1049, 1051, 1061, 1063, 1069, 1087, 1091, 1093, 1097, 1103, 1109, 1117, 1123, 1129, 1151, 1153, 1163, 1171, 1181, 1187, 1193, 1201, 1213, 1217, 1223, 1229, 1231, 1237, 1249, 1259, 1277, 1279, 1283, 1289, 1291, 1297, 1301, 1303, 1307, 1319, 1321, 1327, 1361, 1367, 1373, 1381, 1399, 1409, 1423, 1427, 1429, 1433, 1439, 1447, 1451, 1453, 1459, 1471, 1481, 1483, 1487, 1489, 1493, 1499, 1511, 1523, 1531, 1543, 1549, 1553, 1559, 1567, 1571, 1579, 1583, 1597, 1601, 1607, 1609, 1613, 1619, 1621, 1627, 1637, 1657, 1663, 1667, 1669, 1693, 1697, 1699, 1709, 1721, 1723, 1733, 1741, 1747, 1753, 1759, 1777, 1783, 1787, 1789, 1801, 1811, 1823, 1831, 1847, 1861, 1867, 1871, 1873, 1877, 1879, 1889, 1901, 1907, 1913, 1931, 1933, 1949, 1951, 1973, 1979, 1987, 1993, 1997
]

private def isSorted : List ℕ → Bool
  | [] => true
  | [_] => true
  | a :: b :: rest => decide (a < b) && isSorted (b :: rest)

private lemma isSorted_nodup (l : List ℕ) (h : isSorted l = true) : l.Nodup := by
  have hpair : l.Pairwise (· < ·) := by
    induction l with
    | nil => simp
    | cons a tl ih =>
      cases tl with
      | nil => simp
      | cons b rest =>
        simp only [isSorted, Bool.and_eq_true, decide_eq_true_eq] at h
        have htl := ih h.2
        rw [List.pairwise_cons] at htl ⊢
        refine ⟨fun x hx => ?_, List.pairwise_cons.mpr htl⟩
        simp only [List.mem_cons] at hx
        rcases hx with rfl | hx
        · exact h.1
        · exact lt_trans h.1 (htl.1 x hx)
  exact hpair.imp (fun h => ne_of_lt h)

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 20000 in
private lemma primes302_ok :
    decide (primes302.length = 302) && isSorted primes302 &&
    primes302.all (fun p => fastPrime p && decide (p < 1998)) = true := by
  decide

private lemma count_primes_ge : 302 ≤ Nat.count Nat.Prime 1998 := by
  have h := primes302_ok
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
  rcases h with ⟨⟨hlen, hsort⟩, hall⟩
  have hnodup : primes302.Nodup := isSorted_nodup primes302 hsort
  have hsub : primes302.toFinset ⊆ (Finset.range 1998).filter Nat.Prime := by
    intro p hp
    rw [List.mem_toFinset] at hp
    have hp' := hall p hp
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hp'.2, fastPrime_sound p hp'.1⟩
  have hcard : 302 ≤ ((Finset.range 1998).filter Nat.Prime).card := by
    calc 302 = primes302.length := hlen.symm
      _ = primes302.toFinset.card := (List.toFinset_card_of_nodup hnodup).symm
      _ ≤ ((Finset.range 1998).filter Nat.Prime).card := Finset.card_le_card hsub
  rwa [Nat.count_eq_card_filter_range]

private def witnessK : ℕ → ℕ
  | 241 => 7
  | 409 => 7
  | 601 => 8
  | 769 => 7
  | 1009 => 7
  | 1129 => 7
  | 1201 => 7
  | 1249 => 8
  | 1321 => 7
  | 1489 => 7
  | 1609 => 8
  | 1801 => 7
  | _ => 0

private def checkP (p : ℕ) : Bool :=
  if !(fastPrime p && decide (p % 24 = 1 ∧ (p % 5 = 1 ∨ p % 5 = 4))) then true
  else
    let k := witnessK p
    let fk := Nat.fib k
    decide (2 < p ∧ 2 * fk < p ∧ fk % p ≠ 0 ∧ (p - 1) / 2 < 2 ^ 12 ∧
      modPow 12 fk ((p - 1) / 2) p ≠ 1)

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 20000 in
private lemma all_p_ok : (List.range 1998).all checkP = true := by
  decide

theorem OMA.solution : OMA.R_oeis_a241604_R1_H1_R1.H1 := by
  intro n hlo hhi hmod24 hmod5
  have hp : (pr n).Prime := Nat.prime_nth_prime (n - 1)
  have hlt : pr n < 1998 := by
    have hcnt : n - 1 < Nat.count Nat.Prime 1998 := by
      have := count_primes_ge; omega
    exact Nat.nth_lt_of_lt_count hcnt
  have hcheck := List.all_eq_true.mp all_p_ok (pr n) (List.mem_range.mpr hlt)
  have hfp : fastPrime (pr n) = true := fastPrime_complete (pr n) (by omega) hp
  unfold checkP at hcheck
  have hcond : (fastPrime (pr n) && decide (pr n % 24 = 1 ∧ (pr n % 5 = 1 ∨ pr n % 5 = 4))) = true := by
    simp [hfp, hmod24, hmod5]
  simp only [hcond, Bool.not_true, Bool.false_eq_true, ↓reduceIte, decide_eq_true_eq] at hcheck
  rcases hcheck with ⟨hp2, hfiblt, hne0, hdivlt, hmp⟩
  exact ⟨witnessK (pr n), hfiblt, not_isSquare_of_modPow (pr n) (Nat.fib (witnessK (pr n))) hp hp2 hne0 hdivlt hmp⟩

import OMAReductions.R_oeis_a398551_R1_H2_R2_H1_R1

-- Step oeis-a398551.R1.H2.R2.H1.R1.H1 of A398551: for admissible even n in (5000, 200000]
-- excluding 7232, 7472, 10202, proper prime powers account for strictly less than half of
-- the good prime-power representations n = p + q.
-- Credit: @k-karthik-pai
-- Source: https://oeis.org/A398551
-- Source: reductions/oeis-a398551.R1.H2.R2.H1.R1.lean by @TheBeems

/- Odd primes < 200000 are certified by a binary-doubling Sieve of Eratosthenes bitmask
using the 85 odd primes < 448. Intersecting with the 210 good odd residue classes mod 2310
(periodic with period 1155 in k where p = 2k + 1) yields the bitmask gpMask of good odd
primes < 200000. Only 32 proper prime powers <= 200000 satisfy the local gcd condition, so
a 6-bit bit-sliced counter over those 32 shifts computes D.card simultaneously for every
even n = 2m <= 200000. A second saturating 6-bit bit-sliced counter over good odd primes
p < 20000 (with p < n/2) certifies D.card < |{p < n/2 : p, n - p good primes}|, hence
2 * D.card < S.card, for all 94255 admissible even n outside 32 exceptions.
The 32 exceptions are checked directly against gpMask and the 32 proper prime powers. -/

namespace Iso398551

private abbrev good (p : ℕ) : Prop :=
  15 ≤ p ∧ Nat.gcd p 2310 = 1 ∧ 1 < Nat.gcd (p - 2) 2310 ∧ 1 < Nat.gcd (p + 2) 2310

private def goodModB (r : ℕ) : Bool :=
  decide (Nat.gcd r 2310 = 1) && decide (1 < Nat.gcd (r + 2308) 2310) &&
    decide (1 < Nat.gcd (r + 2) 2310)

private def goodB (p : ℕ) : Bool :=
  decide (15 ≤ p) && decide (Nat.gcd p 2310 = 1) &&
    decide (1 < Nat.gcd (p - 2) 2310) && decide (1 < Nat.gcd (p + 2) 2310)

private theorem goodB_iff (p : ℕ) : goodB p = true ↔ good p := by
  simp [goodB, good, and_assoc]

private theorem goodModB_eq_goodB {p : ℕ} (hp : 15 ≤ p) :
    goodModB (p % 2310) = goodB p := by
  have h1 : Nat.gcd (p % 2310) 2310 = Nat.gcd p 2310 := by
    rw [← Nat.gcd_rec 2310 p, Nat.gcd_comm]
  have h2 : Nat.gcd (p % 2310 + 2308) 2310 = Nat.gcd (p - 2) 2310 := by
    have hmod : (p % 2310 + 2308) % 2310 = (p - 2) % 2310 := by omega
    rw [Nat.gcd_comm (p % 2310 + 2308) 2310, Nat.gcd_rec 2310 (p % 2310 + 2308),
      hmod, ← Nat.gcd_rec 2310 (p - 2), Nat.gcd_comm]
  have h3 : Nat.gcd (p % 2310 + 2) 2310 = Nat.gcd (p + 2) 2310 := by
    have hmod : (p % 2310 + 2) % 2310 = (p + 2) % 2310 := by omega
    rw [Nat.gcd_comm (p % 2310 + 2) 2310, Nat.gcd_rec 2310 (p % 2310 + 2),
      hmod, ← Nat.gcd_rec 2310 (p + 2), Nat.gcd_comm]
  simp only [goodModB, goodB, decide_eq_true hp, Bool.true_and, h1, h2, h3]

private theorem goodModB_odd {r : ℕ} (h : goodModB r = true) : r % 2 = 1 := by
  simp only [goodModB, Bool.and_eq_true, decide_eq_true_eq] at h
  rcases Nat.mod_two_eq_zero_or_one r with h0 | h1
  · exfalso
    have hd : 2 ∣ Nat.gcd r 2310 := Nat.dvd_gcd (Nat.dvd_of_mod_eq_zero h0) (by decide)
    rw [h.1.1] at hd
    norm_num at hd
  · exact h1

private theorem good_odd {p : ℕ} (h : good p) : p % 2 = 1 := by
  have hm : goodModB (p % 2310) = true := by
    rw [goodModB_eq_goodB h.1, goodB_iff]
    exact h
  have := goodModB_odd hm
  omega

private def oddPrimesLt448 : List ℕ :=
[
  3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47,
  53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109,
  113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191,
  193, 197, 199, 211, 223, 227, 229, 233, 239, 241, 251, 257, 263, 269,
  271, 277, 281, 283, 293, 307, 311, 313, 317, 331, 337, 347, 349, 353,
  359, 367, 373, 379, 383, 389, 397, 401, 409, 419, 421, 431, 433, 439,
  443]

private theorem oddPrimes_complete :
    ∀ n : Fin 448, 2 < n.val → n.val % 2 = 1 →
      (∀ d : Fin 22, 2 ≤ d.val → d.val < n.val → n.val % d.val ≠ 0) →
      n.val ∈ oddPrimesLt448 := by
  decide +kernel

private def primeLt448B (p : ℕ) : Bool :=
  decide (2 ≤ p) && decide (p < 448) &&
    (List.range 22).all (fun d => decide (d < 2 ∨ p ≤ d ∨ p % d ≠ 0))

private theorem primeLt448B_sound {p : ℕ} (h : primeLt448B p = true) : p.Prime := by
  simp only [primeLt448B, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
    List.mem_range] at h
  obtain ⟨⟨h2, h448⟩, hall⟩ := h
  by_contra hn
  have hmf : p.minFac.Prime := Nat.minFac_prime (by omega)
  have hdvd : p.minFac ∣ p := Nat.minFac_dvd p
  have hsq : p.minFac ^ 2 ≤ p := Nat.minFac_sq_le_self (by omega) hn
  have hlt22 : p.minFac < 22 := by
    by_contra hc
    have hpow : 484 ≤ p.minFac ^ 2 := by simpa using Nat.pow_le_pow_left (by omega : 22 ≤ p.minFac) 2
    omega
  have hltp : p.minFac < p := by
    have : p.minFac * p.minFac ≤ p := by rwa [← sq]
    have := hmf.two_le
    nlinarith
  have hmod : p % p.minFac = 0 := Nat.mod_eq_zero_of_dvd hdvd
  rcases hall p.minFac hlt22 with ha | hb | hc
  · have := hmf.two_le; omega
  · omega
  · exact hc hmod

/-- Binary-doubling periodic bitmask: bits `0, d, 2d, ..., (k-1)d` are set. -/
private def stripe (d : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 0
  | fuel + 1, k =>
    if k = 0 then 0
    else if k = 1 then 1
    else
      let h := k / 2
      let s := stripe d fuel h
      let both := s ||| (s <<< (d * h))
      if k % 2 = 0 then both else both ||| (2 ^ (d * (k - 1)))

private theorem stripe_bit (d : ℕ) :
    ∀ (fuel k i : ℕ), k < 2 ^ fuel → i < k → (stripe d fuel k).testBit (d * i) = true
  | 0, k, i, hk, hi => by omega
  | fuel + 1, k, i, hk, hi => by
    unfold stripe
    by_cases h0 : k = 0
    · omega
    rw [if_neg h0]
    by_cases h1 : k = 1
    · rw [if_pos h1]
      have : i = 0 := by omega
      subst this
      simp
    rw [if_neg h1]
    dsimp only
    have hlt : k / 2 < 2 ^ fuel := by
      have : 2 ^ (fuel + 1) = 2 * 2 ^ fuel := by rw [pow_succ']
      omega
    have hboth : ∀ j, j < 2 * (k / 2) →
        (stripe d fuel (k / 2) ||| (stripe d fuel (k / 2) <<< (d * (k / 2)))).testBit (d * j) = true := by
      intro j hj
      rw [Nat.testBit_or, Bool.or_eq_true]
      by_cases hj1 : j < k / 2
      · exact Or.inl (stripe_bit d fuel (k / 2) j hlt hj1)
      · right
        rw [Nat.testBit_shiftLeft, Bool.and_eq_true, decide_eq_true_eq]
        refine ⟨Nat.mul_le_mul_left d (by omega), ?_⟩
        rw [show d * j - d * (k / 2) = d * (j - k / 2) by rw [Nat.mul_sub_left_distrib]]
        exact stripe_bit d fuel (k / 2) (j - k / 2) hlt (by omega)
    by_cases he : k % 2 = 0
    · rw [if_pos he]
      exact hboth i (by omega)
    · rw [if_neg he, Nat.testBit_or, Bool.or_eq_true]
      by_cases hi2 : i < 2 * (k / 2)
      · exact Or.inl (hboth i hi2)
      · right
        have : i = k - 1 := by omega
        subst this
        exact Nat.testBit_two_pow_self

private def clearBits (a b : ℕ) : ℕ := a ^^^ (a &&& b)

private theorem testBit_clearBits (a b i : ℕ) :
    (clearBits a b).testBit i = (a.testBit i && !b.testBit i) := by
  unfold clearBits
  rw [Nat.testBit_xor, Nat.testBit_and]
  cases a.testBit i <;> cases b.testBit i <;> rfl

private theorem foldr_clear_sound (xs : List ℕ) (f : ℕ → ℕ) (init i : ℕ)
    (h : (xs.foldr (fun p acc => clearBits acc (f p)) init).testBit i = true) :
    init.testBit i = true ∧ ∀ p ∈ xs, (f p).testBit i = false := by
  induction xs with
  | nil => exact ⟨h, by simp⟩
  | cons x xs ih =>
    simp only [List.foldr_cons, testBit_clearBits, Bool.and_eq_true, Bool.not_eq_true'] at h
    obtain ⟨h1, h2⟩ := ih h.1
    refine ⟨h1, ?_⟩
    intro p hp
    rcases List.mem_cons.mp hp with rfl | hp
    · exact h.2
    · exact h2 p hp

/-- Bit `k` represents the odd integer `2*k + 1` for `1 ≤ k < 100000`. -/
private def primesMask : ℕ :=
  let allOdd := (2 ^ 99999 - 1) <<< 1
  oddPrimesLt448.foldr
    (fun p acc => clearBits acc (stripe p 17 (100000 / p + 1) <<< ((3 * p - 1) / 2)))
    allOdd

private theorem primesMask_sound {k : ℕ} (hk1 : 1 ≤ k) (hk2 : k < 100000)
    (h : primesMask.testBit k = true) : (2 * k + 1).Prime := by
  obtain ⟨-, hclear⟩ := foldr_clear_sound oddPrimesLt448 _ _ k h
  by_contra hn
  have hp : (2 * k + 1).minFac.Prime := Nat.minFac_prime (by omega)
  set p := (2 * k + 1).minFac with hp_def
  have hdvd : p ∣ 2 * k + 1 := Nat.minFac_dvd (2 * k + 1)
  have hsq : p ^ 2 ≤ 2 * k + 1 := Nat.minFac_sq_le_self (by omega) hn
  have hp_lt : p < 448 := by
    by_contra hc
    have hpow : 200704 ≤ p ^ 2 := by simpa using Nat.pow_le_pow_left (by omega : 448 ≤ p) 2
    omega
  have hp_odd : p % 2 = 1 := by
    rcases Nat.mod_two_eq_zero_or_one p with h0 | h1
    · exfalso
      obtain ⟨m, hm⟩ := hdvd
      have : (p * m) % 2 = 0 := by rw [Nat.mul_mod, h0]; simp
      omega
    · exact h1
  have hp_gt2 : 2 < p := by have := hp.two_le; omega
  have hp_mem : p ∈ oddPrimesLt448 := by
    apply oddPrimes_complete ⟨p, hp_lt⟩ hp_gt2 hp_odd
    intro d hd1 hd2 hmod
    have := Nat.dvd_of_mod_eq_zero hmod
    change d.val ∣ p at this
    change d.val < p at hd2
    rcases hp.eq_one_or_self_of_dvd d.val this with h1 | h2 <;> omega
  obtain ⟨m, hm⟩ := hdvd
  have hm_odd : m % 2 = 1 := by
    rcases Nat.mod_two_eq_zero_or_one m with h0 | h1
    · exfalso
      have : (p * m) % 2 = 0 := by rw [Nat.mul_mod, h0]; simp
      omega
    · exact h1
  have hm_ge : 3 ≤ m := by
    have : p * p ≤ p * m := by rw [← sq, ← hm]; exact hsq
    have : p ≤ m := Nat.le_of_mul_le_mul_left this (by omega)
    omega
  set i := (m - 3) / 2
  have hk_eq : k = (3 * p - 1) / 2 + p * i := by
    have hm_eq : m = 3 + 2 * i := by omega
    have h2 : 2 * ((3 * p - 1) / 2) = 3 * p - 1 := by omega
    have h1 : 2 * k + 1 = 3 * p + 2 * (p * i) := by rw [hm, hm_eq]; ring
    omega
  have hi_lt : i < 100000 / p + 1 := by
    have hpi : i * p ≤ 100000 := by
      have : p * i = i * p := Nat.mul_comm p i
      omega
    exact Nat.lt_succ_of_le ((Nat.le_div_iff_mul_le (show 0 < p by omega)).mpr hpi)
  have hK_lt : 100000 / p + 1 < 2 ^ 17 := by
    have : 100000 / p ≤ 100000 := Nat.div_le_self _ _
    omega
  have hbit : (stripe p 17 (100000 / p + 1) <<< ((3 * p - 1) / 2)).testBit k = true := by
    rw [Nat.testBit_shiftLeft, Bool.and_eq_true, decide_eq_true_eq]
    refine ⟨by omega, ?_⟩
    rw [show k - (3 * p - 1) / 2 = p * i by omega]
    exact stripe_bit p 17 (100000 / p + 1) i hK_lt hi_lt
  have hfalse := hclear p hp_mem
  rw [hfalse] at hbit
  cases hbit

/-- Binary-doubling repetition of a `w`-bit block `b`, `k` times. -/
private def repeatBlock (w b : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 0
  | fuel + 1, k =>
    if k = 0 then 0
    else if k = 1 then b
    else
      let h := k / 2
      let s := repeatBlock w b fuel h
      let both := s ||| (s <<< (w * h))
      if k % 2 = 0 then both else both ||| (b <<< (w * (k - 1)))

private theorem repeatBlock_high (w b : ℕ) (hb : b < 2 ^ w) :
    ∀ (fuel k i : ℕ), w * k ≤ i → (repeatBlock w b fuel k).testBit i = false
  | 0, _, _, _ => by simp [repeatBlock]
  | fuel + 1, k, i, hi => by
    unfold repeatBlock
    by_cases h0 : k = 0
    · simp [h0]
    rw [if_neg h0]
    by_cases h1 : k = 1
    · rw [if_pos h1]
      subst h1
      rw [Nat.mul_one] at hi
      exact Nat.testBit_lt_two_pow (lt_of_lt_of_le hb (Nat.pow_le_pow_right (by decide) hi))
    rw [if_neg h1]
    dsimp only
    have hboth : (repeatBlock w b fuel (k / 2) |||
        (repeatBlock w b fuel (k / 2) <<< (w * (k / 2)))).testBit i = false := by
      rw [Nat.testBit_or, Bool.or_eq_false_iff]
      refine ⟨repeatBlock_high w b hb fuel (k / 2) i (le_trans (Nat.mul_le_mul_left w (by omega)) hi), ?_⟩
      rw [Nat.testBit_shiftLeft]
      by_cases hle : w * (k / 2) ≤ i
      · simp only [decide_eq_true hle, Bool.true_and]
        exact repeatBlock_high w b hb fuel (k / 2) (i - w * (k / 2)) (by
          have : w * (k / 2) + w * (k / 2) ≤ w * k := by
            rw [← Nat.mul_add]
            exact Nat.mul_le_mul_left w (by omega)
          omega)
      · simp [hle]
    by_cases he : k % 2 = 0
    · rw [if_pos he]; exact hboth
    · rw [if_neg he, Nat.testBit_or, hboth, Bool.false_or, Nat.testBit_shiftLeft]
      by_cases hle : w * (k - 1) ≤ i
      · simp only [decide_eq_true hle, Bool.true_and]
        have hsub : w ≤ i - w * (k - 1) := by
          have : w * (k - 1) + w = w * k := by
            rw [← Nat.mul_succ, show (k - 1).succ = k by omega]
          omega
        exact Nat.testBit_lt_two_pow (lt_of_lt_of_le hb (Nat.pow_le_pow_right (by decide) hsub))
      · simp [hle]

private theorem repeatBlock_bit (w b : ℕ) (hb : b < 2 ^ w) :
    ∀ (fuel k i : ℕ), k < 2 ^ fuel → i < w * k →
      (repeatBlock w b fuel k).testBit i = b.testBit (i % w)
  | 0, k, i, hk, hi => by
    have : k = 0 := by omega
    subst this
    simp at hi
  | fuel + 1, k, i, hk, hi => by
    unfold repeatBlock
    by_cases h0 : k = 0
    · simp [h0] at hi
    rw [if_neg h0]
    by_cases h1 : k = 1
    · rw [if_pos h1]
      subst h1
      rw [Nat.mul_one] at hi
      rw [Nat.mod_eq_of_lt hi]
    rw [if_neg h1]
    dsimp only
    have hlt : k / 2 < 2 ^ fuel := by
      have : 2 ^ (fuel + 1) = 2 * 2 ^ fuel := by rw [pow_succ']
      omega
    have hboth : ∀ j, j < w * (2 * (k / 2)) →
        (repeatBlock w b fuel (k / 2) |||
          (repeatBlock w b fuel (k / 2) <<< (w * (k / 2)))).testBit j = b.testBit (j % w) := by
      intro j hj
      rw [Nat.testBit_or]
      by_cases hj1 : j < w * (k / 2)
      · have hhi : (repeatBlock w b fuel (k / 2) <<< (w * (k / 2))).testBit j = false := by
          rw [Nat.testBit_shiftLeft, Bool.and_eq_false_iff, decide_eq_false_iff_not]
          exact Or.inl (by omega)
        rw [hhi, Bool.or_false]
        exact repeatBlock_bit w b hb fuel (k / 2) j hlt hj1
      · have hlo : (repeatBlock w b fuel (k / 2)).testBit j = false :=
          repeatBlock_high w b hb fuel (k / 2) j (by omega)
        have hle : w * (k / 2) ≤ j := by omega
        rw [hlo, Bool.false_or, Nat.testBit_shiftLeft, decide_eq_true hle, Bool.true_and]
        have hj2 : j - w * (k / 2) < w * (k / 2) := by
          have : w * (2 * (k / 2)) = w * (k / 2) + w * (k / 2) := by ring
          omega
        rw [repeatBlock_bit w b hb fuel (k / 2) (j - w * (k / 2)) hlt hj2]
        congr 1
        have heq : j = (j - w * (k / 2)) + w * (k / 2) := by omega
        conv_rhs => rw [heq, Nat.add_mul_mod_self_left]
    by_cases he : k % 2 = 0
    · rw [if_pos he]
      exact hboth i (by
        have : 2 * (k / 2) = k := by omega
        rwa [this])
    · rw [if_neg he, Nat.testBit_or]
      by_cases hi2 : i < w * (2 * (k / 2))
      · have htail : (b <<< (w * (k - 1))).testBit i = false := by
          rw [Nat.testBit_shiftLeft, Bool.and_eq_false_iff, decide_eq_false_iff_not]
          left
          have h2k : 2 * (k / 2) = k - 1 := by omega
          rw [h2k] at hi2
          omega
        rw [htail, Bool.or_false]
        exact hboth i hi2
      · have h2k : 2 * (k / 2) = k - 1 := by omega
        have hle : w * (k - 1) ≤ i := by rw [h2k] at hi2; exact Nat.not_lt.mp hi2
        have hpref : (repeatBlock w b fuel (k / 2) |||
            (repeatBlock w b fuel (k / 2) <<< (w * (k / 2)))).testBit i = false := by
          rw [Nat.testBit_or, Bool.or_eq_false_iff]
          refine ⟨repeatBlock_high w b hb fuel (k / 2) i
              (le_trans (Nat.mul_le_mul_left w (by omega)) hle), ?_⟩
          rw [Nat.testBit_shiftLeft]
          have hle2 : w * (k / 2) ≤ i := le_trans (Nat.mul_le_mul_left w (by omega)) hle
          simp only [decide_eq_true hle2, Bool.true_and]
          exact repeatBlock_high w b hb fuel (k / 2) (i - w * (k / 2)) (by
            have : w * (k / 2) + w * (k / 2) = w * (k - 1) := by
              rw [← Nat.mul_add]; congr 1; omega
            omega)
        rw [hpref, Bool.false_or, Nat.testBit_shiftLeft, decide_eq_true hle, Bool.true_and]
        congr 1
        have hlt_w : i - w * (k - 1) < w := by
          have : w * (k - 1) + w = w * k := by
            rw [← Nat.mul_succ, show (k - 1).succ = k by omega]
          omega
        have heq : i = (i - w * (k - 1)) + w * (k - 1) := by omega
        conv_rhs => rw [heq, Nat.add_mul_mod_self_left]
        exact (Nat.mod_eq_of_lt hlt_w).symm

private def goodOddResList : List ℕ :=
[
  6, 11, 18, 23, 26, 33, 39, 41, 44, 48, 56, 63, 65, 78,
  81, 86, 105, 116, 123, 125, 128, 131, 138, 144, 146, 149, 153, 158,
  161, 165, 168, 176, 183, 186, 191, 198, 204, 221, 224, 228, 233, 243,
  249, 251, 254, 266, 270, 273, 275, 281, 288, 296, 303, 323, 326, 333,
  336, 338, 341, 348, 354, 356, 359, 363, 369, 371, 375, 378, 380, 386,
  389, 393, 396, 408, 431, 435, 438, 443, 446, 453, 455, 459, 461, 464,
  468, 476, 480, 483, 485, 488, 491, 498, 501, 506, 513, 534, 536, 543,
  548, 551, 554, 558, 564, 569, 573, 581, 585, 590, 596, 600, 603, 606,
  611, 618, 620, 641, 648, 653, 656, 663, 666, 669, 671, 674, 678, 686,
  690, 693, 695, 699, 701, 708, 711, 716, 719, 723, 746, 758, 761, 765,
  768, 774, 776, 779, 783, 785, 791, 795, 798, 800, 806, 813, 816, 818,
  821, 828, 831, 851, 858, 866, 873, 879, 881, 884, 888, 900, 903, 905,
  911, 921, 926, 930, 933, 950, 956, 963, 968, 971, 978, 986, 989, 993,
  996, 1001, 1005, 1008, 1010, 1016, 1023, 1026, 1029, 1031, 1038, 1049, 1068, 1073,
  1076, 1089, 1091, 1098, 1106, 1110, 1113, 1115, 1121, 1128, 1131, 1136, 1143, 1148]

private def goodResOdd : ℕ := 0x108109020a44040a00121000020040a48105221224040908104000244200829001128204040800009025204148828941224004000008909028a44044a48121020000140849104220221044908140000204240929101128a04848800001001224148a08941025204800008101020a44004a08021120001040848101224225040928100200004240028101128204840840
private def admRes : ℕ := 0x3fffffffffffffffffffffffff5ffffffffffffff5ffffffffffbffffdffffffffffffffffffffd7ffbfffffffffffff7fffffffebfffffffffafffffffd7ffffff5fffffffffffffffffffffffffaffffffebfffffff5fffffffffd7fffffffefffffffffffffdffebffffffffffffffffffffbffffdffffffffffaffffffffffffffafffffffffffffffffffffffffd
private def mask100k : ℕ := 2 ^ 100001 - 1

private theorem goodResOdd_lt : goodResOdd < 2 ^ 1155 := by decide +kernel
private theorem admRes_lt : admRes < 2 ^ 1155 := by decide +kernel

private theorem goodResOdd_eq (r : ℕ) (hr : r < 1155) :
    goodResOdd.testBit r = goodModB (2 * r + 1) := by
  have h : (List.range 1155).all (fun i => goodResOdd.testBit i == goodModB (2 * i + 1)) = true := by
    decide +kernel
  exact beq_iff_eq.mp (List.all_eq_true.mp h r (List.mem_range.mpr hr))

private theorem goodOddResList_complete :
    ∀ r : Fin 1155, goodResOdd.testBit r.val = true → r.val ∈ goodOddResList := by
  decide +kernel

private def admConv : ℕ :=
  goodOddResList.foldr (fun a acc => acc ||| (goodResOdd <<< (a + 1))) 0

private theorem admConv_ok :
    admRes &&& ((admConv ||| (admConv >>> 1155)) &&& (2 ^ 1155 - 1)) =
      (admConv ||| (admConv >>> 1155)) &&& (2 ^ 1155 - 1) := by
  decide +kernel

private theorem foldr_or_bit (xs : List ℕ) (f : ℕ → ℕ) (i : ℕ) {x : ℕ}
    (hx : x ∈ xs) (hb : (f x).testBit i = true) :
    (xs.foldr (fun a acc => acc ||| f a) 0).testBit i = true := by
  induction xs with
  | nil => cases hx
  | cons y ys ih =>
    simp only [List.foldr_cons, Nat.testBit_or, Bool.or_eq_true]
    rcases List.mem_cons.mp hx with rfl | hx
    · exact Or.inr hb
    · exact Or.inl (ih hx)

private theorem admRes_of_pair {r s : ℕ} (hr : r < 2310) (hs : s < 2310)
    (hgr : goodModB r = true) (hgs : goodModB s = true) :
    admRes.testBit (((r + s) % 2310) / 2) = true := by
  have hro := goodModB_odd hgr
  have hso := goodModB_odd hgs
  set a := r / 2
  set b := s / 2
  have hra : r = 2 * a + 1 := by omega
  have hsb : s = 2 * b + 1 := by omega
  have ha : a < 1155 := by omega
  have hb : b < 1155 := by omega
  have hga : goodResOdd.testBit a = true := by
    rw [goodResOdd_eq a ha, ← hra]; exact hgr
  have hgb : goodResOdd.testBit b = true := by
    rw [goodResOdd_eq b hb, ← hsb]; exact hgs
  have ham : a ∈ goodOddResList := goodOddResList_complete ⟨a, ha⟩ hga
  have hconv : admConv.testBit (a + 1 + b) = true := by
    apply foldr_or_bit goodOddResList (fun u => goodResOdd <<< (u + 1)) (a + 1 + b) ham
    rw [Nat.testBit_shiftLeft, decide_eq_true (by omega), Bool.true_and]
    rwa [show a + 1 + b - (a + 1) = b by omega]
  set t := (a + b + 1) % 1155
  have ht_eq : ((r + s) % 2310) / 2 = t := by omega
  rw [ht_eq]
  have ht_lt : t < 1155 := Nat.mod_lt _ (by decide)
  have hfold : ((admConv ||| (admConv >>> 1155)) &&& (2 ^ 1155 - 1)).testBit t = true := by
    rw [Nat.testBit_and, Nat.testBit_two_pow_sub_one, decide_eq_true ht_lt, Bool.and_true,
      Nat.testBit_or, Bool.or_eq_true]
    by_cases hlt : a + 1 + b < 1155
    · left
      have : t = a + 1 + b := by omega
      rwa [this]
    · right
      rw [Nat.testBit_shiftRight]
      have : 1155 + t = a + 1 + b := by omega
      rwa [this]
  have hit := congrArg (fun z => z.testBit t) admConv_ok
  rw [Nat.testBit_and, hfold, Bool.and_true] at hit
  exact hit

private def goodOddMask : ℕ := repeatBlock 1155 goodResOdd 7 87

private theorem goodOddMask_eq {k : ℕ} (hk : k ≤ 100000) :
    goodOddMask.testBit k = goodModB ((2 * k + 1) % 2310) := by
  unfold goodOddMask
  rw [repeatBlock_bit 1155 goodResOdd goodResOdd_lt 7 87 k (by decide) (by omega)]
  rw [goodResOdd_eq (k % 1155) (Nat.mod_lt _ (by decide))]
  congr 1
  omega

private def admMask : ℕ :=
  clearBits (((repeatBlock 1155 admRes 7 87 &&& mask100k) >>> 2501) <<< 2501)
    ((1 <<< 3616) ||| (1 <<< 3736) ||| (1 <<< 5101))

private theorem testBit_one_false {j : ℕ} (hj : j ≠ 0) : Nat.testBit 1 j = false := by
  cases j with
  | zero => contradiction
  | succ j => simp [Nat.testBit_succ]

private theorem admMask_of_hyp {n : ℕ} (hlo : 5000 < n) (hhi : n ≤ 200000)
    (h1 : n ≠ 7232) (h2 : n ≠ 7472) (h3 : n ≠ 10202) (he : Even n)
    (hr : ∃ r s : Fin 2310,
      Nat.gcd r.val 2310 = 1 ∧ 1 < Nat.gcd (r.val + 2308) 2310 ∧
      1 < Nat.gcd (r.val + 2) 2310 ∧
      Nat.gcd s.val 2310 = 1 ∧ 1 < Nat.gcd (s.val + 2308) 2310 ∧
      1 < Nat.gcd (s.val + 2) 2310 ∧ (r.val + s.val) % 2310 = n % 2310) :
    admMask.testBit (n / 2) = true := by
  obtain ⟨r, s, hr1, hr2, hr3, hs1, hs2, hs3, hrs⟩ := hr
  have hgr : goodModB r.val = true := by simp [goodModB, hr1, hr2, hr3]
  have hgs : goodModB s.val = true := by simp [goodModB, hs1, hs2, hs3]
  obtain ⟨t, ht⟩ := he
  have hres : admRes.testBit ((n / 2) % 1155) = true := by
    have := admRes_of_pair r.isLt s.isLt hgr hgs
    rwa [show ((r.val + s.val) % 2310) / 2 = (n / 2) % 1155 by rw [hrs, ht]; omega] at this
  have hge : 2501 ≤ n / 2 := by omega
  have hle : n / 2 ≤ 100000 := by omega
  unfold admMask mask100k
  rw [testBit_clearBits, Bool.and_eq_true, Bool.not_eq_true']
  refine ⟨?_, ?_⟩
  · rw [Nat.testBit_shiftLeft, decide_eq_true hge, Bool.true_and,
      Nat.testBit_shiftRight, show 2501 + (n / 2 - 2501) = n / 2 by omega,
      Nat.testBit_and, Nat.testBit_two_pow_sub_one, decide_eq_true (by omega : n / 2 < 100001),
      Bool.and_true, repeatBlock_bit 1155 admRes admRes_lt 7 87 (n / 2) (by decide) (by omega)]
    exact hres
  · simp only [Nat.testBit_or, Nat.testBit_shiftLeft,
      Bool.or_eq_false_iff, Bool.and_eq_false_iff, decide_eq_false_iff_not]
    have hn1 : n / 2 ≠ 3616 := by omega
    have hn2 : n / 2 ≠ 3736 := by omega
    have hn3 : n / 2 ≠ 5101 := by omega
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · by_cases h : 3616 ≤ n / 2
      · right; exact testBit_one_false (by omega)
      · left; exact h
    · by_cases h : 3736 ≤ n / 2
      · right; exact testBit_one_false (by omega)
      · left; exact h
    · by_cases h : 5101 ≤ n / 2
      · right; exact testBit_one_false (by omega)
      · left; exact h

private def gpMask : ℕ :=
  primesMask &&& goodOddMask &&& ((2 ^ 99993 - 1) <<< 7)

private theorem gpMask_sound {k : ℕ} (h : gpMask.testBit k = true) :
    7 ≤ k ∧ k < 100000 ∧ (2 * k + 1).Prime ∧ good (2 * k + 1) := by
  unfold gpMask at h
  simp only [Nat.testBit_and, Nat.testBit_shiftLeft, Nat.testBit_two_pow_sub_one,
    Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨hpr, hgo⟩, h7, hlt⟩ := h
  have hk2 : k < 100000 := by omega
  have hprime : (2 * k + 1).Prime := primesMask_sound (by omega) hk2 hpr
  have hgood : good (2 * k + 1) := by
    rw [goodOddMask_eq (by omega), goodModB_eq_goodB (by omega), goodB_iff] at hgo
    exact hgo
  exact ⟨h7, hk2, hprime, hgood⟩

private def properPPFact : List (ℕ × ℕ × ℕ) :=
[
  (289, 17, 2),
  (961, 31, 2),
  (2197, 13, 3),
  (2809, 53, 2),
  (3481, 59, 2),
  (4489, 67, 2),
  (4913, 17, 3),
  (5329, 73, 2),
  (10201, 101, 2),
  (11881, 109, 2),
  (18769, 137, 2),
  (22801, 151, 2),
  (24649, 157, 2),
  (32041, 179, 2),
  (37249, 193, 2),
  (39601, 199, 2),
  (51529, 227, 2),
  (58081, 241, 2),
  (69169, 263, 2),
  (72361, 269, 2),
  (76729, 277, 2),
  (79507, 43, 3),
  (80089, 283, 2),
  (96721, 311, 2),
  (103823, 47, 3),
  (120409, 347, 2),
  (124609, 353, 2),
  (130321, 19, 4),
  (134689, 367, 2),
  (151321, 389, 2),
  (167281, 409, 2),
  (185761, 431, 2)]

private def properPP : List ℕ := properPPFact.map (fun t => t.1)

private theorem properPP_len : properPP.length = 32 := by decide +kernel

private theorem properPPFact_ok :
    properPPFact.all (fun t =>
      primeLt448B t.2.1 && decide (2 ≤ t.2.2 ∧ t.1 = t.2.1 ^ t.2.2 ∧ t.1 ≤ 200000) && goodB t.1) = true := by
  decide +kernel

private theorem properPP_sound {q : ℕ} (hq : q ∈ properPP) :
    good q ∧ IsPrimePow q ∧ q ≤ 200000 := by
  obtain ⟨t, htm, rfl⟩ := List.mem_map.mp hq
  have hok := List.all_eq_true.mp properPPFact_ok t htm
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hok
  obtain ⟨⟨hpB, hk2, heq, hle⟩, hgB⟩ := hok
  refine ⟨(goodB_iff _).mp hgB, ?_, hle⟩
  rw [heq]
  exact (primeLt448B_sound hpB).isPrimePow.pow (by omega)

private theorem properPP_table_complete :
    oddPrimesLt448.all (fun q =>
      [2, 3, 4].all (fun k =>
        decide (200000 < q ^ k) || !goodB (q ^ k) || decide (q ^ k ∈ properPP))) = true := by
  decide +kernel

private theorem properPP_complete {p : ℕ} (hle : p ≤ 200000)
    (hg : good p) (hpp : IsPrimePow p) (hnp : ¬ p.Prime) : p ∈ properPP := by
  rw [isPrimePow_nat_iff] at hpp
  obtain ⟨q, k, hqp, hkpos, rfl⟩ := hpp
  have hk2 : 2 ≤ k := by
    by_contra hc
    have hk1 : k = 1 := by omega
    subst hk1
    exact hnp (by simpa using hqp)
  have hq_gcd : Nat.gcd q 2310 = 1 := by
    have hd : Nat.gcd q 2310 ∣ Nat.gcd (q ^ k) 2310 :=
      Nat.dvd_gcd ((Nat.gcd_dvd_left q 2310).trans (dvd_pow_self q (by omega))) (Nat.gcd_dvd_right q 2310)
    rw [hg.2.1] at hd
    exact Nat.dvd_one.mp hd
  have hq13 : 13 ≤ q := by
    by_contra hc
    have hqlt : q < 13 := by omega
    have hq2 := hqp.two_le
    interval_cases q <;> exact absurd hq_gcd (by decide)
  have hq448 : q < 448 := by
    by_contra hc
    have h1 : 200704 ≤ q ^ 2 := by simpa using Nat.pow_le_pow_left (by omega : 448 ≤ q) 2
    have h2 : q ^ 2 ≤ q ^ k := Nat.pow_le_pow_right (by omega) hk2
    omega
  have hq_odd : q % 2 = 1 := hqp.eq_two_or_odd.resolve_left (by omega)
  have hq_mem : q ∈ oddPrimesLt448 := by
    apply oddPrimes_complete ⟨q, hq448⟩ (show 2 < q by omega) hq_odd
    intro d hd1 hd2 hmod
    have := Nat.dvd_of_mod_eq_zero hmod
    change d.val ∣ q at this
    change d.val < q at hd2
    rcases hqp.eq_one_or_self_of_dvd d.val this with h1 | h2 <;> omega
  have hk_le4 : k ≤ 4 := by
    by_contra hc
    have h1 : 371293 ≤ 13 ^ k := by
      calc 371293 = 13 ^ 5 := by norm_num
        _ ≤ 13 ^ k := Nat.pow_le_pow_right (by decide) (by omega)
    have h2 : 13 ^ k ≤ q ^ k := Nat.pow_le_pow_left hq13 k
    omega
  have hk_mem : k ∈ ([2, 3, 4] : List ℕ) := by
    have : k = 2 ∨ k = 3 ∨ k = 4 := by omega
    simpa using this
  have hrow := List.all_eq_true.mp properPP_table_complete q hq_mem
  have hcell := List.all_eq_true.mp hrow k hk_mem
  simp only [Bool.or_eq_true, Bool.not_eq_true', decide_eq_true_eq] at hcell
  rcases hcell with (hbig | hbad) | hmem
  · omega
  · rw [(goodB_iff _).mpr hg] at hbad; cases hbad
  · exact hmem

private theorem half_add (a c : Bool) :
    (a ^^ c).toNat + 2 * (a && c).toNat = a.toNat + c.toNat := by
  cases a <;> cases c <;> rfl

private def addBit6 (st : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) (x : ℕ) :
    ℕ × ℕ × ℕ × ℕ × ℕ × ℕ :=
  let (b0, b1, b2, b3, b4, b5) := st
  let c0 := b0 &&& x
  let b0' := b0 ^^^ x
  let c1 := b1 &&& c0
  let b1' := b1 ^^^ c0
  let c2 := b2 &&& c1
  let b2' := b2 ^^^ c1
  let c3 := b3 &&& c2
  let b3' := b3 ^^^ c2
  let c4 := b4 &&& c3
  let b4' := b4 ^^^ c3
  (b0', b1', b2', b3', b4', b5 ^^^ c4)

private def addBit6Sat (st : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) (x : ℕ) :
    ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ :=
  let (b0, b1, b2, b3, b4, b5, sat) := st
  let c0 := b0 &&& x
  let b0' := b0 ^^^ x
  let c1 := b1 &&& c0
  let b1' := b1 ^^^ c0
  let c2 := b2 &&& c1
  let b2' := b2 ^^^ c1
  let c3 := b3 &&& c2
  let b3' := b3 ^^^ c2
  let c4 := b4 &&& c3
  let b4' := b4 ^^^ c3
  let c5 := b5 &&& c4
  let b5' := b5 ^^^ c4
  (b0', b1', b2', b3', b4', b5', sat ||| c5)

private def val6 (st : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) (m : ℕ) : ℕ :=
  (st.1.testBit m).toNat + 2 * (st.2.1.testBit m).toNat +
    4 * (st.2.2.1.testBit m).toNat + 8 * (st.2.2.2.1.testBit m).toNat +
    16 * (st.2.2.2.2.1.testBit m).toNat + 32 * (st.2.2.2.2.2.testBit m).toNat

private def val6Sat (st : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) (m : ℕ) : ℕ :=
  if st.2.2.2.2.2.2.testBit m then 64
  else val6 (st.1, st.2.1, st.2.2.1, st.2.2.2.1, st.2.2.2.2.1, st.2.2.2.2.2.1) m

private theorem val6_addBit6 (st : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) (x m : ℕ)
    (h : val6 st m + (x.testBit m).toNat < 64) :
    val6 (addBit6 st x) m = val6 st m + (x.testBit m).toNat := by
  rcases st with ⟨b0, b1, b2, b3, b4, b5⟩
  unfold val6 addBit6
  simp only [Nat.testBit_xor, Nat.testBit_and]
  have h0 := half_add (b0.testBit m) (x.testBit m)
  have h1 := half_add (b1.testBit m) (b0.testBit m && x.testBit m)
  have h2 := half_add (b2.testBit m) (b1.testBit m && (b0.testBit m && x.testBit m))
  have h3 := half_add (b3.testBit m) (b2.testBit m && (b1.testBit m && (b0.testBit m && x.testBit m)))
  have h4 := half_add (b4.testBit m)
    (b3.testBit m && (b2.testBit m && (b1.testBit m && (b0.testBit m && x.testBit m))))
  have h5 := half_add (b5.testBit m)
    (b4.testBit m && (b3.testBit m && (b2.testBit m && (b1.testBit m && (b0.testBit m && x.testBit m)))))
  unfold val6 at h
  have hc5 : (b5.testBit m && (b4.testBit m && (b3.testBit m &&
      (b2.testBit m && (b1.testBit m && (b0.testBit m && x.testBit m)))))) = false := by
    cases hc : (b5.testBit m && (b4.testBit m && (b3.testBit m &&
        (b2.testBit m && (b1.testBit m && (b0.testBit m && x.testBit m))))))
    · rfl
    · simp only [Bool.and_eq_true] at hc
      obtain ⟨hb5, hb4, hb3, hb2, hb1, hb0, hx⟩ := hc
      rw [hb5, hb4, hb3, hb2, hb1, hb0, hx] at h
      simp at h
  rw [hc5, Bool.toNat_false] at h5
  omega

private theorem val6Sat_addBit6Sat (st : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) (x m : ℕ) :
    val6Sat (addBit6Sat st x) m ≤ val6Sat st m + (x.testBit m).toNat := by
  rcases st with ⟨b0, b1, b2, b3, b4, b5, sat⟩
  unfold val6Sat addBit6Sat val6
  simp only [Nat.testBit_xor, Nat.testBit_and, Nat.testBit_or]
  cases hs : sat.testBit m
  · simp only [Bool.false_or, Bool.false_eq_true, ↓reduceIte]
    have h0 := half_add (b0.testBit m) (x.testBit m)
    have h1 := half_add (b1.testBit m) (b0.testBit m && x.testBit m)
    have h2 := half_add (b2.testBit m) (b1.testBit m && (b0.testBit m && x.testBit m))
    have h3 := half_add (b3.testBit m) (b2.testBit m && (b1.testBit m && (b0.testBit m && x.testBit m)))
    have h4 := half_add (b4.testBit m)
      (b3.testBit m && (b2.testBit m && (b1.testBit m && (b0.testBit m && x.testBit m))))
    have h5 := half_add (b5.testBit m)
      (b4.testBit m && (b3.testBit m && (b2.testBit m && (b1.testBit m && (b0.testBit m && x.testBit m)))))
    cases hc : (b5.testBit m && (b4.testBit m && (b3.testBit m &&
        (b2.testBit m && (b1.testBit m && (b0.testBit m && x.testBit m)))))) <;>
      simp only [hc, Bool.toNat_true, Bool.toNat_false, ↓reduceIte, Bool.false_eq_true] at h5 ⊢ <;> omega
  · simp only [Bool.true_or, ↓reduceIte]
    omega

private def dShift (q : ℕ) : ℕ :=
  let shift := (q + 1) / 2
  let lo := (q + 15) / 2
  (((goodOddMask <<< shift) &&& mask100k) >>> lo) <<< lo

private def dBits : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ :=
  properPP.foldr (fun q st => addBit6 st (dShift q)) (0, 0, 0, 0, 0, 0)

private theorem dBits_fold_eq (qs : List ℕ) (m : ℕ) (hlen : qs.length < 64) :
    val6 (qs.foldr (fun q st => addBit6 st (dShift q)) (0, 0, 0, 0, 0, 0)) m =
      (qs.filter (fun q => (dShift q).testBit m)).length := by
  induction qs with
  | nil => simp [val6]
  | cons q qs ih =>
    have ih' := ih (by simp at hlen; omega)
    have hbound : (qs.filter (fun r => (dShift r).testBit m)).length ≤ qs.length :=
      List.length_filter_le _ _
    have hbool : ((dShift q).testBit m).toNat ≤ 1 := by cases (dShift q).testBit m <;> decide
    simp only [List.foldr_cons]
    rw [val6_addBit6 _ _ m (by rw [ih']; simp at hlen; omega), ih']
    rw [List.filter_cons]
    cases (dShift q).testBit m <;> simp

private theorem dShift_of_good {q m : ℕ} (hq_odd : q % 2 = 1) (hm : m ≤ 100000)
    (hle : q ≤ 2 * m) (hg : good (2 * m - q)) : (dShift q).testBit m = true := by
  have hg15 : 15 ≤ 2 * m - q := hg.1
  unfold dShift mask100k
  rw [Nat.testBit_shiftLeft, decide_eq_true (by omega), Bool.true_and,
    Nat.testBit_shiftRight, show (q + 15) / 2 + (m - (q + 15) / 2) = m by omega,
    Nat.testBit_and, Nat.testBit_two_pow_sub_one, decide_eq_true (by omega : m < 100001),
    Bool.and_true, Nat.testBit_shiftLeft, decide_eq_true (by omega), Bool.true_and]
  have hk : m - (q + 1) / 2 ≤ 100000 := by omega
  rw [goodOddMask_eq hk, show 2 * (m - (q + 1) / 2) + 1 = 2 * m - q by omega,
    goodModB_eq_goodB hg15, goodB_iff]
  exact hg

private theorem dCount_le_val6 {m : ℕ} (hm : m ≤ 100000) :
    ((Finset.range (2 * m + 1)).filter (fun p =>
      good p ∧ IsPrimePow p ∧ ¬ p.Prime ∧ good (2 * m - p))).card ≤ val6 dBits m := by
  have hd_eq : val6 dBits m = (properPP.filter (fun q => (dShift q).testBit m)).length :=
    dBits_fold_eq properPP m (by rw [properPP_len]; decide)
  rw [hd_eq]
  have hsub : (Finset.range (2 * m + 1)).filter (fun p =>
      good p ∧ IsPrimePow p ∧ ¬ p.Prime ∧ good (2 * m - p)) ⊆
      (properPP.filter (fun q => (dShift q).testBit m)).toFinset := by
    intro p hp
    simp only [Finset.mem_filter, Finset.mem_range, List.mem_toFinset, List.mem_filter] at hp ⊢
    obtain ⟨hplt, hgp, hpp, hnp, hgn⟩ := hp
    refine ⟨properPP_complete (by omega) hgp hpp hnp, ?_⟩
    exact dShift_of_good (good_odd hgp) hm (by omega) hgn
  exact (Finset.card_le_card hsub).trans (List.toFinset_card_le _)

private def sShift (baseMask : ℕ) (k : ℕ) : ℕ :=
  let lo := 2 * k + 2
  (((baseMask <<< (k + 1)) &&& mask100k) >>> lo) <<< lo

private def addGpBits (baseMask : ℕ) :
    ℕ → ℕ → ℕ → (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) → (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ)
  | 0, off, s, acc =>
    if s &&& 1 = 1 then addBit6Sat acc (sShift baseMask off) else acc
  | f + 1, off, s, acc =>
    if s = 0 then acc
    else
      let h := 2 ^ f
      addGpBits baseMask f (off + h) (s >>> h)
        (addGpBits baseMask f off (s &&& (2 ^ h - 1)) acc)

private theorem addGpBits_le (baseMask : ℕ) (m : ℕ) :
    ∀ (f off s : ℕ) (acc : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ),
      val6Sat (addGpBits baseMask f off s acc) m ≤
        val6Sat acc m +
          ∑ i ∈ Finset.range (2 ^ f),
            if s.testBit i && (sShift baseMask (off + i)).testBit m then 1 else 0
  | 0, off, s, acc => by
    unfold addGpBits
    simp only [pow_zero, Finset.range_one, Finset.sum_singleton, Nat.add_zero, Nat.testBit_zero]
    have hs1 : s &&& 1 = s % 2 := by
      rw [show (1 : ℕ) = 2 ^ 1 - 1 by decide, Nat.and_two_pow_sub_one_eq_mod]
    split_ifs with h1 h2
    · rw [Bool.and_eq_true] at h2
      have hsat := val6Sat_addBit6Sat acc (sShift baseMask off) m
      rw [h2.2, Bool.toNat_true] at hsat
      exact hsat
    · rw [hs1] at h1
      have htb : decide (s % 2 = 1) = true := by simp [h1]
      rw [htb, Bool.true_and] at h2
      have htb2 : (sShift baseMask off).testBit m = false := by
        cases h : (sShift baseMask off).testBit m
        · rfl
        · exact absurd h h2
      have hsat := val6Sat_addBit6Sat acc (sShift baseMask off) m
      rw [htb2, Bool.toNat_false] at hsat
      omega
    · omega
    · omega
  | f + 1, off, s, acc => by
    unfold addGpBits
    split_ifs with hz
    · omega
    dsimp only
    have h1 := addGpBits_le baseMask m f off (s &&& (2 ^ 2 ^ f - 1)) acc
    have h2 := addGpBits_le baseMask m f (off + 2 ^ f) (s >>> 2 ^ f)
      (addGpBits baseMask f off (s &&& (2 ^ 2 ^ f - 1)) acc)
    have hsum_split :
        (∑ i ∈ Finset.range (2 ^ (f + 1)),
          if s.testBit i && (sShift baseMask (off + i)).testBit m then 1 else 0) =
        (∑ i ∈ Finset.range (2 ^ f),
          if (s &&& (2 ^ 2 ^ f - 1)).testBit i && (sShift baseMask (off + i)).testBit m then 1 else 0) +
        (∑ i ∈ Finset.range (2 ^ f),
          if (s >>> 2 ^ f).testBit i && (sShift baseMask (off + 2 ^ f + i)).testBit m then 1 else 0) := by
      rw [show 2 ^ (f + 1) = 2 ^ f + 2 ^ f by rw [pow_succ]; ring, Finset.sum_range_add]
      congr 1
      · apply Finset.sum_congr rfl
        intro i hi
        rw [Finset.mem_range] at hi
        rw [Nat.testBit_and, Nat.testBit_two_pow_sub_one, decide_eq_true hi, Bool.and_true]
      · apply Finset.sum_congr rfl
        intro i _
        rw [Nat.testBit_shiftRight, show off + 2 ^ f + i = off + (2 ^ f + i) by omega]
    omega

private def sBits : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ :=
  addGpBits gpMask 14 0 (gpMask &&& (2 ^ 10000 - 1)) (0, 0, 0, 0, 0, 0, 0)

private theorem sShift_sound {baseMask k m : ℕ}
    (h : (sShift baseMask k).testBit m = true) :
    2 * k + 2 ≤ m ∧ baseMask.testBit (m - (k + 1)) = true := by
  unfold sShift at h
  rw [Nat.testBit_shiftLeft, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨hlo, h⟩ := h
  rw [Nat.testBit_shiftRight, show 2 * k + 2 + (m - (2 * k + 2)) = m by omega,
    Nat.testBit_and, Bool.and_eq_true] at h
  have h1 := h.1
  rw [Nat.testBit_shiftLeft, Bool.and_eq_true, decide_eq_true_eq] at h1
  exact ⟨hlo, h1.2⟩

private theorem sBits_le_half {m : ℕ} (hm : m ≤ 100000) :
    2 * val6Sat sBits m ≤
      ((Finset.range (2 * m + 1)).filter (fun p =>
        good p ∧ IsPrimePow p ∧ good (2 * m - p) ∧ IsPrimePow (2 * m - p))).card := by
  set n := 2 * m
  have hle := addGpBits_le gpMask m 14 0 (gpMask &&& (2 ^ 10000 - 1)) (0, 0, 0, 0, 0, 0, 0)
  have hzero : val6Sat (0, 0, 0, 0, 0, 0, 0) m = 0 := by simp [val6Sat, val6]
  rw [hzero, Nat.zero_add] at hle
  set I := (Finset.range (2 ^ 14)).filter (fun i =>
    (gpMask &&& (2 ^ 10000 - 1)).testBit i && (sShift gpMask (0 + i)).testBit m)
  have hsum_card : (∑ i ∈ Finset.range (2 ^ 14),
      if (gpMask &&& (2 ^ 10000 - 1)).testBit i && (sShift gpMask (0 + i)).testBit m then 1 else 0) =
      I.card := by
    rw [Finset.card_eq_sum_ones, Finset.sum_filter]
  rw [hsum_card] at hle
  set A := I.image (fun i => 2 * i + 1)
  set B := A.image (fun p => n - p)
  have hmemA : ∀ p ∈ A, 2 * p < n ∧ good p ∧ IsPrimePow p ∧ good (n - p) ∧ IsPrimePow (n - p) := by
    intro p hp
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hp
    rw [Finset.mem_filter] at hi
    have hcond := hi.2
    simp only [Bool.and_eq_true, Nat.testBit_and] at hcond
    obtain ⟨⟨hgpi, _⟩, hsh⟩ := hcond
    have ⟨_, _, hpr1, hgd1⟩ := gpMask_sound hgpi
    simp only [Nat.zero_add] at hsh
    obtain ⟨hlo, hgp2⟩ := sShift_sound hsh
    have ⟨_, _, hpr2, hgd2⟩ := gpMask_sound hgp2
    have hsub : 2 * (m - (i + 1)) + 1 = n - (2 * i + 1) := by omega
    rw [hsub] at hpr2 hgd2
    exact ⟨by omega, hgd1, hpr1.isPrimePow, hgd2, hpr2.isPrimePow⟩
  have hA_card : A.card = I.card :=
    Finset.card_image_of_injective I (fun i j hij => by omega)
  have hB_card : B.card = A.card := by
    apply Finset.card_image_of_injOn
    intro x hx y hy hxy
    dsimp only at hxy
    have h1 := (hmemA x hx).1
    have h2 := (hmemA y hy).1
    omega
  have hdisj : Disjoint A B := by
    rw [Finset.disjoint_left]
    intro x hxA hxB
    obtain ⟨y, hyA, rfl⟩ := Finset.mem_image.mp hxB
    have h1 := (hmemA (n - y) hxA).1
    have h2 := (hmemA y hyA).1
    omega
  have hsubS : A ∪ B ⊆ (Finset.range (n + 1)).filter (fun p =>
      good p ∧ IsPrimePow p ∧ good (n - p) ∧ IsPrimePow (n - p)) := by
    intro x hx
    rw [Finset.mem_union] at hx
    rcases hx with hxA | hxB
    · obtain ⟨hlt, h1, h2, h3, h4⟩ := hmemA x hxA
      exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), h1, h2, h3, h4⟩
    · obtain ⟨y, hyA, rfl⟩ := Finset.mem_image.mp hxB
      obtain ⟨hlt, h1, h2, h3, h4⟩ := hmemA y hyA
      refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), h3, h4, ?_, ?_⟩
      · simpa only [Nat.sub_sub_self (by omega : y ≤ n)] using h1
      · simpa only [Nat.sub_sub_self (by omega : y ≤ n)] using h2
  have hcard : A.card + B.card ≤ ((Finset.range (n + 1)).filter (fun p =>
      good p ∧ IsPrimePow p ∧ good (n - p) ∧ IsPrimePow (n - p))).card := by
    rw [← Finset.card_union_of_disjoint hdisj]
    exact Finset.card_le_card hsubS
  change 2 * val6Sat (addGpBits gpMask 14 0 (gpMask &&& (2 ^ 10000 - 1)) (0, 0, 0, 0, 0, 0, 0)) m ≤ _
  omega

private def lt6 (a b : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) (mask : ℕ) : ℕ :=
  let (a0, a1, a2, a3, a4, a5) := a
  let (b0, b1, b2, b3, b4, b5) := b
  let step := fun (ge : ℕ × ℕ) (ai bi : ℕ) =>
    (ge.1 ||| (ge.2 &&& (mask ^^^ ai) &&& bi), ge.2 &&& (mask ^^^ (ai ^^^ bi)))
  let st := step (0, mask) a5 b5
  let st := step st a4 b4
  let st := step st a3 b3
  let st := step st a2 b2
  let st := step st a1 b1
  (step st a0 b0).1

private theorem lt6_step_ok (g e ai bi : Bool) (a b : ℕ)
    (hp : (g = true ∧ a < b) ∨ (g = false ∧ e = true ∧ a = b) ∨ (g = false ∧ e = false)) :
    let g' := g || (e && !ai && bi)
    let e' := e && !(ai ^^ bi)
    (g' = true ∧ 2 * a + ai.toNat < 2 * b + bi.toNat) ∨
      (g' = false ∧ e' = true ∧ 2 * a + ai.toNat = 2 * b + bi.toNat) ∨
      (g' = false ∧ e' = false) := by
  cases g <;> cases e <;> cases ai <;> cases bi <;> simp_all <;> omega

private theorem lt6_sound (a b : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) (mask m : ℕ)
    (hm : mask.testBit m = true) (h : (lt6 a b mask).testBit m = true) :
    val6 a m < val6 b m := by
  rcases a with ⟨a0, a1, a2, a3, a4, a5⟩
  rcases b with ⟨b0, b1, b2, b3, b4, b5⟩
  unfold lt6 at h
  unfold val6
  simp only [Nat.testBit_or, Nat.testBit_and, Nat.testBit_xor, Nat.zero_testBit,
    hm, Bool.true_and, Bool.false_or, Bool.true_xor] at h
  dsimp only at h ⊢
  set x5 := a5.testBit m; set y5 := b5.testBit m
  set x4 := a4.testBit m; set y4 := b4.testBit m
  set x3 := a3.testBit m; set y3 := b3.testBit m
  set x2 := a2.testBit m; set y2 := b2.testBit m
  set x1 := a1.testBit m; set y1 := b1.testBit m
  set x0 := a0.testBit m; set y0 := b0.testBit m
  have p5 := lt6_step_ok false true x5 y5 0 0 (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩))
  have p4 := lt6_step_ok _ _ x4 y4 _ _ p5
  have p3 := lt6_step_ok _ _ x3 y3 _ _ p4
  have p2 := lt6_step_ok _ _ x2 y2 _ _ p3
  have p1 := lt6_step_ok _ _ x1 y1 _ _ p2
  have p0 := lt6_step_ok _ _ x0 y0 _ _ p1
  simp only [Bool.false_or, Bool.true_and] at p0
  rcases p0 with ⟨_, hlt⟩ | ⟨hf, _⟩ | ⟨hf, _⟩
  · omega
  · rw [h] at hf; cases hf
  · rw [h] at hf; cases hf

private def excRows : List (ℕ × ℕ × List ℕ) :=
[
  (5342, 1, [1399, 1861]),
  (6002, 2, [211, 1171, 673]),
  (6242, 1, [3061, 289]),
  (7322, 2, [1171, 1531, 1993]),
  (8552, 1, [3643, 289]),
  (9962, 2, [1399, 1861, 3481]),
  (10412, 3, [673, 3733, 4831, 211]),
  (12092, 2, [5413, 211, 4489]),
  (12932, 2, [211, 4831, 5329]),
  (98582, 5, [163, 3709, 10639, 10789, 17569, 20029]),
  (99212, 5, [1399, 4951, 12343, 14653, 19273, 22189]),
  (99872, 5, [211, 7603, 13729, 18691, 19273, 23311]),
  (100532, 5, [2719, 4951, 7723, 8263, 9109, 21121]),
  (100892, 5, [2473, 8941, 13099, 13411, 16333, 20029]),
  (117782, 4, [7219, 8461, 11839, 12763, 20011]),
  (131312, 5, [1213, 7681, 12763, 14149, 15073, 21991]),
  (131642, 5, [4909, 8923, 10453, 10771, 17383, 22003]),
  (133202, 6, [1201, 2179, 10903, 14653, 16963, 19219, 21991]),
  (133862, 6, [1861, 5413, 9109, 15259, 16183, 17569, 21121]),
  (135842, 6, [331, 7723, 9109, 12343, 14653, 17239, 20011]),
  (140792, 6, [1399, 4951, 7723, 12343, 16963, 18493, 21121]),
  (143762, 6, [211, 2521, 5413, 14533, 15919, 19273, 21001]),
  (151712, 5, [163, 2473, 8941, 10639, 15259, 20341]),
  (155342, 5, [409, 2719, 4783, 14731, 23971, 28591]),
  (161612, 5, [4831, 6679, 8941, 13099, 14071, 21001]),
  (171482, 6, [211, 673, 11299, 14071, 18691, 23311, 23773]),
  (172322, 5, [4831, 7639, 15031, 16879, 17341, 23311]),
  (175112, 6, [2179, 8923, 10771, 12619, 14929, 15391, 21121]),
  (175742, 6, [1069, 3733, 6151, 10663, 14929, 20011, 21751]),
  (176942, 5, [3019, 3943, 6679, 7603, 15031, 21499]),
  (190592, 7, [499, 1423, 3733, 8353, 14071, 15919, 21001, 33013]),
  (198542, 6, [1861, 9109, 13411, 13873, 15259, 19273, 21121])]

private def excMask : ℕ :=
  excRows.foldr (fun r acc => acc ||| (1 <<< (r.1 / 2))) 0

private def wantMask : ℕ := clearBits admMask excMask

private def mainOk : Bool :=
  let (s0, s1, s2, s3, s4, s5, sat) := sBits
  wantMask &&& (sat ||| lt6 dBits (s0, s1, s2, s3, s4, s5) mask100k) == wantMask

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 40000 in
private theorem main_cert : mainOk = true := by
  decide +kernel

private theorem main_cert_bit {m : ℕ} (hw : wantMask.testBit m = true) :
    sBits.2.2.2.2.2.2.testBit m = true ∨
      (lt6 dBits (sBits.1, sBits.2.1, sBits.2.2.1, sBits.2.2.2.1, sBits.2.2.2.2.1, sBits.2.2.2.2.2.1)
        mask100k).testBit m = true := by
  have h := main_cert
  unfold mainOk at h
  rcases hs : sBits with ⟨s0, s1, s2, s3, s4, s5, sat⟩
  rw [hs, beq_iff_eq] at h
  have hbit := congrArg (fun z => z.testBit m) h
  rw [Nat.testBit_and, hw, Bool.true_and, Nat.testBit_or, Bool.or_eq_true] at hbit
  exact hbit

private def isGoodPPB (p : ℕ) : Bool :=
  decide (p % 2 = 1) && decide (p < 200000) &&
    (gpMask.testBit (p / 2) || decide (p ∈ properPP))

private theorem isGoodPPB_sound {p : ℕ} (h : isGoodPPB p = true) :
    good p ∧ IsPrimePow p := by
  simp only [isGoodPPB, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨hodd, hlt⟩, hg | hp⟩ := h
  · have ⟨_, _, hpr, hgd⟩ := gpMask_sound hg
    have hp_eq : 2 * (p / 2) + 1 = p := by omega
    rw [hp_eq] at hpr hgd
    exact ⟨hgd, hpr.isPrimePow⟩
  · have ⟨hgd, hpp, _⟩ := properPP_sound hp
    exact ⟨hgd, hpp⟩

private def checkExcRow (r : ℕ × ℕ × List ℕ) : Bool :=
  let (n, d, ws) := r
  decide (n % 2 = 0 ∧ n ≤ 200000) &&
    decide ((properPP.filter (fun q => decide (q ≤ n ∧ goodB (n - q)))).length ≤ d) &&
    decide (d < ws.length) &&
    decide ws.Nodup &&
    ws.all (fun p => decide (2 * p < n) && isGoodPPB p && isGoodPPB (n - p))

set_option maxHeartbeats 4000000 in
private theorem excRows_ok : excRows.all checkExcRow = true := by
  decide +kernel

private theorem excMask_mem {n : ℕ} (he : Even n) (h : excMask.testBit (n / 2) = true) :
    ∃ r ∈ excRows, r.1 = n ∧ Even n := by
  have aux : ∀ rs : List (ℕ × ℕ × List ℕ),
      (rs.foldr (fun r acc => acc ||| (1 <<< (r.1 / 2))) 0).testBit (n / 2) = true →
      ∃ r ∈ rs, r.1 / 2 = n / 2 := by
    intro rs hrs
    induction rs with
    | nil => simp at hrs
    | cons r rs ih =>
      simp only [List.foldr_cons, Nat.testBit_or, Bool.or_eq_true] at hrs
      rcases hrs with htail | hhead
      · obtain ⟨r', hr', heq⟩ := ih htail
        exact ⟨r', List.mem_cons_of_mem _ hr', heq⟩
      · rw [Nat.testBit_shiftLeft, Bool.and_eq_true, decide_eq_true_eq] at hhead
        have hz : n / 2 - r.1 / 2 = 0 := by
          have hb := hhead.2
          by_contra hne
          have := Nat.testBit_lt_two_pow (show (1 : ℕ) < 2 ^ (n / 2 - r.1 / 2) by
            calc 1 < 2 ^ 1 := by decide
              _ ≤ 2 ^ (n / 2 - r.1 / 2) := Nat.pow_le_pow_right (by decide) (by omega))
          rw [this] at hb
          cases hb
        exact ⟨r, List.mem_cons_self, by omega⟩
  obtain ⟨r, hr, heq⟩ := aux excRows h
  have hchk := List.all_eq_true.mp excRows_ok r hr
  simp only [checkExcRow, Bool.and_eq_true, decide_eq_true_eq] at hchk
  have hre : r.1 % 2 = 0 := hchk.1.1.1.1.1
  obtain ⟨t, ht⟩ := he
  exact ⟨r, hr, by omega, ⟨t, ht⟩⟩

private theorem exc_sound {n : ℕ} (he : Even n) (h : excMask.testBit (n / 2) = true) :
    2 * ((Finset.range (n + 1)).filter (fun p =>
      good p ∧ IsPrimePow p ∧ ¬ p.Prime ∧ good (n - p))).card <
    ((Finset.range (n + 1)).filter (fun p =>
      good p ∧ IsPrimePow p ∧ good (n - p) ∧ IsPrimePow (n - p))).card := by
  obtain ⟨⟨n', d, ws⟩, hr, hneq, _⟩ := excMask_mem he h
  dsimp only at hneq
  subst n'
  have hchk := List.all_eq_true.mp excRows_ok (n, d, ws) hr
  simp only [checkExcRow, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hchk
  obtain ⟨⟨⟨⟨⟨_, hle⟩, hdle⟩, hdw⟩, hnodup⟩, hws⟩ := hchk
  have hDsub : (Finset.range (n + 1)).filter (fun p =>
      good p ∧ IsPrimePow p ∧ ¬ p.Prime ∧ good (n - p)) ⊆
      (properPP.filter (fun q => decide (q ≤ n ∧ goodB (n - q)))).toFinset := by
    intro p hp
    simp only [Finset.mem_filter, Finset.mem_range, List.mem_toFinset, List.mem_filter,
      decide_eq_true_eq] at hp ⊢
    obtain ⟨hplt, hgp, hpp, hnp, hgn⟩ := hp
    exact ⟨properPP_complete (by omega) hgp hpp hnp, by omega, (goodB_iff _).mpr hgn⟩
  have hDcard : ((Finset.range (n + 1)).filter (fun p =>
      good p ∧ IsPrimePow p ∧ ¬ p.Prime ∧ good (n - p))).card ≤ d :=
    (Finset.card_le_card hDsub).trans ((List.toFinset_card_le _).trans hdle)
  set A := ws.toFinset
  set B := A.image (fun p => n - p)
  have hA_mem : ∀ p ∈ A, 2 * p < n ∧ good p ∧ IsPrimePow p ∧ good (n - p) ∧ IsPrimePow (n - p) := by
    intro p hp
    rw [List.mem_toFinset] at hp
    have hw := hws p hp
    obtain ⟨⟨hlt, hg1⟩, hg2⟩ := hw
    have ⟨hgd1, hpp1⟩ := isGoodPPB_sound hg1
    have ⟨hgd2, hpp2⟩ := isGoodPPB_sound hg2
    exact ⟨hlt, hgd1, hpp1, hgd2, hpp2⟩
  have hA_card : A.card = ws.length := List.toFinset_card_of_nodup hnodup
  have hB_card : B.card = A.card := by
    apply Finset.card_image_of_injOn
    intro x hx y hy hxy
    dsimp only at hxy
    have h1 := (hA_mem x hx).1
    have h2 := (hA_mem y hy).1
    omega
  have hdisj : Disjoint A B := by
    rw [Finset.disjoint_left]
    intro x hxA hxB
    obtain ⟨y, hyA, rfl⟩ := Finset.mem_image.mp hxB
    have h1 := (hA_mem (n - y) hxA).1
    have h2 := (hA_mem y hyA).1
    omega
  have hSsub : A ∪ B ⊆ (Finset.range (n + 1)).filter (fun p =>
      good p ∧ IsPrimePow p ∧ good (n - p) ∧ IsPrimePow (n - p)) := by
    intro x hx
    rw [Finset.mem_union] at hx
    rcases hx with hxA | hxB
    · obtain ⟨hlt, h1, h2, h3, h4⟩ := hA_mem x hxA
      exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), h1, h2, h3, h4⟩
    · obtain ⟨y, hyA, rfl⟩ := Finset.mem_image.mp hxB
      obtain ⟨hlt, h1, h2, h3, h4⟩ := hA_mem y hyA
      refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), h3, h4, ?_, ?_⟩
      · simpa only [Nat.sub_sub_self (by omega : y ≤ n)] using h1
      · simpa only [Nat.sub_sub_self (by omega : y ≤ n)] using h2
  have hScard : A.card + B.card ≤ ((Finset.range (n + 1)).filter (fun p =>
      good p ∧ IsPrimePow p ∧ good (n - p) ∧ IsPrimePow (n - p))).card := by
    rw [← Finset.card_union_of_disjoint hdisj]
    exact Finset.card_le_card hSsub
  omega

end Iso398551

theorem OMA.solution : OMA.R_oeis_a398551_R1_H2_R2_H1_R1.H1 := by
  intro n hlo hhi h1 h2 h3 he hr
  have hadm : Iso398551.admMask.testBit (n / 2) = true :=
    Iso398551.admMask_of_hyp hlo hhi h1 h2 h3 he hr
  by_cases hexc : Iso398551.excMask.testBit (n / 2) = true
  · convert Iso398551.exc_sound he hexc
  · have hwant : Iso398551.wantMask.testBit (n / 2) = true := by
      unfold Iso398551.wantMask
      rw [Iso398551.testBit_clearBits, hadm, Bool.true_and]
      cases h : Iso398551.excMask.testBit (n / 2)
      · rfl
      · exact absurd h hexc
    have hm_le : n / 2 ≤ 100000 := by omega
    have hn_eq : 2 * (n / 2) = n := by obtain ⟨t, ht⟩ := he; omega
    have hlt_val : Iso398551.val6 Iso398551.dBits (n / 2) <
        Iso398551.val6Sat Iso398551.sBits (n / 2) := by
      have hd_le : Iso398551.val6 Iso398551.dBits (n / 2) ≤ 32 := by
        unfold Iso398551.dBits
        rw [Iso398551.dBits_fold_eq Iso398551.properPP (n / 2) (by rw [Iso398551.properPP_len]; decide)]
        exact (List.length_filter_le _ _).trans (le_of_eq Iso398551.properPP_len)
      rcases Iso398551.main_cert_bit hwant with hsat | hlt
      · unfold Iso398551.val6Sat
        rw [if_pos hsat]
        omega
      · unfold Iso398551.val6Sat
        split_ifs with hs
        · omega
        · have hm100 : Iso398551.mask100k.testBit (n / 2) = true := by
            unfold Iso398551.mask100k
            rw [Nat.testBit_two_pow_sub_one, decide_eq_true (by omega)]
          exact Iso398551.lt6_sound Iso398551.dBits _ Iso398551.mask100k (n / 2) hm100 hlt
    have hD := Iso398551.dCount_le_val6 hm_le
    have hS := Iso398551.sBits_le_half hm_le
    rw [hn_eq] at hD hS
    convert (by omega : 2 * ((Finset.range (n + 1)).filter (fun p =>
      Iso398551.good p ∧ IsPrimePow p ∧ ¬ p.Prime ∧ Iso398551.good (n - p))).card <
      ((Finset.range (n + 1)).filter (fun p =>
      Iso398551.good p ∧ IsPrimePow p ∧ Iso398551.good (n - p) ∧ IsPrimePow (n - p))).card)

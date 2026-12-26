import OMAReductions.R_oeis_a344142_R1_H2_R1

/-!
Step oeis-a344142.R1.H2.R1.H1: hypothesis H1 of reduction oeis-a344142.R1.H2.R1.
For every odd `n` with `8 ≤ n ≤ 308` (all 150 odd degrees `9, 11, ..., 307`), exhibits an
irreducible pentanomial `X^n + X^a + X^b + X^c + 1` over `ZMod 2`.

Proof method:
1. Rabin irreducibility criterion over `ZMod 2` via Mathlib's
   `Irreducible.natDegree_dvd_of_dvd_X_pow_card_pow_sub_X` and
   `Irreducible.natDegree_dvd_iff_dvd_X_pow_card_pow_sub_X`.
2. Broadword GF(2) squaring (`spread64`, `spread320`) and sparse pentanomial reduction
   (`redOnce`, applied twice since `2 * a - 1 ≤ n` for every witness) proved sound against
   `(ZMod 2)[X]` modulo `X^n + X^a + X^b + X^c + 1`.
3. Checkpointed Frobenius chains (`okL`, step size ≤ 15, ≤ 2 checkpoints per step lemma) proving
   `X^(2^n) ≡ X [MOD p]` and `X^(2^(n/q)) ≡ f_{n/q} [MOD p]` for every prime factor `q ∣ n`.
4. Kronecker base-512 Bézout witnesses (`kronPow 9`) proving
   `IsCoprime p (X^(2^(n/q)) - X)` for every prime factor `q ∣ n`.
-/

namespace OMA_A344142_H1

open Polynomial
open scoped Polynomial

-- ===== Bitmask arithmetic =====

private def spread64 (x : Nat) : Nat :=
  let a := Nat.land (Nat.lor x (Nat.shiftLeft x 32)) 0x00000000ffffffff00000000ffffffff
  let b := Nat.land (Nat.lor a (Nat.shiftLeft a 16)) 0x0000ffff0000ffff0000ffff0000ffff
  let c := Nat.land (Nat.lor b (Nat.shiftLeft b 8))  0x00ff00ff00ff00ff00ff00ff00ff00ff
  let d := Nat.land (Nat.lor c (Nat.shiftLeft c 4))  0x0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f
  let e := Nat.land (Nat.lor d (Nat.shiftLeft d 2))  0x33333333333333333333333333333333
  Nat.land (Nat.lor e (Nat.shiftLeft e 1)) 0x55555555555555555555555555555555

private def spread320 (x : Nat) : Nat :=
  Nat.lor
    (Nat.lor (spread64 (Nat.land x 0xffffffffffffffff))
             (Nat.shiftLeft (spread64 (Nat.land (Nat.shiftRight x 64) 0xffffffffffffffff)) 128))
    (Nat.lor
      (Nat.lor (Nat.shiftLeft (spread64 (Nat.land (Nat.shiftRight x 128) 0xffffffffffffffff)) 256)
               (Nat.shiftLeft (spread64 (Nat.land (Nat.shiftRight x 192) 0xffffffffffffffff)) 384))
      (Nat.shiftLeft (spread64 (Nat.shiftRight x 256)) 512))

private def redOnce (mask a b c n g : Nat) : Nat :=
  let hi := Nat.shiftRight g n
  Nat.xor (Nat.land g mask)
    (Nat.xor hi (Nat.xor (Nat.shiftLeft hi c) (Nat.xor (Nat.shiftLeft hi b) (Nat.shiftLeft hi a))))

private def sqMod (mask a b c n x : Nat) : Nat :=
  redOnce mask a b c n (redOnce mask a b c n (spread320 x))

private def sqK (mask a b c n : Nat) : Nat → Nat → Nat
  | 0, x => x
  | k + 1, x => sqK mask a b c n k (sqMod mask a b c n x)

private def okL (mask a b c n : Nat) : Nat → List (Nat × Nat) → Bool
  | _, [] => true
  | x, (k, y) :: rest =>
    match Nat.beq (sqK mask a b c n k x) y with
    | true => okL mask a b c n y rest
    | false => false

private def lastY (x : Nat) : List (Nat × Nat) → Nat
  | [] => x
  | (_, y) :: rest => lastY y rest

private def sumK : List (Nat × Nat) → Nat
  | [] => 0
  | (k, _) :: rest => k + sumK rest

private def kronPow : Nat → Nat → Nat
  | 0, x => Nat.land x 1
  | d + 1, x =>
    let h := Nat.shiftLeft 1 d
    Nat.add (kronPow d x) (Nat.shiftLeft (kronPow d (Nat.shiftRight x h)) (Nat.mul 9 h))

private def repMask9 : Nat → Nat
  | 0 => 1
  | k + 1 =>
    let m := repMask9 k
    Nat.lor m (Nat.shiftLeft m (Nat.mul 9 (Nat.shiftLeft 1 k)))

private def maskLSB9 : Nat := repMask9 10

private def checkBez (u p v r : Nat) : Bool :=
  Nat.beq (Nat.land (Nat.add (Nat.mul (kronPow 9 u) (kronPow 9 p))
                             (Nat.mul (kronPow 9 v) (kronPow 9 r))) maskLSB9) 1

private abbrev mkM (n : Nat) : Nat := Nat.sub (Nat.shiftLeft 1 n) 1

private abbrev mkP (n a b c : Nat) : Nat :=
  Nat.lor (Nat.shiftLeft 1 n)
    (Nat.lor (Nat.shiftLeft 1 a) (Nat.lor (Nat.shiftLeft 1 b) (Nat.lor (Nat.shiftLeft 1 c) 1)))

private abbrev two320 : ℕ := 2 ^ 160 * 2 ^ 160
private abbrev two512 : ℕ := 2 ^ 256 * 2 ^ 256

private lemma two320_eq : two320 = 2 ^ 320 := by
  unfold two320; rw [← pow_add]

private lemma two512_eq : two512 = 2 ^ 512 := by
  unfold two512; rw [← pow_add]

private lemma pow_le_two320 {n : ℕ} (hn : n ≤ 320) : 2 ^ n ≤ two320 := by
  by_cases h : n ≤ 160
  · calc 2 ^ n ≤ 2 ^ 160 := Nat.pow_le_pow_right (Nat.succ_pos 1) h
      _ ≤ 2 ^ 160 * 2 ^ 160 := Nat.le_mul_of_pos_right _ (Nat.pow_pos (Nat.succ_pos 1))
  · calc 2 ^ n = 2 ^ 160 * 2 ^ (n - 160) := by
          rw [← pow_add, Nat.add_sub_cancel' (show 160 ≤ n by omega)]
      _ ≤ 2 ^ 160 * 2 ^ 160 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (Nat.succ_pos 1) (by omega))

private lemma pow_lt_two512 {n : ℕ} (hn : n < 512) : 2 ^ n < two512 := by
  by_cases h : n < 256
  · calc 2 ^ n < 2 ^ 256 := Nat.pow_lt_pow_right (by decide : 1 < 2) h
      _ ≤ 2 ^ 256 * 2 ^ 256 := Nat.le_mul_of_pos_right _ (Nat.pow_pos (Nat.succ_pos 1))
  · calc 2 ^ n = 2 ^ 256 * 2 ^ (n - 256) := by
          rw [← pow_add, Nat.add_sub_cancel' (show 256 ≤ n by omega)]
      _ < 2 ^ 256 * 2 ^ 256 := Nat.mul_lt_mul_of_pos_left
          (Nat.pow_lt_pow_right (by decide : 1 < 2) (by omega)) (Nat.pow_pos (Nat.succ_pos 1))

-- ===== Bitwise normalization helpers =====

private lemma sl_eq (x k : ℕ) : Nat.shiftLeft x k = x * 2 ^ k := Nat.shiftLeft_eq x k

private lemma sr_eq (x k : ℕ) : Nat.shiftRight x k = x / 2 ^ k := Nat.shiftRight_eq_div_pow x k

private lemma land_le_r (x y : ℕ) : Nat.land x y ≤ y := by
  change x &&& y ≤ y; exact Nat.and_le_right

private lemma land_one_eq (x : ℕ) : Nat.land x 1 = x % 2 := by
  change x &&& 1 = x % 2; exact Nat.and_one_is_mod x

private lemma tb_land (x y i : ℕ) : (Nat.land x y).testBit i = (x.testBit i && y.testBit i) := by
  change (x &&& y).testBit i = _; exact Nat.testBit_and x y i

private lemma tb_lor (x y i : ℕ) : (Nat.lor x y).testBit i = (x.testBit i || y.testBit i) := by
  change (x ||| y).testBit i = _; exact Nat.testBit_or x y i

private lemma tb_xor (x y i : ℕ) : (Nat.xor x y).testBit i = xor (x.testBit i) (y.testBit i) := by
  change (x ^^^ y).testBit i = _; exact Nat.testBit_xor x y i

private lemma tb_sl (x k i : ℕ) :
    (Nat.shiftLeft x k).testBit i = (decide (k ≤ i) && x.testBit (i - k)) := by
  rw [sl_eq, Nat.testBit_mul_two_pow]

private lemma tb_sr (x k i : ℕ) : (Nat.shiftRight x k).testBit i = x.testBit (k + i) := by
  rw [sr_eq, Nat.testBit_div_two_pow, add_comm]

private lemma lt_pow_of_tb_false {m k : ℕ} (h : ∀ j ≥ k, m.testBit j = false) : m < 2 ^ k := by
  by_contra hge
  push Not at hge
  have hpos : m ≠ 0 := by have := Nat.two_pow_pos k; omega
  have hsz : k < Nat.size m := by
    by_contra hle; push Not at hle
    have := Nat.lt_size_self m
    have := Nat.pow_le_pow_right (by omega : 0 < 2) hle
    omega
  have hlo : 2 ^ (Nat.size m - 1) ≤ m := by
    by_contra hlt; push Not at hlt
    have := Nat.size_le.mpr hlt
    omega
  have hhi : m < (1 + 1) * 2 ^ (Nat.size m - 1) := by
    have h1 := Nat.lt_size_self m
    have h2 : 2 ^ Nat.size m = (1 + 1) * 2 ^ (Nat.size m - 1) := by
      conv_lhs => rw [show Nat.size m = (Nat.size m - 1) + 1 by omega, pow_succ, mul_comm]
    omega
  have htop : m.testBit (Nat.size m - 1) = true := by
    rw [Nat.testBit_eq_decide_div_mod_eq, decide_eq_true_eq,
        Nat.div_eq_of_lt_le (show 1 * 2 ^ (Nat.size m - 1) ≤ m by linarith) hhi]
  rw [h (Nat.size m - 1) (by omega)] at htop
  cases htop

private lemma lor_lt_pow {x y k : ℕ} (hx : x < 2 ^ k) (hy : y < 2 ^ k) : Nat.lor x y < 2 ^ k := by
  apply lt_pow_of_tb_false
  intro j hj
  rw [tb_lor,
      Nat.testBit_lt_two_pow (lt_of_lt_of_le hx (Nat.pow_le_pow_right (by omega) hj)),
      Nat.testBit_lt_two_pow (lt_of_lt_of_le hy (Nat.pow_le_pow_right (by omega) hj))]
  rfl

private lemma xor_lt_pow {x y k : ℕ} (hx : x < 2 ^ k) (hy : y < 2 ^ k) : Nat.xor x y < 2 ^ k := by
  apply lt_pow_of_tb_false
  intro j hj
  rw [tb_xor,
      Nat.testBit_lt_two_pow (lt_of_lt_of_le hx (Nat.pow_le_pow_right (by omega) hj)),
      Nat.testBit_lt_two_pow (lt_of_lt_of_le hy (Nat.pow_le_pow_right (by omega) hj))]
  rfl

private lemma sqK_add (mask a b c n u v x : Nat) :
    sqK mask a b c n (u + v) x = sqK mask a b c n v (sqK mask a b c n u x) := by
  induction u generalizing x with
  | zero => simp [sqK]
  | succ u ih => rw [Nat.succ_add, sqK, sqK, ih]

private lemma sqK_of_okL {mask a b c n x : Nat} {xs : List (Nat × Nat)}
    (h : okL mask a b c n x xs = true) :
    sqK mask a b c n (sumK xs) x = lastY x xs := by
  induction xs generalizing x with
  | nil => simp [sumK, sqK, lastY]
  | cons p rest ih =>
    rcases p with ⟨k, y⟩
    simp only [okL] at h
    cases hb : Nat.beq (sqK mask a b c n k x) y with
    | false => rw [hb] at h; cases h
    | true =>
      rw [hb] at h
      simp only [sumK, lastY]
      rw [sqK_add, Nat.eq_of_beq_eq_true hb]
      exact ih h

private lemma step {mask a b c n k0 x : Nat} (h0 : sqK mask a b c n k0 2 = x)
    (xs : List (Nat × Nat)) (h1 : okL mask a b c n x xs = true) :
    sqK mask a b c n (k0 + sumK xs) 2 = lastY x xs := by
  rw [sqK_add, h0]; exact sqK_of_okL h1

-- ===== Decoding Nat bitmasks to (ZMod 2)[X] =====

private noncomputable def ofMask (m : ℕ) : (ZMod 2)[X] :=
  ∑ i ∈ Finset.range (Nat.size m), if m.testBit i then X ^ i else 0

private lemma ofMask_coeff (m i : ℕ) :
    (ofMask m).coeff i = if m.testBit i then 1 else 0 := by
  unfold ofMask
  rw [Polynomial.finsetSum_coeff]
  by_cases hi : i < Nat.size m
  · rw [Finset.sum_eq_single i]
    · by_cases hb : m.testBit i <;> simp [hb]
    · intro j _ hji
      by_cases hb : m.testBit j <;> simp [hb, Polynomial.coeff_X_pow, Ne.symm hji]
    · intro h; exact absurd (Finset.mem_range.mpr hi) h
  · have hbf : m.testBit i = false := Nat.testBit_lt_two_pow (by
      calc m < 2 ^ Nat.size m := Nat.lt_size_self m
        _ ≤ 2 ^ i := Nat.pow_le_pow_right (by omega) (by omega))
    rw [if_neg (by simp [hbf])]
    apply Finset.sum_eq_zero
    intro j hj
    have hji : i ≠ j := by have := Finset.mem_range.mp hj; omega
    by_cases hb : m.testBit j <;> simp [hb, Polynomial.coeff_X_pow, hji]

private lemma ofMask_eq_sum_of_lt {m N : ℕ} (h : m < 2 ^ N) :
    ofMask m = ∑ i ∈ Finset.range N, if m.testBit i then X ^ i else 0 := by
  ext i
  rw [ofMask_coeff, Polynomial.finsetSum_coeff]
  by_cases hi : i < N
  · rw [Finset.sum_eq_single i]
    · by_cases hb : m.testBit i <;> simp [hb]
    · intro j _ hji
      by_cases hb : m.testBit j <;> simp [hb, Polynomial.coeff_X_pow, Ne.symm hji]
    · intro habs; exact absurd (Finset.mem_range.mpr hi) habs
  · have hbf : m.testBit i = false := Nat.testBit_lt_two_pow (by
      calc m < 2 ^ N := h
        _ ≤ 2 ^ i := Nat.pow_le_pow_right (by omega) (by omega))
    rw [if_neg (by simp [hbf])]
    symm
    apply Finset.sum_eq_zero
    intro j hj
    have hji : i ≠ j := by have := Finset.mem_range.mp hj; omega
    by_cases hb : m.testBit j <;> simp [hb, Polynomial.coeff_X_pow, hji]

private lemma ofMask_two : ofMask 2 = (X : (ZMod 2)[X]) := by
  ext i
  rw [ofMask_coeff, Polynomial.coeff_X]
  by_cases h1 : i = 1
  · subst h1; decide
  · have hb : (2 : ℕ).testBit i = false := by
      cases i with
      | zero => decide
      | succ i =>
        cases i with
        | zero => exact absurd rfl h1
        | succ j =>
          exact Nat.testBit_lt_two_pow (lt_of_lt_of_le (by omega : 2 < 2 ^ 2)
            (Nat.pow_le_pow_right (by omega) (by omega)))
    simp [hb, Ne.symm h1]

private lemma ofMask_xor (x y : ℕ) : ofMask (Nat.xor x y) = ofMask x + ofMask y := by
  ext i
  rw [ofMask_coeff, Polynomial.coeff_add, ofMask_coeff, ofMask_coeff, tb_xor]
  cases x.testBit i <;> cases y.testBit i <;> decide

private lemma ofMask_shiftLeft (x k : ℕ) : ofMask (Nat.shiftLeft x k) = X ^ k * ofMask x := by
  ext i
  rw [ofMask_coeff, Polynomial.coeff_X_pow_mul', tb_sl]
  by_cases hki : k ≤ i
  · simp [hki, ofMask_coeff]
  · simp [hki]

private lemma ofMask_split (x n : ℕ) :
    ofMask x = ofMask (Nat.land x (mkM n)) + X ^ n * ofMask (Nat.shiftRight x n) := by
  ext i
  rw [ofMask_coeff, Polynomial.coeff_add, ofMask_coeff, Polynomial.coeff_X_pow_mul',
      tb_land, mkM, sl_eq, one_mul, show Nat.sub (2 ^ n) 1 = 2 ^ n - 1 from rfl,
      Nat.testBit_two_pow_sub_one]
  by_cases hin : n ≤ i
  · have hlt : ¬ i < n := by omega
    simp only [hlt, decide_false, Bool.and_false, Bool.false_eq_true, ↓reduceIte, zero_add,
               hin, ofMask_coeff, tb_sr, Nat.add_sub_cancel' hin]
  · have hlt : i < n := by omega
    simp only [hlt, decide_true, Bool.and_true, hin, ↓reduceIte, add_zero]

private lemma zmod2_add_self (a : (ZMod 2)[X]) : a + a = 0 := by
  ext i
  rw [Polynomial.coeff_add, Polynomial.coeff_zero]
  generalize a.coeff i = c
  fin_cases c <;> decide

private lemma zmod2_neg_eq (a : (ZMod 2)[X]) : -a = a := by
  apply eq_of_sub_eq_zero
  rw [sub_eq_add_neg, zmod2_add_self]

private lemma zmod2_sub_eq_add (a b : (ZMod 2)[X]) : a - b = a + b := by
  rw [sub_eq_add_neg, zmod2_neg_eq]

private lemma two_zmod2_poly : (2 : (ZMod 2)[X]) = 0 := by
  have : (2 : ZMod 2) = 0 := by decide
  rw [← Polynomial.C_ofNat, this, Polynomial.C_0]

private noncomputable def penta (n a b c : ℕ) : (ZMod 2)[X] :=
  X ^ n + X ^ a + X ^ b + X ^ c + 1

private lemma testBit_one_of_ne_zero {i : ℕ} (hi : i ≠ 0) : (1 : ℕ).testBit i = false :=
  Nat.testBit_lt_two_pow (lt_of_lt_of_le (by omega : 1 < 2 ^ 1)
    (Nat.pow_le_pow_right (by omega) (by omega)))

private lemma zmod2_one_ne_zero : (1 : ZMod 2) ≠ 0 := by decide

private lemma ofMask_penta {n a b c : ℕ} (hc0 : 0 < c) (hcb : c < b) (hba : b < a) (han : a < n) :
    ofMask (mkP n a b c) = penta n a b c := by
  ext i
  rw [ofMask_coeff, mkP, penta]
  simp only [tb_lor, sl_eq, one_mul, Nat.testBit_two_pow,
    Polynomial.coeff_add, Polynomial.coeff_X_pow, Polynomial.coeff_one]
  by_cases hn : i = n
  · subst hn; simp [show i ≠ a by omega, show i ≠ b by omega, show i ≠ c by omega,
                    show a ≠ i by omega, show b ≠ i by omega, show c ≠ i by omega,
                    show i ≠ 0 by omega, testBit_one_of_ne_zero (show i ≠ 0 by omega)]
  · by_cases ha : i = a
    · subst ha; simp [hn, show i ≠ b by omega, show i ≠ c by omega,
                      show n ≠ i by omega, show b ≠ i by omega, show c ≠ i by omega,
                      show i ≠ 0 by omega, testBit_one_of_ne_zero (show i ≠ 0 by omega)]
    · by_cases hb : i = b
      · subst hb; simp [hn, ha, show i ≠ c by omega,
                        show n ≠ i by omega, show a ≠ i by omega, show c ≠ i by omega,
                        show i ≠ 0 by omega, testBit_one_of_ne_zero (show i ≠ 0 by omega)]
      · by_cases hc : i = c
        · subst hc; simp [hn, ha, hb,
                          show n ≠ i by omega, show a ≠ i by omega, show b ≠ i by omega,
                          show i ≠ 0 by omega, testBit_one_of_ne_zero (show i ≠ 0 by omega)]
        · by_cases h0 : i = 0
          · subst h0; simp [hn, ha, hb, hc, show n ≠ 0 by omega, show a ≠ 0 by omega, show b ≠ 0 by omega, show c ≠ 0 by omega]
          · simp [hn, ha, hb, hc, h0, Ne.symm hn, Ne.symm ha, Ne.symm hb, Ne.symm hc,
                  testBit_one_of_ne_zero h0]

private lemma penta_natDegree {n a b c : ℕ} (hc0 : 0 < c) (hcb : c < b) (hba : b < a) (han : a < n) :
    (penta n a b c).natDegree = n := by
  unfold penta
  have h1 : (X ^ a + X ^ b + X ^ c + 1 : (ZMod 2)[X]).natDegree < n := by
    have hdeg1 : (1 : (ZMod 2)[X]).natDegree < n := by simp; omega
    have hdegc : (X ^ c : (ZMod 2)[X]).natDegree < n := by simpa using (show c < n by omega)
    have hdegb : (X ^ b : (ZMod 2)[X]).natDegree < n := by simpa using (show b < n by omega)
    have hdega : (X ^ a : (ZMod 2)[X]).natDegree < n := by simpa using han
    calc (X ^ a + X ^ b + X ^ c + 1 : (ZMod 2)[X]).natDegree
        ≤ max (X ^ a + X ^ b + X ^ c : (ZMod 2)[X]).natDegree (1 : (ZMod 2)[X]).natDegree :=
          Polynomial.natDegree_add_le _ _
      _ < n := max_lt (lt_of_le_of_lt (Polynomial.natDegree_add_le _ _)
          (max_lt (lt_of_le_of_lt (Polynomial.natDegree_add_le _ _) (max_lt hdega hdegb)) hdegc)) hdeg1
  rw [show (X ^ n + X ^ a + X ^ b + X ^ c + 1 : (ZMod 2)[X]) = X ^ n + (X ^ a + X ^ b + X ^ c + 1) by ring,
      Polynomial.natDegree_add_eq_left_of_natDegree_lt]
  · simp
  · simpa using h1

private lemma penta_support_card {n a b c : ℕ} (hc0 : 0 < c) (hcb : c < b) (hba : b < a) (han : a < n) :
    (penta n a b c).support.card = 5 := by
  have hsup : (penta n a b c).support = ({n, a, b, c, 0} : Finset ℕ) := by
    ext i
    simp only [Polynomial.mem_support_iff, penta, Polynomial.coeff_add, Polynomial.coeff_X_pow,
      Polynomial.coeff_one, Finset.mem_insert, Finset.mem_singleton]
    by_cases hn : i = n
    · subst hn; simp [show i ≠ a by omega, show i ≠ b by omega, show i ≠ c by omega, show i ≠ 0 by omega]
    · by_cases ha : i = a
      · subst ha; simp [hn, show i ≠ b by omega, show i ≠ c by omega, show i ≠ 0 by omega]
      · by_cases hb : i = b
        · subst hb; simp [hn, ha, show i ≠ c by omega, show i ≠ 0 by omega]
        · by_cases hc : i = c
          · subst hc; simp [hn, ha, hb, show i ≠ 0 by omega]
          · by_cases h0 : i = 0
            · subst h0; simp [hn, ha, hb, hc]
            · simp [hn, ha, hb, hc, h0]
  rw [hsup]
  simp [Finset.card_insert_of_notMem, show n ≠ a by omega, show n ≠ b by omega, show n ≠ c by omega,
        show n ≠ 0 by omega, show a ≠ b by omega, show a ≠ c by omega, show a ≠ 0 by omega,
        show b ≠ c by omega, show b ≠ 0 by omega, show c ≠ 0 by omega]

-- ===== Soundness of broadword spread64 / spread320 =====

private lemma spread_step {k m y x : ℕ} (hk : 0 < k)
    (hm : ∀ j < 128, m.testBit j = decide (j % (2 * k) < k))
    (hy : ∀ j < 128, y.testBit j =
      (decide (j % (4 * k) < 2 * k) && x.testBit (j / (4 * k) * (2 * k) + j % (4 * k)))) :
    ∀ j < 128, (Nat.land (Nat.lor y (Nat.shiftLeft y k)) m).testBit j =
      (decide (j % (2 * k) < k) && x.testBit (j / (2 * k) * k + j % (2 * k))) := by
  intro j hj
  rw [tb_land, tb_lor, tb_sl, hm j hj]
  by_cases hmod : j % (2 * k) < k
  · simp only [hmod, decide_true, Bool.and_true, Bool.true_and]
    set q := j / (4 * k)
    set r := j % (4 * k)
    have hqr : 4 * k * q + r = j := Nat.div_add_mod j (4 * k)
    have hr_lt : r < 4 * k := Nat.mod_lt j (by omega)
    have h2m : r % (2 * k) = j % (2 * k) := by
      have : j % (4 * k) % (2 * k) = j % (2 * k) := Nat.mod_mod_of_dvd j ⟨2, by ring⟩
      exact this
    have hcases : r < 2 * k ∨ (2 * k ≤ r ∧ r < 3 * k) := by
      have hdm : 2 * k * (r / (2 * k)) + r % (2 * k) = r := Nat.div_add_mod r (2 * k)
      have hlt_q : r / (2 * k) < 2 := Nat.div_lt_of_lt_mul (by linarith)
      have hq2 : r / (2 * k) = 0 ∨ r / (2 * k) = 1 := by
        match hqv : r / (2 * k), hlt_q with
        | 0, _ => exact Or.inl rfl
        | 1, _ => exact Or.inr rfl
        | n + 2, h => omega
      rcases hq2 with h0 | h1
      · left; rw [h0, mul_zero, zero_add] at hdm; rw [← hdm, h2m]; omega
      · right; rw [h1, mul_one, h2m] at hdm; constructor <;> omega
    rcases hcases with hlt | ⟨hge, hlt⟩
    · have hr_eq : r = j % (2 * k) := by
        rw [← h2m, Nat.mod_eq_of_lt hlt]
      have hq2 : j / (2 * k) = 2 * q := by
        apply Nat.div_eq_of_lt_le <;> linarith
      have hidx : q * (2 * k) + r = j / (2 * k) * k + j % (2 * k) := by
        rw [hq2, hr_eq]; ring
      rw [hy j hj]
      have hy_val : (decide (r < 2 * k) && x.testBit (q * (2 * k) + r)) =
          x.testBit (j / (2 * k) * k + j % (2 * k)) := by
        simp only [hlt, decide_true, Bool.true_and, hidx]
      have hright : (decide (k ≤ j) && y.testBit (j - k)) = false := by
        by_cases hkj : k ≤ j
        · simp only [hkj, decide_true, Bool.true_and, hy (j - k) (by omega)]
          have hlt_r : r < k := by rw [hr_eq]; exact hmod
          have hbig : ¬ (j - k) % (4 * k) < 2 * k := by
            by_cases hq0 : q = 0
            · exfalso; rw [hq0, mul_zero, zero_add] at hqr; omega
            · have hjk : (r + 3 * k) + 4 * k * (q - 1) = j - k := by
                have hqpos : 1 ≤ q := Nat.one_le_iff_ne_zero.mpr hq0
                have h1 : 4 * k * (q - 1) + 4 * k = 4 * k * q := by
                  have : (q - 1) + 1 = q := Nat.sub_add_cancel hqpos
                  calc 4 * k * (q - 1) + 4 * k = 4 * k * ((q - 1) + 1) := by ring
                    _ = 4 * k * q := by rw [this]
                omega
              have hmod_jk : (j - k) % (4 * k) = r + 3 * k := by
                rw [← hjk, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]
              rw [hmod_jk]; omega
          simp [hbig]
        · simp [hkj]
      rw [hy_val, hright, Bool.or_false]
    · have hkj : k ≤ j := by omega
      have hr_sub : r = 2 * k + j % (2 * k) := by
        have hdm := Nat.div_add_mod r (2 * k)
        have hq1 : r / (2 * k) = 1 := Nat.div_eq_of_lt_le (by omega) (by omega)
        rw [hq1, mul_one, h2m] at hdm
        omega
      have hjk_eq : (r - k) + 4 * k * q = j - k := by omega
      have hjk_div : (j - k) / (4 * k) = q := by
        rw [← hjk_eq, Nat.add_mul_div_left _ _ (by omega : 0 < 4 * k), Nat.div_eq_of_lt (by omega), zero_add]
      have hjk_mod : (j - k) % (4 * k) = r - k := by
        rw [← hjk_eq, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]
      have hq2 : j / (2 * k) = 2 * q + 1 := by
        rw [show j = j % (2 * k) + 2 * k * (2 * q + 1) by linarith,
            Nat.add_mul_div_left _ _ (by omega : 0 < 2 * k),
            Nat.div_eq_of_lt (Nat.mod_lt j (by omega)), zero_add]
      have hidx : q * (2 * k) + (r - k) = j / (2 * k) * k + j % (2 * k) := by
        rw [hq2, show r - k = k + j % (2 * k) by omega]; ring
      rw [hy j hj, hy (j - k) (by omega), hjk_div, hjk_mod]
      have hnot : ¬ j % (4 * k) < 2 * k := by change ¬ r < 2 * k; omega
      have hok : r - k < 2 * k := by omega
      simp only [hnot, decide_false, Bool.false_and, Bool.false_or, hkj, decide_true, Bool.true_and,
                 hok, hidx]
  · simp [hmod]

private lemma spread64_lt (x : ℕ) : spread64 x < 2 ^ 128 :=
  Nat.lt_of_le_of_lt (land_le_r _ _) (by norm_num)

private lemma spread64_testBit {x : ℕ} (hx : x < 2 ^ 64) (j : ℕ) :
    (spread64 x).testBit j = (decide (j % 2 = 0) && x.testBit (j / 2)) := by
  by_cases hj : j < 128
  · have h0 : ∀ i < 128, x.testBit i =
        (decide (i % (4 * 32) < 2 * 32) && x.testBit (i / (4 * 32) * (2 * 32) + i % (4 * 32))) := by
      intro i hi
      simp only [Nat.mod_eq_of_lt hi, Nat.div_eq_of_lt hi, zero_mul, zero_add]
      by_cases h64 : i < 64
      · simp [h64]
      · have hb : x.testBit i = false := Nat.testBit_lt_two_pow
          (lt_of_lt_of_le hx (Nat.pow_le_pow_right (by omega) (by omega)))
        simp [h64, hb]
    have h1 := spread_step (k := 32) (by omega) (m := 0x00000000ffffffff00000000ffffffff)
      (by intro i hi; revert i hi; decide) h0
    have h2 := spread_step (k := 16) (by omega) (m := 0x0000ffff0000ffff0000ffff0000ffff)
      (by intro i hi; revert i hi; decide) h1
    have h3 := spread_step (k := 8) (by omega) (m := 0x00ff00ff00ff00ff00ff00ff00ff00ff)
      (by intro i hi; revert i hi; decide) h2
    have h4 := spread_step (k := 4) (by omega) (m := 0x0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f)
      (by intro i hi; revert i hi; decide) h3
    have h5 := spread_step (k := 2) (by omega) (m := 0x33333333333333333333333333333333)
      (by intro i hi; revert i hi; decide) h4
    have h6 := spread_step (k := 1) (by omega) (m := 0x55555555555555555555555555555555)
      (by intro i hi; revert i hi; decide) h5
    have hres := h6 j hj
    have heq : (j % 2 < 1) ↔ (j % 2 = 0) := by omega
    simp only [Nat.reduceMul, heq] at hres
    unfold spread64
    dsimp only
    by_cases hm : j % 2 = 0
    · simpa [hm] using hres
    · simpa [hm] using hres
  · have h1 : (spread64 x).testBit j = false :=
      Nat.testBit_lt_two_pow (lt_of_lt_of_le (spread64_lt x) (Nat.pow_le_pow_right (by omega) (by omega)))
    have h2 : x.testBit (j / 2) = false :=
      Nat.testBit_lt_two_pow (lt_of_lt_of_le hx (Nat.pow_le_pow_right (by omega) (by omega)))
    simp [h1, h2]

private lemma land_ff_lt (x : ℕ) : Nat.land x 0xffffffffffffffff < 2 ^ 64 :=
  Nat.lt_of_le_of_lt (land_le_r _ _) (by norm_num)

private lemma tb_land_ff (x i : ℕ) :
    (Nat.land x 0xffffffffffffffff).testBit i = (decide (i < 64) && x.testBit i) := by
  rw [tb_land, show (0xffffffffffffffff : ℕ) = 2 ^ 64 - 1 by norm_num,
      Nat.testBit_two_pow_sub_one, Bool.and_comm]

private lemma spread320_testBit {x : ℕ} (hx : x < two320) (j : ℕ) :
    (spread320 x).testBit j = (decide (j % 2 = 0) && x.testBit (j / 2)) := by
  rw [two320_eq] at hx
  unfold spread320
  simp only [tb_lor, tb_sl]
  have h0 := spread64_testBit (land_ff_lt x)
  have h1 := spread64_testBit (land_ff_lt (Nat.shiftRight x 64))
  have h2 := spread64_testBit (land_ff_lt (Nat.shiftRight x 128))
  have h3 := spread64_testBit (land_ff_lt (Nat.shiftRight x 192))
  have h4 := spread64_testBit (show Nat.shiftRight x 256 < 2 ^ 64 by
    rw [sr_eq]
    exact Nat.div_lt_of_lt_mul (by
      calc x < 2 ^ 320 := hx
        _ = 2 ^ 256 * 2 ^ 64 := by rw [← pow_add]))
  have hz : ∀ y k, y < 2 ^ 128 → 128 ≤ k → y.testBit k = false := fun y k hy hk =>
    Nat.testBit_lt_two_pow (lt_of_lt_of_le hy (Nat.pow_le_pow_right (by omega) hk))
  by_cases c0 : j < 128
  · simp only [show ¬ 128 ≤ j by omega, show ¬ 256 ≤ j by omega, show ¬ 384 ≤ j by omega,
               show ¬ 512 ≤ j by omega, decide_false, Bool.false_and, Bool.or_false]
    rw [h0 j, tb_land_ff]
    simp [show j / 2 < 64 by omega]
  · by_cases c1 : j < 256
    · have z0 := hz (spread64 (Nat.land x 0xffffffffffffffff)) j (spread64_lt _) (by omega)
      simp only [z0, show 128 ≤ j by omega, show ¬ 256 ≤ j by omega, show ¬ 384 ≤ j by omega,
                 show ¬ 512 ≤ j by omega, decide_true, decide_false, Bool.true_and, Bool.false_and,
                 Bool.false_or, Bool.or_false]
      rw [h1 (j - 128), tb_land_ff, tb_sr]
      simp [show (j - 128) % 2 = j % 2 by omega, show (j - 128) / 2 < 64 by omega,
            show 64 + (j - 128) / 2 = j / 2 by omega]
    · by_cases c2 : j < 384
      · have z0 := hz (spread64 (Nat.land x 0xffffffffffffffff)) j (spread64_lt _) (by omega)
        have z1 := hz (spread64 (Nat.land (Nat.shiftRight x 64) 0xffffffffffffffff)) (j - 128) (spread64_lt _) (by omega)
        simp only [z0, z1, show 128 ≤ j by omega, show 256 ≤ j by omega, show ¬ 384 ≤ j by omega,
                   show ¬ 512 ≤ j by omega, decide_true, decide_false, Bool.true_and, Bool.false_and,
                   Bool.false_or, Bool.or_false]
        rw [h2 (j - 256), tb_land_ff, tb_sr]
        simp [show (j - 256) % 2 = j % 2 by omega, show (j - 256) / 2 < 64 by omega,
              show 128 + (j - 256) / 2 = j / 2 by omega]
      · by_cases c3 : j < 512
        · have z0 := hz (spread64 (Nat.land x 0xffffffffffffffff)) j (spread64_lt _) (by omega)
          have z1 := hz (spread64 (Nat.land (Nat.shiftRight x 64) 0xffffffffffffffff)) (j - 128) (spread64_lt _) (by omega)
          have z2 := hz (spread64 (Nat.land (Nat.shiftRight x 128) 0xffffffffffffffff)) (j - 256) (spread64_lt _) (by omega)
          simp only [z0, z1, z2, show 128 ≤ j by omega, show 256 ≤ j by omega, show 384 ≤ j by omega,
                     show ¬ 512 ≤ j by omega, decide_true, decide_false, Bool.true_and, Bool.false_and,
                     Bool.false_or, Bool.or_false]
          rw [h3 (j - 384), tb_land_ff, tb_sr]
          simp [show (j - 384) % 2 = j % 2 by omega, show (j - 384) / 2 < 64 by omega,
                show 192 + (j - 384) / 2 = j / 2 by omega]
        · by_cases c4 : j < 640
          · have z0 := hz (spread64 (Nat.land x 0xffffffffffffffff)) j (spread64_lt _) (by omega)
            have z1 := hz (spread64 (Nat.land (Nat.shiftRight x 64) 0xffffffffffffffff)) (j - 128) (spread64_lt _) (by omega)
            have z2 := hz (spread64 (Nat.land (Nat.shiftRight x 128) 0xffffffffffffffff)) (j - 256) (spread64_lt _) (by omega)
            have z3 := hz (spread64 (Nat.land (Nat.shiftRight x 192) 0xffffffffffffffff)) (j - 384) (spread64_lt _) (by omega)
            simp only [z0, z1, z2, z3, show 128 ≤ j by omega, show 256 ≤ j by omega, show 384 ≤ j by omega,
                       show 512 ≤ j by omega, decide_true, Bool.true_and, Bool.false_or, Bool.or_false]
            rw [h4 (j - 512), tb_sr]
            simp [show (j - 512) % 2 = j % 2 by omega,
                  show 256 + (j - 512) / 2 = j / 2 by omega]
          · have z0 := hz (spread64 (Nat.land x 0xffffffffffffffff)) j (spread64_lt _) (by omega)
            have z1 := hz (spread64 (Nat.land (Nat.shiftRight x 64) 0xffffffffffffffff)) (j - 128) (spread64_lt _) (by omega)
            have z2 := hz (spread64 (Nat.land (Nat.shiftRight x 128) 0xffffffffffffffff)) (j - 256) (spread64_lt _) (by omega)
            have z3 := hz (spread64 (Nat.land (Nat.shiftRight x 192) 0xffffffffffffffff)) (j - 384) (spread64_lt _) (by omega)
            have z4 := hz (spread64 (Nat.shiftRight x 256)) (j - 512) (spread64_lt _) (by omega)
            have hx0 : x.testBit (j / 2) = false := by
              have hle : two320 ≤ 2 ^ (j / 2) := by
                rw [two320, show j / 2 = 160 + (j / 2 - 160) by omega, pow_add]
                exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (Nat.succ_pos 1) (by omega))
              exact Nat.testBit_lt_two_pow (lt_of_lt_of_le (by rwa [← two320_eq] at hx) hle)
            simp only [z0, z1, z2, z3, z4, hx0, Bool.and_false, Bool.or_false]

private lemma ofMask_sq (m : ℕ) :
    (ofMask m) ^ 2 = ∑ i ∈ Finset.range (Nat.size m), if m.testBit i then X ^ (2 * i) else 0 := by
  have : CharP (ZMod 2)[X] 2 := Polynomial.charP
  have hfrob : ∀ (s : Finset ℕ) (f : ℕ → (ZMod 2)[X]),
      (∑ i ∈ s, f i) ^ 2 = ∑ i ∈ s, (f i) ^ 2 := by
    intro s f
    induction s using Finset.cons_induction with
    | empty => simp
    | cons a s ha ih => rw [Finset.sum_cons, Finset.sum_cons, add_pow_char, ih]
  unfold ofMask
  rw [hfrob]
  apply Finset.sum_congr rfl
  intro i _
  by_cases hb : m.testBit i <;> simp [hb, ← pow_mul, mul_comm]

private lemma ofMask_spread320 {x : ℕ} (hx : x < two320) :
    ofMask (spread320 x) = (ofMask x) ^ 2 := by
  rw [ofMask_sq]
  ext j
  rw [ofMask_coeff, spread320_testBit hx, Polynomial.finsetSum_coeff]
  by_cases he : j % 2 = 0
  · simp only [he, decide_true, Bool.true_and]
    by_cases hlt : j / 2 < Nat.size x
    · rw [Finset.sum_eq_single (j / 2)]
      · have h2 : 2 * (j / 2) = j := by omega
        by_cases hb : x.testBit (j / 2) <;> simp [hb, h2]
      · intro i _ hi
        have hne : j ≠ 2 * i := by omega
        by_cases hb : x.testBit i <;> simp [hb, Polynomial.coeff_X_pow, hne]
      · intro habs; exact absurd (Finset.mem_range.mpr hlt) habs
    · have hbf : x.testBit (j / 2) = false := Nat.testBit_lt_two_pow (by
        calc x < 2 ^ Nat.size x := Nat.lt_size_self x
          _ ≤ 2 ^ (j / 2) := Nat.pow_le_pow_right (by omega) (by omega))
      rw [if_neg (by simp [hbf])]
      symm
      apply Finset.sum_eq_zero
      intro i hi
      have hne : j ≠ 2 * i := by
        have := Finset.mem_range.mp hi
        omega
      by_cases hb : x.testBit i <;> simp [hb, Polynomial.coeff_X_pow, hne]
  · simp only [he, decide_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
    symm
    apply Finset.sum_eq_zero
    intro i _
    have hne : j ≠ 2 * i := by omega
    by_cases hb : x.testBit i <;> simp [hb, Polynomial.coeff_X_pow, hne]

-- ===== Sparse reduction soundness and degree bound =====

private lemma redOnce_dvd (a b c n g : ℕ) :
    penta n a b c ∣ ofMask (redOnce (mkM n) a b c n g) - ofMask g := by
  unfold redOnce
  rw [ofMask_xor, ofMask_xor, ofMask_xor, ofMask_xor,
      ofMask_shiftLeft, ofMask_shiftLeft, ofMask_shiftLeft,
      ofMask_split g n, zmod2_sub_eq_add]
  refine ⟨ofMask (Nat.shiftRight g n), ?_⟩
  unfold penta
  ring_nf
  simp [two_zmod2_poly]

private lemma redOnce_lt_max {a b c n g B : ℕ} (hcb : c < b) (hba : b < a)
    (hg : g < 2 ^ B) (hBn : n ≤ B) :
    redOnce (mkM n) a b c n g < 2 ^ max n (B - n + a) := by
  unfold redOnce
  set M := max n (B - n + a)
  have hhi : Nat.shiftRight g n < 2 ^ (B - n) := by
    rw [sr_eq]
    exact Nat.div_lt_of_lt_mul (by calc g < 2 ^ B := hg
      _ = 2 ^ n * 2 ^ (B - n) := by rw [← pow_add, Nat.add_sub_cancel' hBn])
  have hlo : Nat.land g (mkM n) < 2 ^ M := by
    have : Nat.land g (mkM n) < 2 ^ n := by
      rw [mkM, sl_eq, one_mul]
      exact Nat.lt_of_le_of_lt (land_le_r _ _) (Nat.sub_lt (by positivity) (by omega))
    exact lt_of_lt_of_le this (Nat.pow_le_pow_right (by omega) (le_max_left _ _))
  have hsh : ∀ k, k ≤ a → Nat.shiftLeft (Nat.shiftRight g n) k < 2 ^ M := by
    intro k hk
    rw [sl_eq]
    calc Nat.shiftRight g n * 2 ^ k
        < 2 ^ (B - n) * 2 ^ k := Nat.mul_lt_mul_of_pos_right hhi (by positivity)
      _ = 2 ^ (B - n + k) := by rw [← pow_add]
      _ ≤ 2 ^ M := Nat.pow_le_pow_right (by omega) (by omega)
  have h0 : Nat.shiftRight g n < 2 ^ M :=
    lt_of_lt_of_le hhi (Nat.pow_le_pow_right (by omega) (by omega))
  exact xor_lt_pow hlo (xor_lt_pow h0 (xor_lt_pow (hsh c (by omega))
    (xor_lt_pow (hsh b (by omega)) (hsh a (le_refl a)))))

private lemma spread320_lt {n x : ℕ} (hn : n ≤ 320) (hx : x < 2 ^ n) :
    spread320 x < 2 ^ (2 * n - 1) := by
  have hx320 : x < two320 := lt_of_lt_of_le hx (pow_le_two320 hn)
  apply lt_pow_of_tb_false
  intro j hj
  rw [spread320_testBit hx320]
  by_cases he : j % 2 = 0
  · have hxj : x.testBit (j / 2) = false := Nat.testBit_lt_two_pow
      (lt_of_lt_of_le hx (Nat.pow_le_pow_right (Nat.succ_pos 1) (by omega)))
    simp [he, hxj]
  · simp [he]

private lemma sqMod_lt {a b c n x : ℕ}
    (hc0 : 0 < c) (hcb : c < b) (hba : b < a) (han : a < n) (hn : n ≤ 320) (h2a : 2 * a - 1 ≤ n)
    (hx : x < 2 ^ n) :
    sqMod (mkM n) a b c n x < 2 ^ n := by
  unfold sqMod
  have h1 : spread320 x < 2 ^ (2 * n - 1) := spread320_lt hn hx
  have h2 := redOnce_lt_max hcb hba h1 (show n ≤ 2 * n - 1 by omega)
  have hM1 : max n (2 * n - 1 - n + a) = n - 1 + a := by omega
  rw [hM1] at h2
  have h3 := redOnce_lt_max hcb hba h2 (show n ≤ n - 1 + a by omega)
  have hM2 : max n (n - 1 + a - n + a) = n := by omega
  rwa [hM2] at h3

private lemma sqMod_dvd {a b c n x : ℕ} (hn : n ≤ 320) (hx : x < 2 ^ n) :
    penta n a b c ∣ ofMask (sqMod (mkM n) a b c n x) - (ofMask x) ^ 2 := by
  unfold sqMod
  have hx320 : x < two320 := lt_of_lt_of_le hx (pow_le_two320 hn)
  have h1 := redOnce_dvd a b c n (redOnce (mkM n) a b c n (spread320 x))
  have h2 := redOnce_dvd a b c n (spread320 x)
  rw [← ofMask_spread320 hx320]
  simpa using dvd_add h1 h2

private lemma sqK_lt {a b c n k x : ℕ}
    (hc0 : 0 < c) (hcb : c < b) (hba : b < a) (han : a < n) (hn : n ≤ 320) (h2a : 2 * a - 1 ≤ n)
    (hx : x < 2 ^ n) :
    sqK (mkM n) a b c n k x < 2 ^ n := by
  induction k generalizing x with
  | zero => exact hx
  | succ k ih => exact ih (sqMod_lt hc0 hcb hba han hn h2a hx)

private lemma sqK_dvd {a b c n k x : ℕ}
    (hc0 : 0 < c) (hcb : c < b) (hba : b < a) (han : a < n) (hn : n ≤ 320) (h2a : 2 * a - 1 ≤ n)
    (hx : x < 2 ^ n) :
    penta n a b c ∣ ofMask (sqK (mkM n) a b c n k x) - (ofMask x) ^ (2 ^ k) := by
  induction k generalizing x with
  | zero => simp [sqK]
  | succ k ih =>
    rw [sqK]
    have hstep := sqMod_dvd (a := a) (b := b) (c := c) hn hx
    have hrest := ih (sqMod_lt hc0 hcb hba han hn h2a hx)
    rw [show (ofMask x) ^ (2 ^ (k + 1)) = ((ofMask x) ^ 2) ^ (2 ^ k) by rw [← pow_mul, pow_succ, mul_comm]]
    simpa using dvd_add hrest (dvd_trans hstep (sub_dvd_pow_sub_pow _ _ (2 ^ k)))

-- ===== Kronecker base-512 Bézout soundness =====

private lemma pow512_eq (m : ℕ) : 512 ^ m = 2 ^ (9 * m) := by
  rw [show (512 : ℕ) = 2 ^ 9 by norm_num, ← pow_mul]

private lemma kronPow_eq_sum (d x : ℕ) :
    kronPow d x = ∑ i ∈ Finset.range (2 ^ d), (if x.testBit i then 1 else 0) * 512 ^ i := by
  induction d generalizing x with
  | zero =>
    simp only [kronPow, pow_zero, Finset.range_one, Finset.sum_singleton, mul_one,
               land_one_eq, Nat.testBit_zero]
    rcases Nat.mod_two_eq_zero_or_one x with h | h <;> simp [h]
  | succ d ih =>
    rw [kronPow, ih x, ih (Nat.shiftRight x (Nat.shiftLeft 1 d))]
    rw [show 2 ^ (d + 1) = 2 ^ d + 2 ^ d by ring, Finset.sum_range_add]
    congr 1
    rw [sl_eq, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro i _
    rw [tb_sr, sl_eq, one_mul, show Nat.mul 9 (2 ^ d) = 9 * 2 ^ d from rfl,
        ← pow512_eq (2 ^ d), mul_assoc, ← pow_add, add_comm (2 ^ d) i]

private lemma sum_base512_lt {N : ℕ} (f : ℕ → ℕ) (hf : ∀ i, f i < 512) :
    ∑ i ∈ Finset.range N, f i * 512 ^ i < 512 ^ N := by
  induction N with
  | zero => simp
  | succ m ihm =>
    rw [Finset.sum_range_succ, pow_succ]
    have h1 : f m * 512 ^ m ≤ 511 * 512 ^ m := Nat.mul_le_mul_right _ (by have := hf m; omega)
    calc (∑ i ∈ Finset.range m, f i * 512 ^ i) + f m * 512 ^ m
        < 512 ^ m + 511 * 512 ^ m := by linarith
      _ = 512 ^ m * 512 := by ring

private lemma lor_eq_add_disj {x y : ℕ} (h : ∀ j, (x.testBit j && y.testBit j) = false) :
    Nat.lor x y = x + y := by
  have hand : x &&& y = 0 := by
    apply Nat.eq_of_testBit_eq
    intro j
    rw [Nat.testBit_and, Nat.zero_testBit]
    exact h j
  change x ||| y = x + y
  suffices ∀ m a b : ℕ, a + b = m → (a &&& b) = 0 → (a ||| b) = a + b from
    this (x + y) x y rfl hand
  intro m
  induction m using Nat.strong_induction_on with
  | h m ih =>
    intro a b hab hzero
    by_cases ha0 : a = 0
    · subst ha0; simp
    · have hlo : (a % 2) &&& (b % 2) = 0 := by
        have := congrArg (fun t => t.testBit 0) hzero
        rw [Nat.testBit_and, Nat.zero_testBit] at this
        rcases Nat.mod_two_eq_zero_or_one a with ha | ha <;>
        rcases Nat.mod_two_eq_zero_or_one b with hb | hb <;> simp_all
      have hhi : (a / 2) &&& (b / 2) = 0 := by
        apply Nat.eq_of_testBit_eq; intro j
        have := congrArg (fun t => t.testBit (j + 1)) hzero
        rw [Nat.testBit_and, Nat.zero_testBit] at this
        rw [Nat.testBit_and, Nat.zero_testBit]
        simpa [Nat.testBit_div_two] using this
      have hrec := ih (a / 2 + b / 2) (by omega) (a / 2) (b / 2) rfl hhi
      apply Nat.eq_of_testBit_eq; intro j
      cases j with
      | zero =>
        rw [Nat.testBit_or, Nat.testBit_zero, Nat.testBit_zero, Nat.testBit_zero]
        rcases Nat.mod_two_eq_zero_or_one a with ha | ha <;>
        rcases Nat.mod_two_eq_zero_or_one b with hb | hb <;> simp_all <;> omega
      | succ j =>
        rw [Nat.testBit_or, Nat.testBit_succ, Nat.testBit_succ, Nat.testBit_succ,
            show (a + b) / 2 = a / 2 + b / 2 by
              rcases Nat.mod_two_eq_zero_or_one a with ha | ha <;>
              rcases Nat.mod_two_eq_zero_or_one b with hb | hb <;> simp_all <;> omega,
            ← hrec, Nat.testBit_or]

private lemma repMask9_eq_sum (k : ℕ) :
    repMask9 k = ∑ i ∈ Finset.range (2 ^ k), 512 ^ i := by
  induction k with
  | zero => simp [repMask9]
  | succ k ih =>
    rw [repMask9, ih, show 2 ^ (k + 1) = 2 ^ k + 2 ^ k by ring, Finset.sum_range_add]
    have hshift : Nat.mul 9 (Nat.shiftLeft 1 k) = 9 * 2 ^ k := by rw [sl_eq, one_mul]; rfl
    have hlt : ∑ i ∈ Finset.range (2 ^ k), 512 ^ i < 2 ^ (9 * 2 ^ k) := by
      rw [← pow512_eq]
      simpa using sum_base512_lt (N := 2 ^ k) (fun _ => 1) (fun _ => by omega)
    rw [hshift, lor_eq_add_disj (by
      intro j
      rw [tb_sl]
      by_cases hj : 9 * 2 ^ k ≤ j
      · have h0 := Nat.testBit_lt_two_pow (lt_of_lt_of_le hlt (Nat.pow_le_pow_right (by omega) hj))
        rw [h0, Bool.false_and]
      · simp [hj])]
    congr 1
    rw [sl_eq, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro i _
    rw [← pow512_eq, ← pow_add, add_comm]

private lemma testBit_sum_base512 {N : ℕ} (f : ℕ → ℕ) (hf : ∀ i, f i < 512) (j : ℕ) :
    (∑ i ∈ Finset.range N, f i * 512 ^ i).testBit j =
      if j / 9 < N then (f (j / 9)).testBit (j % 9) else false := by
  induction N generalizing j with
  | zero => simp
  | succ N ih =>
    rw [Finset.sum_range_succ]
    have hlt : ∑ i ∈ Finset.range N, f i * 512 ^ i < 2 ^ (9 * N) := by
      rw [← pow512_eq]; exact sum_base512_lt f hf
    have hadd : (∑ i ∈ Finset.range N, f i * 512 ^ i) + f N * 512 ^ N =
        Nat.lor (∑ i ∈ Finset.range N, f i * 512 ^ i) (Nat.shiftLeft (f N) (9 * N)) := by
      rw [pow512_eq, ← sl_eq]
      symm
      apply lor_eq_add_disj
      intro k
      rw [tb_sl]
      by_cases hk : 9 * N ≤ k
      · rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le hlt (Nat.pow_le_pow_right (by omega) hk)),
            Bool.false_and]
      · simp [hk]
    rw [hadd, tb_lor, tb_sl]
    by_cases hdiv : j / 9 < N
    · rw [ih j, if_pos hdiv, if_pos (by omega)]
      simp [show ¬ 9 * N ≤ j by omega]
    · by_cases heq : j / 9 = N
      · rw [ih j, if_neg hdiv, if_pos (by omega)]
        simp [show 9 * N ≤ j by omega, show j - 9 * N = j % 9 by omega, heq]
      · have hge9 : 9 * N ≤ j := by omega
        have hbig : 9 ≤ j - 9 * N := by omega
        have h0 : (f N).testBit (j - 9 * N) = false := Nat.testBit_lt_two_pow
          (lt_of_lt_of_le (hf N) (by
            calc (512 : ℕ) = 2 ^ 9 := by norm_num
              _ ≤ 2 ^ (j - 9 * N) := Nat.pow_le_pow_right (by omega) hbig))
        rw [ih j, if_neg hdiv, if_neg (by omega), h0]
        simp

private lemma maskLSB9_testBit (j : ℕ) :
    maskLSB9.testBit j = decide (j / 9 < 1024 ∧ j % 9 = 0) := by
  unfold maskLSB9
  rw [repMask9_eq_sum]
  have h := testBit_sum_base512 (N := 2 ^ 10) (fun _ => 1) (fun _ => by omega) j
  simp only [one_mul] at h
  rw [h]
  by_cases hd : j / 9 < 1024
  · rw [if_pos (show j / 9 < 2 ^ 10 by rw [show (2 ^ 10 : ℕ) = 1024 by norm_num]; exact hd)]
    by_cases hm : j % 9 = 0
    · simp [hd, hm]
    · simp [hd, hm, testBit_one_of_ne_zero hm]
  · rw [if_neg (show ¬ j / 9 < 2 ^ 10 by rw [show (2 ^ 10 : ℕ) = 1024 by norm_num]; exact hd)]
    simp [hd]

private noncomputable def liftPoly (x : ℕ) : Polynomial ℕ :=
  ∑ i ∈ Finset.range 512, if x.testBit i then X ^ i else 0

private lemma liftPoly_eval_512 (x : ℕ) : (liftPoly x).eval 512 = kronPow 9 x := by
  rw [kronPow_eq_sum, show (2 ^ 9 : ℕ) = 512 by norm_num]
  unfold liftPoly
  rw [Polynomial.eval_finsetSum]
  apply Finset.sum_congr rfl
  intro i _
  by_cases hb : x.testBit i <;> simp [hb]

private lemma liftPoly_map_zmod2 {x : ℕ} (hx : x < two512) :
    (liftPoly x).map (Nat.castRingHom (ZMod 2)) = ofMask x := by
  rw [two512_eq] at hx
  rw [ofMask_eq_sum_of_lt hx]
  unfold liftPoly
  rw [Polynomial.map_sum]
  apply Finset.sum_congr rfl
  intro i _
  by_cases hb : x.testBit i <;> simp [hb]

private lemma liftPoly_coeff (x i : ℕ) :
    (liftPoly x).coeff i = if i < 512 ∧ x.testBit i then 1 else 0 := by
  unfold liftPoly
  rw [Polynomial.finsetSum_coeff]
  by_cases hi : i < 512
  · rw [Finset.sum_eq_single i]
    · by_cases hb : x.testBit i <;> simp [hi, hb]
    · intro j _ hji
      by_cases hb : x.testBit j <;> simp [hb, Polynomial.coeff_X_pow, Ne.symm hji]
    · intro h; exact absurd (Finset.mem_range.mpr hi) h
  · rw [if_neg (by simp [hi])]
    apply Finset.sum_eq_zero
    intro j hj
    have hji : i ≠ j := by have := Finset.mem_range.mp hj; omega
    by_cases hb : x.testBit j <;> simp [hb, Polynomial.coeff_X_pow, hji]

private lemma poly_mul_coeff_le_sum {P Q : Polynomial ℕ} (hP : ∀ j, P.coeff j ≤ 1) (i : ℕ) :
    (P * Q).coeff i ≤ Q.sum (fun _ c => c) := by
  rw [Polynomial.coeff_mul, Polynomial.sum_def]
  have h1 : ∑ p ∈ Finset.HasAntidiagonal.antidiagonal i, P.coeff p.1 * Q.coeff p.2 ≤
      ∑ p ∈ Finset.HasAntidiagonal.antidiagonal i, Q.coeff p.2 := by
    apply Finset.sum_le_sum
    intro p _
    exact Nat.mul_le_mul_right _ (hP p.1) |>.trans_eq (one_mul _)
  have h2 : ∑ p ∈ Finset.HasAntidiagonal.antidiagonal i, Q.coeff p.2 =
      ∑ p ∈ (Finset.HasAntidiagonal.antidiagonal i).filter (fun p => p.2 ∈ Q.support), Q.coeff p.2 := by
    symm
    apply Finset.sum_subset (Finset.filter_subset _ _)
    intro p hp hnot
    have hnb : p.2 ∉ Q.support := fun hm => hnot (Finset.mem_filter.mpr ⟨hp, hm⟩)
    exact Polynomial.notMem_support_iff.mp hnb
  have h3 : ∑ p ∈ (Finset.HasAntidiagonal.antidiagonal i).filter (fun p => p.2 ∈ Q.support), Q.coeff p.2 =
      ∑ k ∈ ((Finset.HasAntidiagonal.antidiagonal i).filter (fun p => p.2 ∈ Q.support)).image Prod.snd, Q.coeff k := by
    symm
    apply Finset.sum_image
    intro p1 hp1 p2 hp2 hEq
    have e1 : p1.1 + p1.2 = i := Finset.HasAntidiagonal.mem_antidiagonal.mp (Finset.mem_filter.mp hp1).1
    have e2 : p2.1 + p2.2 = i := Finset.HasAntidiagonal.mem_antidiagonal.mp (Finset.mem_filter.mp hp2).1
    exact Prod.ext (by omega) hEq
  have h4 : ∑ k ∈ ((Finset.HasAntidiagonal.antidiagonal i).filter (fun p => p.2 ∈ Q.support)).image Prod.snd, Q.coeff k ≤
      ∑ k ∈ Q.support, Q.coeff k := by
    apply Finset.sum_le_sum_of_subset
    intro k hk
    rcases Finset.mem_image.mp hk with ⟨p, hp, rfl⟩
    exact (Finset.mem_filter.mp hp).2
  exact le_trans h1 (by rw [h2, h3]; exact h4)

private lemma poly_sum_le_card {Q : Polynomial ℕ} (hQ : ∀ j, Q.coeff j ≤ 1)
    (S : Finset ℕ) (hS : ∀ j, j ∉ S → Q.coeff j = 0) :
    Q.sum (fun _ c => c) ≤ S.card := by
  rw [Polynomial.sum_def]
  have h1 : ∑ j ∈ Q.support, Q.coeff j ≤ ∑ _j ∈ Q.support, 1 :=
    Finset.sum_le_sum (fun j _ => hQ j)
  have h2 : ∑ _j ∈ Q.support, (1 : ℕ) = Q.support.card := by simp
  have h3 : Q.support.card ≤ S.card := by
    apply Finset.card_le_card
    intro j hj
    by_contra hnot
    exact Polynomial.mem_support_iff.mp hj (hS j hnot)
  exact le_trans h1 (by rw [h2]; exact h3)

private lemma liftPoly_coeff_le_one (x i : ℕ) : (liftPoly x).coeff i ≤ 1 := by
  rw [liftPoly_coeff]; split_ifs <;> simp

private lemma liftPoly_mul_coeff_le {a b i : ℕ} :
    (liftPoly a * liftPoly b).coeff i ≤ (liftPoly b).sum (fun _ c => c) :=
  poly_mul_coeff_le_sum (liftPoly_coeff_le_one a) i

private lemma liftPoly_sum_le_of_lt {b k : ℕ} (hb : b < 2 ^ k) (_hk : k ≤ 512) :
    (liftPoly b).sum (fun _ c => c) ≤ k := by
  rw [← Finset.card_range k]
  refine poly_sum_le_card (liftPoly_coeff_le_one b) (Finset.range k) fun j hj => ?_
  have hge : k ≤ j := by
    by_contra hlt; exact hj (Finset.mem_range.mpr (by omega))
  have hbf : b.testBit j = false := Nat.testBit_lt_two_pow
    (lt_of_lt_of_le hb (Nat.pow_le_pow_right (Nat.succ_pos 1) hge))
  rw [liftPoly_coeff, hbf]; simp

private lemma liftPoly_penta_sum_le {n a b c : ℕ} :
    (liftPoly (mkP n a b c)).sum (fun _ d => d) ≤ 5 := by
  have hcard : ({n, a, b, c, 0} : Finset ℕ).card ≤ 5 := by
    have h1 := Finset.card_insert_le n ({a, b, c, 0} : Finset ℕ)
    have h2 := Finset.card_insert_le a ({b, c, 0} : Finset ℕ)
    have h3 := Finset.card_insert_le b ({c, 0} : Finset ℕ)
    have h4 := Finset.card_insert_le c ({0} : Finset ℕ)
    have h5 : ({0} : Finset ℕ).card = 1 := Finset.card_singleton 0
    omega
  refine le_trans (poly_sum_le_card (liftPoly_coeff_le_one (mkP n a b c)) {n, a, b, c, 0} ?_) hcard
  intro j hj
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hj
  have hf : (mkP n a b c).testBit j = false := by
    unfold mkP
    simp only [tb_lor, sl_eq, one_mul, Nat.testBit_two_pow, testBit_one_of_ne_zero hj.2.2.2.2]
    simp [Ne.symm hj.1, Ne.symm hj.2.1, Ne.symm hj.2.2.1, Ne.symm hj.2.2.2.1]
  rw [liftPoly_coeff, hf]; simp

private lemma isCoprime_of_checkBez {n a b c u v r : ℕ}
    (hc0 : 0 < c) (hcb : c < b) (hba : b < a) (han : a < n) (hn : n ≤ 307)
    (hr : r < 2 ^ n)
    (hchk : checkBez u (mkP n a b c) v r = true) :
    IsCoprime (penta n a b c) (ofMask r) := by
  set pm := mkP n a b c
  set P : Polynomial ℕ := liftPoly u * liftPoly pm + liftPoly v * liftPoly r
  have hP_eval : P.eval 512 = Nat.add (Nat.mul (kronPow 9 u) (kronPow 9 pm))
      (Nat.mul (kronPow 9 v) (kronPow 9 r)) := by
    simp [P, Polynomial.eval_add, Polynomial.eval_mul, liftPoly_eval_512]
  have hP_coeff : ∀ i, P.coeff i < 512 := by
    intro i
    rw [Polynomial.coeff_add]
    have h1 := liftPoly_mul_coeff_le (a := u) (b := pm) (i := i)
    have h2 := liftPoly_penta_sum_le (n := n) (a := a) (b := b) (c := c)
    have h3 := liftPoly_mul_coeff_le (a := v) (b := r) (i := i)
    have h4 := liftPoly_sum_le_of_lt hr (by omega)
    calc (liftPoly u * liftPoly pm).coeff i + (liftPoly v * liftPoly r).coeff i
        ≤ 5 + n := Nat.add_le_add (le_trans h1 h2) (le_trans h3 h4)
      _ < 512 := by omega
  have hP_deg : ∀ i, 1024 ≤ i → P.coeff i = 0 := by
    intro i hi
    rw [Polynomial.coeff_add]
    have hmul : ∀ x y, (liftPoly x * liftPoly y).coeff i = 0 := by
      intro x y
      rw [Polynomial.coeff_mul]
      apply Finset.sum_eq_zero
      intro p hp
      have hsum : p.1 + p.2 = i := Finset.HasAntidiagonal.mem_antidiagonal.mp hp
      by_cases h1 : p.1 < 512
      · rw [liftPoly_coeff y p.2, if_neg (by intro hc; omega), mul_zero]
      · rw [liftPoly_coeff x p.1, if_neg (by intro hc; omega), zero_mul]
    rw [hmul, hmul, add_zero]
  have hP_sum : P.eval 512 = ∑ i ∈ Finset.range 1024, P.coeff i * 512 ^ i := by
    apply Polynomial.eval_eq_sum_range'
    by_contra hge; push Not at hge
    have hne : P ≠ 0 := by intro hz; simp [hz] at hge
    exact Polynomial.leadingCoeff_ne_zero.mpr hne (hP_deg P.natDegree hge)
  have hland : Nat.land (∑ i ∈ Finset.range 1024, P.coeff i * 512 ^ i) maskLSB9 = 1 := by
    rw [← hP_sum, hP_eval]
    exact Nat.eq_of_beq_eq_true hchk
  have hP_mod2 : ∀ i, (P.coeff i : ZMod 2) = if i = 0 then 1 else 0 := by
    intro i
    by_cases hi : i < 1024
    · have hb := congrArg (fun t => t.testBit (9 * i)) hland
      rw [tb_land, testBit_sum_base512 (fun k => P.coeff k) hP_coeff, maskLSB9_testBit] at hb
      rw [show 9 * i / 9 = i by omega, show 9 * i % 9 = 0 by omega, if_pos hi] at hb
      simp only [hi, true_and, decide_true, Bool.and_true, Nat.testBit_zero] at hb
      by_cases h0 : i = 0
      · subst h0
        simp only [if_true]
        have : (1 : ℕ).testBit 0 = true := by decide
        rw [this] at hb
        have hodd : P.coeff 0 % 2 = 1 := by
          rcases Nat.mod_two_eq_zero_or_one (P.coeff 0) with h | h
          · simp [h] at hb
          · exact h
        rw [show (P.coeff 0 : ZMod 2) = ((P.coeff 0 % 2 : ℕ) : ZMod 2) by rw [ZMod.natCast_mod], hodd]
        simp
      · simp only [if_neg h0]
        rw [testBit_one_of_ne_zero (by omega)] at hb
        have heven : P.coeff i % 2 = 0 := by
          rcases Nat.mod_two_eq_zero_or_one (P.coeff i) with h | h
          · exact h
          · simp [h] at hb
        rw [show (P.coeff i : ZMod 2) = ((P.coeff i % 2 : ℕ) : ZMod 2) by rw [ZMod.natCast_mod], heven]
        simp
    · simp [show i ≠ 0 by omega, hP_deg i (by omega)]
  have hmap_one : P.map (Nat.castRingHom (ZMod 2)) = 1 := by
    ext i; rw [Polynomial.coeff_map, Polynomial.coeff_one]; exact hP_mod2 i
  have hpm_lt : pm < two512 := by
    have hlt_pow : ∀ k, k < 512 → Nat.shiftLeft 1 k < two512 := by
      intro k hk; rw [sl_eq, one_mul]; exact pow_lt_two512 hk
    have h1_lt : (1 : ℕ) < two512 := by
      have : (1 : ℕ) = 2 ^ 0 := rfl
      rw [this]; exact pow_lt_two512 (Nat.succ_pos 511)
    have hlor2 : ∀ x y : ℕ, x < two512 → y < two512 → Nat.lor x y < two512 := by
      intro x y hx hy; rw [two512_eq] at hx hy ⊢; exact lor_lt_pow hx hy
    exact hlor2 _ _ (hlt_pow n (show n < 512 by omega))
      (hlor2 _ _ (hlt_pow a (show a < 512 by omega))
        (hlor2 _ _ (hlt_pow b (show b < 512 by omega))
          (hlor2 _ _ (hlt_pow c (show c < 512 by omega)) h1_lt)))
  have hmod_lt : ∀ x, x % two512 < two512 := fun x =>
    Nat.mod_lt x (Nat.mul_pos (Nat.pow_pos (Nat.succ_pos 1)) (Nat.pow_pos (Nat.succ_pos 1)))
  have hr_lt : r < two512 :=
    lt_of_lt_of_le hr (le_of_lt (pow_lt_two512 (show n < 512 by omega)))
  refine ⟨ofMask (u % two512), ofMask (v % two512), ?_⟩
  have heq_mod : ∀ x, liftPoly x = liftPoly (x % two512) := by
    intro x
    unfold liftPoly
    apply Finset.sum_congr rfl
    intro i hi
    have hbit : (x % two512).testBit i = x.testBit i := by
      rw [two512_eq, Nat.testBit_mod_two_pow]; simp [Finset.mem_range.mp hi]
    rw [hbit]
  rw [← ofMask_penta hc0 hcb hba han,
      ← liftPoly_map_zmod2 hpm_lt,
      ← liftPoly_map_zmod2 (hmod_lt u),
      ← liftPoly_map_zmod2 (hmod_lt v),
      ← liftPoly_map_zmod2 hr_lt,
      ← heq_mod u, ← heq_mod v,
      ← Polynomial.map_mul, ← Polynomial.map_mul, ← Polynomial.map_add]
  exact hmap_one

-- ===== Rabin irreducibility criterion over ZMod 2 =====

private lemma isCoprime_of_dvd_sub {R : Type*} [CommRing R] {p a b : R}
    (hc : IsCoprime p a) (hd : p ∣ b - a) : IsCoprime p b := by
  rcases hc with ⟨u, v, huv⟩
  rcases hd with ⟨k, hk⟩
  refine ⟨u - v * k, v, ?_⟩
  have hb : b = a + p * k := by linear_combination hk
  rw [hb]; linear_combination huv

private lemma irreducible_of_rabin {p : (ZMod 2)[X]} {n : ℕ} (hn : 0 < n) (hd : p.natDegree = n)
    (hfrob : p ∣ X ^ (2 ^ n) - X)
    (hcop : ∀ q : ℕ, q.Prime → q ∣ n → IsCoprime p (X ^ (2 ^ (n / q)) - X)) :
    Irreducible p := by
  have hcard : Nat.card (ZMod 2) = 2 := by simp
  have hp0 : p ≠ 0 := by intro h; simp [h] at hd; omega
  have hnu : ¬ IsUnit p := by
    intro hu; have := Polynomial.natDegree_eq_zero_of_isUnit hu; omega
  refine ⟨hnu, ?_⟩
  intro g h hpgh
  by_contra hnot
  push Not at hnot
  rcases hnot with ⟨hng, hnh⟩
  have hg0 : g ≠ 0 := by intro hg; simp [hg] at hpgh; exact hp0 hpgh
  have hh0 : h ≠ 0 := by intro hh; simp [hh] at hpgh; exact hp0 hpgh
  have hgpos : 0 < g.natDegree := by
    by_contra h0; push Not at h0
    rw [Polynomial.eq_C_of_natDegree_eq_zero (show g.natDegree = 0 by omega)] at hng hg0
    exact hng (Polynomial.isUnit_C.mpr (isUnit_iff_ne_zero.mpr (by simpa using hg0)))
  have hhpos : 0 < h.natDegree := by
    by_contra h0; push Not at h0
    rw [Polynomial.eq_C_of_natDegree_eq_zero (show h.natDegree = 0 by omega)] at hnh hh0
    exact hnh (Polynomial.isUnit_C.mpr (isUnit_iff_ne_zero.mpr (by simpa using hh0)))
  have hglt : g.natDegree < n := by
    have := Polynomial.natDegree_mul hg0 hh0
    rw [← hpgh, hd] at this; omega
  obtain ⟨f, hfi, hfg⟩ := WfDvdMonoid.exists_irreducible_factor hng hg0
  have hfp : f ∣ p := dvd_trans hfg ⟨h, hpgh⟩
  have hfrob' : f ∣ X ^ (Nat.card (ZMod 2)) ^ n - X := by
    simpa only [hcard] using dvd_trans hfp hfrob
  have hfdvd : f.natDegree ∣ n := hfi.natDegree_dvd_of_dvd_X_pow_card_pow_sub_X hfrob'
  have hflt : f.natDegree < n := lt_of_le_of_lt (Polynomial.natDegree_le_of_dvd hfg hg0) hglt
  have hfpos : 0 < f.natDegree := hfi.natDegree_pos
  have hqne1 : n / f.natDegree ≠ 1 := by
    intro h1; have := Nat.mul_div_cancel' hfdvd; rw [h1, mul_one] at this; omega
  obtain ⟨q, hqp, hqd⟩ := Nat.exists_prime_and_dvd hqne1
  have hqn : q ∣ n := dvd_trans hqd (Nat.div_dvd_of_dvd hfdvd)
  have hfdvd_nq : f.natDegree ∣ n / q := by
    rcases hqd with ⟨m, hm⟩
    refine ⟨m, ?_⟩
    have hmul : n = f.natDegree * (q * m) := by rw [← hm, Nat.mul_div_cancel' hfdvd]
    apply Nat.div_eq_of_eq_mul_left hqp.pos; linarith
  have hf_sub : f ∣ X ^ (2 ^ (n / q)) - X := by
    have hsub := (hfi.natDegree_dvd_iff_dvd_X_pow_card_pow_sub_X (n := n / q)).mp hfdvd_nq
    simpa only [hcard] using hsub
  exact hfi.not_isUnit ((hcop q hqp hqn).isUnit_of_dvd' hfp hf_sub)

-- ===== Prime factorization & witness helpers =====

private lemma pm1 {p1 e1 q : ℕ} (hp1 : p1.Prime) (hq : q.Prime) (hd : q ∣ p1 ^ e1) : q = p1 :=
  (Nat.prime_dvd_prime_iff_eq hq hp1).mp (hq.dvd_of_dvd_pow hd)

private lemma pm2 {p1 e1 p2 e2 q : ℕ} (hp1 : p1.Prime) (hp2 : p2.Prime)
    (hq : q.Prime) (hd : q ∣ p1 ^ e1 * p2 ^ e2) : q = p1 ∨ q = p2 := by
  rcases hq.dvd_mul.mp hd with h1 | h2
  · exact Or.inl (pm1 hp1 hq h1)
  · exact Or.inr (pm1 hp2 hq h2)

private lemma pm3 {p1 e1 p2 e2 p3 e3 q : ℕ} (hp1 : p1.Prime) (hp2 : p2.Prime) (hp3 : p3.Prime)
    (hq : q.Prime) (hd : q ∣ p1 ^ e1 * p2 ^ e2 * p3 ^ e3) : q = p1 ∨ q = p2 ∨ q = p3 := by
  rcases hq.dvd_mul.mp hd with h12 | h3
  · rcases pm2 hp1 hp2 hq h12 with h1 | h2
    · exact Or.inl h1
    · exact Or.inr (Or.inl h2)
  · exact Or.inr (Or.inr (pm1 hp3 hq h3))

private lemma cfb {n a b c t ft u v : ℕ}
    (hc0 : 0 < c) (hcb : c < b) (hba : b < a) (han : a < n) (hn : n ≤ 307) (h2a : 2 * a - 1 ≤ n)
    (hf : sqK (mkM n) a b c n t 2 = ft)
    (hbez : checkBez u (mkP n a b c) v (Nat.xor ft 2) = true) :
    IsCoprime (penta n a b c) (X ^ (2 ^ t) - X) := by
  have h2lt : 2 < 2 ^ n := lt_of_lt_of_le (by omega : 2 < 2 ^ 2) (Nat.pow_le_pow_right (by omega) (by omega))
  have hft_lt : ft < 2 ^ n := hf ▸ sqK_lt hc0 hcb hba han (by omega) h2a h2lt
  have hcop := isCoprime_of_checkBez hc0 hcb hba han hn (xor_lt_pow hft_lt h2lt) hbez
  apply isCoprime_of_dvd_sub hcop
  have hdvd := sqK_dvd hc0 hcb hba han (by omega) h2a h2lt (k := t)
  rw [hf, ofMask_two] at hdvd
  rw [ofMask_xor, ofMask_two]
  have heq : X ^ (2 ^ t) - X - (ofMask ft + X) = ofMask ft - X ^ (2 ^ t) := by
    rw [zmod2_sub_eq_add, zmod2_sub_eq_add, zmod2_sub_eq_add]
    ring_nf
    simp [two_zmod2_poly]
  rw [heq]; exact hdvd

private lemma ep {n a b c : ℕ}
    (hc0 : 0 < c) (hcb : c < b) (hba : b < a) (han : a < n) (hn : n ≤ 307) (h2a : 2 * a - 1 ≤ n)
    (hfrob : sqK (mkM n) a b c n n 2 = 2)
    (hcop : ∀ q : ℕ, q.Prime → q ∣ n → IsCoprime (penta n a b c) (X ^ (2 ^ (n / q)) - X)) :
    ∃ p : (ZMod 2)[X], p.natDegree = n ∧ p.support.card = 5 ∧ Irreducible p := by
  refine ⟨penta n a b c, penta_natDegree hc0 hcb hba han, penta_support_card hc0 hcb hba han, ?_⟩
  apply irreducible_of_rabin (by omega) (penta_natDegree hc0 hcb hba han) _ hcop
  have h2lt : 2 < 2 ^ n := lt_of_lt_of_le (by omega : 2 < 2 ^ 2) (Nat.pow_le_pow_right (by omega) (by omega))
  have hdvd := sqK_dvd hc0 hcb hba han (by omega) h2a h2lt (k := n)
  rw [hfrob, ofMask_two] at hdvd
  have hneg := dvd_neg.mpr hdvd
  rwa [neg_sub] at hneg

-- ===== Per-degree certificates =====


private lemma p_9 : ∃ p : (ZMod 2)[X], p.natDegree = 9 ∧ p.support.card = 5 ∧ Irreducible p := by
  have h0 : sqK (mkM 9) 4 2 1 9 0 2 = 2 := rfl
  have h1 := step h0 [(3,0x100)] (by rfl)
  have h2 := step h1 [(6,0x2)] (by rfl)
  refine ep (n:=9) (a:=4) (b:=2) (c:=1) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by simpa [sumK, lastY] using h2) fun q hq hd => ?_
  have hqe := pm1 (p1:=3) (e1:=2) (by norm_num) hq (by rw [show 3^2=9 by norm_num]; exact hd); subst hqe
  exact cfb (u:=0x6b) (v:=0xd0) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by simpa [sumK, lastY] using h1) (by rfl)

private lemma p_11 : ∃ p : (ZMod 2)[X], p.natDegree = 11 ∧ p.support.card = 5 ∧ Irreducible p := by
  have h0 : sqK (mkM 11) 4 2 1 11 0 2 = 2 := rfl
  have h1 := step h0 [(1,0x4)] (by rfl)
  have h2 := step h1 [(10,0x2)] (by rfl)
  refine ep (n:=11) (a:=4) (b:=2) (c:=1) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by simpa [sumK, lastY] using h2) fun q hq hd => ?_
  have hqe := pm1 (p1:=11) (e1:=1) (by norm_num) hq (by rw [show 11^1=11 by norm_num]; exact hd); subst hqe
  exact cfb (u:=0x1) (v:=0x3f9) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by simpa [sumK, lastY] using h1) (by rfl)

private lemma p_13 : ∃ p : (ZMod 2)[X], p.natDegree = 13 ∧ p.support.card = 5 ∧ Irreducible p := by
  have h0 : sqK (mkM 13) 4 3 1 13 0 2 = 2 := rfl
  have h1 := step h0 [(1,0x4)] (by rfl)
  have h2 := step h1 [(12,0x2)] (by rfl)
  refine ep (n:=13) (a:=4) (b:=3) (c:=1) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by simpa [sumK, lastY] using h2) fun q hq hd => ?_
  have hqe := pm1 (p1:=13) (e1:=1) (by norm_num) hq (by rw [show 13^1=13 by norm_num]; exact hd); subst hqe
  exact cfb (u:=0x1) (v:=0xffb) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by simpa [sumK, lastY] using h1) (by rfl)

private lemma p_15 : ∃ p : (ZMod 2)[X], p.natDegree = 15 ∧ p.support.card = 5 ∧ Irreducible p := by
  have h0 : sqK (mkM 15) 4 2 1 15 0 2 = 2 := rfl
  have h1 := step h0 [(3,0x100)] (by rfl)
  have h2 := step h1 [(2,0x454)] (by rfl)
  have h3 := step h2 [(10,0x2)] (by rfl)
  refine ep (n:=15) (a:=4) (b:=2) (c:=1) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by simpa [sumK, lastY] using h3) fun q hq hd => ?_
  rcases pm2 (p1:=3) (e1:=1) (p2:=5) (e2:=1) (by norm_num) (by norm_num) hq (by rw [show 3^1*5^1=15 by norm_num]; exact hd) with rfl|rfl
  · exact cfb (u:=0x3fb) (v:=0x7958) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by simpa [sumK, lastY] using h2) (by rfl)
  · exact cfb (u:=0x79) (v:=0x3cff) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by simpa [sumK, lastY] using h1) (by rfl)

private lemma p_17 : ∃ p : (ZMod 2)[X], p.natDegree = 17 ∧ p.support.card = 5 ∧ Irreducible p := by
  have h0 : sqK (mkM 17) 3 2 1 17 0 2 = 2 := rfl
  have h1 := step h0 [(1,0x4)] (by rfl)
  have h2 := step h1 [(14,0x15e04),(2,0x2)] (by rfl)
  refine ep (n:=17) (a:=3) (b:=2) (c:=1) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by simpa [sumK, lastY] using h2) fun q hq hd => ?_
  have hqe := pm1 (p1:=17) (e1:=1) (by norm_num) hq (by rw [show 17^1=17 by norm_num]; exact hd); subst hqe
  exact cfb (u:=0x1) (v:=0xfffd) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by simpa [sumK, lastY] using h1) (by rfl)

private lemma p_19 : ∃ p : (ZMod 2)[X], p.natDegree = 19 ∧ p.support.card = 5 ∧ Irreducible p := by
  have h0 : sqK (mkM 19) 5 2 1 19 0 2 = 2 := rfl
  have h1 := step h0 [(1,0x4)] (by rfl)
  have h2 := step h1 [(14,0x1f8d6),(4,0x2)] (by rfl)
  refine ep (n:=19) (a:=5) (b:=2) (c:=1) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by simpa [sumK, lastY] using h2) fun q hq hd => ?_
  have hqe := pm1 (p1:=19) (e1:=1) (by norm_num) hq (by rw [show 19^1=19 by norm_num]; exact hd); subst hqe
  exact cfb (u:=0x1) (v:=0x3fff1) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by simpa [sumK, lastY] using h1) (by rfl)

private lemma p_21 : ∃ p : (ZMod 2)[X], p.natDegree = 21 ∧ p.support.card = 5 ∧ Irreducible p := by
  have h0 : sqK (mkM 21) 5 2 1 21 0 2 = 2 := rfl
  have h1 := step h0 [(3,0x100)] (by rfl)
  have h2 := step h1 [(4,0x107c82)] (by rfl)
  have h3 := step h2 [(8,0x1c725f),(6,0x2)] (by rfl)
  refine ep (n:=21) (a:=5) (b:=2) (c:=1) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by simpa [sumK, lastY] using h3) fun q hq hd => ?_
  rcases pm2 (p1:=3) (e1:=1) (p2:=7) (e2:=1) (by norm_num) (by norm_num) hq (by rw [show 3^1*7^1=21 by norm_num]; exact hd) with rfl|rfl
  · exact cfb (u:=0x158fb) (v:=0x2bd23) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by simpa [sumK, lastY] using h2) (by rfl)
  · exact cfb (u:=0x75) (v:=0xebd75) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by simpa [sumK, lastY] using h1) (by rfl)

private lemma p_23 : ∃ p : (ZMod 2)[X], p.natDegree = 23 ∧ p.support.card = 5 ∧ Irreducible p := by
  have h0 : sqK (mkM 23) 5 3 1 23 0 2 = 2 := rfl
  have h1 := step h0 [(1,0x4)] (by rfl)
  have h2 := step h1 [(14,0x515c66),(8,0x2)] (by rfl)
  refine ep (n:=23) (a:=5) (b:=3) (c:=1) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by simpa [sumK, lastY] using h2) fun q hq hd => ?_
  have hqe := pm1 (p1:=23) (e1:=1) (by norm_num) hq (by rw [show 23^1=23 by norm_num]; exact hd); subst hqe
  exact cfb (u:=0x1) (v:=0x3ffff3) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by simpa [sumK, lastY] using h1) (by rfl)

private lemma p_25 : ∃ p : (ZMod 2)[X], p.natDegree = 25 ∧ p.support.card = 5 ∧ Irreducible p := by
  have h0 : sqK (mkM 25) 3 2 1 25 0 2 = 2 := rfl
  have h1 := step h0 [(5,0x780)] (by rfl)
  have h2 := step h1 [(10,0xf77ec),(10,0x2)] (by rfl)
  refine ep (n:=25) (a:=3) (b:=2) (c:=1) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by simpa [sumK, lastY] using h2) fun q hq hd => ?_
  have hqe := pm1 (p1:=5) (e1:=2) (by norm_num) hq (by rw [show 5^2=25 by norm_num]; exact hd); subst hqe
  exact cfb (u:=0x397) (v:=0x13d45ae) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by simpa [sumK, lastY] using h1) (by rfl)

private lemma p_27 : ∃ p : (ZMod 2)[X], p.natDegree = 27 ∧ p.support.card = 5 ∧ Irreducible p := by
  have h0 : sqK (mkM 27) 5 2 1 27 0 2 = 2 := rfl
  have h1 := step h0 [(9,0x430cb3c)] (by rfl)
  have h2 := step h1 [(6,0x514226c),(12,0x2)] (by rfl)
  refine ep (n:=27) (a:=5) (b:=2) (c:=1) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by simpa [sumK, lastY] using h2) fun q hq hd => ?_
  have hqe := pm1 (p1:=3) (e1:=3) (by norm_num) hq (by rw [show 3^3=27 by norm_num]; exact hd); subst hqe
  exact cfb (u:=0x1f0a421) (v:=0x3f14085) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by simpa [sumK, lastY] using h1) (by rfl)

private lemma p_29 : ∃ p : (ZMod 2)[X], p.natDegree = 29 ∧ p.support.card = 5 ∧ Irreducible p := by
  have h0 : sqK (mkM 29) 4 2 1 29 0 2 = 2 := rfl
  have h1 := step h0 [(1,0x4)] (by rfl)
  have h2 := step h1 [(14,0x2f6c84b),(14,0x2)] (by rfl)
  refine ep (n:=29) (a:=4) (b:=2) (c:=1) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by simpa [sumK, lastY] using h2) fun q hq hd => ?_
  have hqe := pm1 (p1:=29) (e1:=1) (by norm_num) hq (by rw [show 29^1=29 by norm_num]; exact hd); subst hqe
  exact cfb (u:=0x1) (v:=0xffffff9) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by simpa [sumK, lastY] using h1) (by rfl)

private lemma p_31 : ∃ p : (ZMod 2)[X], p.natDegree = 31 ∧ p.support.card = 5 ∧ Irreducible p := by
  have h0 : sqK (mkM 31) 3 2 1 31 0 2 = 2 := rfl
  have h1 := step h0 [(1,0x4)] (by rfl)
  have h2 := step h1 [(14,0x15e0814),(15,0x7fff0007)] (by rfl)
  have h3 := step h2 [(1,0x2)] (by rfl)
  refine ep (n:=31) (a:=3) (b:=2) (c:=1) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by simpa [sumK, lastY] using h3) fun q hq hd => ?_
  have hqe := pm1 (p1:=31) (e1:=1) (by norm_num) hq (by rw [show 31^1=31 by norm_num]; exact hd); subst hqe
  exact cfb (u:=0x1) (v:=0x3ffffffd) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by simpa [sumK, lastY] using h1) (by rfl)

private lemma p_33 : ∃ p : (ZMod 2)[X], p.natDegree = 33 ∧ p.support.card = 5 ∧ Irreducible p := by
  have h0 : sqK (mkM 33) 6 3 1 33 0 2 = 2 := rfl
  have h1 := step h0 [(3,0x100)] (by rfl)
  have h2 := step h1 [(8,0xfa4d3267)] (by rfl)
  have h3 := step h2 [(4,0x1b12c35ba),(15,0x419cc2ac)] (by rfl)
  have h4 := step h3 [(3,0x2)] (by rfl)
  refine ep (n:=33) (a:=6) (b:=3) (c:=1) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by simpa [sumK, lastY] using h4) fun q hq hd => ?_
  rcases pm2 (p1:=3) (e1:=1) (p2:=11) (e2:=1) (by norm_num) (by norm_num) hq (by rw [show 3^1*11^1=33 by norm_num]; exact hd) with rfl|rfl
  · exact cfb (u:=0x76c7d915) (v:=0x13908042e) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by simpa [sumK, lastY] using h2) (by rfl)
  · exact cfb (u:=0x13) (v:=0x264c9936) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by simpa [sumK, lastY] using h1) (by rfl)

private lemma p_35 : ∃ p : (ZMod 2)[X], p.natDegree = 35 ∧ p.support.card = 5 ∧ Irreducible p := by
  have h0 : sqK (mkM 35) 8 3 2 35 0 2 = 2 := rfl
  have h1 := step h0 [(5,0x100000000)] (by rfl)
  have h2 := step h1 [(2,0x14e900029)] (by rfl)
  have h3 := step h2 [(8,0x76f6e9d38),(15,0x7153da493)] (by rfl)
  have h4 := step h3 [(5,0x2)] (by rfl)
  refine ep (n:=35) (a:=8) (b:=3) (c:=2) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by simpa [sumK, lastY] using h4) fun q hq hd => ?_
  rcases pm2 (p1:=5) (e1:=1) (p2:=7) (e2:=1) (by norm_num) (by norm_num) hq (by rw [show 5^1*7^1=35 by norm_num]; exact hd) with rfl|rfl
  · exact cfb (u:=0x4ea4f5ff) (v:=0x2dad93e06) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by simpa [sumK, lastY] using h2) (by rfl)
  · exact cfb (u:=0xaf9427f9) (v:=0x57ca13f6a) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by simpa [sumK, lastY] using h1) (by rfl)

private lemma p_37 : ∃ p : (ZMod 2)[X], p.natDegree = 37 ∧ p.support.card = 5 ∧ Irreducible p := by
  have h0 : sqK (mkM 37) 6 4 1 37 0 2 = 2 := rfl
  have h1 := step h0 [(1,0x4)] (by rfl)
  have h2 := step h1 [(14,0x17e567ba4a),(15,0xd89c0ad93)] (by rfl)
  have h3 := step h2 [(7,0x2)] (by rfl)
  refine ep (n:=37) (a:=6) (b:=4) (c:=1) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by simpa [sumK, lastY] using h3) fun q hq hd => ?_
  have hqe := pm1 (p1:=37) (e1:=1) (by norm_num) hq (by rw [show 37^1=37 by norm_num]; exact hd); subst hqe
  exact cfb (u:=0x1) (v:=0xfffffffe7) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by simpa [sumK, lastY] using h1) (by rfl)

private lemma p_39 : ∃ p : (ZMod 2)[X], p.natDegree = 39 ∧ p.support.card = 5 ∧ Irreducible p := by
  have h0 : sqK (mkM 39) 5 3 2 39 0 2 = 2 := rfl
  have h1 := step h0 [(3,0x100)] (by rfl)
  have h2 := step h1 [(10,0xba07e4a0c)] (by rfl)
  have h3 := step h2 [(2,0x7125a7bcf3),(15,0x3f7df163c1)] (by rfl)
  have h4 := step h3 [(9,0x2)] (by rfl)
  refine ep (n:=39) (a:=5) (b:=3) (c:=2) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by simpa [sumK, lastY] using h4) fun q hq hd => ?_
  rcases pm2 (p1:=3) (e1:=1) (p2:=13) (e2:=1) (by norm_num) (by norm_num) hq (by rw [show 3^1*13^1=39 by norm_num]; exact hd) with rfl|rfl
  · exact cfb (u:=0x12098423f) (v:=0x14af23e9cf) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by simpa [sumK, lastY] using h2) (by rfl)
  · exact cfb (u:=0x19) (v:=0xc993264ca) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by simpa [sumK, lastY] using h1) (by rfl)

private lemma p_41 : ∃ p : (ZMod 2)[X], p.natDegree = 41 ∧ p.support.card = 5 ∧ Irreducible p := by
  have h0 : sqK (mkM 41) 3 2 1 41 0 2 = 2 := rfl
  have h1 := step h0 [(1,0x4)] (by rfl)
  have h2 := step h1 [(14,0x11abb62ae6e),(15,0xf3fce6649d)] (by rfl)
  have h3 := step h2 [(11,0x2)] (by rfl)
  refine ep (n:=41) (a:=3) (b:=2) (c:=1) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by simpa [sumK, lastY] using h3) fun q hq hd => ?_
  have hqe := pm1 (p1:=41) (e1:=1) (by norm_num) hq (by rw [show 41^1=41 by norm_num]; exact hd); subst hqe
  exact cfb (u:=0x1) (v:=0xfffffffffd) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by simpa [sumK, lastY] using h1) (by rfl)

private lemma p_43 : ∃ p : (ZMod 2)[X], p.natDegree = 43 ∧ p.support.card = 5 ∧ Irreducible p := by
  have h0 : sqK (mkM 43) 6 4 3 43 0 2 = 2 := rfl
  have h1 := step h0 [(1,0x4)] (by rfl)
  have h2 := step h1 [(14,0x48dc9d221ff),(15,0x449e907796c)] (by rfl)
  have h3 := step h2 [(13,0x2)] (by rfl)
  refine ep (n:=43) (a:=6) (b:=4) (c:=3) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by simpa [sumK, lastY] using h3) fun q hq hd => ?_
  have hqe := pm1 (p1:=43) (e1:=1) (by norm_num) hq (by rw [show 43^1=43 by norm_num]; exact hd); subst hqe
  exact cfb (u:=0x1) (v:=0x3ffffffffe4) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by simpa [sumK, lastY] using h1) (by rfl)

private lemma p_45 : ∃ p : (ZMod 2)[X], p.natDegree = 45 ∧ p.support.card = 5 ∧ Irreducible p := by
  have h0 : sqK (mkM 45) 4 3 1 45 0 2 = 2 := rfl
  have h1 := step h0 [(9,0xe3b557f1015)] (by rfl)
  have h2 := step h1 [(6,0x65b09a6892)] (by rfl)
  have h3 := step h2 [(15,0xc490c710cfc),(15,0x2)] (by rfl)
  refine ep (n:=45) (a:=4) (b:=3) (c:=1) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by simpa [sumK, lastY] using h3) fun q hq hd => ?_
  rcases pm2 (p1:=3) (e1:=2) (p2:=5) (e2:=1) (by norm_num) (by norm_num) hq (by rw [show 3^2*5^1=45 by norm_num]; exact hd) with rfl|rfl
  · exact cfb (u:=0x17fd6ce667) (v:=0xdf00d71608e) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by simpa [sumK, lastY] using h2) (by rfl)
  · exact cfb (u:=0x6b7074ca083) (v:=0x154154e55194) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by simpa [sumK, lastY] using h1) (by rfl)

private lemma p_47 : ∃ p : (ZMod 2)[X], p.natDegree = 47 ∧ p.support.card = 5 ∧ Irreducible p := by
  have h0 : sqK (mkM 47) 5 4 1 47 0 2 = 2 := rfl
  have h1 := step h0 [(1,0x4)] (by rfl)
  have h2 := step h1 [(14,0x79a5d32d724d),(15,0x11a2d6e6dd0c)] (by rfl)
  have h3 := step h2 [(15,0x2aaaaafff00d),(2,0x2)] (by rfl)
  refine ep (n:=47) (a:=5) (b:=4) (c:=1) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by simpa [sumK, lastY] using h3) fun q hq hd => ?_
  have hqe := pm1 (p1:=47) (e1:=1) (by norm_num) hq (by rw [show 47^1=47 by norm_num]; exact hd); subst hqe
  exact cfb (u:=0x1) (v:=0x3ffffffffff7) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by simpa [sumK, lastY] using h1) (by rfl)

private lemma p_49 : ∃ p : (ZMod 2)[X], p.natDegree = 49 ∧ p.support.card = 5 ∧ Irreducible p := by
  have h0 : sqK (mkM 49) 6 5 4 49 0 2 = 2 := rfl
  have h1 := step h0 [(7,0x54040000000)] (by rfl)
  have h2 := step h1 [(8,0x2130eea538f3),(15,0xefada69e964c)] (by rfl)
  have h3 := step h2 [(15,0x11b87f5558449),(4,0x2)] (by rfl)
  refine ep (n:=49) (a:=6) (b:=5) (c:=4) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by simpa [sumK, lastY] using h3) fun q hq hd => ?_
  have hqe := pm1 (p1:=7) (e1:=2) (by norm_num) hq (by rw [show 7^2=49 by norm_num]; exact hd); subst hqe
  exact cfb (u:=0x3cc7efa8da9) (v:=0x199c87850442c) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by simpa [sumK, lastY] using h1) (by rfl)

private lemma p_51 : ∃ p : (ZMod 2)[X], p.natDegree = 51 ∧ p.support.card = 5 ∧ Irreducible p := by
  have h0 : sqK (mkM 51) 6 3 1 51 0 2 = 2 := rfl
  have h1 := step h0 [(3,0x100)] (by rfl)
  have h2 := step h1 [(12,0x519b72f4146f8),(2,0x528c08dd195bf)] (by rfl)
  have h3 := step h2 [(13,0x6efd100b86dcf),(15,0x5f3f7ceb7a7bb)] (by rfl)
  have h4 := step h3 [(6,0x2)] (by rfl)
  refine ep (n:=51) (a:=6) (b:=3) (c:=1) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by simpa [sumK, lastY] using h4) fun q hq hd => ?_
  rcases pm2 (p1:=3) (e1:=1) (p2:=17) (e2:=1) (by norm_num) (by norm_num) hq (by rw [show 3^1*17^1=51 by norm_num]; exact hd) with rfl|rfl
  · exact cfb (u:=0x1584a6b522a94) (v:=0x22e4ee848fc21) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by simpa [sumK, lastY] using h2) (by rfl)
  · exact cfb (u:=0xd3) (v:=0x6952a54a95296) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by simpa [sumK, lastY] using h1) (by rfl)

private lemma p_53 : ∃ p : (ZMod 2)[X], p.natDegree = 53 ∧ p.support.card = 5 ∧ Irreducible p := by
  have h0 : sqK (mkM 53) 6 2 1 53 0 2 = 2 := rfl
  have h1 := step h0 [(1,0x4)] (by rfl)
  have h2 := step h1 [(14,0x53aa8126016c4),(15,0x191fceb623131)] (by rfl)
  have h3 := step h2 [(15,0x1a37bfef95bd8d),(8,0x2)] (by rfl)
  refine ep (n:=53) (a:=6) (b:=2) (c:=1) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by simpa [sumK, lastY] using h3) fun q hq hd => ?_
  have hqe := pm1 (p1:=53) (e1:=1) (by norm_num) hq (by rw [show 53^1=53 by norm_num]; exact hd); subst hqe
  exact cfb (u:=0x1) (v:=0xfffffffffffe1) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by simpa [sumK, lastY] using h1) (by rfl)

private lemma p_55 : ∃ p : (ZMod 2)[X], p.natDegree = 55 ∧ p.support.card = 5 ∧ Irreducible p := by
  have h0 : sqK (mkM 55) 6 2 1 55 0 2 = 2 := rfl
  have h1 := step h0 [(5,0x100000000)] (by rfl)
  have h2 := step h1 [(6,0x62ad2f1d23a6c6)] (by rfl)
  have h3 := step h2 [(4,0x7339ff01189b72),(15,0x1eb662af3d6a29)] (by rfl)
  have h4 := step h3 [(15,0x6dc2be3a31db57),(10,0x2)] (by rfl)
  refine ep (n:=55) (a:=6) (b:=2) (c:=1) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by simpa [sumK, lastY] using h4) fun q hq hd => ?_
  rcases pm2 (p1:=5) (e1:=1) (p2:=11) (e2:=1) (by norm_num) (by norm_num) hq (by rw [show 5^1*11^1=55 by norm_num]; exact hd) with rfl|rfl
  · exact cfb (u:=0x16eb6fdcaed9bb) (v:=0x37ef74a52ff838) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by simpa [sumK, lastY] using h2) (by rfl)
  · exact cfb (u:=0x233b9227) (v:=0x119dc913a33b9a) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by simpa [sumK, lastY] using h1) (by rfl)

private lemma p_57 : ∃ p : (ZMod 2)[X], p.natDegree = 57 ∧ p.support.card = 5 ∧ Irreducible p := by
  have h0 : sqK (mkM 57) 5 3 2 57 0 2 = 2 := rfl
  have h1 := step h0 [(3,0x100)] (by rfl)
  have h2 := step h1 [(12,0x1b176ccde7df285),(4,0x11d35b6314dfb6a)] (by rfl)
  have h3 := step h2 [(11,0x70b8736f68395a),(15,0x1c48100acfab9c5)] (by rfl)
  have h4 := step h3 [(12,0x2)] (by rfl)
  refine ep (n:=57) (a:=5) (b:=3) (c:=2) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by simpa [sumK, lastY] using h4) fun q hq hd => ?_
  rcases pm2 (p1:=3) (e1:=1) (p2:=19) (e2:=1) (by norm_num) (by norm_num) hq (by rw [show 3^1*19^1=57 by norm_num]; exact hd) with rfl|rfl
  · exact cfb (u:=0xfc8c9d08e64415) (v:=0x1eef120b38713d5) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by simpa [sumK, lastY] using h2) (by rfl)
  · exact cfb (u:=0xe5) (v:=0x1c993264c99327c) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by simpa [sumK, lastY] using h1) (by rfl)

private lemma p_59 : ∃ p : (ZMod 2)[X], p.natDegree = 59 ∧ p.support.card = 5 ∧ Irreducible p := by
  have h0 : sqK (mkM 59) 7 4 2 59 0 2 = 2 := rfl
  have h1 := step h0 [(1,0x4)] (by rfl)
  have h2 := step h1 [(14,0x3b385a02f0e51dc),(15,0xb2ab5d9b1dbfa5)] (by rfl)
  have h3 := step h2 [(15,0xdc675e30fdc53b),(14,0x2)] (by rfl)
  refine ep (n:=59) (a:=7) (b:=4) (c:=2) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by simpa [sumK, lastY] using h3) fun q hq hd => ?_
  have hqe := pm1 (p1:=59) (e1:=1) (by norm_num) hq (by rw [show 59^1=59 by norm_num]; exact hd); subst hqe
  exact cfb (u:=0x1) (v:=0x3ffffffffffffc6) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by simpa [sumK, lastY] using h1) (by rfl)

private lemma p_61 : ∃ p : (ZMod 2)[X], p.natDegree = 61 ∧ p.support.card = 5 ∧ Irreducible p := by
  have h0 : sqK (mkM 61) 5 2 1 61 0 2 = 2 := rfl
  have h1 := step h0 [(1,0x4)] (by rfl)
  have h2 := step h1 [(14,0x113c961139eb78d6),(15,0x42e65efe17a5cb4)] (by rfl)
  have h3 := step h2 [(15,0x14e11fe6d5fffbf6),(15,0x1fffffff8000001b)] (by rfl)
  have h4 := step h3 [(1,0x2)] (by rfl)
  refine ep (n:=61) (a:=5) (b:=2) (c:=1) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by simpa [sumK, lastY] using h4) fun q hq hd => ?_
  have hqe := pm1 (p1:=61) (e1:=1) (by norm_num) hq (by rw [show 61^1=61 by norm_num]; exact hd); subst hqe
  exact cfb (u:=0x1) (v:=0xffffffffffffff1) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by simpa [sumK, lastY] using h1) (by rfl)

private lemma p_63 : ∃ p : (ZMod 2)[X], p.natDegree = 63 ∧ p.support.card = 5 ∧ Irreducible p := by
  have h0 : sqK (mkM 63) 5 4 1 63 0 2 = 2 := rfl
  have h1 := step h0 [(9,0x1010000010100)] (by rfl)
  have h2 := step h1 [(6,0x6fd61eaebebeb9a),(6,0x753d595df06ce6f8)] (by rfl)
  have h3 := step h2 [(9,0x7468f82664ff82f0),(15,0x5940ac6405205dd7)] (by rfl)
  have h4 := step h3 [(15,0x199999aaffff0107),(3,0x2)] (by rfl)
  refine ep (n:=63) (a:=5) (b:=4) (c:=1) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by simpa [sumK, lastY] using h4) fun q hq hd => ?_
  rcases pm2 (p1:=3) (e1:=2) (p2:=7) (e2:=1) (by norm_num) (by norm_num) hq (by rw [show 3^2*7^1=63 by norm_num]; exact hd) with rfl|rfl
  · exact cfb (u:=0xabe0f1db1eb1145) (v:=0x1d183b6827768bbb) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by simpa [sumK, lastY] using h2) (by rfl)
  · exact cfb (u:=0xc31a3cbedc39) (v:=0x61ecf2ada2336efd) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by simpa [sumK, lastY] using h1) (by rfl)

private lemma p_65 : ∃ p : (ZMod 2)[X], p.natDegree = 65 ∧ p.support.card = 5 ∧ Irreducible p := by
  have h0 : sqK (mkM 65) 4 3 1 65 0 2 = 2 := rfl
  have h1 := step h0 [(5,0x100000000)] (by rfl)
  have h2 := step h1 [(8,0x1766ce6ce6ce39a77)] (by rfl)
  have h3 := step h2 [(2,0x13336fc4c1cba8855),(15,0x10d02f07aeb5aab00)] (by rfl)
  have h4 := step h3 [(15,0x1353afd2764342c81),(15,0x15f77d66d4b10f298)] (by rfl)
  have h5 := step h4 [(5,0x2)] (by rfl)
  refine ep (n:=65) (a:=4) (b:=3) (c:=1) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by simpa [sumK, lastY] using h5) fun q hq hd => ?_
  rcases pm2 (p1:=5) (e1:=1) (p2:=13) (e2:=1) (by norm_num) (by norm_num) hq (by rw [show 5^1*13^1=65 by norm_num]; exact hd) with rfl|rfl
  · exact cfb (u:=0xa343c20978c5aba3) (v:=0x13a1bea898bff217c) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by simpa [sumK, lastY] using h2) (by rfl)
  · exact cfb (u:=0x789af135) (v:=0xf135e26be26bc4d3) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by simpa [sumK, lastY] using h1) (by rfl)

private lemma p_67 : ∃ p : (ZMod 2)[X], p.natDegree = 67 ∧ p.support.card = 5 ∧ Irreducible p := by
  have h0 : sqK (mkM 67) 5 2 1 67 0 2 = 2 := rfl
  have h1 := step h0 [(1,0x4)] (by rfl)
  have h2 := step h1 [(14,0x1a0054fa38c0c28fa),(15,0x5671ec807a5dfcd02)] (by rfl)
  have h3 := step h2 [(15,0x3b2d1b1e8537d0ed3),(15,0x4282bfa50407b2c86)] (by rfl)
  have h4 := step h3 [(7,0x2)] (by rfl)
  refine ep (n:=67) (a:=5) (b:=2) (c:=1) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by simpa [sumK, lastY] using h4) fun q hq hd => ?_
  have hqe := pm1 (p1:=67) (e1:=1) (by norm_num) hq (by rw [show 67^1=67 by norm_num]; exact hd); subst hqe
  exact cfb (u:=0x1) (v:=0x3fffffffffffffff1) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by simpa [sumK, lastY] using h1) (by rfl)

private lemma p_69 : ∃ p : (ZMod 2)[X], p.natDegree = 69 ∧ p.support.card = 5 ∧ Irreducible p := by
  have h0 : sqK (mkM 69) 6 5 2 69 0 2 = 2 := rfl
  have h1 := step h0 [(3,0x100)] (by rfl)
  have h2 := step h1 [(12,0xf121611477e2e0ec7),(8,0x3e536c2a16cf30511)] (by rfl)
  have h3 := step h2 [(7,0x1faec61c76dc66fbaa),(15,0x1739a2279c2bffeb3a)] (by rfl)
  have h4 := step h3 [(15,0xbc34d1313131467ec),(9,0x2)] (by rfl)
  refine ep (n:=69) (a:=6) (b:=5) (c:=2) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by simpa [sumK, lastY] using h4) fun q hq hd => ?_
  rcases pm2 (p1:=3) (e1:=1) (p2:=23) (e2:=1) (by norm_num) (by norm_num) hq (by rw [show 3^1*23^1=69 by norm_num]; exact hd) with rfl|rfl
  · exact cfb (u:=0x17f0d3cec233d8f44) (v:=0x1cc339cc43c48655a3) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by simpa [sumK, lastY] using h2) (by rfl)
  · exact cfb (u:=0x67) (v:=0xcf9f3e7cf9f3e7ced) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by simpa [sumK, lastY] using h1) (by rfl)

private lemma p_71 : ∃ p : (ZMod 2)[X], p.natDegree = 71 ∧ p.support.card = 5 ∧ Irreducible p := by
  have h0 : sqK (mkM 71) 5 3 1 71 0 2 = 2 := rfl
  have h1 := step h0 [(1,0x4)] (by rfl)
  have h2 := step h1 [(14,0x28427da1deb4f9b80a),(15,0x3ddfde0ac18e44f9e2)] (by rfl)
  have h3 := step h2 [(15,0x7dc8589b212c42ede6),(15,0x1df322e90303b5001c)] (by rfl)
  have h4 := step h3 [(11,0x2)] (by rfl)
  refine ep (n:=71) (a:=5) (b:=3) (c:=1) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by simpa [sumK, lastY] using h4) fun q hq hd => ?_
  have hqe := pm1 (p1:=71) (e1:=1) (by norm_num) hq (by rw [show 71^1=71 by norm_num]; exact hd); subst hqe
  exact cfb (u:=0x1) (v:=0x3ffffffffffffffff3) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by simpa [sumK, lastY] using h1) (by rfl)

private lemma p_73 : ∃ p : (ZMod 2)[X], p.natDegree = 73 ∧ p.support.card = 5 ∧ Irreducible p := by
  have h0 : sqK (mkM 73) 4 3 2 73 0 2 = 2 := rfl
  have h1 := step h0 [(1,0x4)] (by rfl)
  have h2 := step h1 [(14,0x173242ba1e483d18515),(15,0x180742f41b4982dfbfd)] (by rfl)
  have h3 := step h2 [(15,0x596413f8c06230d098),(15,0xc3b4b2dcc448d6460)] (by rfl)
  have h4 := step h3 [(13,0x2)] (by rfl)
  refine ep (n:=73) (a:=4) (b:=3) (c:=2) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by simpa [sumK, lastY] using h4) fun q hq hd => ?_
  have hqe := pm1 (p1:=73) (e1:=1) (by norm_num) hq (by rw [show 73^1=73 by norm_num]; exact hd); subst hqe
  exact cfb (u:=0x1) (v:=0xfffffffffffffffffa) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by simpa [sumK, lastY] using h1) (by rfl)

private lemma p_75 : ∃ p : (ZMod 2)[X], p.natDegree = 75 ∧ p.support.card = 5 ∧ Irreducible p := by
  have h0 : sqK (mkM 75) 6 3 1 75 0 2 = 2 := rfl
  have h1 := step h0 [(15,0x7b619ef4b7969b71c1d)] (by rfl)
  have h2 := step h1 [(10,0x3cf85ae37fcf5ac38e0)] (by rfl)
  have h3 := step h2 [(5,0x383ecc73b3c8aa2cbae),(15,0xa027b01513311bf631)] (by rfl)
  have h4 := step h3 [(15,0x4316dec5acb23a3d411),(15,0x2)] (by rfl)
  refine ep (n:=75) (a:=6) (b:=3) (c:=1) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by simpa [sumK, lastY] using h4) fun q hq hd => ?_
  rcases pm2 (p1:=3) (e1:=1) (p2:=5) (e2:=2) (by norm_num) (by norm_num) hq (by rw [show 3^1*5^2=75 by norm_num]; exact hd) with rfl|rfl
  · exact cfb (u:=0x1dc6bc5ae35884d54f9) (v:=0x49287b9106198dc3731) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by simpa [sumK, lastY] using h2) (by rfl)
  · exact cfb (u:=0x1bdbe08531b4e061f6c) (v:=0x2f925e30ce3e5102d9f) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by simpa [sumK, lastY] using h1) (by rfl)

private lemma p_77 : ∃ p : (ZMod 2)[X], p.natDegree = 77 ∧ p.support.card = 5 ∧ Irreducible p := by
  have h0 : sqK (mkM 77) 6 5 2 77 0 2 = 2 := rfl
  have h1 := step h0 [(7,0x328000000000000)] (by rfl)
  have h2 := step h1 [(4,0x5045b912b111e8bee7a)] (by rfl)
  have h3 := step h2 [(4,0x1b9f65501271ee6dea38),(15,0x1d55925c8d8c541de959)] (by rfl)
  have h4 := step h3 [(15,0xb79e5628ec00e190bd3),(15,0x1f9e288458fc1d8f2f18)] (by rfl)
  have h5 := step h4 [(15,0x13f0cfd26f4de9319fb1),(2,0x2)] (by rfl)
  refine ep (n:=77) (a:=6) (b:=5) (c:=2) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by simpa [sumK, lastY] using h5) fun q hq hd => ?_
  rcases pm2 (p1:=7) (e1:=1) (p2:=11) (e2:=1) (by norm_num) (by norm_num) hq (by rw [show 7^1*11^1=77 by norm_num]; exact hd) with rfl|rfl
  · exact cfb (u:=0x252c6d1d4fea7b4a125) (v:=0x175521a760456c89777e) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by simpa [sumK, lastY] using h2) (by rfl)
  · exact cfb (u:=0x3b616645d14909) (v:=0x2e2df4948d34e778726) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by simpa [sumK, lastY] using h1) (by rfl)

private lemma p_79 : ∃ p : (ZMod 2)[X], p.natDegree = 79 ∧ p.support.card = 5 ∧ Irreducible p := by
  have h0 : sqK (mkM 79) 4 3 2 79 0 2 = 2 := rfl
  have h1 := step h0 [(1,0x4)] (by rfl)
  have h2 := step h1 [(14,0x40852611e5e92baf268),(15,0x6c8c95f43e7def3ba204)] (by rfl)
  have h3 := step h2 [(15,0x6a2c41e59c4ea109b0ca),(15,0x22fd99fc1514bb6bdfaf)] (by rfl)
  have h4 := step h3 [(15,0x29edb6db767a580c),(4,0x2)] (by rfl)
  refine ep (n:=79) (a:=4) (b:=3) (c:=2) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by simpa [sumK, lastY] using h4) fun q hq hd => ?_
  have hqe := pm1 (p1:=79) (e1:=1) (by norm_num) hq (by rw [show 79^1=79 by norm_num]; exact hd); subst hqe
  exact cfb (u:=0x1) (v:=0x3ffffffffffffffffffa) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by simpa [sumK, lastY] using h1) (by rfl)

private lemma p_81 : ∃ p : (ZMod 2)[X], p.natDegree = 81 ∧ p.support.card = 5 ∧ Irreducible p := by
  have h0 : sqK (mkM 81) 6 3 2 81 0 2 = 2 := rfl
  have h1 := step h0 [(15,0x2a0a1d412c2fb32c36d5),(12,0x17993b808ff5d146aeb25)] (by rfl)
  have h2 := step h1 [(3,0x1b65f67e94de5b4aec949),(15,0x46c4efdf91cbaa95470c)] (by rfl)
  have h3 := step h2 [(15,0x154b54e206808e82fa2d2),(15,0x1f089e05f7a9663a4cebd)] (by rfl)
  have h4 := step h3 [(6,0x2)] (by rfl)
  refine ep (n:=81) (a:=6) (b:=3) (c:=2) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by simpa [sumK, lastY] using h4) fun q hq hd => ?_
  have hqe := pm1 (p1:=3) (e1:=4) (by norm_num) hq (by rw [show 3^4=81 by norm_num]; exact hd); subst hqe
  exact cfb (u:=0x6e4542ad3f7ee5d30e9b) (v:=0xf7c241dbcd4f79b9c2e2) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by simpa [sumK, lastY] using h1) (by rfl)

private lemma p_83 : ∃ p : (ZMod 2)[X], p.natDegree = 83 ∧ p.support.card = 5 ∧ Irreducible p := by
  have h0 : sqK (mkM 83) 7 4 2 83 0 2 = 2 := rfl
  have h1 := step h0 [(1,0x4)] (by rfl)
  have h2 := step h1 [(14,0x1e13b0ce57e11fee51395),(15,0x6f85217c12b4e95e6a4f8)] (by rfl)
  have h3 := step h2 [(15,0x25670c1e6ffac07467a23),(15,0x5f0e35d097af5fb430f29)] (by rfl)
  have h4 := step h3 [(15,0xa7a89e813595c9ccfdc1),(8,0x2)] (by rfl)
  refine ep (n:=83) (a:=7) (b:=4) (c:=2) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by simpa [sumK, lastY] using h4) fun q hq hd => ?_
  have hqe := pm1 (p1:=83) (e1:=1) (by norm_num) hq (by rw [show 83^1=83 by norm_num]; exact hd); subst hqe
  exact cfb (u:=0x1) (v:=0x3ffffffffffffffffffc6) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by simpa [sumK, lastY] using h1) (by rfl)

private lemma p_85 : ∃ p : (ZMod 2)[X], p.natDegree = 85 ∧ p.support.card = 5 ∧ Irreducible p := by
  have h0 : sqK (mkM 85) 8 2 1 85 0 2 = 2 := rfl
  have h1 := step h0 [(5,0x100000000)] (by rfl)
  have h2 := step h1 [(10,0x1700cce0fcfb4dbb1483c2),(2,0xbf48adf8706aa64aac766)] (by rfl)
  have h3 := step h2 [(13,0x3612153a593b04b27ff37),(15,0x1dd12c6dc6e722b89f156b)] (by rfl)
  have h4 := step h3 [(15,0x1d7406f1e98776190bb930),(15,0x1e33cc5e0dbf0f929058c2)] (by rfl)
  have h5 := step h4 [(10,0x2)] (by rfl)
  refine ep (n:=85) (a:=8) (b:=2) (c:=1) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by simpa [sumK, lastY] using h5) fun q hq hd => ?_
  rcases pm2 (p1:=5) (e1:=1) (p2:=17) (e2:=1) (by norm_num) (by norm_num) hq (by rw [show 5^1*17^1=85 by norm_num]; exact hd) with rfl|rfl
  · exact cfb (u:=0x444729420aece15b40eb7) (v:=0x17b72e26d0a567bb5c7d19) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by simpa [sumK, lastY] using h2) (by rfl)
  · exact cfb (u:=0x4d6ccb1d) (v:=0x9ad9963b35b32c766b629) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by simpa [sumK, lastY] using h1) (by rfl)

private lemma p_87 : ∃ p : (ZMod 2)[X], p.natDegree = 87 ∧ p.support.card = 5 ∧ Irreducible p := by
  have h0 : sqK (mkM 87) 7 5 1 87 0 2 = 2 := rfl
  have h1 := step h0 [(3,0x100)] (by rfl)
  have h2 := step h1 [(12,0x49263eba4fffea33b0c990),(14,0x6e4a34c4b73937e4ce88ec)] (by rfl)
  have h3 := step h2 [(1,0x79e921c85a75a0758e7b28),(15,0x46f79c67d1d6ffb476677c)] (by rfl)
  have h4 := step h3 [(15,0x7e80d33fa14e78ed83601e),(15,0x37abb33e58196553e7a15a)] (by rfl)
  have h5 := step h4 [(12,0x2)] (by rfl)
  refine ep (n:=87) (a:=7) (b:=5) (c:=1) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by simpa [sumK, lastY] using h5) fun q hq hd => ?_
  rcases pm2 (p1:=3) (e1:=1) (p2:=29) (e2:=1) (by norm_num) (by norm_num) hq (by rw [show 3^1*29^1=87 by norm_num]; exact hd) with rfl|rfl
  · exact cfb (u:=0x28ce46eb4401c946f7fddf) (v:=0x6ed69dc0b813315f8bd300) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by simpa [sumK, lastY] using h2) (by rfl)
  · exact cfb (u:=0xfd) (v:=0x7e7cf9f3e7cf9f3e7cf993) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by simpa [sumK, lastY] using h1) (by rfl)

private lemma p_89 : ∃ p : (ZMod 2)[X], p.natDegree = 89 ∧ p.support.card = 5 ∧ Irreducible p := by
  have h0 : sqK (mkM 89) 6 5 3 89 0 2 = 2 := rfl
  have h1 := step h0 [(1,0x4)] (by rfl)
  have h2 := step h1 [(14,0x189e74c0e5d872acbb0032b),(15,0x1efc38821ef8ea8de2315ef)] (by rfl)
  have h3 := step h2 [(15,0x1bffcdb71f7c2c4141249df),(15,0x492a6f8c5672453ff599b7)] (by rfl)
  have h4 := step h3 [(15,0x5f8312d2664ded16de0689),(14,0x2)] (by rfl)
  refine ep (n:=89) (a:=6) (b:=5) (c:=3) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by simpa [sumK, lastY] using h4) fun q hq hd => ?_
  have hqe := pm1 (p1:=89) (e1:=1) (by norm_num) hq (by rw [show 89^1=89 by norm_num]; exact hd); subst hqe
  exact cfb (u:=0x1) (v:=0xffffffffffffffffffffec) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by simpa [sumK, lastY] using h1) (by rfl)

private lemma p_91 : ∃ p : (ZMod 2)[X], p.natDegree = 91 ∧ p.support.card = 5 ∧ Irreducible p := by
  have h0 : sqK (mkM 91) 8 5 1 91 0 2 = 2 := rfl
  have h1 := step h0 [(7,0x246000000000)] (by rfl)
  have h2 := step h1 [(6,0x5033eecfba32d58d48368a2)] (by rfl)
  have h3 := step h2 [(2,0x62499fed72fa93085103bb6),(15,0x6b063e34fc1c40145d3b150)] (by rfl)
  have h4 := step h3 [(15,0x2097d418678bace0d9eb293),(15,0x3ab00a566da5859f7ecd715)] (by rfl)
  have h5 := step h4 [(15,0x3bb58b67607fe9752412db3),(15,0x6eeeeeeeeeeeaaaaaaaaa6d)] (by rfl)
  have h6 := step h5 [(1,0x2)] (by rfl)
  refine ep (n:=91) (a:=8) (b:=5) (c:=1) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by simpa [sumK, lastY] using h6) fun q hq hd => ?_
  rcases pm2 (p1:=7) (e1:=1) (p2:=13) (e2:=1) (by norm_num) (by norm_num) hq (by rw [show 7^1*13^1=91 by norm_num]; exact hd) with rfl|rfl
  · exact cfb (u:=0x3f904e2bb8dea1a99146a3f) (v:=0x66a0486240d81fc1846e7b1) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by simpa [sumK, lastY] using h2) (by rfl)
  · exact cfb (u:=0xafad43f993b) (v:=0x2e53df71cf55ae0e2155b96) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by simpa [sumK, lastY] using h1) (by rfl)

private lemma p_93 : ∃ p : (ZMod 2)[X], p.natDegree = 93 ∧ p.support.card = 5 ∧ Irreducible p := by
  have h0 : sqK (mkM 93) 6 3 2 93 0 2 = 2 := rfl
  have h1 := step h0 [(3,0x100)] (by rfl)
  have h2 := step h1 [(12,0x39311cfd50a1cc92918222b),(15,0xb1058d9c5b5b23c87a04b15)] (by rfl)
  have h3 := step h2 [(1,0x14ce6d7432ab34d4b43cec57)] (by rfl)
  have h4 := step h3 [(14,0x11029859acad68e4e81f5938),(15,0xf847097077d8c77bd7da824)] (by rfl)
  have h5 := step h4 [(15,0x106886adf8ab8677e11aade8),(15,0xcfc33f2e5ac70ceb1e5c40a)] (by rfl)
  have h6 := step h5 [(3,0x2)] (by rfl)
  refine ep (n:=93) (a:=6) (b:=3) (c:=2) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by simpa [sumK, lastY] using h6) fun q hq hd => ?_
  rcases pm2 (p1:=3) (e1:=1) (p2:=31) (e2:=1) (by norm_num) (by norm_num) hq (by rw [show 3^1*31^1=93 by norm_num]; exact hd) with rfl|rfl
  · exact cfb (u:=0x7f10ea871f6a7dd5881647d) (v:=0xc956abfb75fd29bdfc9cda0) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by simpa [sumK, lastY] using h3) (by rfl)
  · exact cfb (u:=0x57) (v:=0xaf5ebd7af5ebd7af5ebd7b9) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by simpa [sumK, lastY] using h1) (by rfl)

private lemma p_95 : ∃ p : (ZMod 2)[X], p.natDegree = 95 ∧ p.support.card = 5 ∧ Irreducible p := by
  have h0 : sqK (mkM 95) 7 5 1 95 0 2 = 2 := rfl
  have h1 := step h0 [(5,0x100000000)] (by rfl)
  have h2 := step h1 [(10,0x172ade443a52f64f00616f8e),(4,0x512c0324195ae6a97b528818)] (by rfl)
  have h3 := step h2 [(11,0x12c1ba5e84e996c04792d21a),(15,0x4f786c96cbeea07d428d8d9c)] (by rfl)
  have h4 := step h3 [(15,0x57ae5465d59744d755ce6d30),(15,0x58dd0b12a7e52ab6b30297d2)] (by rfl)
  have h5 := step h4 [(15,0x400021c00016c10701cc),(5,0x2)] (by rfl)
  refine ep (n:=95) (a:=7) (b:=5) (c:=1) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by simpa [sumK, lastY] using h5) fun q hq hd => ?_
  rcases pm2 (p1:=5) (e1:=1) (p2:=19) (e2:=1) (by norm_num) (by norm_num) hq (by rw [show 5^1*19^1=95 by norm_num]; exact hd) with rfl|rfl
  · exact cfb (u:=0x27bff5f336c00ff360977d1) (v:=0x5831c2293a0a3234f4a4395) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by simpa [sumK, lastY] using h2) (by rfl)
  · exact cfb (u:=0x33c775e9) (v:=0x19e3baf4b3c775e9678eebcd) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by simpa [sumK, lastY] using h1) (by rfl)

private lemma p_97 : ∃ p : (ZMod 2)[X], p.natDegree = 97 ∧ p.support.card = 5 ∧ Irreducible p := by
  have h0 : sqK (mkM 97) 6 4 2 97 0 2 = 2 := rfl
  have h1 := step h0 [(1,0x4)] (by rfl)
  have h2 := step h1 [(14,0x50d4dab014fe5ab014fe5bb8),(15,0x27cf9c253446699bcc81922b)] (by rfl)
  have h3 := step h2 [(15,0x1037a618fab7ee8cb60410476),(15,0x1b1e59855913b3387ce11e55e)] (by rfl)
  have h4 := step h3 [(15,0x1a7a6f60dfdc70b0dc3d4dda8),(15,0x15555696008aaaaab551ffc22)] (by rfl)
  have h5 := step h4 [(7,0x2)] (by rfl)
  refine ep (n:=97) (a:=6) (b:=4) (c:=2) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by simpa [sumK, lastY] using h5) fun q hq hd => ?_
  have hqe := pm1 (p1:=97) (e1:=1) (by norm_num) hq (by rw [show 97^1=97 by norm_num]; exact hd); subst hqe
  exact cfb (u:=0x1) (v:=0xffffffffffffffffffffffe6) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by simpa [sumK, lastY] using h1) (by rfl)

private lemma p_99 : ∃ p : (ZMod 2)[X], p.natDegree = 99 ∧ p.support.card = 5 ∧ Irreducible p := by
  have h0 : sqK (mkM 99) 6 3 1 99 0 2 = 2 := rfl
  have h1 := step h0 [(9,0x960969f60000)] (by rfl)
  have h2 := step h1 [(6,0x1a9de7e41c8a68b1549f803d7),(15,0x3d03dd53c12c38afbf8da3a1a)] (by rfl)
  have h3 := step h2 [(3,0x1ee407175726dbe42a3bfde8d)] (by rfl)
  have h4 := step h3 [(12,0x341c1d5078ba9fc63d5599454),(15,0x2efe4189bc65d148512608419)] (by rfl)
  have h5 := step h4 [(15,0x7f5702b2fddc768e0294a23c5),(15,0x1adc7fa47a3ec168936a532)] (by rfl)
  have h6 := step h5 [(9,0x2)] (by rfl)
  refine ep (n:=99) (a:=6) (b:=3) (c:=1) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by simpa [sumK, lastY] using h6) fun q hq hd => ?_
  rcases pm2 (p1:=3) (e1:=2) (p2:=11) (e2:=1) (by norm_num) (by norm_num) hq (by rw [show 3^2*11^1=99 by norm_num]; exact hd) with rfl|rfl
  · exact cfb (u:=0xce4facdc9bdcd7c0761747b6) (v:=0x5356138a8f1dbbf5922bfae6d) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by simpa [sumK, lastY] using h3) (by rfl)
  · exact cfb (u:=0x4cc7c03a9a99) (v:=0x4707d338dfcebbcf04355ee91) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by simpa [sumK, lastY] using h1) (by rfl)

private lemma p_101 : ∃ p : (ZMod 2)[X], p.natDegree = 101 ∧ p.support.card = 5 ∧ Irreducible p := by
  have h0 : sqK (mkM 101) 7 6 1 101 0 2 = 2 := rfl
  have h1 := step h0 [(1,0x4)] (by rfl)
  have h2 := step h1 [(14,0x1c00431d4a3c75dbdd4579b306),(15,0xf76f242ee6710025581792290)] (by rfl)
  have h3 := step h2 [(15,0x3cde51feb2ed40829251d0711),(15,0x7faa973ffa657e99b75c41d3b)] (by rfl)
  have h4 := step h3 [(15,0x1198330db44d0fc2c5505b4ea9),(15,0x1c664ca276337854eb8c00813c)] (by rfl)
  have h5 := step h4 [(11,0x2)] (by rfl)
  refine ep (n:=101) (a:=7) (b:=6) (c:=1) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by simpa [sumK, lastY] using h5) fun q hq hd => ?_
  have hqe := pm1 (p1:=101) (e1:=1) (by norm_num) hq (by rw [show 101^1=101 by norm_num]; exact hd); subst hqe
  exact cfb (u:=0x1) (v:=0xfffffffffffffffffffffffdf) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by simpa [sumK, lastY] using h1) (by rfl)

private lemma p_103 : ∃ p : (ZMod 2)[X], p.natDegree = 103 ∧ p.support.card = 5 ∧ Irreducible p := by
  have h0 : sqK (mkM 103) 9 4 1 103 0 2 = 2 := rfl
  have h1 := step h0 [(1,0x4)] (by rfl)
  have h2 := step h1 [(14,0xfec5df7975203e68cc784d4e1),(15,0x7549928443419e74ba51662f9c)] (by rfl)
  have h3 := step h2 [(15,0x6ae2dad2e20efb35fa639ff78f),(15,0x2a3a2ed2af232954fde8e8e4bf)] (by rfl)
  have h4 := step h3 [(15,0x65420b2105d7f0999ff5af77f4),(15,0x30f1a851b52a7239cb72e4394c)] (by rfl)
  have h5 := step h4 [(13,0x2)] (by rfl)
  refine ep (n:=103) (a:=9) (b:=4) (c:=1) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by simpa [sumK, lastY] using h5) fun q hq hd => ?_
  have hqe := pm1 (p1:=103) (e1:=1) (by norm_num) hq (by rw [show 103^1=103 by norm_num]; exact hd); subst hqe
  exact cfb (u:=0x1) (v:=0x3fffffffffffffffffffffff07) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by simpa [sumK, lastY] using h1) (by rfl)

private lemma p_105 : ∃ p : (ZMod 2)[X], p.natDegree = 105 ∧ p.support.card = 5 ∧ Irreducible p := by
  have h0 : sqK (mkM 105) 7 2 1 105 0 2 = 2 := rfl
  have h1 := step h0 [(15,0x212c06bcc6e5eadd6f1f411da6)] (by rfl)
  have h2 := step h1 [(6,0x129e3c73d6183d38e8011dec1ee)] (by rfl)
  have h3 := step h2 [(9,0xd12c79e8e006b53a67b74bfe17),(5,0x1c634b6bcded90d98dd5827cba1)] (by rfl)
  have h4 := step h3 [(10,0x347c2bd2f1ddb4883a499f349a),(15,0x1cc96a2db145477bea7ee387aa7)] (by rfl)
  have h5 := step h4 [(15,0xcbfdb4115b90fb1cbb1b0c0651),(15,0x11f41559c57744d9a7bf72fc68)] (by rfl)
  have h6 := step h5 [(15,0x2)] (by rfl)
  refine ep (n:=105) (a:=7) (b:=2) (c:=1) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by simpa [sumK, lastY] using h6) fun q hq hd => ?_
  rcases pm3 (p1:=3) (e1:=1) (p2:=5) (e2:=1) (p3:=7) (e3:=1) (by norm_num) (by norm_num) (by norm_num) hq (by rw [show 3^1*5^1*7^1=105 by norm_num]; exact hd) with rfl|rfl|rfl
  · exact cfb (u:=0x7913b99e12c04cb4597cfc6a3f) (v:=0x9a80f22b2155b340220c004494) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by simpa [sumK, lastY] using h3) (by rfl)
  · exact cfb (u:=0x3083a0f3dc2bf64153878fd143) (v:=0x6fce4513820c745e13c716177e) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by simpa [sumK, lastY] using h2) (by rfl)
  · exact cfb (u:=0x1b192045f421fbca0e31fd8c0f) (v:=0x1bd9bbc38b277ed6105bbbe91d3) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by simpa [sumK, lastY] using h1) (by rfl)

private lemma p_107 : ∃ p : (ZMod 2)[X], p.natDegree = 107 ∧ p.support.card = 5 ∧ Irreducible p := by
  have h0 : sqK (mkM 107) 9 7 4 107 0 2 = 2 := rfl
  have h1 := step h0 [(1,0x4)] (by rfl)
  have h2 := step h1 [(14,0x6f7bc941e60462eddbd21a65405),(15,0x7895c1f657e08c12ede82a61f2f)] (by rfl)
  have h3 := step h2 [(15,0x71d9366998e5d6b5aa54a2973a0),(15,0xcc33c9676ef39986591c589e2f)] (by rfl)
  have h4 := step h3 [(15,0x3729b0fd14b66538c01134a145a),(15,0x1854984fdeab2e4a32cc61143af)] (by rfl)
  have h5 := step h4 [(15,0x1999999999999aaaaaaad55553f),(2,0x2)] (by rfl)
  refine ep (n:=107) (a:=9) (b:=7) (c:=4) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by simpa [sumK, lastY] using h5) fun q hq hd => ?_
  have hqe := pm1 (p1:=107) (e1:=1) (by norm_num) hq (by rw [show 107^1=107 by norm_num]; exact hd); subst hqe
  exact cfb (u:=0x1) (v:=0x3ffffffffffffffffffffffff38) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by simpa [sumK, lastY] using h1) (by rfl)

private lemma p_109 : ∃ p : (ZMod 2)[X], p.natDegree = 109 ∧ p.support.card = 5 ∧ Irreducible p := by
  have h0 : sqK (mkM 109) 5 4 2 109 0 2 = 2 := rfl
  have h1 := step h0 [(1,0x4)] (by rfl)
  have h2 := step h1 [(14,0x9ea7736c00801d35a9710ae5b49),(15,0xc993e1ec796866577317a607b41)] (by rfl)
  have h3 := step h2 [(15,0x5e9fe1a0f1c51c469a8ad814428),(15,0x9aebaa032d464f2813b1a49824b)] (by rfl)
  have h4 := step h3 [(15,0x1d913fc29af07de7143c75b5e443),(15,0xe16e2035444b3f4f5a51d759d38)] (by rfl)
  have h5 := step h4 [(15,0xf3ce7b678079173a3ced7968f44),(4,0x2)] (by rfl)
  refine ep (n:=109) (a:=5) (b:=4) (c:=2) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by simpa [sumK, lastY] using h5) fun q hq hd => ?_
  have hqe := pm1 (p1:=109) (e1:=1) (by norm_num) hq (by rw [show 109^1=109 by norm_num]; exact hd); subst hqe
  exact cfb (u:=0x1) (v:=0xffffffffffffffffffffffffff6) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by simpa [sumK, lastY] using h1) (by rfl)

private lemma p_111 : ∃ p : (ZMod 2)[X], p.natDegree = 111 ∧ p.support.card = 5 ∧ Irreducible p := by
  have h0 : sqK (mkM 111) 7 4 2 111 0 2 = 2 := rfl
  have h1 := step h0 [(3,0x100)] (by rfl)
  have h2 := step h1 [(12,0x7bd9e0f36bc92f57da29e4648930),(15,0x5a15defd205eab8abe8d74a5b789)] (by rfl)
  have h3 := step h2 [(7,0x4789537bc11322a01d0f98932bb0)] (by rfl)
  have h4 := step h3 [(8,0x31bb7a305dc56d9173ff94299ca5),(15,0x5421cd9c3df5e991ee50917d88be)] (by rfl)
  have h5 := step h4 [(15,0x63adf89bcfb27deb867fe6f6ff81),(15,0x27d0376e4177c63510bc1b782c05)] (by rfl)
  have h6 := step h5 [(15,0x45473ec6cfd1d1e298838a2b6b5c),(6,0x2)] (by rfl)
  refine ep (n:=111) (a:=7) (b:=4) (c:=2) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by simpa [sumK, lastY] using h6) fun q hq hd => ?_
  rcases pm2 (p1:=3) (e1:=1) (p2:=37) (e2:=1) (by norm_num) (by norm_num) hq (by rw [show 3^1*37^1=111 by norm_num]; exact hd) with rfl|rfl
  · exact cfb (u:=0x37810c1004f7d726c676a12d62e9) (v:=0x6b926f01ec4bed915e134c68d53e) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by simpa [sumK, lastY] using h3) (by rfl)
  · exact cfb (u:=0xbf) (v:=0x5f3e7cf9f3e7cf9f3e7cf9f3e799) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by simpa [sumK, lastY] using h1) (by rfl)

private lemma p_113 : ∃ p : (ZMod 2)[X], p.natDegree = 113 ∧ p.support.card = 5 ∧ Irreducible p := by
  have h0 : sqK (mkM 113) 5 3 2 113 0 2 = 2 := rfl
  have h1 := step h0 [(1,0x4)] (by rfl)
  have h2 := step h1 [(14,0xd77d552d695d2b3871a802f409c3),(15,0x1cc26220ee9d2c1bb7f97dff6f43d)] (by rfl)
  have h3 := step h2 [(15,0x9fb323ffeea5e8b9aa11c5f7f7c7),(15,0xdf55c2a4f880478332d17aa26f8b)] (by rfl)
  have h4 := step h3 [(15,0x1c193c0d1cf8f848703c03ed70d43),(15,0xc1fb8cba13240b8cc698859f0d9f)] (by rfl)
  have h5 := step h4 [(15,0x1feff6ba29f1ac600fd6d68226d95),(8,0x2)] (by rfl)
  refine ep (n:=113) (a:=5) (b:=3) (c:=2) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by simpa [sumK, lastY] using h5) fun q hq hd => ?_
  have hqe := pm1 (p1:=113) (e1:=1) (by norm_num) hq (by rw [show 113^1=113 by norm_num]; exact hd); subst hqe
  exact cfb (u:=0x1) (v:=0xfffffffffffffffffffffffffff2) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by simpa [sumK, lastY] using h1) (by rfl)

private lemma p_115 : ∃ p : (ZMod 2)[X], p.natDegree = 115 ∧ p.support.card = 5 ∧ Irreducible p := by
  have h0 : sqK (mkM 115) 8 7 5 115 0 2 = 2 := rfl
  have h1 := step h0 [(5,0x100000000)] (by rfl)
  have h2 := step h1 [(10,0x52307146064012ea3a21b98f9a6a8),(8,0x6e691bb57104c29458af4c959c856)] (by rfl)
  have h3 := step h2 [(7,0x2abf35e5b7e9c9dc7af9f8756a687),(15,0x648f27ccd6844c22d8c2fae6f0ef5)] (by rfl)
  have h4 := step h3 [(15,0x5c33b81746e67ca6ea8246f42210e),(15,0x152b9f2235f5dd19e063051e44578)] (by rfl)
  have h5 := step h4 [(15,0x506d2f75a7cdc6813a76e2b371910),(15,0x55d1ac07ff7d4fc7708e0dbf7d5b1)] (by rfl)
  have h6 := step h5 [(10,0x2)] (by rfl)
  refine ep (n:=115) (a:=8) (b:=7) (c:=5) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by simpa [sumK, lastY] using h6) fun q hq hd => ?_
  rcases pm2 (p1:=5) (e1:=1) (p2:=23) (e2:=1) (by norm_num) (by norm_num) hq (by rw [show 5^1*23^1=115 by norm_num]; exact hd) with rfl|rfl
  · exact cfb (u:=0x1d4ceb8b86593d1a71d4dfa546d51) (v:=0x284ad5c5c8a583a952364b7ed9a4c) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by simpa [sumK, lastY] using h2) (by rfl)
  · exact cfb (u:=0xad4b2fab) (v:=0x56a597d52d4b2faa5a965f54b5225) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by simpa [sumK, lastY] using h1) (by rfl)

private lemma p_117 : ∃ p : (ZMod 2)[X], p.natDegree = 117 ∧ p.support.card = 5 ∧ Irreducible p := by
  have h0 : sqK (mkM 117) 5 2 1 117 0 2 = 2 := rfl
  have h1 := step h0 [(9,0x10011100000000000)] (by rfl)
  have h2 := step h1 [(6,0x15455105545494aff93fc44005bc80),(15,0x18a4842642f906d109b597db71fcf5)] (by rfl)
  have h3 := step h2 [(9,0x186d3768efc6db037149884a802e55)] (by rfl)
  have h4 := step h3 [(6,0x1f877c90f7f4b1d4f7395d1dde6cd5),(15,0x152fd5d25d27467ef08a3a97b6427a)] (by rfl)
  have h5 := step h4 [(15,0x157fdb3d235eec2776cd441c12336c),(15,0x12373a276f4f1149349be3b7de8780)] (by rfl)
  have h6 := step h5 [(15,0x7bed89de80f50020bbf43b88497c),(12,0x2)] (by rfl)
  refine ep (n:=117) (a:=5) (b:=2) (c:=1) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by simpa [sumK, lastY] using h6) fun q hq hd => ?_
  rcases pm2 (p1:=3) (e1:=2) (p2:=13) (e2:=1) (by norm_num) (by norm_num) hq (by rw [show 3^2*13^1=117 by norm_num]; exact hd) with rfl|rfl
  · exact cfb (u:=0x84a2c0074542ade5039fa3d5d2412) (v:=0x1f6b1520a6a0e463f0c067f6980df9) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by simpa [sumK, lastY] using h3) (by rfl)
  · exact cfb (u:=0x3df74ea2c28f36fb) (v:=0x7be95f87b71ad03089e9a0e25afc0) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by simpa [sumK, lastY] using h1) (by rfl)

private lemma p_119 : ∃ p : (ZMod 2)[X], p.natDegree = 119 ∧ p.support.card = 5 ∧ Irreducible p := by
  have h0 : sqK (mkM 119) 9 7 4 119 0 2 = 2 := rfl
  have h1 := step h0 [(7,0x52200)] (by rfl)
  have h2 := step h1 [(8,0x4c26aef21655ebd9fe9f755172fa03),(2,0x2303d3abe627866569cfdad0b17f6)] (by rfl)
  have h3 := step h2 [(13,0x6679403baa1ba7c5d5a3029edd6aa2),(15,0x6b91be44f6f1bea068a4544acdda4f)] (by rfl)
  have h4 := step h3 [(15,0x25b8547fddc7c2864cd0a1a5b756e8),(15,0x5788a3a59d315fed9f74e926cd5222)] (by rfl)
  have h5 := step h4 [(15,0x5d902f5c6e3e9733525bfdb02b8ce5),(15,0x228970d821528be536ddff9097819a)] (by rfl)
  have h6 := step h5 [(14,0x2)] (by rfl)
  refine ep (n:=119) (a:=9) (b:=7) (c:=4) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by simpa [sumK, lastY] using h6) fun q hq hd => ?_
  rcases pm2 (p1:=7) (e1:=1) (p2:=17) (e2:=1) (by norm_num) (by norm_num) hq (by rw [show 7^1*17^1=119 by norm_num]; exact hd) with rfl|rfl
  · exact cfb (u:=0x9fb8e026b8c07d70e5f470090e45) (v:=0x24818a7cab9177ce32754cffd90ff9) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by simpa [sumK, lastY] using h2) (by rfl)
  · exact cfb (u:=0x1eb5f) (v:=0x30c498df1c01fea233156036b24097) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by simpa [sumK, lastY] using h1) (by rfl)

private lemma p_121 : ∃ p : (ZMod 2)[X], p.natDegree = 121 ∧ p.support.card = 5 ∧ Irreducible p := by
  have h0 : sqK (mkM 121) 8 5 1 121 0 2 = 2 := rfl
  have h1 := step h0 [(11,0x181000000009180000000000000d058)] (by rfl)
  have h2 := step h1 [(4,0x9142cf20f6edcd78d96f131f034c78),(15,0x1086eb69d578fce3a467e67db1086e)] (by rfl)
  have h3 := step h2 [(15,0x1e7d3ce3b8bd8b01e051b3ad08b584b),(15,0x1cdb05ecdceac0c25c8aa550f5379c2)] (by rfl)
  have h4 := step h3 [(15,0x1e1d712c6f7082f33cc7dfb59f67b1e),(15,0x1936cf4faa54d1b68f3d328e17b3dc9)] (by rfl)
  have h5 := step h4 [(15,0x1bbc3523caa157d1caa25edb64f5413),(15,0x888888888888888aaaaaaaaaaaaae6)] (by rfl)
  have h6 := step h5 [(1,0x2)] (by rfl)
  refine ep (n:=121) (a:=8) (b:=5) (c:=1) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by simpa [sumK, lastY] using h6) fun q hq hd => ?_
  have hqe := pm1 (p1:=11) (e1:=2) (by norm_num) hq (by rw [show 11^2=121 by norm_num]; exact hd); subst hqe
  exact cfb (u:=0x69e7a26a036feffd04e6829c967383) (v:=0x9d9c90785488e28dbae8eabfb4abca) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by simpa [sumK, lastY] using h1) (by rfl)

private lemma p_123 : ∃ p : (ZMod 2)[X], p.natDegree = 123 ∧ p.support.card = 5 ∧ Irreducible p := by
  have h0 : sqK (mkM 123) 8 4 1 123 0 2 = 2 := rfl
  have h1 := step h0 [(3,0x100)] (by rfl)
  have h2 := step h1 [(12,0x192bd3ca4aa1c1ab68eb434ae921443),(15,0x2ede8d8d4396fb541d170de7e6aa7ea)] (by rfl)
  have h3 := step h2 [(11,0x37d3778b19e882d2387651a773f5883)] (by rfl)
  have h4 := step h3 [(4,0x5519c3f2361e4b31c701ea01b69e0fa),(15,0x4cdc9f1f854802aa91b2192b6c1cfc0)] (by rfl)
  have h5 := step h4 [(15,0x356f2c0e66b46d344afd0d6de39aff2),(15,0x1d171c0dc726e16554e3eb053087439)] (by rfl)
  have h6 := step h5 [(15,0x177f083e8f2050660831621c3c109e),(15,0x549d49d49f69e5be57257256d3eb769)] (by rfl)
  have h7 := step h6 [(3,0x2)] (by rfl)
  refine ep (n:=123) (a:=8) (b:=4) (c:=1) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by simpa [sumK, lastY] using h7) fun q hq hd => ?_
  rcases pm2 (p1:=3) (e1:=1) (p2:=41) (e2:=1) (by norm_num) (by norm_num) hq (by rw [show 3^1*41^1=123 by norm_num]; exact hd) with rfl|rfl
  · exact cfb (u:=0x13898b97346dec3587c63a03c826669) (v:=0x7878cee594824f831e149d1f949c02a) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by simpa [sumK, lastY] using h3) (by rfl)
  · exact cfb (u:=0x1) (v:=0x81020408102040810204081020409) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by simpa [sumK, lastY] using h1) (by rfl)

private lemma p_125 : ∃ p : (ZMod 2)[X], p.natDegree = 125 ∧ p.support.card = 5 ∧ Irreducible p := by
  have h0 : sqK (mkM 125) 7 6 5 125 0 2 = 2 := rfl
  have h1 := step h0 [(15,0x1167f9a105215187ed54508),(10,0x1a6483a8269b2dd14e403467a80409c2)] (by rfl)
  have h2 := step h1 [(5,0xc264035483a34df7ae973a97f84045c),(15,0x1f7e1e58b760209f4b843f78fa92fa96)] (by rfl)
  have h3 := step h2 [(15,0x118b71757cc24c08c5c001cb82583ebd),(15,0x15a0723b197b143a6b3b014a1362960b)] (by rfl)
  have h4 := step h3 [(15,0x1d93cb89f85d18ee2596018445168c4f),(15,0xa9bb7a670f21aa2ce04bf882dcb1d31)] (by rfl)
  have h5 := step h4 [(15,0x104104115451436dc51574e6a28ce018),(5,0x2)] (by rfl)
  refine ep (n:=125) (a:=7) (b:=6) (c:=5) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by simpa [sumK, lastY] using h5) fun q hq hd => ?_
  have hqe := pm1 (p1:=5) (e1:=3) (by norm_num) hq (by rw [show 5^3=125 by norm_num]; exact hd); subst hqe
  exact cfb (u:=0x3dcf39214244672414f255c89c58f21) (v:=0x5ee1870d732ddbd77bfa76884670ff9) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by simpa [sumK, lastY] using h1) (by rfl)

private lemma p_127 : ∃ p : (ZMod 2)[X], p.natDegree = 127 ∧ p.support.card = 5 ∧ Irreducible p := by
  have h0 : sqK (mkM 127) 7 3 1 127 0 2 = 2 := rfl
  have h1 := step h0 [(1,0x4)] (by rfl)
  have h2 := step h1 [(14,0x100000012),(15,0x10000000100000102)] (by rfl)
  have h3 := step h2 [(15,0x10000000100000012),(15,0x10000000000000100)] (by rfl)
  have h4 := step h3 [(15,0x10016),(15,0x10100)] (by rfl)
  have h5 := step h4 [(15,0x10000000000010104),(15,0x100010002)] (by rfl)
  have h6 := step h5 [(7,0x2)] (by rfl)
  refine ep (n:=127) (a:=7) (b:=3) (c:=1) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by simpa [sumK, lastY] using h6) fun q hq hd => ?_
  have hqe := pm1 (p1:=127) (e1:=1) (by norm_num) hq (by rw [show 127^1=127 by norm_num]; exact hd); subst hqe
  exact cfb (u:=0x1) (v:=0x3fffffffffffffffffffffffffffffc3) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by simpa [sumK, lastY] using h1) (by rfl)

private lemma p_129 : ∃ p : (ZMod 2)[X], p.natDegree = 129 ∧ p.support.card = 5 ∧ Irreducible p := by
  have h0 : sqK (mkM 129) 5 4 1 129 0 2 = 2 := rfl
  have h1 := step h0 [(3,0x100)] (by rfl)
  have h2 := step h1 [(12,0x194a1f4a1f4a1f4a1f4a1f4b1f1f4a1e),(15,0x10e67d50acf2dd1bc3c32c812fad915c)] (by rfl)
  have h3 := step h2 [(13,0x16bba585ef50aeabcefbc8a5a1090b14f)] (by rfl)
  have h4 := step h3 [(2,0x121ec9ffeb66ae06128b08786f8271339),(15,0x351c55fe7229a6909e6b3b4a4a31cdbd)] (by rfl)
  have h5 := step h4 [(15,0xefbe86ddcf0d0705be794af7b4b3631b),(15,0x18ce86c99de3b137520865a2438e9ab82)] (by rfl)
  have h6 := step h5 [(15,0xd4fe78bc857c8084f09306d3951b32cc),(15,0xd3aaa66611c9c055e780807e1510c008)] (by rfl)
  have h7 := step h6 [(9,0x2)] (by rfl)
  refine ep (n:=129) (a:=5) (b:=4) (c:=1) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by simpa [sumK, lastY] using h7) fun q hq hd => ?_
  rcases pm2 (p1:=3) (e1:=1) (p2:=43) (e2:=1) (by norm_num) (by norm_num) hq (by rw [show 3^1*43^1=129 by norm_num]; exact hd) with rfl|rfl
  · exact cfb (u:=0xb2f1bc3ba5186c4be9e0df2024c58272) (v:=0x10c9adcf90799288c3d2fef178ff197a3) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by simpa [sumK, lastY] using h3) (by rfl)
  · exact cfb (u:=0x9d) (v:=0x13870e1c3870e1c3870e1c3870e1c386b) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by simpa [sumK, lastY] using h1) (by rfl)

private lemma p_131 : ∃ p : (ZMod 2)[X], p.natDegree = 131 ∧ p.support.card = 5 ∧ Irreducible p := by
  have h0 : sqK (mkM 131) 8 3 2 131 0 2 = 2 := rfl
  have h1 := step h0 [(1,0x4)] (by rfl)
  have h2 := step h1 [(14,0x645ca5719da0ec31b0b4b8d94021e830),(15,0x32702d19697cdf3f6cb8dad8b5ffe5b01)] (by rfl)
  have h3 := step h2 [(15,0x178b7b7fa3d15b8893a398eae9bba2edf),(15,0x32dd3798a37185bd64c35cf534701a25c)] (by rfl)
  have h4 := step h3 [(15,0x2c2945129bc898019cc27bbdec7b54ae9),(15,0x2f76f19095d08ff3611db0a5691845ce7)] (by rfl)
  have h5 := step h4 [(15,0x225710363ad1d09c99910da0c6e95b3a3),(15,0x300d1b9f548312ebadcdb045df4c1a483)] (by rfl)
  have h6 := step h5 [(11,0x2)] (by rfl)
  refine ep (n:=131) (a:=8) (b:=3) (c:=2) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by simpa [sumK, lastY] using h6) fun q hq hd => ?_
  have hqe := pm1 (p1:=131) (e1:=1) (by norm_num) hq (by rw [show 131^1=131 by norm_num]; exact hd); subst hqe
  exact cfb (u:=0x1) (v:=0x3ffffffffffffffffffffffffffffff82) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by simpa [sumK, lastY] using h1) (by rfl)

private lemma p_133 : ∃ p : (ZMod 2)[X], p.natDegree = 133 ∧ p.support.card = 5 ∧ Irreducible p := by
  have h0 : sqK (mkM 133) 9 8 2 133 0 2 = 2 := rfl
  have h1 := step h0 [(7,0x100000000000000000000000000000000)] (by rfl)
  have h2 := step h1 [(8,0x128df43ab485ccd509976d2378856ad59),(4,0x185e0ae7443191eeb064802dbed9393317)] (by rfl)
  have h3 := step h2 [(11,0x3b66bb053bc844f3b3a1cf272573ea8c1),(15,0x16b8c7657d8a11f4f67e48e1d066ca4879)] (by rfl)
  have h4 := step h3 [(15,0x1852a5a8b0d5f99fa878f20ce4765c85f9),(15,0x1b2bde2b630d3c6edeb245a1048f001948)] (by rfl)
  have h5 := step h4 [(15,0x1d4bd04271f277c4cdbc14b567beb0c7fb),(15,0x116b856ee2b0a9336a91126a97df524bcb)] (by rfl)
  have h6 := step h5 [(15,0xf7e3098474579afddfc844974cd62c926),(13,0x2)] (by rfl)
  refine ep (n:=133) (a:=9) (b:=8) (c:=2) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by simpa [sumK, lastY] using h6) fun q hq hd => ?_
  rcases pm2 (p1:=7) (e1:=1) (p2:=19) (e2:=1) (by norm_num) (by norm_num) hq (by rw [show 7^1*19^1=133 by norm_num]; exact hd) with rfl|rfl
  · exact cfb (u:=0xdac41be191dd52c8738fe8ac6e24fa301) (v:=0x1209bff948c2c90b0efe49789d366ad514) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by simpa [sumK, lastY] using h2) (by rfl)
  · exact cfb (u:=0xe5fbaa9d6ede1f684919179ac0a68a1d) (v:=0x1cbf7553addbc3ed092322f35814d142b4) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by simpa [sumK, lastY] using h1) (by rfl)

private lemma p_135 : ∃ p : (ZMod 2)[X], p.natDegree = 135 ∧ p.support.card = 5 ∧ Irreducible p := by
  have h0 : sqK (mkM 135) 6 4 3 135 0 2 = 2 := rfl
  have h1 := step h0 [(15,0x32cd970fc7392a9c20a00befb8f1bc042d),(12,0x5f3645f9d78876ac1471d76868e24f74da)] (by rfl)
  have h2 := step h1 [(3,0x4e28630ed761b69e8aeb1075d741de1774),(15,0x3cd0b6e475a248a4484cc887f99b5b886f)] (by rfl)
  have h3 := step h2 [(15,0x6a7af7fe980d6cc224a951fda48be68b7),(15,0x7f728500dc8897a852f4596897f2615a04)] (by rfl)
  have h4 := step h3 [(15,0x6a22057313d98e9117d9e5ce7c019b4626),(15,0xf9d2d6b84d9acc6953ca55c3ff1677d06)] (by rfl)
  have h5 := step h4 [(15,0xa5b3e126d9fb1b410bc4b104cb3e62e8),(15,0x2)] (by rfl)
  refine ep (n:=135) (a:=6) (b:=4) (c:=3) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by simpa [sumK, lastY] using h5) fun q hq hd => ?_
  rcases pm2 (p1:=3) (e1:=3) (p2:=5) (e2:=1) (by norm_num) (by norm_num) hq (by rw [show 3^3*5^1=135 by norm_num]; exact hd) with rfl|rfl
  · exact cfb (u:=0x122dc40ba87533ecfa2cafb286f2a469c) (v:=0x6bbc20ed96cf4a47b3e2ad89dd6510a11) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by simpa [sumK, lastY] using h2) (by rfl)
  · exact cfb (u:=0x31e87b7bee48e46d280f7d1f8f7cb8b191) (v:=0x7536c0dffff3334bead54bd74955589f7f) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by simpa [sumK, lastY] using h1) (by rfl)

private lemma p_137 : ∃ p : (ZMod 2)[X], p.natDegree = 137 ∧ p.support.card = 5 ∧ Irreducible p := by
  have h0 : sqK (mkM 137) 11 4 1 137 0 2 = 2 := rfl
  have h1 := step h0 [(1,0x4)] (by rfl)
  have h2 := step h1 [(14,0xcef110cf0663c01ceaea20b3c41764240),(15,0x2194601ca547b636de30d86b9577b7d3db)] (by rfl)
  have h3 := step h2 [(15,0x1978d256554b3f74cedb871d2cb7c42d57a),(15,0x1d5591a639e9b4670e1753a8b13cb88c7b2)] (by rfl)
  have h4 := step h3 [(15,0x1a78c235bd475146f81c090fa95199041d7),(15,0x10daec26bf58314dfb69009d0171cfa5f4)] (by rfl)
  have h5 := step h4 [(15,0x1dd054c8c4bedbe100c8e974c6d5801ff00),(15,0xdb4abca9eabf83c0e62d292ade2cbbc97a)] (by rfl)
  have h6 := step h5 [(15,0x199999999fffffffcd5555555e),(2,0x2)] (by rfl)
  refine ep (n:=137) (a:=11) (b:=4) (c:=1) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by simpa [sumK, lastY] using h6) fun q hq hd => ?_
  have hqe := pm1 (p1:=137) (e1:=1) (by norm_num) hq (by rw [show 137^1=137 by norm_num]; exact hd); subst hqe
  exact cfb (u:=0x1) (v:=0xfffffffffffffffffffffffffffffffc07) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by simpa [sumK, lastY] using h1) (by rfl)

private lemma p_139 : ∃ p : (ZMod 2)[X], p.natDegree = 139 ∧ p.support.card = 5 ∧ Irreducible p := by
  have h0 : sqK (mkM 139) 8 5 3 139 0 2 = 2 := rfl
  have h1 := step h0 [(1,0x4)] (by rfl)
  have h2 := step h1 [(14,0x15a6d225736dd1b86f656c671369508bf53),(15,0x776d3ac35b3531a513d8572bffb79739566)] (by rfl)
  have h3 := step h2 [(15,0x2ecc2892160f29f32ddb1023fc7f0b4ccab),(15,0x2144bdbe10461da4689f1fa24d35fd43980)] (by rfl)
  have h4 := step h3 [(15,0x1dee48db131b22ca3d38d1034a9c2c47531),(15,0xcfb7d7c63941068cfff6db9a1baa7f850b)] (by rfl)
  have h5 := step h4 [(15,0x47e8f885a40e3aed6b1483a7aa30aca90a5),(15,0x2ba8cfcb8635b4bd203dc11eba89ec6b693)] (by rfl)
  have h6 := step h5 [(15,0x17171757377777476f5f5f71484cccc9cce),(4,0x2)] (by rfl)
  refine ep (n:=139) (a:=8) (b:=5) (c:=3) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by simpa [sumK, lastY] using h6) fun q hq hd => ?_
  have hqe := pm1 (p1:=139) (e1:=1) (by norm_num) hq (by rw [show 139^1=139 by norm_num]; exact hd); subst hqe
  exact cfb (u:=0x1) (v:=0x3ffffffffffffffffffffffffffffffff8c) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by simpa [sumK, lastY] using h1) (by rfl)

private lemma p_141 : ∃ p : (ZMod 2)[X], p.natDegree = 141 ∧ p.support.card = 5 ∧ Irreducible p := by
  have h0 : sqK (mkM 141) 10 4 1 141 0 2 = 2 := rfl
  have h1 := step h0 [(3,0x100)] (by rfl)
  have h2 := step h1 [(12,0x17d2585c988787137215172247feb199a32b),(15,0xfb49bbc89df424132891b784e7e422d4623)] (by rfl)
  have h3 := step h2 [(15,0x1279f47cda3b2ad8213a4e3acac05096f9c0),(2,0xf78bda0fe8d6004e46cdd575522285fc05a)] (by rfl)
  have h4 := step h3 [(13,0x1d859b41099bb8bb5aa19543b13e2ae1d8bc),(15,0x18bf0f584e1f5454a1016c619395c6afe937)] (by rfl)
  have h5 := step h4 [(15,0x185ecd476cf9f05bd6196f7362928cdedb2),(15,0xc1279bcbd2cc3c0c363db5788499aa0d366)] (by rfl)
  have h6 := step h5 [(15,0x19ccb9676caa1dd873666b77bf257349f98d),(15,0x1701c678514e6bf19c97323eaa38ed8b0221)] (by rfl)
  have h7 := step h6 [(6,0x2)] (by rfl)
  refine ep (n:=141) (a:=10) (b:=4) (c:=1) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by simpa [sumK, lastY] using h7) fun q hq hd => ?_
  rcases pm2 (p1:=3) (e1:=1) (p2:=47) (e2:=1) (by norm_num) (by norm_num) hq (by rw [show 3^1*47^1=141 by norm_num]; exact hd) with rfl|rfl
  · exact cfb (u:=0x3b2f9ee56117dd69d7a7c9a6313f5a53a27) (v:=0x97689f8d2b2bcd90457a0108864cae2beb9) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by simpa [sumK, lastY] using h3) (by rfl)
  · exact cfb (u:=0x3d) (v:=0x7af5ebd7af5ebd7af5ebd7af5ebd7af5e4b) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by simpa [sumK, lastY] using h1) (by rfl)

private lemma p_143 : ∃ p : (ZMod 2)[X], p.natDegree = 143 ∧ p.support.card = 5 ∧ Irreducible p := by
  have h0 : sqK (mkM 143) 5 3 2 143 0 2 = 2 := rfl
  have h1 := step h0 [(11,0x115440114514401154400000000000)] (by rfl)
  have h2 := step h1 [(2,0x1e114400005a111e4b0f1e14e2a9f9554412)] (by rfl)
  have h3 := step h2 [(2,0x26900c3fa9f307e0fdf2a345eef140b1e1ab),(15,0x723940acd0bfd66e7ffbce9337781bdded2b)] (by rfl)
  have h4 := step h3 [(15,0x4695e2addff6258d53ae398ab3b96353c102),(15,0x377d2d5cee614a0e97f14a90f78320de868f)] (by rfl)
  have h5 := step h4 [(15,0x76969c927c2495a0356f8ac4291984f45745),(15,0x1fca37a3800570d56fe448dc2d66b2d8c48a)] (by rfl)
  have h6 := step h5 [(15,0x1740c21d978f433306433bb6eba8fd22d2f2),(15,0x59b3989e6cdc450c847bb822a97ae5ff473c)] (by rfl)
  have h7 := step h6 [(15,0xaf97e975fa0372c1f9cd1039d66e2f5b90),(8,0x2)] (by rfl)
  refine ep (n:=143) (a:=5) (b:=3) (c:=2) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by simpa [sumK, lastY] using h7) fun q hq hd => ?_
  rcases pm2 (p1:=11) (e1:=1) (p2:=13) (e2:=1) (by norm_num) (by norm_num) hq (by rw [show 11^1*13^1=143 by norm_num]; exact hd) with rfl|rfl
  · exact cfb (u:=0x10cde0f4b881f46bbedac093114e6d7ea7d) (v:=0xc96ba1f062c86c76ec379614757d9212afc) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by simpa [sumK, lastY] using h2) (by rfl)
  · exact cfb (u:=0x30feaf8efb54b8c8a6141c9564631) (v:=0x199f4031ffc663ea2195c1a7a338c63ad4ae) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by simpa [sumK, lastY] using h1) (by rfl)

private lemma p_145 : ∃ p : (ZMod 2)[X], p.natDegree = 145 ∧ p.support.card = 5 ∧ Irreducible p := by
  have h0 : sqK (mkM 145) 6 5 1 145 0 2 = 2 := rfl
  have h1 := step h0 [(5,0x100000000)] (by rfl)
  have h2 := step h1 [(10,0xfc45974965b23a925c11f0bafd8c65e7587f),(14,0x1abc50a81acee10c4d3ca89226e2b75b791b1)] (by rfl)
  have h3 := step h2 [(1,0x7adcbb6888ae74692d32a4af749a3a160825),(15,0x899efb4382719fc50ea6deb5586cb50a762d)] (by rfl)
  have h4 := step h3 [(15,0xcb2f6a4022120332fd7d04675ba9774e5413),(15,0x141064c874151ee21ad83ac91ab3c9e15edcc)] (by rfl)
  have h5 := step h4 [(15,0x3895f6aa6c9939122b3de6bca5100f0d16db),(15,0x86b6c5fe1df464c78b461b412f668eaf5e82)] (by rfl)
  have h6 := step h5 [(15,0x15b4d5a40e592e00627ecf8a5249df4fe3d5d),(15,0x115787b8206bc7613c70e2074d7afff37200c)] (by rfl)
  have h7 := step h6 [(10,0x2)] (by rfl)
  refine ep (n:=145) (a:=6) (b:=5) (c:=1) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by simpa [sumK, lastY] using h7) fun q hq hd => ?_
  rcases pm2 (p1:=5) (e1:=1) (p2:=29) (e2:=1) (by norm_num) (by norm_num) hq (by rw [show 5^1*29^1=145 by norm_num]; exact hd) with rfl|rfl
  · exact cfb (u:=0x819d399536fe0bb8122f198a1a5329b08b5) (v:=0x1d80a907a99da46c5674f17d92e82e92a04a) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by simpa [sumK, lastY] using h2) (by rfl)
  · exact cfb (u:=0xbd061933) (v:=0x17a0c3264f41864c9e830c993d0619327a0fa) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by simpa [sumK, lastY] using h1) (by rfl)

private lemma p_147 : ∃ p : (ZMod 2)[X], p.natDegree = 147 ∧ p.support.card = 5 ∧ Irreducible p := by
  have h0 : sqK (mkM 147) 11 4 2 147 0 2 = 2 := rfl
  have h1 := step h0 [(15,0x440d4bfb164c5851dc328e7462ae02d23b158),(6,0x4812931cb628e4722bb22eccfd33e930f270d)] (by rfl)
  have h2 := step h1 [(9,0x777a4a5afb6f17d970a242d619a6ae03076c7),(15,0x39496609e160a8fe79ae7a1908b1e616b8dce)] (by rfl)
  have h3 := step h2 [(4,0x3dff90cf3ba5425b931710a2f30ef63c4b002)] (by rfl)
  have h4 := step h3 [(11,0x60fa511418bcda2cc97fbe9b6c5daa67a92e9),(15,0x38c17c639bb19dc116d7018e365deb33240c4)] (by rfl)
  have h5 := step h4 [(15,0x2585b5abac10abe6d369e1c918dba65b32633),(15,0x6b4f80eddf1a3d3154179a814fd727914466c)] (by rfl)
  have h6 := step h5 [(15,0x7b0ce85081ddf7e01796ee685fde6341b32a0),(15,0x4b38133267bc55a5e5bd57b9f67f52acad4e3)] (by rfl)
  have h7 := step h6 [(12,0x2)] (by rfl)
  refine ep (n:=147) (a:=11) (b:=4) (c:=2) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by simpa [sumK, lastY] using h7) fun q hq hd => ?_
  rcases pm2 (p1:=3) (e1:=1) (p2:=7) (e2:=2) (by norm_num) (by norm_num) hq (by rw [show 3^1*7^2=147 by norm_num]; exact hd) with rfl|rfl
  · exact cfb (u:=0x1fd356ac8a69c5073cb6908d3901546f02945) (v:=0x46b5bf31fd6b4529740baed34b71dd2be89f9) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by simpa [sumK, lastY] using h3) (by rfl)
  · exact cfb (u:=0x25588f09e0766978ad5f07bdfda4d69b402ff) (v:=0x42fcb65729a20617a567a884e29126d8cc276) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by simpa [sumK, lastY] using h1) (by rfl)

private lemma p_149 : ∃ p : (ZMod 2)[X], p.natDegree = 149 ∧ p.support.card = 5 ∧ Irreducible p := by
  have h0 : sqK (mkM 149) 10 9 7 149 0 2 = 2 := rfl
  have h1 := step h0 [(1,0x4)] (by rfl)
  have h2 := step h1 [(14,0x18c62b042542c45b9d53059682729a25c8570e),(15,0x4fea2630085025006a2d600a9a88c916e065)] (by rfl)
  have h3 := step h2 [(15,0x45e9c72902993b27cbb3172a6888e7d4fbef9),(15,0x2e2b681bfe47bff99b52ffc1e300be6590952)] (by rfl)
  have h4 := step h3 [(15,0x146a5fcc5fbf9f9f1cf3a18f7b783ee9eca621),(15,0x28c253a522e71f8fe5398075e5f159d4856a7)] (by rfl)
  have h5 := step h4 [(15,0x1402f3395fb24ca183906494a8f989254cfac4),(15,0x103a0fb8258e71db57771630b70a0b0c82a277)] (by rfl)
  have h6 := step h5 [(15,0x1b57c9a6a2b89bb784cb7d7e70fbf6b0f8bae4),(14,0x2)] (by rfl)
  refine ep (n:=149) (a:=10) (b:=9) (c:=7) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by simpa [sumK, lastY] using h6) fun q hq hd => ?_
  have hqe := pm1 (p1:=149) (e1:=1) (by norm_num) hq (by rw [show 149^1=149 by norm_num]; exact hd); subst hqe
  exact cfb (u:=0x1) (v:=0xffffffffffffffffffffffffffffffffffec0) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by simpa [sumK, lastY] using h1) (by rfl)

private lemma p_151 : ∃ p : (ZMod 2)[X], p.natDegree = 151 ∧ p.support.card = 5 ∧ Irreducible p := by
  have h0 : sqK (mkM 151) 3 2 1 151 0 2 = 2 := rfl
  have h1 := step h0 [(1,0x4)] (by rfl)
  have h2 := step h1 [(14,0x1e1e00000000000110010fe01fe000001e1e),(15,0x761c487f8c3816af030a51dc9c4ecd29fad9c9)] (by rfl)
  have h3 := step h2 [(15,0x67e91cfb23a5c1dab3fa29dee8c28e1d07ac69),(15,0x639b36cbc38814da4cdfe6fa1678afabfc7c41)] (by rfl)
  have h4 := step h3 [(15,0x21397aec30f966e34c5e7ef68ff01c0558a1d9),(15,0x474ade7ac9d894f31abcc9e6c080bb4118dba6)] (by rfl)
  have h5 := step h4 [(15,0x7ce869b03f9a409653f90df9552c02d346e13f),(15,0x656e218779b29566f156cf6833db06065f832f)] (by rfl)
  have h6 := step h5 [(15,0x946a881a9126e713f1216f3ad78465d5ed3a6),(15,0x7ffffffffffffffffff0000000000000000007)] (by rfl)
  have h7 := step h6 [(1,0x2)] (by rfl)
  refine ep (n:=151) (a:=3) (b:=2) (c:=1) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by simpa [sumK, lastY] using h7) fun q hq hd => ?_
  have hqe := pm1 (p1:=151) (e1:=1) (by norm_num) hq (by rw [show 151^1=151 by norm_num]; exact hd); subst hqe
  exact cfb (u:=0x1) (v:=0x3ffffffffffffffffffffffffffffffffffffd) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by simpa [sumK, lastY] using h1) (by rfl)

private lemma p_153 : ∃ p : (ZMod 2)[X], p.natDegree = 153 ∧ p.support.card = 5 ∧ Irreducible p := by
  have h0 : sqK (mkM 153) 6 5 3 153 0 2 = 2 := rfl
  have h1 := step h0 [(9,0xe5c520000000000000)] (by rfl)
  have h2 := step h1 [(6,0x12b336b4c57fadd70607789eaec91072a4d5eab),(15,0xcbc9a184496b2268325ff455bce62db9b52b69)] (by rfl)
  have h3 := step h2 [(15,0xffb149c9195c15fced4ab5d248dc0eefbd0591),(6,0x651a99ba353240d83a147ab2b5a0bfa5b5d8a0)] (by rfl)
  have h4 := step h3 [(9,0x2bbdae38fa23d2285e79dc88c312e0db885d0),(15,0x150a36adb04dd91c65103df1adf2e872751c146)] (by rfl)
  have h5 := step h4 [(15,0x1324f38489f0d66a7624a74d81c8436173391d2),(15,0xe4feaf901e994193f23b09513dc5d5fae926e0)] (by rfl)
  have h6 := step h5 [(15,0xf619bc3557d5a004583f93aed4b1cfc4adc08a),(15,0xdbfa59c289e568fd929f6a161a2853c7d295e5)] (by rfl)
  have h7 := step h6 [(15,0xdb6db7df7db6db75d75fffff9e79edb6de79f3),(3,0x2)] (by rfl)
  refine ep (n:=153) (a:=6) (b:=5) (c:=3) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by simpa [sumK, lastY] using h7) fun q hq hd => ?_
  rcases pm2 (p1:=3) (e1:=2) (p2:=17) (e2:=1) (by norm_num) (by norm_num) hq (by rw [show 3^2*17^1=153 by norm_num]; exact hd) with rfl|rfl
  · exact cfb (u:=0x1f483c4897fa18171512bce9a040019b0dc05b) (v:=0xa37dee9be8a8ccbd70aeeca3ba5ddb38350fc1) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by simpa [sumK, lastY] using h3) (by rfl)
  · exact cfb (u:=0x716f66f890f0684c35) (v:=0x10857e9e8e47684caf41f278078051ab218533e) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by simpa [sumK, lastY] using h1) (by rfl)

private lemma p_155 : ∃ p : (ZMod 2)[X], p.natDegree = 155 ∧ p.support.card = 5 ∧ Irreducible p := by
  have h0 : sqK (mkM 155) 7 5 4 155 0 2 = 2 := rfl
  have h1 := step h0 [(5,0x100000000)] (by rfl)
  have h2 := step h1 [(10,0x32d3fe43775dfa0a03b256983108afeede3b57a),(15,0x68517e45807bea4f4198d81e8fe238338d1d837)] (by rfl)
  have h3 := step h2 [(1,0x75834365c53b625ac0469671211b7a49353ab8a)] (by rfl)
  have h4 := step h3 [(14,0x53cac2d7590b968f522de7101e0899777d1a0f4),(15,0x83745e00ebade3bfd7445cbd431348a6379b15)] (by rfl)
  have h5 := step h4 [(15,0x12a935946b02bed351f7569fcb919393cc325c4),(15,0x1a4235306de2a02d4045ba0a121d9d4d7736009)] (by rfl)
  have h6 := step h5 [(15,0x1df9cdade080214c55a192791f9eabb5135a355),(15,0x3f0d410fa489324d48353edc36ec977cfc60ddf)] (by rfl)
  have h7 := step h6 [(15,0x2912aa4a7eee56653d05b8e0609ae2445568dd9),(15,0x44444555d99988c440333364aa9852ae69cd32a)] (by rfl)
  have h8 := step h7 [(5,0x2)] (by rfl)
  refine ep (n:=155) (a:=7) (b:=5) (c:=4) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by simpa [sumK, lastY] using h8) fun q hq hd => ?_
  rcases pm2 (p1:=5) (e1:=1) (p2:=31) (e2:=1) (by norm_num) (by norm_num) hq (by rw [show 5^1*31^1=155 by norm_num]; exact hd) with rfl|rfl
  · exact cfb (u:=0x3ba36e626c7ac8a36b42b5c99fe72dcb15ad0b9) (v:=0x43f537f03f39705fe42f9b68de7a89366098561) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by simpa [sumK, lastY] using h3) (by rfl)
  · exact cfb (u:=0x64b972e5) (v:=0x325cb972e4b972e5c972e5cb92e5cb9725cb94a) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by simpa [sumK, lastY] using h1) (by rfl)

private lemma p_157 : ∃ p : (ZMod 2)[X], p.natDegree = 157 ∧ p.support.card = 5 ∧ Irreducible p := by
  have h0 : sqK (mkM 157) 6 5 2 157 0 2 = 2 := rfl
  have h1 := step h0 [(1,0x4)] (by rfl)
  have h2 := step h1 [(14,0x1283c4299276f2a4a1abdfa8a7f38e8dc22fc211),(15,0xde25b975f81cce6ba16818fd8b0c2a0255a70d0)] (by rfl)
  have h3 := step h2 [(15,0x1925909a2b0ed067ad00a60b17f74154e583ba81),(15,0x1e8e22a4969c089fc71d2d0b36c04e2035956324)] (by rfl)
  have h4 := step h3 [(15,0xa5da47cea51fcdf9acebd2e54b1281e2a044d67),(15,0x7e6e369a83f450fc241d18b63a870b1ee5856a7)] (by rfl)
  have h5 := step h4 [(15,0x1b97c9e92cfbb3b354db2783bc2cb0ed446cb86e),(15,0x1ac44c408eacd6465da3bdc64cfe491688a9ede2)] (by rfl)
  have h6 := step h5 [(15,0x7842e69fbb261a8f06a27ebe95e2b687a05b52b),(15,0xf49b9043775837fc37886701137cc0705a53833)] (by rfl)
  have h7 := step h6 [(7,0x2)] (by rfl)
  refine ep (n:=157) (a:=6) (b:=5) (c:=2) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by simpa [sumK, lastY] using h7) fun q hq hd => ?_
  have hqe := pm1 (p1:=157) (e1:=1) (by norm_num) hq (by rw [show 157^1=157 by norm_num]; exact hd); subst hqe
  exact cfb (u:=0x1) (v:=0xfffffffffffffffffffffffffffffffffffffee) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by simpa [sumK, lastY] using h1) (by rfl)

private lemma p_159 : ∃ p : (ZMod 2)[X], p.natDegree = 159 ∧ p.support.card = 5 ∧ Irreducible p := by
  have h0 : sqK (mkM 159) 8 7 4 159 0 2 = 2 := rfl
  have h1 := step h0 [(3,0x100)] (by rfl)
  have h2 := step h1 [(12,0x5186174b7895eba1f6a9ad1e0ab3ac1aa3fc88e3),(15,0x14310c628126910d50b9336be68ad087a2e3bce)] (by rfl)
  have h3 := step h2 [(15,0x265cefcab9b21aa5b581314ad8be33f1d25a8ee),(8,0x358da6407e68dcc67e48bb680340c98f36ce77b5)] (by rfl)
  have h4 := step h3 [(7,0x60609aa1f1c95279563fff8bedd7c6266b2a3cc8),(15,0x28b319b3e8c1b3f13c78c9d67303b20468430bbc)] (by rfl)
  have h5 := step h4 [(15,0x58a318887cddcae262171d1fddac6955d1b5d3e6),(15,0x51c46511a09eb0cc0dae00e4b09b577aa88dbfed)] (by rfl)
  have h6 := step h5 [(15,0x3ead908fb1fd63b5c00de6b60ee45f111b0d73f0),(15,0x39576ff072446859b043b5e1d226e8b02a26593b)] (by rfl)
  have h7 := step h6 [(15,0x1231a513cf7aa1126f7937edff2fc696bf396ec4),(9,0x2)] (by rfl)
  refine ep (n:=159) (a:=8) (b:=7) (c:=4) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by simpa [sumK, lastY] using h7) fun q hq hd => ?_
  rcases pm2 (p1:=3) (e1:=1) (p2:=53) (e2:=1) (by norm_num) (by norm_num) hq (by rw [show 3^1*53^1=159 by norm_num]; exact hd) with rfl|rfl
  · exact cfb (u:=0xeb76727bf0b368d21eb5465d0775990a0396bbe) (v:=0x2b9c9d01cc9ede15cdcf7f2a3fc5cbb284ee1579) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by simpa [sumK, lastY] using h3) (by rfl)
  · exact cfb (u:=0xdf) (v:=0x6f5ebd7af5ebd7af5ebd7af5ebd7af5ebd7af557) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by simpa [sumK, lastY] using h1) (by rfl)

private lemma p_161 : ∃ p : (ZMod 2)[X], p.natDegree = 161 ∧ p.support.card = 5 ∧ Irreducible p := by
  have h0 : sqK (mkM 161) 6 3 2 161 0 2 = 2 := rfl
  have h1 := step h0 [(7,0x100000000000000000000000000000000)] (by rfl)
  have h2 := step h1 [(8,0x81d0f9d946100237292c2a7b1e77c3432de0e2e5),(8,0xafe6c414364919cb894d7c7dcf897aa1022f198c)] (by rfl)
  have h3 := step h2 [(7,0x347647353b7ff04d0a890c166279cc88d1d7d84a),(15,0xb5b39e1b3a7068373ec332a49148464e416b1329)] (by rfl)
  have h4 := step h3 [(15,0x1b0846cfa85f1736b76a097abd0fdb2b27f1b552d),(15,0x138dadbcda5f271581534e85ddedd8ace184f4f5f)] (by rfl)
  have h5 := step h4 [(15,0x1f46f5690b425536cfa3527a7bcd31001a64ae5b1),(15,0x121e8d13e0710520bd01f992575fd4f01bf8492ce)] (by rfl)
  have h6 := step h5 [(15,0x1ee4ecbd23a8c63359894f6389048d6af766bd7fa),(15,0x8e20294bc0eeb878143fc11cfae361dd3d470c2c)] (by rfl)
  have h7 := step h6 [(15,0x1716e9254048c182ebffd79469b6e8a3df8ba3a82),(11,0x2)] (by rfl)
  refine ep (n:=161) (a:=6) (b:=3) (c:=2) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by simpa [sumK, lastY] using h7) fun q hq hd => ?_
  rcases pm2 (p1:=7) (e1:=1) (p2:=23) (e2:=1) (by norm_num) (by norm_num) hq (by rw [show 7^1*23^1=161 by norm_num]; exact hd) with rfl|rfl
  · exact cfb (u:=0x25b4316abc96e7728fca327e35bc5831f6b70f99) (v:=0xb6c96e354b7f831b522422753f4bbe18e7b3e2be) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by simpa [sumK, lastY] using h2) (by rfl)
  · exact cfb (u:=0x8f8b09a20bcf42ae22563dbbcb0c121f) (v:=0x11f161344179e855c44ac7b779618243c3e2c26ad) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by simpa [sumK, lastY] using h1) (by rfl)

private lemma p_163 : ∃ p : (ZMod 2)[X], p.natDegree = 163 ∧ p.support.card = 5 ∧ Irreducible p := by
  have h0 : sqK (mkM 163) 7 6 3 163 0 2 = 2 := rfl
  have h1 := step h0 [(1,0x4)] (by rfl)
  have h2 := step h1 [(14,0x35058e4b6511801444b91adef6d9ca2f21a12aba2),(15,0x5b2008ea6f9957138ac0ccfd62402f13face56e0b)] (by rfl)
  have h3 := step h2 [(15,0x7f1f981e8dd82d13e22410f09fdb2235cbba710ab),(15,0x1f9b728466c3ef0063c3fb8ffd8ce525b2d01d0af)] (by rfl)
  have h4 := step h3 [(15,0x546447a7421b3d38f7f3deab444378ad96045847a),(15,0x39c7bd8554b5de12c97ca1ddbce388bdd28b113fc)] (by rfl)
  have h5 := step h4 [(15,0x7035c1a5ac4c7c249b4154359acd6a79e85514508),(15,0x1dab3e37f759fec96ba70162126e5f5b8fc2b6e8a)] (by rfl)
  have h6 := step h5 [(15,0x61890f7908bfe180ba2659432930470eb8f41819a),(15,0x22224c19df9dc0379038fb88ba49584a96ce419f1)] (by rfl)
  have h7 := step h6 [(13,0x2)] (by rfl)
  refine ep (n:=163) (a:=7) (b:=6) (c:=3) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by simpa [sumK, lastY] using h7) fun q hq hd => ?_
  have hqe := pm1 (p1:=163) (e1:=1) (by norm_num) hq (by rw [show 163^1=163 by norm_num]; exact hd); subst hqe
  exact cfb (u:=0x1) (v:=0x3ffffffffffffffffffffffffffffffffffffffdc) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by simpa [sumK, lastY] using h1) (by rfl)

private lemma p_165 : ∃ p : (ZMod 2)[X], p.natDegree = 165 ∧ p.support.card = 5 ∧ Irreducible p := by
  have h0 : sqK (mkM 165) 9 8 3 165 0 2 = 2 := rfl
  have h1 := step h0 [(15,0x1ac2d72ea869805ccdc3e44dc35b14cfa8774a58f0)] (by rfl)
  have h2 := step h1 [(15,0x17417fae255c7a922feb0302d6ecf24a9aaa227230),(3,0xae4cb502e5d5dd204325c789a7c7b9e20b7911fb7)] (by rfl)
  have h3 := step h2 [(12,0x1b49f7a55b832545ab9e7bbfdce98a6d41d95dde42),(10,0x119699f4fed6c7780440f854d49282db17e8df00a4)] (by rfl)
  have h4 := step h3 [(5,0x165cd7cf8f9f51fae778e6efed500820cf6f6cabf4),(15,0x1daec824e256e60a50e68d9f851f6ba9844ce6cf2)] (by rfl)
  have h5 := step h4 [(15,0x194f543e737a35469234c5333de7fc061179f7fcba),(15,0x8c5653a9f8d47b805b1af10f1905abe7ccdb3336e)] (by rfl)
  have h6 := step h5 [(15,0x11e0d15ebc0e900f513cc4ea4da131620686b06bbd),(15,0x16ecebbe574213f469030c95f13ee400993d7b5c01)] (by rfl)
  have h7 := step h6 [(15,0x7726e02aa2a8e973cefd591979f24544802be4009),(15,0x2)] (by rfl)
  refine ep (n:=165) (a:=9) (b:=8) (c:=3) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by simpa [sumK, lastY] using h7) fun q hq hd => ?_
  rcases pm3 (p1:=3) (e1:=1) (p2:=5) (e2:=1) (p3:=11) (e3:=1) (by norm_num) (by norm_num) (by norm_num) hq (by rw [show 3^1*5^1*11^1=165 by norm_num]; exact hd) with rfl|rfl|rfl
  · exact cfb (u:=0x89f34d4527ca84c4250ecb7ab614752439e5a6299) (v:=0x10a724fca9f4c17a73064f76c9c2c7300e9eacb718) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by simpa [sumK, lastY] using h3) (by rfl)
  · exact cfb (u:=0x7356c378b5d1a4d2fc3d0d21e20139d04add3c8b9) (v:=0x1b1ae00729b0445fb4b36b2278b7e940a097b135b0) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by simpa [sumK, lastY] using h2) (by rfl)
  · exact cfb (u:=0x3881a33f32e23825517da225e27ef23c2d2cefb05) (v:=0x5094da8171dddbd2fc18a04f5e116d612d1961706) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by simpa [sumK, lastY] using h1) (by rfl)

private lemma p_167 : ∃ p : (ZMod 2)[X], p.natDegree = 167 ∧ p.support.card = 5 ∧ Irreducible p := by
  have h0 : sqK (mkM 167) 6 4 2 167 0 2 = 2 := rfl
  have h1 := step h0 [(1,0x4)] (by rfl)
  have h2 := step h1 [(14,0x100000000000444444446c4444541010100a82aaa0),(15,0x191c2664d8d303bb19a7a571c19e06bf6fcb8fa0df)] (by rfl)
  have h3 := step h2 [(15,0x741dcc3f07e5c24e4a42353f7b43faf871f339b083),(15,0x566a19cb4bd65ff87cf85860b7a27329a347096fa7)] (by rfl)
  have h4 := step h3 [(15,0x7f88e8597e17bcce9f65a596b921bee176ea44720d),(15,0x49e38f91afe4b1df37e3bf13a884fc61107d02871f)] (by rfl)
  have h5 := step h4 [(15,0x7da396e181443b3aee937b729372b4fd9a6da65274),(15,0x1f32302c98212d194c262f7f0a4e33eb6d07057c26)] (by rfl)
  have h6 := step h5 [(15,0x1203725ac6c07db9bcf2b3571567cf0c5066eace45),(15,0x84cc944c89ffa7712d9c56b6b1524cf6f45c37c0d)] (by rfl)
  have h7 := step h6 [(15,0x169696969695555555555555555555540000000009),(2,0x2)] (by rfl)
  refine ep (n:=167) (a:=6) (b:=4) (c:=2) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by simpa [sumK, lastY] using h7) fun q hq hd => ?_
  have hqe := pm1 (p1:=167) (e1:=1) (by norm_num) hq (by rw [show 167^1=167 by norm_num]; exact hd); subst hqe
  exact cfb (u:=0x1) (v:=0x3fffffffffffffffffffffffffffffffffffffffe6) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by simpa [sumK, lastY] using h1) (by rfl)

private lemma p_169 : ∃ p : (ZMod 2)[X], p.natDegree = 169 ∧ p.support.card = 5 ∧ Irreducible p := by
  have h0 : sqK (mkM 169) 8 6 5 169 0 2 = 2 := rfl
  have h1 := step h0 [(13,0x1b08045004000f5800501b5804000b0804500f080)] (by rfl)
  have h2 := step h1 [(2,0x408736f5aa525c3ac2018e96824def8c655e6daa00),(15,0xac828bbb41d09610e0f6b5f225109027b58283e777)] (by rfl)
  have h3 := step h2 [(15,0x1069f4ea868ee71081030362b3c2b031b3c30314c69),(15,0x1d38f9a8a684d613853203c4962ce18be208236107b)] (by rfl)
  have h4 := step h3 [(15,0x180c0f4efed60b796abb943dd99bd3525950692dd3),(15,0x134b3b8387170231de383d8b8d9ac2b9e829c1199f)] (by rfl)
  have h5 := step h4 [(15,0x1c9648a824daa018645cb431ff31a3cd49b1a94e399),(15,0x8042ff49c80c0663f74ef04a59afac135bd04238d8)] (by rfl)
  have h6 := step h5 [(15,0x1a5e54060247289ae6ac9f28d0cb166a39fece58884),(15,0x1f0ab1a0adde1493a31ee4e81f5ffb57c88d687b0f4)] (by rfl)
  have h7 := step h6 [(15,0x16921d4ef23d647f99b4c5a480ff33d656452ffc84f),(4,0x2)] (by rfl)
  refine ep (n:=169) (a:=8) (b:=6) (c:=5) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by simpa [sumK, lastY] using h7) fun q hq hd => ?_
  have hqe := pm1 (p1:=13) (e1:=2) (by norm_num) hq (by rw [show 13^2=169 by norm_num]; exact hd); subst hqe
  exact cfb (u:=0x37054f61729a69a50d6848ff75c8715ec48c0fc9) (v:=0x43bac4906544b123fc7889eb7d5edcfbf4e53073d4) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by simpa [sumK, lastY] using h1) (by rfl)

private lemma p_171 : ∃ p : (ZMod 2)[X], p.natDegree = 171 ∧ p.support.card = 5 ∧ Irreducible p := by
  have h0 : sqK (mkM 171) 6 5 2 171 0 2 = 2 := rfl
  have h1 := step h0 [(9,0x400000000000000000000000000000000000003e128)] (by rfl)
  have h2 := step h1 [(6,0x31ef6b0f7f3a773620558a10183e0caca0558a2e08d),(15,0x247829d1fdb2aea8c0e99d5dfcf8ae10ae6397dcabb)] (by rfl)
  have h3 := step h2 [(15,0x52d1f9db7dbca59dd9df79991b57eda1a0aebbfbd13),(12,0x4490b45da4691324c6670d501f260869eb737ed3098)] (by rfl)
  have h4 := step h3 [(3,0x6a5b90d46b44b6320317b630ff46804211aab7d581a),(15,0x24fd683727ff1bfea031c7e62e3ba50f0261d251e6f)] (by rfl)
  have h5 := step h4 [(15,0x7b12607c35ab07c97d6fb686419650be2747b4794fe),(15,0x1d080d360afeb50af59cf57c112b58384299f9d9b16)] (by rfl)
  have h6 := step h5 [(15,0x6978c7ed4f256e9b983a65f39ecf0dc4b08fac292c3),(15,0x40d1e618e8152c6c89e059e57fcca9a356a69a17246)] (by rfl)
  have h7 := step h6 [(15,0x2baf4c03801324c594e02aa84fe060da7444a34691e),(15,0x72e7f0dc37b7a7690b939c00477e482a751f73d74aa)] (by rfl)
  have h8 := step h7 [(6,0x2)] (by rfl)
  refine ep (n:=171) (a:=6) (b:=5) (c:=2) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by simpa [sumK, lastY] using h8) fun q hq hd => ?_
  rcases pm2 (p1:=3) (e1:=2) (p2:=19) (e2:=1) (by norm_num) (by norm_num) hq (by rw [show 3^2*19^1=171 by norm_num]; exact hd) with rfl|rfl
  · exact cfb (u:=0x29f4afff61baf85653c5548b9d4cd0adf530c3c20e1) (v:=0x563313ffa21a52d47e91148fe5bc5f71499130cec3a) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by simpa [sumK, lastY] using h3) (by rfl)
  · exact cfb (u:=0x213cd02ac6e9d3f8b14b7e271f8fbeb5c963e49cf49) (v:=0x4279a0558dd3a7f16296fc4e3f1f7d6b92c7c90621e) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by simpa [sumK, lastY] using h1) (by rfl)

private lemma p_173 : ∃ p : (ZMod 2)[X], p.natDegree = 173 ∧ p.support.card = 5 ∧ Irreducible p := by
  have h0 : sqK (mkM 173) 8 5 2 173 0 2 = 2 := rfl
  have h1 := step h0 [(1,0x4)] (by rfl)
  have h2 := step h1 [(14,0x6077afaae862c26ebe5943caa12150c14479e7341fa),(15,0x15f0f4d2e02c3d2b98ed070db953993a18f8f58cbf87)] (by rfl)
  have h3 := step h2 [(15,0x7ae4542fe9647bbe700cb32ec14471cf599a7a2ca11),(15,0x8c7ee07b249d71a999d211b0088c2a49a674dfb2249)] (by rfl)
  have h4 := step h3 [(15,0xd88a5cf1660438d7c19a5704913b0e715f6d37e67ab),(15,0x12bea4900724f771ca2eb5cf0babcb6bea15ce2014a3)] (by rfl)
  have h5 := step h4 [(15,0x1b00ebc0ac676f12e43b6fdf0aab6cdfb87cf4c3fa0b),(15,0x1a90a89d92298d1b5c0c1dbf34b6f3929524431bff3)] (by rfl)
  have h6 := step h5 [(15,0x13a4b894decea6483d8287cdd320ffa623124233da9f),(15,0xd38b856745251f492446ac7662632b5143ed523a5e4)] (by rfl)
  have h7 := step h6 [(15,0x49ec576d979d0378a9169dab7de7850ce114d27a292),(8,0x2)] (by rfl)
  refine ep (n:=173) (a:=8) (b:=5) (c:=2) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by simpa [sumK, lastY] using h7) fun q hq hd => ?_
  have hqe := pm1 (p1:=173) (e1:=1) (by norm_num) hq (by rw [show 173^1=173 by norm_num]; exact hd); subst hqe
  exact cfb (u:=0x1) (v:=0xfffffffffffffffffffffffffffffffffffffffff8e) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by simpa [sumK, lastY] using h1) (by rfl)

private lemma p_175 : ∃ p : (ZMod 2)[X], p.natDegree = 175 ∧ p.support.card = 5 ∧ Irreducible p := by
  have h0 : sqK (mkM 175) 6 4 2 175 0 2 = 2 := rfl
  have h1 := step h0 [(15,0xaa280000002800000028000000280000aa0000),(10,0x28d6c2d09dcb904d4b46b530889a80dc97c2c37472a0)] (by rfl)
  have h2 := step h1 [(5,0x3b0788f25199eba88ec44f881368fc952620d278237b),(5,0xd599bc9897e8a804868db1a33602f27277ca86430d5)] (by rfl)
  have h3 := step h2 [(10,0x1ae0de67d92e2069b23aecd8c1f4082dfbd8dd83edd0),(15,0x56e0ee302ececa9d0fd1e9a929e027e0c63b9bd7b2ab)] (by rfl)
  have h4 := step h3 [(15,0x2814abc5118f6b7c34192d0ac9a6aa3ac73ecde0619a),(15,0xbf175bfa6b5c2a8c6b2629ec45906ecf22ac5d63f88)] (by rfl)
  have h5 := step h4 [(15,0x7770002177729dd972a0ab1216dc3460a510a9cd6880),(15,0x6aa93c8e43c2b2c74169d33845d4157035010c37eb51)] (by rfl)
  have h6 := step h5 [(15,0x50f4caca3b63178fd5890fe9ff9ba5060fe0775d083e),(15,0x3488dffc29ae2daa3abf5889dbf3e7fc08bc313d83c1)] (by rfl)
  have h7 := step h6 [(15,0xa0e67934aaaaf640008909060a0c5552f973ffd7efa),(10,0x2)] (by rfl)
  refine ep (n:=175) (a:=6) (b:=4) (c:=2) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by simpa [sumK, lastY] using h7) fun q hq hd => ?_
  rcases pm2 (p1:=5) (e1:=2) (p2:=7) (e2:=1) (by norm_num) (by norm_num) hq (by rw [show 5^2*7^1=175 by norm_num]; exact hd) with rfl|rfl
  · exact cfb (u:=0x4848aac5e571407b518cf89fb471905e4e77d6a3d2a) (v:=0x780e1a5f531fc52f99b1e4f0f2393942e23ab6050d3d) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by simpa [sumK, lastY] using h2) (by rfl)
  · exact cfb (u:=0xb20b055a45cffab37847dcb64cc32c53133f267b387) (v:=0x250aec1edb1d2c9af0e619ac66aa4241e6d0c88eee05) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by simpa [sumK, lastY] using h1) (by rfl)

private lemma p_177 : ∃ p : (ZMod 2)[X], p.natDegree = 177 ∧ p.support.card = 5 ∧ Irreducible p := by
  have h0 : sqK (mkM 177) 5 3 2 177 0 2 = 2 := rfl
  have h1 := step h0 [(3,0x100)] (by rfl)
  have h2 := step h1 [(12,0x1168447fd3bae952c2f92ab8af1197aaa812132dab87c),(15,0x14e59439a66f1d669d3a2d0e39f4ed3299a5f858a5146)] (by rfl)
  have h3 := step h2 [(15,0x12ad4fe940223e95d619b6b20fc85745994e62a4a9762),(14,0xa99e20c0c0271318660cdf2e4e7b35dffb061da1c989)] (by rfl)
  have h4 := step h3 [(1,0xfbe722464f41cd1599550e6196d892707733548d9a09),(15,0x12cf379bddcea1476580709fb9656e1d165c330cc8ff8)] (by rfl)
  have h5 := step h4 [(15,0x735af538449ecc0b82b4671856991d77d5896cb8801a),(15,0x1b4932249a7cd6d5bb7b0e93b644780d55e54e840e09f)] (by rfl)
  have h6 := step h5 [(15,0xbdf95259436835b57ee98c88ae563b607a2c5c6f65d3),(15,0xb74780f95f788b5634923f6123633ee9feb788f7fdc5)] (by rfl)
  have h7 := step h6 [(15,0x7bd738e11efb4bb288327caf443659557658f8a99c92),(15,0x1fb350ed6da380090305444150ee80fe87338fa140e19)] (by rfl)
  have h8 := step h7 [(12,0x2)] (by rfl)
  refine ep (n:=177) (a:=5) (b:=3) (c:=2) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by simpa [sumK, lastY] using h8) fun q hq hd => ?_
  rcases pm2 (p1:=3) (e1:=1) (p2:=59) (e2:=1) (by norm_num) (by norm_num) hq (by rw [show 3^1*59^1=177 by norm_num]; exact hd) with rfl|rfl
  · exact cfb (u:=0x12266efd187d231ac145982ad388ecf67d235f9b2a0d) (v:=0x5b0b8f4d7f7a08d53b9fab10672a90d7f60947ce84d0) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by simpa [sumK, lastY] using h3) (by rfl)
  · exact cfb (u:=0x1f) (v:=0x3e7cf9f3e7cf9f3e7cf9f3e7cf9f3e7cf9f3e7cf9f3d) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by simpa [sumK, lastY] using h1) (by rfl)

private lemma p_179 : ∃ p : (ZMod 2)[X], p.natDegree = 179 ∧ p.support.card = 5 ∧ Irreducible p := by
  have h0 : sqK (mkM 179) 4 2 1 179 0 2 = 2 := rfl
  have h1 := step h0 [(1,0x4)] (by rfl)
  have h2 := step h1 [(14,0x7ba5536710ab5025387903bc38b26ef543dd8b387936a),(15,0x35317d0730cd09c876d6b6576e8d7b29f01700d413843)] (by rfl)
  have h3 := step h2 [(15,0x66685b0ec1ed7782fd75b0b2999aff940a20cd5ecac5b),(15,0x623952f2d439bd046e73fce0653c9a07a44424ecfc96b)] (by rfl)
  have h4 := step h3 [(15,0x1efa2ac1bec98afbc7f8ad5b5a4fae3f0a05745b177bf),(15,0x37533dfdac4e6ec0c92d1a7f56e25b5f97a9342bcb05d)] (by rfl)
  have h5 := step h4 [(15,0x45d423f1dbab0299068e936ac0f1e80c17f428b27c720),(15,0x348c1037573058ae17a721bb51c8eaa1cd5999145d707)] (by rfl)
  have h6 := step h5 [(15,0x23ea812ef4019f86bf2117f5b921b536ddb780910aa9d),(15,0x40ae61d5fd38946f40d838bce36e30dc80114284c9636)] (by rfl)
  have h7 := step h6 [(15,0x54628c3986e6aecd6cd35490bb27c286d56e84996ba0a),(14,0x2)] (by rfl)
  refine ep (n:=179) (a:=4) (b:=2) (c:=1) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by simpa [sumK, lastY] using h7) fun q hq hd => ?_
  have hqe := pm1 (p1:=179) (e1:=1) (by norm_num) hq (by rw [show 179^1=179 by norm_num]; exact hd); subst hqe
  exact cfb (u:=0x1) (v:=0x3fffffffffffffffffffffffffffffffffffffffffff9) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by simpa [sumK, lastY] using h1) (by rfl)

private lemma p_181 : ∃ p : (ZMod 2)[X], p.natDegree = 181 ∧ p.support.card = 5 ∧ Irreducible p := by
  have h0 : sqK (mkM 181) 7 6 1 181 0 2 = 2 := rfl
  have h1 := step h0 [(1,0x4)] (by rfl)
  have h2 := step h1 [(14,0x19f9f5f21341eb8cb2a7fff9279febf4e3a91c72c72a0f),(15,0x130b3ebaea291fe9789e7b964a8f5acedafebd225d43ae)] (by rfl)
  have h3 := step h2 [(15,0xdb37d1e87de7beaee1e28101401365922d37e3fc8d69d),(15,0xdcedf355b433ff25a8b01843d78064a01b0e2918af93)] (by rfl)
  have h4 := step h3 [(15,0x1aba3418d836d99202bb139ad01449d2b4b09bcb7f8c29),(15,0x10ae7c8b95e1a033fdf226d7b68bff2072a4bc8f2e9db5)] (by rfl)
  have h5 := step h4 [(15,0x1a5ddb736c1c32f37aed2a4f7fe870b99018a6bac14874),(15,0x138b688f2f04352bbf3d22feebbbfe3ac45e77fa97e3f3)] (by rfl)
  have h6 := step h5 [(15,0x185a78636dd11e5d30bdabb97722002200ca64fac10a48),(15,0x63b3488b2fe15a2ebc41573d9dd27fa131706bafd1334)] (by rfl)
  have h7 := step h6 [(15,0x1d65effac5ec383a36f6038ecd525fdc178f223bddf5c4),(15,0x492492492492492492492480000000000000000000019)] (by rfl)
  have h8 := step h7 [(1,0x2)] (by rfl)
  refine ep (n:=181) (a:=7) (b:=6) (c:=1) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by simpa [sumK, lastY] using h8) fun q hq hd => ?_
  have hqe := pm1 (p1:=181) (e1:=1) (by norm_num) hq (by rw [show 181^1=181 by norm_num]; exact hd); subst hqe
  exact cfb (u:=0x1) (v:=0xfffffffffffffffffffffffffffffffffffffffffffdf) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by simpa [sumK, lastY] using h1) (by rfl)

private lemma p_183 : ∃ p : (ZMod 2)[X], p.natDegree = 183 ∧ p.support.card = 5 ∧ Irreducible p := by
  have h0 : sqK (mkM 183) 8 7 4 183 0 2 = 2 := rfl
  have h1 := step h0 [(3,0x100)] (by rfl)
  have h2 := step h1 [(12,0x60206ac7e5ace86f7aa4bf2c2c81c0ed96e2ea2b2a861c),(15,0x3331f19496513645e94a49eae22c4d35c0d1d53e0e9b3a)] (by rfl)
  have h3 := step h2 [(15,0xd57adba4cd72441c4fe1b96e8eb7904a2b025b8f03cd7),(15,0x4be13e2c3c9b94313a03c02aa333b3ebc9e1e0fcc96bce)] (by rfl)
  have h4 := step h3 [(1,0x23982e28596177fb153b24b5917ba9783e584e44e50d69)] (by rfl)
  have h5 := step h4 [(14,0x1655648415f2ddaec45f6e5a6deb435b23cced2af073f4),(15,0x10eed44774ea63dc52147aa58cf78273cab10b5bf58b91)] (by rfl)
  have h6 := step h5 [(15,0x4290bdcc81176f89560a080892ba442f6f4746e359a0c3),(15,0x404139afe10d601341fd525492be399996443540e220b4)] (by rfl)
  have h7 := step h6 [(15,0x13510619fae3b1d87b5ff2fb8c0b429fa5aa69bfedd876),(15,0x4df24d3f0db3b18791b31e0830bf77ae49c84392b72bee)] (by rfl)
  have h8 := step h7 [(15,0x3a48973ff3b0f9b90bcaaea4a778e023a44e14cad19e1f),(15,0x3b83b83b83b83b83b8000000ee0ee0ee0ee0ee0e80004a)] (by rfl)
  have h9 := step h8 [(3,0x2)] (by rfl)
  refine ep (n:=183) (a:=8) (b:=7) (c:=4) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by simpa [sumK, lastY] using h9) fun q hq hd => ?_
  rcases pm2 (p1:=3) (e1:=1) (p2:=61) (e2:=1) (by norm_num) (by norm_num) hq (by rw [show 3^1*61^1=183 by norm_num]; exact hd) with rfl|rfl
  · exact cfb (u:=0x540251102b54c384d8c125a3aacf25bcc5d1f603163e1) (v:=0x14b3981cd66aa639dbb4b24159e4f98b7c77a376744050) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by simpa [sumK, lastY] using h4) (by rfl)
  · exact cfb (u:=0x89) (v:=0x44081020408102040810204081020408102040810204cc) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by simpa [sumK, lastY] using h1) (by rfl)

private lemma p_185 : ∃ p : (ZMod 2)[X], p.natDegree = 185 ∧ p.support.card = 5 ∧ Irreducible p := by
  have h0 : sqK (mkM 185) 8 3 1 185 0 2 = 2 := rfl
  have h1 := step h0 [(5,0x100000000)] (by rfl)
  have h2 := step h1 [(10,0x123f6578a9ec4b1bb1af1bdc094f831bf63f0cc2555e9d5),(15,0xd52df1aa4c1d4cf5e785a279fffd3c789f1e77cc71f88c)] (by rfl)
  have h3 := step h2 [(7,0x62eab473bd5276dfa6acce80f07575635d8fd40e5236e5)] (by rfl)
  have h4 := step h3 [(8,0x1327ded8b05c222420f881df8240ec66199e9329cabf4d5),(15,0x1029aeb118628fa303632875a027b4d78fbe2375b40d12b)] (by rfl)
  have h5 := step h4 [(15,0x11767676bc733d1fdaaca45d977ec4492c62154e9781b73),(15,0x16eaf262d1e0687102b4ee745920cd4ef18712ddc8d7509)] (by rfl)
  have h6 := step h5 [(15,0x16e217e3da2c0c147bb3c8b3e9c86be0b42b45bb5f1af37),(15,0x9c11faa500bdccbafbbe5ae7efd2f231d0396268f89b24)] (by rfl)
  have h7 := step h6 [(15,0x3d427040ead08bd175a89d105180d9b2f21d926362a05e),(15,0x74bc31d7f80d3929b159cee52517b9195f920d89396ee4)] (by rfl)
  have h8 := step h7 [(15,0x1f82260cfa50e808c99944155db5e0df7ba49092235bc9a),(15,0xe6e6e7e7e76169888cadeddc54f6c282de77455b385325)] (by rfl)
  have h9 := step h8 [(5,0x2)] (by rfl)
  refine ep (n:=185) (a:=8) (b:=3) (c:=1) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by simpa [sumK, lastY] using h9) fun q hq hd => ?_
  rcases pm2 (p1:=5) (e1:=1) (p2:=37) (e2:=1) (by norm_num) (by norm_num) hq (by rw [show 5^1*37^1=185 by norm_num]; exact hd) with rfl|rfl
  · exact cfb (u:=0x2548285f2d87a316fd710c426a125331aca45c0cd7d901) (v:=0x1c4abfd59d3f8c5a67e83cd662e1ab8f332ede72bea34ae) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by simpa [sumK, lastY] using h3) (by rfl)
  · exact cfb (u:=0xfcdde7e5) (v:=0x1f9bbcfc9f3779f93e6ef3f27cdde7e4f9bbcfc9f377903) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by simpa [sumK, lastY] using h1) (by rfl)

private lemma p_187 : ∃ p : (ZMod 2)[X], p.natDegree = 187 ∧ p.support.card = 5 ∧ Irreducible p := by
  have h0 : sqK (mkM 187) 7 6 5 187 0 2 = 2 := rfl
  have h1 := step h0 [(11,0x4000000000000000000000000001af0801af080001aea)] (by rfl)
  have h2 := step h1 [(4,0x5ff3de41971f1b63ef0450e09b2286cbb33806ba8719d03),(2,0x38f0df36a78ff7a7591516bd655350ae79876d745fc2b3e)] (by rfl)
  have h3 := step h2 [(13,0x3ff3f542fcf9377d0b3290a4a54cba51e23abd08efc6877),(15,0x77f1c49fb9e429e3a3400550b897486adc1c9f8d7e9d9d)] (by rfl)
  have h4 := step h3 [(15,0x1eabbef2b2940aa299a9a476d4881210fbfc6a6a395e913),(15,0x11ee89e4467876de4bc386022022712974c9bd56a66ecd4)] (by rfl)
  have h5 := step h4 [(15,0x5d12b529fcc2cc39ebc2320f743a3fb843ced48744bb14),(15,0x34144ba12b0f6d8968651311ef5518478057d43ee9c678e)] (by rfl)
  have h6 := step h5 [(15,0x72a15e57a37706c6edb0f4d45abd28f18ca3ae49805098f),(15,0x1a197106da7dbc4ffbd00050fbad1a9d6622878d3c248cb)] (by rfl)
  have h7 := step h6 [(15,0x7e5821ca9c3220cd90978ef10447e8af1062f60ca0c1f53),(15,0x7bcd2b6500a0f7e89b6b498f4acc6c799a38f63e2c8ecb1)] (by rfl)
  have h8 := step h7 [(15,0x4b2c30c3149ab2c7afb0ccfa8a19c65cb4288476962463b),(7,0x2)] (by rfl)
  refine ep (n:=187) (a:=7) (b:=6) (c:=5) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by simpa [sumK, lastY] using h8) fun q hq hd => ?_
  rcases pm2 (p1:=11) (e1:=1) (p2:=17) (e2:=1) (by norm_num) (by norm_num) hq (by rw [show 11^1*17^1=187 by norm_num]; exact hd) with rfl|rfl
  · exact cfb (u:=0x493722b7036c7dc9e9f931df088e786adb7a1e25a7d92d) (v:=0x180cf68966b47c97b86d54df84f22c66253c7c7c709ace5) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by simpa [sumK, lastY] using h2) (by rfl)
  · exact cfb (u:=0x29035bf7188e9d0dc0b9c251e53fe6b34a9fa20b2aba1) (v:=0x5206b7ee311d3a1b817384a3ca7e04c0ad504d57393ae08) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by simpa [sumK, lastY] using h1) (by rfl)

private lemma p_189 : ∃ p : (ZMod 2)[X], p.natDegree = 189 ∧ p.support.card = 5 ∧ Irreducible p := by
  have h0 : sqK (mkM 189) 6 5 2 189 0 2 = 2 := rfl
  have h1 := step h0 [(15,0x13fe9a41866de78fc99c9e8c7d7a3f7ed4303b0f796f775d),(12,0x7b679850534745616de16cdd6d090a86caa6a97b14ae991)] (by rfl)
  have h2 := step h1 [(3,0x14cd5757ef2c7adb3882cd9e830d73777e9e4a10a353651b),(15,0x10dd24a4a77312e439c5d759544b7d64fa8bd60f855db5e3)] (by rfl)
  have h3 := step h2 [(15,0x175b5f0f1e1b4a4106e6d50f071facae252cbd2bb219aba2),(3,0x1faf778cb910854e73b3284297ba44686a7a0cfd264e561)] (by rfl)
  have h4 := step h3 [(12,0xd84b70273cdcd4e7c2f58890343807ac07adfb82bc5f472),(15,0xc9e615060e71888370d7e45ddf787c93e21ebd2721530aa)] (by rfl)
  have h5 := step h4 [(15,0x1b06ef24faab23fefee2f22622e7945d3e1c538bdc8ec033),(15,0xb8b776d7138f6612ca8c68bdf4f536ba8332cf8b9fd7752)] (by rfl)
  have h6 := step h5 [(15,0xa707e1b11c01250b5720e76624f5970285a62c1ba0c04cb),(15,0x14706f087798abd87f3ee043e0872d3025c62f9746e6bbe0)] (by rfl)
  have h7 := step h6 [(15,0x1df9805dcfaab65fcb4d429623d63b41522ccc6e8d87ab44),(15,0x150c654b8fca474d088a7b2820c6495ae9d37ed98d47078a)] (by rfl)
  have h8 := step h7 [(9,0x2)] (by rfl)
  refine ep (n:=189) (a:=6) (b:=5) (c:=2) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by simpa [sumK, lastY] using h8) fun q hq hd => ?_
  rcases pm2 (p1:=3) (e1:=3) (p2:=7) (e2:=1) (by norm_num) (by norm_num) hq (by rw [show 3^3*7^1=189 by norm_num]; exact hd) with rfl|rfl
  · exact cfb (u:=0x9fc3b32e2d2c8361b94e510c5bcf82fb0f1e950f36fa1a) (v:=0x1a4e3044d21e5bfb93f8bd9b077f0807643da44e82f837b1) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by simpa [sumK, lastY] using h3) (by rfl)
  · exact cfb (u:=0x3b12f72dc9f6e5ecb86cd8c5262bf1a2bfbe8ccbb84527c) (v:=0x12c57f95e1cec79ae74e4caaa9b9d7d1ccc1238173c9beeb) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by simpa [sumK, lastY] using h1) (by rfl)

private lemma p_191 : ∃ p : (ZMod 2)[X], p.natDegree = 191 ∧ p.support.card = 5 ∧ Irreducible p := by
  have h0 : sqK (mkM 191) 7 6 4 191 0 2 = 2 := rfl
  have h1 := step h0 [(1,0x4)] (by rfl)
  have h2 := step h1 [(14,0x4018895b4103f20ac99d64cb4413a2b501ecd8079221e7a0),(15,0x19f13f1c3408e75a5ed095af405db26747204170294dfe8b)] (by rfl)
  have h3 := step h2 [(15,0x56675d510a87991a15d15a7623cc2ebb407116f2fe14ff85),(15,0x612a3784bf6f42bcf3a641407aa5e115a6d9525f1b2ef07c)] (by rfl)
  have h4 := step h3 [(15,0x74cc2d12613dcc95eccf100fea9c77bd63eaa8e05bf706b),(15,0x9a8da169c086c131a5d1d63e9878428e1ade37ca421d5eb)] (by rfl)
  have h5 := step h4 [(15,0xc02a5d02a9b35429a4cda1a6b3666660b77d1658f809cef),(15,0x5b561afe46a066b695a929bd7d648151949d9e3edda83f4)] (by rfl)
  have h6 := step h5 [(15,0x2e53e6f5afc4f2190c62b40751ddbc381021f8673b68b41e),(15,0x459acd66822f8b93c78ae269b2066398145d1d0af1f25d2a)] (by rfl)
  have h7 := step h6 [(15,0x41d1d1e10a84d004dce86071501d135f1c3a1cbe1f5c781a),(15,0x41ed26b2f72ba5dbf894f308cb77691e3c54b5af713bcd6e)] (by rfl)
  have h8 := step h7 [(11,0x2)] (by rfl)
  refine ep (n:=191) (a:=7) (b:=6) (c:=4) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by simpa [sumK, lastY] using h8) fun q hq hd => ?_
  have hqe := pm1 (p1:=191) (e1:=1) (by norm_num) hq (by rw [show 191^1=191 by norm_num]; exact hd); subst hqe
  exact cfb (u:=0x1) (v:=0x3fffffffffffffffffffffffffffffffffffffffffffffd8) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by simpa [sumK, lastY] using h1) (by rfl)

private lemma p_193 : ∃ p : (ZMod 2)[X], p.natDegree = 193 ∧ p.support.card = 5 ∧ Irreducible p := by
  have h0 : sqK (mkM 193) 9 7 4 193 0 2 = 2 := rfl
  have h1 := step h0 [(1,0x4)] (by rfl)
  have h2 := step h1 [(14,0x112766d6b8034a2505a7c4e406d1f34d8eb23b6844974b3a),(15,0x11a53534aaa514aa65d22575fdea52a51ca702a0a25d85b84)] (by rfl)
  have h3 := step h2 [(15,0xb6a001500d28351fd70188fe6b23aa09e232fb7173a1631b),(15,0x1c611963768d6c3a46a49fc5355029889719a7710512d18c2)] (by rfl)
  have h4 := step h3 [(15,0x722d6d2f65f982edfbc2eb13f565a38b44f383fa029ae7a5),(15,0x12204275544923131c61024db12183317687dfd6f40278a29)] (by rfl)
  have h5 := step h4 [(15,0x134c0f3f8e3f3f7fee0df03aa9d60ab83276bfb6c656d29f7),(15,0x1f90d5b7b9aac6ae29403e09cd6cd08f675fcc985cd9b490b)] (by rfl)
  have h6 := step h5 [(15,0x1e139cb296b970263591966a9e2ea03f31266fb5710c88bc9),(15,0x2d4620f9dea58c350e3f7fc8d22b05562dcbe5ac454851bb)] (by rfl)
  have h7 := step h6 [(15,0x9146440deea6e8a12edeacbca74a657f94ebed411c268e30),(15,0x11640048e3d7443f860b40a7591b808dece1fff7eff8de918)] (by rfl)
  have h8 := step h7 [(13,0x2)] (by rfl)
  refine ep (n:=193) (a:=9) (b:=7) (c:=4) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by simpa [sumK, lastY] using h8) fun q hq hd => ?_
  have hqe := pm1 (p1:=193) (e1:=1) (by norm_num) hq (by rw [show 193^1=193 by norm_num]; exact hd); subst hqe
  exact cfb (u:=0x1) (v:=0xffffffffffffffffffffffffffffffffffffffffffffff38) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by simpa [sumK, lastY] using h1) (by rfl)

private lemma p_195 : ∃ p : (ZMod 2)[X], p.natDegree = 195 ∧ p.support.card = 5 ∧ Irreducible p := by
  have h0 : sqK (mkM 195) 8 3 2 195 0 2 = 2 := rfl
  have h1 := step h0 [(15,0x40c0a561e00c0c2ba9218984e22ae10b68e404c7ad0f47621)] (by rfl)
  have h2 := step h1 [(15,0x6d5ce24b7f8a7dab6edd2d43f0e93b4c6f42d37f88a679345),(9,0x3877ea148170c625435cfa99426d592f4840acf6ffc35046f)] (by rfl)
  have h3 := step h2 [(6,0xbbb0d64e291d4a5cddcf0ade72de23a3031dc4e46dbe94ed),(15,0x3199f3f9da3a250ed43649dd1ca97b01d1e690e293336cf34)] (by rfl)
  have h4 := step h3 [(5,0x109c54f625090a5f1dc0a260deb76c288b7f0419da38a2313)] (by rfl)
  have h5 := step h4 [(10,0x7e5eb197e62b6ae5dad35bcc59d20224151ab80b848974ccb),(15,0x2acf66bb976120ed71feb2544e24037d5097e03e7791b70c0)] (by rfl)
  have h6 := step h5 [(15,0x3da03dd5ceea3689bbfa71b8c92296cafbe010a3ac1b3e7b4),(15,0x7ad886f8d861c84ba52e1f9f839fe6875780a033d452ffbb4)] (by rfl)
  have h7 := step h6 [(15,0x2ce7f91b15e83bcafb9124989640e637e930210d7dad5fb76),(15,0x19c6d5492a0da9a599e4a1488af9c5b4cfc1437d09b8bd4dd)] (by rfl)
  have h8 := step h7 [(15,0x35477436b52be30def2ca5102ee1e35160500c4d069e471e3),(15,0x3e5cbfb92a87f0147fc72ff88ef8a2c22997d2c34271ca4bf)] (by rfl)
  have h9 := step h8 [(15,0x2)] (by rfl)
  refine ep (n:=195) (a:=8) (b:=3) (c:=2) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by simpa [sumK, lastY] using h9) fun q hq hd => ?_
  rcases pm3 (p1:=3) (e1:=1) (p2:=5) (e2:=1) (p3:=13) (e3:=1) (by norm_num) (by norm_num) (by norm_num) hq (by rw [show 3^1*5^1*13^1=195 by norm_num]; exact hd) with rfl|rfl|rfl
  · exact cfb (u:=0xc3aaca1f2fb1506406c5950ac64e93898165f2748c2ab9e0) (v:=0x628ba68d819f720eafdafeff87d552ba5785bef2a1b7e9571) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by simpa [sumK, lastY] using h4) (by rfl)
  · exact cfb (u:=0xf2e309efda31fe5452b1fb3786b1bdffa4f86983ef89fc3b) (v:=0x26683ec1d90d5388c2a55a54cde29b4d09ba488533215fbe6) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by simpa [sumK, lastY] using h2) (by rfl)
  · exact cfb (u:=0x3d713ced317ddf7cddabce2d907c14397d335e6d62bd128d1) (v:=0x7a6c023b5a6c8089c83e799c1814ce781d26d23836bc8e674) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by simpa [sumK, lastY] using h1) (by rfl)

private lemma p_197 : ∃ p : (ZMod 2)[X], p.natDegree = 197 ∧ p.support.card = 5 ∧ Irreducible p := by
  have h0 : sqK (mkM 197) 9 4 2 197 0 2 = 2 := rfl
  have h1 := step h0 [(1,0x4)] (by rfl)
  have h2 := step h1 [(14,0x15c41b1d80262ce41e99fd0515ecbca8fca327b340c9e6cdbc),(15,0x7257127c8dba205345a36ef74b142d30bff3b34c1036c3f5b)] (by rfl)
  have h3 := step h2 [(15,0x6444ae223c07da9c924d73ba731a4bf8e9482747daf114359),(15,0xa4f4245c99d6f3058f6254091068d2549070d0da23b5179e0)] (by rfl)
  have h4 := step h3 [(15,0x1ad7b8cb25122f7414eafbefbcc8708f8f45819cbe7fff6a4),(15,0x10d9cadb968a4793f34941f6ac2a9894a66cc8f2d5ebd1d26c)] (by rfl)
  have h5 := step h4 [(15,0xaf1ae7ba98fb77e46a443f09c664fffc6797d499bddc828fa),(15,0x1ae1ac3ead7e51e1da6c1b6a1dd5d4afa6802b57a555048b46)] (by rfl)
  have h6 := step h5 [(15,0x124e35d61529644c9f83849d793c24bdc07ec2ab50da4c5a97),(15,0x1414654cefed42e5038ba6fe3eddb0f1f04a8fd87553840a74)] (by rfl)
  have h7 := step h6 [(15,0x1193d144ca2e130e5b201c90f3d5823aff15a45ca6097c02a8),(15,0x156be72801280d7195148e72acc2ef2df0480e91c885b48af2)] (by rfl)
  have h8 := step h7 [(15,0x1cf3cf3cf3cf3f3cf3cf3cf3c8a28a28a28a2628a28a28a355),(2,0x2)] (by rfl)
  refine ep (n:=197) (a:=9) (b:=4) (c:=2) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by simpa [sumK, lastY] using h8) fun q hq hd => ?_
  have hqe := pm1 (p1:=197) (e1:=1) (by norm_num) hq (by rw [show 197^1=197 by norm_num]; exact hd); subst hqe
  exact cfb (u:=0x1) (v:=0xfffffffffffffffffffffffffffffffffffffffffffffff06) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by simpa [sumK, lastY] using h1) (by rfl)

private lemma p_199 : ∃ p : (ZMod 2)[X], p.natDegree = 199 ∧ p.support.card = 5 ∧ Irreducible p := by
  have h0 : sqK (mkM 199) 9 4 1 199 0 2 = 2 := rfl
  have h1 := step h0 [(1,0x4)] (by rfl)
  have h2 := step h1 [(14,0x3601afc54441414252cecf08360588989c98fdf2fa63fe5116),(15,0x157ea26faf4c08f4138ffaff5f2d667fe4a458f1ff3acb93b8)] (by rfl)
  have h3 := step h2 [(15,0x6164f4dcc2ed43dd72f1316ac530f1bc5f4d6dce8bfcffd542),(15,0x3cb5ea6ac25b67dc88d551b5dd469af91b0ec8bf3342e58197)] (by rfl)
  have h4 := step h3 [(15,0x32615ae62da7d088dfd71abad701d38b4d40fa8cb13eb6bf22),(15,0x4a72e5ccac2aaf1caaa7f5c95802816eded90373025929bd27)] (by rfl)
  have h5 := step h4 [(15,0x237ddba69e5355ff424bf9f27a5b95d5fb07b361be282decb2),(15,0x2de81060756c92e4ab25ed8b970549daf3587e9233e30a2a9f)] (by rfl)
  have h6 := step h5 [(15,0x3346e2f6dca3e1e70e4c6001c8ecf3d3e152e7cf8ce9774ae8),(15,0x6c609a133c0c4236bbda072de5ee3769bbf08626d285d5daa)] (by rfl)
  have h7 := step h6 [(15,0x45644ef5336f04c22f5160438aa916d149b7fb4c98d01c0826),(15,0x3e6ac604a8486c90ff8eddf323bf12b8b1a23fea37291c888d)] (by rfl)
  have h8 := step h7 [(15,0x888ccc000000ccc555fffffed55ffe400001dfee010),(4,0x2)] (by rfl)
  refine ep (n:=199) (a:=9) (b:=4) (c:=1) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by simpa [sumK, lastY] using h8) fun q hq hd => ?_
  have hqe := pm1 (p1:=199) (e1:=1) (by norm_num) hq (by rw [show 199^1=199 by norm_num]; exact hd); subst hqe
  exact cfb (u:=0x1) (v:=0x3fffffffffffffffffffffffffffffffffffffffffffffff07) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by simpa [sumK, lastY] using h1) (by rfl)

private lemma p_201 : ∃ p : (ZMod 2)[X], p.natDegree = 201 ∧ p.support.card = 5 ∧ Irreducible p := by
  have h0 : sqK (mkM 201) 6 3 2 201 0 2 = 2 := rfl
  have h1 := step h0 [(3,0x100)] (by rfl)
  have h2 := step h1 [(12,0x5b8440d0aa10100110109a9a0bc19d66853b7d95ba008adb51),(15,0x8ccf2ccef33afae95ed50dd5de4c00b6d8ba507ef1598db1a0)] (by rfl)
  have h3 := step h2 [(15,0xf96b2bb6ab35decfc6ec90f164c007bfd1daca8dff89b45fdc),(15,0xdcb867d6564cdf21792f109ece959fd37ba024fece6bd6e7f2)] (by rfl)
  have h4 := step h3 [(7,0xde4765c54f652c4a307276291c410d25cf14b0b61906fa15b6)] (by rfl)
  have h5 := step h4 [(8,0x1cb515b6d54914a7641156dca628ea9691c471a07453cbd7eac),(15,0x1af3e5d76bd9a5c4bb5229a7dc4585f9c77fc09e8d8f959324a)] (by rfl)
  have h6 := step h5 [(15,0x1269252394e3caaf96a68fc05ad0aaa7b16f68e478211ce13e),(15,0x359995816407340d8f00e723498e78a35f87b9bef31b47dd5c)] (by rfl)
  have h7 := step h6 [(15,0x191b960e4708a7b5d018ecdcaab19c73fb62d98320dd9c0ccb),(15,0x99835119f8193d8fb516df9d2a3b9d7ec3c23d24bbc774fef6)] (by rfl)
  have h8 := step h7 [(15,0x1d562894465cf55fb67bafc77602fbe298804601af7d643a6a5),(15,0xf149897cdd65f8dcee180ae17a648cde966af7a9f0dbdcdaf9)] (by rfl)
  have h9 := step h8 [(15,0x1d26f49b9e936a4dd8a4473f69f8655376bd46de90847bff5ad),(6,0x2)] (by rfl)
  refine ep (n:=201) (a:=6) (b:=3) (c:=2) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by simpa [sumK, lastY] using h9) fun q hq hd => ?_
  rcases pm2 (p1:=3) (e1:=1) (p2:=67) (e2:=1) (by norm_num) (by norm_num) hq (by rw [show 3^1*67^1=201 by norm_num]; exact hd) with rfl|rfl
  · exact cfb (u:=0x275e3f77ba7c6f27de3ac38d26b2322f3344832cc828bb6b25) (v:=0xf074fd1019795ec5dd715dbfb934caa5a756fe26a9d6453cbe) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by simpa [sumK, lastY] using h4) (by rfl)
  · exact cfb (u:=0x7) (v:=0xe1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3871) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by simpa [sumK, lastY] using h1) (by rfl)

private lemma p_203 : ∃ p : (ZMod 2)[X], p.natDegree = 203 ∧ p.support.card = 5 ∧ Irreducible p := by
  have h0 : sqK (mkM 203) 8 7 1 203 0 2 = 2 := rfl
  have h1 := step h0 [(7,0x100000000000000000000000000000000)] (by rfl)
  have h2 := step h1 [(8,0x79a9f8c421375426fe9da9d44157091ec285a4ed3d4f5426e63),(14,0x6119774d1949b2315e3a8288970c7a3894099ae271d35782e76)] (by rfl)
  have h3 := step h2 [(1,0x2b00c5ed011a96f4c4b2b65cd7575c658ee78248d8d90407afa),(15,0x1aac93b07dccbdb712eb098d07ebc70db0f7800c2e9045380b7)] (by rfl)
  have h4 := step h3 [(15,0x6036830dc0566b39cbee16805d90356e383b527de8f5299f7dc),(15,0x44b4c01d84ecf96dfb0fa1691603cb65b30e1ce4f1a9fd1a073)] (by rfl)
  have h5 := step h4 [(15,0xfb1f8391acce1d4cf08781098464227d37047c6f890771848f),(15,0x47a327de8dacdbbbec73c1da22e1f9d1ef23dd0d0ba5f5a28f1)] (by rfl)
  have h6 := step h5 [(15,0x36cb0a3038ce7c312ce28b6534dc5f06caac797c7ade10531b3),(15,0xe6abf8e27203ef839b8cd888b23a5ab4598cd0345364c44fa8)] (by rfl)
  have h7 := step h6 [(15,0x7ef551c5245bc24204248147c39b7db930e2f6deda01d91976d),(15,0x43eba0d77d1056e0933f267ed49e9cb28488ada78847b30dbe1)] (by rfl)
  have h8 := step h7 [(15,0x7df8a00b56fe21d619db94ea9609d291dcd3272a26fa4decb55),(15,0x56d6d6b2741ef838a0faf042dbceed7f4c8576ec0cc358f2fbd)] (by rfl)
  have h9 := step h8 [(8,0x2)] (by rfl)
  refine ep (n:=203) (a:=8) (b:=7) (c:=1) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by simpa [sumK, lastY] using h9) fun q hq hd => ?_
  rcases pm2 (p1:=7) (e1:=1) (p2:=29) (e2:=1) (by norm_num) (by norm_num) hq (by rw [show 7^1*29^1=203 by norm_num]; exact hd) with rfl|rfl
  · exact cfb (u:=0x3d5053c05b2c5133d2586f47ea7e76f140431b4ab6c49c3c64f) (v:=0x52a6bdbe4796094f6e64305e0bb5cb551b1507f5d35af29aa64) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by simpa [sumK, lastY] using h2) (by rfl)
  · exact cfb (u:=0xc4dd09ce0a5318feef1feea335d6461b) (v:=0x626e84e705298c7f778ff7519aeb230d44dd09ce0a5318fee56) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by simpa [sumK, lastY] using h1) (by rfl)

private lemma p_205 : ∃ p : (ZMod 2)[X], p.natDegree = 205 ∧ p.support.card = 5 ∧ Irreducible p := by
  have h0 : sqK (mkM 205) 9 5 2 205 0 2 = 2 := rfl
  have h1 := step h0 [(5,0x100000000)] (by rfl)
  have h2 := step h1 [(10,0x369ec7a8afa6a001129102916d294683d28af6c00102840ea26),(15,0x8380e7dda310b9edefa6444a1b2b9d686ba7b5fd7c96aae8da1)] (by rfl)
  have h3 := step h2 [(11,0x32505f0db6502de74967680b4f15c85be9674e0bb9735e9be2c)] (by rfl)
  have h4 := step h3 [(4,0x132dfcefe3595cb6cbf34b30d8041434c9cfb5eb933096420684),(15,0xcd25a966f8cf1e1d1c74fa82cb80cbdc283668f882c9d7f5413)] (by rfl)
  have h5 := step h4 [(15,0x162430e26a46b0bf8c87b6362c243b41571a706a34e1256e0c96),(15,0x155ee7d5027a52f6b304343774daf278ba2b25dc5ad1d0641cc)] (by rfl)
  have h6 := step h5 [(15,0xe4cd4748e870edebcc7a84dc06a41f1d52082b857a51a1c145d),(15,0xaef85ef286108d0468ae0af2c6418c6e51361867a2cd00d6b7f)] (by rfl)
  have h7 := step h6 [(15,0x1724defcbbaef4eda22f504c3d763a9e95d2579b787e2b8ea5fe),(15,0x17e11e65b2142b0e8fcb6aed2d8d610d1a1206af8569a9d42e48)] (by rfl)
  have h8 := step h7 [(15,0x111e9cd335c5ff876a8ab5fc93623a8dc2445fd42ba3e29228f2),(15,0x12c7264395f31058f136efa8f1266089b5416bad4ecab41b89b6)] (by rfl)
  have h9 := step h8 [(15,0xe9e25a7c468b8db9d91dc18913016fc8f22f1ba51fd7f691af7),(10,0x2)] (by rfl)
  refine ep (n:=205) (a:=9) (b:=5) (c:=2) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by simpa [sumK, lastY] using h9) fun q hq hd => ?_
  rcases pm2 (p1:=5) (e1:=1) (p2:=41) (e2:=1) (by norm_num) (by norm_num) hq (by rw [show 5^1*41^1=205 by norm_num]; exact hd) with rfl|rfl
  · exact cfb (u:=0xab3cb86ceb8334e33f4da43d3a5e1f0bf70406048490b1dd07) (v:=0xc4efc7db7e6d6865662c5e3e452a4216500c9c397d2913d4b6f) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by simpa [sumK, lastY] using h3) (by rfl)
  · exact cfb (u:=0x49a323a1) (v:=0x93464743268c8e864d191d0c9a323a193464743268c8e864d82) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by simpa [sumK, lastY] using h1) (by rfl)

private lemma p_207 : ∃ p : (ZMod 2)[X], p.natDegree = 207 ∧ p.support.card = 5 ∧ Irreducible p := by
  have h0 : sqK (mkM 207) 9 6 1 207 0 2 = 2 := rfl
  have h1 := step h0 [(9,0x104014000000000000000000000000)] (by rfl)
  have h2 := step h1 [(6,0x28823d46e02dce4b93de6e93f29d69c9afbc974391628e037df8),(15,0x4bfd69567185f5922ebc85f3e586b84d5c7c7c9cfca4ea4a315f)] (by rfl)
  have h3 := step h2 [(15,0x3a03eeb1c35abe58e6d296933705dd716e7c6d3c2b9fbadfccf9),(15,0x5fdf6a890b865a3e94171f4bf98f80bff4c1d9f6deb7393141cf)] (by rfl)
  have h4 := step h3 [(9,0x32bf9399a36374debefd44e7d63dbe79f26885969b397aa86bbd)] (by rfl)
  have h5 := step h4 [(6,0x6bf221000cc6ba8f68dc672e5b240b1d197cd532a9352e460a49),(15,0x172aff830fd3869c1741d90e4607d1b39ffbbebcab1f1fdde553)] (by rfl)
  have h6 := step h5 [(15,0x3d1386ef260a3eda29a06994e7f01c36ec8d710a7816bf9764fc),(15,0x215f670ef0b1b96192b3bc844396144fe8fd24cb9e3608016222)] (by rfl)
  have h7 := step h6 [(15,0x10483fef6971a2148bb64b50f0b10a7bd436bdcb11061ac6c8e8),(15,0x776d850e41249498e2117f4fedcccdac1868165f625357ca4011)] (by rfl)
  have h8 := step h7 [(15,0x1b9689d12c420779db610398710bf02c14e047cf9ee9ff78d33d),(15,0xb1d939457a104c3c7e786ad2480d24fcf176feb401cb59a7669)] (by rfl)
  have h9 := step h8 [(15,0x2e30eb500e72de37e643e3033c20275ef9b2614c963132fd8f67),(12,0x2)] (by rfl)
  refine ep (n:=207) (a:=9) (b:=6) (c:=1) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by simpa [sumK, lastY] using h9) fun q hq hd => ?_
  rcases pm2 (p1:=3) (e1:=2) (p2:=23) (e2:=1) (by norm_num) (by norm_num) hq (by rw [show 3^2*23^1=207 by norm_num]; exact hd) with rfl|rfl
  · exact cfb (u:=0x992d31841e7b2ef9b671d5d93e524defa0e1219fbef59958391) (v:=0x39e8e392fdeec7d826afcc50429ca20e8387d65c06fa0b492196) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by simpa [sumK, lastY] using h4) (by rfl)
  · exact cfb (u:=0x994c3f652f0f3eb485cd3d58b6f3) (v:=0x4d90014398f73d65244bdc876d6a95d5651c3fbb3b15054c0ea) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by simpa [sumK, lastY] using h1) (by rfl)

private lemma p_209 : ∃ p : (ZMod 2)[X], p.natDegree = 209 ∧ p.support.card = 5 ∧ Irreducible p := by
  have h0 : sqK (mkM 209) 5 3 2 209 0 2 = 2 := rfl
  have h1 := step h0 [(11,0x801696801680000000000000000000000000000000000000011f)] (by rfl)
  have h2 := step h1 [(4,0x12b53b52f11054514514415440103d2ebaf8d6f4537872d37918e),(4,0x152b64d330bd3abffbc12bb19547a3ee35fbbd6881616cec16434)] (by rfl)
  have h3 := step h2 [(11,0x1fa164e0ed84a21a82da43b5209619eb8c4d378a84065aa3e8f7b),(15,0xf72db4f2c6a0f5efc39977c1c284c1efa7bfebd75914dd8db3eb)] (by rfl)
  have h4 := step h3 [(15,0xd8689bf2ff3e75e2572e8d7c6de9195a39a204b4b7ac2c465c83),(15,0x1023948bbe3efc6658c282e331e170027670c29ddd3c8aae62446)] (by rfl)
  have h5 := step h4 [(15,0x1650ad2aa9c7ff9c89b2c9729d8a60ffd80dae81d244b98e7bb78),(15,0x149c2f5526031167536b50666f5423a8518c7901b548f41e8447e)] (by rfl)
  have h6 := step h5 [(15,0x1150aefe82aa66400ccc3482e934ce13562f2374f9c262fe1d234),(15,0x84b796cbc1c88e537b76843dc3468effc5e52480717ff44c3291)] (by rfl)
  have h7 := step h6 [(15,0x19ac3393d69baec4f7ba1da7db19c56e4d2607f6fa9708ab5d685),(15,0x9faf14003080015eccdaa94fadc8674a3c2320f311eea2a55fc7)] (by rfl)
  have h8 := step h7 [(15,0x186da53a10f63ef27ce9ebafac1e9ad35ddec87b87506719db08),(15,0x12ab576a02ad71cce8608712bfb182c9ea8cb6c8aec22d199c182)] (by rfl)
  have h9 := step h8 [(14,0x2)] (by rfl)
  refine ep (n:=209) (a:=5) (b:=3) (c:=2) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by simpa [sumK, lastY] using h9) fun q hq hd => ?_
  rcases pm2 (p1:=11) (e1:=1) (p2:=19) (e2:=1) (by norm_num) (by norm_num) hq (by rw [show 11^1*19^1=209 by norm_num]; exact hd) with rfl|rfl
  · exact cfb (u:=0x2a26569439f9fe375d089cce07c7bbcc4d7974e67c39483fff5) (v:=0x40dba2699888a401277dd2fe509d96e1b1cf7c0651d4e21f0ec) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by simpa [sumK, lastY] using h2) (by rfl)
  · exact cfb (u:=0x6146f2f375a51115536b7711401189ea5046bafd1c26b3b1dae6) (v:=0x18520ec68e7abdc763c04898aa998543af2106ae13df3c14c1e4b) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by simpa [sumK, lastY] using h1) (by rfl)

private lemma p_211 : ∃ p : (ZMod 2)[X], p.natDegree = 211 ∧ p.support.card = 5 ∧ Irreducible p := by
  have h0 : sqK (mkM 211) 11 10 8 211 0 2 = 2 := rfl
  have h1 := step h0 [(1,0x4)] (by rfl)
  have h2 := step h1 [(14,0x1e280846f47e0708ee3de2d879191dfb8864e2996814fb997c461),(15,0x4c5ee4c030fa4575d7316b99623463b609632f32ac957fb67e960)] (by rfl)
  have h3 := step h2 [(15,0x4c108f7a76567828eb9bdd38b8e18ad517dfdb12ed82eec94558a),(15,0x11ce5afd6d04a1b2fe8ebc3669b4c7805865d2d7a605424c903bf)] (by rfl)
  have h4 := step h3 [(15,0x5cc933cb4c24d78c3158e6edc57139a3cf14d3f4d68fce6600535),(15,0x6bb71c36a7a634e6e600b0c3646e1d68a1abde713d86fb99fe460)] (by rfl)
  have h5 := step h4 [(15,0x4a2b5abc29034d8c2b3a88c9ec49b2dcdf9eabf41eb1bd2306783),(15,0x14bc5d91b356d7dfdd537fc96fd3d3776ab41b4ebe8a9319f07ce)] (by rfl)
  have h6 := step h5 [(15,0x3b20898e76877ea19322cedbd5a16a7d3dd543304d0736d0b918b),(15,0x73d5773c756e1af581c18bc4d5f42e673acd5b0e2d3cc61abc6ed)] (by rfl)
  have h7 := step h6 [(15,0x363650622d0b94172785fe5a4e191249c059ed89a84f6faac1273),(15,0x195c44acbd0bc2ca8d6a5adaf58b52b2e75bfd4bb28d4bcf13be0)] (by rfl)
  have h8 := step h7 [(15,0x31442cd4678fec6c24d669aa07166d5f1f4216d147e23adeb76a),(15,0x87d4c43ea621f5310fa9887d4c7d4c43ea621f5310fa9887d413)] (by rfl)
  have h9 := step h8 [(1,0x2)] (by rfl)
  refine ep (n:=211) (a:=11) (b:=10) (c:=8) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by simpa [sumK, lastY] using h9) fun q hq hd => ?_
  have hqe := pm1 (p1:=211) (e1:=1) (by norm_num) hq (by rw [show 211^1=211 by norm_num]; exact hd); subst hqe
  exact cfb (u:=0x1) (v:=0x3fffffffffffffffffffffffffffffffffffffffffffffffffd80) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by simpa [sumK, lastY] using h1) (by rfl)

private lemma p_213 : ∃ p : (ZMod 2)[X], p.natDegree = 213 ∧ p.support.card = 5 ∧ Irreducible p := by
  have h0 : sqK (mkM 213) 6 5 2 213 0 2 = 2 := rfl
  have h1 := step h0 [(3,0x100)] (by rfl)
  have h2 := step h1 [(12,0xa8209bb0abd3a787b61ed47026a54451cc03e76ccd664a91b9a90),(15,0x5a5c262579346d6021764a5bddad443868cad467227998b95f577)] (by rfl)
  have h3 := step h2 [(15,0x15e61ac7d0b41ee228f87b37a4bb827561e30c8a212edd8b27a5d5),(15,0x95d37354f326b40e59e07d17bef5f5bf52bad40bb4ab544385915)] (by rfl)
  have h4 := step h3 [(11,0xd4f63bd376ed01f8b21b6d53359340ed6330195310ed48d078d21)] (by rfl)
  have h5 := step h4 [(4,0x250a6b55b6177f7c8591e432246c65ceee221a77362d04c71788c),(15,0x1e57f66070e5f20b8f1340ed260776313c5779f63a318a3b7d8f9d)] (by rfl)
  have h6 := step h5 [(15,0xfc6c91447e82965e9fc7e96b82660d6268e0a9768db5d3616df9c),(15,0x1b29181dfd21c0fb252977bdd78d17a2bbc86bc9326c9e37a22fcb)] (by rfl)
  have h7 := step h6 [(15,0x16878afe4a48b8c1b3a86dc5c8b8fe0b4ab5d1c96accfb452d0f0),(15,0xc6cb6e2f71e9567cd06fe574891cab714ce7b8c72fe6c1024b583)] (by rfl)
  have h8 := step h7 [(15,0x21473b8fbb580fe405e95ebaf775bbd6efcdf2c86ff5a92484318),(15,0x10591ac53e650a35549c94e4630716057feda2181993c2c360e4c0)] (by rfl)
  have h9 := step h8 [(15,0xd0f14cf9f6a0116ef2fe9d06d26622c9c1ac1a0eaf195fcdf400d),(15,0x10cfc33f0cfc33f0cfc33d26f49b58ed639bd26f422a08aeb1daf5)] (by rfl)
  have h10 := step h9 [(3,0x2)] (by rfl)
  refine ep (n:=213) (a:=6) (b:=5) (c:=2) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by simpa [sumK, lastY] using h10) fun q hq hd => ?_
  rcases pm2 (p1:=3) (e1:=1) (p2:=71) (e2:=1) (by norm_num) (by norm_num) hq (by rw [show 3^1*71^1=213 by norm_num]; exact hd) with rfl|rfl
  · exact cfb (u:=0x474c9752e14b5d17f168e3c3d6e25f465e3b8d8bda2744cb22f4b) (v:=0x1cd1e188ca394a80d29ae96d623fc75fbf08d0bad891429d605e82) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by simpa [sumK, lastY] using h4) (by rfl)
  · exact cfb (u:=0x7) (v:=0xe1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1d) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by simpa [sumK, lastY] using h1) (by rfl)

private lemma p_215 : ∃ p : (ZMod 2)[X], p.natDegree = 215 ∧ p.support.card = 5 ∧ Irreducible p := by
  have h0 : sqK (mkM 215) 6 5 3 215 0 2 = 2 := rfl
  have h1 := step h0 [(5,0x100000000)] (by rfl)
  have h2 := step h1 [(10,0x3921241c05290914793525755939315d41141150150010c3c2c2),(15,0x6b05bfe14ee2c59ecefa78793835768bf428a2b26c51a8b146ff0d)] (by rfl)
  have h3 := step h2 [(13,0x7942603c81a9a5226b518e9138006ead21c9aaac95fa389fbed056)] (by rfl)
  have h4 := step h3 [(2,0x3af45315b1bb464aaa170ac9de25f858e1e5dca52ec71ca74ec51b),(15,0x7efc1c051c922802345ff21ef7a330f3112309d5a42f36c66158)] (by rfl)
  have h5 := step h4 [(15,0x1d51ed1f1e03898f6c20e8cea541269f3b1cc3c3f9c40f744b9748),(15,0x42c919201e66bd2f31fab6376bc2b38b87fb9c0259d12b9668a7e7)] (by rfl)
  have h6 := step h5 [(15,0x651b5877bdcc68550c14ebccc02e5f93a4acd03dc11b4fc098933a),(15,0x79b9006a3f34fb6354e20633dc1787565b9d36a76a7590695cb40c)] (by rfl)
  have h7 := step h6 [(15,0x623c056013416f396c01329b99f3368007c99b14efc43cf5aff2a5),(15,0x6747a6b2c548b340f8018ae91d06016ff74cf37f1a30739eeb39ff)] (by rfl)
  have h8 := step h7 [(15,0x58de2a9d92540c0facf370a3a6919ec295fdd5cf1faf645fc3ca08),(15,0xf4fa3d8e578e586dcd7ce3591e23fdc526e6a95d5a31da19ce4c7)] (by rfl)
  have h9 := step h8 [(15,0x21a1ef598cb43df286897291fb79fb8cc69103255cdc68c45e0f6c),(15,0x2aaaaaaaabacb6db2cf3c93cf30db249249289e00014f3c807b3ef)] (by rfl)
  have h10 := step h9 [(5,0x2)] (by rfl)
  refine ep (n:=215) (a:=6) (b:=5) (c:=3) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by simpa [sumK, lastY] using h10) fun q hq hd => ?_
  rcases pm2 (p1:=5) (e1:=1) (p2:=43) (e2:=1) (by norm_num) (by norm_num) hq (by rw [show 5^1*43^1=215 by norm_num]; exact hd) with rfl|rfl
  · exact cfb (u:=0x1e2c688c333495a42f83867fe9b3943bd8738766f4ddf810d22205) (v:=0x208e1b9610e1679d4fe2acf222578b205e04c15efc74baa98becff) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by simpa [sumK, lastY] using h3) (by rfl)
  · exact cfb (u:=0xab4a395b) (v:=0x55a51cad2b4a395a569472b4ad28e5695a51cad2b4a395a5694711) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by simpa [sumK, lastY] using h1) (by rfl)

private lemma p_217 : ∃ p : (ZMod 2)[X], p.natDegree = 217 ∧ p.support.card = 5 ∧ Irreducible p := by
  have h0 : sqK (mkM 217) 6 5 4 217 0 2 = 2 := rfl
  have h1 := step h0 [(7,0x100000000000000000000000000000000)] (by rfl)
  have h2 := step h1 [(8,0xbdf8c578c5453d807dc8aeb6e484fe0c108aa7943fc662a87ea1de),(15,0x126fb43e4b3a747e8f73b05c07409d5161a0a2a75064deb9b5a1fa7)] (by rfl)
  have h3 := step h2 [(1,0x20366d781cd68d86be5005441a5fd03d2086113bc6ac6c02044949)] (by rfl)
  have h4 := step h3 [(14,0x18332f31d476165374674b30c2d27887d943e5fbc99c867ea0f2868),(15,0x651c019c8a59505e5e60ff38960614dd05b31897859398eb484511)] (by rfl)
  have h5 := step h4 [(15,0x1defb547a8d5bf27d5a28d929be5e14531d844482f200b85fcca56f),(15,0x11d5f4eae72afd9f02b69ac6c115096e39f19acd7b02787c0f0418)] (by rfl)
  have h6 := step h5 [(15,0x185dabf0c6f0534f6cc414cfe78eb8bca3f0acc83c35d5cb6d35b70),(15,0xdedc2766d3f31f390c65c94ed9994e05e28c5c8c46523eed7a3c5b)] (by rfl)
  have h7 := step h6 [(15,0x136b18fa145e4f820c92f1a81678c2ce47f51d6af02106dc1c4969d),(15,0x756e552cde4e08ddd761cd84199e07184a75a1f3d093903f186e31)] (by rfl)
  have h8 := step h7 [(15,0x6588d067ea78dfc42180f688f8c2a35c2b7ccea5629b2fd6534701),(15,0x14a376450159d50dac29f9479904533aecd836893eef2bb38b7ec05)] (by rfl)
  have h9 := step h8 [(15,0x54db5607fdd6abe37dec8b6dd2ff652697204a3d47b315d6ec6f1c),(15,0x1ecc14496e3534c9551055b83f9f5ad680218d73982094716dcaa1a)] (by rfl)
  have h10 := step h9 [(7,0x2)] (by rfl)
  refine ep (n:=217) (a:=6) (b:=5) (c:=4) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by simpa [sumK, lastY] using h10) fun q hq hd => ?_
  rcases pm2 (p1:=7) (e1:=1) (p2:=31) (e2:=1) (by norm_num) (by norm_num) hq (by rw [show 7^1*31^1=217 by norm_num]; exact hd) with rfl|rfl
  · exact cfb (u:=0xe88c59bc3395f5106e5a2a212fd2b62cf00e83366c4b5ac822ed5) (v:=0xe802c35b774b64cab10a96f9bee20aa5b9cd695968c7adae45047c) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by simpa [sumK, lastY] using h3) (by rfl)
  · exact cfb (u:=0x5d8823d325e6e3b8cc71f99581a4132f) (v:=0xbb1047a64bcdc77198e3f32b0348265f76208f4c979b8ee331c7ff) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by simpa [sumK, lastY] using h1) (by rfl)

private lemma p_219 : ∃ p : (ZMod 2)[X], p.natDegree = 219 ∧ p.support.card = 5 ∧ Irreducible p := by
  have h0 : sqK (mkM 219) 8 4 1 219 0 2 = 2 := rfl
  have h1 := step h0 [(3,0x100)] (by rfl)
  have h2 := step h1 [(12,0x71d524723514432217152400045005515511540c90b2e80c84b2631),(15,0x46b67ae27d14fa6024119ba62756a58cdededa12be0796368059d25)] (by rfl)
  have h3 := step h2 [(15,0x40ed29e05c2e01dc3ddd6649e3958a5661900c70078dd39d110e589),(15,0x431954f3a1ef8099392213849add6b5d01309916e55c4fe43287796)] (by rfl)
  have h4 := step h3 [(13,0xb07b92b08444a7c18a2702af61d1d9cda0e3ca8284df6dc5e2a707)] (by rfl)
  have h5 := step h4 [(2,0x2de71e754196a8133f92ab79d0216d807a1363a95aa93e1f3e1baca),(15,0x37655669813c2862b60c0166adcc59ae3ef68d549d9bb6cc3f6d018)] (by rfl)
  have h6 := step h5 [(15,0x212abd5ebc751fc72c2980c69353608b37871b88669c52aa50a651a),(15,0x4a3e89f61116305d8d766643912fd2ed81d49a572d507ab89dd5ceb)] (by rfl)
  have h7 := step h6 [(15,0x3d95c92e66a9a8fa261af3c28148a7cb123aab517092cf975fb42bc),(15,0x52d31375453495237edd306decf317004260f14fca249d290e51e5f)] (by rfl)
  have h8 := step h7 [(15,0x360a51fd7d63b406a2689b89df4b3c356ce6c9bb9a3600c454f2a20),(15,0x2892218b6089e4e265f8362513c25bf35234f09202850cbc6702cf)] (by rfl)
  have h9 := step h8 [(15,0x3dd016d98a454ba2037b79c97b4e1bd2bdb0559d8f3728b56ec976a),(15,0x6db217b97e0ce3323fd4adef1d600a30b49a80d2d2f923400438e0e)] (by rfl)
  have h10 := step h9 [(9,0x2)] (by rfl)
  refine ep (n:=219) (a:=8) (b:=4) (c:=1) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by simpa [sumK, lastY] using h10) fun q hq hd => ?_
  rcases pm2 (p1:=3) (e1:=1) (p2:=73) (e2:=1) (by norm_num) (by norm_num) hq (by rw [show 3^1*73^1=219 by norm_num]; exact hd) with rfl|rfl
  · exact cfb (u:=0x35f1a17b75f4a356eb4d0cf1e725597ee698eaccba331cca0f593) (v:=0x3d055b93f4b8fe1190baa0fb931b28d276a4e0a7029c2e4c7be7d4) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by simpa [sumK, lastY] using h4) (by rfl)
  · exact cfb (u:=0x79) (v:=0x3cf9f3e7cf9f3e7cf9f3e7cf9f3e7cf9f3e7cf9f3e7cf9f3e7cf98d) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by simpa [sumK, lastY] using h1) (by rfl)

private lemma p_221 : ∃ p : (ZMod 2)[X], p.natDegree = 221 ∧ p.support.card = 5 ∧ Irreducible p := by
  have h0 : sqK (mkM 221) 8 6 2 221 0 2 = 2 := rfl
  have h1 := step h0 [(13,0x2228000000000000000000000a22284e626c04404e62284e626c051)] (by rfl)
  have h2 := step h1 [(2,0x1b182bba22902a181a8a8b80b39a8b38a810011a390e6c04414a6905),(2,0x62c3b5a61d09740c4aa0dca4f44888da38cfe5265f03065d35ab6f7)] (by rfl)
  have h3 := step h2 [(13,0x173d20b2cbd7a25085a9c8309c66db6ac5fbe6a38475cb3900daf43b),(15,0x1dc1727bb7a61dcb5dd09dc3204de65ed03b0be759fc7d6eee27d52c)] (by rfl)
  have h4 := step h3 [(15,0x5ee1a0d3dc2be2cac1786a02b5aa39407148c29d566d358ddb410ee),(15,0x15ad51e7ff0fe64cf2d15431624085430d9e0c53b5e99fb125244062)] (by rfl)
  have h5 := step h4 [(15,0x85ff8a897b6b29379c9eb9fa61a42e5762ed9d90f68c7837e942c4f),(15,0x6f6554613880dfd568e67682627bb143e26079c6d3c048b6bf7915c)] (by rfl)
  have h6 := step h5 [(15,0x879b0fbf80427cecb14a229c80a160bbf1f65a8a397e30aab98e594),(15,0x10ec1ebb82fc5f498d82769de24a92536bfca59e432426a5c0cd652)] (by rfl)
  have h7 := step h6 [(15,0x11c2aba9f701a688b9aa0b5f80197fc69f178c623ede10d4972dacad),(15,0xfa9efef9367ca8faa1e8632311c888611bd75637027acda715aa6f1)] (by rfl)
  have h8 := step h7 [(15,0x3a98baa83cf8526fca75e84ddf32ef93d1a4a1fba430e8345346126),(15,0x9c68226845236095a4b9bf6261fc8be54427733af01baafabf34534)] (by rfl)
  have h9 := step h8 [(15,0xebb910df14abdd381305e674fbe477525a57e7c0361bd1d3dad2449),(11,0x2)] (by rfl)
  refine ep (n:=221) (a:=8) (b:=6) (c:=2) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by simpa [sumK, lastY] using h9) fun q hq hd => ?_
  rcases pm2 (p1:=13) (e1:=1) (p2:=17) (e2:=1) (by norm_num) (by norm_num) hq (by rw [show 13^1*17^1=221 by norm_num]; exact hd) with rfl|rfl
  · exact cfb (u:=0x1bd33a308c4f45e1b2db62537ec0c18c02be79d28c67e723f7169ad) (v:=0x92d5112040284ba6578d200d8896f0533d9cf6f27564c91c1fe5338) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by simpa [sumK, lastY] using h2) (by rfl)
  · exact cfb (u:=0x79583d3398f727c29e02c053a5c5e3fbb482fe8b04a169848ad61d) (v:=0x7ed41df6745bd799764dc2cd129b7751428f170d979342380c5b698) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by simpa [sumK, lastY] using h1) (by rfl)

private lemma p_223 : ∃ p : (ZMod 2)[X], p.natDegree = 223 ∧ p.support.card = 5 ∧ Irreducible p := by
  have h0 : sqK (mkM 223) 5 4 2 223 0 2 = 2 := rfl
  have h1 := step h0 [(1,0x4)] (by rfl)
  have h2 := step h1 [(14,0x32e46ca6a6a000006ca6ca06a7b07da6b6b77e8ca4880452076d0109),(15,0x4c333fba5742bddedbaa0fc8c65b1d25198bb365ab64a6d6b94198e5)] (by rfl)
  have h3 := step h2 [(15,0x1a53318a0293b5590632dc481d5c298f58cec4e8425134101c359705),(15,0x4b617d23e0f615145f0a0cfc232008d0785b580bbaccf3f86275813b)] (by rfl)
  have h4 := step h3 [(15,0xb1598297548cde79e2c0c759e8f7e9db099e9854f4814b2c854f073),(15,0x53c3f299fb73ab79e423212ba4b9473bf2ff389a7f4c0e7559fdf83a)] (by rfl)
  have h5 := step h4 [(15,0x94131f6549d3a96de72ebabcd2946a445a298ec4624b49b2c17b29b),(15,0x2e7c13f8780fe4d2697b84e09deed0472f2564fbaef527461028212e)] (by rfl)
  have h6 := step h5 [(15,0x1cf69fb0694b341a5ac79629e940172ada3ae0b1fa6adff55362c447),(15,0x5b61edfaa50adf3c5c1b9a6b4d58dba2b4c1c9b5c524188ef8540031)] (by rfl)
  have h7 := step h6 [(15,0x3d48496569775943b92f8473c6e2c7d7431bf538c058cd2c2c810370),(15,0x4e942fa32cdd15ea9c34b9fa7cc819a918a58fe52d95170efec706af)] (by rfl)
  have h8 := step h7 [(15,0x312ce1126709fd30405831a5cec16e921a23fc90a778e95c96d748b3),(15,0x365c4a7f860a59590036677ecd596a89334fc3f97feec9eecbbf878f)] (by rfl)
  have h9 := step h8 [(13,0x2)] (by rfl)
  refine ep (n:=223) (a:=5) (b:=4) (c:=2) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by simpa [sumK, lastY] using h9) fun q hq hd => ?_
  have hqe := pm1 (p1:=223) (e1:=1) (by norm_num) hq (by rw [show 223^1=223 by norm_num]; exact hd); subst hqe
  exact cfb (u:=0x1) (v:=0x3ffffffffffffffffffffffffffffffffffffffffffffffffffffff6) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by simpa [sumK, lastY] using h1) (by rfl)

private lemma p_225 : ∃ p : (ZMod 2)[X], p.natDegree = 225 ∧ p.support.card = 5 ∧ Irreducible p := by
  have h0 : sqK (mkM 225) 10 5 1 225 0 2 = 2 := rfl
  have h1 := step h0 [(15,0x10541791b0bd5b025b8453c5a72ceb9f52d39fd14c330d80000052a46),(15,0x154f521d39f066deb53e97d46e2a85d58a1f425d75f62963a88afb551)] (by rfl)
  have h2 := step h1 [(15,0xaed505fa01270c554c33cbc43b084de5afb6523390c254a53bd7eaa3)] (by rfl)
  have h3 := step h2 [(15,0x185d16c1bc35eb49bff651198ba11237efab8bb99a7fc3a02c72b174d),(15,0x1980cd81709d8bf445e0b1b564b77bc6c741daf5c0938db789d4db5e6)] (by rfl)
  have h4 := step h3 [(15,0x5010f30a44541923598f8e3c49f928826f9b2aed0634ce0c360cf1da),(15,0x553b1a5f31b57b32ed39916d2c4b8fffefdc24757bb3d5617dbfcb20)] (by rfl)
  have h5 := step h4 [(15,0x1e4de906b452b925536bc345ff467312724f1ad0c2a8fb42582173d45),(15,0x1487a83566b43f08cd37272474a49f7ac16cd093373aa5e0a5248d400)] (by rfl)
  have h6 := step h5 [(15,0x1518273977141e2cd2ba2e91ac30d7054c79ff79ba4ce6ebab4651da7),(15,0x791e895a0fc7a1a82e5eefebe419a349066138197a7eba970d2a680c)] (by rfl)
  have h7 := step h6 [(15,0x18706f04cb8d0cca57c0d1a26ca26cb149341c303bc9015ed41904f56),(15,0x1e94fa9ad3e0828e0cb15345069c0b5d4afdecc1c5e9442c9950a54e0)] (by rfl)
  have h8 := step h7 [(15,0x691ec3d59c7301d452a6b2e67c6a77316f41c8f912071329231d638c),(15,0x2)] (by rfl)
  refine ep (n:=225) (a:=10) (b:=5) (c:=1) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by simpa [sumK, lastY] using h8) fun q hq hd => ?_
  rcases pm2 (p1:=3) (e1:=2) (p2:=5) (e2:=2) (by norm_num) (by norm_num) hq (by rw [show 3^2*5^2=225 by norm_num]; exact hd) with rfl|rfl
  · exact cfb (u:=0xc5e91b921eef13a126510857d6826be59d8a2f19fc54ffa4617b5237) (v:=0x11ca1bb0469860afb175333f8bb5350ea2989bf647ef4eb6a54fa817e) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by simpa [sumK, lastY] using h3) (by rfl)
  · exact cfb (u:=0x2519482c7161cb8c438ec2bf5f7fd41c1986ac36e28b653c580b428e) (v:=0xb5ce4d22bd9936a4f54c2910bb3029f414a0b9af5cd59d24a5535fb3) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by simpa [sumK, lastY] using h2) (by rfl)

private lemma p_227 : ∃ p : (ZMod 2)[X], p.natDegree = 227 ∧ p.support.card = 5 ∧ Irreducible p := by
  have h0 : sqK (mkM 227) 10 9 4 227 0 2 = 2 := rfl
  have h1 := step h0 [(1,0x4)] (by rfl)
  have h2 := step h1 [(14,0x35558a53148264c275049a4200972485fac2320da89d4044400c721c4),(15,0x467b1bd0ce69885c3a52358c48ffa5e696e38887d13d7bc70985ed29f)] (by rfl)
  have h3 := step h2 [(15,0x65a7544eb36a8a791dceb22768c046c08cb1ad02a4a4e9531c7fe04eb),(15,0x1b1bed19ab40f8099e7f0d65f13186353e045ea09de7a9c99e6f31a1f)] (by rfl)
  have h4 := step h3 [(15,0x43b0a3bab60d450cedbc270171d2d9a0863c429f8b977fd1cc8404c95),(15,0x205f33048060807a3fa1c22f765936e555c4a201d7049cfc432d34a90)] (by rfl)
  have h5 := step h4 [(15,0x46b2cc69211bb3e07fba2ef02b6cf3d367150dd84af029ab96ca5f643),(15,0x6558b1ad7656a0710d4a49a2ba2768882e0c35bf55de2aaa6f21a7962)] (by rfl)
  have h6 := step h5 [(15,0x5b8ece05a3dedf4c124a93f6fddcc9aba26dda9290aef7412c24e848d),(15,0x277280d805f7d67ba225be980797c522486f1de715d32a44bbc6cc9c7)] (by rfl)
  have h7 := step h6 [(15,0x31d6dadaaca19fee46c68f0b883ff89bf70e167b224cdd360bbc97c22),(15,0x3f3c0fd17dd79ddcec2d60f0746a0055e9f5f10ab43b39a317f94df90)] (by rfl)
  have h8 := step h7 [(15,0x741b464440135b20d7465a2304c848016d8fc02cbbde554f71188c312),(15,0x42a2e230e730cd09aa5adaa075c5dd04384227311c4e84e715e0e03fb)] (by rfl)
  have h9 := step h8 [(15,0x24fad5e2f371182611c37d2be56ce85b7b3204936978c525de0fbd003),(2,0x2)] (by rfl)
  refine ep (n:=227) (a:=10) (b:=9) (c:=4) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by simpa [sumK, lastY] using h9) fun q hq hd => ?_
  have hqe := pm1 (p1:=227) (e1:=1) (by norm_num) hq (by rw [show 227^1=227 by norm_num]; exact hd); subst hqe
  exact cfb (u:=0x1) (v:=0x3fffffffffffffffffffffffffffffffffffffffffffffffffffffef8) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by simpa [sumK, lastY] using h1) (by rfl)

private lemma p_229 : ∃ p : (ZMod 2)[X], p.natDegree = 229 ∧ p.support.card = 5 ∧ Irreducible p := by
  have h0 : sqK (mkM 229) 10 4 1 229 0 2 = 2 := rfl
  have h1 := step h0 [(1,0x4)] (by rfl)
  have h2 := step h1 [(14,0xaf8bcc65b894ec31c25235c032d4adc89e10d5e4b994fc93231e249b8),(15,0x12e9452cbe262fc864e65b48bdccc28ea5c205e110984c7f0804c5c4d2)] (by rfl)
  have h3 := step h2 [(15,0xceb2ca695400df66b5634e4642e521d3e7b4c47d84f420c7fe433f529),(15,0x144d76b5ab8561913a7e45764dd62dcf499a1777f9bfc8a6ddf9ca5c2f)] (by rfl)
  have h4 := step h3 [(15,0x1fd17626cb0eba07505868b883bb953c25b9e14d8310315d17e8fc34a3),(15,0x62d64026280f3e46695cdfec287123c3acb2dab6222321557933e67cc)] (by rfl)
  have h5 := step h4 [(15,0x145456ef915b45f0d53e88d47d0e6921d80566e08bcd5a1049b46021c4),(15,0xe145bc404485b8b0fae8714d507873b5e81569567ec22a6b65686a5)] (by rfl)
  have h6 := step h5 [(15,0x1dc40de7886a07f962891e5449b4da0a54e3989a698d40e268599099de),(15,0x1af9687754a756e85d01b971e5879046cd9cd0c1fc7de7c1864108416a)] (by rfl)
  have h7 := step h6 [(15,0x3e42e1151edebf05e787f7f4e4b577f6aa63fe926b20c44e1c64b96b7),(15,0x1458419c156f9c630aad70eada83b7ff4126870f756aecacfbb711aa7f)] (by rfl)
  have h8 := step h7 [(15,0x111254798f6e8d6872e499e04af55dd371846baebf5d40861de9bdc980),(15,0xe39b020679803e51cb13b496255833c72bc7a71e9bc547bc8d4cf73ac)] (by rfl)
  have h9 := step h8 [(15,0x1c9d523c7ee42dbd9531db1ba84fad7ea535995310c70bed877e376c19),(4,0x2)] (by rfl)
  refine ep (n:=229) (a:=10) (b:=4) (c:=1) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by simpa [sumK, lastY] using h9) fun q hq hd => ?_
  have hqe := pm1 (p1:=229) (e1:=1) (by norm_num) hq (by rw [show 229^1=229 by norm_num]; exact hd); subst hqe
  exact cfb (u:=0x1) (v:=0xffffffffffffffffffffffffffffffffffffffffffffffffffffffe07) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by simpa [sumK, lastY] using h1) (by rfl)

private lemma p_231 : ∃ p : (ZMod 2)[X], p.natDegree = 231 ∧ p.support.card = 5 ∧ Irreducible p := by
  have h0 : sqK (mkM 231) 7 4 2 231 0 2 = 2 := rfl
  have h1 := step h0 [(15,0x3ce01398a000012a0000000001000000012ef5d5b0f909bee6d94839a6),(6,0x421c45d86eba53d202758785bb8b6ff52dc9805df94b5102f59467af62)] (by rfl)
  have h2 := step h1 [(9,0x5f0d86ad31274069e57f54da2280377d42d375b16fcf2a179ca2caf0c7),(3,0x135a03ed7f79628262fa4ff0106b96ba9330ab60da5c5bd9364cdaa1d0)] (by rfl)
  have h3 := step h2 [(12,0x202762b266d368e0826473b1329b48ad5e0fcdbf62c975700ceeece6a),(15,0x108767d40ca3c28fe4ac8f20d6f53bcb6c63315de2d77c862006800e3c)] (by rfl)
  have h4 := step h3 [(15,0x49b61ad26a26e119aa08b821e7a69e51b2298bed5ee1f8a3aef17da177),(2,0x5fbab1a52d8ca8265d577499adaeffcc45816d8c81b4f3d6060d6be04b)] (by rfl)
  have h5 := step h4 [(13,0x3a0c2d27c9880cd0a5edf560a31ff87ed40ad3f908e419977359843b9e),(15,0x59d90b58ff87985f75e78ce5afb8d848c26f775394c84b05ed37d5a763)] (by rfl)
  have h6 := step h5 [(15,0x5ddeaa0776f929e69f35f3ecf94065dabaf6f5ca0998af7aa2340ee3e),(15,0x36293c073d9a9a73e0658115d4ed008cd4c8179765c7709ce19d95612)] (by rfl)
  have h7 := step h6 [(15,0x14b6020b40668d6cc1e23967031d024b9db3df4f83901ca4ab0a2f8754),(15,0x38f9570a2281e0540723f009a163e3c22922b6402e593cc95e6fa1a792)] (by rfl)
  have h8 := step h7 [(15,0x48b15f3fb88bffb2ad3699ca3f8cfa485b7594dab58026e0d36781163f),(15,0x3a86d1f366b191fc127bb73dcf12d37a36bf8f8dc1587415d45a003e5c)] (by rfl)
  have h9 := step h8 [(15,0x4b6caa5b19a4cba521988b68b5cc45eaf1915feafe9944d7b111b3279d),(15,0x5b6db45145016f400003f2db7715db6db44a28b1b834000353601f918b)] (by rfl)
  have h10 := step h9 [(6,0x2)] (by rfl)
  refine ep (n:=231) (a:=7) (b:=4) (c:=2) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by simpa [sumK, lastY] using h10) fun q hq hd => ?_
  rcases pm3 (p1:=3) (e1:=1) (p2:=7) (e2:=1) (p3:=11) (e3:=1) (by norm_num) (by norm_num) (by norm_num) hq (by rw [show 3^1*7^1*11^1=231 by norm_num]; exact hd) with rfl|rfl|rfl
  · exact cfb (u:=0x2f3a8075a9018a0e719b1cf0578afdef9aa1d53289d004137eda2a1bbd) (v:=0x418c2f5e8d16faf783a3820ffbc7b6d23978435a2ad241af5849be20d8) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by simpa [sumK, lastY] using h4) (by rfl)
  · exact cfb (u:=0xda66210180387e705b0ee1e864eebfb3cedbfc4437d8feaf953a4ada9) (v:=0x665dbaa06cf5f9caf4d67d79ad53431b6303b71b2bd50c36e8942d1c3e) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by simpa [sumK, lastY] using h2) (by rfl)
  · exact cfb (u:=0xa93d2584c9b7e970529abb48db006439e47260b22514ea792799c58c5) (v:=0x158d50a4640e712a06ac7c406d65ae7320416a1f6fc82bfe2e28de5c58) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by simpa [sumK, lastY] using h1) (by rfl)

private lemma p_233 : ∃ p : (ZMod 2)[X], p.natDegree = 233 ∧ p.support.card = 5 ∧ Irreducible p := by
  have h0 : sqK (mkM 233) 9 4 1 233 0 2 = 2 := rfl
  have h1 := step h0 [(1,0x4)] (by rfl)
  have h2 := step h1 [(14,0x104018c50010101111111919181180109853b3f5aaa882657c6109c6),(15,0xa4a9882ed651cbef7eb53e2e29581a8e9b6ee702f0e3a48b2463e9658f)] (by rfl)
  have h3 := step h2 [(15,0x2b1fbce5b085e3a9cdefc99be414e692ca3aa0b39131abb0b9f01508f1),(15,0x6471e7b3aca04c4399d7e0afecab9496c1f168d63181b8e3b01fbc2d4b)] (by rfl)
  have h4 := step h3 [(15,0x1f4526408ba758e6936ec0ead4540340700f02a1488302ba89fe20ef593),(15,0x508534f320e7e16b841dc4772fd01fc78416b4d9ea4fac5c7d8471d9cc)] (by rfl)
  have h5 := step h4 [(15,0x7452d1b74c2e495c5f26d6fbf83a86ab218dc0f5729c26c7c384a804cd),(15,0x3c2421125c732fb4a01c15dd67e6445026eff8ea4fd12407457908805f)] (by rfl)
  have h6 := step h5 [(15,0x4288118e90ec85b188f9ab9d37b555471f4af71d6548b90dbb31ffd85c),(15,0x7bdd890906eb45afa53fbf066ca38b90f34a91d73bb783f8cedabe8619)] (by rfl)
  have h7 := step h6 [(15,0x5ab0de5c36e46327127244ea97fb35b7f32f4205e57669170ffefbfe58),(15,0x16e5c315df2cb30694075df9ebeb2a1be22aa31a07e86ef25d1a43d9e8b)] (by rfl)
  have h8 := step h7 [(15,0xdfa343a7f348a659b81cdbc91cae258b739689861cc3a3306a72b97516),(15,0x12505a2025e24f427cf2916d57143059854899be3e4c76236872452e9a5)] (by rfl)
  have h9 := step h8 [(15,0x222aaa9119017a7ff7ff966094861ff7aaa6a37eaba7f73fadfb8dea97),(8,0x2)] (by rfl)
  refine ep (n:=233) (a:=9) (b:=4) (c:=1) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by simpa [sumK, lastY] using h9) fun q hq hd => ?_
  have hqe := pm1 (p1:=233) (e1:=1) (by norm_num) hq (by rw [show 233^1=233 by norm_num]; exact hd); subst hqe
  exact cfb (u:=0x1) (v:=0xffffffffffffffffffffffffffffffffffffffffffffffffffffffff07) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by simpa [sumK, lastY] using h1) (by rfl)

private lemma p_235 : ∃ p : (ZMod 2)[X], p.natDegree = 235 ∧ p.support.card = 5 ∧ Irreducible p := by
  have h0 : sqK (mkM 235) 9 6 1 235 0 2 = 2 := rfl
  have h1 := step h0 [(5,0x100000000)] (by rfl)
  have h2 := step h1 [(10,0x6d5441115c408f3415da780049089ba2681100001049455f3cbe1aa23ca),(15,0x429badda74e2bfc568945f861ee79e325b49291cedf9c8d87238b4a0ee9)] (by rfl)
  have h3 := step h2 [(15,0x1ca957dcab9c0e5360b81c1bf314354f75501f1fd093ca75a67d5acd1f4),(2,0x151339d090a4e068eda0965c3ec1bbc014ba772cb8f22fccc10d9442942)] (by rfl)
  have h4 := step h3 [(13,0x6977b824efcd4494419ba7ab45ee76ac0ee8fcc50b88bf184d5d61c3e82),(15,0x62fd9c054ce966c40bef1994f76fe349f9811b380bc469549b5189d1d65)] (by rfl)
  have h5 := step h4 [(15,0xce162e8935317d94184dc2a73e2cad6a65c303d5ac87066bdbaffd3988),(15,0x51114f5310c003862d502e1a3094e77907bdf6c94f04cc96754266c8002)] (by rfl)
  have h6 := step h5 [(15,0x67e00896ae3732d40693fe01eb1d3d9d32f45181ecf7510dfb418504e0f),(15,0x45927d813d9eeca452a3492b6dedd8f37f54cb2fd091b78f632847480bc)] (by rfl)
  have h7 := step h6 [(15,0x8c390081d95012fdc9b8da22758740a1d82d26658288f086e81edc9c68),(15,0x202a1dd552e7c3cfce5697058bd4aa14e42a7f14205fdc6bb8c841833c0)] (by rfl)
  have h8 := step h7 [(15,0x43f347fffb7223f884e1c0a9c156591c43a5e1bca7927f60879c4851adb),(15,0x6909b8dceebc4956653aaafe08c9452227a38583c93cace96128543867a)] (by rfl)
  have h9 := step h8 [(15,0x7551b0cd523b72f7992800c31aa8809dc20233c1c4b14d1d98b3d6bce22),(15,0x597ff9ba440d574561b0390bf4094fd1f8eb3d8a24692d04704c757a19c)] (by rfl)
  have h10 := step h9 [(10,0x2)] (by rfl)
  refine ep (n:=235) (a:=9) (b:=6) (c:=1) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by simpa [sumK, lastY] using h10) fun q hq hd => ?_
  rcases pm2 (p1:=5) (e1:=1) (p2:=47) (e2:=1) (by norm_num) (by norm_num) hq (by rw [show 5^1*47^1=235 by norm_num]; exact hd) with rfl|rfl
  · exact cfb (u:=0xc91cbc4ccd4a16b01c348712927becadd0d9731f71f3b72c389e5cdbff) (v:=0x7c34e75a5ba3dfc7fe9e22cb39e6189cadf73a499073b3d2989dc2ebdbb) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by simpa [sumK, lastY] using h3) (by rfl)
  · exact cfb (u:=0x96daee03) (v:=0x4b6d770116daee022db5dc045b6bb808b6d770116daee022db5dc045a62) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by simpa [sumK, lastY] using h1) (by rfl)

private lemma p_237 : ∃ p : (ZMod 2)[X], p.natDegree = 237 ∧ p.support.card = 5 ∧ Irreducible p := by
  have h0 : sqK (mkM 237) 7 4 1 237 0 2 = 2 := rfl
  have h1 := step h0 [(3,0x100)] (by rfl)
  have h2 := step h1 [(12,0x104140105101410010001010000151511111040554115515504108b2ea00),(15,0x604d042acec861bf3770bea3723a20fc88dd407c8660c1f72509414a53b)] (by rfl)
  have h3 := step h2 [(15,0x18960c062e823dadd496d383128784228cf65a964c3c18e4aa170463e7a8),(15,0xbb072e00343fbbe875d49af026daafcd49a659f4f6e83aa9aadf34430e)] (by rfl)
  have h4 := step h3 [(15,0x110f7672280703547d6583cb7ca4ffb97b8d9be34bfa2c54301e92c0944),(4,0xd519eb8238dea34f2226706d189679b99bdd3cb616acf5d34e3bd7271dc)] (by rfl)
  have h5 := step h4 [(11,0xe0b196449e090c134c801bdee534dbfeee582cd230d4f7ef3f2d3e49f27),(15,0x1124ae433cc24b17465ab98193823762b32315cd418f12169b6e870bb400)] (by rfl)
  have h6 := step h5 [(15,0x169be64d55e5cac0853dd7fe460e78ae2cea643ac3fcb9e4e31605b5a807),(15,0x1a62a2df237099d19c68a1d97de420889922ab5eca257aa646e7a8f24f5b)] (by rfl)
  have h7 := step h6 [(15,0x92e47d12707f666a3942dca5ade8d8bd1cf75e5c07952cf7493b6529ffe),(15,0x44200b614c0ca7871bd5a00d3f00446b583c8503638ced4d25bbe6d4d18)] (by rfl)
  have h8 := step h7 [(15,0x1b5db064c00ff78cbed49b04e53eb663c4fefab268115d37297eb650b4d1),(15,0x10f3f16a5dadd6919a8142f22f8c027664ca44e071ca1034de41270c174)] (by rfl)
  have h9 := step h8 [(15,0x19513b320e19439dfa91c84284bd6b69f381aecfd06b0b5e6c1a04d03372),(15,0x1d9a359ca443fffc80d662ddd1c334e27f8a1fca3266e017af1af3f484f8)] (by rfl)
  have h10 := step h9 [(12,0x2)] (by rfl)
  refine ep (n:=237) (a:=7) (b:=4) (c:=1) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by simpa [sumK, lastY] using h10) fun q hq hd => ?_
  rcases pm2 (p1:=3) (e1:=1) (p2:=79) (e2:=1) (by norm_num) (by norm_num) hq (by rw [show 3^1*79^1=237 by norm_num]; exact hd) with rfl|rfl
  · exact cfb (u:=0x6809627463dd6c25a71b5c987110b94666a8809270ea649500c0d54405) (v:=0x10d706d932608c71f8524534e24f95342a75bef05105fe43c6605f81881) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by simpa [sumK, lastY] using h4) (by rfl)
  · exact cfb (u:=0x4f) (v:=0x9f3e7cf9f3e7cf9f3e7cf9f3e7cf9f3e7cf9f3e7cf9f3e7cf9f3e7cf9d0) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by simpa [sumK, lastY] using h1) (by rfl)

private lemma p_239 : ∃ p : (ZMod 2)[X], p.natDegree = 239 ∧ p.support.card = 5 ∧ Irreducible p := by
  have h0 : sqK (mkM 239) 12 7 1 239 0 2 = 2 := rfl
  have h1 := step h0 [(1,0x4)] (by rfl)
  have h2 := step h1 [(14,0x22bbb05e57808c7abd3d9049e29e84106021270533764106210203105153),(15,0x268fb77bb09872bed994072e595dcf54a0b129593fe6f3100a099e969b0d)] (by rfl)
  have h3 := step h2 [(15,0x6e0c3ab9c0afe2bf810410e4f9f9ca5341bb87ee9c83e0d2ad1656670b01),(15,0x3d0ede2188820bb7f9cbfaa7e5a2d4ba2a71ba0e5faa5c2e9c2ff91279bb)] (by rfl)
  have h4 := step h3 [(15,0x101057a4545a26393964075c568f6bb83880e8939946137d6532ccc1aac2),(15,0x39c5cc911f3841206eb87aebc113bb8bfafba81a0b0211feaa40e0658c82)] (by rfl)
  have h5 := step h4 [(15,0x17c5164bba5e1e237d55e6a3edf5f6b7510249caaa8a0a025a175b7d0dfa),(15,0x437d5c3830e38a5d2f301a589f572d27f71a82eded72f3ddca593ad46895)] (by rfl)
  have h6 := step h5 [(15,0x2f612492bcbe8fe20dfb721d30c1c68c27d2a25c80fd8b76d789297ce172),(15,0x1907f2a47af69335fde0178b277fb165ab6a42fd694fafba8151483680f2)] (by rfl)
  have h7 := step h6 [(15,0x1a000158766d35372c20d94dffca8113069f3104f0e7c3b95a2fd62b845c),(15,0x4dbfa3f4fa1525f5074d2110e6fcfc40cc6691d148432ac4c1a96fb0ebbf)] (by rfl)
  have h8 := step h7 [(15,0x492134c262f3988a864272036dd7c0c55c9aec8e517c1953a5aaf43e9af4),(15,0x1d4adfc8e52aff28334d371d453306ccc7418a4d50cf5ae52444b410ab93)] (by rfl)
  have h9 := step h8 [(15,0x80d3bf3053682581a6bf8d06ef737fd8771282acf36acb3b6457276c9a),(14,0x2)] (by rfl)
  refine ep (n:=239) (a:=12) (b:=7) (c:=1) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by simpa [sumK, lastY] using h9) fun q hq hd => ?_
  have hqe := pm1 (p1:=239) (e1:=1) (by norm_num) hq (by rw [show 239^1=239 by norm_num]; exact hd); subst hqe
  exact cfb (u:=0x1) (v:=0x3ffffffffffffffffffffffffffffffffffffffffffffffffffffffff83f) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by simpa [sumK, lastY] using h1) (by rfl)

private lemma p_241 : ∃ p : (ZMod 2)[X], p.natDegree = 241 ∧ p.support.card = 5 ∧ Irreducible p := by
  have h0 : sqK (mkM 241) 9 8 4 241 0 2 = 2 := rfl
  have h1 := step h0 [(1,0x4)] (by rfl)
  have h2 := step h1 [(14,0x2210010000100010000111101010110141100140015140c19950d1d100b2),(15,0x941fc3d716759a75dd9d705a9138c761a8f23573b2bb6a67ab5381b5892a)] (by rfl)
  have h3 := step h2 [(15,0x1a3d71bd13f2463d05af0af3605d8d1514a49619bdf812ba2a2f97adf5106),(15,0x1db535aa3890a506379b1e0bacacdfa184b936adc15f92b54e9e64182962d)] (by rfl)
  have h4 := step h3 [(15,0xefd1135d2c7542e45f38ba627a51d1184b71a5973c2245df36e43e57cdde),(15,0x11edd82b9ac5c5db0f052ad32d8a8e4427173b96d4d3b8ddec43961a3917b)] (by rfl)
  have h5 := step h4 [(15,0x410551abf33b31a9c5d52451d497a8568193c995abd6eff0183cfd51ae7a),(15,0x1707ab1d28ead31c4868ff9120b94f4e3d9a5b8de3d234752a5fbcabb3125)] (by rfl)
  have h6 := step h5 [(15,0x3649537c382388acc7bc42b8ea982c1197f4e21fd4017feb226fe4dafa1e),(15,0xfea2871f4f716d243dc272d415b17e5996f48dbc1d4ccced8e4d5fc12462)] (by rfl)
  have h7 := step h6 [(15,0x12329b8ff84501265286330f5bb7a660e5fc794d1c2f301a899d17f7295d2),(15,0x1647de0ec5cfb014b312f935b32b5a3982cf26b4ac08a643e1716ea34d84f)] (by rfl)
  have h8 := step h7 [(15,0x95e6c53ddcfe18664db991c5d36d7d5ae725ceac3c4528c00a278887b756),(15,0x9547bf7d4db371ff64a1ef61291828d8e1b7675d59a6eb8a26f323638b26)] (by rfl)
  have h9 := step h8 [(15,0x782a69460494ece86f2fab16be6ca75b6b73514dffab532528546fa2feaf),(15,0x8a28a28a28a28a28a28a28a28a28a2a28a28a28a28a28a28a28a28a28ae1)] (by rfl)
  have h10 := step h9 [(1,0x2)] (by rfl)
  refine ep (n:=241) (a:=9) (b:=8) (c:=4) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by simpa [sumK, lastY] using h10) fun q hq hd => ?_
  have hqe := pm1 (p1:=241) (e1:=1) (by norm_num) hq (by rw [show 241^1=241 by norm_num]; exact hd); subst hqe
  exact cfb (u:=0x1) (v:=0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffff78) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by simpa [sumK, lastY] using h1) (by rfl)

private lemma p_243 : ∃ p : (ZMod 2)[X], p.natDegree = 243 ∧ p.support.card = 5 ∧ Irreducible p := by
  have h0 : sqK (mkM 243) 8 5 1 243 0 2 = 2 := rfl
  have h1 := step h0 [(15,0x55010511540002460002460093cfaf82d78093cd713c4d7809357135ebc60),(15,0x3b33486f7e1d4ceba2abab0b8ca512e4e44f5e2e8ad08a198bbf0f3cfd0f2)] (by rfl)
  have h2 := step h1 [(15,0x625880ccd9d8ac8fe305d707fdd08fd6ee8470503769194e804990b9d770e),(15,0x4c7f650d62b48dc2dbd77d7b724bea817adc012eb039e0477215a03a249da)] (by rfl)
  have h3 := step h2 [(15,0x2e2278917f23326fa9026d47908fab024612070a067a9eb2d9d148d881cf8),(6,0x36d2e061161f96bbf9fadb7b3dba8f34f2b07ac9d8481bb986dbcee5fda09)] (by rfl)
  have h4 := step h3 [(9,0x75fcd4750aa0a2913fa3162f5dbe7d10947b135014ad29757ee998a48dfe5),(15,0x5737606375bb94037198cf93bee9bb1ed5b5fb92c9f448e38119408bba36e)] (by rfl)
  have h5 := step h4 [(15,0x5665a9892b4a8f64b88d7d7b63f82c8ca4c0697868149268293c229f9e6e0),(15,0x3914f8eec4ecf3ef83eb552192e43f833c7214c4c26c1305d2ee43f46de3c)] (by rfl)
  have h6 := step h5 [(15,0x31e8d0fc771c85b5bc03cc3289c02ab23896e72eda00696a65a74479db04f),(15,0x5ac42f82901193579a689d9397a9bb201be69f47c7aa8f9d7926d6e6e44fd)] (by rfl)
  have h7 := step h6 [(15,0x306fc1de4429e73eaa0f53c880115069c0bd24287198cd257baf0ac942c9c),(15,0x57d678601f8728fb26452e14767c3473ab7ef852999fd333c2b257efcbc4f)] (by rfl)
  have h8 := step h7 [(15,0x3f249a521b228835a6186ef45497d598667e75fb26055efe43027489a2b86),(15,0x4adfb740891be09bb8d8e3445adf07105b44b795343786528ff746f3d99ab)] (by rfl)
  have h9 := step h8 [(15,0x51d1d1d1d1d1d1d1c9c9c9c9393939387878787878787822222223bbbbb0d),(3,0x2)] (by rfl)
  refine ep (n:=243) (a:=8) (b:=5) (c:=1) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by simpa [sumK, lastY] using h9) fun q hq hd => ?_
  have hqe := pm1 (p1:=3) (e1:=5) (by norm_num) hq (by rw [show 3^5=243 by norm_num]; exact hd); subst hqe
  exact cfb (u:=0x5b8184567473c9986300ad844fe6e4dce567d21b832b499a19b90489f02b) (v:=0x182c1aef7ff561cafe0e70697e663e32449dc990bf5c59212264b60fe6994) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by simpa [sumK, lastY] using h3) (by rfl)

private lemma p_245 : ∃ p : (ZMod 2)[X], p.natDegree = 245 ∧ p.support.card = 5 ∧ Irreducible p := by
  have h0 : sqK (mkM 245) 6 4 1 245 0 2 = 2 := rfl
  have h1 := step h0 [(15,0xcefa889544982b18000000000000000000044501005540000000002980387),(15,0xf7647ccea034aa07b5b2056c39e04ae2a5e428fb15ad7f4c36d36d202f6e3)] (by rfl)
  have h2 := step h1 [(5,0xbf66428b8fe28bd18793d4bcb3fc222c2b0d163247caf51833c32feeb04c4)] (by rfl)
  have h3 := step h2 [(10,0x1e2c9b387052acef528b4143679950c1604df6d4251c348e1c25191e0515bf),(4,0x1bc2bb8b74c8791c1207bac6a0617551a58d82b8aa048ab3f547c4bf2ada60)] (by rfl)
  have h4 := step h3 [(11,0x1b345a0e5754ca1ebcb1aa6d8507616fd11c3e5ab666e07f3be120b4c10f4b),(15,0x16fda8e7c68c0104390414e0cac13522473a8a4535f2ef966453ef3d2a7176)] (by rfl)
  have h5 := step h4 [(15,0x1091911c33d1c9dc0f45d2b24772f2e3065f36d70e642618427ba449b01ec3),(15,0x13f91c7bf7637039cec57bf52fe3c82953b99ada26eab1ba5d84902e19c576)] (by rfl)
  have h6 := step h5 [(15,0x686bd462c76379761cb7641a122c45854f0fda7237efc39538392abcb25dc),(15,0x152c4847ddd0fc162ba118ec3f467778223db7a3c16e186ff73f672293881a)] (by rfl)
  have h7 := step h6 [(15,0x11f7183db0bca95f38a7844332c74f8491debdba12cae5d9fdf8453205a6d1),(15,0xf5cf2bec8eda9b82633883ee18f44ba73bac94ec08e73b9db33529914eea5)] (by rfl)
  have h8 := step h7 [(15,0xc3e80d0482394c15f87a0fb79dffe582e6122d949b79f5107de133c596c26),(15,0x35ba5e98f4b1d6920766d7e3023d6cb94c134781b6de69b6bb72452df132b)] (by rfl)
  have h9 := step h8 [(15,0x1fab6372ff176dd63da374e648e9552f1df76023138d6c6ab79976f831ac9),(15,0x9f987dd895b9a6d83a9f1444488132a944087512d9a4c07b642006617f847)] (by rfl)
  have h10 := step h9 [(15,0xc97b25ecbdb882f6b71b8d6f64ba7b2f7987dc5bf31a54975ae289ab5e9c9),(5,0x2)] (by rfl)
  refine ep (n:=245) (a:=6) (b:=4) (c:=1) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by simpa [sumK, lastY] using h10) fun q hq hd => ?_
  rcases pm2 (p1:=5) (e1:=1) (p2:=7) (e2:=2) (by norm_num) (by norm_num) hq (by rw [show 5^1*7^2=245 by norm_num]; exact hd) with rfl|rfl
  · exact cfb (u:=0xfef94ed93006624bc93f8d03df584362b0f9cf5fb395234705c89104f816f) (v:=0x1736ef01333cd4cce6f281c8ad021464870ebd033f4ff112622b1320c0fb40) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by simpa [sumK, lastY] using h3) (by rfl)
  · exact cfb (u:=0x6a96bd63aa8ec8f21ec163fb64ea5e111148598fce587925da51d0454b199) (v:=0x1feb1918d0823985a8b40b61d0905358d31b75a98a063ca888a6d46a07610b) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by simpa [sumK, lastY] using h2) (by rfl)

private lemma p_247 : ∃ p : (ZMod 2)[X], p.natDegree = 247 ∧ p.support.card = 5 ∧ Irreducible p := by
  have h0 : sqK (mkM 247) 9 4 2 247 0 2 = 2 := rfl
  have h1 := step h0 [(13,0x42a000000000000042a100444000000042a0000000000)] (by rfl)
  have h2 := step h1 [(2,0x1004412b4446e6b2b0142a000000042a042a042a00000000000000000000),(4,0xf639949f544cd7d44a1006f7a0f1df97e6c0e952cedeb68e5f73dd956ebe1)] (by rfl)
  have h3 := step h2 [(11,0x796a22043ae19b6501d944e22c80ee40e6a9b0120335ac2d44039a117159e8),(15,0x628c3be9ba431db15a6b0b4257503124b8d40d28bff28ea9d40c5d33b4ecad)] (by rfl)
  have h4 := step h3 [(15,0x6db1537a2e85e2370a514f1edf29f4ff5d4006a34ddc9928aa34c7d0dd87fe),(15,0x6b3acc97f1c2432ee74a659c23a2b27e6a5a56d7f7fb7634a4b21e52fe5a5c)] (by rfl)
  have h5 := step h4 [(15,0x6da1619ad548926638e78780b99294cc700fe261bc9f05213109f322e2e382),(15,0x56e9f8a389d908f9f5a2c326a996051a363e567915fe868f717d380d520702)] (by rfl)
  have h6 := step h5 [(15,0x574fa9e0b94c48dbd88d3663f40cc3776b1aea016ef5be9fb514543f61e286),(15,0x29adacf8675b8a811dd766bf5b50a242ba43deeb45fcddeb725327af7ff5ba)] (by rfl)
  have h7 := step h6 [(15,0x702bba0b36cdd3cdf21695e057d227ccfe8ca889360712cfcfdd9dda95164d),(15,0x58bc247c2e5bfd85160170015894922a8b7a3c4bd334ba4dfc108531e6b70b)] (by rfl)
  have h8 := step h7 [(15,0x1f06a7cfe1af609f542fe791aacae46ed76f376b010d5ed9b5848142d5fc87),(15,0x6f88f4163ab21f4f6ee4da4a6db57af7b6b1291cb89fbb7998ae7d150c1cee)] (by rfl)
  have h9 := step h8 [(15,0x3ffe89f15013f5de69eb8e65a33f297e8ead831e8616986bc1ee6d3c1d4338),(15,0x546dacaff38dd92b36732420a68825c91494f59c46ae5b34d6ba923792a522)] (by rfl)
  have h10 := step h9 [(15,0x228a3cb34596a7722cb3344e25b2f7e8a5b95e6aa3e2c09bbdeb54a0e40b05),(7,0x2)] (by rfl)
  refine ep (n:=247) (a:=9) (b:=4) (c:=2) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by simpa [sumK, lastY] using h10) fun q hq hd => ?_
  rcases pm2 (p1:=13) (e1:=1) (p2:=19) (e2:=1) (by norm_num) (by norm_num) hq (by rw [show 13^1*19^1=247 by norm_num]; exact hd) with rfl|rfl
  · exact cfb (u:=0x5d6e07d1144a9f3e0d43265240faf8742b69cab70da581902b1c89399c62a) (v:=0x77e998ed07d214854868d0eb273d4f67df73a66d4b10de65ca6f0e76d20941) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by simpa [sumK, lastY] using h2) (by rfl)
  · exact cfb (u:=0x373a2d88ba210959f308b1ee04d012ed772d9e3408ff7) (v:=0x6df6fa4a90ae6a0298dfa2fea78beceb6c6edfe6fd06f166cedaf36daad0ad) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by simpa [sumK, lastY] using h1) (by rfl)

private lemma p_249 : ∃ p : (ZMod 2)[X], p.natDegree = 249 ∧ p.support.card = 5 ∧ Irreducible p := by
  have h0 : sqK (mkM 249) 7 4 1 249 0 2 = 2 := rfl
  have h1 := step h0 [(3,0x100)] (by rfl)
  have h2 := step h1 [(12,0x49849849923be00000000000048a73477c995e100110000000),(15,0x178d662b540a49549eb0d36a9f9caf8073f9bb14eb2bc00520040f3ccd5ad0d)] (by rfl)
  have h3 := step h2 [(15,0xdc08a1c49a980040a564b93694b863eab563019d75907bb3704eb67dd48718),(15,0x5e85326916093cf9f4478b83e820ec3fc7db3507f9ae5bd873ff72f4ffd6)] (by rfl)
  have h4 := step h3 [(15,0x1f4439b36cb6156f1b014e1cc4a68ea926ae2aa1786cfe8596987e410b73bb3),(8,0x3ca5d496b048d5c861b8f71879681c2b2cde3b1c40e723cefdd288dfc11d41)] (by rfl)
  have h5 := step h4 [(7,0x7ef9f4fc7e4e0905d09ec7dd213b5e0bc183f18abfb6ef8ce26d3f718c6501),(15,0x1b601ca3887e67a02b9d1f4d2812dae6dd5d7ccd54c288e4722e9192d7047d1)] (by rfl)
  have h6 := step h5 [(15,0x12c620a923179d6ca845c62f6984496d999a5bb76f4494f409b62fbb2b91a53),(15,0x56c5ee61763222753a0811faa53017a5528176941dafed15ebccc0db2cfdac)] (by rfl)
  have h7 := step h6 [(15,0xcd7ebdb21d0cd8fb638567b9a7b1d5fe5db165f24a943d0e4b969b7941d0c6),(15,0x1f15eb311af8f76bf5d09b46604eaa05421fbff0904566ace687ffdf4c0dbdf)] (by rfl)
  have h8 := step h7 [(15,0x12d5e56f128d4759c8b2a667448a8fd5197f508da4427400593af49838e9b7d),(15,0x13b941faa7342461d49b6da75e122fa697ccc77e5da626c04fdfc5b262bdd4)] (by rfl)
  have h9 := step h8 [(15,0x173b63ac4ffbaa507ec01a4ce553c5abba327307ce7f58a02d9cd855a6fe6c),(15,0x1ef7a9c3755e93613e04585edb1d337b4ba033f60d3f19eceb94675fe184f65)] (by rfl)
  have h10 := step h9 [(15,0x1dddd95de3514595e6c8be306368d77399b18f0ecf6d86051f81ec85eb93674),(9,0x2)] (by rfl)
  refine ep (n:=249) (a:=7) (b:=4) (c:=1) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by simpa [sumK, lastY] using h10) fun q hq hd => ?_
  rcases pm2 (p1:=3) (e1:=1) (p2:=83) (e2:=1) (by norm_num) (by norm_num) hq (by rw [show 3^1*83^1=249 by norm_num]; exact hd) with rfl|rfl
  · exact cfb (u:=0xe363723935ec30b9b2a63a507541cd71fc523435e1a75c9eded5899ad44ef) (v:=0x98c6217f417d6977f709e1e15467fbfef026df01095804043a21b355d543c0) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by simpa [sumK, lastY] using h4) (by rfl)
  · exact cfb (u:=0xc1) (v:=0x181020408102040810204081020408102040810204081020408102040810269) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by simpa [sumK, lastY] using h1) (by rfl)

private lemma p_251 : ∃ p : (ZMod 2)[X], p.natDegree = 251 ∧ p.support.card = 5 ∧ Irreducible p := by
  have h0 : sqK (mkM 251) 7 4 2 251 0 2 = 2 := rfl
  have h1 := step h0 [(1,0x4)] (by rfl)
  have h2 := step h1 [(14,0x10002ff76c40000000000000001045454140440000000),(15,0x764cf21ccdaf8b3dc3e9d4377e97bfaa3ae6cabeb1339ce2b915763fc8b8557)] (by rfl)
  have h3 := step h2 [(15,0x14d482becafaa415c789804ddf99a20e425e180f01b0a7dc21633ab92acae9c),(15,0x4b26be9ac99ef2b58dc5eb8415e489423521c5f3c71104d4610f1802795cded)] (by rfl)
  have h4 := step h3 [(15,0x159ff17edd139a55458c706188223c997a2dc03f040a06f8cfa2708a5878a08),(15,0x7860a72be493d8844d3b538bed07a163eb46067d08a2ba02317041e1c14e1ac)] (by rfl)
  have h5 := step h4 [(15,0x45ffbfadc499798397c627283c9822936ee89a20b806d3e4d2a07771871584c),(15,0x7fc726b3a71a0d82088f1f76060a894a31a1e71946ddb3efa9ebdbf6b48b1f0)] (by rfl)
  have h6 := step h5 [(15,0x6ad6efa7e35a654a2e34d665c15253076a53499f1c87d3b2deadb244dd14672),(15,0x563d9fc291ee83eb43b77543391178667e10920cc43d50c8fb6a417474435aa)] (by rfl)
  have h7 := step h6 [(15,0x2ade52a4a717133b536166c42735f84f67af6615763c9bde83877760080caa6),(15,0x3c2a7a5c7f76dd7e7d2405589f4da3f2e9f86fe5b16acbcc1a66bd89a00e804)] (by rfl)
  have h8 := step h7 [(15,0x75699426a94ac52923a9f7b3a9640b0212895a7bd8ab5390d8d5e771adc4e8d),(15,0x3ba7a568434cf54a4ecfd83b91021fec5de728bd480c4db545d8fe1de95ece0)] (by rfl)
  have h9 := step h8 [(15,0x1c7975f667ff875e895ba7eda8bd11f9aa3bc1b82e1a30d4869b0a1288472a5),(15,0x151503f6b5fd60d424fe9a2acefb589e317154bd12b0f6e1fd2240511085c58)] (by rfl)
  have h10 := step h9 [(11,0x2)] (by rfl)
  refine ep (n:=251) (a:=7) (b:=4) (c:=2) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by simpa [sumK, lastY] using h10) fun q hq hd => ?_
  have hqe := pm1 (p1:=251) (e1:=1) (by norm_num) hq (by rw [show 251^1=251 by norm_num]; exact hd); subst hqe
  exact cfb (u:=0x1) (v:=0x3ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffc6) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by simpa [sumK, lastY] using h1) (by rfl)

private lemma p_253 : ∃ p : (ZMod 2)[X], p.natDegree = 253 ∧ p.support.card = 5 ∧ Irreducible p := by
  have h0 : sqK (mkM 253) 7 3 2 253 0 2 = 2 := rfl
  have h1 := step h0 [(11,0x100000001010001000000)] (by rfl)
  have h2 := step h1 [(4,0x1010280000000000000000000468046810ba00),(8,0x17ebeefcc62b29082abf9013d07d30ac94692119878debecc5d35260042164b4)] (by rfl)
  have h3 := step h2 [(7,0xe2dcf281883c963d894daf1c7e4cfced6f1cf6d17058db6dff27f07c0eb5fbf),(15,0x88c2b3a5d68e29fcea8aac7c22d800a064bbed48f6c2807bd5fd99afa404ae7)] (by rfl)
  have h4 := step h3 [(15,0x176b98139a4d2211050c616e98b09c66b7512366ba44abde7a73a494dcfaa1ea),(15,0x39b4520836f572668b5ab3b266c16d0441f2099c05420d0e0f72875cc17df7e)] (by rfl)
  have h5 := step h4 [(15,0x82b2591c4665ac660915cdb3ebe0ff4a0f248574184256969bbf7694230778f),(15,0x4071f075490a8da6afb7aaa8b93a065409430454aaa86f22688b42e7a2efafe)] (by rfl)
  have h6 := step h5 [(15,0xd11fa4cfbe111ce8debf9b1fc725c02c5c7b34c3c684d67f671a396047cb8bb),(15,0x1c969f385ff687a218aceebaf2a2ab8d026c8117af652f284f0a227dc6234239)] (by rfl)
  have h7 := step h6 [(15,0xabe1b7d49053b8c5b7d36739008140794a91b62a9f8c60d5354b0ed6f6374a),(15,0x907ee7fed2734013c675574126bdbbefa53a0b7315789a978c4d1df5892e171)] (by rfl)
  have h8 := step h7 [(15,0x3a38f8a7d68613e310525c9db8b3a0da28280a7ddfe70a6f69f701c9dd25f1a),(15,0x12f9f9c867e57d68658d436e83d5046fd477ba311525d0ede58e9b52ae2bb6b8)] (by rfl)
  have h9 := step h8 [(15,0x6e6e681decef4d8725ac48597b1abfcddd9843483c62a983f637f55524144a2),(15,0x10ff35ee2e467d6a732a1a894a24615a09f17000a7f6e0865a2fe29d30186c58)] (by rfl)
  have h10 := step h9 [(15,0x152a39931f877d00366e9cd3ccebdf04e4369e673968a03cc925c3d2bbc866),(13,0x2)] (by rfl)
  refine ep (n:=253) (a:=7) (b:=3) (c:=2) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by simpa [sumK, lastY] using h10) fun q hq hd => ?_
  rcases pm2 (p1:=11) (e1:=1) (p2:=23) (e2:=1) (by norm_num) (by norm_num) hq (by rw [show 11^1*23^1=253 by norm_num]; exact hd) with rfl|rfl
  · exact cfb (u:=0xa750356f6a468ade679fd5ea5c713ef9227976da649c5b645be320a0462723b) (v:=0x13b48f0f1082086db4acb4507ba6a2d9a76d5384408b7357812ee97ca1813955) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by simpa [sumK, lastY] using h2) (by rfl)
  · exact cfb (u:=0xac75b18ef5efa11b4ad5) (v:=0x158eb631cb26ccb11d0150abe6b376abd56754396c9355dedffc55293a04aed4) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by simpa [sumK, lastY] using h1) (by rfl)

private lemma p_255 : ∃ p : (ZMod 2)[X], p.natDegree = 255 ∧ p.support.card = 5 ∧ Irreducible p := by
  have h0 : sqK (mkM 255) 5 3 2 255 0 2 = 2 := rfl
  have h1 := step h0 [(15,0x5b0000000000000000000000000005fcac)] (by rfl)
  have h2 := step h1 [(15,0x48496a987167b005b6a9bd1f93c16995e0dd2a5dd6e81a8c1d0dfcea3db19d94),(15,0x3da519cbe8f2b45625ff24307e3b72ea18a9c69d380e4b3e857516c71283c625)] (by rfl)
  have h3 := step h2 [(6,0x5f69c91cfdb7361483168dab5d6f3c5f589bfeb15a7a99165119fc4301dd01b8)] (by rfl)
  have h4 := step h3 [(9,0x1aa9e8f9b1e44b20b68642b22d0970f088561c1febdce30f20ab32f02575f782),(15,0x7a2e441fcef1e28b3f1797bba5367fdd9725a634743f9c46e10c5be017781e83)] (by rfl)
  have h5 := step h4 [(10,0x192d08e7d6ae06daa23e76705cc0557262957d488efd763c9f0743c1df09ca08)] (by rfl)
  have h6 := step h5 [(5,0x58b11441801a31cdd55251c6866e3fea873dfd21dff9f443477cb3a1987c7e34),(15,0xba7623141f4c89d5d04224a46c8a7acb631e65c5b6c0f876b08e98a6701835a)] (by rfl)
  have h7 := step h6 [(15,0x14e5b1cf68fc4d75b0047d83a2e078473594fbd6a96bdad4f9885deb03235fc6),(15,0x4690772c2fc3ec988b8828d8d4bbfdf236bc00069fdc4f2e5febb2048647a804)] (by rfl)
  have h8 := step h7 [(15,0x504e5793b86f80167d3df6387eb6c6c4b7e24c5861238c907978a212ebe6d3e),(15,0x52a5e6d9c4078a624d729745342229165be4b0d3e79db69417732e236cad6746)] (by rfl)
  have h9 := step h8 [(15,0x59c00b508683a5d315ac9ce4ba18716f8cc3bd6a5dafc412928bd56f25251800),(15,0x147400d414b0a77aec9974b5dd014c395fb461de53dbe4ee3ed026d1fef03ada)] (by rfl)
  have h10 := step h9 [(15,0x699fe8992811d15ebe0023a72276e17de42e1f4863a3b4e7fe5ad87bc0828815),(15,0x4ef4cac200b8c9986ef6da65c4b1c3ed320ff19b722625c7308bb1baf860d79e)] (by rfl)
  have h11 := step h10 [(15,0x5555fc9ba822a83eae4ab788f313f48c05aafc84ef5415b7376aabdb580d77e8),(15,0x2)] (by rfl)
  refine ep (n:=255) (a:=5) (b:=3) (c:=2) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by simpa [sumK, lastY] using h11) fun q hq hd => ?_
  rcases pm3 (p1:=3) (e1:=1) (p2:=5) (e2:=1) (p3:=17) (e3:=1) (by norm_num) (by norm_num) (by norm_num) hq (by rw [show 3^1*5^1*17^1=255 by norm_num]; exact hd) with rfl|rfl|rfl
  · exact cfb (u:=0x3a65952ba250a21afeec0cb07cee376e5f8a7f2810924cb11985a23e60259a3) (v:=0x17b1516c3b5fbfdd6a65685fbbf76d453ba29d8588fc912c12cc6ae188e137f7) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by simpa [sumK, lastY] using h5) (by rfl)
  · exact cfb (u:=0x23e29b35dd94c28efd264223776b188c72df45c4dafa590b6d3143a64d903fa7) (v:=0x5d164674218c6739b6bfa4cd94de9ad1884f83a0d3c3cfd0d8da254503b2c07d) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by simpa [sumK, lastY] using h3) (by rfl)
  · exact cfb (u:=0x35ea7da67e1548adc4374d8b870a58b639) (v:=0x78ddb900d6bd7f6a8779f1305370de7a54ad7e859357fabe91919f4775838b7e) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by simpa [sumK, lastY] using h1) (by rfl)

private lemma p_257 : ∃ p : (ZMod 2)[X], p.natDegree = 257 ∧ p.support.card = 5 ∧ Irreducible p := by
  have h0 : sqK (mkM 257) 7 6 2 257 0 2 = 2 := rfl
  have h1 := step h0 [(1,0x4)] (by rfl)
  have h2 := step h1 [(14,0xc1f79d6171b4899503ef3ac2e369072f4000000000000000000000000007a3bb),(15,0x1d7b5cdb65d8933ef53c4439eef8555d531b85a077610cb9852a4aff08c6dacef)] (by rfl)
  have h3 := step h2 [(15,0x1f4ba2447fe34a66fdaad3a95a62ebbed835675f11ebbe2bfcd3c5570bc5347bb),(15,0x1e30357a0f66756a6b2fa7e8c115999f76dab6a5e79c3a1e2e6af031e82c1ecb9)] (by rfl)
  have h4 := step h3 [(15,0x418fe3c3bc23ce942ee8377a4acd83bdaaf03f43cf2f125d57137a7fce4da224),(15,0x1cb972f8f9c5d5e580b9a2d853219aea85da3a04a6b4da8c7ff3d49d2851291ee)] (by rfl)
  have h5 := step h4 [(15,0x1d1338ee96ce84f4a2785c1e9f5f11b358e4101963a0fc0f1f5df0d6bf5915a85),(15,0x1fe0390d102feec8214d524d4030fa96266fee5aee9b65f3dd3fca5ec064d0794)] (by rfl)
  have h6 := step h5 [(15,0x145d2c6ffbbd8fb0fb743fb27839ebee4df0449a932c4fa9866c17a6f5426fe46),(15,0x114552e7356a7410672ebf08a839ac627e89b74939d758016264f46394b400862)] (by rfl)
  have h7 := step h6 [(15,0x13165bab9237e924537eb41177a5e18340ece1549591f18f1b693c9cfcde9a392),(15,0x37cf56b4044e6ad311a6b1b76d4a446d860e709937b1b4bbe98d998853a4033a)] (by rfl)
  have h8 := step h7 [(15,0x1096dd2a75170482f83760cf905ae045119c53440fe32d93231643e526d5e7b49),(15,0xa8baea2c20daaf63c69f86742a423b9fd1399bc18c2050b683ef0c2addead91a)] (by rfl)
  have h9 := step h8 [(15,0x5a91397c326d2c91e5a1870382ff8e16c5623ee5e857c0a28949b1c0cb6318),(15,0xc69a036358ab884ad1fe08a38d91e2e8a2805e4df700daf1d04a1308f5bb655d)] (by rfl)
  have h10 := step h9 [(15,0x13f0cfc33f0cfc33f045411504541150433f0cfc33f0cfc335045411504541139),(2,0x2)] (by rfl)
  refine ep (n:=257) (a:=7) (b:=6) (c:=2) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by simpa [sumK, lastY] using h10) fun q hq hd => ?_
  have hqe := pm1 (p1:=257) (e1:=1) (by norm_num) hq (by rw [show 257^1=257 by norm_num]; exact hd); subst hqe
  exact cfb (u:=0x1) (v:=0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffde) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by simpa [sumK, lastY] using h1) (by rfl)

private lemma p_259 : ∃ p : (ZMod 2)[X], p.natDegree = 259 ∧ p.support.card = 5 ∧ Irreducible p := by
  have h0 : sqK (mkM 259) 10 6 2 259 0 2 = 2 := rfl
  have h1 := step h0 [(7,0x100000000000000000000000000000000)] (by rfl)
  have h2 := step h1 [(8,0x4602a8ca480ee26c602a8ca480ec066e082280220a2a008828a80220a2a008a39),(15,0x1de33d0b1d2d3583aef87455075a2e77c4590e9911f504ed015b836e3d3b7786f)] (by rfl)
  have h3 := step h2 [(7,0x5d12fff843438dc7153fcb55dd2982e85183b04b26c14a6bb36b3b5a6342ab30a)] (by rfl)
  have h4 := step h3 [(8,0x3d93abaed612a7eaaf4ac6cff2ac1d977b99b37079abcab23f3de4054f2ead6ef),(15,0x423c94932dfc68c2f8d0475c6b0589c6c1533657fbd408ecfd0cebcd13a4a8dcc)] (by rfl)
  have h5 := step h4 [(15,0x434420c3bce2f4e48954840292cb77a77a657ddb8dd8bae3a70912e708062d391),(15,0x539917ff7553c6e7359d97f7784bc1c39fe12aaac9b259d43e7d5c469bd07f93d)] (by rfl)
  have h6 := step h5 [(15,0x77540caf60593c7c6f8a48cc0abcc44cd9300fc83d0aa05e70adb1bb2aa015794),(15,0x6bb06243382294b71dd964ffa2d9373126d675c5646c92a11712d879319bb153d)] (by rfl)
  have h7 := step h6 [(15,0x736ded9796b81a903eb93029dc4b48ede015b8f368da0a7897555919927aeab6d),(15,0x55bfc4a2782d04ad657c6cfdcf9adbdfccb7bccbe18d4858057ff30983fba11a9)] (by rfl)
  have h8 := step h7 [(15,0x566cb19d7f85c85814340ded33c6183d3c4f7860d2c8f814037899b020e457600),(15,0x4e1d895223f28eb23900a6426fa9560b0518ab5b5c998b34af039a94adc6a9c0b)] (by rfl)
  have h9 := step h8 [(15,0x4b6f53d57f2ee5d7e2043aacfcf4c0bf7c16fac9b4614e6665787db77fb116e0e),(15,0x6bdf845f7344e01e3f5bd3a5bed3e0b50f03a308358c4d0710c77de47181d4572)] (by rfl)
  have h10 := step h9 [(15,0xca7afabef9aa01c1e3e9f801e2eff2c7d240d053c2cb5b4e8b2199947cdac5ad),(15,0x6ec15c6a37df7614ea5297ab894b8c5af687abc2a548f4d29fd41687d01499436)] (by rfl)
  have h11 := step h10 [(15,0x5a0c4bc5621b2f15886cbcb81764f23d647aca6e14dc28f591eb229b8537002ff),(4,0x2)] (by rfl)
  refine ep (n:=259) (a:=10) (b:=6) (c:=2) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by simpa [sumK, lastY] using h11) fun q hq hd => ?_
  rcases pm2 (p1:=7) (e1:=1) (p2:=37) (e2:=1) (by norm_num) (by norm_num) hq (by rw [show 7^1*37^1=259 by norm_num]; exact hd) with rfl|rfl
  · exact cfb (u:=0x1b0bb6a01a397e3778016bd4f544129c0c7d8264b011959863bc35e187d163835) (v:=0x3df3d0fe87340ef429981e99710295599367b4455e0eda747f8a8b31d83cb63b4) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by simpa [sumK, lastY] using h3) (by rfl)
  · exact cfb (u:=0xd631263d86b949c9666a008c0f88a5fd) (v:=0x6b18931ec35ca4e4b335004607c452fe5631263d86b949c9666a008c0f88a5ca4) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by simpa [sumK, lastY] using h1) (by rfl)

private lemma p_261 : ∃ p : (ZMod 2)[X], p.natDegree = 261 ∧ p.support.card = 5 ∧ Irreducible p := by
  have h0 : sqK (mkM 261) 7 6 4 261 0 2 = 2 := rfl
  have h1 := step h0 [(9,0x68800000000000000000000000000000000000000000000000000000000000000)] (by rfl)
  have h2 := step h1 [(6,0x10ec6bb6c939b3cb1ec6bb6c939b3cb1ed19102f306440bcc19102f306440bcc75),(15,0xec510f805bdfef540b0c50b652fe1167a50094132431c0daa4d5ae674d2f90238)] (by rfl)
  have h3 := step h2 [(15,0xd8e1886c4d3f50ce8ba8bf54d466d19631ce4e6a17f85ca36870df83727452c77),(15,0x1f8ceded7cd80e5e073564af163b5e4cc77de03128f00bbcc95427e67bce27a3c0)] (by rfl)
  have h4 := step h3 [(15,0x339ac2587ddbc2fc3e43e6e634b1c1323fac8c3de1ea5e793c77890b2b681c0d7),(12,0xd50b4a92ed613dd12443927d6e7a683c4787e28f3fe872fc09f0c7fd101725fae)] (by rfl)
  have h5 := step h4 [(3,0x33600f417fa6ca041f1299b54a640b7cbdb63382dcfcba150ddd2a9eb43bdf867),(15,0xa7ec884a6dd05f65d0ab9336dd0db9567a849d65018e14f6ce22d8887516560bd)] (by rfl)
  have h6 := step h5 [(15,0x193679799abf2b60326e7aa4a40d54f39dca2c80494713abb6255034cab48fb75e),(15,0x10c499fe130cc9e83c51c77f44eefb58f222bc21e7e0672c9cf668016874e620a9)] (by rfl)
  have h7 := step h6 [(15,0x1283869b3ee31f24bf090d96acd3b01a3bf0ff9ec6bf984140ac7ab1c18f4d5c60),(15,0x247f288ed6499b19f21ab75d98de3bdf2aa197bd32fb2f568aa0c5e54b14e805b)] (by rfl)
  have h8 := step h7 [(15,0x2df4011963c99cc1d09a58c4cdd3d01078e2840e132b2f5d7c72e5d9774fdf67c),(15,0x3fb1d3472fb80ce722250e02bd344a09e03da9ff29bbd98d7e60b7f404a37bdae)] (by rfl)
  have h9 := step h8 [(15,0xffeb1f8c92bccedda6825f28fd6664acc5cc6443d3ade7d84e04a73e7ec0bd91e),(15,0x69a9583380a1da2077b5291de274d4eeaad384089abbcc8b2e8f6b8d58002faaa)] (by rfl)
  have h10 := step h9 [(15,0x10c5da7faaa89dc04e987ef31fd359a7ccc52b4fa4965342a93d9a3af5fa455459),(15,0xa88200a20a20fccc3f30f64e61273a9c6b70e8992e3b83f07e602a002a20e9c)] (by rfl)
  have h11 := step h10 [(6,0x2)] (by rfl)
  refine ep (n:=261) (a:=7) (b:=6) (c:=4) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by simpa [sumK, lastY] using h11) fun q hq hd => ?_
  rcases pm2 (p1:=3) (e1:=2) (p2:=29) (e2:=1) (by norm_num) (by norm_num) hq (by rw [show 3^2*29^1=261 by norm_num]; exact hd) with rfl|rfl
  · exact cfb (u:=0xf48f047ceb9dd72e384d7ce92e72e34ffa627c2136071a509835fdac1e2048f5) (v:=0x2e93eac253e5e1dca55dbc4e2ae72e7cd60462e848d0bb47e619a7da6e755f13f) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by simpa [sumK, lastY] using h4) (by rfl)
  · exact cfb (u:=0x3ef0605c650405cde55e9af306a9fd81aed34cd067d0fc3afae5a166457c770ff) (v:=0x16f2f2e58fb23e64c242e7840c95bc293cf496efe034f162b4f83aed8f9cea1fa7) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by simpa [sumK, lastY] using h1) (by rfl)

private lemma p_263 : ∃ p : (ZMod 2)[X], p.natDegree = 263 ∧ p.support.card = 5 ∧ Irreducible p := by
  have h0 : sqK (mkM 263) 11 5 2 263 0 2 = 2 := rfl
  have h1 := step h0 [(1,0x4)] (by rfl)
  have h2 := step h1 [(14,0x1efa98b871235af32fcfd4b5521ab4e404c07fabce73e03335bbea088b82ed9542),(15,0x57b494caede5e7dcac0143c26ad014a699b3e9d4adaa8773a2f96cc2f21f4ed0b6)] (by rfl)
  have h3 := step h2 [(15,0x193ef2217256e03b6fb595bcc1744732e4f92f84cfecc40f2ad89a770cacc02ea8),(15,0x6b802899c47707e11126a51b63d4f62a988fbcc0b05c001ae7e4df648f9c408521)] (by rfl)
  have h4 := step h3 [(15,0x616c2064cdaf71693fa6c4f8b488e2e339bb0ca9052361656760df5b687b2c98ff),(15,0xd97dceca2415d73f282c39f25515f24966f27e76696d6073b254fba2a31271378)] (by rfl)
  have h5 := step h4 [(15,0x5bb0b876042e63760c97c7267ccdb2ec425f8e9b67870bfd6be0b09ec4f21bed4a),(15,0x2d5cb8a57784468a35705a6e296768d699614d52b311604047352fa46bd6808e27)] (by rfl)
  have h6 := step h5 [(15,0x5a91d990f82c2dd2c2d66d63d2cd98685c16e4ae154deceed8e0f4de9573256bd6),(15,0x1cf8fa687f21216f44f9d8b1a403ad50f1ca6344aa6ac727628e3dfc6bd8c997bc)] (by rfl)
  have h7 := step h6 [(15,0x2fb21fc41ca6b88e6ff66e34f4acf637e5b5e1a7b03963b7345394eecf2f0f6549),(15,0x6e8ecf60d9715b358f598156f9d73551aefbd88925ade770b2bca972893d925d85)] (by rfl)
  have h8 := step h7 [(15,0x37d9334147b6232ddc13f644cd7e474a8bea4870bd3c15485397206227ef4ef6cf),(15,0x12c77b7f067765770cfb2aec7714ae2a78b1e32789e1f10974bde77c5bca439ecc)] (by rfl)
  have h9 := step h8 [(15,0x27e46030dc8237da38d976a19665adbd677d87c1dba4288ef953a7a772f6276e33),(15,0x3b67ec07cb77dc6f0cf427428931bea5e6fa81d634e8833de90e3f9c6ed9d557a7)] (by rfl)
  have h10 := step h9 [(15,0x22d4aaacaa16a1d16f00668e0b41a1e885c700f3c1bec84e7a091c7a2a5111476f),(8,0x2)] (by rfl)
  refine ep (n:=263) (a:=11) (b:=5) (c:=2) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by simpa [sumK, lastY] using h10) fun q hq hd => ?_
  have hqe := pm1 (p1:=263) (e1:=1) (by norm_num) hq (by rw [show 263^1=263 by norm_num]; exact hd); subst hqe
  exact cfb (u:=0x1) (v:=0x3ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffc0e) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by simpa [sumK, lastY] using h1) (by rfl)

private lemma p_265 : ∃ p : (ZMod 2)[X], p.natDegree = 265 ∧ p.support.card = 5 ∧ Irreducible p := by
  have h0 : sqK (mkM 265) 5 3 2 265 0 2 = 2 := rfl
  have h1 := step h0 [(5,0x100000000)] (by rfl)
  have h2 := step h1 [(10,0x196efefdea7a796efefdea7a796eff968011786eff968011786eff968011786f867),(15,0x8b9a63abf66d3375d67ac0c8b88b8ab4671d055eeafcae26cfab7f9b20dc1131f3)] (by rfl)
  have h3 := step h2 [(15,0x17e8bb1490be70e57f576698acad0a7825fc6c390dbbf1f211b27a462a93046678a),(8,0x8f5d4781994718cfdc28ba74bf395bc0e8173a9d1a424ef86cc386a25e0dc68d2d)] (by rfl)
  have h4 := step h3 [(7,0x13fc59da25c426d4c3749d8542689971ae781a85555231f89f575390b96c0c94602),(15,0x12edd2b808897bc2de56e91d8875d64504126e19c1934416a3efdb7cb85a5d20ce0)] (by rfl)
  have h5 := step h4 [(15,0x1bb1fdd481871595b2d2ac0936df51c49d029655f5681ad70412049857a3d7d6745),(15,0x17b3a9bd1eac5359c597ffeb8a03d7d05931105f4a6b260b70b2e97a572db4fbffc)] (by rfl)
  have h6 := step h5 [(15,0x159e5a3da9afa15c12a7f720a327172deecff4252396efc95a1adf823062f03a644),(15,0x1795a110c62abe8ab79124615d3eb48069f7e79ea078988a5202dc42d87f0b21580)] (by rfl)
  have h7 := step h6 [(15,0x888c48ac25cd8545facfadd00399dca06cd889740ca002ccd803306b07e29160d7),(15,0xf12b1f76fc29506973954146558699091aa46838ef0b6494d20db38c13ceb24b35)] (by rfl)
  have h8 := step h7 [(15,0x1e520048ddf05843d8e0b06300d5e3a9f77836d287e3aca42fc9c8a3c772caf7e53),(15,0x1005cefd9e90e86a24881df2473c14a4b0ccfbae56fcffe527bb32278e53f1ff6ba)] (by rfl)
  have h9 := step h8 [(15,0x7c1d8f3e31942e8cb47b22c2ba5c27d356a0f8c0798b22176a1e1c6397a142fdec),(15,0xabb5c320733e64e9cb80d2fe8a77c153c17a4c569ff2e03238597ad166a3469343)] (by rfl)
  have h10 := step h9 [(15,0x17a12696b9a9f3f64c2f3743532bb0c4de37e02d1b48644d55d60b48162c356bc06),(15,0xaa99fe360448a63480112d0dfcc00655fff0eeff31b60b83d8044175e48073ecd1)] (by rfl)
  have h11 := step h10 [(10,0x2)] (by rfl)
  refine ep (n:=265) (a:=5) (b:=3) (c:=2) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by simpa [sumK, lastY] using h11) fun q hq hd => ?_
  rcases pm2 (p1:=5) (e1:=1) (p2:=53) (e2:=1) (by norm_num) (by norm_num) hq (by rw [show 5^1*53^1=265 by norm_num]; exact hd) with rfl|rfl
  · exact cfb (u:=0x145fb941a0cadc31844613546f60637862fd5c8c10c65069524d9cd9abb9bac498) (v:=0x5766ff9bf13e4e11b400ae20183d789ce089e656792f33dd1502167b5f5c7a6a5b) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by simpa [sumK, lastY] using h3) (by rfl)
  · exact cfb (u:=0x152926f) (v:=0x2a524de054a49bc0a949378152926f02a524de054a49bc0a949378152926f02a5) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by simpa [sumK, lastY] using h1) (by rfl)

private lemma p_267 : ∃ p : (ZMod 2)[X], p.natDegree = 267 ∧ p.support.card = 5 ∧ Irreducible p := by
  have h0 : sqK (mkM 267) 8 6 3 267 0 2 = 2 := rfl
  have h1 := step h0 [(3,0x100)] (by rfl)
  have h2 := step h1 [(12,0x1477f1e0c4ed862d729e6ef887679f60287546c09cae72889a6172d366e7751c3f2),(15,0x76525c51842a4ab656999cefe3e95a53209cf0db1494acd3ba8a8389143180810d9)] (by rfl)
  have h3 := step h2 [(15,0x6782dfae3e788694adb12ad6fb26707bd6fdb284f0bfa0705e31d943c371e01fa46),(15,0x38076a1fbd3cf62aea03ffbc5947479d7a4d0ab7ef90ab8f2a4c56c1f1306dfbb2c)] (by rfl)
  have h4 := step h3 [(15,0x6fbd5188865a72e5835b347d4fffd96c742180d2ac26cca0283f5054dcff831776e),(14,0x1286982ecbd44cc8e8879f140c6ca3a439ae673b8a85e4d912c0cd1199f888b12a0)] (by rfl)
  have h5 := step h4 [(1,0xca9e28fe6de9b6148d40e48a83914170924a4598768af3498d7e10ac424f16c785),(15,0x31da7c494f0b86a0f9dc1910aa50c47d7d7754dea01dd11b3774b4f420fecaea31d)] (by rfl)
  have h6 := step h5 [(15,0x4975abada51ce2734ed635de624ef91f2121ab3a9bf2fdaa69d3f78dd2f360e93b),(15,0x74b0639c553fab19bab364309f14311e5903a6f0c99729f40b247e2352bb32863f9)] (by rfl)
  have h7 := step h6 [(15,0x21d0d48071ac8a9437243d4cb0228d4b27a29aa9ed35761b7f67d6b384a1f2f2b7),(15,0x75bb18e16778992786b4729f7b8e86ebf4746a01842137354d2eab022ecfafdb4b3)] (by rfl)
  have h8 := step h7 [(15,0x25f9e4d57a385bcbee88f8e36d7dc7bddd54de59e736af96846954464421ead9805),(15,0x482a963b4f0ff843d98f0de05aba9034bee8881af1a0bef87c74ed65403949f8c08)] (by rfl)
  have h9 := step h8 [(15,0x6ff8dead9030e67ee3d7148ae8cef05e7ed7d8f8aafa308dd6f70c9e56b9000eb72),(15,0x6fa612888343d11d7e84f00742bb5c9503fd91588e256618cd4a37ec1a790415ac)] (by rfl)
  have h10 := step h9 [(15,0x7360126e6ff93eeb74918c6ed8c061058752cd5277a0e3b9c757048a0e477f63a15),(15,0x3aaeb6ab1e54678b1c87a6fd5683240359e83fa6ad1bb4d0c2d65a1b73efc637644)] (by rfl)
  have h11 := step h10 [(12,0x2)] (by rfl)
  refine ep (n:=267) (a:=8) (b:=6) (c:=3) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by simpa [sumK, lastY] using h11) fun q hq hd => ?_
  rcases pm2 (p1:=3) (e1:=1) (p2:=89) (e2:=1) (by norm_num) (by norm_num) hq (by rw [show 3^1*89^1=267 by norm_num]; exact hd) with rfl|rfl
  · exact cfb (u:=0x1928fd7aa1a7097bf857a91357951c617b1e916a0fc50891449fc102fb9484f7c9) (v:=0xd56843dc9f473f5d90d77573438153f402414d84bfa594f0080c1786bc9f927760) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by simpa [sumK, lastY] using h4) (by rfl)
  · exact cfb (u:=0x57) (v:=0x2bd7af5ebd7af5ebd7af5ebd7af5ebd7af5ebd7af5ebd7af5ebd7af5ebd7af5eb97) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by simpa [sumK, lastY] using h1) (by rfl)

private lemma p_269 : ∃ p : (ZMod 2)[X], p.natDegree = 269 ∧ p.support.card = 5 ∧ Irreducible p := by
  have h0 : sqK (mkM 269) 7 6 1 269 0 2 = 2 := rfl
  have h1 := step h0 [(1,0x4)] (by rfl)
  have h2 := step h1 [(14,0x1bc532c15f1b65db2cdf41057ddb2dce50157ddb2dce50157ddb2dce50016888073d),(15,0x11cb872225f3cc6c641436db96c6ca1c8ab362ca6b2c7e48afb4c08bfac5ac904715)] (by rfl)
  have h3 := step h2 [(15,0x110eddafeb2a91602227cf3f923ce5db7b7725c473d9188acae53f4f8e5ebab0bb14),(15,0x14e268fa95fa973f06706046c577bf15977f6211000002421eaa34d445c06aaa33e3)] (by rfl)
  have h4 := step h3 [(15,0x1063a197bc6749edb8fc59a19d88eb4be6040d63f114671e91d223aec037a7b0de8),(15,0x1521a38947f46e7cbde8c1edfee05fb0b64278297641a203d386b50bbd923d91416a)] (by rfl)
  have h5 := step h4 [(15,0x137c6073255d2ccaaaaf6e2552a8c58be7b63e37d1396e5a2574c23829e7da651de2),(15,0xcfa741a39a4c14611485501bb009cee07dc59b89b491f57097ba49e08aafb7e333)] (by rfl)
  have h6 := step h5 [(15,0xfde9a56bdf6ac27512737e538664401d88ae1a866c6338f00b9ce4f253302e83303),(15,0x17f3e315a18ff7cddc7c5a51236cbf6b36b918f492433edda8d378e8a442c8aec6d3)] (by rfl)
  have h7 := step h6 [(15,0x169c3f6882ab7515cb159fcb8f62ac82dd40bd872035854c1b38bc04e46dc60e40ef),(15,0x76b52f9c199deae4fd4ff1fa8ad76be479f4a58972ca47d24ad7751defce337b328)] (by rfl)
  have h8 := step h7 [(15,0xe309b8f1c35e41eaf4172a61d1d13608a2363d6051cf7e64768f9f6cc70b191c21e),(15,0x1f2fb87b34d8de34d72f52092d1caf47b951592c4a1e981c50556efd0557abc9ec1e)] (by rfl)
  have h9 := step h8 [(15,0x1b4909cc5505470b69990ab083f0160fa6e7c8b7457e2d44bec8aa6ab3f7ea1e38da),(15,0x1eecf9d290041d1f1a583db3bb42c6014574d7903f3afb7ba05014ca3daf042e06a3)] (by rfl)
  have h10 := step h9 [(15,0x1482651aa45b16f2ad804650bbbaa29790128d220b8d9912daf7ce44f0c84bcb0d37),(14,0x2)] (by rfl)
  refine ep (n:=269) (a:=7) (b:=6) (c:=1) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by simpa [sumK, lastY] using h10) fun q hq hd => ?_
  have hqe := pm1 (p1:=269) (e1:=1) (by norm_num) hq (by rw [show 269^1=269 by norm_num]; exact hd); subst hqe
  exact cfb (u:=0x1) (v:=0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdf) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by simpa [sumK, lastY] using h1) (by rfl)

private lemma p_271 : ∃ p : (ZMod 2)[X], p.natDegree = 271 ∧ p.support.card = 5 ∧ Irreducible p := by
  have h0 : sqK (mkM 271) 11 7 6 271 0 2 = 2 := rfl
  have h1 := step h0 [(1,0x4)] (by rfl)
  have h2 := step h1 [(14,0x29bf1d1471440c687982ef4daee779c230a730ca7078da545d7160beae1cdbaf6bce),(15,0x6d0c0890edf34127798767f50919f21221fda31bcf9b1363035216e696d3dae08414)] (by rfl)
  have h3 := step h2 [(15,0x48ef54485bfc1325fc127ae4162fc0de099d82afdda86be16452dd3e2f99a56d5934),(15,0x1bdec08151d9502d4eca1b63589845d9bc62a8eb6a9477768c5a114387cd5fa8edd5)] (by rfl)
  have h4 := step h3 [(15,0x7bb5f90f4e366f19ec00c786095dccdfe7dc5b9e1df0d61b3d354077f1eefdcc3fe5),(15,0x208af9f07cfadcafd7f8250fbe2cf7b5cbb3a391806eeaff2f5a467dd3d5dd6fe49e)] (by rfl)
  have h5 := step h4 [(15,0x3be9d8a9cf28a976a1ee391e1b88e797ca97cf6bb8ffbbe3df662441d9cd15f64417),(15,0x3da9f4ffe6559406ce367d35136dead207b5b5032bfe7f1d615e75a4926c3f7dbc02)] (by rfl)
  have h6 := step h5 [(15,0x247739d625a79f5a8cfa2519ea3685220156233fdd14c55e575ec5e1d04a0b222d8a),(15,0x4f13003319e59e294fdeb1f2ab270bb6cf9d4509834bb799e455e107232d35945bb9)] (by rfl)
  have h7 := step h6 [(15,0x45c5a3e4f165df170da15e1d5ec0855013cb796477c93a9ab5c7a83d8c3b3a01c28c),(15,0x1a606deed5e2fa0ee420ad4390a8458edac6bae644aaa3167c68f625f23fd8f74e93)] (by rfl)
  have h8 := step h7 [(15,0x66a51bdd0641919a4c325975ae48055b11ed3f7d232840f9cb19652e71ddc87994f5),(15,0x6d44b20f4a335bd08ea54569d335335186b811dd2e723a6e1e12b12ec1380e3dab8c)] (by rfl)
  have h9 := step h8 [(15,0x2830461ca2ae44903fe74de80796a7736bbf1c0f69e99cb06dc3fae8d6567598be90),(15,0x8adee158b2b399f6c59df0e44703924df05ad3a75a8cc849a8d47e4a2261646b36)] (by rfl)
  have h10 := step h9 [(15,0x7a958f914d7fe645ebabeb1276b8db2744ac8862b841bb280d74352fad9bd088d5bb),(15,0x24924924924924924924924924924924926db6db6db6db6db6db6db6db6db6db6fc2)] (by rfl)
  have h11 := step h10 [(1,0x2)] (by rfl)
  refine ep (n:=271) (a:=11) (b:=7) (c:=6) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by simpa [sumK, lastY] using h11) fun q hq hd => ?_
  have hqe := pm1 (p1:=271) (e1:=1) (by norm_num) hq (by rw [show 271^1=271 by norm_num]; exact hd); subst hqe
  exact cfb (u:=0x1) (v:=0x3ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffc20) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by simpa [sumK, lastY] using h1) (by rfl)

private lemma p_273 : ∃ p : (ZMod 2)[X], p.natDegree = 273 ∧ p.support.card = 5 ∧ Irreducible p := by
  have h0 : sqK (mkM 273) 7 2 1 273 0 2 = 2 := rfl
  have h1 := step h0 [(15,0xd6d407c15384500412951687d0468391044111155416d45545505792ae992042955f),(6,0x102c757caf75e1035d823c8c39bd8cd659856d0b0c9bdfa8c37a66afcc199c00b80cc)] (by rfl)
  have h2 := step h1 [(9,0x1135239374d3283f9ee2ec22e7844584d185de4b5946473b2eb8db38987d2a361cc94),(9,0x6f6e883c59f6d0b469781d5f01c78dfcc50d5bb3aa1f30d858f4c0a9b4a9384424d8)] (by rfl)
  have h3 := step h2 [(6,0xb620f056c2ab4cf8a3b78a3bec76cbd099c88800452182d657af6b9e0726bfabbd3b),(15,0xa73a009c521c08f6a34fb0862df2ffacaafca6540cb8e7abb132837f96ebfcfb9f79)] (by rfl)
  have h4 := step h3 [(15,0x1145fa26b55d82666003c0795bd593f1457977aaf4f0f61cf1e3960ca3c6ae4e93714),(15,0x1f6d7ef6b485f61d0e7dce50623ca8a758fcd467b99f4cda3327d336c5498890cb75b)] (by rfl)
  have h5 := step h4 [(1,0x140f38ef456d5e6e8fdf43e41f2521e91c6300a48c62b94274e1909bff1bb34fe71c2)] (by rfl)
  have h6 := step h5 [(14,0x5635a32315d4e1120273a35f9e45c8aae5e68642c8af5983aeacbaf4675f7d0b33c4),(15,0x162acb43a0a0fb6db69719f6533ff5e43d582e23dfee0a07c5c73104b6b0b547fd80)] (by rfl)
  have h7 := step h6 [(15,0x1a0448210a3fdf0b900e52a68e69d090e34bfa9a60e56300b513464fa097159c45783),(15,0xb3e78f49b2f6dacbe7ab144f4503c21667eca6d9442a23f99f4b0843c42d4efdbdbd)] (by rfl)
  have h8 := step h7 [(15,0x75e80fcd1895b42e112e17074cf2d0bbec8d0b9d0278cd9536a5bcb15097bf2ea48e),(15,0x17d420f87806122acbb09e0cb1c00294e5003f2b9aaf2d65a10e7be37f89b6649f744)] (by rfl)
  have h9 := step h8 [(15,0x1011e23b9f9d2e5c0fbaf9b5dc485af5e60c52e9146b5fc9a04f1532d88c9533787ca),(15,0x11e578ff935517e2dedddfbe415a291e8ae4a77d0d67bd516254f0ae64b829e12f5d6)] (by rfl)
  have h10 := step h9 [(15,0x1543c5a098ada684050bbebefcb1d67412a4dac5c6d427d868c0d82781162ac7ce3e8),(15,0x140c29819b12d29919e7fa6cb4919beb04fba520670eded673f1ba48d4b07274e1990)] (by rfl)
  have h11 := step h10 [(15,0x1205eddba125b359ab37f02c72bf23572a5da48544dbd788f69799f8d0a1f6922c32),(15,0xaaaaaaaa800000001ffffffffffffffffffffffffe80000000e0000000080000002f)] (by rfl)
  have h12 := step h11 [(3,0x2)] (by rfl)
  refine ep (n:=273) (a:=7) (b:=2) (c:=1) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by simpa [sumK, lastY] using h12) fun q hq hd => ?_
  rcases pm3 (p1:=3) (e1:=1) (p2:=7) (e2:=1) (p3:=13) (e3:=1) (by norm_num) (by norm_num) (by norm_num) hq (by rw [show 3^1*7^1*13^1=273 by norm_num]; exact hd) with rfl|rfl|rfl
  · exact cfb (u:=0x2de4f0be32b20c07e769bcd68c6a195453615116872d8562405223b8ca098f3609db) (v:=0x4997e107666659c5d25b238eb9ca563964bbd15e0224446d72856dc223c4f97a13f6) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by simpa [sumK, lastY] using h5) (by rfl)
  · exact cfb (u:=0x22b571af501f6bb7b8ebaac42cb0bbf729b3300f3473fdda411a5c2f630a84607ab5) (v:=0x1d3ca5e7d993989331a95574d08d091cf300ee4675e530391404427c25e68b01677c9) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by simpa [sumK, lastY] using h2) (by rfl)
  · exact cfb (u:=0x5660de362ca2be63755b5f569dd3ef1ebdaeba8a6316a5b976eb3cbeb9e964508f39) (v:=0xade49d1f73d5dc4677b399e49771c5fc82f46b07d03235f4b5fa4a5ca695b70f2f91) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by simpa [sumK, lastY] using h1) (by rfl)

private lemma p_275 : ∃ p : (ZMod 2)[X], p.natDegree = 275 ∧ p.support.card = 5 ∧ Irreducible p := by
  have h0 : sqK (mkM 275) 11 10 9 275 0 2 = 2 := rfl
  have h1 := step h0 [(15,0x6ecb1c11c8a73e9254cd5f586793bb348b2a18576a451cd9704f04414286db73d5270),(10,0x1758a8009d68fbe3e727d49c4a8007a532cf87d7d00dc49cc932a231de7683a1bb4d4)] (by rfl)
  have h2 := step h1 [(5,0x4201a4ad1c7597d66c666239fb94120851c4d7ea3f7a5aee6512b1db22a6939702d5e),(15,0x38563a6a317a2e9bbc4f1ab1db256b476109096774e12f55712deddd3601fcfb1eed8)] (by rfl)
  have h3 := step h2 [(10,0x183f8dbbd30ac934ae7ce9a5d05675e2b4646029fff1e96a9ee2b9c8bb71337a361d3)] (by rfl)
  have h4 := step h3 [(5,0x5c4605e6b78c0702a1d622aee33f561cefafd286888f8c64891ae4d304cfc1179a448),(15,0x13be85d85c277ee7bd5d82031c4c7293e7981c1422dc506b62e613f058baa5d9fb485)] (by rfl)
  have h5 := step h4 [(15,0x349c89160ded153249aa380ea66688f810a2707465976b04cca4191c912ef69f299c4),(15,0x587c7139a23226569aa862cb25cf7ab4a92b9c19fd02fb8f100b71818864869e5946b)] (by rfl)
  have h6 := step h5 [(15,0x498cb1474485da77b882e431e7b20efdfed3c2db64fe6695fea506a395e8362d9acbe),(15,0x73cff8dd8c2b0ea19ce4aec33c76d4e1df178083a31f49421b20725fc2bdc09510ba0)] (by rfl)
  have h7 := step h6 [(15,0x633f62c6cbbe8f5dda1244cfe28b599193a0b8941ade482e7849d4dda861b930b09e7),(15,0x2ece86499ea6a7a77ab4b46a5fe2187ebd25236e1f00ad6d29b7441c35b2edf2b87b0)] (by rfl)
  have h8 := step h7 [(15,0x7afdebbc28d4a8deaf0cd882df5dd74bdecded26ffa83ca116b0e8681553e624653c1),(15,0x603facd0c181890431ece877c1152ca34f74f77bf0b75127cf5a4b43b7e479addab89)] (by rfl)
  have h9 := step h8 [(15,0x53c79cc64a61d27ebdd9844ef98d17d6312d8c3170b0477f8aa80c69c9d9db1ddb7ae),(15,0x4580e815eccb6dfa7a709cab488c16ed1a499e96eb16eb5bd6d6fcef5eddcf42d8cd8)] (by rfl)
  have h10 := step h9 [(15,0x2e87613074feae8d21fac4c6e9a1fa3a7d2c671b4d8bfc0ac99be311bcdce7589656e),(15,0x1bc876a1e94bde5640dda599fe300c1ab0c3e74680f8d235529acf5ed5f3cdde49dca)] (by rfl)
  have h11 := step h10 [(15,0x52148521484a128ca721c9765b90e6bb8c0060190e4254114011863bacb7095e593e0),(5,0x2)] (by rfl)
  refine ep (n:=275) (a:=11) (b:=10) (c:=9) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by simpa [sumK, lastY] using h11) fun q hq hd => ?_
  rcases pm2 (p1:=5) (e1:=2) (p2:=11) (e2:=1) (by norm_num) (by norm_num) hq (by rw [show 5^2*11^1=275 by norm_num]; exact hd) with rfl|rfl
  · exact cfb (u:=0x470ebfbf3a56cebfc6004889fa69757ecbee6424b8d629353b62d63a6b057818067d) (v:=0x3d6714f6a5eb422ca5a2f8d0738973d2f851debce9cccb2babb424400b23415d246bc) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by simpa [sumK, lastY] using h3) (by rfl)
  · exact cfb (u:=0x5c1a6654d12a284d1623c1d72e9163e6127311fcf9d9524a3f4b914dceeb0b0f38f) (v:=0x2087ca369c8c79a26f1ad2fecd2be0a6ee326f698ba0e6348122333f446cf7546505) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by simpa [sumK, lastY] using h1) (by rfl)

private lemma p_277 : ∃ p : (ZMod 2)[X], p.natDegree = 277 ∧ p.support.card = 5 ∧ Irreducible p := by
  have h0 : sqK (mkM 277) 12 6 3 277 0 2 = 2 := rfl
  have h1 := step h0 [(1,0x4)] (by rfl)
  have h2 := step h1 [(14,0x90115112107490405ca0d90299500f73a04a2d9055487146412014004138b4c002c),(15,0xd4a20298d01384bbaef70595bb13263c675392c3bd44bb6e8bfd86f757902c7982567)] (by rfl)
  have h3 := step h2 [(15,0x949122e62e847b75be32e08e8a27da51379dda788ff36a8e5ee05bdd578fcfed58730),(15,0x4d70e4fd48e518c62b9f80e9c102813cbf750c542c9d5f19aa808e61303c6f56e708e)] (by rfl)
  have h4 := step h3 [(15,0xca37a7b96e0fc2fccdeef4925db94e3a518c6ad3c310d0ee524144171eb8af7cdefea),(15,0x3be59ab9c703163f528754290486b089953def5d5c6babe7b6e38774bdf16f2df3c4e)] (by rfl)
  have h5 := step h4 [(15,0xec1a81989733e5856f270d59ab497da4278b6f07684fe6106ba56e9d8002d425df747),(15,0x19bb11821bd4fe1958d08a1551bc71176c6d6441fdc2722dbf536ab82f1b31518a4fb6)] (by rfl)
  have h6 := step h5 [(15,0x1d03dea1c14b5477197b6888fcd737862c399156544d4794d0010f40c28e90a30bdc89),(15,0x42069a2dc10a9ecca353f06eec291cd6b4ef402b382cc79edbb685d40f180a08456ea)] (by rfl)
  have h7 := step h6 [(15,0x98f4f28236142b48e894acf0459bc0422e40a8729ef8faf38449e98e3728bde08efd4),(15,0xd1189c5390c339c957165ce7725ac5b06ee17a26f60ccc471369c0039021d4f36587a)] (by rfl)
  have h8 := step h7 [(15,0x10c2e3177093ccf9d3b367ba47d3775200163b9cf7a683022a1909efcd78aa57fc22aa),(15,0x153a70cca4b1f11a805633892010a6440c932f530b0361d1d28e5baa53f9f256a93e63)] (by rfl)
  have h9 := step h8 [(15,0xe4d9e0fb6b3fd06792fdf8a2d2f1d3d30628726fd24d59a28eecfa05f3479da141fda),(15,0xfb062ff2534fc719756aa67b219b205388a722dd6f365dcc2957297c4f9333da38219)] (by rfl)
  have h10 := step h9 [(15,0xcdad2f0668cf29282f7fca550e64f390e33a1170c89315e6dbdf8f44aafc68f08cef4),(15,0x12ec9cbb666fd99bfce6f733bdea80df5c86f989be42cf4e184ef16bd1de4acfba54bf)] (by rfl)
  have h11 := step h10 [(7,0x2)] (by rfl)
  refine ep (n:=277) (a:=12) (b:=6) (c:=3) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by simpa [sumK, lastY] using h11) fun q hq hd => ?_
  have hqe := pm1 (p1:=277) (e1:=1) (by norm_num) hq (by rw [show 277^1=277 by norm_num]; exact hd); subst hqe
  exact cfb (u:=0x1) (v:=0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff81c) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by simpa [sumK, lastY] using h1) (by rfl)

private lemma p_279 : ∃ p : (ZMod 2)[X], p.natDegree = 279 ∧ p.support.card = 5 ∧ Irreducible p := by
  have h0 : sqK (mkM 279) 5 4 1 279 0 2 = 2 := rfl
  have h1 := step h0 [(9,0x660000000000000000000000000000000000000000000000000000000000)] (by rfl)
  have h2 := step h1 [(6,0x60600000078007806060000007800780000000000000000000),(15,0x56f5df64d2692344a683bcc2818370e5f1e861b09a7847121fa05672485a75f838aa82)] (by rfl)
  have h3 := step h2 [(15,0x25039b293fb226aac50b9b25c766d19d508a7f2b66c63362901cd96bfaa7b3a5eb682),(15,0x7833e051c21574a45faafdf1813b9af34019cd6ca2a79fb57c013a380708c86d1e9dcb)] (by rfl)
  have h4 := step h3 [(15,0x257b093c56fb593f61507fc01398cebe808f16ddd7d7a4cec2ae9d274240ba64d81226),(15,0x710f9c2dcd2eb31d7fe98e912ef4a8409824e94bb3a57f73e45300a332a2e43ae55850)] (by rfl)
  have h5 := step h4 [(3,0x793bf2d904368a2c58c0590e9e39e39e8f7e06e12b5b80dac23ae296b9dfec91ec8ff9)] (by rfl)
  have h6 := step h5 [(12,0x336f3a1a9e0d13e375a205a0eb90f1d825c1f48f066f2d010d7d2fb73ed26cbc49f994),(15,0x123d29b50c2c292b8a7bec2ed0ccdfd644efc71b175179517f940ce85d541332983068)] (by rfl)
  have h7 := step h6 [(15,0x503cc6a2ba3bd4f9c67d6ac842b0b4af4b5aa336235441ef1400b137e9a847d6c816b8),(15,0x2e684433ff2b8cfe688cf6642513ab2b4dea090e42821c60041f703cc28e78d62df933)] (by rfl)
  have h8 := step h7 [(15,0x64b44467e5dbbc9ddcfca47c1af3614a4484e33a627e667c008e5b34aab01063638b5e),(15,0x196b031f77a6028bfcbcf1006a3a0c7714014a2baf57a05d5a6c6dac80dc4e10d88607)] (by rfl)
  have h9 := step h8 [(15,0x55e37d1a34e9514f0838a40374b581e7d7c73dc5d5ab3e2d14b8a254273cae139f1d2),(15,0x4d0aee7a4979f1eec7aa3bd7800b7cefe0323931f1f2fc43eb0570e0d66b101e7a309d)] (by rfl)
  have h10 := step h9 [(15,0x3c515dc785fcc7f0c45aa0972cff5733febc9678a94f609a28adfbf038fca9ffe29047),(15,0x47d8ef31c24db23327ef3a03389962266c261ddd2c02731b64d65c93629871669de0e2)] (by rfl)
  have h11 := step h10 [(15,0x534bf6c6d202503a01935de313bba300972b6696dfcedd8df62f676b6560651c18ce0c),(15,0x3333673577fdde33ff3eac033e51aaa0004ff00a291f9e00cf80c48200041900010226)] (by rfl)
  have h12 := step h11 [(9,0x2)] (by rfl)
  refine ep (n:=279) (a:=5) (b:=4) (c:=1) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by simpa [sumK, lastY] using h12) fun q hq hd => ?_
  rcases pm2 (p1:=3) (e1:=2) (p2:=31) (e2:=1) (by norm_num) (by norm_num) hq (by rw [show 3^2*31^1=279 by norm_num]; exact hd) with rfl|rfl
  · exact cfb (u:=0x340b95e683fa1e2a51cfdd8d0fe9a46d9f19acf5ead7283c8a0de9da7f1487e0844266) (v:=0x586088fef436e3333af6d9f425392fa359110b5bfc5e7d1f743bc4bec692daac377dd1) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by simpa [sumK, lastY] using h5) (by rfl)
  · exact cfb (u:=0x1023bfee6ec00fda2f042be104430f21c2e0b4f92adf560af53847585e01) (v:=0x3c41b18f900014618cc3a08b44b0e5df09e04a03a31a9e06de44bf2df775e22bb36119) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by simpa [sumK, lastY] using h1) (by rfl)

private lemma p_281 : ∃ p : (ZMod 2)[X], p.natDegree = 281 ∧ p.support.card = 5 ∧ Irreducible p := by
  have h0 : sqK (mkM 281) 9 4 1 281 0 2 = 2 := rfl
  have h1 := step h0 [(1,0x4)] (by rfl)
  have h2 := step h1 [(14,0x1a454dd72ba049b44da32be195f19c0495f2fa214d96f7e58813f3b054304462fa06fd1),(15,0x49a1585ec6100217aad673465612950909d0b413ff95e10e77ed63cb140fadbb364c46)] (by rfl)
  have h3 := step h2 [(15,0x60a4fbeb6678701eb55d72c8f19062b68c2c84a88cdeacbc3745488af997d6c935ead7),(15,0x1141c1625445f68a71db83899003f38de2a13d7e2dc014e0a9cf6dad27a6fad62ce2fd2)] (by rfl)
  have h4 := step h3 [(15,0x566c1a48bfa37bdc18fd121eafe98c1149533310a4f086ff2705ca286abef9fc3ae326),(15,0x1a0752621575abdc9902f2da5ef03e8d9ba996057e5221c74250c047f53796fa4238025)] (by rfl)
  have h5 := step h4 [(15,0x149ddc54ae159b9cc38904dade4cf7218af4c81f40229490e58cd0f021b60ddadcb0392),(15,0xd152c7b1386269d5b07e24038cb7613c025da47fcb92ea88a4043e68c3b1a24e9af0)] (by rfl)
  have h6 := step h5 [(15,0x1fec9946f5f986df9a69169a05dc6d6c8a34a6bf2570419a2a07081ea9871acd09ba2fb),(15,0xa7b9c1d55c1eb1595726095aa25fcaabbde366f3b278d5691c6c4b315e54ee5de69b61)] (by rfl)
  have h7 := step h6 [(15,0xae685af80b20bf502854da690ee91c1fc34f43e42bd56198b31435c9677df2f409d15f),(15,0xeb41f7017db41e9e4f29185e165af95458d3978ed9afd8e5e877de5802ad045f0c8c47)] (by rfl)
  have h8 := step h7 [(15,0x1874352bcc4dd13ed970a4c2f1d5ab2eb2a099ec5328865f085adb67d446440a52ebca0),(15,0x241e197414d03c6f9078ff15839ba0778621f75a2b72cfb2350aeb940921378035cc2f)] (by rfl)
  have h9 := step h8 [(15,0x1980be4deea7af9dc53f850d8332b78eb329635a06dc02e8ecd07a324897f3a75f5c220),(15,0x1e10efd68950ddae30aecc6b77e1d260979a8fb1b09460978c1a8ea061fb90a94a89d81)] (by rfl)
  have h10 := step h9 [(15,0x1f2dfb4614eefc7a9321f34bcb294445efca0860799dd5ef768a9525d196fe2ba39cfe5),(15,0x8a460612d801fbf0905f1d06f132f1ca3135b990f6010fc974608afb627996ea43f528)] (by rfl)
  have h11 := step h10 [(11,0x2)] (by rfl)
  refine ep (n:=281) (a:=9) (b:=4) (c:=1) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by simpa [sumK, lastY] using h11) fun q hq hd => ?_
  have hqe := pm1 (p1:=281) (e1:=1) (by norm_num) hq (by rw [show 281^1=281 by norm_num]; exact hd); subst hqe
  exact cfb (u:=0x1) (v:=0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff07) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by simpa [sumK, lastY] using h1) (by rfl)

private lemma p_283 : ∃ p : (ZMod 2)[X], p.natDegree = 283 ∧ p.support.card = 5 ∧ Irreducible p := by
  have h0 : sqK (mkM 283) 12 7 5 283 0 2 = 2 := rfl
  have h1 := step h0 [(1,0x4)] (by rfl)
  have h2 := step h1 [(14,0x77b4b4ae76a63315597325a1d8199b597ef583c8cdcbcc8cd94812c7456125231637d8e),(15,0x5396a4508a314488ba22c34fae5ffa1f23ec16fd8cf182ec05f443c5e9bc0684241ee)] (by rfl)
  have h3 := step h2 [(15,0x1baa6fdacf9311843842d70fa2f4fd1460ced96f40e57a1cd3e6b1076b3b52bbd792d2f),(15,0x7846d4f3c9e5bcdefc7eff0fefb29d181e0dc3ac211325e93cad40934eda42d3318301a)] (by rfl)
  have h4 := step h3 [(15,0x644c30973c7a903d2aa235110b19895ac1ed9c7a034a02fb37419a1a95aad639f24cba5),(15,0x7cd8921f62159cb3e2778e2602ab0ab0f5a5ffb59825f5f3cbed372fdd182a7dc73f10b)] (by rfl)
  have h5 := step h4 [(15,0xb4a00818b7f876268aeac2c505b65ae7f5c5c1563568cbc69190454428ef79aac80b0d),(15,0x161fb5015157c669d34a2bfa5d7f41ef581a244c6c6fe0d5d52f821d2332bea2b09e89d)] (by rfl)
  have h6 := step h5 [(15,0x72c4fb2d8cbb5872f5be6dc391e18ec29875f442565b1e67387c36f3c517eeb8c56ab88),(15,0x178e7902f5b09ce6e399639f9ebe38afe3c4c9560fd07a91ee4e9575627739d6aa414b9)] (by rfl)
  have h7 := step h6 [(15,0x9ae19ffed513b6eb415b766e6c80ef5e60f8c17550b332c8be48294fadaa6535fdc6f7),(15,0x7a8091b7bc6029fe928fa7908aab7975f9fb69361fe5559da2c657603919bff6be5680a)] (by rfl)
  have h8 := step h7 [(15,0x394166253b490b9d6cdc91e1e939660f86fae97d0224ccba15f2ba82aec7de7e0e8c23a),(15,0x7bd49eb66ae36d437f36852afd287ec6c98f75594325ca1f3bb9e3c7f2a51827d43f056)] (by rfl)
  have h9 := step h8 [(15,0x32ca20830cf983b31988d5501cf210f483ed651e571639304e3aacbdc31ff898fb59f19),(15,0x168f371aa2bacbc50edcf47ca97548bedbb5dc24eb76e389d37a7275db7aad208f9bf09)] (by rfl)
  have h10 := step h9 [(15,0x7e29dc3c3d05d1ae9b94b3c602cdd4cfb2252f6ed9f24bf2f7ef6d939bae8015c958479),(15,0x19def8de88db3a05d51e4479c6750c66d48d441aeded20c637fd9c47d284a4160c16be7)] (by rfl)
  have h11 := step h10 [(13,0x2)] (by rfl)
  refine ep (n:=283) (a:=12) (b:=7) (c:=5) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by simpa [sumK, lastY] using h11) fun q hq hd => ?_
  have hqe := pm1 (p1:=283) (e1:=1) (by norm_num) hq (by rw [show 283^1=283 by norm_num]; exact hd); subst hqe
  exact cfb (u:=0x1) (v:=0x3fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff830) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by simpa [sumK, lastY] using h1) (by rfl)

private lemma p_285 : ∃ p : (ZMod 2)[X], p.natDegree = 285 ∧ p.support.card = 5 ∧ Irreducible p := by
  have h0 : sqK (mkM 285) 10 7 5 285 0 2 = 2 := rfl
  have h1 := step h0 [(15,0x1b8bc070a9ab29ded1f5fc0a13f3acbf7eeefe6ceb7ead6dfb78bc4e82f4e569cc0722fd)] (by rfl)
  have h2 := step h1 [(15,0x6e7500abed63d8149712a470107d46eb8ac65452efa3819e30c6167f33b4ae832c9966e),(15,0xb8aeb86b3634e6b8f57df91b5d1593d43fb60b7877e961621071ce0250effaa606f831b)] (by rfl)
  have h3 := step h2 [(12,0x18e234459b58350da858aad53fec26074ebca9544e644f7c0ef30ddca21a74d65c799b98)] (by rfl)
  have h4 := step h3 [(3,0x6901f1412d456517657ebdfe3a5b45cf2c5373f4e99d2b66aa66ed4718ae782b877739c),(15,0x98976cfff76250278fac08bf41cd22b51aa8f279df41010871f7e5d665782312f9f2a3f)] (by rfl)
  have h5 := step h4 [(15,0x1f8c48637b76d5cf7aacd0f68e7cc0afa4556c249b2e0af79f2956e8b0ec2603e20d885),(5,0x15876e4d1e93ef114fc00fffd702a2534b7dd76b0e64789e6ec4b5a86e87433be8e1f758)] (by rfl)
  have h6 := step h5 [(10,0xc2100db1595460c61c349f413c23733c570fdd327c5dec44f8a7d5b08191e1f846a0826),(15,0x8e7df8d1ff0c0049357c508e237cc9019c3fe46a013e2415f91a2e213ea82f4baa3acce)] (by rfl)
  have h7 := step h6 [(15,0x1c1aae84004540410ac743afa2958e20ad08134cd7bc8a9e9b4f8436dffe34b1f0264ee9),(15,0x5564f30cae8e9e26ce9da2eef05c7d09a7276cb198cf61d188db63e63c0e2fe03124ab4)] (by rfl)
  have h8 := step h7 [(15,0x569582df24074d4f58b3cd80f8b7ceddc85c649d99294fbc03f4af6df742f72f5cceac),(15,0x6424d367258059e620a64f85bdbed37ae403670aab3afe0e494ffbbf79c7c73d6745516)] (by rfl)
  have h9 := step h8 [(15,0x1deebf26d7f2c90ce314bc3e37dea2be78611016e20667d6726ae587f326a58b8ea61791),(15,0x111f57281f84ae858d199f51cdb562c0843980be4b47f32a4bdf663bb4509fd861c6b04d)] (by rfl)
  have h10 := step h9 [(15,0x14a4100d317656bdb9cf13a36fdbf53c9325c65426bea260e6ecb31aa973a7b267f27734),(15,0x39081ea40fe78329c95c8a87c4fbf2af437caf8ade985a2c7d86528ebc16999a257d2a4)] (by rfl)
  have h11 := step h10 [(15,0x13db1ab25477179a8282261b0629ef9787d690fb21bda9c99e7e1ddac04cbeb3610b13d),(15,0x1702cb620f60427e60426977fd02c6fef06fa4fe65e13ff53317f0015a64c932e84a644e)] (by rfl)
  have h12 := step h11 [(15,0x2)] (by rfl)
  refine ep (n:=285) (a:=10) (b:=7) (c:=5) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by simpa [sumK, lastY] using h12) fun q hq hd => ?_
  rcases pm3 (p1:=3) (e1:=1) (p2:=5) (e2:=1) (p3:=19) (e3:=1) (by norm_num) (by norm_num) (by norm_num) hq (by rw [show 3^1*5^1*19^1=285 by norm_num]; exact hd) with rfl|rfl|rfl
  · exact cfb (u:=0x406e86150b352f8e9c25527b85e372818facee966e10c89a7f541714dbe22714997c2cb) (v:=0xa636fae92efbddec605d50ea1a1c0e658411f4b8559bde0474e3ee3685cce658206f919) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by simpa [sumK, lastY] using h5) (by rfl)
  · exact cfb (u:=0xdc14bac414282914767a06e8b1c22222bc6652643b1db8844ba39df49393e0454886a51) (v:=0x12552f84155d1f209ebc93c1d039f8f153053b1b9c03112495a4293cfa339f263b06ddd8) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by simpa [sumK, lastY] using h3) (by rfl)
  · exact cfb (u:=0x9fad91030488be86414afeab5c64779f0005cfd872b7ebc593478779f336aef71a4c669) (v:=0x1e37d782bba2f0281142320a360432d61a52091be67424c844cf22c75c966e49de332458) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by simpa [sumK, lastY] using h1) (by rfl)

private lemma p_287 : ∃ p : (ZMod 2)[X], p.natDegree = 287 ∧ p.support.card = 5 ∧ Irreducible p := by
  have h0 : sqK (mkM 287) 6 5 2 287 0 2 = 2 := rfl
  have h1 := step h0 [(7,0x100000000000000000000000000000000)] (by rfl)
  have h2 := step h1 [(8,0x504450445044003e41ec50445044113e108640fc5154102e50ec012e40fc012e108601b8),(15,0x668330901875ffae8f8eaddf6ab5443a59bdce2726d8320cf2546c01dd205bdcb9b01bba)] (by rfl)
  have h3 := step h2 [(11,0x4ce4dc7e27d623ca65d17518bffc6fb13ecce98926207ea25219a1ab397d4485a9091bd6)] (by rfl)
  have h4 := step h3 [(4,0x203025e15dccab80ddb8534e3aa3e117606477af16f8a9a05207e898fc53a86e201a8b7),(15,0x7a8ae080aa7595ae6b92763a41c7502a973f285305989720cc85e07e42cd61a1dd0209d2)] (by rfl)
  have h5 := step h4 [(15,0x42d5dc4424c463a0e140830cb8168f5f15fd885d1539ae9cb1728ff6939526e4d0293cd1),(15,0x226b253371006df7d18a7b9607202f742c384aaf32ea0d2f8b0419cbfcd2e19961df113)] (by rfl)
  have h6 := step h5 [(15,0x1968665fefc5e10e6c2928342eed46360f44c38c643abd3d457527fbc0beacb23f2735e6),(15,0x782a66a3d5e514da69a4dc592f669c96b9b6cd397326866276a3d645dafc255c026bd7a7)] (by rfl)
  have h7 := step h6 [(15,0xabb0c549f4c73f3d0f017069492bba6c10ef17d5e10f42e16cd63280b2d4bf0b6d06c39),(15,0x19de9f983d65bade184391e8e1dbde5ba56e31768b21d772bd9ee34827f6489c952d88a4)] (by rfl)
  have h8 := step h7 [(15,0x72db130435b71d63d08d464652160f96ef5293a314e43424fd6198029b38bb2d0815909e),(15,0x475dc5e2351bc086a55c0e63d2661183c57a3e9a7e10f1720e99100302e1755b9cb3ebc3)] (by rfl)
  have h9 := step h8 [(15,0x6053669d860713b43c7e11bd8a3337c7a734e9e7d737b0820482c6327cc9aa50abd482f5),(15,0x6330fbb43e6f1fdd1a9a53f27fc1dcc03c2cf21d7a6995b38c5b232c8ff3f230a5c86d46)] (by rfl)
  have h10 := step h9 [(15,0x2c4381769416740c7f59d9eeb43ec47040c4c09cc533941de08477b8d698a831a67fa90d),(15,0x58a2170d3196bd7c237e9a0354f3ebee0cfb7f4b6271aa449ca750b68ac04b5d30f6b036)] (by rfl)
  have h11 := step h10 [(15,0x3d61cfec7d93e7f1db234d3307e9f9d4082ff5a34f69cada34fc40f5a07a80d3fd798ffd),(15,0x374cbd93555842ce18972cf7f7ceb9fb3e750908a1c631ff72502f359486cd0214bcec8e)] (by rfl)
  have h12 := step h11 [(15,0x76b1dac76b1dac76b1d63b58ed63b58ed63b50454115045411504508a822a08a822a088c),(2,0x2)] (by rfl)
  refine ep (n:=287) (a:=6) (b:=5) (c:=2) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by simpa [sumK, lastY] using h12) fun q hq hd => ?_
  rcases pm2 (p1:=7) (e1:=1) (p2:=41) (e2:=1) (by norm_num) (by norm_num) hq (by rw [show 7^1*41^1=287 by norm_num]; exact hd) with rfl|rfl
  · exact cfb (u:=0x275e35b5808e2af07e463c4d5ed08f872f548fb37203189d658137c9e0538b45ff27ad85) (v:=0x423b119197a468e075b5595da249e9ebc0c10689d7508cbcc7f5dd164891b3ab523d696c) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by simpa [sumK, lastY] using h3) (by rfl)
  · exact cfb (u:=0xd21133baae1fb257293dd21272822e45) (v:=0x690899dd570fd92b949ee90939411722521133baae1fb257293dd21272822e44a4226758) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by simpa [sumK, lastY] using h1) (by rfl)

private lemma p_289 : ∃ p : (ZMod 2)[X], p.natDegree = 289 ∧ p.support.card = 5 ∧ Irreducible p := by
  have h0 : sqK (mkM 289) 12 4 3 289 0 2 = 2 := rfl
  have h1 := step h0 [(15,0x885ecb6c0ad5713bb0cc49da9ee60477f11253fa1ce56ba249ad327fd9edabeb11bcab76),(2,0x189c7bcabfd89d1c54b920b8dcb0c38e63099a21f7380cd835a38302c4f5989c063ed017e)] (by rfl)
  have h2 := step h1 [(13,0xbbe3a2013338995334c961a98d5130cdeaf6fc5aec854b394b21cfec33a9ea4310b65d44),(15,0x1086cb940e0d150159847f2eb2a64f32da8683108580ae480bb844e498f48c1e4d8bcaf6d)] (by rfl)
  have h3 := step h2 [(15,0x16cf908825fb6f7bf9fdc47f375633a4add35e5594459f6283134fda90e5fcd37b42b44fc),(15,0x1e9ced223b8883d4f97476dd6fe2666e45813565d5154b1fc8692f51612e96d651dce9041)] (by rfl)
  have h4 := step h3 [(15,0x184b3304adc92ad5b3d0150e01d40d9c289180d53acce1b2d24fb8189b4c83c1b2f5f27f3),(15,0x1bd81de55758486741b53390b99de537dc09b0771454f1d2785ab0188e3a5177e80b3acd9)] (by rfl)
  have h5 := step h4 [(15,0x1c44b3db3bb0eecf46ba87442d8faf1a56d2140d49d92a40cdb2e37ff630b6a2afbf0b7c6),(15,0x99e75bbbb20774797b1ca966baf28627e226e971f0ebba855f91241acc81aafe23338d17)] (by rfl)
  have h6 := step h5 [(15,0x1656b955b8df33f59c5cbe194e8c7fd99f552e1d6a2ba77e16c2faf4b5426bed943b96116),(15,0x14f01147eece0ab1c2d3f650f3cd8edb23c47bbaaa657ecaf7719fb9dadf8094963d1b7be)] (by rfl)
  have h7 := step h6 [(15,0x10fba62c1e974a00b5b7756968914d844e2cac12d0c080f17b3945445370be97655111ec7),(15,0x1d2bec4e767c894989aefb09fa323387f4be909512b5941071e4fc1a9bf7b956868fd885b)] (by rfl)
  have h8 := step h7 [(15,0x12c1a02cd6e2ba4264dc0cb89809fbc2f61dbd482d677b09d2077dc524e00c57e7090a3e5),(15,0xeced386a7efb77354a95f4dcf4ba425c32fa62f97a46d2f7c61cc17471020f9c4f57e4f2)] (by rfl)
  have h9 := step h8 [(15,0x1bf9093800474b8bf1ce178aa32233fcdd187517ceeb67fe30d7e1b4e30ddbdda307cbe5f),(15,0x174ff8b60bcf65e97459f616420d5a863a6f7a9884b9c07fee8780512a9b5720c1b44120c)] (by rfl)
  have h10 := step h9 [(15,0x149891f11bd390b3349b2e648824b79f373d5ad00dae01ae99e243d48c9fbf8539848473c),(15,0x101110018199801809891382bf14e5abf106161978ee60868ee40243fdc3457126345356a)] (by rfl)
  have h11 := step h10 [(4,0x2)] (by rfl)
  refine ep (n:=289) (a:=12) (b:=4) (c:=3) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by simpa [sumK, lastY] using h11) fun q hq hd => ?_
  have hqe := pm1 (p1:=17) (e1:=2) (by norm_num) hq (by rw [show 17^2=289 by norm_num]; exact hd); subst hqe
  exact cfb (u:=0xcbcaf815f3b1501dd2c6f2ad8809a83d02b55b0ce8bf865e28838a43e097ffbd03330919) (v:=0x114b79aeea635b742f27c9baa8c7f8bcb0db7f171cc1143af1000530542edade292466230) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by simpa [sumK, lastY] using h1) (by rfl)

private lemma p_291 : ∃ p : (ZMod 2)[X], p.natDegree = 291 ∧ p.support.card = 5 ∧ Irreducible p := by
  have h0 : sqK (mkM 291) 12 11 5 291 0 2 = 2 := rfl
  have h1 := step h0 [(3,0x100)] (by rfl)
  have h2 := step h1 [(12,0xb25f3f84944e1295230521140101050400140611164318458f2e81ec10b60637232315a0),(15,0x54d93415ca1919566ae7b8a3655526953e3cdbff027e7e8f3f65b68e8ca86a7a5993b66b5)] (by rfl)
  have h3 := step h2 [(15,0x10df348c25aeade742777688af05e3a3e83aa060cc196355adfa0eee18ee8ab5c21f464ff),(15,0x68d7486ea853fadfa42058d533afaa60571a8baaaea408eae5351ebc5889f0dd67eaa47d4)] (by rfl)
  have h4 := step h3 [(15,0x2a53acae2f58330807660edf8bdc07706f4ba0827ad5a9373bd7a9766272322935555c674),(15,0x51f961bcd1cdae1d1e9f0c01dcd50cedafe5953c5391c4f64c8a5f6a3c7fbb245b8a60a97)] (by rfl)
  have h5 := step h4 [(7,0x25433c62db23d0dc99d5bbcdb28d44fc91b3526ea3a51c56d9870571f1ff1542f11836e6c)] (by rfl)
  have h6 := step h5 [(8,0x363baae3ca5efcc141204efd928a6fff68da3d648612e4bfd0af31164163ac1753473672f),(15,0x18e9b7b9b1d5499bae321fb8ab2289536c5c74202d17dbd0e522233c944e3ba40cbfba1d)] (by rfl)
  have h7 := step h6 [(15,0x7e5f6c3e92430e34b372bd1e3eeaa05c02ceed25c80f454f95950b249bf997a4dc6195bcf),(15,0x69fdf434e69685bc12bda0b4cf62c44bf05ad3f815124b52a97b999994198d401d9b369e9)] (by rfl)
  have h8 := step h7 [(15,0xdaf67db23e834778143112e44fd0459f633b4762e8b99f6e7d73dac8a15696da98f7136f),(15,0x69d5d16f898c30be22b188fbc3c28d264f7ec5a57b5bdb5a403762c80bab095344be5e5ec)] (by rfl)
  have h9 := step h8 [(15,0x160b01ec7b532049c6709cb4737a33eada1c6a586c504a8a89f3b6b1eb602b03d60d5530),(15,0x3d043d50d6358281e04135a32c310ff95642e20115c3174344cd3c75ed1d7bc3cb4ac643c)] (by rfl)
  have h10 := step h9 [(15,0x6fc9c701485efce5cc8f331941d8287702203026b098a5de94b99d859a5845bbc5e6d68f),(15,0x13ca8557803166abfc3974fa137a048e27ac6505416c8ef3cb9e1dd8322b50c39d296810b)] (by rfl)
  have h11 := step h10 [(15,0x213a068c1acf3a531d18fffc8e092beac108195b83393994f35ff50745608fb873ef18c71),(15,0x4b3074f0de197dd8fe264159fcc53a6d39f16543e926113274475cb3108349970b1654bd0)] (by rfl)
  have h12 := step h11 [(15,0x1d89dc9fc8fd0f569568ce9dc1d367b44e455c718f3cc25b2c52214baf0861c8ac7bd8711),(6,0x2)] (by rfl)
  refine ep (n:=291) (a:=12) (b:=11) (c:=5) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by simpa [sumK, lastY] using h12) fun q hq hd => ?_
  rcases pm2 (p1:=3) (e1:=1) (p2:=97) (e2:=1) (by norm_num) (by norm_num) hq (by rw [show 3^1*97^1=291 by norm_num]; exact hd) with rfl|rfl
  · exact cfb (u:=0x40b1975b5423b11416d25777d16321291d40ff3da051b500a590d3435fa2161ea10f826d) (v:=0x12c6af32675572cba93225e0c0fb07b1c20b30caa0364b8f38bae9ffbfd7a66d2ff0e33da) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by simpa [sumK, lastY] using h5) (by rfl)
  · exact cfb (u:=0x1) (v:=0x81020408102040810204081020408102040810204081020408102040810204081020410) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by simpa [sumK, lastY] using h1) (by rfl)

private lemma p_293 : ∃ p : (ZMod 2)[X], p.natDegree = 293 ∧ p.support.card = 5 ∧ Irreducible p := by
  have h0 : sqK (mkM 293) 11 6 1 293 0 2 = 2 := rfl
  have h1 := step h0 [(1,0x4)] (by rfl)
  have h2 := step h1 [(14,0x138a8fc0046e6b2adc180100430804014420ca3a9b0103084229cd339d0946195100043449),(15,0x1032aa84a0cbf85168fa56a86eb92378ce60420c2d158573b3ae852bc736b308910f01da46)] (by rfl)
  have h3 := step h2 [(15,0x1bf2b401d2de279cc50a46ac0d1e6ffff03a1e1b54277a76c7023086ce01ad9a52acdc0d73),(15,0x1083f14d8b54256f5f5fd86e994a08becca46ab9ee4e46e95329b131779c5cfdbc91fc3967)] (by rfl)
  have h4 := step h3 [(15,0x2c729fe0687592556f420cab3db959376669808c1048dd0432a07eedc5936790a69e61523),(15,0x5f30afa227269c449bb56b9e8846a822b4f13ad3b8e5d6393411e23d8e1fa1c0a892972b5)] (by rfl)
  have h5 := step h4 [(15,0x1680beab9945b9220c7fca2ff7936fe3b13c2fdde87b1fd1bdc37e2f0e69cc0a7b1b0a38c1),(15,0x127981ecc335cf3eb0bfca8ee25fcfc72a1fdf0a6ad3e90a0dd8f4c56c5a908ebb5e57ad8)] (by rfl)
  have h6 := step h5 [(15,0x12773f16cacd07b43bbbdcc6c984f6da1565eb1fbfc4ae35ee026bfc149aa0c10b9fd4ca98),(15,0xb7521202c04f50bbeaea70fc8a7f02405c3d719ec9d43ce130ab542aa67accc5bf44ccd50)] (by rfl)
  have h7 := step h6 [(15,0x155bda8a45f7ddba53d2434317cc1c69f6e924378d0795231631ad38c7b644004fba6b0562),(15,0x7aab4fe79f255ef0efde1846aae95c9f09c879a804bbd2506b110f47c44acf10c59c2616d)] (by rfl)
  have h8 := step h7 [(15,0x10160ce99fbcbae15657a8eb4d6192cbf617d721183f0e937c8be230e48971df93cb66528a),(15,0x1f9191bf5d415cca3702793e11c617c3838bf619c46e3496db7b31877301b2096d298a6f6b)] (by rfl)
  have h9 := step h8 [(15,0x19992bcc5c90a40437c67c3b93674015693eb1a3ac45ed65a6fe121ebb4c3c61adfc6fb5ff),(15,0x1a387d06afdd58ed6ecc4be0f78665cf95a77bba10bf05270e29640ebe4b8059cd97ca61a4)] (by rfl)
  have h10 := step h9 [(15,0xc7e67c02511cc44a4db6942cafed2ec401d014a2ae9a2511090f77a179086caba264ca9f0),(15,0x9b18e16619d631f3a3bb1361c0a0b30cbd3aa0224010760a396f43e91e03da9d046e95d93)] (by rfl)
  have h11 := step h10 [(15,0x14d38edb0b2ca22ca6a5d77739407521139e8f3ad0da0b2e5bb1c029174e844b6f4580336d),(8,0x2)] (by rfl)
  refine ep (n:=293) (a:=11) (b:=6) (c:=1) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by simpa [sumK, lastY] using h11) fun q hq hd => ?_
  have hqe := pm1 (p1:=293) (e1:=1) (by norm_num) hq (by rw [show 293^1=293 by norm_num]; exact hd); subst hqe
  exact cfb (u:=0x1) (v:=0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffc1f) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by simpa [sumK, lastY] using h1) (by rfl)

private lemma p_295 : ∃ p : (ZMod 2)[X], p.natDegree = 295 ∧ p.support.card = 5 ∧ Irreducible p := by
  have h0 : sqK (mkM 295) 5 4 2 295 0 2 = 2 := rfl
  have h1 := step h0 [(5,0x100000000)] (by rfl)
  have h2 := step h1 [(10,0x66508af153b287651eca0d943b28000076508af135e21d945d788af135e20d943b2810000),(15,0x5778728cda8d84ce4190af0e220cf86c6c4810852eb548d3d2adb994e84db00ef9e19350ee)] (by rfl)
  have h3 := step h2 [(15,0xfa7da87705c3026fdd602f1b5bf1b8ad0e793144aee2e132edd6a4811acf31e91b1380e4),(14,0x6ab489171a9d2b46480c3ba8966add73258b280bcfc969e97060ca1475b3e87bbbaa421bc2)] (by rfl)
  have h4 := step h3 [(1,0x533301eacfba2c763066b75eb350a75efe810c34c81c37cead1a5671130927d3aad1de12ba),(15,0xacdc499f9d9eb175bfcce31bba5acc5e076e513fc70677bded7b6c0aa0b00069a6154065d)] (by rfl)
  have h5 := step h4 [(15,0x27b60865cf17202fd6343c30028af7221ee52356ce0e06b708f0480353665f00d808f3fbc5),(15,0x7ded111eead6e50f208ae027c04674b2b1664edb4e064bd5eb95eca6fd2b333a2fd68b705a)] (by rfl)
  have h6 := step h5 [(15,0x6795a96dbe859aaebdc3692386707dc478ffdfd4b80679774f50c9a21d49369d27085506b9),(15,0x49c8800c23b9f80e58b8073a8f197fbc90b025be8e57c3c66dea2b27e54cd7961636da554)] (by rfl)
  have h7 := step h6 [(15,0x1873ff6eeddadf84fbd968e47ca3dc6347928969ad5814d9044e58cab21352c7789858601b),(15,0x5f70f11274d1a9a3e2d4aa13a204be213021f32a39e7c3dea187efffd8235c3462fc8d5289)] (by rfl)
  have h8 := step h7 [(15,0x60b28c0d40c172a6a1c13bae1d22daa01945680b75170411311702360467a8bbbf7490f9c3),(15,0x4bb4b4cd307915916d60335b53c1d01b882707bdd1b1266817d3ee0f61a5f8ce96d93bc825)] (by rfl)
  have h9 := step h8 [(15,0x657d6aeeb9273a548f6e07987bfc7e671fedc1c5ad10eab4b32235d8077cf050535f2c8431),(15,0x6aecbaf89e041a9107cbeecb7880c9db7806753d5e92d613c3ffbc48f7443fbbd813a6982)] (by rfl)
  have h10 := step h9 [(15,0x3c1d7342e31afb0d7680c40dbe67fb6c22822a2f3ba0b5ba38132c270fe1d5e595e94534ec),(15,0x761ea1466cd0ccbfc12b8c743e98de1356632be7f3b2871755a1df91ad2367e2cdb6954c45)] (by rfl)
  have h11 := step h10 [(15,0x355dd69dd71037d1ddff82a4647e6fd52bf5ca809fc28ad7de983e7fe93ae1d75d1ad49f51),(15,0x82222e8adb5c369b0400c2ad93ebbbebb3759a74978ec87d041a3ece95dee9f165394c3a9)] (by rfl)
  have h12 := step h11 [(10,0x2)] (by rfl)
  refine ep (n:=295) (a:=5) (b:=4) (c:=2) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by simpa [sumK, lastY] using h12) fun q hq hd => ?_
  rcases pm2 (p1:=5) (e1:=1) (p2:=59) (e2:=1) (by norm_num) (by norm_num) hq (by rw [show 5^1*59^1=295 by norm_num]; exact hd) with rfl|rfl
  · exact cfb (u:=0x6bfd4f45fa67cb137d554645e3c2b27502efd4aef4cf695f4b468587efe15d4758d723fa5) (v:=0x8344a69de0a00e8f6e51df85ac7c33568df709b0d208034c9729217a3ea7ab6a00c503cf1) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by simpa [sumK, lastY] using h3) (by rfl)
  · exact cfb (u:=0x50980879) (v:=0x284c043cd0980879a13010f3426021e684c043cd0980879a13010f3426021e684c043cd096) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by simpa [sumK, lastY] using h1) (by rfl)

private lemma p_297 : ∃ p : (ZMod 2)[X], p.natDegree = 297 ∧ p.support.card = 5 ∧ Irreducible p := by
  have h0 : sqK (mkM 297) 5 4 1 297 0 2 = 2 := rfl
  have h1 := step h0 [(15,0x15400000154000000010001000100010000),(12,0x1c2d357da0370b278ac900d617f9693671b1dbdeb6427f2f6619f9e7eef184cf6b54b8c43cc)] (by rfl)
  have h2 := step h1 [(3,0x9e99a4638cda493c312c7b08bbe8d07f1ba3a00fdd10aa6e9ba41297969f8518318fab24f2),(15,0xc12d4138d64b2d00d7e358b8e5aad257d6f740bf36693208f9ff26aabd7381ce2dc8a6a572)] (by rfl)
  have h3 := step h2 [(15,0x1557336a1dc7efa83abc96eec520b8d892228b4bc57a871458af192482c58cff05d5accdb00),(15,0x13da091be62c0772eb16dbd229bca2d0e354e88804c0fb27bb357a0c03be11ec977599cf1c1)] (by rfl)
  have h4 := step h3 [(15,0x900290e1d085b0caee5bf4e0d3cc2480ddd2e10beda92680d4113ae423d54db2c78a02b654),(9,0xd4a9693287fd7cbc0bd4a36ced4dfebda7d7ee3877a4d0b232a4471390f541fec457dd6ec0)] (by rfl)
  have h5 := step h4 [(6,0x3f7cba46ad8b4f06837a526131bb178f80ad7dbe419548b51c61f440be8f4c4fb8b39a5259),(15,0x16d2b788f2568e90d9faa78eaa4d12ba2ae9e487e3b1d952741bdc7b8b88345f4c590b3df01)] (by rfl)
  have h6 := step h5 [(15,0x46ac3398516d1aab0a2e8f65ccc3e63dd74d78daafbedfdfad0d292932ec04824a17c66938),(15,0x150943c2a64a27ea9f648098cec43a039e453e685dff23e77ecef52128b09091f44f584ae9a)] (by rfl)
  have h7 := step h6 [(15,0x118817429750466a20723b4100e9deab4a831ec9b6eaa42c3c06877b667ee37c577a9f5d4e0),(15,0x78a354cc75e4a6956eb9dd60e902451f5d15f86a92d4254e17193d8c781f3a75a6026aa263)] (by rfl)
  have h8 := step h7 [(15,0x1139b0fc3c2ed0dbcea434fe697f48ab4c30d0e7e7384f6ad11e1b7361f0dbf4d0cc8f03768),(15,0x113da0a2f9504d2f77c0e1487f3fd7530b34e478ecf48baf4b5047a18eacb60be8b45c11fae)] (by rfl)
  have h9 := step h8 [(15,0x1a14affbbdbb6ecc1be3ccc222772e9fb1cedb39a35f406257a61fa621fb5ea4e05d16fbf5d),(15,0x1ea362c755c8c393538845db7d8748cd5ae6c87e0169d36f9853b9926037c638bcfe7d8f767)] (by rfl)
  have h10 := step h9 [(15,0x1a983f24d224d00cf286a1b2cbba5513e2b3839a4d61c8847ec8b368bc52057f5a2817b455b),(15,0x7eca52d24f417b9e18221f651a95e920a452563b94e98a1750758883286fbdba87caa78531)] (by rfl)
  have h11 := step h10 [(15,0x15551102332ae88c0001aaa33fea6dd7d50055fd55477003ee1e403f8e6d03022108880010c),(12,0x2)] (by rfl)
  refine ep (n:=297) (a:=5) (b:=4) (c:=1) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by simpa [sumK, lastY] using h11) fun q hq hd => ?_
  rcases pm2 (p1:=3) (e1:=3) (p2:=11) (e2:=1) (by norm_num) (by norm_num) hq (by rw [show 3^3*11^1=297 by norm_num]; exact hd) with rfl|rfl
  · exact cfb (u:=0x70aba998c0179a7eb2caeed15386976aa87509dca789474d850c8c32b6f36a05ec98bed47f) (v:=0x141012a3383fea76d1b7153fdac304b52b60ac25688c797e8624a8171e77485e08df3805948) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by simpa [sumK, lastY] using h4) (by rfl)
  · exact cfb (u:=0xf002b0c6e48cf7001d0f55c76a7b47d172b5de820047c68c536364c1f4c847e52df8f1c821) (v:=0x13556814c2efa900023558665aa3e2c9af47f18c6bf9825c0b85a2a53b13539be42f2450f03) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by simpa [sumK, lastY] using h1) (by rfl)

private lemma p_299 : ∃ p : (ZMod 2)[X], p.natDegree = 299 ∧ p.support.card = 5 ∧ Irreducible p := by
  have h0 : sqK (mkM 299) 11 6 4 299 0 2 = 2 := rfl
  have h1 := step h0 [(13,0x3ecc3064f2ece25a2e6a5a2e7aecf2ece24a98a66a5a88010100110011010110100000112e4)] (by rfl)
  have h2 := step h1 [(2,0xba4005ef754b6b0d246b4336a649d02c2671f12c2edb15921936e88558eb6ebf32aa717bc8),(8,0x2cd30aeca357d76bd15a5742ac8491cedf31d52ff8272a5f9a3f9cdbf38f1f5602cd8417367)] (by rfl)
  have h3 := step h2 [(7,0x7957cde111310d78457f40a7536d49de3c431b1787d5e574f597072578a409b16ad8f002f59),(15,0x4001c2cfe244e4f89560fcf8a06c22f7b82014b0930c0338f1d605178aedfc8d6384bcde4f8)] (by rfl)
  have h4 := step h3 [(15,0x476d239dd61b234a08175b741952d4b3e454d9adc7484f223d7716ba80857168d2694a461e9),(15,0x4b7db5893df1736953016969ef7edfa114855815950c70e0a593b76c374ac5a6db5b3dc35a8)] (by rfl)
  have h5 := step h4 [(15,0x392be1315dc7b87c6ab43e4fe01bbba9437dc16b1af0506f4c45282418016b10a6e7995ce07),(15,0x412caabed33106ed13a34dfb308c944522122e4fe96f979c2343b6b0db3f00f56a575dff0ae)] (by rfl)
  have h6 := step h5 [(15,0x25c99122c953aa5d3c917db9c9b5038d3d2da9609078a5c77ab02564978f0c57aac93934142),(15,0x3a15aac8ad6f1d44110218f7af8b3bd4e0a4651cad5308bbe3629af389745d6c9ab433becf0)] (by rfl)
  have h7 := step h6 [(15,0x2d9326c1d40cfff903547e43f54e981e09b1c97e6a98b3728daa90fd7568656c02a7909f3c1),(15,0x743436989fa963459fda5140a7876fd2955023a97b30e5a562043cc7d8070506ba40d09de)] (by rfl)
  have h8 := step h7 [(15,0x6487e870a3cd28f1f3ebe47f784b0e1b8df24df084dd73065a44a70dbffbd91c19d8d05a8a4),(15,0x6c81384c56c9fcf2f6b176634d5944a54a669eb907f3ed96e450b237b8e04f8fce06e02da99)] (by rfl)
  have h9 := step h8 [(15,0x728932551f97f6b9804329d8eb2bfe61bf41666d2a4358d9391f704786d9ae9dd87ba3c42db),(15,0x6a30bf090458b987d1ed8b7fed1eb857c9e94947e82488235746b1c345f58244f8eb30ff3d0)] (by rfl)
  have h10 := step h9 [(15,0x29066ffa273fda415ba442f6c6fe359290d90b0ef25da6c34a57b8ed9f1f717d36ffe3ff365),(15,0x7c41c658144449bd2479cd7f54c208dd1eb70c925ac11a57f4f442bfcb21f1c66f25e88a427)] (by rfl)
  have h11 := step h10 [(15,0x775fa2800d9bddf272c457a2fb6b6d1b2c3feb28834262bccb0cff27dfd5d677be6a94c522b),(15,0x18e06bf0d81c291098e0aedb12b17ab1838cd946d05f8a5136de256873fffebf40b6da7fc6b)] (by rfl)
  have h12 := step h11 [(14,0x2)] (by rfl)
  refine ep (n:=299) (a:=11) (b:=6) (c:=4) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by simpa [sumK, lastY] using h12) fun q hq hd => ?_
  rcases pm2 (p1:=13) (e1:=1) (p2:=23) (e2:=1) (by norm_num) (by norm_num) hq (by rw [show 13^1*23^1=299 by norm_num]; exact hd) with rfl|rfl
  · exact cfb (u:=0x1522b45b7dfe5c438c2175d40154f58fe2e0d25542d6df999d82246c9ab44ffce2060a2a37d) (v:=0x4f24bdd2e5296236a39f94c9c754811e52ee4474c868197981b2116abb5f0e187c2e0019f1c) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by simpa [sumK, lastY] using h2) (by rfl)
  · exact cfb (u:=0x2007815859e5d621aec7527b9d7c1613a09658587f3abf1ed31a15f1a14d4a95c07f6db6b7) (v:=0xc5d0ce33a7d72655eb1e337fbde38b4792383f9a9487cb82cacdcf7d9403d38db1354ae5d1) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by simpa [sumK, lastY] using h1) (by rfl)

private lemma p_301 : ∃ p : (ZMod 2)[X], p.natDegree = 301 ∧ p.support.card = 5 ∧ Irreducible p := by
  have h0 : sqK (mkM 301) 9 5 2 301 0 2 = 2 := rfl
  have h1 := step h0 [(7,0x100000000000000000000000000000000)] (by rfl)
  have h2 := step h1 [(8,0x167494626864727dfaec486cee2e46667a58d558f8201cc2c678d9e04523ad90faf8243e4370),(15,0x1816b0be0e80d57bd36a4cb3e9a3cc0d5cec2a98616866e4d5e455c171092e7835e7f432d911)] (by rfl)
  have h3 := step h2 [(13,0x9eb1c22aa4446b765a986aa90b7674466fe773ed12d4be69434f2ea72e323ae3bc72063b3c1)] (by rfl)
  have h4 := step h3 [(2,0x2ca33c73c2b24ba4b8e3ae51d5d784412c3e755e8be11d5be5cac6a32dea7cf4c90626c3f88),(15,0x1d779e2115395a495b933dc4168e4b7c6ea431c51f685c14e0464b4a6d6ddb203dcc019f9ca1)] (by rfl)
  have h5 := step h4 [(15,0xdad545989f272a7d5790a920235151b7a60591c407e96489d9a455f4f9a62c037e3255aa397),(15,0x4ba7f947ae750e839163f2fcc0d0ec35acbc4e0e960acbb267f84dd0b53a1b24ca5c8ebba46)] (by rfl)
  have h6 := step h5 [(15,0x1316dd3c27de726997bd024a179f4c1dc438dc2192c5a5b40e69f682319154674127089ddda8),(15,0x1e8037f31e43a025148fc9ab362710c162a14f982423f9d39667ab4d0bd3687e5bcac7792cfd)] (by rfl)
  have h7 := step h6 [(15,0xf49f9d05dee4a16d146f0d53361673d8406579aa8776b4041727a960820e363498254c18169),(15,0x2bff570dd61c65c93acff57f2890b5ba017788d7b7dfa7bcde48cd1e2e5b3dd1aff8dfe39f0)] (by rfl)
  have h8 := step h7 [(15,0x110b318ece38380399c78bb2934e55bb0eb52a61255454b71909ce549d6a76e7e88046ccd406),(15,0x19533895db1a77e7df9adda9c779cf9a076f5aa57b34451fa58229a7f7d527d3aa3fc4f06e19)] (by rfl)
  have h9 := step h8 [(15,0x7276bcd023de0bec8e21881586ea5994b60f3934e2aaa87801926baa3cfe01156f837793ddc),(15,0x1601e45ef9b8db486c96abbbe9713149a97962451fc0a2e611a1c142ffe80e9f54e25c33cd7c)] (by rfl)
  have h10 := step h9 [(15,0x1b59416c2313ce291a069806589d42435c856f44e753bbc7a7d6f7c79796de5d577cbf84d839),(15,0xcbd29b9143a9ffa342cad85001a1e0c7b28a90dc6adc8a082cd498ebd8335353d37e24347bd)] (by rfl)
  have h11 := step h10 [(15,0x19f77651db2888706b719c151ed585d3291032ef1759ebeaadbea9a4a713671cb633ddb7695f),(15,0x1c023f89e32f3a33727519d53d15d86c512f2888f0df054df059424eba8cb9fd627a0a4e4533)] (by rfl)
  have h12 := step h11 [(15,0x53ec2ce6cab7d3422f562bf40d71ff92481bc0d4d1d30a8b3c1658a62ba078cfa480102499c),(15,0x1fffffffffffffffffffffffffffffffffffff800000000000000000000000000000000001fb)] (by rfl)
  have h13 := step h12 [(1,0x2)] (by rfl)
  refine ep (n:=301) (a:=9) (b:=5) (c:=2) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by simpa [sumK, lastY] using h13) fun q hq hd => ?_
  rcases pm2 (p1:=7) (e1:=1) (p2:=43) (e2:=1) (by norm_num) (by norm_num) hq (by rw [show 7^1*43^1=301 by norm_num]; exact hd) with rfl|rfl
  · exact cfb (u:=0x6a1ac0e1d8cef4e4d5d68188d0ba094c4d095a47fd47a8645e57aee13aac41b4b366dd030e7) (v:=0x18a2e5bc44de0e169f1fb6dd652a226532fe5d72d15ca0da0c8b886cc6ea6d3c5ee69564b4f6) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by simpa [sumK, lastY] using h3) (by rfl)
  · exact cfb (u:=0x2149275fce603e0fdc8bf73630e45069) (v:=0x42924ebf9cc07c1fb917ee6c61c8a0d285249d7f3980f83f722fdcd8c39141a50a493afe776) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by simpa [sumK, lastY] using h1) (by rfl)

private lemma p_303 : ∃ p : (ZMod 2)[X], p.natDegree = 303 ∧ p.support.card = 5 ∧ Irreducible p := by
  have h0 : sqK (mkM 303) 13 12 6 303 0 2 = 2 := rfl
  have h1 := step h0 [(3,0x100)] (by rfl)
  have h2 := step h1 [(12,0x1a358bf3c3d1e094a59988995940cb3c579b2bdfa662d7be0d130b52d128ff09333d2e321e2b),(15,0x1ed31e1c675b2f7d0db8038c19ce85f40167f7a098439736f187d72a8e7e3ddc5a2ed053db91)] (by rfl)
  have h3 := step h2 [(15,0x4e6296550f66d88361f49cba995b1abe0c8abe4e7db45b93a02f8262d29b055d71d77118da03),(15,0x2852fcea8954630652813d76c7b56cbe7ba77958483ad14f7574415df6e13651bd4bf571df0c)] (by rfl)
  have h4 := step h3 [(15,0x4727edcd03c5ff3f31489aacaf5838e7196a8e4fd45aba97085c6801826dd5b70511b2b93ce1),(15,0x41781bab3d794c5dd589bab91287c761ab476c0b89d59ce5162fb5e64952d92da1014b37dced)] (by rfl)
  have h5 := step h4 [(11,0x1d19c164bba2bbfd73f6d60b190b5f839e24fe3daa7cfee8ce64b0eab30e879215d4f1dd05c5)] (by rfl)
  have h6 := step h5 [(4,0x21de14cd00c154800fdd8575d5830342901a56624ca8a5c295b4e542d160eebe8a49e050fda5),(15,0x752742c44fe4283632048c46b63cfff44d055727a2c99753a7ebc0319f4df3ea367b180b3db8)] (by rfl)
  have h7 := step h6 [(15,0x5e5c2a962dff22f938804cfc487d4d169d205f45903bf145c8d56a593d45811f540414b155d0),(15,0x25c9efe83e2f6127ab7e3b1c2e2f6b520f20ee079a448e53706e8b2225490ff58e8aa5cc7f71)] (by rfl)
  have h8 := step h7 [(15,0x138fe36fad606b2d012bda4dafa111222b9f38642c5cd908f0d3eefc2c3ce5ad9d607308b57a),(15,0x7a0a621ac92dfe228d15efb54bf3ef3592be33c841c51571d298eeea2c49fbdc5f1ae2e26b9)] (by rfl)
  have h9 := step h8 [(15,0x62d96521c46e2c203a77addac4366b0b57e6dbbd35f99a7655154206c9a1eed1ec5376acb38a),(15,0x573871ffacb98a4229e457ae3c2e2097e6704f9796ecdc3414d2024ed4826f8bdb4a712b58c2)] (by rfl)
  have h10 := step h9 [(15,0x3501d338e305f69c4a3b05657b7f3270a4e1a2cd98e1d12db62d7e076ccc1ea13e3c72eb9e52),(15,0x7da1225aa49445d5c208fc9da63f63b5dedaf82aa2c96d33fc18b6f083e79fb85c7015e14edc)] (by rfl)
  have h11 := step h10 [(15,0x4eda119355dc8efd5652ed4c8b1cede29b1b18580ba094bb48b8633a3ad0ffa2c773eb89cc1e),(15,0x601bd6d259cbb83a5f8fe9e020a7bcf67f27b8384ba760b00f9aa0167d705939a1eaf86605ff)] (by rfl)
  have h12 := step h11 [(15,0x2eed1064bd8a52a5d6dd8a8f67ba1237a7374ef280eac2f26c7cfa564782b94debd6d136dc40),(15,0xbbe42ef90bba52ee94bb85aee16bbc4aef12bba13ee84fb81bee06fbb5eced7b386457192c2)] (by rfl)
  have h13 := step h12 [(3,0x2)] (by rfl)
  refine ep (n:=303) (a:=13) (b:=12) (c:=6) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by simpa [sumK, lastY] using h13) fun q hq hd => ?_
  rcases pm2 (p1:=3) (e1:=1) (p2:=101) (e2:=1) (by norm_num) (by norm_num) hq (by rw [show 3^1*101^1=303 by norm_num]; exact hd) with rfl|rfl
  · exact cfb (u:=0x8c88ac0020aa29bbe4db0093ca619a0bb1877cf7b2251bdc9c9b4b08cd142e957f784245b3c) (v:=0x6d0f5b19e3c189254f7e05122eab741767cfd0c2306bf2bc0d169e14e42f583d3da77ac84a7f) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by simpa [sumK, lastY] using h5) (by rfl)
  · exact cfb (u:=0x67) (v:=0x33e7cf9f3e7cf9f3e7cf9f3e7cf9f3e7cf9f3e7cf9f3e7cf9f3e7cf9f3e7cf9f3e7cf9f3ed53) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by simpa [sumK, lastY] using h1) (by rfl)

private lemma p_305 : ∃ p : (ZMod 2)[X], p.natDegree = 305 ∧ p.support.card = 5 ∧ Irreducible p := by
  have h0 : sqK (mkM 305) 7 6 2 305 0 2 = 2 := rfl
  have h1 := step h0 [(5,0x100000000)] (by rfl)
  have h2 := step h1 [(10,0x6b2e1d899b9503100f961ab1ef2d61f2fd1057115fbf2f28011164da872963e2f3910100010),(15,0x8c3754f8b0c67fe5a401a2ff39513dddce6f9ad4a62f7f4b8ebce2729c0aaa2dd270baad8e1a)] (by rfl)
  have h3 := step h2 [(15,0x1e46c6a5f532e8e6bb1eb0f7beff14d5830d120a2fc13cee916c24a59b416195fb9cd24467d5b),(15,0x109179340d900acf626c814b64f6f2adbccf248db7a0585dc4a4c5ccec643c5c7ef574886a715)] (by rfl)
  have h4 := step h3 [(1,0xc987f01c437fe80fa312905d24c77673dde8c0b474b41f35677269340221e396568325192584)] (by rfl)
  have h5 := step h4 [(14,0x10dd0f780d5e34d03f0f46b3a34f245afe32954d5dd733656f2d00be8139f20d9f5b3141431f3),(15,0x12cb2cddd1fcf139321525fa97b849e16b5b47dfeb8726f1b69c5549bf227377e16408da6a981)] (by rfl)
  have h6 := step h5 [(15,0x19efffe4759812ceeadd46625e72fd9a637333c75162db9f4ae6c6f0e49efcad5128f1235d552),(15,0x137e93c612852cace144c11ded8be16a78acecf44fa38d1a064f49fcbe8e043b22b773a48c5fe)] (by rfl)
  have h7 := step h6 [(15,0x17e23793bd3d4b68c7fc1adcea62abcdb9e238c0fafc0757828175175a6fef2345eb569d20ccb),(15,0xfc2b660194acdfd9d6f1a891c09d9afe73740025f40a20f0fe2f7418d877d49c4283e41fb06e)] (by rfl)
  have h8 := step h7 [(15,0x1b92ade5f04a2ef6ce62c8d6964bd1e9c3af9b59b803449ad4a32760b1f43349284d073b1268e),(15,0xf47c84877f95bfb456ccdf4fe334bce5d0e4bd90d0b7209db487127b6fed2ceaa796ebae8e0b)] (by rfl)
  have h9 := step h8 [(15,0x6b56662255ceee0ead247d502858b0a07e34ba8c345f063f441c2211ccf9df1bc055887bd6d7),(15,0x1ac2b017c43149a6b13c4863cf35d2273da61ea7e964fad1d148977fbf19ec72b853f7d1a73ae)] (by rfl)
  have h10 := step h9 [(15,0x1c3a1a3b938ef844ca66495dd24d4a884c68f0e52c4b25102a43e3cc983e786abba0df19f7779),(15,0x92861e28b0ace005e43712dfbf0d57d3bd52f2734a6efc4e1fa14f46a5b8ab6f08f33efa698d)] (by rfl)
  have h11 := step h10 [(15,0xb17eeb98a9efe0466dd67c71fdb4e59cc900386a5e32f89b32df044e95d896514a3d8fa34a81),(15,0x17a92e2a3abc91f14e355b3db40ff93646ea9aec322f468b549d3f6e5857be1a3012b6845173d)] (by rfl)
  have h12 := step h11 [(15,0x1d860959fe928ec543bb4c093702d84176b38192d7a43253ec7e15b625f65dbef98dd5fe640b2),(15,0x115045411dac76b1dac772ed62a00067f0dac113f1bd269f915047a5ac5cfc27ecb8a9636f526)] (by rfl)
  have h13 := step h12 [(5,0x2)] (by rfl)
  refine ep (n:=305) (a:=7) (b:=6) (c:=2) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by simpa [sumK, lastY] using h13) fun q hq hd => ?_
  rcases pm2 (p1:=5) (e1:=1) (p2:=61) (e2:=1) (by norm_num) (by norm_num) hq (by rw [show 5^1*61^1=305 by norm_num]; exact hd) with rfl|rfl
  · exact cfb (u:=0x7d8a5391fb2c972302e1ab360e4ba9ce60b43e563960816034c97c7247bf9d07c1cb9abf58f5) (v:=0x1415dbad7008c5898fe17e7437544eaa0bb93504cc88fe1d8a16d650f0152d7de7312fd6601d0) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by simpa [sumK, lastY] using h4) (by rfl)
  · exact cfb (u:=0x7928f8d) (v:=0xf251f1a1e4a3e343c947c687928f8d0f251f1a1e4a3e343c947c687928f8d0f251f1a1e4a3c) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by simpa [sumK, lastY] using h1) (by rfl)

private lemma p_307 : ∃ p : (ZMod 2)[X], p.natDegree = 307 ∧ p.support.card = 5 ∧ Irreducible p := by
  have h0 : sqK (mkM 307) 8 4 2 307 0 2 = 2 := rfl
  have h1 := step h0 [(1,0x4)] (by rfl)
  have h2 := step h1 [(14,0x6809a023c96e2944004de123882b290022a882a028228808aa82a02282a8a02a0aa883a02926c),(15,0x3086e7b25ba5d558ddab3e65cb5b4308ef96adebb66095e4e6ed047d052523a3c8a4d4e9f8a88)] (by rfl)
  have h3 := step h2 [(15,0x513d6de1544497f2d0d4d72f38398cf1946780c9753b071b19ba91835bd853a2af86a993ea09a),(15,0x59dba278de7646c56bc01c21f0e899d299db90b7055f57d49636a4584a1165345d2eeec50c802)] (by rfl)
  have h4 := step h3 [(15,0x2eca2eb4e0520b5cf43eea1bddeab0041e640e55e8091cd684773e63c58c54d65f60011c7116d),(15,0x6a87216ef065c6d5882958e423241567161fac8d0215a21ca785faf2ac837bd631ca2b05ba329)] (by rfl)
  have h5 := step h4 [(15,0x5600c93b2491896be786889c5e7e63af98dafdccc2abb34313bb3d7e81b57688addbd4328a6d2),(15,0x7f1f969c5b5cac289e6894ce15bc0ba73f4f8ff627208fe092317f2e9d299b0fb63b92caf7ebc)] (by rfl)
  have h6 := step h5 [(15,0x3a6bcfafa4acd396036f917cf381947ed6dda880ad88e9f15774830c4dfdc44b18242013baa42),(15,0x1e61b7d6942917d4e9426b3453ea3972bad57535e313b2f637aab36596db3614516c10c862289)] (by rfl)
  have h7 := step h6 [(15,0x4dbf2124709ffe50463f4a35136cc71f7bc6d695f91ab04c1340dd817cae20ead6156d09deddc),(15,0x631e2ab2af4d4293ef1d169136b51886d7b8e94574c4a07e3e959e017386218d73aeaf68750ad)] (by rfl)
  have h8 := step h7 [(15,0x5b99d2862f66c93d2523cf9612824ae7d20e170829975620fd2c7e9280e93b4eb91c1c37f7578),(15,0x1b6c3d799577cc68a7cb77a022d4e0831c3d57cf0673f8086002d2eaeab84dc0b3c9382fb6c2f)] (by rfl)
  have h9 := step h8 [(15,0x3426a4e77df61de144eac9cf4933f6ae68823ad8f114e82bc7a05f4654e647b4c54e26332f691),(15,0x4ba9ca8f75f38e00d5fbb143b61978118033e1576c2dac62612e3fd58cba1e1c74fcc2f7f666c)] (by rfl)
  have h10 := step h9 [(15,0x2bd5b9f947bbac99f4e0a207493af5904928bbcf818976faf3a3921673f1a12c776a70de692ed),(15,0x5209d9b6e35f99f2cfee9220b07424d101c50fcef83064fccb0bf3eae5a482a85211d9d0f29d4)] (by rfl)
  have h11 := step h10 [(15,0x3c546619a53ef12a0e2c1869d1b4a44017951d322b510d1003f3662fd80ffe7eba6b2a08f1000),(15,0x3b71adc6b71a9959a560ed83b6782b3a71afee9d3a58b1676162c5d3b162c58ba7db003a758f)] (by rfl)
  have h12 := step h11 [(7,0x2)] (by rfl)
  refine ep (n:=307) (a:=8) (b:=4) (c:=2) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by simpa [sumK, lastY] using h12) fun q hq hd => ?_
  have hqe := pm1 (p1:=307) (e1:=1) (by norm_num) hq (by rw [show 307^1=307 by norm_num]; exact hd); subst hqe
  exact cfb (u:=0x1) (v:=0x3ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff86) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by simpa [sumK, lastY] using h1) (by rfl)

private lemma dispatch (k : ℕ) (hk : k < 150) :
    ∃ p : (ZMod 2)[X], p.natDegree = 2 * k + 9 ∧ p.support.card = 5 ∧ Irreducible p := by
  match k, hk with
  | 0, _ => exact p_9
  | 1, _ => exact p_11
  | 2, _ => exact p_13
  | 3, _ => exact p_15
  | 4, _ => exact p_17
  | 5, _ => exact p_19
  | 6, _ => exact p_21
  | 7, _ => exact p_23
  | 8, _ => exact p_25
  | 9, _ => exact p_27
  | 10, _ => exact p_29
  | 11, _ => exact p_31
  | 12, _ => exact p_33
  | 13, _ => exact p_35
  | 14, _ => exact p_37
  | 15, _ => exact p_39
  | 16, _ => exact p_41
  | 17, _ => exact p_43
  | 18, _ => exact p_45
  | 19, _ => exact p_47
  | 20, _ => exact p_49
  | 21, _ => exact p_51
  | 22, _ => exact p_53
  | 23, _ => exact p_55
  | 24, _ => exact p_57
  | 25, _ => exact p_59
  | 26, _ => exact p_61
  | 27, _ => exact p_63
  | 28, _ => exact p_65
  | 29, _ => exact p_67
  | 30, _ => exact p_69
  | 31, _ => exact p_71
  | 32, _ => exact p_73
  | 33, _ => exact p_75
  | 34, _ => exact p_77
  | 35, _ => exact p_79
  | 36, _ => exact p_81
  | 37, _ => exact p_83
  | 38, _ => exact p_85
  | 39, _ => exact p_87
  | 40, _ => exact p_89
  | 41, _ => exact p_91
  | 42, _ => exact p_93
  | 43, _ => exact p_95
  | 44, _ => exact p_97
  | 45, _ => exact p_99
  | 46, _ => exact p_101
  | 47, _ => exact p_103
  | 48, _ => exact p_105
  | 49, _ => exact p_107
  | 50, _ => exact p_109
  | 51, _ => exact p_111
  | 52, _ => exact p_113
  | 53, _ => exact p_115
  | 54, _ => exact p_117
  | 55, _ => exact p_119
  | 56, _ => exact p_121
  | 57, _ => exact p_123
  | 58, _ => exact p_125
  | 59, _ => exact p_127
  | 60, _ => exact p_129
  | 61, _ => exact p_131
  | 62, _ => exact p_133
  | 63, _ => exact p_135
  | 64, _ => exact p_137
  | 65, _ => exact p_139
  | 66, _ => exact p_141
  | 67, _ => exact p_143
  | 68, _ => exact p_145
  | 69, _ => exact p_147
  | 70, _ => exact p_149
  | 71, _ => exact p_151
  | 72, _ => exact p_153
  | 73, _ => exact p_155
  | 74, _ => exact p_157
  | 75, _ => exact p_159
  | 76, _ => exact p_161
  | 77, _ => exact p_163
  | 78, _ => exact p_165
  | 79, _ => exact p_167
  | 80, _ => exact p_169
  | 81, _ => exact p_171
  | 82, _ => exact p_173
  | 83, _ => exact p_175
  | 84, _ => exact p_177
  | 85, _ => exact p_179
  | 86, _ => exact p_181
  | 87, _ => exact p_183
  | 88, _ => exact p_185
  | 89, _ => exact p_187
  | 90, _ => exact p_189
  | 91, _ => exact p_191
  | 92, _ => exact p_193
  | 93, _ => exact p_195
  | 94, _ => exact p_197
  | 95, _ => exact p_199
  | 96, _ => exact p_201
  | 97, _ => exact p_203
  | 98, _ => exact p_205
  | 99, _ => exact p_207
  | 100, _ => exact p_209
  | 101, _ => exact p_211
  | 102, _ => exact p_213
  | 103, _ => exact p_215
  | 104, _ => exact p_217
  | 105, _ => exact p_219
  | 106, _ => exact p_221
  | 107, _ => exact p_223
  | 108, _ => exact p_225
  | 109, _ => exact p_227
  | 110, _ => exact p_229
  | 111, _ => exact p_231
  | 112, _ => exact p_233
  | 113, _ => exact p_235
  | 114, _ => exact p_237
  | 115, _ => exact p_239
  | 116, _ => exact p_241
  | 117, _ => exact p_243
  | 118, _ => exact p_245
  | 119, _ => exact p_247
  | 120, _ => exact p_249
  | 121, _ => exact p_251
  | 122, _ => exact p_253
  | 123, _ => exact p_255
  | 124, _ => exact p_257
  | 125, _ => exact p_259
  | 126, _ => exact p_261
  | 127, _ => exact p_263
  | 128, _ => exact p_265
  | 129, _ => exact p_267
  | 130, _ => exact p_269
  | 131, _ => exact p_271
  | 132, _ => exact p_273
  | 133, _ => exact p_275
  | 134, _ => exact p_277
  | 135, _ => exact p_279
  | 136, _ => exact p_281
  | 137, _ => exact p_283
  | 138, _ => exact p_285
  | 139, _ => exact p_287
  | 140, _ => exact p_289
  | 141, _ => exact p_291
  | 142, _ => exact p_293
  | 143, _ => exact p_295
  | 144, _ => exact p_297
  | 145, _ => exact p_299
  | 146, _ => exact p_301
  | 147, _ => exact p_303
  | 148, _ => exact p_305
  | 149, _ => exact p_307
  | _ + 150, hk => exfalso; omega

private lemma solve_all (n : ℕ) (hlo : 8 ≤ n) (hhi : n ≤ 308) (hodd : Odd n) :
    ∃ p : (ZMod 2)[X], p.natDegree = n ∧ p.support.card = 5 ∧ Irreducible p := by
  obtain ⟨m, rfl⟩ := hodd
  have h := dispatch (m - 4) (by omega)
  rwa [show 2 * (m - 4) + 9 = 2 * m + 1 by omega] at h

end OMA_A344142_H1

theorem OMA.solution : OMA.R_oeis_a344142_R1_H2_R1.H1 :=
  OMA_A344142_H1.solve_all

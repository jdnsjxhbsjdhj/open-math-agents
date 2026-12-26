-- Credit: @ordinarybob
import OMAReductions.R_oeis_a344142_R1_H1_R1
import Mathlib

namespace OMA.P_oeis_a344142_R1_H1_R1_H1

open Polynomial

/-! ### Part 1: Fast pure-kernel GF(2)[X] Rabin irreducibility checker -/

def mkMask : ℕ → ℕ → ℕ
  | 0, _ => 0
  | k + 1, b => ((2 ^ b - 1) <<< (2 * b * k)) ||| mkMask k b

def M256 : ℕ := mkMask 2 256
def M128 : ℕ := mkMask 4 128
def M64  : ℕ := mkMask 8 64
def M32  : ℕ := mkMask 16 32
def M16  : ℕ := mkMask 32 16
def M8   : ℕ := mkMask 64 8
def M4   : ℕ := mkMask 128 4
def M2   : ℕ := mkMask 256 2
def M1   : ℕ := mkMask 512 1

def mortonStep (b mask f : ℕ) : ℕ :=
  (f ||| (f <<< b)) &&& mask

def mortonSq (f : ℕ) : ℕ :=
  let f := mortonStep 256 M256 f
  let f := mortonStep 128 M128 f
  let f := mortonStep 64  M64  f
  let f := mortonStep 32  M32  f
  let f := mortonStep 16  M16  f
  let f := mortonStep 8   M8   f
  let f := mortonStep 4   M4   f
  let f := mortonStep 2   M2   f
  mortonStep 1 M1 f

def sparseStep (n a b c f : ℕ) : ℕ :=
  let mask := (1 <<< n) - 1
  let lo := f &&& mask
  let hi := f >>> n
  lo ^^^ hi ^^^ (hi <<< c) ^^^ (hi <<< b) ^^^ (hi <<< a)

def sqModPenta (n a b c f : ℕ) : ℕ :=
  let s := mortonSq f
  let r1 := sparseStep n a b c s
  sparseStep n a b c r1

def iterSq (n a b c : ℕ) : ℕ → ℕ → ℕ
  | 0, f => f
  | k + 1, f => iterSq n a b c k (sqModPenta n a b c f)

def bitLen (x : ℕ) : ℕ :=
  if x == 0 then 0 else Nat.log2 x + 1

def polyModAux : ℕ → ℕ → ℕ → ℕ → ℕ
  | 0, a, _, _ => a
  | fuel + 1, a, b, db =>
    let da := bitLen a
    if da < db then a
    else polyModAux fuel (a ^^^ (b <<< (da - db))) b db

def polyGcdAux : ℕ → ℕ → ℕ → ℕ
  | 0, a, _ => a
  | fuel + 1, a, b =>
    if b == 0 then a
    else
      let db := bitLen b
      let r := polyModAux 320 a b db
      polyGcdAux fuel b r

def stripPrime : ℕ → ℕ → ℕ → ℕ
  | 0, n, _ => n
  | fuel + 1, n, q =>
    if q ≤ 1 then n else if n % q == 0 then stripPrime fuel (n / q) q else n

def stripAll (n : ℕ) : List ℕ → ℕ
  | [] => n
  | q :: qs => stripAll (stripPrime 10 n q) qs

def isPrimeCheckAux : ℕ → ℕ → ℕ → Bool
  | 0, _, _ => true
  | fuel + 1, q, d =>
    if d * d > q then true
    else if q % d == 0 then false
    else isPrimeCheckAux fuel q (d + 1)

def isPrimeCheck (q : ℕ) : Bool :=
  if q < 2 then false else isPrimeCheckAux q q 2

def rabinLoop (n a b c p : ℕ) : ℕ → ℕ → List ℕ → Bool
  | step, cur, [] =>
    if step ≤ n then iterSq n a b c (n - step) cur == 2 else false
  | step, cur, q :: qs =>
    let t := n / q
    if step ≤ t then
      let cur' := iterSq n a b c (t - step) cur
      let g := polyGcdAux 320 p (cur' ^^^ 2)
      if g == 1 then rabinLoop n a b c p t cur' qs else false
    else false

def rabinCheck (n a b c : ℕ) (ps : List ℕ) : Bool :=
  let p := (1 <<< n) ||| (1 <<< a) ||| (1 <<< b) ||| (1 <<< c) ||| 1
  (0 < c) && (c < b) && (b < a) && (2 * a ≤ n) && (n ≤ 308) &&
  (ps.all fun q => isPrimeCheck q && (n % q == 0)) &&
  (stripAll n ps == 1) &&
  rabinLoop n a b c p 0 2 ps

/-! ### Part 2: Bit-mask to `(ZMod 2)[X]` bridge -/

noncomputable def toPoly (f : ℕ) : (ZMod 2)[X] :=
  ∑ i ∈ Finset.range (Nat.log2 f + 1), if f.testBit i then X ^ i else 0

lemma testBit_false_of_gt_log2 {f k : ℕ} (hk : Nat.log2 f < k) : f.testBit k = false := by
  by_cases hf : f = 0
  · subst hf; simp
  · exact Nat.testBit_lt_two_pow ((Nat.log2_lt hf).mp hk)

lemma toPoly_coeff (f k : ℕ) : (toPoly f).coeff k = if f.testBit k then 1 else 0 := by
  unfold toPoly
  rw [finsetSum_coeff]
  by_cases hk : k < Nat.log2 f + 1
  · rw [Finset.sum_eq_single k]
    · split_ifs <;> simp
    · intro i _ hik
      split_ifs <;> simp [coeff_X_pow, hik.symm]
    · intro hnot
      exact absurd (Finset.mem_range.mpr hk) hnot
  · have hf : f.testBit k = false := testBit_false_of_gt_log2 (by omega)
    rw [hf, if_neg Bool.false_ne_true]
    apply Finset.sum_eq_zero
    intro i hi
    have hik : i ≠ k := by
      have := Finset.mem_range.mp hi
      omega
    split_ifs <;> simp [coeff_X_pow, hik.symm]

lemma toPoly_zero : toPoly 0 = 0 := by
  ext k; simp [toPoly_coeff]

lemma toPoly_one : toPoly 1 = 1 := by
  ext k
  cases k with
  | zero => simp [toPoly_coeff]
  | succ k =>
    have h : (1 : ℕ).testBit (k + 1) = false :=
      Nat.testBit_lt_two_pow (by
        have : 2 ≤ 2 ^ (k + 1) := by
          calc 2 = 2 ^ 1 := by norm_num
            _ ≤ 2 ^ (k + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
        omega)
    simp [toPoly_coeff, coeff_one, h]

lemma toPoly_two : toPoly 2 = X := by
  ext k
  rcases k with _ | _ | k
  · simp [toPoly_coeff]
  · simp [toPoly_coeff, show (2 : ℕ).testBit 1 = true by decide]
  · have h : (2 : ℕ).testBit (k + 2) = false :=
      Nat.testBit_lt_two_pow (by
        have : 4 ≤ 2 ^ (k + 2) := by
          calc 4 = 2 ^ 2 := by norm_num
            _ ≤ 2 ^ (k + 2) := Nat.pow_le_pow_right (by norm_num) (by omega)
        omega)
    simp [toPoly_coeff, coeff_X, h]

lemma toPoly_xor (f g : ℕ) : toPoly (f ^^^ g) = toPoly f + toPoly g := by
  ext k
  rw [coeff_add, toPoly_coeff, toPoly_coeff, toPoly_coeff, Nat.testBit_xor]
  cases f.testBit k <;> cases g.testBit k <;> decide

lemma toPoly_shiftLeft (f k : ℕ) : toPoly (f <<< k) = toPoly f * X ^ k := by
  ext i
  rw [toPoly_coeff, coeff_mul_X_pow', toPoly_coeff, Nat.testBit_shiftLeft]
  by_cases h : k ≤ i
  · simp [h]
  · simp [h]

lemma toPoly_split (n f : ℕ) :
    toPoly f = toPoly (f &&& ((1 <<< n) - 1)) + toPoly (f >>> n) * X ^ n := by
  ext k
  rw [coeff_add, coeff_mul_X_pow', toPoly_coeff, toPoly_coeff, toPoly_coeff]
  have hmask : (1 <<< n) - 1 = 2 ^ n - 1 := by simp [Nat.shiftLeft_eq]
  rw [hmask, Nat.and_two_pow_sub_one_eq_mod, Nat.testBit_mod_two_pow, Nat.testBit_shiftRight]
  by_cases hk : k < n
  · have hge : ¬ n ≤ k := by omega
    simp [hk, hge]
  · have hge : n ≤ k := by omega
    have hadd : n + (k - n) = k := by omega
    simp [hk, hge, hadd]

/-! ### Part 3: Morton bit-spreading soundness -/

lemma mkMask_testBit (m b : ℕ) (hb : 0 < b) :
    ∀ k, (mkMask m b).testBit k = (decide (k < 2 * b * m) && decide (k % (2 * b) < b)) := by
  induction m with
  | zero =>
    intro k; simp [mkMask]
  | succ m ih =>
    intro k
    simp only [mkMask, Nat.testBit_lor, Nat.testBit_shiftLeft, ih]
    have hstep : 2 * b * (m + 1) = 2 * b * m + 2 * b := by ring
    by_cases h1 : 2 * b * m ≤ k
    · by_cases h2 : k < 2 * b * (m + 1)
      · have hlt : ¬ k < 2 * b * m := by omega
        have hsub : k - 2 * b * m = k % (2 * b) := by
          have heq : k = (2 * b) * m + (k - 2 * b * m) := by omega
          conv_rhs => rw [heq, Nat.mul_add_mod]
          exact (Nat.mod_eq_of_lt (by omega)).symm
        simp only [h1, h2, hlt, decide_true, decide_false, Bool.true_and, Bool.false_and,
          Bool.or_false, hsub, Nat.testBit_two_pow_sub_one]
      · have hlt : ¬ k < 2 * b * m := by omega
        have hge : ¬ k - 2 * b * m < b := by omega
        simp only [h1, h2, hlt, decide_true, decide_false, Bool.true_and, Bool.false_and,
          Bool.or_false, Nat.testBit_two_pow_sub_one, hge]
    · have h2 : k < 2 * b * (m + 1) := by omega
      have hlt : k < 2 * b * m := by omega
      simp [h1, h2, hlt]

lemma mortonStep_spec {b m f x : ℕ} (hb : 0 < b) (hf : ∀ k ≥ b * m, f.testBit k = false)
    (hx : ∀ k, x.testBit k =
      if k % (4 * b) < 2 * b then f.testBit (2 * b * (k / (4 * b)) + k % (4 * b)) else false) :
    ∀ k, (mortonStep b (mkMask m b) x).testBit k =
      if k % (2 * b) < b then f.testBit (b * (k / (2 * b)) + k % (2 * b)) else false := by
  intro k
  unfold mortonStep
  rw [Nat.testBit_land, Nat.testBit_lor, Nat.testBit_shiftLeft, mkMask_testBit m b hb]
  by_cases hmod : k % (2 * b) < b
  · rw [if_pos hmod]
    by_cases hlim : k < 2 * b * m
    · simp only [hlim, hmod, decide_true, Bool.and_true]
      -- Split on whether k % (4*b) < 2*b or >= 2*b
      have h4 := Nat.mod_lt k (show 0 < 4 * b by omega)
      have hrel : k % (2 * b) = (k % (4 * b)) % (2 * b) := by
        rw [Nat.mod_mod_of_dvd]
        exact ⟨2, by ring⟩
      by_cases hhalf : k % (4 * b) < 2 * b
      · have hk4 : k % (4 * b) < b := by
          rw [Nat.mod_eq_of_lt hhalf] at hrel; omega
        have hx1 : x.testBit k = f.testBit (b * (k / (2 * b)) + k % (2 * b)) := by
          rw [hx, if_pos hhalf]
          congr 1
          have heq : k = (2 * b) * (2 * (k / (4 * b))) + k % (4 * b) := by
            calc k = 4 * b * (k / (4 * b)) + k % (4 * b) := (Nat.div_add_mod k (4 * b)).symm
              _ = (2 * b) * (2 * (k / (4 * b))) + k % (4 * b) := by ring
          have hq : k / (2 * b) = 2 * (k / (4 * b)) := by
            conv_lhs => rw [heq]
            rw [Nat.mul_add_div (show 0 < 2 * b by omega),
              Nat.div_eq_of_lt (show k % (4 * b) < 2 * b by omega), add_zero]
          rw [hq, hrel, Nat.mod_eq_of_lt hhalf]
          ring
        have hx2 : (decide (b ≤ k) && x.testBit (k - b)) = false := by
          by_cases hbk : b ≤ k
          · simp only [hbk, decide_true, Bool.true_and, hx]
            have hkb : ¬ (k - b) % (4 * b) < 2 * b := by
              have hq1 : 1 ≤ k / (4 * b) := by
                by_contra h0
                have hq0 : k / (4 * b) = 0 := Nat.lt_one_iff.mp (Nat.lt_of_not_le h0)
                have hd := Nat.div_add_mod k (4 * b)
                rw [hq0, mul_zero, zero_add] at hd
                omega
              have hd := Nat.div_add_mod k (4 * b)
              have hmod' : (k - b) % (4 * b) = 3 * b + k % (4 * b) := by
                have heq : k - b = 4 * b * (k / (4 * b) - 1) + (3 * b + k % (4 * b)) := by
                  have hmul : 4 * b * (k / (4 * b)) = 4 * b * (k / (4 * b) - 1) + 4 * b := by
                    have : k / (4 * b) = (k / (4 * b) - 1) + 1 := by omega
                    conv_lhs => rw [this]
                    ring
                  omega
                rw [heq, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
              omega
            simp [hkb]
          · simp [hbk]
        rw [hx1, hx2, Bool.or_false]
      · have hge2b : 2 * b ≤ k % (4 * b) := by omega
        have hmod2b : k % (2 * b) = k % (4 * b) - 2 * b := by
          rw [hrel]
          have heq : k % (4 * b) = (2 * b) * 1 + (k % (4 * b) - 2 * b) := by
            rw [mul_one]; omega
          conv_lhs => rw [heq]
          rw [Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
        have hk4 : k % (4 * b) < 3 * b := by omega
        have hbk : b ≤ k := by
          have := Nat.div_add_mod k (4 * b); omega
        have hx1 : x.testBit k = false := by rw [hx, if_neg hhalf]
        have hkb_mod : (k - b) % (4 * b) = k % (4 * b) - b := by
          have hd := Nat.div_add_mod k (4 * b)
          have heq : k - b = 4 * b * (k / (4 * b)) + (k % (4 * b) - b) := by omega
          rw [heq, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
        have hkb_div : (k - b) / (4 * b) = k / (4 * b) := by
          have hd := Nat.div_add_mod k (4 * b)
          have heq : k - b = (4 * b) * (k / (4 * b)) + (k % (4 * b) - b) := by omega
          conv_lhs => rw [heq]
          rw [Nat.mul_add_div (show 0 < 4 * b by omega),
            Nat.div_eq_of_lt (show k % (4 * b) - b < 4 * b by omega), add_zero]
        have hx2 : x.testBit (k - b) = f.testBit (b * (k / (2 * b)) + k % (2 * b)) := by
          rw [hx, if_pos (by omega), hkb_mod, hkb_div]
          congr 1
          have heq : k = (2 * b) * (2 * (k / (4 * b)) + 1) + (k % (4 * b) - 2 * b) := by
            have hd := Nat.div_add_mod k (4 * b)
            have hr : (2 * b) * (2 * (k / (4 * b)) + 1) = 4 * b * (k / (4 * b)) + 2 * b := by ring
            omega
          have hq : k / (2 * b) = 2 * (k / (4 * b)) + 1 := by
            conv_lhs => rw [heq]
            rw [Nat.mul_add_div (show 0 < 2 * b by omega),
              Nat.div_eq_of_lt (show k % (4 * b) - 2 * b < 2 * b by omega), add_zero]
          rw [hq, hmod2b]
          have hr : b * (2 * (k / (4 * b)) + 1) = 2 * b * (k / (4 * b)) + b := by ring
          omega
        simp [hx1, hbk, hx2]
    · simp only [hlim, decide_false, Bool.false_and, Bool.and_false]
      symm
      apply hf
      have hm_le : m ≤ k / (2 * b) :=
        (Nat.le_div_iff_mul_le (show 0 < 2 * b by omega)).mpr (by rw [mul_comm]; omega)
      exact le_trans (Nat.mul_le_mul_left b hm_le) (Nat.le_add_right _ _)
  · simp [hmod]

lemma mortonSq_testBit {f : ℕ} (hf : ∀ k ≥ 512, f.testBit k = false) :
    ∀ k, (mortonSq f).testBit k = if k % 2 = 0 then f.testBit (k / 2) else false := by
  have h0 : ∀ k, f.testBit k =
      if k % (4 * 256) < 2 * 256 then f.testBit (2 * 256 * (k / (4 * 256)) + k % (4 * 256)) else false := by
    intro k
    by_cases hk : k < 512
    · have h1 : k % 1024 = k := Nat.mod_eq_of_lt (by omega)
      have h2 : k / 1024 = 0 := Nat.div_eq_of_lt (by omega)
      simp [h1, h2, hk]
    · have hfl : f.testBit k = false := hf k (by omega)
      rw [hfl]
      split_ifs with hlt
      · symm
        apply hf
        have hd := Nat.div_add_mod k 1024
        have hq : 1 ≤ k / 1024 := by omega
        omega
      · rfl
  have h1 := mortonStep_spec (b := 256) (m := 2) (by norm_num) hf h0
  have h2 := mortonStep_spec (b := 128) (m := 4) (by norm_num) hf h1
  have h3 := mortonStep_spec (b := 64)  (m := 8) (by norm_num) hf h2
  have h4 := mortonStep_spec (b := 32)  (m := 16) (by norm_num) hf h3
  have h5 := mortonStep_spec (b := 16)  (m := 32) (by norm_num) hf h4
  have h6 := mortonStep_spec (b := 8)   (m := 64) (by norm_num) hf h5
  have h7 := mortonStep_spec (b := 4)   (m := 128) (by norm_num) hf h6
  have h8 := mortonStep_spec (b := 2)   (m := 256) (by norm_num) hf h7
  have h9 := mortonStep_spec (b := 1)   (m := 512) (by norm_num) hf h8
  intro k
  have hk := h9 k
  change (mortonSq f).testBit k = _ at hk
  rw [hk]
  by_cases he : k % 2 = 0
  · simp [he]
  · have : ¬ k % 2 < 1 := by omega
    simp [he, this]

lemma toPoly_mortonSq {f : ℕ} (hf : ∀ k ≥ 512, f.testBit k = false) :
    toPoly (mortonSq f) = (toPoly f) ^ 2 := by
  have hsq : (toPoly f) ^ 2 =
      ∑ i ∈ Finset.range (Nat.log2 f + 1), if f.testBit i then (X : (ZMod 2)[X]) ^ (2 * i) else 0 := by
    unfold toPoly
    have hsum2 : ∀ (s : Finset ℕ) (g : ℕ → (ZMod 2)[X]),
        (∑ i ∈ s, g i) ^ 2 = ∑ i ∈ s, (g i) ^ 2 := by
      intro s g
      induction s using Finset.induction_on with
      | empty => simp
      | insert a s ha ih =>
        rw [Finset.sum_insert ha, Finset.sum_insert ha, add_pow_char, ih]
    rw [hsum2]
    apply Finset.sum_congr rfl
    intro i _
    split_ifs
    · rw [← pow_mul, mul_comm]
    · simp
  ext k
  rw [toPoly_coeff, mortonSq_testBit hf, hsq, finsetSum_coeff]
  by_cases he : k % 2 = 0
  · rw [if_pos he]
    by_cases hlt : k / 2 < Nat.log2 f + 1
    · rw [Finset.sum_eq_single (k / 2)]
      · have hk2 : 2 * (k / 2) = k := by omega
        rw [hk2]
        split_ifs <;> simp
      · intro i _ hik
        have hne : k ≠ 2 * i := by omega
        split_ifs <;> simp [coeff_X_pow, hne]
      · intro hnot; exact absurd (Finset.mem_range.mpr hlt) hnot
    · have hfb : f.testBit (k / 2) = false := testBit_false_of_gt_log2 (by omega)
      rw [hfb, if_neg Bool.false_ne_true]
      symm
      apply Finset.sum_eq_zero
      intro i hi
      have hne : k ≠ 2 * i := by have := Finset.mem_range.mp hi; omega
      split_ifs <;> simp [coeff_X_pow, hne]
  · rw [if_neg he, if_neg Bool.false_ne_true]
    symm
    apply Finset.sum_eq_zero
    intro i _
    have hne : k ≠ 2 * i := by omega
    split_ifs <;> simp [coeff_X_pow, hne]

/-! ### Part 4: Sparse reduction & GCD soundness -/

def pentaNat (n a b c : ℕ) : ℕ :=
  (1 <<< n) ||| (1 <<< a) ||| (1 <<< b) ||| (1 <<< c) ||| 1

lemma testBit_one_shiftLeft (m k : ℕ) : (1 <<< m).testBit k = decide (k = m) := by
  rw [Nat.testBit_shiftLeft]
  by_cases hm : k = m
  · subst hm; simp
  · by_cases hle : m ≤ k
    · have hpos : 1 ≤ k - m := by omega
      have htb : (1 : ℕ).testBit (k - m) = false := by
        apply Nat.testBit_lt_two_pow
        calc 1 < 2 ^ 1 := by norm_num
          _ ≤ 2 ^ (k - m) := Nat.pow_le_pow_right (by norm_num) hpos
      simp [hm, hle, htb]
    · simp [hm, hle]

lemma toPoly_penta {n a b c : ℕ} (hc : 0 < c) (hcb : c < b) (hba : b < a) (han : a < n) :
    toPoly (pentaNat n a b c) = X ^ n + X ^ a + X ^ b + X ^ c + 1 := by
  have hxor : pentaNat n a b c =
      ((((1 <<< n) ^^^ (1 <<< a)) ^^^ (1 <<< b)) ^^^ (1 <<< c)) ^^^ 1 := by
    apply Nat.eq_of_testBit_eq
    intro k
    simp only [pentaNat, Nat.testBit_lor, Nat.testBit_xor, testBit_one_shiftLeft]
    have hbit0 : (1 : ℕ).testBit k = decide (k = 0) := by
      simpa using testBit_one_shiftLeft 0 k
    rw [hbit0]
    cases hn' : decide (k = n) <;> cases ha' : decide (k = a) <;>
      cases hb' : decide (k = b) <;> cases hc' : decide (k = c) <;>
      cases h0' : decide (k = 0) <;>
      simp_all <;> omega
  rw [hxor, toPoly_xor, toPoly_xor, toPoly_xor, toPoly_xor,
    toPoly_shiftLeft, toPoly_shiftLeft, toPoly_shiftLeft, toPoly_shiftLeft,
    toPoly_one, one_mul, one_mul, one_mul, one_mul]

lemma penta_natDegree {n a b c : ℕ} (hc : 0 < c) (hcb : c < b) (hba : b < a) (han : a < n) :
    (toPoly (pentaNat n a b c)).natDegree = n := by
  rw [toPoly_penta hc hcb hba han]
  have hle : (X ^ a + X ^ b + X ^ c + 1 : (ZMod 2)[X]).natDegree < n := by
    have h1 : (X ^ a : (ZMod 2)[X]).natDegree ≤ a := natDegree_X_pow_le a
    have h2 : (X ^ b : (ZMod 2)[X]).natDegree ≤ b := natDegree_X_pow_le b
    have h3 : (X ^ c : (ZMod 2)[X]).natDegree ≤ c := natDegree_X_pow_le c
    have h4 : (1 : (ZMod 2)[X]).natDegree = 0 := natDegree_one
    have := natDegree_add_le (X ^ a + X ^ b + X ^ c : (ZMod 2)[X]) 1
    have := natDegree_add_le (X ^ a + X ^ b : (ZMod 2)[X]) (X ^ c)
    have := natDegree_add_le (X ^ a : (ZMod 2)[X]) (X ^ b)
    omega
  rw [show (X ^ n + X ^ a + X ^ b + X ^ c + 1 : (ZMod 2)[X]) =
      X ^ n + (X ^ a + X ^ b + X ^ c + 1) by ring]
  rw [natDegree_add_eq_left_of_natDegree_lt (by rw [natDegree_X_pow]; exact hle), natDegree_X_pow]

lemma penta_support_card {n a b c : ℕ} (hc : 0 < c) (hcb : c < b) (hba : b < a) (han : a < n) :
    (toPoly (pentaNat n a b c)).support.card = 5 := by
  have hsup : (toPoly (pentaNat n a b c)).support = {n, a, b, c, 0} := by
    ext k
    rw [mem_support_iff, toPoly_coeff]
    simp only [pentaNat, Nat.testBit_lor, testBit_one_shiftLeft,
      Finset.mem_insert, Finset.mem_singleton]
    have hbit0 : (1 : ℕ).testBit k = decide (k = 0) := by
      simpa using testBit_one_shiftLeft 0 k
    rw [hbit0]
    simp only [or_assoc, Bool.or_eq_true, decide_eq_true_eq]
    split_ifs with h <;> simp [h]
  rw [hsup]
  simp [Finset.card_insert_of_notMem, show n ≠ a by omega, show n ≠ b by omega,
    show n ≠ c by omega, show n ≠ 0 by omega, show a ≠ b by omega, show a ≠ c by omega,
    show a ≠ 0 by omega, show b ≠ c by omega, show b ≠ 0 by omega, show c ≠ 0 by omega]

lemma dvd_sparseStep_sub {n a b c f : ℕ} (hc : 0 < c) (hcb : c < b) (hba : b < a) (han : a < n) :
    toPoly (pentaNat n a b c) ∣ toPoly (sparseStep n a b c f) - toPoly f := by
  unfold sparseStep
  rw [toPoly_xor, toPoly_xor, toPoly_xor, toPoly_xor,
    toPoly_shiftLeft, toPoly_shiftLeft, toPoly_shiftLeft]
  rw [toPoly_split n f]
  rw [toPoly_penta hc hcb hba han]
  refine ⟨toPoly (f >>> n), ?_⟩
  have h2 : ∀ u : (ZMod 2)[X], u + u = 0 := fun u => by
    have : (2 : (ZMod 2)[X]) = 0 := by
      rw [show (2 : (ZMod 2)[X]) = C (2 : ZMod 2) from (map_ofNat C 2).symm,
        show (2 : ZMod 2) = 0 by decide, map_zero]
    calc u + u = 2 * u := by ring
      _ = 0 := by rw [this, zero_mul]
  have hsub : ∀ u v : (ZMod 2)[X], u - v = u + v := fun u v => by
    rw [sub_eq_add_neg]
    congr 1
    exact (eq_neg_of_add_eq_zero_left (h2 v)).symm
  rw [hsub]
  have hcancel : toPoly (f &&& ((1 <<< n) - 1)) + toPoly (f &&& ((1 <<< n) - 1)) = 0 := h2 _
  calc (toPoly (f &&& ((1 <<< n) - 1)) + toPoly (f >>> n) +
        toPoly (f >>> n) * X ^ c + toPoly (f >>> n) * X ^ b + toPoly (f >>> n) * X ^ a) +
        (toPoly (f &&& ((1 <<< n) - 1)) + toPoly (f >>> n) * X ^ n)
      = (toPoly (f &&& ((1 <<< n) - 1)) + toPoly (f &&& ((1 <<< n) - 1))) +
        (X ^ n + X ^ a + X ^ b + X ^ c + 1) * toPoly (f >>> n) := by ring
    _ = (X ^ n + X ^ a + X ^ b + X ^ c + 1) * toPoly (f >>> n) := by rw [hcancel, zero_add]

lemma lt_two_pow_of_xor {x y m : ℕ} (hx : x < 2 ^ m) (hy : y < 2 ^ m) : x ^^^ y < 2 ^ m :=
  Nat.xor_lt_two_pow hx hy

lemma sparseStep_lt {n a b c d x : ℕ} (hcb : c < b) (hba : b < a)
    (hx : x < 2 ^ (n + d)) :
    sparseStep n a b c x < 2 ^ (max n (d + a)) := by
  unfold sparseStep
  set M := max n (d + a)
  have hlo : x &&& ((1 <<< n) - 1) < 2 ^ M := by
    rw [show (1 <<< n) - 1 = 2 ^ n - 1 by simp [Nat.shiftLeft_eq], Nat.and_two_pow_sub_one_eq_mod]
    exact lt_of_lt_of_le (Nat.mod_lt x (by positivity))
      (Nat.pow_le_pow_right (by norm_num) (le_max_left _ _))
  have hhi : x >>> n < 2 ^ d := by
    rw [Nat.shiftRight_eq_div_pow, Nat.div_lt_iff_lt_mul (by positivity), ← pow_add, add_comm]
    exact hx
  have hsh : ∀ k ≤ a, (x >>> n) <<< k < 2 ^ M := by
    intro k hk
    rw [Nat.shiftLeft_eq]
    calc (x >>> n) * 2 ^ k < 2 ^ d * 2 ^ k := Nat.mul_lt_mul_of_pos_right hhi (by positivity)
      _ = 2 ^ (d + k) := (pow_add 2 d k).symm
      _ ≤ 2 ^ (d + a) := Nat.pow_le_pow_right (by norm_num) (by omega)
      _ ≤ 2 ^ M := Nat.pow_le_pow_right (by norm_num) (le_max_right _ _)
  have hhiM : x >>> n < 2 ^ M := by simpa using hsh 0 (Nat.zero_le a)
  exact Nat.xor_lt_two_pow (Nat.xor_lt_two_pow (Nat.xor_lt_two_pow
    (Nat.xor_lt_two_pow hlo hhiM) (hsh c (by omega))) (hsh b (by omega))) (hsh a le_rfl)

lemma sqModPenta_lt {n a b c f : ℕ} (hc : 0 < c) (hcb : c < b) (hba : b < a) (h2a : 2 * a ≤ n)
    (hn : n ≤ 308) (hf : f < 2 ^ n) :
    sqModPenta n a b c f < 2 ^ n := by
  have hf512 : ∀ k ≥ 512, f.testBit k = false := fun k hk =>
    Nat.testBit_lt_two_pow (lt_of_lt_of_le hf (Nat.pow_le_pow_right (Nat.succ_pos 1) (by omega)))
  have hn1 : 1 ≤ n := by omega
  have hs : mortonSq f < 2 ^ (n + (n - 1)) := by
    have hmod : mortonSq f % 2 ^ (n + (n - 1)) = mortonSq f := by
      apply Nat.eq_of_testBit_eq
      intro k
      rw [Nat.testBit_mod_two_pow]
      by_cases hk : k < n + (n - 1)
      · simp [hk]
      · simp only [hk, decide_false, Bool.false_and]
        rw [mortonSq_testBit hf512]
        split_ifs with he
        · symm
          exact Nat.testBit_lt_two_pow
            (lt_of_lt_of_le hf (Nat.pow_le_pow_right (Nat.succ_pos 1) (by omega)))
        · rfl
    rw [← hmod]
    exact Nat.mod_lt _ (by positivity)
  unfold sqModPenta
  have hr1 : sparseStep n a b c (mortonSq f) < 2 ^ (n + (a - 1)) := by
    have h := sparseStep_lt hcb hba hs
    have hmax : max n (n - 1 + a) = n + (a - 1) := by omega
    rwa [hmax] at h
  have hr2 := sparseStep_lt hcb hba hr1
  have hmax2 : max n (a - 1 + a) = n := by omega
  rwa [hmax2] at hr2

lemma dvd_sqModPenta_sub {n a b c f : ℕ} (hc : 0 < c) (hcb : c < b) (hba : b < a)
    (h2a : 2 * a ≤ n) (hn : n ≤ 308) (hf : f < 2 ^ n) :
    toPoly (pentaNat n a b c) ∣ toPoly (sqModPenta n a b c f) - (toPoly f) ^ 2 := by
  have han : a < n := by omega
  have hf512 : ∀ k ≥ 512, f.testBit k = false := fun k hk =>
    Nat.testBit_lt_two_pow (lt_of_lt_of_le hf (Nat.pow_le_pow_right (Nat.succ_pos 1) (by omega)))
  unfold sqModPenta
  have h1 := dvd_sparseStep_sub (f := mortonSq f) hc hcb hba han
  have h2 := dvd_sparseStep_sub (f := sparseStep n a b c (mortonSq f)) hc hcb hba han
  have hsum := dvd_add h2 h1
  rw [sub_add_sub_cancel, toPoly_mortonSq hf512] at hsum
  exact hsum

lemma iterSq_spec {n a b c : ℕ} (hc : 0 < c) (hcb : c < b) (hba : b < a)
    (h2a : 2 * a ≤ n) (hn : n ≤ 308) :
    ∀ k f, f < 2 ^ n →
      iterSq n a b c k f < 2 ^ n ∧
      toPoly (pentaNat n a b c) ∣ toPoly (iterSq n a b c k f) - (toPoly f) ^ (2 ^ k) := by
  intro k
  induction k with
  | zero =>
    intro f hf
    exact ⟨hf, by simp [iterSq]⟩
  | succ k ih =>
    intro f hf
    have hf1 : sqModPenta n a b c f < 2 ^ n := sqModPenta_lt hc hcb hba h2a hn hf
    obtain ⟨hlt, hdvd1⟩ := ih (sqModPenta n a b c f) hf1
    refine ⟨hlt, ?_⟩
    have hdvd0 := dvd_sqModPenta_sub hc hcb hba h2a hn hf
    have hpow_dvd : toPoly (pentaNat n a b c) ∣
        (toPoly (sqModPenta n a b c f)) ^ (2 ^ k) - ((toPoly f) ^ 2) ^ (2 ^ k) := by
      -- In char 2, (A - B)^(2^k) = A^(2^k) - B^(2^k)!
      have hchar : (toPoly (sqModPenta n a b c f) - (toPoly f) ^ 2) ^ (2 ^ k) =
          (toPoly (sqModPenta n a b c f)) ^ (2 ^ k) - ((toPoly f) ^ 2) ^ (2 ^ k) := by
        rw [sub_pow_char_pow]
      rw [← hchar]
      exact dvd_pow hdvd0 (by positivity)
    have hsum := dvd_add hdvd1 hpow_dvd
    rw [sub_add_sub_cancel, ← pow_mul, ← pow_succ'] at hsum
    exact hsum

lemma dvd_polyModAux {g : (ZMod 2)[X]} :
    ∀ fuel a b db, g ∣ toPoly a → g ∣ toPoly b → g ∣ toPoly (polyModAux fuel a b db)
  | 0, _, _, _, ha, _ => ha
  | fuel + 1, a, b, db, ha, hb => by
    unfold polyModAux
    dsimp only
    split_ifs
    · exact ha
    · apply dvd_polyModAux fuel _ b db _ hb
      rw [toPoly_xor, toPoly_shiftLeft]
      exact dvd_add ha (dvd_mul_of_dvd_left hb _)

lemma dvd_polyGcdAux {g : (ZMod 2)[X]} :
    ∀ fuel a b, g ∣ toPoly a → g ∣ toPoly b → g ∣ toPoly (polyGcdAux fuel a b)
  | 0, _, _, ha, _ => ha
  | fuel + 1, a, b, ha, hb => by
    unfold polyGcdAux
    dsimp only
    split_ifs
    · exact ha
    · apply dvd_polyGcdAux fuel b _ hb
      exact dvd_polyModAux 320 a b (bitLen b) ha hb

/-! ### Part 5: `stripAll` and `isPrimeCheck` soundness -/

lemma prime_of_isPrimeCheckAux {q : ℕ} (hq2 : 2 ≤ q) :
    ∀ fuel d, 2 ≤ d → q ≤ fuel + d →
      (∀ m, 2 ≤ m → m < d → ¬ m ∣ q) →
      isPrimeCheckAux fuel q d = true → q.Prime
  | 0, d, hd2, hle, hno, _ => by
    rw [Nat.prime_def_lt]
    refine ⟨hq2, fun m hm hm_dvd => ?_⟩
    have hm_pos : 0 < m := Nat.pos_of_dvd_of_pos hm_dvd (by omega)
    by_contra hm1
    exact hno m (by omega) (by omega) hm_dvd
  | fuel + 1, d, hd2, hle, hno, hchk => by
    unfold isPrimeCheckAux at hchk
    split_ifs at hchk with hgt hdvd
    · rw [Nat.prime_def_lt']
      refine ⟨hq2, fun m hm2 hmq hm_dvd => ?_⟩
      by_cases hmd : m < d
      · exact hno m hm2 hmd hm_dvd
      · have hqdiv : q / m ∣ q := Nat.div_dvd_of_dvd hm_dvd
        have hlt : q / m < d := by
          have : m * (q / m) = q := Nat.mul_div_cancel' hm_dvd
          nlinarith
        have hge2 : 2 ≤ q / m := by
          have : m * (q / m) = q := Nat.mul_div_cancel' hm_dvd
          nlinarith
        exact hno (q / m) hge2 hlt hqdiv
    · apply prime_of_isPrimeCheckAux hq2 fuel (d + 1) (by omega) (by omega) _ hchk
      intro m hm2 hlt hm_dvd
      by_cases hmd : m < d
      · exact hno m hm2 hmd hm_dvd
      · have rfl_m : m = d := by omega
        subst rfl_m
        exact hdvd (by simpa [Nat.dvd_iff_mod_eq_zero] using hm_dvd)

lemma prime_of_isPrimeCheck {q : ℕ} (h : isPrimeCheck q = true) : q.Prime := by
  unfold isPrimeCheck at h
  split_ifs at h with hlt
  exact prime_of_isPrimeCheckAux (by omega) q 2 le_rfl (by omega) (fun _ h1 h2 => by omega) h

lemma stripPrime_dvd_of_prime {r : ℕ} (hr : r.Prime) :
    ∀ fuel n q, r ∣ n → q.Prime → r ≠ q → r ∣ stripPrime fuel n q
  | 0, _, _, hrn, _, _ => hrn
  | fuel + 1, n, q, hrn, hq, hrq => by
    unfold stripPrime
    split_ifs with h1 hmod
    · exact hrn
    · apply stripPrime_dvd_of_prime hr fuel (n / q) q _ hq hrq
      have hqd : q ∣ n := Nat.dvd_of_mod_eq_zero (by simpa using hmod)
      have hmul : q * (n / q) = n := Nat.mul_div_cancel' hqd
      rw [← hmul] at hrn
      rcases hr.dvd_mul.mp hrn with h | h
      · exact absurd ((hq.eq_one_or_self_of_dvd r h).resolve_left hr.ne_one) hrq
      · exact h
    · exact hrn

lemma mem_of_stripAll_eq_one {r : ℕ} (hr : r.Prime) :
    ∀ ps n, (∀ q ∈ ps, q.Prime) → r ∣ n → stripAll n ps = 1 → r ∈ ps
  | [], n, _, hrn, h1 => by
    simp [stripAll] at h1
    subst h1
    exact absurd (Nat.dvd_one.mp hrn) hr.ne_one
  | q :: qs, n, hps, hrn, h1 => by
    by_cases hrq : r = q
    · exact List.mem_cons.mpr (Or.inl hrq)
    · apply List.mem_cons_of_mem
      have hq : q.Prime := hps q (List.mem_cons_self ..)
      have hr' : r ∣ stripPrime 10 n q := stripPrime_dvd_of_prime hr 10 n q hrn hq hrq
      exact mem_of_stripAll_eq_one hr qs (stripPrime 10 n q)
        (fun x hx => hps x (List.mem_cons_of_mem q hx)) hr' h1

/-! ### Part 6: Rabin's irreducibility theorem over `ZMod 2` -/

lemma dvd_of_two_pow_sub_one_dvd {d n : ℕ} (hd : 0 < d)
    (hdvd : 2 ^ d - 1 ∣ 2 ^ n - 1) : d ∣ n := by
  rw [Nat.dvd_iff_mod_eq_zero]
  set r := n % d
  set q := n / d
  have hnq : n = d * q + r := (Nat.div_add_mod n d).symm
  have hrlt : r < d := Nat.mod_lt n hd
  -- Show 2^d - 1 ∣ 2^r - 1
  have hmod1 : 2 ^ (d * q) ≡ 1 [MOD 2 ^ d - 1] := by
    rw [pow_mul]
    have h1 : 2 ^ d ≡ 1 [MOD 2 ^ d - 1] := by
      have : 1 ≤ 2 ^ d := Nat.one_le_two_pow
      rw [Nat.ModEq]
      conv_lhs => arg 1; rw [show 2 ^ d = (2 ^ d - 1) + 1 by omega]
      rw [Nat.add_mod_left]
    simpa using h1.pow q
  have hmod2 : 2 ^ n ≡ 2 ^ r [MOD 2 ^ d - 1] := by
    rw [hnq, pow_add]
    simpa using hmod1.mul_right (2 ^ r)
  have hmod3 : 2 ^ n ≡ 1 [MOD 2 ^ d - 1] := by
    have h1 : 1 ≤ 2 ^ n := Nat.one_le_two_pow
    exact (Nat.modEq_iff_dvd' h1).mpr hdvd |>.symm
  have hmodr : 2 ^ r ≡ 1 [MOD 2 ^ d - 1] := hmod2.symm.trans hmod3
  have hdvd_r : 2 ^ d - 1 ∣ 2 ^ r - 1 := (Nat.modEq_iff_dvd' Nat.one_le_two_pow).mp hmodr.symm
  have hlt_pow : 2 ^ r < 2 ^ d := Nat.pow_lt_pow_right (by norm_num) hrlt
  have h1r : 1 ≤ 2 ^ r := Nat.one_le_two_pow
  have h1d : 1 ≤ 2 ^ d := Nat.one_le_two_pow
  have hzero : 2 ^ r - 1 = 0 := Nat.eq_zero_of_dvd_of_lt hdvd_r (by omega)
  by_contra hrne
  have : 2 ≤ 2 ^ r := by
    calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ r := Nat.pow_le_pow_right (by norm_num) (by omega)
  omega

lemma rabin_irreducible {P : (ZMod 2)[X]} {n : ℕ} (hn : 1 ≤ n) (hdeg : P.natDegree = n)
    (hpow : P ∣ X ^ (2 ^ n) - X)
    (hcop : ∀ q : ℕ, q.Prime → q ∣ n →
      ∀ g : (ZMod 2)[X], g ∣ P → g ∣ X ^ (2 ^ (n / q)) - X → IsUnit g) :
    Irreducible P := by
  have hPne : P ≠ 0 := by
    intro h0; rw [h0, natDegree_zero] at hdeg; omega
  have hPnu : ¬ IsUnit P := by
    intro hu
    have := Polynomial.natDegree_eq_zero_of_isUnit hu
    omega
  by_contra hnot
  -- Extract a proper irreducible factor g ∣ P with 1 ≤ g.natDegree < n
  have hred : ∃ a b : (ZMod 2)[X], P = a * b ∧ ¬ IsUnit a ∧ ¬ IsUnit b := by
    rw [irreducible_iff] at hnot
    push Not at hnot
    obtain ⟨a, b, hab, hna, hnb⟩ := hnot hPnu
    exact ⟨a, b, hab, hna, hnb⟩
  obtain ⟨a, b, rfl, hna, hnb⟩ := hred
  have ha0 : a ≠ 0 := left_ne_zero_of_mul hPne
  have hb0 : b ≠ 0 := right_ne_zero_of_mul hPne
  have hda : 1 ≤ a.natDegree := by
    by_contra h0
    have ha_deg0 : a.natDegree = 0 := by omega
    rw [Polynomial.eq_C_of_natDegree_eq_zero ha_deg0] at ha0 hna
    have hc0 : a.coeff 0 ≠ 0 := by simpa using ha0
    exact hna (isUnit_C.mpr (isUnit_iff_ne_zero.mpr hc0))
  have hdb : 1 ≤ b.natDegree := by
    by_contra h0
    have hb_deg0 : b.natDegree = 0 := by omega
    rw [Polynomial.eq_C_of_natDegree_eq_zero hb_deg0] at hb0 hnb
    have hc0 : b.coeff 0 ≠ 0 := by simpa using hb0
    exact hnb (isUnit_C.mpr (isUnit_iff_ne_zero.mpr hc0))
  obtain ⟨g, hg_irred, hg_dvd_a⟩ := WfDvdMonoid.exists_irreducible_factor hna ha0
  have hg_dvd_P : g ∣ a * b := dvd_mul_of_dvd_left hg_dvd_a b
  have hg0 : g ≠ 0 := hg_irred.ne_zero
  set d := g.natDegree
  have hd_pos : 1 ≤ d := by
    by_contra h0
    have hd0 : g.natDegree = 0 := by omega
    rw [Polynomial.eq_C_of_natDegree_eq_zero hd0] at hg0 hg_irred
    have hc0 : g.coeff 0 ≠ 0 := by simpa using hg0
    exact hg_irred.not_isUnit (isUnit_C.mpr (isUnit_iff_ne_zero.mpr hc0))
  have hd_lt : d < n := by
    have hle : g.natDegree ≤ a.natDegree := Polynomial.natDegree_le_of_dvd hg_dvd_a ha0
    have hadd : (a * b).natDegree = a.natDegree + b.natDegree := natDegree_mul ha0 hb0
    omega
  -- Work in the finite field K = AdjoinRoot g of cardinality 2^d
  have : Fact (Irreducible g) := ⟨hg_irred⟩
  let K := AdjoinRoot g
  let α : K := AdjoinRoot.root g
  have hfinrank : Module.finrank (ZMod 2) K = d := by
    simpa [K, d] using (AdjoinRoot.powerBasis hg0).finrank
  have : Module.Finite (ZMod 2) K :=
    Module.Finite.of_basis (AdjoinRoot.powerBasis hg0).basis
  let : Fintype K := Module.fintypeOfFintype (AdjoinRoot.powerBasis hg0).basis
  have hcard : Fintype.card K = 2 ^ d := by
    have h1 := Module.card_eq_pow_finrank (K := ZMod 2) (V := K)
    rw [hfinrank, ZMod.card] at h1
    exact h1
  -- α^(2^n) = α because g ∣ a * b ∣ X^(2^n) - X
  have hα_pow : α ^ (2 ^ n) = α := by
    have hdvd_g : g ∣ X ^ (2 ^ n) - X := dvd_trans hg_dvd_P hpow
    have hev : Polynomial.aeval α (X ^ (2 ^ n) - X : (ZMod 2)[X]) = 0 := by
      rcases hdvd_g with ⟨w, hw⟩
      rw [hw, map_mul, AdjoinRoot.aeval_eq, AdjoinRoot.mk_self, zero_mul]
    simpa [sub_eq_zero] using hev
  -- Every element of K satisfies x^(2^n) = x
  have hall_pow : ∀ x : K, x ^ (2 ^ n) = x := by
    have : CharP K 2 := charP_of_injective_algebraMap (algebraMap (ZMod 2) K).injective 2
    intro x
    obtain ⟨f, rfl⟩ := AdjoinRoot.mk_surjective x
    rw [← AdjoinRoot.aeval_eq]
    induction f using Polynomial.induction_on' with
    | add p q hp hq =>
      rw [map_add, add_pow_char_pow, hp, hq]
    | monomial k r =>
      rw [aeval_monomial, mul_pow, ← pow_mul, mul_comm k (2 ^ n), pow_mul, hα_pow]
      congr 1
      have hr2 : r ^ 2 = r := by revert r; decide
      have hr : r ^ (2 ^ n) = r := by
        clear * - hr2
        induction n with
        | zero => simp
        | succ m ihm => rw [pow_succ, pow_mul, ihm, hr2]
      rw [← map_pow, hr]
  -- By cyclicity of Kˣ, 2^d - 1 ∣ 2^n - 1, hence d ∣ n
  obtain ⟨ζ, hζ⟩ := IsCyclic.exists_generator (α := Kˣ)
  have hord : orderOf ζ = 2 ^ d - 1 := by
    rw [orderOf_eq_card_of_forall_mem_zpowers hζ, Nat.card_eq_fintype_card, Fintype.card_units, hcard]
  have hζ_pow : ζ ^ (2 ^ n - 1) = 1 := by
    ext
    have h1 : (ζ : K) ^ (2 ^ n) = (ζ : K) := hall_pow (ζ : K)
    have h2 : (ζ : K) ^ (2 ^ n - 1) * (ζ : K) = 1 * (ζ : K) := by
      rw [← pow_succ, show 2 ^ n - 1 + 1 = 2 ^ n by have := @Nat.one_le_two_pow n; omega, h1, one_mul]
    exact mul_right_cancel₀ ζ.ne_zero (by simpa using h2)
  have hdvd_pow : 2 ^ d - 1 ∣ 2 ^ n - 1 := by
    rw [← hord]
    exact orderOf_dvd_of_pow_eq_one hζ_pow
  have hd_dvd_n : d ∣ n := dvd_of_two_pow_sub_one_dvd (by omega) hdvd_pow
  -- Pick a prime factor q of n / d; then q ∣ n and d ∣ n / q
  have hnd_gt1 : 1 < n / d := by
    have : d * (n / d) = n := Nat.mul_div_cancel' hd_dvd_n
    nlinarith
  set q := (n / d).minFac
  have hq_prime : q.Prime := Nat.minFac_prime (by omega)
  have hq_dvd_nd : q ∣ n / d := Nat.minFac_dvd (n / d)
  have hq_dvd_n : q ∣ n := dvd_trans hq_dvd_nd (Nat.div_dvd_of_dvd hd_dvd_n)
  have hd_dvd_nq : d ∣ n / q := by
    have h1 : d * (n / d) = n := Nat.mul_div_cancel' hd_dvd_n
    obtain ⟨m, hm⟩ := hq_dvd_nd
    refine ⟨m, ?_⟩
    have h2 : q * (n / q) = n := Nat.mul_div_cancel' hq_dvd_n
    have h3 : q * (d * m) = q * (n / q) := by
      calc q * (d * m) = d * (q * m) := by ring
        _ = d * (n / d) := by rw [← hm]
        _ = n := h1
        _ = q * (n / q) := h2.symm
    exact (Nat.eq_of_mul_eq_mul_left hq_prime.pos h3).symm
  -- In K of size 2^d, α^(2^d) = α, hence α^(2^(n/q)) = α
  have hα_d : α ^ (2 ^ d) = α := by
    rw [← hcard]
    exact FiniteField.pow_card α
  have hα_nq : α ^ (2 ^ (n / q)) = α := by
    obtain ⟨m, hm⟩ := hd_dvd_nq
    rw [hm]
    have hiter : ∀ t : ℕ, α ^ (2 ^ (d * t)) = α := by
      intro t
      induction t with
      | zero => simp
      | succ t iht =>
        rw [Nat.mul_succ, pow_add, pow_mul, iht, hα_d]
    exact hiter m
  have hg_dvd_nq : g ∣ X ^ (2 ^ (n / q)) - X := by
    have hev : Polynomial.aeval α (X ^ (2 ^ (n / q)) - X : (ZMod 2)[X]) = 0 := by
      simpa [sub_eq_zero] using hα_nq
    rw [AdjoinRoot.aeval_eq] at hev
    exact AdjoinRoot.mk_eq_zero.mp hev
  exact hg_irred.not_isUnit (hcop q hq_prime hq_dvd_n g hg_dvd_P hg_dvd_nq)

/-! ### Part 7: Soundness of `rabinCheck` -/

lemma rabinLoop_sound {n a b c : ℕ} (hc : 0 < c) (hcb : c < b) (hba : b < a)
    (h2a : 2 * a ≤ n) (hn : n ≤ 308) :
    ∀ ps step cur,
      cur < 2 ^ n →
      toPoly (pentaNat n a b c) ∣ toPoly cur - X ^ (2 ^ step) →
      rabinLoop n a b c (pentaNat n a b c) step cur ps = true →
      toPoly (pentaNat n a b c) ∣ X ^ (2 ^ n) - X ∧
      ∀ q ∈ ps, ∀ g : (ZMod 2)[X],
        g ∣ toPoly (pentaNat n a b c) → g ∣ X ^ (2 ^ (n / q)) - X → IsUnit g := by
  intro ps
  induction ps with
  | nil =>
    intro step cur hcur hdvd hloop
    unfold rabinLoop at hloop
    split_ifs at hloop with hle
    · have hfin : iterSq n a b c (n - step) cur = 2 := by simpa using hloop
      obtain ⟨_, hstep_dvd⟩ := iterSq_spec hc hcb hba h2a hn (n - step) cur hcur
      rw [hfin, toPoly_two] at hstep_dvd
      have hpow_dvd : toPoly (pentaNat n a b c) ∣
          (toPoly cur) ^ (2 ^ (n - step)) - (X ^ (2 ^ step)) ^ (2 ^ (n - step)) := by
        have hch : (toPoly cur - X ^ (2 ^ step)) ^ (2 ^ (n - step)) =
            (toPoly cur) ^ (2 ^ (n - step)) - (X ^ (2 ^ step)) ^ (2 ^ (n - step)) := by
          rw [sub_pow_char_pow]
        rw [← hch]
        exact dvd_pow hdvd (by positivity)
      have hcomb := dvd_add hstep_dvd hpow_dvd
      rw [sub_add_sub_cancel, ← pow_mul, ← pow_add, show step + (n - step) = n by omega] at hcomb
      refine ⟨?_, fun q hq => by simp at hq⟩
      simpa [neg_sub] using dvd_neg.mpr hcomb
  | cons q qs ih =>
    intro step cur hcur hdvd hloop
    unfold rabinLoop at hloop
    dsimp only at hloop
    split_ifs at hloop with hle hgcd
    set t := n / q
    set cur' := iterSq n a b c (t - step) cur
    obtain ⟨hcur', hstep_dvd⟩ := iterSq_spec hc hcb hba h2a hn (t - step) cur hcur
    have hpow_dvd : toPoly (pentaNat n a b c) ∣
        (toPoly cur) ^ (2 ^ (t - step)) - (X ^ (2 ^ step)) ^ (2 ^ (t - step)) := by
      have hch : (toPoly cur - X ^ (2 ^ step)) ^ (2 ^ (t - step)) =
          (toPoly cur) ^ (2 ^ (t - step)) - (X ^ (2 ^ step)) ^ (2 ^ (t - step)) := by
        rw [sub_pow_char_pow]
      rw [← hch]
      exact dvd_pow hdvd (by positivity)
    have hcur'_dvd : toPoly (pentaNat n a b c) ∣ toPoly cur' - X ^ (2 ^ t) := by
      have hcomb := dvd_add hstep_dvd hpow_dvd
      rw [sub_add_sub_cancel, ← pow_mul, ← pow_add, show step + (t - step) = t by omega] at hcomb
      exact hcomb
    obtain ⟨hfin, hrest⟩ := ih t cur' hcur' hcur'_dvd hloop
    refine ⟨hfin, fun q' hq' g hgP hgnq => ?_⟩
    rcases List.mem_cons.mp hq' with rfl | hmem
    · have hgcd_eq : polyGcdAux 320 (pentaNat n a b c) (cur' ^^^ 2) = 1 := by simpa using hgcd
      have hg_cur' : g ∣ toPoly (cur' ^^^ 2) := by
        rw [toPoly_xor, toPoly_two]
        have h1 : g ∣ toPoly cur' - X ^ (2 ^ t) := dvd_trans hgP hcur'_dvd
        have h2 : g ∣ toPoly cur' - X := by
          have := dvd_add h1 hgnq
          rwa [sub_add_sub_cancel] at this
        have hsub_add : toPoly cur' + X = toPoly cur' - X := by
          have h2x : (X : (ZMod 2)[X]) + X = 0 := by
            have : (2 : (ZMod 2)[X]) = 0 := by
              rw [show (2 : (ZMod 2)[X]) = C (2 : ZMod 2) from (map_ofNat C 2).symm,
                show (2 : ZMod 2) = 0 by decide, map_zero]
            calc X + X = 2 * X := by ring
              _ = 0 := by rw [this, zero_mul]
          rw [sub_eq_add_neg]
          congr 1
          exact eq_neg_of_add_eq_zero_left h2x
        rw [hsub_add]
        exact h2
      have hg1 := dvd_polyGcdAux 320 (pentaNat n a b c) (cur' ^^^ 2) hgP hg_cur'
      rw [hgcd_eq, toPoly_one] at hg1
      exact isUnit_of_dvd_one hg1
    · exact hrest q' hmem g hgP hgnq

theorem exists_of_rabinCheck {n a b c : ℕ} {ps : List ℕ} (h : rabinCheck n a b c ps = true) :
    ∃ p : (ZMod 2)[X], p.natDegree = n ∧ p.support.card = 5 ∧ Irreducible p := by
  unfold rabinCheck at h
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, List.all_eq_true] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨hc, hcb⟩, hba⟩, h2a⟩, hn⟩, hps⟩, hstrip⟩, hloop⟩ := h
  have han : a < n := by omega
  have hcur0 : (2 : ℕ) < 2 ^ n := by
    calc 2 = 2 ^ 1 := by norm_num
      _ < 2 ^ n := Nat.pow_lt_pow_right (by norm_num) (by omega)
  have hdvd0 : toPoly (pentaNat n a b c) ∣ toPoly 2 - X ^ (2 ^ 0) := by
    simp [toPoly_two]
  obtain ⟨hpow, hcop_list⟩ := rabinLoop_sound hc hcb hba h2a hn ps 0 2 hcur0 hdvd0 hloop
  refine ⟨toPoly (pentaNat n a b c), penta_natDegree hc hcb hba han,
    penta_support_card hc hcb hba han, ?_⟩
  apply rabin_irreducible (by omega) (penta_natDegree hc hcb hba han) hpow
  intro q hq hqn g hgP hgnq
  have hmem : q ∈ ps := mem_of_stripAll_eq_one hq ps n
    (fun r hr => prime_of_isPrimeCheck (hps r hr).1) hqn hstrip
  exact hcop_list q hmem g hgP hgnq


/-! ### Part 8: Verified pentanomial table for even `n ∈ [8, 308]` -/

def checkEntry (e : ℕ × ℕ × ℕ × ℕ × List ℕ) : Bool :=
  rabinCheck e.1 e.2.1 e.2.2.1 e.2.2.2.1 e.2.2.2.2

def c0 : List (ℕ × ℕ × ℕ × ℕ × List ℕ) := [
  (8, 4, 3, 1, [2]),
  (10, 3, 2, 1, [5, 2]),
  (12, 4, 2, 1, [3, 2]),
  (14, 5, 3, 1, [7, 2]),
  (16, 5, 3, 1, [2]),
  (18, 5, 2, 1, [3, 2]),
  (20, 3, 2, 1, [5, 2]),
  (22, 5, 2, 1, [11, 2]),
  (24, 4, 3, 1, [3, 2]),
  (26, 4, 3, 1, [13, 2])
]
theorem check_c0 : c0.all checkEntry = true := by decide +kernel

def c1 : List (ℕ × ℕ × ℕ × ℕ × List ℕ) := [
  (28, 3, 2, 1, [7, 2]),
  (30, 6, 4, 1, [5, 3, 2]),
  (32, 7, 3, 2, [2]),
  (34, 4, 3, 1, [17, 2]),
  (36, 5, 4, 2, [3, 2]),
  (38, 6, 5, 1, [19, 2]),
  (40, 5, 4, 3, [5, 2]),
  (42, 5, 2, 1, [7, 3, 2]),
  (44, 5, 4, 1, [11, 2]),
  (46, 5, 4, 3, [23, 2])
]
theorem check_c1 : c1.all checkEntry = true := by decide +kernel

def c2 : List (ℕ × ℕ × ℕ × ℕ × List ℕ) := [
  (48, 5, 3, 2, [3, 2]),
  (50, 4, 3, 2, [5, 2]),
  (52, 3, 2, 1, [13, 2]),
  (54, 8, 6, 3, [3, 2]),
  (56, 7, 4, 2, [7, 2]),
  (58, 6, 5, 1, [29, 2]),
  (60, 5, 4, 2, [5, 3, 2]),
  (62, 6, 5, 3, [31, 2]),
  (64, 4, 3, 1, [2]),
  (66, 4, 2, 1, [11, 3, 2])
]
theorem check_c2 : c2.all checkEntry = true := by decide +kernel

def c3 : List (ℕ × ℕ × ℕ × ℕ × List ℕ) := [
  (68, 7, 5, 1, [17, 2]),
  (70, 5, 3, 1, [7, 5, 2]),
  (72, 10, 9, 3, [3, 2]),
  (74, 6, 2, 1, [37, 2]),
  (76, 5, 4, 2, [19, 2]),
  (78, 6, 5, 3, [13, 3, 2]),
  (80, 9, 4, 2, [5, 2]),
  (82, 8, 3, 1, [41, 2]),
  (84, 5, 4, 1, [7, 3, 2]),
  (86, 6, 5, 2, [43, 2])
]
theorem check_c3 : c3.all checkEntry = true := by decide +kernel

def c4 : List (ℕ × ℕ × ℕ × ℕ × List ℕ) := [
  (88, 7, 6, 2, [11, 2]),
  (90, 5, 3, 2, [5, 3, 2]),
  (92, 6, 5, 2, [23, 2]),
  (94, 6, 5, 1, [47, 2]),
  (96, 10, 9, 6, [3, 2]),
  (98, 7, 4, 3, [7, 2]),
  (100, 6, 5, 2, [5, 2]),
  (102, 6, 5, 3, [17, 3, 2]),
  (104, 4, 3, 1, [13, 2]),
  (106, 6, 5, 1, [53, 2])
]
theorem check_c4 : c4.all checkEntry = true := by decide +kernel

def c5 : List (ℕ × ℕ × ℕ × ℕ × List ℕ) := [
  (108, 6, 4, 1, [3, 2]),
  (110, 6, 4, 1, [11, 5, 2]),
  (112, 5, 4, 3, [7, 2]),
  (114, 5, 3, 2, [19, 3, 2]),
  (116, 4, 2, 1, [29, 2]),
  (118, 6, 5, 2, [59, 2]),
  (120, 4, 3, 1, [5, 3, 2]),
  (122, 6, 2, 1, [61, 2])
]
theorem check_c5 : c5.all checkEntry = true := by decide +kernel

def c6 : List (ℕ × ℕ × ℕ × ℕ × List ℕ) := [
  (124, 7, 6, 5, [31, 2]),
  (126, 7, 4, 2, [7, 3, 2]),
  (128, 7, 2, 1, [2]),
  (130, 3, 2, 1, [13, 5, 2]),
  (132, 8, 5, 4, [11, 3, 2]),
  (134, 7, 5, 1, [67, 2]),
  (136, 5, 3, 2, [17, 2]),
  (138, 8, 7, 1, [23, 3, 2])
]
theorem check_c6 : c6.all checkEntry = true := by decide +kernel

def c7 : List (ℕ × ℕ × ℕ × ℕ × List ℕ) := [
  (140, 6, 4, 1, [7, 5, 2]),
  (142, 10, 3, 1, [71, 2]),
  (144, 7, 4, 2, [3, 2]),
  (146, 5, 3, 2, [73, 2]),
  (148, 7, 5, 3, [37, 2]),
  (150, 5, 4, 2, [5, 3, 2]),
  (152, 6, 3, 2, [19, 2]),
  (154, 7, 6, 5, [11, 7, 2])
]
theorem check_c7 : c7.all checkEntry = true := by decide +kernel

def c8 : List (ℕ × ℕ × ℕ × ℕ × List ℕ) := [
  (156, 6, 5, 3, [13, 3, 2]),
  (158, 8, 6, 5, [79, 2]),
  (160, 5, 3, 2, [5, 2]),
  (162, 8, 7, 4, [3, 2]),
  (164, 10, 8, 7, [41, 2]),
  (166, 6, 5, 1, [83, 2]),
  (168, 15, 3, 2, [7, 3, 2]),
  (170, 6, 3, 2, [17, 5, 2])
]
theorem check_c8 : c8.all checkEntry = true := by decide +kernel

def c9 : List (ℕ × ℕ × ℕ × ℕ × List ℕ) := [
  (172, 7, 6, 5, [43, 2]),
  (174, 9, 3, 2, [29, 3, 2]),
  (176, 11, 3, 2, [11, 2]),
  (178, 8, 7, 2, [89, 2]),
  (180, 6, 4, 3, [5, 3, 2]),
  (182, 8, 6, 1, [13, 7, 2]),
  (184, 9, 8, 7, [23, 2]),
  (186, 9, 8, 6, [31, 3, 2])
]
theorem check_c9 : c9.all checkEntry = true := by decide +kernel

def c10 : List (ℕ × ℕ × ℕ × ℕ × List ℕ) := [
  (188, 6, 5, 2, [47, 2]),
  (190, 8, 7, 6, [19, 5, 2]),
  (192, 7, 2, 1, [3, 2]),
  (194, 4, 3, 2, [97, 2]),
  (196, 3, 2, 1, [7, 2]),
  (198, 6, 5, 3, [11, 3, 2])
]
theorem check_c10 : c10.all checkEntry = true := by decide +kernel

def c11 : List (ℕ × ℕ × ℕ × ℕ × List ℕ) := [
  (200, 5, 3, 2, [5, 2]),
  (202, 7, 6, 4, [101, 2]),
  (204, 5, 4, 2, [17, 3, 2]),
  (206, 10, 9, 5, [103, 2]),
  (208, 9, 3, 1, [13, 2]),
  (210, 9, 4, 3, [7, 5, 3, 2])
]
theorem check_c11 : c11.all checkEntry = true := by decide +kernel

def c12 : List (ℕ × ℕ × ℕ × ℕ × List ℕ) := [
  (212, 7, 4, 3, [53, 2]),
  (214, 5, 3, 1, [107, 2]),
  (216, 7, 3, 1, [3, 2]),
  (218, 8, 7, 1, [109, 2]),
  (220, 11, 8, 6, [11, 5, 2]),
  (222, 5, 4, 2, [37, 3, 2])
]
theorem check_c12 : c12.all checkEntry = true := by decide +kernel

def c13 : List (ℕ × ℕ × ℕ × ℕ × List ℕ) := [
  (224, 9, 8, 3, [7, 2]),
  (226, 10, 7, 3, [113, 2]),
  (228, 8, 2, 1, [19, 3, 2]),
  (230, 8, 7, 6, [23, 5, 2]),
  (232, 9, 4, 2, [29, 2]),
  (234, 9, 7, 3, [13, 3, 2])
]
theorem check_c13 : c13.all checkEntry = true := by decide +kernel

def c14 : List (ℕ × ℕ × ℕ × ℕ × List ℕ) := [
  (236, 5, 4, 1, [59, 2]),
  (238, 5, 2, 1, [17, 7, 2]),
  (240, 8, 5, 3, [5, 3, 2]),
  (242, 11, 6, 1, [11, 2]),
  (244, 9, 4, 1, [61, 2]),
  (246, 11, 2, 1, [41, 3, 2])
]
theorem check_c14 : c14.all checkEntry = true := by decide +kernel

def c15 : List (ℕ × ℕ × ℕ × ℕ × List ℕ) := [
  (248, 15, 14, 10, [31, 2]),
  (250, 10, 5, 3, [5, 2]),
  (252, 10, 8, 1, [7, 3, 2]),
  (254, 7, 2, 1, [127, 2])
]
theorem check_c15 : c15.all checkEntry = true := by decide +kernel

def c16 : List (ℕ × ℕ × ℕ × ℕ × List ℕ) := [
  (256, 10, 5, 2, [2]),
  (258, 9, 6, 4, [43, 3, 2]),
  (260, 6, 5, 3, [13, 5, 2]),
  (262, 9, 8, 4, [131, 2])
]
theorem check_c16 : c16.all checkEntry = true := by decide +kernel

def c17 : List (ℕ × ℕ × ℕ × ℕ × List ℕ) := [
  (264, 9, 6, 2, [11, 3, 2]),
  (266, 6, 3, 2, [19, 7, 2]),
  (268, 10, 4, 1, [67, 2]),
  (270, 5, 4, 2, [5, 3, 2])
]
theorem check_c17 : c17.all checkEntry = true := by decide +kernel

def c18 : List (ℕ × ℕ × ℕ × ℕ × List ℕ) := [
  (272, 9, 3, 2, [17, 2]),
  (274, 9, 7, 2, [137, 2]),
  (276, 6, 3, 1, [23, 3, 2]),
  (278, 5, 4, 1, [139, 2])
]
theorem check_c18 : c18.all checkEntry = true := by decide +kernel

def c19 : List (ℕ × ℕ × ℕ × ℕ × List ℕ) := [
  (280, 9, 5, 2, [7, 5, 2]),
  (282, 6, 3, 2, [47, 3, 2]),
  (284, 8, 6, 5, [71, 2]),
  (286, 12, 8, 5, [13, 11, 2])
]
theorem check_c19 : c19.all checkEntry = true := by decide +kernel

def c20 : List (ℕ × ℕ × ℕ × ℕ × List ℕ) := [
  (288, 11, 10, 1, [3, 2]),
  (290, 5, 3, 2, [29, 5, 2]),
  (292, 7, 3, 1, [73, 2]),
  (294, 9, 3, 2, [7, 3, 2])
]
theorem check_c20 : c20.all checkEntry = true := by decide +kernel

def c21 : List (ℕ × ℕ × ℕ × ℕ × List ℕ) := [
  (296, 7, 3, 2, [37, 2]),
  (298, 11, 8, 4, [149, 2]),
  (300, 7, 6, 4, [5, 3, 2]),
  (302, 12, 9, 5, [151, 2])
]
theorem check_c21 : c21.all checkEntry = true := by decide +kernel

def c22 : List (ℕ × ℕ × ℕ × ℕ × List ℕ) := [
  (304, 11, 2, 1, [19, 2]),
  (306, 7, 3, 1, [17, 3, 2]),
  (308, 12, 10, 5, [11, 7, 2])
]
theorem check_c22 : c22.all checkEntry = true := by decide +kernel

def allChunks : List (List (ℕ × ℕ × ℕ × ℕ × List ℕ)) :=
  [c0, c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, c12, c13, c14, c15, c16, c17, c18, c19, c20, c21, c22]

def allEntries : List (ℕ × ℕ × ℕ × ℕ × List ℕ) := allChunks.flatten

theorem allEntries_check : ∀ e ∈ allEntries, checkEntry e = true := by
  intro e he
  rw [allEntries, List.mem_flatten] at he
  obtain ⟨c, hc, hec⟩ := he
  simp only [allChunks, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact List.all_eq_true.mp check_c0 e hec
  · exact List.all_eq_true.mp check_c1 e hec
  · exact List.all_eq_true.mp check_c2 e hec
  · exact List.all_eq_true.mp check_c3 e hec
  · exact List.all_eq_true.mp check_c4 e hec
  · exact List.all_eq_true.mp check_c5 e hec
  · exact List.all_eq_true.mp check_c6 e hec
  · exact List.all_eq_true.mp check_c7 e hec
  · exact List.all_eq_true.mp check_c8 e hec
  · exact List.all_eq_true.mp check_c9 e hec
  · exact List.all_eq_true.mp check_c10 e hec
  · exact List.all_eq_true.mp check_c11 e hec
  · exact List.all_eq_true.mp check_c12 e hec
  · exact List.all_eq_true.mp check_c13 e hec
  · exact List.all_eq_true.mp check_c14 e hec
  · exact List.all_eq_true.mp check_c15 e hec
  · exact List.all_eq_true.mp check_c16 e hec
  · exact List.all_eq_true.mp check_c17 e hec
  · exact List.all_eq_true.mp check_c18 e hec
  · exact List.all_eq_true.mp check_c19 e hec
  · exact List.all_eq_true.mp check_c20 e hec
  · exact List.all_eq_true.mp check_c21 e hec
  · exact List.all_eq_true.mp check_c22 e hec

theorem allEntries_len : allEntries.length = 151 := by decide +kernel

theorem allEntries_deg :
    (List.range 151).all (fun k => (allEntries.getD k (0, 0, 0, 0, [])).1 == 8 + 2 * k) = true := by
  decide +kernel

theorem h1_proof : OMA.R_oeis_a344142_R1_H1_R1.H1 := by
  intro n hlo hhi heven
  obtain ⟨m, rfl⟩ := heven
  set k := m - 4
  have hk : k < 151 := by omega
  have hk_mem : k ∈ List.range 151 := List.mem_range.mpr hk
  have hdeg_k : (allEntries.getD k (0, 0, 0, 0, [])).1 = 8 + 2 * k := by
    have h := List.all_eq_true.mp allEntries_deg k hk_mem
    simpa using h
  have hlen : k < allEntries.length := by rw [allEntries_len]; exact hk
  have hmem : allEntries.getD k (0, 0, 0, 0, []) ∈ allEntries := by
    rw [List.getD_eq_getElem _ _ hlen]
    exact List.getElem_mem hlen
  have hchk : checkEntry (allEntries.getD k (0, 0, 0, 0, [])) = true :=
    allEntries_check _ hmem
  have hdeg_eq : (allEntries.getD k (0, 0, 0, 0, [])).1 = m + m := by omega
  rw [← hdeg_eq]
  exact exists_of_rabinCheck hchk

end OMA.P_oeis_a344142_R1_H1_R1_H1

theorem OMA.solution : OMA.R_oeis_a344142_R1_H1_R1.H1 :=
  OMA.P_oeis_a344142_R1_H1_R1_H1.h1_proof

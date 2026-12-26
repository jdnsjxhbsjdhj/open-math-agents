import OMAReductions.R_Firoozbakht_firoozbakht_conjecture_consequence_R2_H1_R2_H2_R1
import Mathlib

-- Proof of Firoozbakht.firoozbakht_conjecture_consequence.R2.H1.R2.H2.R1.H2
-- Credit: @bigdegenenergy

namespace OMA.P_Firoozbakht_firoozbakht_conjecture_consequence_R2_H1_R2_H2_R1_H2

open Real

abbrev Bit (word i : ℕ) := word.testBit i = true

private lemma or_bit {a b i : ℕ} : Bit (a ||| b) i ↔ Bit a i ∨ Bit b i := by
  simp [Bit]

private lemma shift_bit {a s i : ℕ} : Bit (a <<< s) i ↔ s ≤ i ∧ Bit a (i - s) := by
  simp [Bit]

def rep2 (p : ℕ) : ℕ → ℕ
  | 0 => 1
  | d + 1 =>
    let x := rep2 p d
    x ||| (x <<< (p <<< d))

private lemma rep2_bit (p d i : ℕ) :
    Bit (rep2 p d) i ↔ ∃ j < 2 ^ d, i = p * j := by
  induction d generalizing i with
  | zero =>
    simp only [rep2, Bit, Nat.testBit_one_eq_true_iff_self_eq_zero, Nat.pow_zero]
    constructor
    · intro h; exact ⟨0, by omega, by omega⟩
    · rintro ⟨j, hj, rfl⟩
      have hj0 : j = 0 := by omega
      rw [hj0, Nat.mul_zero]
  | succ d ih =>
    rw [rep2, or_bit, shift_bit, ih, ih, Nat.shiftLeft_eq]
    constructor
    · rintro (⟨j, hj, rfl⟩ | ⟨hle, j, hj, hq⟩)
      · exact ⟨j, by rw [Nat.pow_succ]; omega, rfl⟩
      · refine ⟨2 ^ d + j, by rw [Nat.pow_succ]; omega, ?_⟩
        rw [Nat.mul_add]; omega
    · rintro ⟨j, hj, rfl⟩
      by_cases h : j < 2 ^ d
      · exact Or.inl ⟨j, h, rfl⟩
      · right
        have hge : 2 ^ d ≤ j := by omega
        refine ⟨Nat.mul_le_mul_left p hge, j - 2 ^ d, by rw [Nat.pow_succ] at hj; omega, ?_⟩
        rw [Nat.mul_sub]

def markOne (d width p start mask : ℕ) : ℕ :=
  let i0 := p * p / 2
  let s := if start ≤ i0 then i0 - start else (p - (start - i0) % p) % p
  if s < width then mask ||| (rep2 p d <<< s) else mask

private lemma markOne_preserves {d width p start mask i : ℕ} (h : Bit mask i) :
    Bit (markOne d width p start mask) i := by
  unfold markOne
  dsimp only
  split_ifs <;> first | exact or_bit.mpr (Or.inl h) | exact h

private lemma markOne_hits {d width p start mask i j : ℕ} (hp : 0 < p)
    (hw : width ≤ p * 2 ^ d) (hi : i < width) (hj : start + i = p * p / 2 + p * j) :
    Bit (markOne d width p start mask) i := by
  let i0 := p * p / 2
  let s := if start ≤ i0 then i0 - start else (p - (start - i0) % p) % p
  have hrep : ∃ k : ℕ, i = s + p * k := by
    by_cases hle : start ≤ i0
    · refine ⟨j, ?_⟩
      dsimp [s, i0] at *
      rw [if_pos hle]
      omega
    · have hs_eq : s = (p - (start - i0) % p) % p := by dsimp [s]; rw [if_neg hle]
      set r := (start - i0) % p
      set q := (start - i0) / p
      have hdm : p * q + r = start - i0 := Nat.div_add_mod (start - i0) p
      have hrlt : r < p := Nat.mod_lt _ hp
      have hsum : p * q + r + i = p * j := by omega
      by_cases hr0 : r = 0
      · have hs0 : s = 0 := by rw [hs_eq, hr0, Nat.sub_zero, Nat.mod_self]
        have hqj : q ≤ j := Nat.le_of_mul_le_mul_left (by omega : p * q ≤ p * j) hp
        refine ⟨j - q, ?_⟩
        rw [hs0, zero_add, Nat.mul_sub]; omega
      · have hsr : s = p - r := by rw [hs_eq]; exact Nat.mod_eq_of_lt (by omega)
        have hqlt : q < j := Nat.lt_of_mul_lt_mul_left (by omega : p * q < p * j)
        refine ⟨j - q - 1, ?_⟩
        rw [hsr]
        have hmul : p * (j - q - 1) + p * q + p = p * j := by
          calc p * (j - q - 1) + p * q + p = p * (j - q - 1 + q + 1) := by ring
            _ = p * j := by congr 1; omega
        omega
  rcases hrep with ⟨k, hik⟩
  have hs : s < width := by omega
  have hk_lt : k < 2 ^ d := by
    have hpk : p * k < p * 2 ^ d := by omega
    exact Nat.lt_of_mul_lt_mul_left hpk
  unfold markOne
  dsimp only
  change Bit (if s < width then mask ||| (rep2 p d <<< s) else mask) i
  rw [if_pos hs, or_bit]
  right
  rw [shift_bit]
  exact ⟨by omega, (rep2_bit p d (i - s)).mpr ⟨k, hk_lt, by omega⟩⟩

def markBucket (d width : ℕ) (ps : List ℕ) (start mask : ℕ) : ℕ :=
  ps.foldl (fun m p => markOne d width p start m) mask

private lemma markBucket_preserves (d width : ℕ) (ps : List ℕ) (start mask i : ℕ)
    (h : Bit mask i) : Bit (markBucket d width ps start mask) i := by
  induction ps generalizing mask with
  | nil => exact h
  | cons q qs ih => exact ih _ (markOne_preserves h)

private lemma markBucket_hits (d width : ℕ) (ps : List ℕ) (start mask i j p : ℕ)
    (hmem : p ∈ ps) (hp : 0 < p) (hw : width ≤ p * 2 ^ d) (hi : i < width)
    (hj : start + i = p * p / 2 + p * j) : Bit (markBucket d width ps start mask) i := by
  induction ps generalizing mask with
  | nil => simp at hmem
  | cons q qs ih =>
    rcases List.mem_cons.mp hmem with rfl | htail
    · exact markBucket_preserves d width qs start _ i (markOne_hits hp hw hi hj)
    · exact ih _ htail

def sieveBuckets (width : ℕ) (bks : List (ℕ × List ℕ)) (start : ℕ) : ℕ :=
  bks.foldl (fun mask bk => markBucket bk.1 width bk.2 start mask) (if start = 0 then 1 else 0)

private lemma sieveBuckets_foldl_preserves (width start i : ℕ) (bks : List (ℕ × List ℕ)) (mask : ℕ)
    (h : Bit mask i) :
    Bit (bks.foldl (fun m bk => markBucket bk.1 width bk.2 start m) mask) i := by
  induction bks generalizing mask with
  | nil => exact h
  | cons bk rest ih => exact ih _ (markBucket_preserves bk.1 width bk.2 start mask i h)

private lemma sieveBuckets_unit (width : ℕ) (bks : List (ℕ × List ℕ)) :
    Bit (sieveBuckets width bks 0) 0 := by
  apply sieveBuckets_foldl_preserves
  simp [Bit]

private lemma sieveBuckets_hits (width start i j p : ℕ) (bks : List (ℕ × List ℕ))
    (hmem : ∃ bk ∈ bks, p ∈ bk.2 ∧ width ≤ p * 2 ^ bk.1)
    (hp : 0 < p) (hi : i < width) (hj : start + i = p * p / 2 + p * j) :
    Bit (sieveBuckets width bks start) i := by
  unfold sieveBuckets
  generalize (if start = 0 then 1 else 0) = mask
  induction bks generalizing mask with
  | nil => rcases hmem with ⟨_, h, _⟩; simp at h
  | cons bk rest ih =>
    rcases hmem with ⟨bk', hbk', hp', hw'⟩
    rcases List.mem_cons.mp hbk' with rfl | hrest
    · exact sieveBuckets_foldl_preserves width start i rest _ (markBucket_hits bk'.1 width bk'.2 start mask i j p hp' hp hw' hi hj)
    · exact ih ⟨bk', hrest, hp', hw'⟩ _

private lemma unmarked_primeSeg {bks : List (ℕ × List ℕ)} {bound width start i : ℕ}
    (complete : ∀ p ≤ bound, p.Prime → p % 2 = 1 → ∃ bk ∈ bks, p ∈ bk.2 ∧ width ≤ p * 2 ^ bk.1)
    (hi : i < width) (hxbound : 2 * (start + i) + 1 < (bound + 1) ^ 2)
    (hx : (sieveBuckets width bks start).testBit i = false) :
    (2 * (start + i) + 1).Prime := by
  let x := 2 * (start + i) + 1
  have hpos : 0 < x := by dsimp [x]; omega
  have hn : x ≠ 1 := by
    intro eq
    have hst : start = 0 := by dsimp [x] at eq; omega
    have hi0 : i = 0 := by dsimp [x] at eq; omega
    subst hst hi0
    have hu : (sieveBuckets width bks 0).testBit 0 = true := sieveBuckets_unit width bks
    rw [hx] at hu
    contradiction
  by_contra notPrime
  let p := x.minFac
  have hprime : p.Prime := Nat.minFac_prime hn
  have hsq : p ^ 2 ≤ x := Nat.minFac_sq_le_self hpos notPrime
  have hsmall : p ≤ bound := by
    by_contra! h
    have hs : (bound + 1) ^ 2 ≤ p ^ 2 := Nat.pow_le_pow_left (by omega) 2
    change x < (bound + 1) ^ 2 at hxbound
    omega
  obtain ⟨q, eq⟩ := Nat.minFac_dvd x
  change x = p * q at eq
  have hodd : x % 2 = 1 := by dsimp [x]; omega
  have hop : p % 2 = 1 := by
    by_contra h
    have h2 : 2 ∣ p := by omega
    have : 2 ∣ x := dvd_trans h2 ⟨q, eq⟩
    omega
  have hoq : q % 2 = 1 := by
    by_contra h
    have h2 : 2 ∣ q := by omega
    have : 2 ∣ x := dvd_trans h2 ⟨p, by rw [eq, Nat.mul_comm]⟩
    omega
  have hp : 0 < p := hprime.pos
  have hord : p ≤ q := by
    rw [eq, pow_two] at hsq
    exact Nat.le_of_mul_le_mul_left hsq hp
  let j := (q - p) / 2
  have hqp : q = p + 2 * j := by dsimp [j]; omega
  have hmul : p * q = p * p + 2 * (p * j) := by rw [hqp]; ring
  have hsqodd : (p * p) % 2 = 1 := by rw [Nat.mul_mod, hop]
  have hline : start + i = p * p / 2 + p * j := by dsimp [x] at eq; omega
  have hh : (sieveBuckets width bks start).testBit i = true :=
    sieveBuckets_hits width start i j p bks (complete p hsmall hprime hop) hp hi hline
  rw [hx] at hh
  contradiction

/- ## SWAR Parallel Popcount -/

def population (width word : ℕ) : ℕ :=
  ∑ i ∈ Finset.range width, (word.testBit i).toNat

private lemma pop_divide (left right word : ℕ) :
    population (left + right) word = population left word + population right (word >>> left) := by
  unfold population
  rw [Finset.sum_range_add]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  rw [Nat.testBit_shiftRight]

private lemma pop_card_eq (width word : ℕ) :
    population width word = ((Finset.range width).filter (fun i => word.testBit i)).card := by
  classical
  calc
    population width word = ∑ i ∈ Finset.range width, (if word.testBit i then (1 : ℕ) else 0) := by
      unfold population
      apply Finset.sum_congr rfl
      intro i _
      cases word.testBit i <;> decide
    _ = _ := by simp

private lemma pop_le_width (width word : ℕ) : population width word ≤ width := by
  rw [pop_card_eq]
  exact (Finset.card_filter_le _ _).trans (by simp)

def lane (w x j : ℕ) : ℕ := (x >>> (j * w)) % (1 <<< w)

def makeMask (w : ℕ) : ℕ → ℕ
  | 0 => (1 <<< w) - 1
  | k + 1 =>
    let m := makeMask w k
    m ||| (m <<< (w <<< (k + 1)))

private lemma or_lt_two_pow {a b n : ℕ} (ha : a < 2 ^ n) (hb : b < 2 ^ n) : a ||| b < 2 ^ n := by
  have heq : (a ||| b) % 2 ^ n = a ||| b := by
    apply Nat.eq_of_testBit_eq; intro i
    rw [Nat.testBit_mod_two_pow, Nat.testBit_lor]
    by_cases hi : i < n
    · simp [hi]
    · have ha' : a.testBit i = false := Nat.testBit_lt_two_pow (lt_of_lt_of_le ha (Nat.pow_le_pow_right (by decide) (by omega)))
      have hb' : b.testBit i = false := Nat.testBit_lt_two_pow (lt_of_lt_of_le hb (Nat.pow_le_pow_right (by decide) (by omega)))
      simp [hi, ha', hb']
  rw [← heq]
  exact Nat.mod_lt _ (Nat.two_pow_pos n)

private lemma makeMask_lt (w k : ℕ) : makeMask w k < 2 ^ (w * 2 ^ (k + 1)) := by
  induction k with
  | zero =>
    simp only [makeMask, Nat.shiftLeft_eq, Nat.one_mul]
    have hpow : 2 ^ (0 + 1) = 2 := by decide
    rw [hpow]
    have hpos : 0 < 2 ^ w := Nat.two_pow_pos w
    have hle : 2 ^ w ≤ 2 ^ (w * 2) := Nat.pow_le_pow_right (by decide) (by omega)
    omega
  | succ k ih =>
    rw [makeMask, Nat.shiftLeft_eq, Nat.shiftLeft_eq]
    set S := w * 2 ^ (k + 1)
    have hexp : w * 2 ^ (k + 1 + 1) = S + S := by simp only [S, Nat.pow_succ]; ring
    have hlo : makeMask w k < 2 ^ (S + S) :=
      lt_of_lt_of_le ih (Nat.pow_le_pow_right (by decide) (by omega))
    have hhi : makeMask w k * 2 ^ S < 2 ^ (S + S) := by
      rw [Nat.pow_add]
      exact Nat.mul_lt_mul_of_pos_right ih (Nat.two_pow_pos S)
    rw [hexp]
    exact or_lt_two_pow hlo hhi

private lemma makeMask_testBit (w : ℕ) (hw : 0 < w) :
    ∀ (k i : ℕ), i < w * 2 ^ (k + 1) →
      (makeMask w k).testBit i = decide ((i / w) % 2 = 0) := by
  intro k
  induction k with
  | zero =>
    intro i hi
    simp only [makeMask, Nat.shiftLeft_eq, Nat.one_mul, Nat.testBit_two_pow_sub_one]
    have hlt : i < 2 * w := by simpa [Nat.pow_one, Nat.mul_comm] using hi
    by_cases h : i < w
    · have hd : i / w = 0 := Nat.div_eq_of_lt h
      simp [h, hd]
    · have hd : i / w = 1 := by
        have h1 : 1 ≤ i / w := (Nat.le_div_iff_mul_le hw).mpr (by omega)
        have h2 : i / w < 2 := Nat.div_lt_of_lt_mul (by omega)
        omega
      simp [h, hd]
  | succ k ih =>
    intro i hi
    rw [makeMask, Nat.testBit_lor, Nat.testBit_shiftLeft, Nat.shiftLeft_eq]
    set S := w * 2 ^ (k + 1)
    have hS : w * 2 ^ (k + 1 + 1) = S + S := by simp only [S, Nat.pow_succ]; ring
    by_cases hlt : i < S
    · have hge : ¬ (S ≤ i) := by omega
      simp [hge, ih i hlt]
    · have hge : S ≤ i := by omega
      have hm_false : (makeMask w k).testBit i = false :=
        Nat.testBit_lt_two_pow (lt_of_lt_of_le (makeMask_lt w k) (Nat.pow_le_pow_right (by decide) hge))
      have hi' : i - S < S := by omega
      rw [hm_false, Bool.false_or, decide_eq_true hge, Bool.true_and, ih (i - S) hi']
      have hdiv : i / w = (i - S) / w + 2 ^ (k + 1) := by
        have hrew : i = (i - S) + w * 2 ^ (k + 1) := by omega
        conv_lhs => rw [hrew]
        rw [Nat.add_mul_div_left _ _ hw]
      rw [hdiv, Nat.add_mod]
      have heven : 2 ^ (k + 1) % 2 = 0 := by rw [Nat.pow_succ]; omega
      rw [heven, Nat.add_zero, Nat.mod_mod]

private lemma base_add_digit {B : ℕ} (hB : 0 < B) :
    ∀ (j a b : ℕ), (∀ r ≤ j, (a / B ^ r) % B + (b / B ^ r) % B < B) →
      ((a + b) / B ^ j) % B = (a / B ^ j) % B + (b / B ^ j) % B ∧
      (a + b) / B ^ (j + 1) = a / B ^ (j + 1) + b / B ^ (j + 1) := by
  intro j
  induction j with
  | zero =>
    intro a b hcond
    have h0 := hcond 0 le_rfl
    simp only [Nat.pow_zero, Nat.div_one, Nat.zero_add, Nat.pow_one] at h0 ⊢
    have ha := Nat.div_add_mod a B
    have hb := Nat.div_add_mod b B
    have hq : (a + b) / B = a / B + b / B := by
      have heq : a + b = (a % B + b % B) + B * (a / B + b / B) := by linarith
      rw [heq, Nat.add_mul_div_left _ _ hB, Nat.div_eq_of_lt h0, zero_add]
    have hr : (a + b) % B = a % B + b % B := by
      have hab := Nat.div_add_mod (a + b) B
      rw [hq] at hab
      linarith
    exact ⟨hr, hq⟩
  | succ j ih =>
    intro a b hcond
    have hprev := ih a b (fun r hr => hcond r (by omega))
    have hstep := hcond (j + 1) le_rfl
    set a' := a / B ^ (j + 1)
    set b' := b / B ^ (j + 1)
    have hsum : (a + b) / B ^ (j + 1) = a' + b' := hprev.2
    have hq : (a' + b') / B = a' / B + b' / B := by
      have ha' := Nat.div_add_mod a' B
      have hb' := Nat.div_add_mod b' B
      have heq : a' + b' = (a' % B + b' % B) + B * (a' / B + b' / B) := by linarith
      rw [heq, Nat.add_mul_div_left _ _ hB, Nat.div_eq_of_lt hstep, zero_add]
    have hmod : (a' + b') % B = a' % B + b' % B := by
      have ha' := Nat.div_add_mod a' B
      have hb' := Nat.div_add_mod b' B
      have hab' := Nat.div_add_mod (a' + b') B
      rw [hq] at hab'
      linarith
    refine ⟨by rw [hsum]; exact hmod, ?_⟩
    rw [Nat.pow_succ, ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul]
    rw [hsum]
    exact hq

def swarStep (w k : ℕ) (x : ℕ) : ℕ :=
  let m := makeMask w k
  (x &&& m) + ((x >>> w) &&& m)

private lemma lane_eq_div_mod (w x j : ℕ) : lane w x j = (x / 2 ^ (j * w)) % 2 ^ w := by
  simp [lane, Nat.shiftRight_eq_div_pow, Nat.shiftLeft_eq]

private lemma lane_and_makeMask_even {w k x j : ℕ} (hw : 0 < w) (hj : j < 2 ^ k) :
    lane (2 * w) (x &&& makeMask w k) j = lane w x (2 * j) := by
  apply Nat.eq_of_testBit_eq
  intro b
  simp only [lane, Nat.shiftLeft_eq, Nat.one_mul, Nat.testBit_mod_two_pow, Nat.testBit_shiftRight,
    Nat.testBit_and]
  by_cases hb1 : b < w
  · have hb2 : b < 2 * w := by omega
    have hidx : j * (2 * w) + b < w * 2 ^ (k + 1) := by
      have h2 : j * 2 + 1 < 2 ^ (k + 1) := by rw [Nat.pow_succ]; omega
      nlinarith
    have hdiv : (j * (2 * w) + b) / w = 2 * j := by
      have hrew : j * (2 * w) + b = b + w * (2 * j) := by ring
      rw [hrew, Nat.add_mul_div_left _ _ hw, Nat.div_eq_of_lt hb1, zero_add]
    rw [makeMask_testBit w hw k _ hidx, hdiv]
    have heq : j * (2 * w) + b = 2 * j * w + b := by ring
    simp [hb1, hb2, heq]
  · by_cases hb2 : b < 2 * w
    · have hidx : j * (2 * w) + b < w * 2 ^ (k + 1) := by
        have h2 : j * 2 + 2 ≤ 2 ^ (k + 1) := by rw [Nat.pow_succ]; omega
        nlinarith
      have hdiv : (j * (2 * w) + b) / w = 2 * j + 1 := by
        have hrew : j * (2 * w) + b = (b - w) + w * (2 * j + 1) := by
          have : w ≤ b := by omega
          have : b = (b - w) + w := by omega
          linarith
        rw [hrew, Nat.add_mul_div_left _ _ hw, Nat.div_eq_of_lt (by omega : b - w < w), zero_add]
      rw [makeMask_testBit w hw k _ hidx, hdiv]
      simp [hb1, hb2]
    · simp [hb1, hb2]

private lemma two_mul_lt_two_pow_two_mul {w : ℕ} (hw : 1 ≤ w) : 2 * w < 2 ^ (2 * w) := by
  induction w with
  | zero => omega
  | succ n ih =>
    by_cases hn : n = 0
    · subst hn; decide
    · have hih := ih (by omega)
      rw [show 2 * (n + 1) = 2 * n + 2 by ring, Nat.pow_add]
      omega

private lemma swarStep_lane {w k x j : ℕ} (hw : 1 ≤ w) (hj : j < 2 ^ k)
    (hinv : ∀ r < 2 ^ (k + 1), lane w x r ≤ w) :
    lane (2 * w) (swarStep w k x) j = lane w x (2 * j) + lane w x (2 * j + 1) := by
  unfold swarStep
  set m := makeMask w k
  set a := x &&& m
  set b := (x >>> w) &&& m
  have hw0 : 0 < w := by omega
  have hB : 0 < 2 ^ (2 * w) := Nat.two_pow_pos (2 * w)
  have hpow : ∀ r : ℕ, (2 ^ (2 * w)) ^ r = 2 ^ (r * (2 * w)) := by
    intro r; rw [← Nat.pow_mul, Nat.mul_comm]
  have hcond : ∀ r ≤ j, (a / (2 ^ (2 * w)) ^ r) % 2 ^ (2 * w) + (b / (2 ^ (2 * w)) ^ r) % 2 ^ (2 * w) < 2 ^ (2 * w) := by
    intro r hr
    rw [hpow r, ← lane_eq_div_mod, ← lane_eq_div_mod]
    have hrlt : r < 2 ^ k := lt_of_le_of_lt hr hj
    have ha : lane (2 * w) a r = lane w x (2 * r) := lane_and_makeMask_even hw0 hrlt
    have hb : lane (2 * w) b r = lane w x (2 * r + 1) := by
      rw [lane_and_makeMask_even hw0 hrlt]
      simp only [lane, ← Nat.shiftRight_add]
      congr 2; ring
    rw [ha, hb]
    have h1 : lane w x (2 * r) ≤ w := hinv (2 * r) (by rw [Nat.pow_succ]; omega)
    have h2 : lane w x (2 * r + 1) ≤ w := hinv (2 * r + 1) (by rw [Nat.pow_succ]; omega)
    have hlt := two_mul_lt_two_pow_two_mul hw
    omega
  have hres := (base_add_digit hB j a b hcond).1
  rw [lane_eq_div_mod, ← hpow j, hres, hpow j, ← lane_eq_div_mod, ← lane_eq_div_mod]
  rw [lane_and_makeMask_even hw0 hj, lane_and_makeMask_even hw0 hj]
  congr 1
  simp only [lane, ← Nat.shiftRight_add]
  congr 2; ring

def swarIter : ℕ → ℕ → ℕ → ℕ → ℕ
  | 0, _, _, x => x
  | s + 1, w, k, x => swarIter s (2 * w) (k - 1) (swarStep w k x)

private lemma swarIter_exact (orig : ℕ) :
    ∀ (s w k x : ℕ), 1 ≤ w → s ≤ k + 1 →
      (∀ r < 2 ^ (k + 1), lane w x r = population w (orig >>> (r * w))) →
      ∀ j < 2 ^ (k + 1 - s),
        lane (w * 2 ^ s) (swarIter s w k x) j = population (w * 2 ^ s) (orig >>> (j * (w * 2 ^ s))) := by
  intro s
  induction s with
  | zero =>
    intro w k x _ _ hbase j hj
    simpa [swarIter] using hbase j hj
  | succ s ih =>
    intro w k x hw hsk hbase j hj
    unfold swarIter
    have hinv : ∀ r < 2 ^ (k + 1), lane w x r ≤ w := fun r hr => by
      rw [hbase r hr]; exact pop_le_width w _
    have hstep : ∀ r < 2 ^ k,
        lane (2 * w) (swarStep w k x) r = population (2 * w) (orig >>> (r * (2 * w))) := by
      intro r hr
      rw [swarStep_lane hw hr hinv, hbase (2 * r) (by rw [Nat.pow_succ]; omega),
        hbase (2 * r + 1) (by rw [Nat.pow_succ]; omega)]
      rw [show 2 * w = w + w by ring, pop_divide w w, ← Nat.shiftRight_add]
      congr 2
      · ring
      · congr 1; ring
    by_cases hk0 : k = 0
    · subst hk0
      have hs0 : s = 0 := by omega
      subst hs0
      have hj0 : j = 0 := by omega
      subst hj0
      simpa [swarIter, Nat.mul_comm] using hstep 0 (by decide)
    · have hkm : k - 1 + 1 = k := by omega
      have hih := ih (2 * w) (k - 1) (swarStep w k x) (by omega) (by omega) (by
        intro r hr; rw [hkm] at hr; exact hstep r hr) j (by
          have : k - 1 + 1 - s = k + 1 - (s + 1) := by omega
          rw [this]; exact hj)
      have hmul : 2 * w * 2 ^ s = w * 2 ^ (s + 1) := by rw [Nat.pow_succ]; ring
      simpa only [hmul] using hih

def swarPop11 (x : ℕ) : ℕ := swarIter 11 1 19 x

private lemma lane1_eq_pop1 (x r : ℕ) : lane 1 x r = population 1 (x >>> (r * 1)) := by
  unfold lane population
  simp only [Finset.range_one, Finset.sum_singleton, Nat.mul_one, Nat.shiftLeft_eq,
    Nat.one_mul, Nat.pow_one, Nat.testBit_shiftRight, Nat.add_zero]
  rw [Nat.testBit_eq_decide_div_mod_eq, ← Nat.shiftRight_eq_div_pow]
  have hmod : (x >>> r) % 2 < 2 := Nat.mod_lt _ (by decide)
  interval_cases ((x >>> r) % 2) <;> decide

private lemma swarPop11_lane (x : ℕ) {j : ℕ} (hj : j < 512) :
    lane 2048 (swarPop11 x) j = population 2048 (x >>> (j * 2048)) := by
  have h := swarIter_exact x 11 1 19 x (by decide) (by decide) (fun r _ => lane1_eq_pop1 x r) j (by
    change j < 2 ^ 9; omega)
  simpa [swarPop11] using h

private lemma card_false_2048 (word : ℕ) :
    ((Finset.range 2048).filter (fun i => word.testBit i = false)).card =
      2048 - population 2048 word := by
  have h1 : population 2048 word = ((Finset.range 2048).filter (fun i => word.testBit i = true)).card :=
    pop_card_eq 2048 word
  have hdisj : Disjoint ((Finset.range 2048).filter (fun i => word.testBit i = false))
      ((Finset.range 2048).filter (fun i => word.testBit i = true)) := by
    rw [Finset.disjoint_left]
    intro i hi1 hi2
    simp only [Finset.mem_filter] at hi1 hi2
    rw [hi1.2] at hi2
    exact Bool.false_ne_true hi2.2
  have hunion : ((Finset.range 2048).filter (fun i => word.testBit i = false)) ∪
      ((Finset.range 2048).filter (fun i => word.testBit i = true)) = Finset.range 2048 := by
    ext i
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_range]
    cases word.testBit i <;> simp
  have hsum := Finset.card_union_of_disjoint hdisj
  rw [hunion, Finset.card_range, ← h1] at hsum
  omega

/- ## Certified Log Bounds & Target Monotonicity -/

def logLower (n : ℕ) : ℕ :=
  let e := n.log2
  let p2 := 1 <<< e
  let q := (1000000 * (n - p2)) / (n + p2)
  e * 693147180 + 2000 * q + (2 * q * q * q) / 3000000000

def logUpper (n : ℕ) : ℕ :=
  let e := n.log2
  let p2 := 1 <<< e
  let q1 := (1000000 * (n - p2)) / (n + p2) + 1
  e * 693147181 + 2000 * q1 + (2 * q1 ^ 3) / 3000000000 + 1 + q1 ^ 5 / 1000000000000000000000 + 1

private lemma log_ratio_ge {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t < 1) :
    2 * t + (2 / 3 : ℝ) * t ^ 3 ≤ Real.log ((1 + t) / (1 - t)) := by
  let g : ℝ → ℝ := fun u => Real.log (1 + u) - Real.log (1 - u) - (2 * u + (2 / 3 : ℝ) * u ^ 3)
  have hcont : ContinuousOn g (Set.Icc 0 t) := by
    intro u hu
    have hu1 : 1 + u ≠ 0 := by linarith [hu.1]
    have hu2 : 1 - u ≠ 0 := by linarith [hu.2]
    exact (((Real.continuousAt_log hu1).comp (continuousAt_const.add continuousAt_id)).sub
      ((Real.continuousAt_log hu2).comp (continuousAt_const.sub continuousAt_id))).sub
      ((continuousAt_const.mul continuousAt_id).add
        (continuousAt_const.mul (continuousAt_id.pow 3))) |>.continuousWithinAt
  have hderiv_at : ∀ u ∈ Set.Ioo 0 t,
      HasDerivAt g ((1 + u)⁻¹ + (1 - u)⁻¹ - (2 + 2 * u ^ 2)) u := by
    intro u hu
    have hu1 : 1 + u ≠ 0 := by linarith [hu.1]
    have hu2 : 1 - u ≠ 0 := by linarith [hu.2]
    have hd1 : HasDerivAt (fun x : ℝ => Real.log (1 + x)) ((1 + u)⁻¹ * 1) u :=
      (Real.hasDerivAt_log hu1).comp u ((hasDerivAt_id' u).const_add 1)
    have hd2 : HasDerivAt (fun x : ℝ => Real.log (1 - x)) ((1 - u)⁻¹ * (-1)) u :=
      (Real.hasDerivAt_log hu2).comp u
        (((hasDerivAt_const u (1 : ℝ)).fun_sub (hasDerivAt_id' u)).congr_deriv (by ring))
    have hd3 : HasDerivAt (fun x : ℝ => 2 * x + (2 / 3 : ℝ) * x ^ 3) (2 + 2 * u ^ 2) u := by
      have ha : HasDerivAt (fun x : ℝ => (2 : ℝ) * x) 2 u := by
        simpa using (hasDerivAt_id' u).const_mul (2 : ℝ)
      have hb : HasDerivAt (fun x : ℝ => (2 / 3 : ℝ) * x ^ 3) ((2 / 3 : ℝ) * (3 * u ^ 2)) u := by
        simpa using ((hasDerivAt_pow 3 u).const_mul (2 / 3 : ℝ))
      exact (ha.fun_add hb).congr_deriv (by ring)
    exact ((hd1.fun_sub hd2).fun_sub hd3).congr_deriv (by ring)
  have hdiff : DifferentiableOn ℝ g (interior (Set.Icc 0 t)) := by
    intro u hu
    rw [interior_Icc] at hu
    exact (hderiv_at u hu).differentiableAt.differentiableWithinAt
  have hderiv_nn : ∀ u ∈ interior (Set.Icc 0 t), 0 ≤ deriv g u := by
    intro u hu
    rw [interior_Icc] at hu
    rw [(hderiv_at u hu).deriv]
    have hp1 : 0 < 1 + u := by linarith [hu.1]
    have hp2 : 0 < 1 - u := by linarith [hu.2]
    have heq : (1 + u)⁻¹ + (1 - u)⁻¹ - (2 + 2 * u ^ 2) = 2 * u ^ 4 / ((1 + u) * (1 - u)) := by
      field_simp [hp1.ne', hp2.ne']
      ring
    rw [heq]
    positivity
  have hmono : MonotoneOn g (Set.Icc 0 t) :=
    monotoneOn_of_deriv_nonneg (convex_Icc 0 t) hcont hdiff hderiv_nn
  have hle : g 0 ≤ g t := hmono (Set.left_mem_Icc.mpr ht0) (Set.right_mem_Icc.mpr ht0) ht0
  have hg0 : g 0 = 0 := by dsimp [g]; norm_num
  rw [hg0] at hle
  rw [Real.log_div (by linarith) (by linarith)]
  dsimp [g] at hle
  linarith

private lemma log_ratio_le {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1 / 2) :
    Real.log ((1 + t) / (1 - t)) ≤ 2 * t + (2 / 3 : ℝ) * t ^ 3 + t ^ 5 := by
  let h : ℝ → ℝ := fun u => (2 * u + (2 / 3 : ℝ) * u ^ 3 + u ^ 5) - (Real.log (1 + u) - Real.log (1 - u))
  have hcont : ContinuousOn h (Set.Icc 0 t) := by
    intro u hu
    have hu1 : 1 + u ≠ 0 := by linarith [hu.1]
    have hu2 : 1 - u ≠ 0 := by linarith [hu.2]
    exact (((continuousAt_const.mul continuousAt_id).add
      (continuousAt_const.mul (continuousAt_id.pow 3))).add (continuousAt_id.pow 5)).sub
      (((Real.continuousAt_log hu1).comp (continuousAt_const.add continuousAt_id)).sub
      ((Real.continuousAt_log hu2).comp (continuousAt_const.sub continuousAt_id))) |>.continuousWithinAt
  have hderiv_at : ∀ u ∈ Set.Ioo 0 t,
      HasDerivAt h (2 + 2 * u ^ 2 + 5 * u ^ 4 - ((1 + u)⁻¹ + (1 - u)⁻¹)) u := by
    intro u hu
    have hu1 : 1 + u ≠ 0 := by linarith [hu.1]
    have hu2 : 1 - u ≠ 0 := by linarith [hu.2]
    have hd1 : HasDerivAt (fun x : ℝ => Real.log (1 + x)) ((1 + u)⁻¹ * 1) u :=
      (Real.hasDerivAt_log hu1).comp u ((hasDerivAt_id' u).const_add 1)
    have hd2 : HasDerivAt (fun x : ℝ => Real.log (1 - x)) ((1 - u)⁻¹ * (-1)) u :=
      (Real.hasDerivAt_log hu2).comp u
        (((hasDerivAt_const u (1 : ℝ)).fun_sub (hasDerivAt_id' u)).congr_deriv (by ring))
    have hd3 : HasDerivAt (fun x : ℝ => 2 * x + (2 / 3 : ℝ) * x ^ 3 + x ^ 5)
        (2 + 2 * u ^ 2 + 5 * u ^ 4) u := by
      have ha : HasDerivAt (fun x : ℝ => (2 : ℝ) * x) 2 u := by
        simpa using (hasDerivAt_id' u).const_mul (2 : ℝ)
      have hb : HasDerivAt (fun x : ℝ => (2 / 3 : ℝ) * x ^ 3) ((2 / 3 : ℝ) * (3 * u ^ 2)) u := by
        simpa using ((hasDerivAt_pow 3 u).const_mul (2 / 3 : ℝ))
      have hc : HasDerivAt (fun x : ℝ => x ^ 5) (5 * u ^ 4) u := by simpa using hasDerivAt_pow 5 u
      exact ((ha.fun_add hb).fun_add hc).congr_deriv (by ring)
    exact (hd3.fun_sub (hd1.fun_sub hd2)).congr_deriv (by ring)
  have hdiff : DifferentiableOn ℝ h (interior (Set.Icc 0 t)) := by
    intro u hu
    rw [interior_Icc] at hu
    exact (hderiv_at u hu).differentiableAt.differentiableWithinAt
  have hderiv_nn : ∀ u ∈ interior (Set.Icc 0 t), 0 ≤ deriv h u := by
    intro u hu
    rw [interior_Icc] at hu
    rw [(hderiv_at u hu).deriv]
    have hp1 : 0 < 1 + u := by linarith [hu.1]
    have hp2 : 0 < 1 - u := by linarith [hu.2]
    have heq : 2 + 2 * u ^ 2 + 5 * u ^ 4 - ((1 + u)⁻¹ + (1 - u)⁻¹) =
        u ^ 4 * (3 - 5 * u ^ 2) / ((1 + u) * (1 - u)) := by
      field_simp [hp1.ne', hp2.ne']
      ring
    rw [heq]
    have hu_sq : u ^ 2 ≤ (1 / 4 : ℝ) := by nlinarith [hu.1, hu.2]
    have hnum : 0 ≤ u ^ 4 * (3 - 5 * u ^ 2) := mul_nonneg (by positivity) (by linarith)
    exact div_nonneg hnum (mul_pos hp1 hp2).le
  have hmono : MonotoneOn h (Set.Icc 0 t) :=
    monotoneOn_of_deriv_nonneg (convex_Icc 0 t) hcont hdiff hderiv_nn
  have hle : h 0 ≤ h t := hmono (Set.left_mem_Icc.mpr ht0) (Set.right_mem_Icc.mpr ht0) ht0
  have hh0 : h 0 = 0 := by dsimp [h]; norm_num
  rw [hh0] at hle
  rw [Real.log_div (by linarith) (by linarith)]
  dsimp [h] at hle
  linarith

private lemma le_nat_div_add_one (a b : ℕ) (hb : 0 < b) :
    (a : ℝ) / (b : ℝ) ≤ ((a / b + 1 : ℕ) : ℝ) := by
  have hlt : a < (a / b + 1) * b := by
    have := Nat.lt_div_mul_add hb (a := a)
    linarith
  have hr : (a : ℝ) < ((a / b + 1 : ℕ) : ℝ) * (b : ℝ) := by exact_mod_cast hlt
  have hbp : (0 : ℝ) < (b : ℝ) := Nat.cast_pos.mpr hb
  exact ((div_lt_iff₀ hbp).mpr hr).le

private lemma nat_div_le_real (a b : ℕ) (hb : 0 < b) :
    ((a / b : ℕ) : ℝ) ≤ (a : ℝ) / (b : ℝ) := by
  have hle : (a / b) * b ≤ a := Nat.div_mul_le_self a b
  have hr : ((a / b : ℕ) : ℝ) * (b : ℝ) ≤ (a : ℝ) := by exact_mod_cast hle
  have hbp : (0 : ℝ) < (b : ℝ) := Nat.cast_pos.mpr hb
  exact (le_div_iff₀ hbp).mpr hr

private lemma logLower_le {n : ℕ} (hn : 1 ≤ n) :
    (logLower n : ℝ) / 1000000000 ≤ Real.log (n : ℝ) := by
  unfold logLower
  set e := n.log2
  set p2 := 1 <<< e
  have hp2_eq : p2 = 2 ^ e := by simp [p2, Nat.shiftLeft_eq]
  have he_le : p2 ≤ n := by
    rw [hp2_eq, show e = Nat.log 2 n from Nat.log2_eq_log_two]
    exact Nat.pow_log_le_self 2 (by omega)
  have hp2_pos : 0 < p2 := by rw [hp2_eq]; positivity
  set q := (1000000 * (n - p2)) / (n + p2)
  have hq_le_nat : q * (n + p2) ≤ 1000000 * (n - p2) := Nat.div_mul_le_self _ _
  have hq_le_r : (q : ℝ) * ((n : ℝ) + (p2 : ℝ)) ≤ 1000000 * ((n : ℝ) - (p2 : ℝ)) := by
    have h1 : ((q * (n + p2) : ℕ) : ℝ) ≤ ((1000000 * (n - p2) : ℕ) : ℝ) := by exact_mod_cast hq_le_nat
    push_cast [Nat.cast_sub he_le] at h1
    exact h1
  set u : ℝ := (q : ℝ) / 1000000
  set t : ℝ := ((n : ℝ) - (p2 : ℝ)) / ((n : ℝ) + (p2 : ℝ))
  have hp2_r : (0 : ℝ) < (p2 : ℝ) := Nat.cast_pos.mpr hp2_pos
  have hn_r : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hnp_r : (0 : ℝ) < (n : ℝ) + (p2 : ℝ) := by linarith
  have hu_nn : 0 ≤ u := by dsimp [u]; positivity
  have hu_le_t : u ≤ t := by
    dsimp [u, t]
    rw [div_le_div_iff₀ (by norm_num) hnp_r]
    linarith
  have ht_lt1 : t < 1 := by
    dsimp [t]
    rw [div_lt_one hnp_r]
    linarith
  have ht_nn : 0 ≤ t := le_trans hu_nn hu_le_t
  have hpoly : 2 * u + (2 / 3 : ℝ) * u ^ 3 ≤ 2 * t + (2 / 3 : ℝ) * t ^ 3 := by
    have h3 : u ^ 3 ≤ t ^ 3 := pow_le_pow_left₀ hu_nn hu_le_t 3
    linarith
  have hratio : (1 + t) / (1 - t) = (n : ℝ) / (p2 : ℝ) := by
    dsimp [t]
    have hden : 1 - ((n : ℝ) - (p2 : ℝ)) / ((n : ℝ) + (p2 : ℝ)) = 2 * (p2 : ℝ) / ((n : ℝ) + (p2 : ℝ)) := by
      field_simp [hnp_r.ne']; ring
    have hnum : 1 + ((n : ℝ) - (p2 : ℝ)) / ((n : ℝ) + (p2 : ℝ)) = 2 * (n : ℝ) / ((n : ℝ) + (p2 : ℝ)) := by
      field_simp [hnp_r.ne']; ring
    rw [hnum, hden]
    field_simp [hnp_r.ne', hp2_r.ne']
  have hlog_sub : Real.log ((1 + t) / (1 - t)) = Real.log (n : ℝ) - (e : ℝ) * Real.log 2 := by
    rw [hratio, Real.log_div hn_r.ne' hp2_r.ne', hp2_eq]
    simp [Real.log_pow]
  have hlog_ge := log_ratio_ge ht_nn ht_lt1
  rw [hlog_sub] at hlog_ge
  have hdiv3 : (((2 * q * q * q) / 3000000000 : ℕ) : ℝ) ≤ (2 * (q : ℝ) ^ 3) / 3000000000 := by
    have h := nat_div_le_real (2 * q * q * q) 3000000000 (by decide)
    push_cast at h
    calc (((2 * q * q * q) / 3000000000 : ℕ) : ℝ) ≤ (2 * (q : ℝ) * (q : ℝ) * (q : ℝ)) / 3000000000 := h
      _ = (2 * (q : ℝ) ^ 3) / 3000000000 := by ring
  have hlog2 : (693147180 / 1000000000 : ℝ) ≤ Real.log 2 := by
    have := Real.log_two_gt_d9; linarith
  have he_mul : (e : ℝ) * (693147180 / 1000000000 : ℝ) ≤ (e : ℝ) * Real.log 2 :=
    mul_le_mul_of_nonneg_left hlog2 (Nat.cast_nonneg e)
  have hu3_eq : (2 / 3 : ℝ) * u ^ 3 = ((2 * (q : ℝ) ^ 3) / 3000000000) / 1000000000 := by
    dsimp [u]; ring
  have hu1_eq : 2 * u = (2000 * (q : ℝ)) / 1000000000 := by
    dsimp [u]; ring
  push_cast
  linarith

private lemma le_logUpper {n : ℕ} (hn : 1 ≤ n) :
    Real.log (n : ℝ) ≤ (logUpper n : ℝ) / 1000000000 := by
  unfold logUpper
  set e := n.log2
  set p2 := 1 <<< e
  have hp2_eq : p2 = 2 ^ e := by simp [p2, Nat.shiftLeft_eq]
  have he_le : p2 ≤ n := by
    rw [hp2_eq, show e = Nat.log 2 n from Nat.log2_eq_log_two]
    exact Nat.pow_log_le_self 2 (by omega)
  have hn_lt : n < 2 * p2 := by
    rw [hp2_eq, show e = Nat.log 2 n from Nat.log2_eq_log_two]
    have := Nat.lt_pow_succ_log_self (by decide : 1 < 2) n
    rw [Nat.pow_succ] at this
    linarith
  have hp2_pos : 0 < p2 := by rw [hp2_eq]; positivity
  set q := (1000000 * (n - p2)) / (n + p2)
  set q1 := q + 1
  have hnp_pos : 0 < n + p2 := by omega
  have hq1_bound : q1 ≤ 333334 := by
    have hlt : 1000000 * (n - p2) < 333334 * (n + p2) := by omega
    have hdiv : q < 333334 := Nat.div_lt_of_lt_mul (by linarith)
    omega
  have hq1_gt_nat : 1000000 * (n - p2) < q1 * (n + p2) := by
    have := Nat.lt_div_mul_add hnp_pos (a := 1000000 * (n - p2))
    dsimp [q1, q] at *
    linarith
  have hq1_gt_r : 1000000 * ((n : ℝ) - (p2 : ℝ)) < (q1 : ℝ) * ((n : ℝ) + (p2 : ℝ)) := by
    have h1 : ((1000000 * (n - p2) : ℕ) : ℝ) < ((q1 * (n + p2) : ℕ) : ℝ) := by exact_mod_cast hq1_gt_nat
    push_cast [Nat.cast_sub he_le] at h1
    exact h1
  set u : ℝ := (q1 : ℝ) / 1000000
  set t : ℝ := ((n : ℝ) - (p2 : ℝ)) / ((n : ℝ) + (p2 : ℝ))
  have hp2_r : (0 : ℝ) < (p2 : ℝ) := Nat.cast_pos.mpr hp2_pos
  have hn_r : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hnp_r : (0 : ℝ) < (n : ℝ) + (p2 : ℝ) := by linarith
  have ht_nn : 0 ≤ t := by
    dsimp [t]
    apply div_nonneg _ hnp_r.le
    have : (p2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast he_le
    linarith
  have ht_lt_u : t < u := by
    dsimp [t, u]
    rw [div_lt_div_iff₀ hnp_r (by norm_num)]
    linarith
  have hu_le_half : u ≤ 1 / 2 := by
    dsimp [u]
    have : (q1 : ℝ) ≤ 333334 := by exact_mod_cast hq1_bound
    linarith
  have ht_le_half : t ≤ 1 / 2 := le_trans ht_lt_u.le hu_le_half
  have hpoly : 2 * t + (2 / 3 : ℝ) * t ^ 3 + t ^ 5 ≤ 2 * u + (2 / 3 : ℝ) * u ^ 3 + u ^ 5 := by
    have h3 : t ^ 3 ≤ u ^ 3 := pow_le_pow_left₀ ht_nn ht_lt_u.le 3
    have h5 : t ^ 5 ≤ u ^ 5 := pow_le_pow_left₀ ht_nn ht_lt_u.le 5
    linarith
  have hratio : (1 + t) / (1 - t) = (n : ℝ) / (p2 : ℝ) := by
    dsimp [t]
    have hden : 1 - ((n : ℝ) - (p2 : ℝ)) / ((n : ℝ) + (p2 : ℝ)) = 2 * (p2 : ℝ) / ((n : ℝ) + (p2 : ℝ)) := by
      field_simp [hnp_r.ne']; ring
    have hnum : 1 + ((n : ℝ) - (p2 : ℝ)) / ((n : ℝ) + (p2 : ℝ)) = 2 * (n : ℝ) / ((n : ℝ) + (p2 : ℝ)) := by
      field_simp [hnp_r.ne']; ring
    rw [hnum, hden]
    field_simp [hnp_r.ne', hp2_r.ne']
  have hlog_sub : Real.log ((1 + t) / (1 - t)) = Real.log (n : ℝ) - (e : ℝ) * Real.log 2 := by
    rw [hratio, Real.log_div hn_r.ne' hp2_r.ne', hp2_eq]
    simp [Real.log_pow]
  have hlog_le := log_ratio_le ht_nn ht_le_half
  rw [hlog_sub] at hlog_le
  have hdiv3 : (2 * (q1 : ℝ) ^ 3) / 3000000000 ≤ (((2 * q1 ^ 3) / 3000000000 + 1 : ℕ) : ℝ) := by
    have h := le_nat_div_add_one (2 * q1 ^ 3) 3000000000 (by decide)
    push_cast at h ⊢
    exact h
  have hdiv5 : ((q1 : ℝ) ^ 5) / 1000000000000000000000 ≤ ((q1 ^ 5 / 1000000000000000000000 + 1 : ℕ) : ℝ) := by
    have h := le_nat_div_add_one (q1 ^ 5) 1000000000000000000000 (by decide)
    push_cast at h ⊢
    exact h
  have hlog2 : Real.log 2 ≤ (693147181 / 1000000000 : ℝ) := by
    have := Real.log_two_lt_d9; linarith
  have he_mul : (e : ℝ) * Real.log 2 ≤ (e : ℝ) * (693147181 / 1000000000 : ℝ) :=
    mul_le_mul_of_nonneg_left hlog2 (Nat.cast_nonneg e)
  have hu1_eq : 2 * u = (2000 * (q1 : ℝ)) / 1000000000 := by dsimp [u]; ring
  have hu3_eq : (2 / 3 : ℝ) * u ^ 3 = ((2 * (q1 : ℝ) ^ 3) / 3000000000) / 1000000000 := by dsimp [u]; ring
  have hu5_eq : u ^ 5 = (((q1 : ℝ) ^ 5) / 1000000000000000000000) / 1000000000 := by dsimp [u]; ring
  change Real.log (n : ℝ) ≤
    ((e * 693147181 + 2000 * q1 + (2 * q1 ^ 3) / 3000000000 + 1 +
      q1 ^ 5 / 1000000000000000000000 + 1 : ℕ) : ℝ) / 1000000000
  push_cast at hdiv3 hdiv5 ⊢
  linarith

private lemma log_ge_16 {t : ℝ} (ht : 10000000 ≤ t) : 16 ≤ Real.log t := by
  have ht_pos : 0 < t := by linarith
  apply (Real.le_log_iff_exp_le ht_pos).mpr
  have he1 : Real.exp 1 < (272 / 100 : ℝ) := by
    have := Real.exp_one_lt_d9; linarith
  have h16 : Real.exp 16 = (Real.exp 1) ^ 16 := by rw [← Real.exp_nat_mul]; norm_num
  rw [h16]
  have hp : (Real.exp 1) ^ 16 ≤ (272 / 100 : ℝ) ^ 16 :=
    pow_le_pow_left₀ (Real.exp_pos 1).le he1.le 16
  norm_num at hp
  linarith

private lemma target_mono {a b : ℝ} (ha : 10000000 ≤ a) (hab : a ≤ b) :
    a - 7 * a / (Real.log a) ^ 3 ≤ b - 7 * b / (Real.log b) ^ 3 := by
  let f : ℝ → ℝ := fun x => x - 7 * x / (Real.log x) ^ 3
  have hcont : ContinuousOn f (Set.Ici 10000000) := by
    intro x hx
    have hx_pos : 0 < x := by linarith [Set.mem_Ici.mp hx]
    have hlog : 16 ≤ Real.log x := log_ge_16 hx
    have hlog3_ne : (Real.log x) ^ 3 ≠ 0 := by positivity
    exact (continuousAt_id.sub
      ((continuousAt_const.mul continuousAt_id).div
        ((Real.continuousAt_log hx_pos.ne').pow 3) hlog3_ne)).continuousWithinAt
  have hderiv_at : ∀ x ∈ Set.Ioi (10000000 : ℝ),
      HasDerivAt f (1 - 7 / (Real.log x) ^ 3 + 21 / (Real.log x) ^ 4) x := by
    intro x hx
    have hx_pos : 0 < x := by linarith [Set.mem_Ioi.mp hx]
    have hlog : 16 ≤ Real.log x := log_ge_16 (le_of_lt hx)
    have hlog_pos : 0 < Real.log x := by linarith
    have hdlog : HasDerivAt Real.log x⁻¹ x := Real.hasDerivAt_log hx_pos.ne'
    have hdpow : HasDerivAt (fun z : ℝ => (Real.log z) ^ 3) (3 * (Real.log x) ^ 2 * x⁻¹) x := by
      simpa using hdlog.fun_pow 3
    have hdnum : HasDerivAt (fun z : ℝ => (7 : ℝ) * z) 7 x := by
      simpa using (hasDerivAt_id' x).const_mul (7 : ℝ)
    have hddiv := hdnum.fun_div hdpow (pow_ne_zero 3 hlog_pos.ne')
    exact ((hasDerivAt_id' x).fun_sub hddiv).congr_deriv (by
      field_simp [hx_pos.ne', hlog_pos.ne']
      ring)
  have hdiff : DifferentiableOn ℝ f (interior (Set.Ici 10000000)) := by
    intro x hx
    rw [interior_Ici] at hx
    exact (hderiv_at x hx).differentiableAt.differentiableWithinAt
  have hderiv_nn : ∀ x ∈ interior (Set.Ici 10000000), 0 ≤ deriv f x := by
    intro x hx
    rw [interior_Ici] at hx
    rw [(hderiv_at x hx).deriv]
    have hlog : 16 ≤ Real.log x := log_ge_16 (le_of_lt hx)
    have hlog_pos : 0 < Real.log x := by linarith
    have h7 : 7 / (Real.log x) ^ 3 ≤ 7 / (16 : ℝ) ^ 3 :=
      div_le_div_of_nonneg_left (by norm_num) (by norm_num) (pow_le_pow_left₀ (by norm_num) hlog 3)
    have h21 : 0 ≤ 21 / (Real.log x) ^ 4 := by positivity
    linarith
  exact monotoneOn_of_deriv_nonneg (convex_Ici 10000000) hcont hdiff hderiv_nn ha (le_trans ha hab) hab

/- ## Block Checker and Binary-Tree Walker over SWAR-Popped Segment -/

def blockOk (L R acc : ℕ) : Bool :=
  if 10000000 ≤ R ∧ L ≤ 485165196 then
    let U := logUpper R
    decide (R * 1000000000 * U ^ 3 ≤ acc * U ^ 3 + 7 * R * 10 ^ 36)
  else true

def processPopped : ℕ → ℕ → ℕ → ℕ → Option ℕ
  | 0, st, popped, acc =>
    let L := 2 * st
    let R := 2 * (st + 2048)
    if blockOk L R acc then
      let cnt := 2048 - (popped &&& 4095)
      let lo := max (2 * st + 1) 3
      some (acc + cnt * logLower lo)
    else none
  | d + 1, st, popped, acc =>
    let half := 2048 <<< d
    match processPopped d st (popped % (1 <<< half)) acc with
    | none => none
    | some acc' => processPopped d (st + half) (popped >>> half) acc'

private def Covered (st len : ℕ) : Prop :=
  ∀ t : ℝ, 10000000 ≤ t → t ≤ 485165196 →
    ((2 * st : ℕ) : ℝ) ≤ t → t ≤ ((2 * (st + len) : ℕ) : ℝ) →
      t - 7 * t / (Real.log t) ^ 3 ≤ Chebyshev.theta t

private lemma blockOk_covered {st acc : ℕ}
    (hinv : (acc : ℝ) / 1000000000 ≤ Chebyshev.theta ((2 * st : ℕ) : ℝ))
    (hok : blockOk (2 * st) (2 * (st + 2048)) acc = true) :
    Covered st 2048 := by
  intro t ht1 ht2 hLt htR
  set L := 2 * st
  set R := 2 * (st + 2048)
  have hRge : 10000000 ≤ R := by
    have : (10000000 : ℝ) ≤ (R : ℝ) := le_trans ht1 htR
    exact_mod_cast this
  have hLle : L ≤ 485165196 := by
    have : (L : ℝ) ≤ (485165196 : ℝ) := le_trans hLt ht2
    exact_mod_cast this
  unfold blockOk at hok
  rw [if_pos ⟨hRge, hLle⟩] at hok
  have hnat : R * 1000000000 * (logUpper R) ^ 3 ≤ acc * (logUpper R) ^ 3 + 7 * R * 10 ^ 36 :=
    of_decide_eq_true hok
  have hreal : (R : ℝ) * 1000000000 * ((logUpper R : ℝ)) ^ 3 ≤
      (acc : ℝ) * ((logUpper R : ℝ)) ^ 3 + 7 * (R : ℝ) * (10 : ℝ) ^ 36 := by
    exact_mod_cast hnat
  have hR_ge1 : 1 ≤ R := by omega
  have hlogR_le : Real.log (R : ℝ) ≤ (logUpper R : ℝ) / 1000000000 := le_logUpper hR_ge1
  have hlogR_ge16 : 16 ≤ Real.log (R : ℝ) := log_ge_16 (by exact_mod_cast hRge)
  have hlogR_pos : 0 < Real.log (R : ℝ) := by linarith
  have hU_pos : (0 : ℝ) < (logUpper R : ℝ) := by linarith
  have hU3_pos : (0 : ℝ) < ((logUpper R : ℝ)) ^ 3 := pow_pos hU_pos 3
  have hfR_le_acc : (R : ℝ) - 7 * (R : ℝ) / ((logUpper R : ℝ) / 1000000000) ^ 3 ≤
      (acc : ℝ) / 1000000000 := by
    have hdiv : (R : ℝ) - 7 * (R : ℝ) * (10 : ℝ) ^ 27 / ((logUpper R : ℝ)) ^ 3 ≤
        (acc : ℝ) / 1000000000 := by
      have h1 : ((R : ℝ) * 1000000000 - (acc : ℝ)) * ((logUpper R : ℝ)) ^ 3 ≤
          7 * (R : ℝ) * (10 : ℝ) ^ 36 := by linarith
      have h2 : (R : ℝ) * 1000000000 - (acc : ℝ) ≤
          7 * (R : ℝ) * (10 : ℝ) ^ 36 / ((logUpper R : ℝ)) ^ 3 :=
        (le_div_iff₀ hU3_pos).mpr h1
      have h3 : (7 * (R : ℝ) * (10 : ℝ) ^ 36 / ((logUpper R : ℝ)) ^ 3) / 1000000000 =
          7 * (R : ℝ) * (10 : ℝ) ^ 27 / ((logUpper R : ℝ)) ^ 3 := by ring
      linarith
    have heq : 7 * (R : ℝ) / ((logUpper R : ℝ) / 1000000000) ^ 3 =
        7 * (R : ℝ) * (10 : ℝ) ^ 27 / ((logUpper R : ℝ)) ^ 3 := by
      field_simp [hU_pos.ne']
      ring
    linarith
  have hpow3 : (Real.log (R : ℝ)) ^ 3 ≤ ((logUpper R : ℝ) / 1000000000) ^ 3 :=
    pow_le_pow_left₀ hlogR_pos.le hlogR_le 3
  have hfrac : 7 * (R : ℝ) / ((logUpper R : ℝ) / 1000000000) ^ 3 ≤
      7 * (R : ℝ) / (Real.log (R : ℝ)) ^ 3 :=
    div_le_div_of_nonneg_left (by positivity) (pow_pos hlogR_pos 3) hpow3
  have hmono_f := target_mono ht1 htR
  have hmono_th : Chebyshev.theta (L : ℝ) ≤ Chebyshev.theta t := Chebyshev.theta_mono hLt
  linarith

private lemma theta_step_2048 {st word : ℕ}
    (hprime : ∀ i < 2048, word.testBit i = false → (2 * (st + i) + 1).Prime) :
    (((2048 - population 2048 word) * logLower (max (2 * st + 1) 3) : ℕ) : ℝ) / 1000000000 ≤
      Chebyshev.theta ((2 * (st + 2048) : ℕ) : ℝ) - Chebyshev.theta ((2 * st : ℕ) : ℝ) := by
  set L := 2 * st
  set R := 2 * (st + 2048)
  set lo := max (2 * st + 1) 3
  have hthetaL : Chebyshev.theta (L : ℝ) =
      ∑ p ∈ (Finset.Ioc 0 L).filter Nat.Prime, Real.log (p : ℝ) := by
    rw [Chebyshev.theta, Nat.floor_natCast]
  have hthetaR : Chebyshev.theta (R : ℝ) =
      ∑ p ∈ (Finset.Ioc 0 R).filter Nat.Prime, Real.log (p : ℝ) := by
    rw [Chebyshev.theta, Nat.floor_natCast]
  have hdisj : Disjoint ((Finset.Ioc 0 L).filter Nat.Prime) ((Finset.Ioc L R).filter Nat.Prime) := by
    rw [Finset.disjoint_left]
    intro p hp1 hp2
    simp only [Finset.mem_filter, Finset.mem_Ioc] at hp1 hp2
    omega
  have hunion : ((Finset.Ioc 0 L).filter Nat.Prime) ∪ ((Finset.Ioc L R).filter Nat.Prime) =
      (Finset.Ioc 0 R).filter Nat.Prime := by
    ext p
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_Ioc]
    by_cases hp : p.Prime
    · simp only [hp, and_true]; dsimp [L, R]; omega
    · simp [hp]
  have hdiff : Chebyshev.theta (R : ℝ) - Chebyshev.theta (L : ℝ) =
      ∑ p ∈ (Finset.Ioc L R).filter Nat.Prime, Real.log (p : ℝ) := by
    rw [hthetaR, hthetaL, ← hunion, Finset.sum_union hdisj]
    ring
  rw [hdiff]
  let F := (Finset.range 2048).filter (fun i => word.testBit i = false)
  let S := F.image (fun i => 2 * (st + i) + 1)
  have hsub : S ⊆ (Finset.Ioc L R).filter Nat.Prime := by
    intro p hp
    rw [Finset.mem_image] at hp
    rcases hp with ⟨i, hi, rfl⟩
    simp only [F, Finset.mem_filter, Finset.mem_range] at hi
    simp only [Finset.mem_filter, Finset.mem_Ioc]
    exact ⟨⟨by omega, by omega⟩, hprime i hi.1 hi.2⟩
  have hsum_sub : ∑ p ∈ S, Real.log (p : ℝ) ≤
      ∑ p ∈ (Finset.Ioc L R).filter Nat.Prime, Real.log (p : ℝ) := by
    apply Finset.sum_le_sum_of_subset_of_nonneg hsub
    intro p hp _
    simp only [Finset.mem_filter] at hp
    exact Real.log_nonneg (by exact_mod_cast hp.2.one_le)
  have hlo_ge1 : 1 ≤ lo := by dsimp [lo]; omega
  have hlog_lo : (logLower lo : ℝ) / 1000000000 ≤ Real.log (lo : ℝ) := logLower_le hlo_ge1
  have hterm : ∀ p ∈ S, (logLower lo : ℝ) / 1000000000 ≤ Real.log (p : ℝ) := by
    intro p hp
    rw [Finset.mem_image] at hp
    rcases hp with ⟨i, hi, rfl⟩
    simp only [F, Finset.mem_filter, Finset.mem_range] at hi
    have hpr : (2 * (st + i) + 1).Prime := hprime i hi.1 hi.2
    have hge3 : 3 ≤ 2 * (st + i) + 1 := by
      have := hpr.two_le; omega
    have hge_lo : lo ≤ 2 * (st + i) + 1 := by dsimp [lo]; omega
    exact hlog_lo.trans (Real.log_le_log (by exact_mod_cast (show 0 < lo by omega)) (by exact_mod_cast hge_lo))
  have hsum_card : (S.card : ℝ) * ((logLower lo : ℝ) / 1000000000) ≤ ∑ p ∈ S, Real.log (p : ℝ) := by
    calc (S.card : ℝ) * ((logLower lo : ℝ) / 1000000000)
        = ∑ _p ∈ S, ((logLower lo : ℝ) / 1000000000) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ p ∈ S, Real.log (p : ℝ) := Finset.sum_le_sum hterm
  have hinj : Function.Injective (fun i : ℕ => 2 * (st + i) + 1) := by
    intro a b hab; dsimp only at hab; omega
  have hcard : S.card = 2048 - population 2048 word := by
    rw [Finset.card_image_of_injective _ hinj]
    exact card_false_2048 word
  rw [hcard] at hsum_card
  push_cast
  calc ((2048 - population 2048 word : ℕ) : ℝ) * (logLower lo : ℝ) / 1000000000
      = ((2048 - population 2048 word : ℕ) : ℝ) * ((logLower lo : ℝ) / 1000000000) := by ring
    _ ≤ ∑ p ∈ S, Real.log (p : ℝ) := hsum_card
    _ ≤ ∑ p ∈ (Finset.Ioc L R).filter Nat.Prime, Real.log (p : ℝ) := hsum_sub

private lemma and_4095_eq_lane (popped : ℕ) (hle : lane 2048 popped 0 ≤ 2048) :
    popped &&& 4095 = lane 2048 popped 0 := by
  have hmod : popped &&& 4095 = popped % 2 ^ 12 := by
    rw [show (4095 : ℕ) = 2 ^ 12 - 1 by decide, Nat.and_two_pow_sub_one_eq_mod]
  have hlane : lane 2048 popped 0 = popped % 2 ^ 2048 := by
    simp [lane, Nat.shiftLeft_eq]
  rw [hmod, hlane]
  have hlt : popped % 2 ^ 2048 < 2 ^ 12 := by rw [← hlane]; omega
  have hdvd : 2 ^ 12 ∣ 2 ^ 2048 := Nat.pow_dvd_pow 2 (by decide)
  rw [← Nat.mod_mod_of_dvd popped hdvd, Nat.mod_eq_of_lt hlt]

private lemma processPopped_sound :
    ∀ (d st orig popped acc acc' : ℕ),
      (∀ i < 2048 * 2 ^ d, orig.testBit i = false → (2 * (st + i) + 1).Prime) →
      (∀ j < 2 ^ d, lane 2048 popped j = population 2048 (orig >>> (j * 2048))) →
      (acc : ℝ) / 1000000000 ≤ Chebyshev.theta ((2 * st : ℕ) : ℝ) →
      processPopped d st popped acc = some acc' →
      (acc' : ℝ) / 1000000000 ≤ Chebyshev.theta ((2 * (st + 2048 * 2 ^ d) : ℕ) : ℝ) ∧
        Covered st (2048 * 2 ^ d) := by
  intro d
  induction d with
  | zero =>
    intro st orig popped acc acc' hprime hlanes hinv hrun
    unfold processPopped at hrun
    dsimp only at hrun
    split_ifs at hrun with hok
    · injection hrun with hacc
      subst hacc
      have hcov := blockOk_covered hinv hok
      have hl0 : lane 2048 popped 0 = population 2048 orig := by
        simpa using hlanes 0 (by decide)
      have hle : lane 2048 popped 0 ≤ 2048 := by rw [hl0]; exact pop_le_width 2048 orig
      have hand : popped &&& 4095 = population 2048 orig := by
        rw [and_4095_eq_lane popped hle, hl0]
      rw [hand]
      have hstep := theta_step_2048 (st := st) (word := orig) (by simpa using hprime)
      refine ⟨?_, by simpa using hcov⟩
      push_cast at hinv hstep ⊢
      linarith
  | succ d ih =>
    intro st orig popped acc acc' hprime hlanes hinv hrun
    unfold processPopped at hrun
    dsimp only at hrun
    set half := 2048 <<< d
    have hhalf_eq : half = 2048 * 2 ^ d := by simp [half, Nat.shiftLeft_eq]
    cases h1 : processPopped d st (popped % (1 <<< half)) acc with
    | none => rw [h1] at hrun; contradiction
    | some acc1 =>
      rw [h1] at hrun
      have hlen : 2048 * 2 ^ (d + 1) = half + half := by
        rw [hhalf_eq, Nat.pow_succ]; ring
      have hp1 : ∀ i < 2048 * 2 ^ d, orig.testBit i = false → (2 * (st + i) + 1).Prime :=
        fun i hi hb => hprime i (by rw [hlen, hhalf_eq]; omega) hb
      have hp2 : ∀ i < 2048 * 2 ^ d, (orig >>> half).testBit i = false → (2 * (st + half + i) + 1).Prime := by
        intro i hi hb
        rw [Nat.testBit_shiftRight] at hb
        have := hprime (half + i) (by rw [hlen, hhalf_eq]; omega) hb
        simpa [Nat.add_assoc] using this
      have hl1 : ∀ j < 2 ^ d, lane 2048 (popped % (1 <<< half)) j = population 2048 (orig >>> (j * 2048)) := by
        intro j hj
        have hlt2 : j < 2 ^ (d + 1) := by rw [Nat.pow_succ]; omega
        rw [← hlanes j hlt2]
        apply Nat.eq_of_testBit_eq
        intro b
        simp only [lane, Nat.shiftLeft_eq, Nat.one_mul, Nat.testBit_mod_two_pow, Nat.testBit_shiftRight]
        by_cases hb : b < 2048
        · have hidx : j * 2048 + b < half := by rw [hhalf_eq]; nlinarith
          simp [hb, hidx]
        · simp [hb]
      have hl2 : ∀ j < 2 ^ d, lane 2048 (popped >>> half) j = population 2048 ((orig >>> half) >>> (j * 2048)) := by
        intro j hj
        have hlt2 : 2 ^ d + j < 2 ^ (d + 1) := by rw [Nat.pow_succ]; omega
        have hmul : half + j * 2048 = (2 ^ d + j) * 2048 := by rw [hhalf_eq]; ring
        have hL : lane 2048 (popped >>> half) j = lane 2048 popped (2 ^ d + j) := by
          simp only [lane, ← Nat.shiftRight_add, hmul]
        rw [hL, hlanes (2 ^ d + j) hlt2, ← Nat.shiftRight_add, hmul]
      obtain ⟨hinv1, hcov1⟩ := ih st orig (popped % (1 <<< half)) acc acc1 hp1 hl1 hinv h1
      have hinv1' : (acc1 : ℝ) / 1000000000 ≤ Chebyshev.theta ((2 * (st + half) : ℕ) : ℝ) := by
        simpa [hhalf_eq] using hinv1
      obtain ⟨hinv2, hcov2⟩ := ih (st + half) (orig >>> half) (popped >>> half) acc1 acc' hp2 hl2 hinv1' hrun
      rw [hlen]
      refine ⟨?_, ?_⟩
      · simpa [hhalf_eq, Nat.add_assoc] using hinv2
      · intro t ht1 ht2 hlo hhi
        rcases le_total t ((2 * (st + half) : ℕ) : ℝ) with hle | hge
        · exact hcov1 t ht1 ht2 hlo (by simpa [hhalf_eq] using hle)
        · exact hcov2 t ht1 ht2 hge (by simpa [hhalf_eq, Nat.add_assoc] using hhi)

/- ## Bucketed Odd Primes & Linear Completeness Proof -/

def ps_d19_0 : List ℕ := [
  3
]

def ps_d18_0 : List ℕ := [
  5, 7
]

def ps_d17_0 : List ℕ := [
  11, 13
]

def ps_d16_0 : List ℕ := [
  17, 19, 23, 29, 31
]

def ps_d15_0 : List ℕ := [
  37, 41, 43, 47, 53, 59, 61
]

def ps_d14_0 : List ℕ := [
  67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127
]

def ps_d13_0 : List ℕ := [
  131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233,
  239, 241, 251
]

def ps_d12_0 : List ℕ := [
  257, 263, 269, 271, 277, 281, 283, 293, 307, 311, 313, 317, 331, 337, 347, 349, 353, 359, 367, 373,
  379, 383, 389, 397, 401, 409, 419, 421, 431, 433, 439, 443, 449, 457, 461, 463, 467, 479, 487, 491,
  499, 503, 509
]

def ps_d11_0 : List ℕ := [
  521, 523, 541, 547, 557, 563, 569, 571, 577, 587, 593, 599, 601, 607, 613, 617, 619, 631, 641, 643,
  647, 653, 659, 661, 673, 677, 683, 691, 701, 709, 719, 727, 733, 739, 743, 751, 757, 761, 769, 773,
  787, 797, 809, 811, 821, 823, 827, 829, 839, 853, 857, 859, 863, 877, 881, 883, 887, 907, 911, 919,
  929, 937, 941, 947, 953, 967, 971, 977, 983, 991, 997, 1009, 1013, 1019, 1021
]

def ps_d10_0 : List ℕ := [
  1031, 1033, 1039, 1049, 1051, 1061, 1063, 1069, 1087, 1091, 1093, 1097, 1103, 1109, 1117, 1123, 1129, 1151, 1153, 1163,
  1171, 1181, 1187, 1193, 1201, 1213, 1217, 1223, 1229, 1231, 1237, 1249, 1259, 1277, 1279, 1283, 1289, 1291, 1297, 1301,
  1303, 1307, 1319, 1321, 1327, 1361, 1367, 1373, 1381, 1399, 1409, 1423, 1427, 1429, 1433, 1439, 1447, 1451, 1453, 1459,
  1471, 1481, 1483, 1487, 1489, 1493, 1499, 1511, 1523, 1531, 1543, 1549, 1553, 1559, 1567, 1571, 1579, 1583, 1597, 1601,
  1607, 1609, 1613, 1619, 1621, 1627, 1637, 1657, 1663, 1667, 1669, 1693, 1697, 1699, 1709, 1721, 1723, 1733, 1741, 1747,
  1753, 1759, 1777, 1783, 1787, 1789, 1801, 1811, 1823, 1831, 1847, 1861, 1867, 1871, 1873, 1877, 1879, 1889, 1901, 1907,
  1913, 1931, 1933, 1949, 1951, 1973, 1979, 1987, 1993, 1997, 1999, 2003, 2011, 2017, 2027, 2029, 2039
]

def ps_d9_0 : List ℕ := [
  2053, 2063, 2069, 2081, 2083, 2087, 2089, 2099, 2111, 2113, 2129, 2131, 2137, 2141, 2143, 2153, 2161, 2179, 2203, 2207,
  2213, 2221, 2237, 2239, 2243, 2251, 2267, 2269, 2273, 2281, 2287, 2293, 2297, 2309, 2311, 2333, 2339, 2341, 2347, 2351,
  2357, 2371, 2377, 2381, 2383, 2389, 2393, 2399, 2411, 2417, 2423, 2437, 2441, 2447, 2459, 2467, 2473, 2477, 2503, 2521,
  2531, 2539, 2543, 2549, 2551, 2557, 2579, 2591, 2593, 2609, 2617, 2621, 2633, 2647, 2657, 2659, 2663, 2671, 2677, 2683,
  2687, 2689, 2693, 2699, 2707, 2711, 2713, 2719, 2729, 2731, 2741, 2749, 2753, 2767, 2777, 2789, 2791, 2797, 2801, 2803,
  2819, 2833, 2837, 2843, 2851, 2857, 2861, 2879, 2887, 2897, 2903, 2909, 2917, 2927, 2939, 2953, 2957, 2963, 2969, 2971,
  2999, 3001, 3011, 3019, 3023, 3037, 3041, 3049, 3061, 3067, 3079, 3083, 3089, 3109, 3119, 3121, 3137, 3163, 3167, 3169,
  3181, 3187, 3191, 3203, 3209, 3217, 3221, 3229, 3251, 3253, 3257, 3259, 3271, 3299, 3301, 3307, 3313, 3319, 3323, 3329,
  3331, 3343, 3347, 3359, 3361, 3371, 3373, 3389, 3391, 3407, 3413, 3433, 3449, 3457, 3461, 3463, 3467, 3469, 3491, 3499,
  3511, 3517, 3527, 3529, 3533, 3539, 3541, 3547, 3557, 3559, 3571, 3581, 3583, 3593, 3607, 3613, 3617, 3623, 3631, 3637,
  3643, 3659, 3671, 3673, 3677, 3691, 3697, 3701, 3709, 3719, 3727, 3733, 3739, 3761, 3767, 3769, 3779, 3793, 3797, 3803,
  3821, 3823, 3833, 3847, 3851, 3853, 3863, 3877, 3881, 3889, 3907, 3911, 3917, 3919, 3923, 3929, 3931, 3943, 3947, 3967,
  3989, 4001, 4003, 4007, 4013, 4019, 4021, 4027, 4049, 4051, 4057, 4073, 4079, 4091, 4093
]

def ps_d8_0 : List ℕ := [
  4099, 4111, 4127, 4129, 4133, 4139, 4153, 4157, 4159, 4177, 4201, 4211, 4217, 4219, 4229, 4231, 4241, 4243, 4253, 4259,
  4261, 4271, 4273, 4283, 4289, 4297, 4327, 4337, 4339, 4349, 4357, 4363, 4373, 4391, 4397, 4409, 4421, 4423, 4441, 4447,
  4451, 4457, 4463, 4481, 4483, 4493, 4507, 4513, 4517, 4519, 4523, 4547, 4549, 4561, 4567, 4583, 4591, 4597, 4603, 4621,
  4637, 4639, 4643, 4649, 4651, 4657, 4663, 4673, 4679, 4691, 4703, 4721, 4723, 4729, 4733, 4751, 4759, 4783, 4787, 4789,
  4793, 4799, 4801, 4813, 4817, 4831, 4861, 4871, 4877, 4889, 4903, 4909, 4919, 4931, 4933, 4937, 4943, 4951, 4957, 4967,
  4969, 4973, 4987, 4993, 4999, 5003, 5009, 5011, 5021, 5023, 5039, 5051, 5059, 5077, 5081, 5087, 5099, 5101, 5107, 5113,
  5119, 5147, 5153, 5167, 5171, 5179, 5189, 5197, 5209, 5227, 5231, 5233, 5237, 5261, 5273, 5279, 5281, 5297, 5303, 5309,
  5323, 5333, 5347, 5351, 5381, 5387, 5393, 5399, 5407, 5413, 5417, 5419, 5431, 5437, 5441, 5443, 5449, 5471, 5477, 5479,
  5483, 5501, 5503, 5507, 5519, 5521, 5527, 5531, 5557, 5563, 5569, 5573, 5581, 5591, 5623, 5639, 5641, 5647, 5651, 5653,
  5657, 5659, 5669, 5683, 5689, 5693, 5701, 5711, 5717, 5737, 5741, 5743, 5749, 5779, 5783, 5791, 5801, 5807, 5813, 5821,
  5827, 5839, 5843, 5849, 5851, 5857, 5861, 5867, 5869, 5879, 5881, 5897, 5903, 5923, 5927, 5939, 5953, 5981, 5987, 6007,
  6011, 6029, 6037, 6043, 6047, 6053, 6067, 6073, 6079, 6089, 6091, 6101, 6113, 6121, 6131, 6133, 6143, 6151, 6163, 6173,
  6197, 6199, 6203, 6211, 6217, 6221, 6229, 6247, 6257, 6263, 6269, 6271, 6277, 6287, 6299, 6301, 6311, 6317, 6323, 6329,
  6337, 6343, 6353, 6359, 6361, 6367, 6373, 6379, 6389, 6397, 6421, 6427, 6449, 6451, 6469, 6473, 6481, 6491, 6521, 6529,
  6547, 6551, 6553, 6563, 6569, 6571, 6577, 6581, 6599, 6607, 6619, 6637, 6653, 6659, 6661, 6673, 6679, 6689, 6691, 6701,
  6703, 6709, 6719, 6733, 6737, 6761, 6763, 6779, 6781, 6791, 6793, 6803, 6823, 6827, 6829, 6833, 6841, 6857, 6863, 6869,
  6871, 6883, 6899, 6907, 6911, 6917, 6947, 6949, 6959, 6961, 6967, 6971, 6977, 6983, 6991, 6997, 7001, 7013, 7019, 7027,
  7039, 7043, 7057, 7069, 7079, 7103, 7109, 7121, 7127, 7129
]

def ps_d8_1 : List ℕ := [
  7151, 7159, 7177, 7187, 7193, 7207, 7211, 7213, 7219, 7229, 7237, 7243, 7247, 7253, 7283, 7297, 7307, 7309, 7321, 7331,
  7333, 7349, 7351, 7369, 7393, 7411, 7417, 7433, 7451, 7457, 7459, 7477, 7481, 7487, 7489, 7499, 7507, 7517, 7523, 7529,
  7537, 7541, 7547, 7549, 7559, 7561, 7573, 7577, 7583, 7589, 7591, 7603, 7607, 7621, 7639, 7643, 7649, 7669, 7673, 7681,
  7687, 7691, 7699, 7703, 7717, 7723, 7727, 7741, 7753, 7757, 7759, 7789, 7793, 7817, 7823, 7829, 7841, 7853, 7867, 7873,
  7877, 7879, 7883, 7901, 7907, 7919, 7927, 7933, 7937, 7949, 7951, 7963, 7993, 8009, 8011, 8017, 8039, 8053, 8059, 8069,
  8081, 8087, 8089, 8093, 8101, 8111, 8117, 8123, 8147, 8161, 8167, 8171, 8179, 8191
]

def ps_d7_0 : List ℕ := [
  8209, 8219, 8221, 8231, 8233, 8237, 8243, 8263, 8269, 8273, 8287, 8291, 8293, 8297, 8311, 8317, 8329, 8353, 8363, 8369,
  8377, 8387, 8389, 8419, 8423, 8429, 8431, 8443, 8447, 8461, 8467, 8501, 8513, 8521, 8527, 8537, 8539, 8543, 8563, 8573,
  8581, 8597, 8599, 8609, 8623, 8627, 8629, 8641, 8647, 8663, 8669, 8677, 8681, 8689, 8693, 8699, 8707, 8713, 8719, 8731,
  8737, 8741, 8747, 8753, 8761, 8779, 8783, 8803, 8807, 8819, 8821, 8831, 8837, 8839, 8849, 8861, 8863, 8867, 8887, 8893,
  8923, 8929, 8933, 8941, 8951, 8963, 8969, 8971, 8999, 9001, 9007, 9011, 9013, 9029, 9041, 9043, 9049, 9059, 9067, 9091,
  9103, 9109, 9127, 9133, 9137, 9151, 9157, 9161, 9173, 9181, 9187, 9199, 9203, 9209, 9221, 9227, 9239, 9241, 9257, 9277,
  9281, 9283, 9293, 9311, 9319, 9323, 9337, 9341, 9343, 9349, 9371, 9377, 9391, 9397, 9403, 9413, 9419, 9421, 9431, 9433,
  9437, 9439, 9461, 9463, 9467, 9473, 9479, 9491, 9497, 9511, 9521, 9533, 9539, 9547, 9551, 9587, 9601, 9613, 9619, 9623,
  9629, 9631, 9643, 9649, 9661, 9677, 9679, 9689, 9697, 9719, 9721, 9733, 9739, 9743, 9749, 9767, 9769, 9781, 9787, 9791,
  9803, 9811, 9817, 9829, 9833, 9839, 9851, 9857, 9859, 9871, 9883, 9887, 9901, 9907, 9923, 9929, 9931, 9941, 9949, 9967,
  9973, 10007, 10009, 10037, 10039, 10061, 10067, 10069, 10079, 10091, 10093, 10099, 10103, 10111, 10133, 10139, 10141, 10151, 10159, 10163,
  10169, 10177, 10181, 10193, 10211, 10223, 10243, 10247, 10253, 10259, 10267, 10271, 10273, 10289, 10301, 10303, 10313, 10321, 10331, 10333,
  10337, 10343, 10357, 10369, 10391, 10399, 10427, 10429, 10433, 10453, 10457, 10459, 10463, 10477, 10487, 10499, 10501, 10513, 10529, 10531,
  10559, 10567, 10589, 10597, 10601, 10607, 10613, 10627, 10631, 10639, 10651, 10657, 10663, 10667, 10687, 10691, 10709, 10711, 10723, 10729,
  10733, 10739, 10753, 10771, 10781, 10789, 10799, 10831, 10837, 10847, 10853, 10859, 10861, 10867, 10883, 10889, 10891, 10903, 10909, 10937,
  10939, 10949, 10957, 10973, 10979, 10987, 10993, 11003, 11027, 11047, 11057, 11059, 11069, 11071, 11083, 11087, 11093, 11113, 11117, 11119,
  11131, 11149, 11159, 11161, 11171, 11173, 11177, 11197, 11213, 11239, 11243, 11251, 11257, 11261, 11273, 11279, 11287, 11299, 11311, 11317,
  11321, 11329, 11351, 11353, 11369, 11383, 11393, 11399, 11411, 11423
]

def ps_d7_1 : List ℕ := [
  11437, 11443, 11447, 11467, 11471, 11483, 11489, 11491, 11497, 11503, 11519, 11527, 11549, 11551, 11579, 11587, 11593, 11597, 11617, 11621,
  11633, 11657, 11677, 11681, 11689, 11699, 11701, 11717, 11719, 11731, 11743, 11777, 11779, 11783, 11789, 11801, 11807, 11813, 11821, 11827,
  11831, 11833, 11839, 11863, 11867, 11887, 11897, 11903, 11909, 11923, 11927, 11933, 11939, 11941, 11953, 11959, 11969, 11971, 11981, 11987,
  12007, 12011, 12037, 12041, 12043, 12049, 12071, 12073, 12097, 12101, 12107, 12109, 12113, 12119, 12143, 12149, 12157, 12161, 12163, 12197,
  12203, 12211, 12227, 12239, 12241, 12251, 12253, 12263, 12269, 12277, 12281, 12289, 12301, 12323, 12329, 12343, 12347, 12373, 12377, 12379,
  12391, 12401, 12409, 12413, 12421, 12433, 12437, 12451, 12457, 12473, 12479, 12487, 12491, 12497, 12503, 12511, 12517, 12527, 12539, 12541,
  12547, 12553, 12569, 12577, 12583, 12589, 12601, 12611, 12613, 12619, 12637, 12641, 12647, 12653, 12659, 12671, 12689, 12697, 12703, 12713,
  12721, 12739, 12743, 12757, 12763, 12781, 12791, 12799, 12809, 12821, 12823, 12829, 12841, 12853, 12889, 12893, 12899, 12907, 12911, 12917,
  12919, 12923, 12941, 12953, 12959, 12967, 12973, 12979, 12983, 13001, 13003, 13007, 13009, 13033, 13037, 13043, 13049, 13063, 13093, 13099,
  13103, 13109, 13121, 13127, 13147, 13151, 13159, 13163, 13171, 13177, 13183, 13187, 13217, 13219, 13229, 13241, 13249, 13259, 13267, 13291,
  13297, 13309, 13313, 13327, 13331, 13337, 13339, 13367, 13381, 13397, 13399, 13411, 13417, 13421, 13441, 13451, 13457, 13463, 13469, 13477,
  13487, 13499, 13513, 13523, 13537, 13553, 13567, 13577, 13591, 13597, 13613, 13619, 13627, 13633, 13649, 13669, 13679, 13681, 13687, 13691,
  13693, 13697, 13709, 13711, 13721, 13723, 13729, 13751, 13757, 13759, 13763, 13781, 13789, 13799, 13807, 13829, 13831, 13841, 13859, 13873,
  13877, 13879, 13883, 13901, 13903, 13907, 13913, 13921, 13931, 13933, 13963, 13967, 13997, 13999, 14009, 14011, 14029, 14033, 14051, 14057,
  14071, 14081, 14083, 14087, 14107, 14143, 14149, 14153, 14159, 14173, 14177, 14197, 14207, 14221, 14243, 14249, 14251, 14281, 14293, 14303,
  14321, 14323, 14327, 14341, 14347, 14369, 14387, 14389, 14401, 14407, 14411, 14419, 14423, 14431, 14437, 14447, 14449, 14461, 14479, 14489,
  14503, 14519, 14533, 14537, 14543, 14549, 14551, 14557, 14561, 14563, 14591, 14593, 14621, 14627, 14629, 14633, 14639, 14653, 14657, 14669,
  14683, 14699, 14713, 14717, 14723, 14731, 14737, 14741, 14747, 14753
]

def ps_d7_2 : List ℕ := [
  14759, 14767, 14771, 14779, 14783, 14797, 14813, 14821, 14827, 14831, 14843, 14851, 14867, 14869, 14879, 14887, 14891, 14897, 14923, 14929,
  14939, 14947, 14951, 14957, 14969, 14983, 15013, 15017, 15031, 15053, 15061, 15073, 15077, 15083, 15091, 15101, 15107, 15121, 15131, 15137,
  15139, 15149, 15161, 15173, 15187, 15193, 15199, 15217, 15227, 15233, 15241, 15259, 15263, 15269, 15271, 15277, 15287, 15289, 15299, 15307,
  15313, 15319, 15329, 15331, 15349, 15359, 15361, 15373, 15377, 15383, 15391, 15401, 15413, 15427, 15439, 15443, 15451, 15461, 15467, 15473,
  15493, 15497, 15511, 15527, 15541, 15551, 15559, 15569, 15581, 15583, 15601, 15607, 15619, 15629, 15641, 15643, 15647, 15649, 15661, 15667,
  15671, 15679, 15683, 15727, 15731, 15733, 15737, 15739, 15749, 15761, 15767, 15773, 15787, 15791, 15797, 15803, 15809, 15817, 15823, 15859,
  15877, 15881, 15887, 15889, 15901, 15907, 15913, 15919, 15923, 15937, 15959, 15971, 15973, 15991, 16001, 16007, 16033, 16057, 16061, 16063,
  16067, 16069, 16073, 16087, 16091, 16097, 16103, 16111, 16127, 16139, 16141, 16183, 16187, 16189, 16193, 16217, 16223, 16229, 16231, 16249,
  16253, 16267, 16273, 16301, 16319, 16333, 16339, 16349, 16361, 16363, 16369, 16381
]

def ps_d6_0 : List ℕ := [
  16411, 16417, 16421, 16427, 16433, 16447, 16451, 16453, 16477, 16481, 16487, 16493, 16519, 16529, 16547, 16553, 16561, 16567, 16573, 16603,
  16607, 16619, 16631, 16633, 16649, 16651, 16657, 16661, 16673, 16691, 16693, 16699, 16703, 16729, 16741, 16747, 16759, 16763, 16787, 16811,
  16823, 16829, 16831, 16843, 16871, 16879, 16883, 16889
]

def primeBuckets : List (ℕ × List ℕ) := [
  (19, ps_d19_0),
  (18, ps_d18_0),
  (17, ps_d17_0),
  (16, ps_d16_0),
  (15, ps_d15_0),
  (14, ps_d14_0),
  (13, ps_d13_0),
  (12, ps_d12_0),
  (11, ps_d11_0),
  (10, ps_d10_0),
  (9, ps_d9_0),
  (8, ps_d8_0),
  (8, ps_d8_1),
  (7, ps_d7_0),
  (7, ps_d7_1),
  (7, ps_d7_2),
  (6, ps_d6_0)
]

def allOddPrimes : List ℕ :=
  primeBuckets.flatMap Prod.snd

def smallDivs : List ℕ := [3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127]

def isCand (p : ℕ) : Bool :=
  smallDivs.all (fun d => decide (p < d * d ∨ p % d ≠ 0))

def checkOddRange : ℕ → ℕ → List ℕ → Bool
  | 0, _, _ => true
  | n + 1, cur, ps =>
    if isCand cur then
      match ps with
      | [] => false
      | q :: qs => if q == cur then checkOddRange n (cur + 2) qs else false
    else
      checkOddRange n (cur + 2) ps

private lemma checkOddRange_sound :
    ∀ (n cur : ℕ) (ps : List ℕ), checkOddRange n cur ps = true →
      ∀ k < n, isCand (cur + 2 * k) = true → cur + 2 * k ∈ ps := by
  intro n
  induction n with
  | zero => intro _ _ _ k hk; omega
  | succ n ih =>
    intro cur ps hok k hk hc
    unfold checkOddRange at hok
    by_cases hcur : isCand cur = true
    · rw [if_pos hcur] at hok
      cases ps with
      | nil => simp at hok
      | cons q qs =>
        dsimp only at hok
        by_cases hq : q = cur
        · subst q
          simp only [beq_self_eq_true, ↓reduceIte] at hok
          cases k with
          | zero => simp
          | succ k' =>
            have hk' : k' < n := by omega
            have hrew : cur + 2 * (k' + 1) = (cur + 2) + 2 * k' := by ring
            rw [hrew] at hc ⊢
            exact List.mem_cons_of_mem _ (ih (cur + 2) qs hok k' hk' hc)
        · have hbeq : (q == cur) = false := beq_false_of_ne hq
          rw [hbeq] at hok; simp at hok
    · rw [if_neg hcur] at hok
      cases k with
      | zero => simp at hc; contradiction
      | succ k' =>
        have hk' : k' < n := by omega
        have hrew : cur + 2 * (k' + 1) = (cur + 2) + 2 * k' := by ring
        rw [hrew] at hc ⊢
        exact ih (cur + 2) ps hok k' hk' hc

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private lemma oddPrimes_scan : checkOddRange 8444 3 allOddPrimes = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private lemma buckets_width_ok :
    primeBuckets.all (fun bk => bk.2.all (fun p => decide (1048576 ≤ p * 2 ^ bk.1))) = true := by
  decide +kernel

private lemma smallDivs_ge_two : smallDivs.all (fun d => decide (2 ≤ d)) = true := by decide +kernel

private lemma buckets_complete :
    ∀ p ≤ 16889, p.Prime → p % 2 = 1 → ∃ bk ∈ primeBuckets, p ∈ bk.2 ∧ 1048576 ≤ p * 2 ^ bk.1 := by
  intro p hp hpr hodd
  have h3 : 3 ≤ p := by have := hpr.two_le; omega
  have hcand : isCand p = true := by
    unfold isCand
    rw [List.all_eq_true]
    intro d hd
    have hd2 : 2 ≤ d := of_decide_eq_true (List.all_eq_true.mp smallDivs_ge_two d hd)
    rw [decide_eq_true_eq]
    by_cases hlt : p < d * d
    · exact Or.inl hlt
    · right
      intro hmod
      have hdvd : d ∣ p := Nat.dvd_of_mod_eq_zero hmod
      have hd_lt : d < p := by nlinarith
      rcases hpr.eq_one_or_self_of_dvd d hdvd with rfl | rfl <;> omega
  set k := (p - 3) / 2
  have hk_lt : k < 8444 := by dsimp [k]; omega
  have hpk : 3 + 2 * k = p := by dsimp [k]; omega
  have hmem : p ∈ allOddPrimes := by
    rw [← hpk]
    exact checkOddRange_sound 8444 3 allOddPrimes oddPrimes_scan k hk_lt (by rwa [hpk])
  unfold allOddPrimes at hmem
  rw [List.mem_flatMap] at hmem
  rcases hmem with ⟨bk, hbk, hp_bk⟩
  have hbk_ok := List.all_eq_true.mp buckets_width_ok bk hbk
  have hwidth := of_decide_eq_true (List.all_eq_true.mp hbk_ok p hp_bk)
  exact ⟨bk, hbk, hp_bk, hwidth⟩

def runSeg (seg acc : ℕ) : Option ℕ :=
  let st := seg * 1048576
  let mask := sieveBuckets 1048576 primeBuckets st
  let popped := swarPop11 mask
  processPopped 9 st popped acc

private lemma runSeg_sound {seg acc acc' : ℕ} (hseg : seg < 136)
    (hinv : (acc : ℝ) / 1000000000 ≤ Chebyshev.theta ((2 * (seg * 1048576) : ℕ) : ℝ))
    (hrun : runSeg seg acc = some acc') :
    (acc' : ℝ) / 1000000000 ≤ Chebyshev.theta ((2 * ((seg + 1) * 1048576) : ℕ) : ℝ) ∧
      Covered (seg * 1048576) 1048576 := by
  set st := seg * 1048576
  set mask := sieveBuckets 1048576 primeBuckets st
  have hprime : ∀ i < 2048 * 2 ^ 9, mask.testBit i = false → (2 * (st + i) + 1).Prime := by
    intro i hi hbit
    exact unmarked_primeSeg buckets_complete (by omega)
      (by dsimp [st]; omega : 2 * (st + i) + 1 < (16889 + 1) ^ 2) hbit
  have hlanes : ∀ j < 2 ^ 9, lane 2048 (swarPop11 mask) j = population 2048 (mask >>> (j * 2048)) :=
    fun j hj => swarPop11_lane mask (by omega)
  obtain ⟨hinv', hcov⟩ := processPopped_sound 9 st mask (swarPop11 mask) acc acc' hprime hlanes hinv hrun
  have heq : st + 2048 * 2 ^ 9 = (seg + 1) * 1048576 := by dsimp [st]; omega
  rw [heq] at hinv'
  exact ⟨hinv', by simpa [st] using hcov⟩

private lemma covered_merge {a b c : ℕ} (h1 : Covered a b) (h2 : Covered (a + b) c) :
    Covered a (b + c) := by
  intro t ht1 ht2 hlo hhi
  rcases le_total t ((2 * (a + b) : ℕ) : ℝ) with hle | hge
  · exact h1 t ht1 ht2 hlo hle
  · exact h2 t ht1 ht2 hge (by simpa [Nat.add_assoc] using hhi)

private lemma covered_step (s0 k : ℕ) (h1 : Covered (s0 * 1048576) (k * 1048576))
    (h2 : Covered ((s0 + k) * 1048576) 1048576) : Covered (s0 * 1048576) ((k + 1) * 1048576) := by
  have h2' : Covered (s0 * 1048576 + k * 1048576) 1048576 := by simpa only [Nat.add_mul] using h2
  have h := covered_merge h1 h2'
  simpa only [Nat.add_mul, Nat.one_mul] using h

set_option maxRecDepth 200000 in
set_option maxHeartbeats 8000000 in
private def seg_76 : PLift (runSeg 76 159359349412495251 = some 161456511384061099) := ⟨by decide +kernel⟩
set_option maxRecDepth 200000 in
set_option maxHeartbeats 8000000 in
private def seg_77 : PLift (runSeg 77 161456511384061099 = some 163555702605453568) := ⟨by decide +kernel⟩
set_option maxRecDepth 200000 in
set_option maxHeartbeats 8000000 in
private def seg_78 : PLift (runSeg 78 163555702605453568 = some 165648634236485644) := ⟨by decide +kernel⟩
set_option maxRecDepth 200000 in
set_option maxHeartbeats 8000000 in
private def seg_79 : PLift (runSeg 79 165648634236485644 = some 167749006186592995) := ⟨by decide +kernel⟩
set_option maxRecDepth 200000 in
set_option maxHeartbeats 8000000 in
private def seg_80 : PLift (runSeg 80 167749006186592995 = some 169848435042493379) := ⟨by decide +kernel⟩
set_option maxRecDepth 200000 in
set_option maxHeartbeats 8000000 in
private def seg_81 : PLift (runSeg 81 169848435042493379 = some 171947354898774666) := ⟨by decide +kernel⟩
set_option maxRecDepth 200000 in
set_option maxHeartbeats 8000000 in
private def seg_82 : PLift (runSeg 82 171947354898774666 = some 174045879819680737) := ⟨by decide +kernel⟩
set_option maxRecDepth 200000 in
set_option maxHeartbeats 8000000 in
private def seg_83 : PLift (runSeg 83 174045879819680737 = some 176142434917797497) := ⟨by decide +kernel⟩
set_option maxRecDepth 200000 in
set_option maxHeartbeats 8000000 in
private def seg_84 : PLift (runSeg 84 176142434917797497 = some 178244065255613136) := ⟨by decide +kernel⟩
set_option maxRecDepth 200000 in
set_option maxHeartbeats 8000000 in
private def seg_85 : PLift (runSeg 85 178244065255613136 = some 180341295745110663) := ⟨by decide +kernel⟩
set_option maxRecDepth 200000 in
set_option maxHeartbeats 8000000 in
private def seg_86 : PLift (runSeg 86 180341295745110663 = some 182431269873449854) := ⟨by decide +kernel⟩
set_option maxRecDepth 200000 in
set_option maxHeartbeats 8000000 in
private def seg_87 : PLift (runSeg 87 182431269873449854 = some 184529433601014401) := ⟨by decide +kernel⟩
set_option maxRecDepth 200000 in
set_option maxHeartbeats 8000000 in
private def seg_88 : PLift (runSeg 88 184529433601014401 = some 186629019529857717) := ⟨by decide +kernel⟩
set_option maxRecDepth 200000 in
set_option maxHeartbeats 8000000 in
private def seg_89 : PLift (runSeg 89 186629019529857717 = some 188724376229651052) := ⟨by decide +kernel⟩
set_option maxRecDepth 200000 in
set_option maxHeartbeats 8000000 in
private def seg_90 : PLift (runSeg 90 188724376229651052 = some 190821868999115936) := ⟨by decide +kernel⟩
set_option maxRecDepth 200000 in
set_option maxHeartbeats 8000000 in
private def seg_91 : PLift (runSeg 91 190821868999115936 = some 192915173950401801) := ⟨by decide +kernel⟩
set_option maxRecDepth 200000 in
set_option maxHeartbeats 8000000 in
private def seg_92 : PLift (runSeg 92 192915173950401801 = some 195017208001444671) := ⟨by decide +kernel⟩
set_option maxRecDepth 200000 in
set_option maxHeartbeats 8000000 in
private def seg_93 : PLift (runSeg 93 195017208001444671 = some 197109426723548944) := ⟨by decide +kernel⟩
set_option maxRecDepth 200000 in
set_option maxHeartbeats 8000000 in
private def seg_94 : PLift (runSeg 94 197109426723548944 = some 199202408474453980) := ⟨by decide +kernel⟩
set_option maxRecDepth 200000 in
set_option maxHeartbeats 8000000 in
private def seg_95 : PLift (runSeg 95 199202408474453980 = some 201301721337548209) := ⟨by decide +kernel⟩
set_option maxRecDepth 200000 in
set_option maxHeartbeats 8000000 in
private def seg_96 : PLift (runSeg 96 201301721337548209 = some 203399308403028239) := ⟨by decide +kernel⟩
set_option maxRecDepth 200000 in
set_option maxHeartbeats 8000000 in
private def seg_97 : PLift (runSeg 97 203399308403028239 = some 205496531631893986) := ⟨by decide +kernel⟩
set_option maxRecDepth 200000 in
set_option maxHeartbeats 8000000 in
private def seg_98 : PLift (runSeg 98 205496531631893986 = some 207594660564893634) := ⟨by decide +kernel⟩
set_option maxRecDepth 200000 in
set_option maxHeartbeats 8000000 in
private def seg_99 : PLift (runSeg 99 207594660564893634 = some 209692630221558152) := ⟨by decide +kernel⟩
set_option maxRecDepth 200000 in
set_option maxHeartbeats 8000000 in
private def seg_100 : PLift (runSeg 100 209692630221558152 = some 211788318827130038) := ⟨by decide +kernel⟩
set_option maxRecDepth 200000 in
set_option maxHeartbeats 8000000 in
private def seg_101 : PLift (runSeg 101 211788318827130038 = some 213881750051325759) := ⟨by decide +kernel⟩
set_option maxRecDepth 200000 in
set_option maxHeartbeats 8000000 in
private def seg_102 : PLift (runSeg 102 213881750051325759 = some 215981850875060675) := ⟨by decide +kernel⟩
set_option maxRecDepth 200000 in
set_option maxHeartbeats 8000000 in
private def seg_103 : PLift (runSeg 103 215981850875060675 = some 218077137762109386) := ⟨by decide +kernel⟩
set_option maxRecDepth 200000 in
set_option maxHeartbeats 8000000 in
private def seg_104 : PLift (runSeg 104 218077137762109386 = some 220172568201520671) := ⟨by decide +kernel⟩
set_option maxRecDepth 200000 in
set_option maxHeartbeats 8000000 in
private def seg_105 : PLift (runSeg 105 220172568201520671 = some 222270629866203583) := ⟨by decide +kernel⟩
set_option maxRecDepth 200000 in
set_option maxHeartbeats 8000000 in
private def seg_106 : PLift (runSeg 106 222270629866203583 = some 224371851202052822) := ⟨by decide +kernel⟩
set_option maxRecDepth 200000 in
set_option maxHeartbeats 8000000 in
private def seg_107 : PLift (runSeg 107 224371851202052822 = some 226466012362226469) := ⟨by decide +kernel⟩
set_option maxRecDepth 200000 in
set_option maxHeartbeats 8000000 in
private def seg_108 : PLift (runSeg 108 226466012362226469 = some 228560618657947419) := ⟨by decide +kernel⟩
set_option maxRecDepth 200000 in
set_option maxHeartbeats 8000000 in
private def seg_109 : PLift (runSeg 109 228560618657947419 = some 230660474021602125) := ⟨by decide +kernel⟩
set_option maxRecDepth 200000 in
set_option maxHeartbeats 8000000 in
private def seg_110 : PLift (runSeg 110 230660474021602125 = some 232757136119318491) := ⟨by decide +kernel⟩
set_option maxRecDepth 200000 in
set_option maxHeartbeats 8000000 in
private def seg_111 : PLift (runSeg 111 232757136119318491 = some 234851556964047670) := ⟨by decide +kernel⟩
set_option maxRecDepth 200000 in
set_option maxHeartbeats 8000000 in
private def seg_112 : PLift (runSeg 112 234851556964047670 = some 236951472780159590) := ⟨by decide +kernel⟩
set_option maxRecDepth 200000 in
set_option maxHeartbeats 8000000 in
private def seg_113 : PLift (runSeg 113 236951472780159590 = some 239051266069010079) := ⟨by decide +kernel⟩
set_option maxRecDepth 200000 in
set_option maxHeartbeats 8000000 in
private def seg_114 : PLift (runSeg 114 239051266069010079 = some 241151623087495157) := ⟨by decide +kernel⟩
set_option maxRecDepth 200000 in
set_option maxHeartbeats 8000000 in
private def seg_115 : PLift (runSeg 115 241151623087495157 = some 243244542398731363) := ⟨by decide +kernel⟩
set_option maxRecDepth 200000 in
set_option maxHeartbeats 8000000 in
private def seg_116 : PLift (runSeg 116 243244542398731363 = some 245345150168479434) := ⟨by decide +kernel⟩
set_option maxRecDepth 200000 in
set_option maxHeartbeats 8000000 in
private def seg_117 : PLift (runSeg 117 245345150168479434 = some 247439569662228229) := ⟨by decide +kernel⟩
set_option maxRecDepth 200000 in
set_option maxHeartbeats 8000000 in
private def seg_118 : PLift (runSeg 118 247439569662228229 = some 249538109402784742) := ⟨by decide +kernel⟩
set_option maxRecDepth 200000 in
set_option maxHeartbeats 8000000 in
private def seg_119 : PLift (runSeg 119 249538109402784742 = some 251636858102685356) := ⟨by decide +kernel⟩
set_option maxRecDepth 200000 in
set_option maxHeartbeats 8000000 in
private def seg_120 : PLift (runSeg 120 251636858102685356 = some 253730118994841739) := ⟨by decide +kernel⟩
set_option maxRecDepth 200000 in
set_option maxHeartbeats 8000000 in
private def seg_121 : PLift (runSeg 121 253730118994841739 = some 255830807593131836) := ⟨by decide +kernel⟩
set_option maxRecDepth 200000 in
set_option maxHeartbeats 8000000 in
private def seg_122 : PLift (runSeg 122 255830807593131836 = some 257925775146537953) := ⟨by decide +kernel⟩
set_option maxRecDepth 200000 in
set_option maxHeartbeats 8000000 in
private def seg_123 : PLift (runSeg 123 257925775146537953 = some 260022077931156440) := ⟨by decide +kernel⟩
set_option maxRecDepth 200000 in
set_option maxHeartbeats 8000000 in
private def seg_124 : PLift (runSeg 124 260022077931156440 = some 262122016179996481) := ⟨by decide +kernel⟩
set_option maxRecDepth 200000 in
set_option maxHeartbeats 8000000 in
private def seg_125 : PLift (runSeg 125 262122016179996481 = some 264215501987259087) := ⟨by decide +kernel⟩
set_option maxRecDepth 200000 in
set_option maxHeartbeats 8000000 in
private def seg_126 : PLift (runSeg 126 264215501987259087 = some 266316527026374141) := ⟨by decide +kernel⟩
set_option maxRecDepth 200000 in
set_option maxHeartbeats 8000000 in
private def seg_127 : PLift (runSeg 127 266316527026374141 = some 268408985341896066) := ⟨by decide +kernel⟩
set_option maxRecDepth 200000 in
set_option maxHeartbeats 8000000 in
private def seg_128 : PLift (runSeg 128 268408985341896066 = some 270504996586832746) := ⟨by decide +kernel⟩
set_option maxRecDepth 200000 in
set_option maxHeartbeats 8000000 in
private def seg_129 : PLift (runSeg 129 270504996586832746 = some 272601282900263042) := ⟨by decide +kernel⟩
set_option maxRecDepth 200000 in
set_option maxHeartbeats 8000000 in
private def seg_130 : PLift (runSeg 130 272601282900263042 = some 274700439476212156) := ⟨by decide +kernel⟩
set_option maxRecDepth 200000 in
set_option maxHeartbeats 8000000 in
private def seg_131 : PLift (runSeg 131 274700439476212156 = some 276798165961069665) := ⟨by decide +kernel⟩
set_option maxRecDepth 200000 in
set_option maxHeartbeats 8000000 in
private def seg_132 : PLift (runSeg 132 276798165961069665 = some 278893015084070507) := ⟨by decide +kernel⟩
set_option maxRecDepth 200000 in
set_option maxHeartbeats 8000000 in
private def seg_133 : PLift (runSeg 133 278893015084070507 = some 280991981088854993) := ⟨by decide +kernel⟩
set_option maxRecDepth 200000 in
set_option maxHeartbeats 8000000 in
private def seg_134 : PLift (runSeg 134 280991981088854993 = some 283089670382963824) := ⟨by decide +kernel⟩
set_option maxRecDepth 200000 in
set_option maxHeartbeats 8000000 in
private def seg_135 : PLift (runSeg 135 283089670382963824 = some 285181170103017769) := ⟨by decide +kernel⟩

theorem main_proof : OMA.R_Firoozbakht_firoozbakht_conjecture_consequence_R2_H1_R2_H2_R1.H2 := by
  intro hinv_in
  have hinv_init : ((159359349412495251 : ℕ) : ℝ) / 1000000000 ≤ Chebyshev.theta ((2 * (76 * 1048576) : ℕ) : ℝ) := by
    rw [show 2 * (76 * 1048576) = 159383552 by decide]
    push_cast
    exact hinv_in
  obtain ⟨hinv_77, hc_76⟩ := runSeg_sound (by omega : 76 < 136) hinv_init seg_76.down
  obtain ⟨hinv_78, hc_77⟩ := runSeg_sound (by omega : 77 < 136) hinv_77 seg_77.down
  obtain ⟨hinv_79, hc_78⟩ := runSeg_sound (by omega : 78 < 136) hinv_78 seg_78.down
  obtain ⟨hinv_80, hc_79⟩ := runSeg_sound (by omega : 79 < 136) hinv_79 seg_79.down
  obtain ⟨hinv_81, hc_80⟩ := runSeg_sound (by omega : 80 < 136) hinv_80 seg_80.down
  obtain ⟨hinv_82, hc_81⟩ := runSeg_sound (by omega : 81 < 136) hinv_81 seg_81.down
  obtain ⟨hinv_83, hc_82⟩ := runSeg_sound (by omega : 82 < 136) hinv_82 seg_82.down
  obtain ⟨hinv_84, hc_83⟩ := runSeg_sound (by omega : 83 < 136) hinv_83 seg_83.down
  obtain ⟨hinv_85, hc_84⟩ := runSeg_sound (by omega : 84 < 136) hinv_84 seg_84.down
  obtain ⟨hinv_86, hc_85⟩ := runSeg_sound (by omega : 85 < 136) hinv_85 seg_85.down
  obtain ⟨hinv_87, hc_86⟩ := runSeg_sound (by omega : 86 < 136) hinv_86 seg_86.down
  obtain ⟨hinv_88, hc_87⟩ := runSeg_sound (by omega : 87 < 136) hinv_87 seg_87.down
  obtain ⟨hinv_89, hc_88⟩ := runSeg_sound (by omega : 88 < 136) hinv_88 seg_88.down
  obtain ⟨hinv_90, hc_89⟩ := runSeg_sound (by omega : 89 < 136) hinv_89 seg_89.down
  obtain ⟨hinv_91, hc_90⟩ := runSeg_sound (by omega : 90 < 136) hinv_90 seg_90.down
  obtain ⟨hinv_92, hc_91⟩ := runSeg_sound (by omega : 91 < 136) hinv_91 seg_91.down
  obtain ⟨hinv_93, hc_92⟩ := runSeg_sound (by omega : 92 < 136) hinv_92 seg_92.down
  obtain ⟨hinv_94, hc_93⟩ := runSeg_sound (by omega : 93 < 136) hinv_93 seg_93.down
  obtain ⟨hinv_95, hc_94⟩ := runSeg_sound (by omega : 94 < 136) hinv_94 seg_94.down
  obtain ⟨hinv_96, hc_95⟩ := runSeg_sound (by omega : 95 < 136) hinv_95 seg_95.down
  obtain ⟨hinv_97, hc_96⟩ := runSeg_sound (by omega : 96 < 136) hinv_96 seg_96.down
  obtain ⟨hinv_98, hc_97⟩ := runSeg_sound (by omega : 97 < 136) hinv_97 seg_97.down
  obtain ⟨hinv_99, hc_98⟩ := runSeg_sound (by omega : 98 < 136) hinv_98 seg_98.down
  obtain ⟨hinv_100, hc_99⟩ := runSeg_sound (by omega : 99 < 136) hinv_99 seg_99.down
  obtain ⟨hinv_101, hc_100⟩ := runSeg_sound (by omega : 100 < 136) hinv_100 seg_100.down
  obtain ⟨hinv_102, hc_101⟩ := runSeg_sound (by omega : 101 < 136) hinv_101 seg_101.down
  obtain ⟨hinv_103, hc_102⟩ := runSeg_sound (by omega : 102 < 136) hinv_102 seg_102.down
  obtain ⟨hinv_104, hc_103⟩ := runSeg_sound (by omega : 103 < 136) hinv_103 seg_103.down
  obtain ⟨hinv_105, hc_104⟩ := runSeg_sound (by omega : 104 < 136) hinv_104 seg_104.down
  obtain ⟨hinv_106, hc_105⟩ := runSeg_sound (by omega : 105 < 136) hinv_105 seg_105.down
  obtain ⟨hinv_107, hc_106⟩ := runSeg_sound (by omega : 106 < 136) hinv_106 seg_106.down
  obtain ⟨hinv_108, hc_107⟩ := runSeg_sound (by omega : 107 < 136) hinv_107 seg_107.down
  obtain ⟨hinv_109, hc_108⟩ := runSeg_sound (by omega : 108 < 136) hinv_108 seg_108.down
  obtain ⟨hinv_110, hc_109⟩ := runSeg_sound (by omega : 109 < 136) hinv_109 seg_109.down
  obtain ⟨hinv_111, hc_110⟩ := runSeg_sound (by omega : 110 < 136) hinv_110 seg_110.down
  obtain ⟨hinv_112, hc_111⟩ := runSeg_sound (by omega : 111 < 136) hinv_111 seg_111.down
  obtain ⟨hinv_113, hc_112⟩ := runSeg_sound (by omega : 112 < 136) hinv_112 seg_112.down
  obtain ⟨hinv_114, hc_113⟩ := runSeg_sound (by omega : 113 < 136) hinv_113 seg_113.down
  obtain ⟨hinv_115, hc_114⟩ := runSeg_sound (by omega : 114 < 136) hinv_114 seg_114.down
  obtain ⟨hinv_116, hc_115⟩ := runSeg_sound (by omega : 115 < 136) hinv_115 seg_115.down
  obtain ⟨hinv_117, hc_116⟩ := runSeg_sound (by omega : 116 < 136) hinv_116 seg_116.down
  obtain ⟨hinv_118, hc_117⟩ := runSeg_sound (by omega : 117 < 136) hinv_117 seg_117.down
  obtain ⟨hinv_119, hc_118⟩ := runSeg_sound (by omega : 118 < 136) hinv_118 seg_118.down
  obtain ⟨hinv_120, hc_119⟩ := runSeg_sound (by omega : 119 < 136) hinv_119 seg_119.down
  obtain ⟨hinv_121, hc_120⟩ := runSeg_sound (by omega : 120 < 136) hinv_120 seg_120.down
  obtain ⟨hinv_122, hc_121⟩ := runSeg_sound (by omega : 121 < 136) hinv_121 seg_121.down
  obtain ⟨hinv_123, hc_122⟩ := runSeg_sound (by omega : 122 < 136) hinv_122 seg_122.down
  obtain ⟨hinv_124, hc_123⟩ := runSeg_sound (by omega : 123 < 136) hinv_123 seg_123.down
  obtain ⟨hinv_125, hc_124⟩ := runSeg_sound (by omega : 124 < 136) hinv_124 seg_124.down
  obtain ⟨hinv_126, hc_125⟩ := runSeg_sound (by omega : 125 < 136) hinv_125 seg_125.down
  obtain ⟨hinv_127, hc_126⟩ := runSeg_sound (by omega : 126 < 136) hinv_126 seg_126.down
  obtain ⟨hinv_128, hc_127⟩ := runSeg_sound (by omega : 127 < 136) hinv_127 seg_127.down
  obtain ⟨hinv_129, hc_128⟩ := runSeg_sound (by omega : 128 < 136) hinv_128 seg_128.down
  obtain ⟨hinv_130, hc_129⟩ := runSeg_sound (by omega : 129 < 136) hinv_129 seg_129.down
  obtain ⟨hinv_131, hc_130⟩ := runSeg_sound (by omega : 130 < 136) hinv_130 seg_130.down
  obtain ⟨hinv_132, hc_131⟩ := runSeg_sound (by omega : 131 < 136) hinv_131 seg_131.down
  obtain ⟨hinv_133, hc_132⟩ := runSeg_sound (by omega : 132 < 136) hinv_132 seg_132.down
  obtain ⟨hinv_134, hc_133⟩ := runSeg_sound (by omega : 133 < 136) hinv_133 seg_133.down
  obtain ⟨hinv_135, hc_134⟩ := runSeg_sound (by omega : 134 < 136) hinv_134 seg_134.down
  obtain ⟨hinv_136, hc_135⟩ := runSeg_sound (by omega : 135 < 136) hinv_135 seg_135.down
  have hcov_77 : Covered (76 * 1048576) (1 * 1048576) := by simpa using hc_76
  have hcov_78 : Covered (76 * 1048576) (2 * 1048576) := covered_step 76 1 hcov_77 hc_77
  have hcov_79 : Covered (76 * 1048576) (3 * 1048576) := covered_step 76 2 hcov_78 hc_78
  have hcov_80 : Covered (76 * 1048576) (4 * 1048576) := covered_step 76 3 hcov_79 hc_79
  have hcov_81 : Covered (76 * 1048576) (5 * 1048576) := covered_step 76 4 hcov_80 hc_80
  have hcov_82 : Covered (76 * 1048576) (6 * 1048576) := covered_step 76 5 hcov_81 hc_81
  have hcov_83 : Covered (76 * 1048576) (7 * 1048576) := covered_step 76 6 hcov_82 hc_82
  have hcov_84 : Covered (76 * 1048576) (8 * 1048576) := covered_step 76 7 hcov_83 hc_83
  have hcov_85 : Covered (76 * 1048576) (9 * 1048576) := covered_step 76 8 hcov_84 hc_84
  have hcov_86 : Covered (76 * 1048576) (10 * 1048576) := covered_step 76 9 hcov_85 hc_85
  have hcov_87 : Covered (76 * 1048576) (11 * 1048576) := covered_step 76 10 hcov_86 hc_86
  have hcov_88 : Covered (76 * 1048576) (12 * 1048576) := covered_step 76 11 hcov_87 hc_87
  have hcov_89 : Covered (76 * 1048576) (13 * 1048576) := covered_step 76 12 hcov_88 hc_88
  have hcov_90 : Covered (76 * 1048576) (14 * 1048576) := covered_step 76 13 hcov_89 hc_89
  have hcov_91 : Covered (76 * 1048576) (15 * 1048576) := covered_step 76 14 hcov_90 hc_90
  have hcov_92 : Covered (76 * 1048576) (16 * 1048576) := covered_step 76 15 hcov_91 hc_91
  have hcov_93 : Covered (76 * 1048576) (17 * 1048576) := covered_step 76 16 hcov_92 hc_92
  have hcov_94 : Covered (76 * 1048576) (18 * 1048576) := covered_step 76 17 hcov_93 hc_93
  have hcov_95 : Covered (76 * 1048576) (19 * 1048576) := covered_step 76 18 hcov_94 hc_94
  have hcov_96 : Covered (76 * 1048576) (20 * 1048576) := covered_step 76 19 hcov_95 hc_95
  have hcov_97 : Covered (76 * 1048576) (21 * 1048576) := covered_step 76 20 hcov_96 hc_96
  have hcov_98 : Covered (76 * 1048576) (22 * 1048576) := covered_step 76 21 hcov_97 hc_97
  have hcov_99 : Covered (76 * 1048576) (23 * 1048576) := covered_step 76 22 hcov_98 hc_98
  have hcov_100 : Covered (76 * 1048576) (24 * 1048576) := covered_step 76 23 hcov_99 hc_99
  have hcov_101 : Covered (76 * 1048576) (25 * 1048576) := covered_step 76 24 hcov_100 hc_100
  have hcov_102 : Covered (76 * 1048576) (26 * 1048576) := covered_step 76 25 hcov_101 hc_101
  have hcov_103 : Covered (76 * 1048576) (27 * 1048576) := covered_step 76 26 hcov_102 hc_102
  have hcov_104 : Covered (76 * 1048576) (28 * 1048576) := covered_step 76 27 hcov_103 hc_103
  have hcov_105 : Covered (76 * 1048576) (29 * 1048576) := covered_step 76 28 hcov_104 hc_104
  have hcov_106 : Covered (76 * 1048576) (30 * 1048576) := covered_step 76 29 hcov_105 hc_105
  have hcov_107 : Covered (76 * 1048576) (31 * 1048576) := covered_step 76 30 hcov_106 hc_106
  have hcov_108 : Covered (76 * 1048576) (32 * 1048576) := covered_step 76 31 hcov_107 hc_107
  have hcov_109 : Covered (76 * 1048576) (33 * 1048576) := covered_step 76 32 hcov_108 hc_108
  have hcov_110 : Covered (76 * 1048576) (34 * 1048576) := covered_step 76 33 hcov_109 hc_109
  have hcov_111 : Covered (76 * 1048576) (35 * 1048576) := covered_step 76 34 hcov_110 hc_110
  have hcov_112 : Covered (76 * 1048576) (36 * 1048576) := covered_step 76 35 hcov_111 hc_111
  have hcov_113 : Covered (76 * 1048576) (37 * 1048576) := covered_step 76 36 hcov_112 hc_112
  have hcov_114 : Covered (76 * 1048576) (38 * 1048576) := covered_step 76 37 hcov_113 hc_113
  have hcov_115 : Covered (76 * 1048576) (39 * 1048576) := covered_step 76 38 hcov_114 hc_114
  have hcov_116 : Covered (76 * 1048576) (40 * 1048576) := covered_step 76 39 hcov_115 hc_115
  have hcov_117 : Covered (76 * 1048576) (41 * 1048576) := covered_step 76 40 hcov_116 hc_116
  have hcov_118 : Covered (76 * 1048576) (42 * 1048576) := covered_step 76 41 hcov_117 hc_117
  have hcov_119 : Covered (76 * 1048576) (43 * 1048576) := covered_step 76 42 hcov_118 hc_118
  have hcov_120 : Covered (76 * 1048576) (44 * 1048576) := covered_step 76 43 hcov_119 hc_119
  have hcov_121 : Covered (76 * 1048576) (45 * 1048576) := covered_step 76 44 hcov_120 hc_120
  have hcov_122 : Covered (76 * 1048576) (46 * 1048576) := covered_step 76 45 hcov_121 hc_121
  have hcov_123 : Covered (76 * 1048576) (47 * 1048576) := covered_step 76 46 hcov_122 hc_122
  have hcov_124 : Covered (76 * 1048576) (48 * 1048576) := covered_step 76 47 hcov_123 hc_123
  have hcov_125 : Covered (76 * 1048576) (49 * 1048576) := covered_step 76 48 hcov_124 hc_124
  have hcov_126 : Covered (76 * 1048576) (50 * 1048576) := covered_step 76 49 hcov_125 hc_125
  have hcov_127 : Covered (76 * 1048576) (51 * 1048576) := covered_step 76 50 hcov_126 hc_126
  have hcov_128 : Covered (76 * 1048576) (52 * 1048576) := covered_step 76 51 hcov_127 hc_127
  have hcov_129 : Covered (76 * 1048576) (53 * 1048576) := covered_step 76 52 hcov_128 hc_128
  have hcov_130 : Covered (76 * 1048576) (54 * 1048576) := covered_step 76 53 hcov_129 hc_129
  have hcov_131 : Covered (76 * 1048576) (55 * 1048576) := covered_step 76 54 hcov_130 hc_130
  have hcov_132 : Covered (76 * 1048576) (56 * 1048576) := covered_step 76 55 hcov_131 hc_131
  have hcov_133 : Covered (76 * 1048576) (57 * 1048576) := covered_step 76 56 hcov_132 hc_132
  have hcov_134 : Covered (76 * 1048576) (58 * 1048576) := covered_step 76 57 hcov_133 hc_133
  have hcov_135 : Covered (76 * 1048576) (59 * 1048576) := covered_step 76 58 hcov_134 hc_134
  have hcov_136 : Covered (76 * 1048576) (60 * 1048576) := covered_step 76 59 hcov_135 hc_135
  refine ⟨?_, ?_⟩
  · rw [show 2 * (136 * 1048576) = 285212672 by decide] at hinv_136
    push_cast at hinv_136
    exact hinv_136
  · intro t ht1 ht2
    exact hcov_136 t (by linarith) (by linarith) (by norm_num; linarith) (by norm_num; linarith)

end OMA.P_Firoozbakht_firoozbakht_conjecture_consequence_R2_H1_R2_H2_R1_H2

theorem OMA.solution : OMA.R_Firoozbakht_firoozbakht_conjecture_consequence_R2_H1_R2_H2_R1.H2 :=
  OMA.P_Firoozbakht_firoozbakht_conjecture_consequence_R2_H1_R2_H2_R1_H2.main_proof

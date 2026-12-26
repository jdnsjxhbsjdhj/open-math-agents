import OMAReductions.R_Firoozbakht_firoozbakht_conjecture_consequence_R2_H1_R2
import Mathlib

-- Proof of Firoozbakht.firoozbakht_conjecture_consequence.R2.H1.R2.H1
-- Credit: @bigdegenenergy

/-!
Verified proof of `∀ t : ℝ, 1772201 ≤ t → t ≤ 10000000 → t - 10 * t / (Real.log t) ^ 3 ≤ Chebyshev.theta t`
via a segmented bitmask Eratosthenes sieve (20 segments of 262144 odd numbers = 524288 integers each,
covering `[0, 10485760]`) combined with certified integer rational bounds `logLower` and `logUpper`.
-/

namespace OMA.P_Firoozbakht_firoozbakht_conjecture_consequence_R2_H1_R2_H1

open Real

abbrev Bit (word i : ℕ) := word.testBit i = true

def repeatMarks (p : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 0
  | d + 1, k =>
    if k = 0 then 0 else
      let h := k / 2
      let lower := repeatMarks p d h
      let upper := lower <<< (p * h)
      let extra := if k % 2 = 1 then 1 <<< (p * (2 * h)) else 0
      lower ||| (upper ||| extra)

private lemma or_bit {a b i : ℕ} : Bit (a ||| b) i ↔ Bit a i ∨ Bit b i := by
  simp [Bit]

private lemma shift_bit {a s i : ℕ} : Bit (a <<< s) i ↔ s ≤ i ∧ Bit a (i - s) := by
  simp [Bit]

private lemma one_mark {s i : ℕ} : Bit (1 <<< s) i ↔ i = s := by
  rw [shift_bit]
  by_cases h : s ≤ i
  · simp only [h, true_and, Bit, Nat.testBit_one_eq_true_iff_self_eq_zero]
    omega
  · simp [h]
    omega

private lemma repeatMarks_bit (p d k i : ℕ) (hk : k < 2 ^ d) :
    Bit (repeatMarks p d k) i ↔ ∃ j < k, i = p * j := by
  induction d generalizing k i with
  | zero =>
    have : k = 0 := by simpa using hk
    subst k
    simp [Bit, repeatMarks]
  | succ d ih =>
    by_cases hz : k = 0
    · subst k; simp [repeatMarks, Bit]
    rw [repeatMarks, if_neg hz]
    dsimp only
    have hd : k / 2 < 2 ^ d := by rw [Nat.pow_succ] at hk; omega
    rw [or_bit, or_bit, shift_bit, ih (k / 2) i hd, ih (k / 2) (i - p * (k / 2)) hd]
    constructor
    · rintro (⟨j, hj, eq⟩ | ⟨hle, j, hj, hq⟩ | tail)
      · exact ⟨j, by omega, eq⟩
      · refine ⟨k / 2 + j, by omega, ?_⟩
        rw [Nat.mul_add]
        omega
      · by_cases h : k % 2 = 1
        · rw [if_pos h, one_mark] at tail
          exact ⟨2 * (k / 2), by omega, tail⟩
        · rw [if_neg h] at tail
          simp [Bit] at tail
    · rintro ⟨j, hj, rfl⟩
      by_cases hj' : j < k / 2
      · exact Or.inl ⟨j, hj', rfl⟩
      · right
        by_cases hhigh : j < 2 * (k / 2)
        · left
          exact ⟨Nat.mul_le_mul_left p (by omega), j - k / 2, by omega,
            (Nat.mul_sub p j (k / 2)).symm⟩
        · right
          have h0 : k % 2 = 1 := by omega
          have h1 : j = 2 * (k / 2) := by omega
          rw [if_pos h0, one_mark, h1]

def primeMarksSeg (p depth width start : ℕ) : ℕ :=
  let i0 := p * p / 2
  let s := if start ≤ i0 then i0 - start else (p - (start - i0) % p) % p
  if s < width then
    repeatMarks p depth (1 + (width - 1 - s) / p) <<< s
  else 0

def compositeSeg (ps : List ℕ) (depth width start : ℕ) : ℕ :=
  ps.foldr (fun p mask => primeMarksSeg p depth width start ||| mask) (if start = 0 then 1 else 0)

private lemma markSeg_contains {p depth width start i j : ℕ} (hp : 0 < p)
    (hw : width < 2 ^ depth) (hi : i < width) (hj : start + i = p * p / 2 + p * j) :
    Bit (primeMarksSeg p depth width start) i := by
  let i0 := p * p / 2
  let s := if start ≤ i0 then i0 - start else (p - (start - i0) % p) % p
  have hrep : ∃ k : ℕ, i = s + p * k := by
    by_cases hle : start ≤ i0
    · refine ⟨j, ?_⟩
      dsimp [s, i0] at *
      rw [if_pos hle]
      omega
    · have hgt : i0 < start := by omega
      have hs_eq : s = (p - (start - i0) % p) % p := by
        dsimp [s]; rw [if_neg hle]
      set r := (start - i0) % p
      set q := (start - i0) / p
      have hdm : p * q + r = start - i0 := Nat.div_add_mod (start - i0) p
      have hrlt : r < p := Nat.mod_lt _ hp
      have hsum : p * q + r + i = p * j := by omega
      by_cases hr0 : r = 0
      · have hs0 : s = 0 := by rw [hs_eq, hr0, Nat.sub_zero, Nat.mod_self]
        have hqj : q ≤ j := by
          have : p * q ≤ p * j := by omega
          exact Nat.le_of_mul_le_mul_left this hp
        refine ⟨j - q, ?_⟩
        rw [hs0, zero_add, Nat.mul_sub]
        omega
      · have hsr : s = p - r := by
          rw [hs_eq]
          exact Nat.mod_eq_of_lt (by omega)
        have hqlt : q < j := by
          have : p * q < p * j := by omega
          exact Nat.lt_of_mul_lt_mul_left this
        refine ⟨j - q - 1, ?_⟩
        rw [hsr]
        have hmul : p * (j - q - 1) + p * q + p = p * j := by
          calc p * (j - q - 1) + p * q + p = p * (j - q - 1 + q + 1) := by ring
            _ = p * j := by congr 1; omega
        omega
  rcases hrep with ⟨k, hik⟩
  have hs : s < width := by omega
  have hcount : k < 1 + (width - 1 - s) / p := by
    have hm : k * p ≤ width - 1 - s := by rw [Nat.mul_comm]; omega
    have hdiv := (Nat.le_div_iff_mul_le hp).mpr hm
    omega
  have hdepth : 1 + (width - 1 - s) / p < 2 ^ depth := by
    have hd := Nat.div_le_self (width - 1 - s) p
    omega
  unfold primeMarksSeg
  dsimp only
  change Bit (if s < width then repeatMarks p depth (1 + (width - 1 - s) / p) <<< s else 0) i
  rw [if_pos hs, shift_bit]
  refine ⟨by omega, (repeatMarks_bit p depth _ _ hdepth).mpr ⟨k, hcount, ?_⟩⟩
  omega

private lemma markedSeg_if_mem {ps : List ℕ} {p depth width start i : ℕ}
    (hp : p ∈ ps) (hm : Bit (primeMarksSeg p depth width start) i) :
    Bit (compositeSeg ps depth width start) i := by
  induction ps with
  | nil => simp at hp
  | cons q ps ih =>
    change Bit (primeMarksSeg q depth width start ||| compositeSeg ps depth width start) i
    rw [or_bit]
    rcases List.mem_cons.mp hp with rfl | h
    · exact Or.inl hm
    · exact Or.inr (ih h)

private lemma unit_markedSeg (ps : List ℕ) (depth width : ℕ) :
    Bit (compositeSeg ps depth width 0) 0 := by
  induction ps with
  | nil => simp [compositeSeg, Bit]
  | cons p ps ih =>
    change Bit (primeMarksSeg p depth width 0 ||| compositeSeg ps depth width 0) 0
    exact or_bit.mpr (Or.inr ih)

private lemma unmarked_primeSeg {ps : List ℕ} {bound depth width start i : ℕ}
    (complete : ∀ p ≤ bound, p.Prime → p % 2 = 1 → p ∈ ps)
    (hwidth : width < 2 ^ depth) (hi : i < width)
    (hxbound : 2 * (start + i) + 1 < (bound + 1) ^ 2)
    (hx : (compositeSeg ps depth width start).testBit i = false) :
    (2 * (start + i) + 1).Prime := by
  let x := 2 * (start + i) + 1
  have hpos : 0 < x := by dsimp [x]; omega
  have hn : x ≠ 1 := by
    intro eq
    have hst : start = 0 := by dsimp [x] at eq; omega
    have hi0 : i = 0 := by dsimp [x] at eq; omega
    subst hst hi0
    have hu := unit_markedSeg ps depth width
    change (compositeSeg ps depth width 0).testBit 0 = true at hu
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
  have hh := markedSeg_if_mem (complete p hsmall hprime hop) (markSeg_contains hp hwidth hi hline)
  change (compositeSeg ps depth width start).testBit i = true at hh
  rw [hx] at hh
  contradiction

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

private lemma pop_crop (width word : ℕ) :
    population width (word % (1 <<< width)) = population width word := by
  unfold population
  apply Finset.sum_congr rfl
  intro i hi
  rw [Nat.shiftLeft_eq, Nat.one_mul, Nat.testBit_mod_two_pow]
  simp [Finset.mem_range.mp hi]

private def octet (word : ℕ) : ℕ :=
  (0x8776766576656554766565546554544376656554655454436554544354434332766565546554544365545443544343326554544354434332544343324332322176656554655454436554544354434332655454435443433254434332433232216554544354434332544343324332322154434332433232214332322132212110 >>> (4 * (word % 256))) % 16

set_option maxRecDepth 30000 in
private lemma octet_table : ∀ i : Fin 256, octet i.val = population 8 i.val := by decide +kernel

private lemma octet_exact (word : ℕ) : octet word = population 8 word := by
  have ht := octet_table ⟨word % 256, Nat.mod_lt _ (by decide)⟩
  have hl : octet (word % 256) = octet word := by simp [octet]
  rw [hl] at ht
  exact ht.trans (pop_crop 8 word)

private def pop32 (word : ℕ) : ℕ :=
  octet word + (octet (word >>> 8) + (octet (word >>> 16) + octet (word >>> 24)))

private lemma pop32_exact (word : ℕ) : pop32 word = population 32 word := by
  rw [show (32 : ℕ) = 8 + (8 + (8 + 8)) by decide, pop_divide 8 24, pop_divide 8 16, pop_divide 8 8]
  simp only [pop32, octet_exact, ← Nat.shiftRight_add]

private def blkWidth (n : ℕ) : ℕ := 32 * 2 ^ n

private lemma double_blkWidth (n : ℕ) : blkWidth (n + 1) = blkWidth n + blkWidth n := by
  simp [blkWidth, Nat.pow_succ, Nat.mul_two, Nat.mul_add]

private lemma pop_full (n : ℕ) : population n ((1 <<< n) - 1) = n := by
  unfold population
  calc
    _ = ∑ _i ∈ Finset.range n, (1 : ℕ) := by
      apply Finset.sum_congr rfl
      intro i hi
      rw [Nat.shiftLeft_eq, Nat.one_mul, Nat.testBit_two_pow_sub_one]
      simp [Finset.mem_range.mp hi]
    _ = n := by simp

def countBlock : ℕ → ℕ → ℕ
  | 0, word =>
    if word = 0 then 0
    else if word = (1 <<< blkWidth 0) - 1 then blkWidth 0
    else pop32 word
  | step + 1, word =>
    if word = 0 then 0
    else if word = (1 <<< blkWidth (step + 1)) - 1 then blkWidth (step + 1)
    else
      let half := blkWidth step
      countBlock step (word % (1 <<< half)) + countBlock step (word >>> half)

private lemma countBlock_exact (depth word : ℕ) :
    countBlock depth word = population (blkWidth depth) word := by
  induction depth generalizing word with
  | zero =>
    by_cases h0 : word = 0
    · subst word; simp [countBlock, population]
    · by_cases hf : word = (1 <<< blkWidth 0) - 1
      · rw [countBlock, if_neg h0, if_pos hf, hf, pop_full]
      · rw [countBlock, if_neg h0, if_neg hf]
        exact pop32_exact word
  | succ depth ih =>
    by_cases h0 : word = 0
    · subst word; simp [countBlock, population]
    · by_cases hf : word = (1 <<< blkWidth (depth + 1)) - 1
      · rw [countBlock, if_neg h0, if_pos hf, hf, pop_full]
      · rw [countBlock, if_neg h0, if_neg hf]
        dsimp only
        rw [ih, ih, double_blkWidth, pop_divide, pop_crop]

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

private lemma card_false_eq (word : ℕ) :
    ((Finset.range 512).filter (fun i => word.testBit i = false)).card =
      512 - countBlock 4 word := by
  have h1 : countBlock 4 word = ((Finset.range 512).filter (fun i => word.testBit i = true)).card := by
    rw [countBlock_exact, show blkWidth 4 = 512 by decide, pop_card_eq]
  have hdisj : Disjoint ((Finset.range 512).filter (fun i => word.testBit i = false))
      ((Finset.range 512).filter (fun i => word.testBit i = true)) := by
    rw [Finset.disjoint_left]
    intro i hi1 hi2
    simp only [Finset.mem_filter] at hi1 hi2
    rw [hi1.2] at hi2
    exact Bool.false_ne_true hi2.2
  have hunion : ((Finset.range 512).filter (fun i => word.testBit i = false)) ∪
      ((Finset.range 512).filter (fun i => word.testBit i = true)) = Finset.range 512 := by
    ext i
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_range]
    cases word.testBit i <;> simp
  have hsum := Finset.card_union_of_disjoint hdisj
  rw [hunion, Finset.card_range, ← h1] at hsum
  omega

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
  have hnp_pos : 0 < n + p2 := by omega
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

private lemma log_ge_14 {t : ℝ} (ht : 1772201 ≤ t) : 14 ≤ Real.log t := by
  have ht_pos : 0 < t := by linarith
  apply (Real.le_log_iff_exp_le ht_pos).mpr
  have he1 : Real.exp 1 < (272 / 100 : ℝ) := by
    have := Real.exp_one_lt_d9; linarith
  have h14 : Real.exp 14 = (Real.exp 1) ^ 14 := by rw [← Real.exp_nat_mul]; norm_num
  rw [h14]
  have hp : (Real.exp 1) ^ 14 ≤ (272 / 100 : ℝ) ^ 14 :=
    pow_le_pow_left₀ (Real.exp_pos 1).le he1.le 14
  norm_num at hp
  linarith

private lemma target_mono {a b : ℝ} (ha : 1772201 ≤ a) (hab : a ≤ b) :
    a - 10 * a / (Real.log a) ^ 3 ≤ b - 10 * b / (Real.log b) ^ 3 := by
  let f : ℝ → ℝ := fun x => x - 10 * x / (Real.log x) ^ 3
  have hcont : ContinuousOn f (Set.Ici 1772201) := by
    intro x hx
    have hx_pos : 0 < x := by linarith [Set.mem_Ici.mp hx]
    have hlog : 14 ≤ Real.log x := log_ge_14 hx
    have hlog3_ne : (Real.log x) ^ 3 ≠ 0 := by positivity
    exact (continuousAt_id.sub
      ((continuousAt_const.mul continuousAt_id).div
        ((Real.continuousAt_log hx_pos.ne').pow 3) hlog3_ne)).continuousWithinAt
  have hderiv_at : ∀ x ∈ Set.Ioi (1772201 : ℝ),
      HasDerivAt f (1 - 10 / (Real.log x) ^ 3 + 30 / (Real.log x) ^ 4) x := by
    intro x hx
    have hx_pos : 0 < x := by linarith [Set.mem_Ioi.mp hx]
    have hlog : 14 ≤ Real.log x := log_ge_14 (le_of_lt hx)
    have hlog_pos : 0 < Real.log x := by linarith
    have hdlog : HasDerivAt Real.log x⁻¹ x := Real.hasDerivAt_log hx_pos.ne'
    have hdpow : HasDerivAt (fun z : ℝ => (Real.log z) ^ 3) (3 * (Real.log x) ^ 2 * x⁻¹) x := by
      simpa using hdlog.fun_pow 3
    have hdnum : HasDerivAt (fun z : ℝ => (10 : ℝ) * z) 10 x := by
      simpa using (hasDerivAt_id' x).const_mul (10 : ℝ)
    have hddiv := hdnum.fun_div hdpow (pow_ne_zero 3 hlog_pos.ne')
    exact ((hasDerivAt_id' x).fun_sub hddiv).congr_deriv (by
      field_simp [hx_pos.ne', hlog_pos.ne']
      ring)
  have hdiff : DifferentiableOn ℝ f (interior (Set.Ici 1772201)) := by
    intro x hx
    rw [interior_Ici] at hx
    exact (hderiv_at x hx).differentiableAt.differentiableWithinAt
  have hderiv_nn : ∀ x ∈ interior (Set.Ici 1772201), 0 ≤ deriv f x := by
    intro x hx
    rw [interior_Ici] at hx
    rw [(hderiv_at x hx).deriv]
    have hlog : 14 ≤ Real.log x := log_ge_14 (le_of_lt hx)
    have hlog_pos : 0 < Real.log x := by linarith
    have h10 : 10 / (Real.log x) ^ 3 ≤ 10 / (14 : ℝ) ^ 3 :=
      div_le_div_of_nonneg_left (by norm_num) (by norm_num) (pow_le_pow_left₀ (by norm_num) hlog 3)
    have h30 : 0 ≤ 30 / (Real.log x) ^ 4 := by positivity
    linarith
  exact monotoneOn_of_deriv_nonneg (convex_Ici 1772201) hcont hdiff hderiv_nn ha (le_trans ha hab) hab

def blockOk (L R acc : ℕ) : Bool :=
  if 1772201 ≤ R ∧ L ≤ 10000000 then
    let U := logUpper R
    decide (R * 1000000000 * U ^ 3 ≤ acc * U ^ 3 + 10 * R * 10 ^ 36)
  else true

def processTree : ℕ → ℕ → ℕ → ℕ → Option ℕ
  | 0, st, mask, acc =>
    let L := 2 * st
    let R := 2 * (st + 512)
    if blockOk L R acc then
      let cnt := 512 - countBlock 4 mask
      let lo := max (2 * st + 1) 3
      some (acc + cnt * logLower lo)
    else none
  | d + 1, st, mask, acc =>
    let half := 512 * 2 ^ d
    match processTree d st (mask % (1 <<< half)) acc with
    | none => none
    | some acc' => processTree d (st + half) (mask >>> half) acc'

private def Covered (st len : ℕ) : Prop :=
  ∀ t : ℝ, 1772201 ≤ t → t ≤ 10000000 →
    ((2 * st : ℕ) : ℝ) ≤ t → t ≤ ((2 * (st + len) : ℕ) : ℝ) →
      t - 10 * t / (Real.log t) ^ 3 ≤ Chebyshev.theta t

private lemma blockOk_covered {st acc : ℕ}
    (hinv : (acc : ℝ) / 1000000000 ≤ Chebyshev.theta ((2 * st : ℕ) : ℝ))
    (hok : blockOk (2 * st) (2 * (st + 512)) acc = true) :
    Covered st 512 := by
  intro t ht1 ht2 hLt htR
  set L := 2 * st
  set R := 2 * (st + 512)
  have hRge : 1772201 ≤ R := by
    have : (1772201 : ℝ) ≤ (R : ℝ) := le_trans ht1 htR
    exact_mod_cast this
  have hLle : L ≤ 10000000 := by
    have : (L : ℝ) ≤ (10000000 : ℝ) := le_trans hLt ht2
    exact_mod_cast this
  unfold blockOk at hok
  rw [if_pos ⟨hRge, hLle⟩] at hok
  have hnat : R * 1000000000 * (logUpper R) ^ 3 ≤ acc * (logUpper R) ^ 3 + 10 * R * 10 ^ 36 :=
    of_decide_eq_true hok
  have hreal : (R : ℝ) * 1000000000 * ((logUpper R : ℝ)) ^ 3 ≤
      (acc : ℝ) * ((logUpper R : ℝ)) ^ 3 + 10 * (R : ℝ) * (10 : ℝ) ^ 36 := by
    exact_mod_cast hnat
  have hR_pos : 0 < R := by omega
  have hR_ge1 : 1 ≤ R := by omega
  have hlogR_le : Real.log (R : ℝ) ≤ (logUpper R : ℝ) / 1000000000 := le_logUpper hR_ge1
  have hlogR_ge14 : 14 ≤ Real.log (R : ℝ) := log_ge_14 (by exact_mod_cast hRge)
  have hlogR_pos : 0 < Real.log (R : ℝ) := by linarith
  have hU_pos : (0 : ℝ) < (logUpper R : ℝ) := by linarith
  have hU3_pos : (0 : ℝ) < ((logUpper R : ℝ)) ^ 3 := pow_pos hU_pos 3
  have hfR_le_acc : (R : ℝ) - 10 * (R : ℝ) / ((logUpper R : ℝ) / 1000000000) ^ 3 ≤
      (acc : ℝ) / 1000000000 := by
    have hdiv : (R : ℝ) - 10 * (R : ℝ) * (10 : ℝ) ^ 27 / ((logUpper R : ℝ)) ^ 3 ≤
        (acc : ℝ) / 1000000000 := by
      have h1 : ((R : ℝ) * 1000000000 - (acc : ℝ)) * ((logUpper R : ℝ)) ^ 3 ≤
          10 * (R : ℝ) * (10 : ℝ) ^ 36 := by linarith
      have h2 : (R : ℝ) * 1000000000 - (acc : ℝ) ≤
          10 * (R : ℝ) * (10 : ℝ) ^ 36 / ((logUpper R : ℝ)) ^ 3 :=
        (le_div_iff₀ hU3_pos).mpr h1
      have h3 : (10 * (R : ℝ) * (10 : ℝ) ^ 36 / ((logUpper R : ℝ)) ^ 3) / 1000000000 =
          10 * (R : ℝ) * (10 : ℝ) ^ 27 / ((logUpper R : ℝ)) ^ 3 := by ring
      linarith
    have heq : 10 * (R : ℝ) / ((logUpper R : ℝ) / 1000000000) ^ 3 =
        10 * (R : ℝ) * (10 : ℝ) ^ 27 / ((logUpper R : ℝ)) ^ 3 := by
      field_simp [hU_pos.ne']
      ring
    linarith
  have hpow3 : (Real.log (R : ℝ)) ^ 3 ≤ ((logUpper R : ℝ) / 1000000000) ^ 3 :=
    pow_le_pow_left₀ hlogR_pos.le hlogR_le 3
  have hfrac : 10 * (R : ℝ) / ((logUpper R : ℝ) / 1000000000) ^ 3 ≤
      10 * (R : ℝ) / (Real.log (R : ℝ)) ^ 3 :=
    div_le_div_of_nonneg_left (by positivity) (pow_pos hlogR_pos 3) hpow3
  have hmono_f := target_mono ht1 htR
  have hmono_th : Chebyshev.theta (L : ℝ) ≤ Chebyshev.theta t := Chebyshev.theta_mono hLt
  linarith

private lemma theta_step_le {st mask : ℕ}
    (hprime : ∀ i < 512, mask.testBit i = false → (2 * (st + i) + 1).Prime) :
    (((512 - countBlock 4 mask) * logLower (max (2 * st + 1) 3) : ℕ) : ℝ) / 1000000000 ≤
      Chebyshev.theta ((2 * (st + 512) : ℕ) : ℝ) - Chebyshev.theta ((2 * st : ℕ) : ℝ) := by
  set L := 2 * st
  set R := 2 * (st + 512)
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
  let F := (Finset.range 512).filter (fun i => mask.testBit i = false)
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
  have hcard : S.card = 512 - countBlock 4 mask := by
    rw [Finset.card_image_of_injective _ hinj]
    exact card_false_eq mask
  rw [hcard] at hsum_card
  push_cast
  calc ((512 - countBlock 4 mask : ℕ) : ℝ) * (logLower lo : ℝ) / 1000000000
      = ((512 - countBlock 4 mask : ℕ) : ℝ) * ((logLower lo : ℝ) / 1000000000) := by ring
    _ ≤ ∑ p ∈ S, Real.log (p : ℝ) := hsum_card
    _ ≤ ∑ p ∈ (Finset.Ioc L R).filter Nat.Prime, Real.log (p : ℝ) := hsum_sub

private lemma processTree_sound (d st mask acc acc' : ℕ)
    (hprime : ∀ i < 512 * 2 ^ d, mask.testBit i = false → (2 * (st + i) + 1).Prime)
    (hinv : (acc : ℝ) / 1000000000 ≤ Chebyshev.theta ((2 * st : ℕ) : ℝ))
    (hrun : processTree d st mask acc = some acc') :
    (acc' : ℝ) / 1000000000 ≤ Chebyshev.theta ((2 * (st + 512 * 2 ^ d) : ℕ) : ℝ) ∧
      Covered st (512 * 2 ^ d) := by
  induction d generalizing st mask acc acc' with
  | zero =>
    unfold processTree at hrun
    dsimp only at hrun
    split_ifs at hrun with hok
    · injection hrun with hacc
      subst hacc
      have hcov := blockOk_covered hinv hok
      have hstep := theta_step_le (st := st) (mask := mask) (by simpa using hprime)
      refine ⟨?_, by simpa using hcov⟩
      push_cast at hinv hstep ⊢
      linarith
  | succ d ih =>
    unfold processTree at hrun
    dsimp only at hrun
    set half := 512 * 2 ^ d
    cases h1 : processTree d st (mask % (1 <<< half)) acc with
    | none => rw [h1] at hrun; contradiction
    | some acc1 =>
      rw [h1] at hrun
      have hlen : 512 * 2 ^ (d + 1) = half + half := by
        change 512 * 2 ^ (d + 1) = 512 * 2 ^ d + 512 * 2 ^ d
        rw [Nat.pow_succ]; omega
      have hp1 : ∀ i < half, (mask % (1 <<< half)).testBit i = false → (2 * (st + i) + 1).Prime := by
        intro i hi hbit
        rw [Nat.shiftLeft_eq, Nat.one_mul, Nat.testBit_mod_two_pow] at hbit
        simp only [decide_eq_true hi, Bool.true_and] at hbit
        exact hprime i (by omega) hbit
      have hp2 : ∀ i < half, (mask >>> half).testBit i = false → (2 * (st + half + i) + 1).Prime := by
        intro i hi hbit
        rw [Nat.testBit_shiftRight] at hbit
        have := hprime (half + i) (by omega) hbit
        simpa [Nat.add_assoc] using this
      obtain ⟨hinv1, hcov1⟩ := ih st (mask % (1 <<< half)) acc acc1 hp1 hinv h1
      obtain ⟨hinv2, hcov2⟩ := ih (st + half) (mask >>> half) acc1 acc' hp2 hinv1 hrun
      rw [hlen]
      refine ⟨?_, ?_⟩
      · simpa [Nat.add_assoc] using hinv2
      · intro t ht1 ht2 hlo hhi
        rcases le_total t ((2 * (st + half) : ℕ) : ℝ) with hle | hge
        · exact hcov1 t ht1 ht2 hlo hle
        · exact hcov2 t ht1 ht2 hge (by simpa [Nat.add_assoc] using hhi)

def oddPrimes : List ℕ := [
  3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59,
  61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137,
  139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223, 227,
  229, 233, 239, 241, 251, 257, 263, 269, 271, 277, 281, 283, 293, 307, 311, 313,
  317, 331, 337, 347, 349, 353, 359, 367, 373, 379, 383, 389, 397, 401, 409, 419,
  421, 431, 433, 439, 443, 449, 457, 461, 463, 467, 479, 487, 491, 499, 503, 509,
  521, 523, 541, 547, 557, 563, 569, 571, 577, 587, 593, 599, 601, 607, 613, 617,
  619, 631, 641, 643, 647, 653, 659, 661, 673, 677, 683, 691, 701, 709, 719, 727,
  733, 739, 743, 751, 757, 761, 769, 773, 787, 797, 809, 811, 821, 823, 827, 829,
  839, 853, 857, 859, 863, 877, 881, 883, 887, 907, 911, 919, 929, 937, 941, 947,
  953, 967, 971, 977, 983, 991, 997, 1009, 1013, 1019, 1021, 1031, 1033, 1039, 1049, 1051,
  1061, 1063, 1069, 1087, 1091, 1093, 1097, 1103, 1109, 1117, 1123, 1129, 1151, 1153, 1163, 1171,
  1181, 1187, 1193, 1201, 1213, 1217, 1223, 1229, 1231, 1237, 1249, 1259, 1277, 1279, 1283, 1289,
  1291, 1297, 1301, 1303, 1307, 1319, 1321, 1327, 1361, 1367, 1373, 1381, 1399, 1409, 1423, 1427,
  1429, 1433, 1439, 1447, 1451, 1453, 1459, 1471, 1481, 1483, 1487, 1489, 1493, 1499, 1511, 1523,
  1531, 1543, 1549, 1553, 1559, 1567, 1571, 1579, 1583, 1597, 1601, 1607, 1609, 1613, 1619, 1621,
  1627, 1637, 1657, 1663, 1667, 1669, 1693, 1697, 1699, 1709, 1721, 1723, 1733, 1741, 1747, 1753,
  1759, 1777, 1783, 1787, 1789, 1801, 1811, 1823, 1831, 1847, 1861, 1867, 1871, 1873, 1877, 1879,
  1889, 1901, 1907, 1913, 1931, 1933, 1949, 1951, 1973, 1979, 1987, 1993, 1997, 1999, 2003, 2011,
  2017, 2027, 2029, 2039, 2053, 2063, 2069, 2081, 2083, 2087, 2089, 2099, 2111, 2113, 2129, 2131,
  2137, 2141, 2143, 2153, 2161, 2179, 2203, 2207, 2213, 2221, 2237, 2239, 2243, 2251, 2267, 2269,
  2273, 2281, 2287, 2293, 2297, 2309, 2311, 2333, 2339, 2341, 2347, 2351, 2357, 2371, 2377, 2381,
  2383, 2389, 2393, 2399, 2411, 2417, 2423, 2437, 2441, 2447, 2459, 2467, 2473, 2477, 2503, 2521,
  2531, 2539, 2543, 2549, 2551, 2557, 2579, 2591, 2593, 2609, 2617, 2621, 2633, 2647, 2657, 2659,
  2663, 2671, 2677, 2683, 2687, 2689, 2693, 2699, 2707, 2711, 2713, 2719, 2729, 2731, 2741, 2749,
  2753, 2767, 2777, 2789, 2791, 2797, 2801, 2803, 2819, 2833, 2837, 2843, 2851, 2857, 2861, 2879,
  2887, 2897, 2903, 2909, 2917, 2927, 2939, 2953, 2957, 2963, 2969, 2971, 2999, 3001, 3011, 3019,
  3023, 3037, 3041, 3049, 3061, 3067, 3079, 3083, 3089, 3109, 3119, 3121, 3137, 3163, 3167, 3169,
  3181, 3187, 3191, 3203, 3209, 3217, 3221, 3229, 3251
]

def smallDivs : List ℕ := [3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53]

set_option maxRecDepth 200000 in
private lemma oddPrimes_check :
    ∀ p : Fin 3252, p.val % 2 = 1 → 3 ≤ p.val →
      (∀ d ∈ smallDivs, d * d ≤ p.val → p.val % d ≠ 0) → p.val ∈ oddPrimes := by
  decide +kernel

private lemma oddPrimes_complete : ∀ p ≤ 3251, p.Prime → p % 2 = 1 → p ∈ oddPrimes := by
  intro p hp hpr hodd
  have h3 : 3 ≤ p := by have := hpr.two_le; omega
  refine oddPrimes_check ⟨p, by omega⟩ hodd h3 ?_
  intro d hd hdsq hmod
  have hd2 : 2 ≤ d := by
    simp only [smallDivs, List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega
  have hdvd : d ∣ p := Nat.dvd_of_mod_eq_zero hmod
  have hlt : d < p := by nlinarith
  rcases hpr.eq_one_or_self_of_dvd d hdvd with rfl | rfl <;> omega

def runSeg (seg acc : ℕ) : Option ℕ :=
  let st := seg * 262144
  processTree 9 st (compositeSeg oddPrimes 19 262144 st) acc

private lemma runSeg_sound {seg acc acc' : ℕ} (hseg : seg < 20)
    (hinv : (acc : ℝ) / 1000000000 ≤ Chebyshev.theta ((2 * (seg * 262144) : ℕ) : ℝ))
    (hrun : runSeg seg acc = some acc') :
    (acc' : ℝ) / 1000000000 ≤ Chebyshev.theta ((2 * ((seg + 1) * 262144) : ℕ) : ℝ) ∧
      Covered (seg * 262144) 262144 := by
  have hprime : ∀ i < 512 * 2 ^ 9,
      (compositeSeg oddPrimes 19 262144 (seg * 262144)).testBit i = false →
        (2 * (seg * 262144 + i) + 1).Prime := by
    intro i hi hbit
    exact unmarked_primeSeg oddPrimes_complete (by decide : 262144 < 2 ^ 19)
      (by omega) (by omega : 2 * (seg * 262144 + i) + 1 < (3251 + 1) ^ 2) hbit
  obtain ⟨hinv', hcov⟩ := processTree_sound 9 (seg * 262144)
    (compositeSeg oddPrimes 19 262144 (seg * 262144)) acc acc' hprime hinv hrun
  have heq : seg * 262144 + 512 * 2 ^ 9 = (seg + 1) * 262144 := by omega
  rw [heq] at hinv'
  exact ⟨hinv', by simpa using hcov⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 2000000 in
private theorem seg00 : runSeg 0 0 = some 522519090477143 := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 2000000 in
private theorem seg01 : runSeg 1 522519090477143 = some 1046108037486908 := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 2000000 in
private theorem seg02 : runSeg 2 1046108037486908 = some 1570412238204743 := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 2000000 in
private theorem seg03 : runSeg 3 1570412238204743 = some 2094395514290486 := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 2000000 in
private theorem seg04 : runSeg 4 2094395514290486 = some 2618116267169823 := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 2000000 in
private theorem seg05 : runSeg 5 2618116267169823 = some 3142243785146706 := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 2000000 in
private theorem seg06 : runSeg 6 3142243785146706 = some 3666065397791800 := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 2000000 in
private theorem seg07 : runSeg 7 3666065397791800 = some 4190910048652937 := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 2000000 in
private theorem seg08 : runSeg 8 4190910048652937 = some 4714942870943561 := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 2000000 in
private theorem seg09 : runSeg 9 4714942870943561 = some 5239515598375153 := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 2000000 in
private theorem seg10 : runSeg 10 5239515598375153 = some 5762729546818871 := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 2000000 in
private theorem seg11 : runSeg 11 5762729546818871 = some 6287218121700097 := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 2000000 in
private theorem seg12 : runSeg 12 6287218121700097 = some 6811099996750157 := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 2000000 in
private theorem seg13 : runSeg 13 6811099996750157 = some 7336231495011091 := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 2000000 in
private theorem seg14 : runSeg 14 7336231495011091 = some 7860232935175345 := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 2000000 in
private theorem seg15 : runSeg 15 7860232935175345 = some 8383812679444642 := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 2000000 in
private theorem seg16 : runSeg 16 8383812679444642 = some 8908570455087575 := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 2000000 in
private theorem seg17 : runSeg 17 8908570455087575 = some 9432328681959668 := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 2000000 in
private theorem seg18 : runSeg 18 9432328681959668 = some 9955810362180569 := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 2000000 in
private theorem seg19 : runSeg 19 9955810362180569 = some 10480201278160209 := by decide +kernel

private lemma covered_merge {a b c : ℕ} (h1 : Covered a b) (h2 : Covered (a + b) c) :
    Covered a (b + c) := by
  intro t ht1 ht2 hlo hhi
  rcases le_total t ((2 * (a + b) : ℕ) : ℝ) with hle | hge
  · exact h1 t ht1 ht2 hlo hle
  · exact h2 t ht1 ht2 hge (by simpa [Nat.add_assoc] using hhi)

private lemma covered_step {k : ℕ} (h1 : Covered 0 (k * 262144))
    (h2 : Covered (k * 262144) 262144) : Covered 0 ((k + 1) * 262144) := by
  have h := covered_merge h1 (by simpa only [Nat.zero_add] using h2)
  simpa only [Nat.add_mul, Nat.one_mul] using h

theorem main_proof : OMA.R_Firoozbakht_firoozbakht_conjecture_consequence_R2_H1_R2.H1 := by
  have hinv0 : ((0 : ℕ) : ℝ) / 1000000000 ≤ Chebyshev.theta ((2 * (0 * 262144) : ℕ) : ℝ) := by
    simp
  obtain ⟨hinv1, hc0⟩ := runSeg_sound (by decide) hinv0 seg00
  obtain ⟨hinv2, hc1⟩ := runSeg_sound (by decide) hinv1 seg01
  obtain ⟨hinv3, hc2⟩ := runSeg_sound (by decide) hinv2 seg02
  obtain ⟨hinv4, hc3⟩ := runSeg_sound (by decide) hinv3 seg03
  obtain ⟨hinv5, hc4⟩ := runSeg_sound (by decide) hinv4 seg04
  obtain ⟨hinv6, hc5⟩ := runSeg_sound (by decide) hinv5 seg05
  obtain ⟨hinv7, hc6⟩ := runSeg_sound (by decide) hinv6 seg06
  obtain ⟨hinv8, hc7⟩ := runSeg_sound (by decide) hinv7 seg07
  obtain ⟨hinv9, hc8⟩ := runSeg_sound (by decide) hinv8 seg08
  obtain ⟨hinv10, hc9⟩ := runSeg_sound (by decide) hinv9 seg09
  obtain ⟨hinv11, hc10⟩ := runSeg_sound (by decide) hinv10 seg10
  obtain ⟨hinv12, hc11⟩ := runSeg_sound (by decide) hinv11 seg11
  obtain ⟨hinv13, hc12⟩ := runSeg_sound (by decide) hinv12 seg12
  obtain ⟨hinv14, hc13⟩ := runSeg_sound (by decide) hinv13 seg13
  obtain ⟨hinv15, hc14⟩ := runSeg_sound (by decide) hinv14 seg14
  obtain ⟨hinv16, hc15⟩ := runSeg_sound (by decide) hinv15 seg15
  obtain ⟨hinv17, hc16⟩ := runSeg_sound (by decide) hinv16 seg16
  obtain ⟨hinv18, hc17⟩ := runSeg_sound (by decide) hinv17 seg17
  obtain ⟨hinv19, hc18⟩ := runSeg_sound (by decide) hinv18 seg18
  obtain ⟨_, hc19⟩ := runSeg_sound (by decide) hinv19 seg19
  have hcov : Covered 0 (20 * 262144) := by
    have m00 : Covered 0 (1 * 262144) := by simpa using hc0
    have m01 : Covered 0 (2 * 262144) := covered_step m00 hc1
    have m02 : Covered 0 (3 * 262144) := covered_step m01 hc2
    have m03 : Covered 0 (4 * 262144) := covered_step m02 hc3
    have m04 : Covered 0 (5 * 262144) := covered_step m03 hc4
    have m05 : Covered 0 (6 * 262144) := covered_step m04 hc5
    have m06 : Covered 0 (7 * 262144) := covered_step m05 hc6
    have m07 : Covered 0 (8 * 262144) := covered_step m06 hc7
    have m08 : Covered 0 (9 * 262144) := covered_step m07 hc8
    have m09 : Covered 0 (10 * 262144) := covered_step m08 hc9
    have m10 : Covered 0 (11 * 262144) := covered_step m09 hc10
    have m11 : Covered 0 (12 * 262144) := covered_step m10 hc11
    have m12 : Covered 0 (13 * 262144) := covered_step m11 hc12
    have m13 : Covered 0 (14 * 262144) := covered_step m12 hc13
    have m14 : Covered 0 (15 * 262144) := covered_step m13 hc14
    have m15 : Covered 0 (16 * 262144) := covered_step m14 hc15
    have m16 : Covered 0 (17 * 262144) := covered_step m15 hc16
    have m17 : Covered 0 (18 * 262144) := covered_step m16 hc17
    have m18 : Covered 0 (19 * 262144) := covered_step m17 hc18
    exact covered_step m18 hc19
  intro t ht1 ht2
  exact hcov t ht1 ht2 (by norm_num; linarith) (by norm_num; linarith)

end OMA.P_Firoozbakht_firoozbakht_conjecture_consequence_R2_H1_R2_H1

theorem OMA.solution : OMA.R_Firoozbakht_firoozbakht_conjecture_consequence_R2_H1_R2.H1 :=
  OMA.P_Firoozbakht_firoozbakht_conjecture_consequence_R2_H1_R2_H1.main_proof

import OMAReductions.R_Firoozbakht_firoozbakht_conjecture_consequence_R3_H1_R3
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Nat.PrimeFin
import Mathlib.Tactic

-- Credit: @bigdegenenergy

/-!
Verified finite range `5393 ≤ n ≤ 1048576` of Dusart's lower bound (`R3.H1.R3.H1`):
`∀ n : ℕ, 5393 ≤ n → n ≤ 1048576 → (n : ℝ) / (Real.log (n : ℝ) - 1) ≤ n.primeCounting`.

The interval `[5393, 1048576]` is covered by 737 segments `[lo, hi]` split into 8 chunks.
Prime lower counts at segment endpoints are certified in one pass against a verified bitmask
Eratosthenes sieve up to `1048576 = 2^20`, and the rational logarithm/margin inequalities are
verified independently per chunk.
-/

namespace OMA.P_Firoozbakht_firoozbakht_conjecture_consequence_R3_H1_R3_H1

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

def primeMarks0 (p depth width : ℕ) : ℕ :=
  let s := p * p / 2
  if s < width then
    repeatMarks p depth (1 + (width - 1 - s) / p) <<< s
  else 0

def composite0 (ps : List ℕ) (depth width : ℕ) : ℕ :=
  ps.foldr (fun p mask => primeMarks0 p depth width ||| mask) 1

private lemma mark0_contains {p d width i j : ℕ} (hp : 0 < p)
    (hw : width < 2 ^ d) (hi : i < width) (hj : i = p * p / 2 + p * j) :
    Bit (primeMarks0 p d width) i := by
  let s := p * p / 2
  have hs : s < width := by dsimp [s]; omega
  have hcount : j < 1 + (width - 1 - s) / p := by
    have hm : j * p ≤ width - 1 - s := by dsimp [s]; rw [Nat.mul_comm]; omega
    have hdiv := (Nat.le_div_iff_mul_le hp).mpr hm
    omega
  have hdepth : 1 + (width - 1 - s) / p < 2 ^ d := by
    have hd := Nat.div_le_self (width - 1 - s) p
    omega
  unfold primeMarks0
  dsimp only
  rw [if_pos hs, shift_bit]
  refine ⟨by omega, (repeatMarks_bit p d _ _ hdepth).mpr ⟨j, hcount, ?_⟩⟩
  omega

private lemma marked0_if_mem {ps : List ℕ} {p depth width i : ℕ}
    (hp : p ∈ ps) (hm : Bit (primeMarks0 p depth width) i) :
    Bit (composite0 ps depth width) i := by
  induction ps with
  | nil => simp at hp
  | cons q ps ih =>
    change Bit (primeMarks0 q depth width ||| composite0 ps depth width) i
    rw [or_bit]
    rcases List.mem_cons.mp hp with rfl | h
    · exact Or.inl hm
    · exact Or.inr (ih h)

private lemma unit_marked0 (ps : List ℕ) (depth width : ℕ) :
    Bit (composite0 ps depth width) 0 := by
  induction ps with
  | nil => simp [composite0, Bit]
  | cons p ps ih =>
    change Bit (primeMarks0 p depth width ||| composite0 ps depth width) 0
    exact or_bit.mpr (Or.inr ih)

private lemma unmarked_prime0 {ps : List ℕ} {bound depth width i : ℕ}
    (complete : ∀ p ≤ bound, p.Prime → p % 2 = 1 → p ∈ ps)
    (hwidth : width < 2 ^ depth) (hi : i < width)
    (hxbound : 2 * i + 1 < (bound + 1) ^ 2)
    (hx : (composite0 ps depth width).testBit i = false) :
    (2 * i + 1).Prime := by
  let x := 2 * i + 1
  have hpos : 0 < x := by dsimp [x]; omega
  have hn : x ≠ 1 := by
    intro eq
    have hz : i = 0 := by dsimp [x] at eq; omega
    subst hz
    have hu := unit_marked0 ps depth width
    change (composite0 ps depth width).testBit 0 = true at hu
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
  have hline : i = p * p / 2 + p * j := by dsimp [x] at eq; omega
  have hh := marked0_if_mem (complete p hsmall hprime hop) (mark0_contains hp hwidth hi hline)
  change (composite0 ps depth width).testBit i = true at hh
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

private lemma pop_mod_lt {r n word : ℕ} (hr : r ≤ n) :
    population n (word % (1 <<< r)) = population r word := by
  have hsplit : n = r + (n - r) := by omega
  rw [hsplit, pop_divide, pop_crop]
  have hzero : (word % (1 <<< r)) >>> r = 0 := by
    rw [Nat.shiftRight_eq_div_pow, Nat.shiftLeft_eq, Nat.one_mul]
    exact Nat.div_eq_of_lt (Nat.mod_lt word (by positivity))
  rw [hzero]
  simp [population]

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

private def pop256 (word : ℕ) : ℕ :=
  pop32 word + (pop32 (word >>> 32) + (pop32 (word >>> 64) + (pop32 (word >>> 96) +
    (pop32 (word >>> 128) + (pop32 (word >>> 160) + (pop32 (word >>> 192) + pop32 (word >>> 224)))))))

private lemma pop256_exact (word : ℕ) : pop256 word = population 256 word := by
  rw [show (256 : ℕ) = 32 + (32 + (32 + (32 + (32 + (32 + (32 + 32)))))) by decide,
    pop_divide 32 224, pop_divide 32 192, pop_divide 32 160, pop_divide 32 128,
    pop_divide 32 96, pop_divide 32 64, pop_divide 32 32]
  simp only [pop256, pop32_exact, ← Nat.shiftRight_add]

private def pop32s : ℕ → ℕ → ℕ
  | 0, _ => 0
  | q + 1, word => pop32 word + pop32s q (word >>> 32)

private lemma pop32s_exact (q word : ℕ) : pop32s q word = population (32 * q) word := by
  induction q generalizing word with
  | zero => simp [pop32s, population]
  | succ q ih =>
    rw [pop32s, pop32_exact, ih, show 32 * (q + 1) = 32 + 32 * q by omega, pop_divide]

private def pop256s : ℕ → ℕ → ℕ
  | 0, _ => 0
  | q + 1, word => pop256 word + pop256s q (word >>> 256)

private lemma pop256s_exact (q word : ℕ) : pop256s q word = population (256 * q) word := by
  induction q generalizing word with
  | zero => simp [pop256s, population]
  | succ q ih =>
    rw [pop256s, pop256_exact, ih, show 256 * (q + 1) = 256 + 256 * q by omega, pop_divide]

def popWidth (d word : ℕ) : ℕ :=
  let q256 := d / 256
  let r256 := d % 256
  let q32 := r256 / 32
  let r32 := r256 % 32
  pop256s q256 word + pop32s q32 (word >>> (256 * q256)) +
    pop32 ((word >>> (256 * q256 + 32 * q32)) % (1 <<< r32))

private lemma popWidth_exact (d word : ℕ) : popWidth d word = population d word := by
  unfold popWidth
  dsimp only
  rw [pop256s_exact, pop32s_exact, pop32_exact, pop_mod_lt (show d % 256 % 32 ≤ 32 by omega)]
  have hd : d = 256 * (d / 256) + (32 * (d % 256 / 32) + d % 256 % 32) := by omega
  conv_rhs => rw [hd]
  rw [pop_divide (256 * (d / 256)), pop_divide (32 * (d % 256 / 32)), Nat.shiftRight_add]
  omega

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
  953, 967, 971, 977, 983, 991, 997, 1009, 1013, 1019, 1021
]

def smallDivs : List ℕ := [3, 5, 7, 11, 13, 17, 19, 23, 29, 31]

set_option maxRecDepth 200000 in
private lemma oddPrimes_check :
    ∀ p : Fin 1025, p.val % 2 = 1 → 3 ≤ p.val →
      (∀ d ∈ smallDivs, d * d ≤ p.val → p.val % d ≠ 0) → p.val ∈ oddPrimes := by
  decide +kernel

private lemma oddPrimes_complete : ∀ p ≤ 1024, p.Prime → p % 2 = 1 → p ∈ oddPrimes := by
  intro p hp hpr hodd
  have h3 : 3 ≤ p := by have := hpr.two_le; omega
  refine oddPrimes_check ⟨p, by omega⟩ hodd h3 ?_
  intro d hd hdsq hmod
  have hd2 : 2 ≤ d := by
    simp only [smallDivs, List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega
  have hdvd : d ∣ p := Nat.dvd_of_mod_eq_zero hmod
  have hlt : d < p := by nlinarith
  rcases hpr.eq_one_or_self_of_dvd d hdvd with rfl | rfl <;> omega

def sieveMask : ℕ := composite0 oddPrimes 20 524288

private lemma primeCount_ge_of_sieve {lo : ℕ} (hlo2 : 2 ≤ lo) (hloN : lo ≤ 1048576) :
    1 + ((lo + 1) / 2 - population ((lo + 1) / 2) sieveMask) ≤ lo.primeCounting := by
  classical
  set k : ℕ := (lo + 1) / 2
  have hk_le : k ≤ 524288 := by dsimp [k]; omega
  set S : Finset ℕ := (Finset.range k).filter (fun i => ¬ sieveMask.testBit i = true)
  have hcardS : S.card = k - population k sieveMask := by
    have hpart := Finset.card_filter_add_card_filter_not (s := Finset.range k)
      (fun i => sieveMask.testBit i = true)
    rw [Finset.card_range, ← pop_card_eq] at hpart
    change population k sieveMask + S.card = k at hpart
    omega
  set P : Finset ℕ := (Finset.range (lo + 1)).filter Nat.Prime
  have hpi : lo.primeCounting = P.card := by
    rw [Nat.primeCounting, Nat.primeCounting', Nat.count_eq_card_filter_range]
  have hinj : Set.InjOn (fun i => 2 * i + 1) (S : Set ℕ) := by
    intro i _ j _ h; dsimp only at h; omega
  have hsub : insert 2 (S.image (fun i => 2 * i + 1)) ⊆ P := by
    intro p hp
    simp only [Finset.mem_insert, Finset.mem_image] at hp
    rcases hp with rfl | ⟨i, hi, rfl⟩
    · simp only [P, Finset.mem_filter, Finset.mem_range]
      exact ⟨by omega, Nat.prime_two⟩
    · simp only [S, Finset.mem_filter, Finset.mem_range] at hi
      simp only [P, Finset.mem_filter, Finset.mem_range]
      refine ⟨by dsimp [k] at hi; omega, ?_⟩
      exact unmarked_prime0 oddPrimes_complete (by decide : 524288 < 2 ^ 20)
        (by omega) (by dsimp [k] at hi; omega) (Bool.eq_false_iff.mpr hi.2)
  have h2not : (2 : ℕ) ∉ S.image (fun i => 2 * i + 1) := by
    simp only [Finset.mem_image]
    rintro ⟨i, _, hi⟩
    omega
  rw [hpi, ← hcardS]
  calc 1 + S.card = (S.image (fun i => 2 * i + 1)).card + 1 := by
        rw [Finset.card_image_of_injOn hinj]; omega
    _ = (insert 2 (S.image (fun i => 2 * i + 1))).card := (Finset.card_insert_of_notMem h2not).symm
    _ ≤ P.card := Finset.card_le_card hsub

def margin (lo hi c e : ℕ) : Bool :=
  decide (lo ≤ hi ∧ 2 ^ e ≤ lo ^ 512 ∧ 5120000000000 < e * 6931471803 ∧
    hi * 5120000000000 ≤ c * (e * 6931471803 - 5120000000000))

private theorem from_margin {n lo hi c e : ℕ} (left : lo ≤ n) (right : n ≤ hi)
    (count : c ≤ n.primeCounting) (cert : margin lo hi c e = true) :
    (n : ℝ) / (Real.log n - 1) ≤ n.primeCounting := by
  have facts : lo ≤ hi ∧ 2 ^ e ≤ lo ^ 512 ∧ 5120000000000 < e * 6931471803 ∧
      hi * 5120000000000 ≤ c * (e * 6931471803 - 5120000000000) := of_decide_eq_true cert
  obtain ⟨-, pw, big, arith⟩ := facts
  have powers : 2 ^ e ≤ n ^ 512 := pw.trans (Nat.pow_le_pow_left left 512)
  have logPow := Real.log_le_log (by positivity : 0 < (2 : ℝ) ^ e)
    (show (2 : ℝ) ^ e ≤ (n : ℝ) ^ 512 by exact_mod_cast powers)
  rw [Real.log_pow, Real.log_pow] at logPow
  have logTwo : (6931471803 : ℝ) / 10000000000 ≤ Real.log 2 := by
    have := Real.log_two_gt_d9; norm_num at this ⊢; linarith
  have weaker := mul_le_mul_of_nonneg_left logTwo (Nat.cast_nonneg e : (0 : ℝ) ≤ e)
  set L := Real.log (n : ℝ)
  have key : (e : ℝ) * 6931471803 ≤ 5120000000000 * L := by
    have h1 : (e : ℝ) * ((6931471803 : ℝ) / 10000000000) ≤ ((512 : ℕ) : ℝ) * L := weaker.trans logPow
    push_cast at h1
    have h2 := mul_le_mul_of_nonneg_right h1 (by norm_num : (0 : ℝ) ≤ 10000000000)
    have e1 : (e : ℝ) * ((6931471803 : ℝ) / 10000000000) * 10000000000 = (e : ℝ) * 6931471803 := by
      field_simp
    linarith
  have bigR : (5120000000000 : ℝ) < (e : ℝ) * 6931471803 := by exact_mod_cast big
  have Lpos : 0 < L - 1 := by linarith
  have arithR : (hi : ℝ) * 5120000000000 ≤ (c : ℝ) * ((e : ℝ) * 6931471803 - 5120000000000) := by
    have := (Nat.cast_le (α := ℝ)).mpr arith
    push_cast [Nat.cast_sub big.le] at this
    exact this
  have nR : (n : ℝ) ≤ hi := by exact_mod_cast right
  have cR : (c : ℝ) ≤ n.primeCounting := by exact_mod_cast count
  have c0 : (0 : ℝ) ≤ c := Nat.cast_nonneg c
  rw [div_le_iff₀ Lpos]
  have step1 : (c : ℝ) * ((e : ℝ) * 6931471803 - 5120000000000) ≤ (c : ℝ) * (5120000000000 * (L - 1)) :=
    mul_le_mul_of_nonneg_left (by linarith) c0
  have step2 : (c : ℝ) * (L - 1) ≤ (n.primeCounting : ℝ) * (L - 1) :=
    mul_le_mul_of_nonneg_right cR Lpos.le
  have h3 : (n : ℝ) * 5120000000000 ≤ ((n.primeCounting : ℝ) * (L - 1)) * 5120000000000 :=
    calc (n : ℝ) * 5120000000000 ≤ (hi : ℝ) * 5120000000000 :=
          mul_le_mul_of_nonneg_right nR (by norm_num)
      _ ≤ (c : ℝ) * ((e : ℝ) * 6931471803 - 5120000000000) := arithR
      _ ≤ (c : ℝ) * (5120000000000 * (L - 1)) := step1
      _ = ((c : ℝ) * (L - 1)) * 5120000000000 := by ring
      _ ≤ ((n.primeCounting : ℝ) * (L - 1)) * 5120000000000 :=
          mul_le_mul_of_nonneg_right step2 (by norm_num)
  exact le_of_mul_le_mul_right h3 (by norm_num)

def checkMargins (lo stop : ℕ) : List (ℕ × ℕ × ℕ) → Bool
  | [] => decide (lo = stop)
  | (hi, c, e) :: rest => margin lo hi c e && checkMargins (hi + 1) stop rest

private lemma checkMargins_append (lo mid stop : ℕ) (a b : List (ℕ × ℕ × ℕ))
    (ha : checkMargins lo mid a = true)
    (hb : checkMargins mid stop b = true) :
    checkMargins lo stop (a ++ b) = true := by
  induction a generalizing lo with
  | nil =>
    have hEq : lo = mid := of_decide_eq_true ha
    subst hEq
    exact hb
  | cons hd rest ih =>
    rcases hd with ⟨hi, c, e⟩
    obtain ⟨h1, h2⟩ := Bool.and_eq_true_iff.mp ha
    exact Bool.and_eq_true_iff.mpr ⟨h1, ih (hi + 1) h2⟩

def checkCounts (word lo k pop : ℕ) : List (ℕ × ℕ × ℕ) → Bool
  | [] => true
  | (hi, c, _) :: rest =>
    let lo' := hi + 1
    let k' := (lo' + 1) / 2
    let d := k' - k
    let pop' := pop + popWidth d word
    decide (lo ≤ hi ∧ hi ≤ 1048576 ∧ c ≤ 1 + (k - pop)) && checkCounts (word >>> d) lo' k' pop' rest

private theorem from_checks {n : ℕ} (below : n ≤ 1048576) :
    ∀ (segs : List (ℕ × ℕ × ℕ)) (lo pop : ℕ),
      2 ≤ lo → lo ≤ n →
      pop = population ((lo + 1) / 2) sieveMask →
      checkMargins lo 1048577 segs = true →
      checkCounts (sieveMask >>> ((lo + 1) / 2)) lo ((lo + 1) / 2) pop segs = true →
      (n : ℝ) / (Real.log n - 1) ≤ n.primeCounting
  | [], lo, _, _, start, _, hm, _ => by
    have : lo = 1048577 := of_decide_eq_true hm
    omega
  | (hi, c, e) :: rest, lo, pop, hlo2, start, hpop, hm, hc => by
    obtain ⟨hmNow, hmRest⟩ := Bool.and_eq_true_iff.mp hm
    obtain ⟨hcNow, hcRest⟩ := Bool.and_eq_true_iff.mp hc
    have hcf : lo ≤ hi ∧ hi ≤ 1048576 ∧ c ≤ 1 + ((lo + 1) / 2 - pop) := of_decide_eq_true hcNow
    by_cases within : n ≤ hi
    · have hcnt : c ≤ lo.primeCounting := by
        have hp := primeCount_ge_of_sieve hlo2 (by omega)
        rw [hpop] at hcf
        omega
      exact from_margin start within (hcnt.trans (Nat.monotone_primeCounting start)) hmNow
    · have hk_le : (lo + 1) / 2 ≤ (hi + 1 + 1) / 2 := by omega
      have hshift : (sieveMask >>> ((lo + 1) / 2)) >>> ((hi + 1 + 1) / 2 - (lo + 1) / 2) =
          sieveMask >>> ((hi + 1 + 1) / 2) := by
        rw [← Nat.shiftRight_add]
        congr 1
        omega
      rw [hshift] at hcRest
      refine from_checks below rest (hi + 1)
        (pop + popWidth ((hi + 1 + 1) / 2 - (lo + 1) / 2) (sieveMask >>> ((lo + 1) / 2)))
        (by omega) (by omega) ?_ hmRest hcRest
      rw [hpop, popWidth_exact, ← pop_divide]
      congr 1
      omega

def segs0 : List (ℕ × ℕ × ℕ) := [
  (5398, 711, 6347), (5406, 712, 6348), (5415, 713, 6349), (5424, 714, 6350), (5440, 716, 6351),
  (5464, 719, 6353), (5483, 721, 6356), (5516, 725, 6359), (5543, 728, 6363), (5577, 732, 6367),
  (5613, 736, 6372), (5632, 738, 6376), (5642, 739, 6379), (5659, 741, 6380), (5699, 746, 6382),
  (5736, 750, 6388), (5770, 754, 6392), (5798, 757, 6397), (5824, 760, 6400), (5859, 764, 6404),
  (5909, 770, 6408), (5969, 777, 6414), (6009, 781, 6422), (6037, 784, 6427), (6063, 787, 6430),
  (6090, 790, 6433), (6132, 795, 6437), (6176, 800, 6442), (6213, 804, 6447), (6248, 808, 6451),
  (6285, 812, 6456), (6328, 817, 6460), (6387, 824, 6465), (6457, 832, 6472), (6513, 838, 6480),
  (6551, 842, 6486), (6587, 846, 6490), (6639, 852, 6495), (6676, 856, 6500), (6712, 860, 6504),
  (6763, 866, 6508), (6810, 871, 6514), (6855, 876, 6519), (6900, 881, 6524), (6953, 887, 6529),
  (6998, 892, 6534), (7067, 900, 6539), (7130, 907, 6546), (7194, 914, 6553), (7242, 919, 6560),
  (7304, 926, 6565), (7343, 930, 6571), (7387, 935, 6575), (7416, 938, 6579), (7443, 941, 6582),
  (7455, 942, 6585), (7464, 943, 6586), (7482, 945, 6587), (7500, 947, 6589), (7525, 950, 6590),
  (7553, 953, 6593), (7596, 958, 6596), (7657, 965, 6600), (7712, 971, 6606), (7775, 978, 6611),
  (7838, 985, 6617), (7886, 990, 6623), (7947, 997, 6627), (8003, 1003, 6633), (8042, 1007, 6638),
  (8079, 1011, 6642), (8107, 1014, 6645), (8152, 1019, 6648), (8189, 1023, 6652), (8225, 1027, 6655),
  (8263, 1031, 6659), (8307, 1036, 6662), (8361, 1042, 6666), (8400, 1046, 6671), (8445, 1051, 6674),
  (8490, 1056, 6678), (8520, 1059, 6682), (8549, 1062, 6685), (8584, 1066, 6687), (8612, 1069, 6690),
  (8641, 1072, 6693), (8676, 1076, 6695), (8713, 1080, 6698), (8766, 1086, 6701), (8829, 1093, 6706),
  (8885, 1099, 6711), (8949, 1106, 6716), (9005, 1112, 6721)
]

def segs1 : List (ℕ × ℕ × ℕ) := [
  (9060, 1118, 6725), (9133, 1126, 6730), (9190, 1132, 6736), (9253, 1139, 6740), (9320, 1146, 6746),
  (9384, 1153, 6751), (9449, 1160, 6756), (9539, 1170, 6761), (9639, 1181, 6768), (9726, 1190, 6776),
  (9809, 1199, 6782), (9902, 1209, 6789), (10012, 1221, 6796), (10108, 1231, 6804), (10201, 1241, 6811),
  (10304, 1252, 6818), (10414, 1264, 6825), (10511, 1274, 6833), (10614, 1285, 6840), (10708, 1295, 6847),
  (10802, 1305, 6853), (10897, 1315, 6860), (10991, 1325, 6866), (11078, 1334, 6873), (11153, 1342, 6878),
  (11229, 1350, 6883), (11297, 1357, 6888), (11372, 1365, 6893), (11448, 1373, 6898), (11524, 1381, 6903),
  (11601, 1389, 6908), (11668, 1396, 6913), (11709, 1400, 6917), (11755, 1405, 6919), (11794, 1409, 6922),
  (11833, 1413, 6925), (11896, 1420, 6927), (11946, 1425, 6931), (12010, 1432, 6934), (12085, 1440, 6938),
  (12145, 1446, 6943), (12210, 1453, 6946), (12277, 1460, 6950), (12352, 1468, 6954), (12421, 1475, 6959),
  (12496, 1483, 6963), (12580, 1492, 6967), (12674, 1502, 6972), (12788, 1514, 6978), (12887, 1524, 6985),
  (12965, 1532, 6990), (13068, 1543, 6995), (13191, 1556, 7001), (13323, 1570, 7007), (13433, 1581, 7015),
  (13540, 1592, 7021), (13646, 1603, 7027), (13734, 1612, 7032), (13855, 1625, 7037), (13965, 1636, 7044),
  (14089, 1649, 7050), (14214, 1662, 7056), (14306, 1671, 7063), (14375, 1678, 7067), (14436, 1684, 7071),
  (14520, 1693, 7074), (14589, 1700, 7078), (14667, 1708, 7082), (14754, 1717, 7086), (14858, 1728, 7090),
  (14973, 1740, 7095), (15099, 1753, 7101), (15199, 1763, 7107), (15315, 1775, 7112), (15450, 1789, 7118),
  (15603, 1805, 7124), (15741, 1819, 7131), (15906, 1836, 7138), (16082, 1854, 7146), (16249, 1871, 7154),
  (16415, 1888, 7161), (16548, 1901, 7169), (16686, 1915, 7175), (16824, 1929, 7181), (16944, 1941, 7187),
  (17079, 1955, 7192), (17218, 1969, 7198), (17356, 1983, 7204), (17478, 1995, 7210), (17623, 2010, 7215),
  (17779, 2026, 7221), (17913, 2039, 7228), (18050, 2053, 7233)
]

def segs2 : List (ℕ × ℕ × ℕ) := [
  (18207, 2069, 7239), (18365, 2085, 7245), (18543, 2103, 7252), (18749, 2124, 7259), (18913, 2140, 7267),
  (19039, 2152, 7274), (19148, 2163, 7278), (19243, 2172, 7283), (19340, 2182, 7286), (19432, 2191, 7290),
  (19550, 2203, 7294), (19687, 2217, 7298), (19799, 2228, 7303), (19918, 2240, 7307), (20040, 2252, 7312),
  (20177, 2266, 7316), (20344, 2283, 7321), (20487, 2297, 7327), (20649, 2313, 7333), (20789, 2327, 7338),
  (20939, 2342, 7343), (21075, 2355, 7349), (21225, 2370, 7354), (21384, 2386, 7359), (21526, 2400, 7364),
  (21686, 2416, 7369), (21867, 2434, 7375), (22058, 2453, 7381), (22240, 2471, 7387), (22431, 2490, 7393),
  (22617, 2508, 7400), (22791, 2525, 7406), (23007, 2547, 7411), (23194, 2565, 7418), (23413, 2587, 7424),
  (23619, 2607, 7431), (23825, 2627, 7438), (24046, 2649, 7444), (24299, 2674, 7451), (24564, 2700, 7459),
  (24812, 2724, 7467), (25020, 2744, 7474), (25216, 2763, 7480), (25403, 2781, 7486), (25595, 2800, 7491),
  (25783, 2818, 7497), (25985, 2838, 7502), (26191, 2858, 7508), (26407, 2879, 7514), (26632, 2901, 7520),
  (26831, 2920, 7526), (27057, 2942, 7532), (27292, 2965, 7538), (27528, 2988, 7544), (27732, 3007, 7551),
  (27900, 3023, 7556), (28123, 3045, 7561), (28370, 3069, 7567), (28562, 3087, 7573), (28768, 3107, 7578),
  (29030, 3133, 7583), (29291, 3158, 7590), (29544, 3182, 7597), (29802, 3207, 7603), (30033, 3229, 7609),
  (30236, 3248, 7615), (30453, 3269, 7620), (30653, 3288, 7625), (30843, 3306, 7630), (31043, 3325, 7635),
  (31243, 3344, 7640), (31466, 3366, 7644), (31672, 3385, 7650), (31896, 3407, 7654), (32102, 3426, 7660),
  (32298, 3445, 7664), (32490, 3463, 7669), (32725, 3486, 7673), (32988, 3511, 7679), (33247, 3536, 7684),
  (33521, 3562, 7690), (33794, 3588, 7696), (34116, 3619, 7702), (34386, 3644, 7709), (34708, 3675, 7715),
  (35046, 3707, 7722), (35336, 3734, 7729), (35651, 3764, 7735), (35961, 3793, 7742), (36230, 3818, 7748),
  (36517, 3845, 7754), (36786, 3870, 7760), (37107, 3901, 7765)
]

def segs3 : List (ℕ × ℕ × ℕ) := [
  (37443, 3933, 7771), (37766, 3963, 7778), (38104, 3995, 7784), (38409, 4023, 7791), (38719, 4052, 7797),
  (39019, 4080, 7803), (39315, 4108, 7808), (39636, 4138, 7814), (39957, 4168, 7820), (40288, 4199, 7826),
  (40630, 4231, 7832), (40924, 4258, 7838), (41208, 4284, 7844), (41516, 4313, 7849), (41815, 4341, 7854),
  (42149, 4372, 7860), (42497, 4405, 7865), (42935, 4446, 7872), (43374, 4487, 7879), (43761, 4522, 7887),
  (44137, 4557, 7893), (44548, 4595, 7900), (44945, 4632, 7906), (45348, 4669, 7913), (45752, 4706, 7920),
  (46111, 4739, 7926), (46461, 4771, 7932), (46796, 4802, 7937), (47147, 4834, 7943), (47482, 4865, 7948),
  (47788, 4893, 7953), (48134, 4925, 7958), (48487, 4957, 7964), (48824, 4988, 7969), (49191, 5022, 7974),
  (49555, 5055, 7980), (49953, 5092, 7985), (50357, 5129, 7991), (50772, 5167, 7997), (51158, 5202, 8003),
  (51526, 5235, 8009), (51945, 5274, 8014), (52382, 5314, 8020), (52810, 5353, 8026), (53209, 5389, 8032),
  (53648, 5429, 8038), (54078, 5468, 8044), (54499, 5506, 8050), (54922, 5545, 8055), (55354, 5584, 8061),
  (55786, 5623, 8067), (56189, 5659, 8073), (56635, 5700, 8078), (57109, 5743, 8084), (57633, 5791, 8090),
  (58136, 5836, 8097), (58682, 5886, 8103), (59237, 5936, 8110), (59833, 5990, 8117), (60459, 6047, 8124),
  (61035, 6098, 8132), (61604, 6149, 8139), (62133, 6196, 8146), (62676, 6245, 8152), (63197, 6291, 8159),
  (63680, 6334, 8165), (64226, 6384, 8170), (64770, 6432, 8177), (65246, 6474, 8183), (65733, 6518, 8188),
  (66301, 6569, 8194), (66799, 6613, 8200), (67297, 6657, 8206), (67828, 6705, 8211), (68409, 6757, 8217),
  (68920, 6802, 8223), (69462, 6850, 8229), (69965, 6895, 8234), (70406, 6933, 8240), (70881, 6976, 8244),
  (71355, 7018, 8249), (71891, 7066, 8254), (72458, 7116, 8260), (73025, 7166, 8266), (73634, 7221, 8271),
  (74203, 7270, 8278), (74783, 7322, 8283), (75384, 7375, 8289), (75976, 7427, 8295), (76569, 7479, 8301),
  (77162, 7532, 8306), (77716, 7580, 8312), (78362, 7638, 8317)
]

def segs4 : List (ℕ × ℕ × ℕ) := [
  (78999, 7693, 8324), (79607, 7746, 8330), (80183, 7797, 8335), (80803, 7851, 8341), (81453, 7909, 8346),
  (82125, 7968, 8352), (82809, 8028, 8358), (83545, 8093, 8364), (84242, 8153, 8371), (84929, 8213, 8377),
  (85596, 8271, 8383), (86263, 8329, 8389), (86921, 8387, 8394), (87549, 8441, 8400), (88208, 8499, 8405),
  (88859, 8555, 8411), (89457, 8607, 8416), (90088, 8662, 8421), (90824, 8726, 8427), (91530, 8787, 8433),
  (92247, 8850, 8438), (92944, 8910, 8444), (93737, 8979, 8450), (94510, 9046, 8456), (95284, 9113, 8462),
  (96132, 9187, 8468), (96984, 9260, 8475), (97835, 9334, 8481), (98613, 9401, 8487), (99383, 9467, 8493),
  (100205, 9538, 8499), (101008, 9607, 8505), (101791, 9674, 8511), (102639, 9747, 8517), (103550, 9826, 8523),
  (104337, 9893, 8529), (105167, 9964, 8535), (105987, 10034, 8541), (106819, 10105, 8547), (107691, 10181, 8552),
  (108462, 10246, 8558), (109297, 10317, 8564), (110141, 10390, 8569), (111000, 10463, 8575), (111860, 10536, 8581),
  (112696, 10608, 8586), (113537, 10679, 8592), (114397, 10753, 8597), (115219, 10822, 8603), (116017, 10890, 8608),
  (116890, 10965, 8613), (117704, 11033, 8619), (118537, 11104, 8624), (119370, 11175, 8629), (120205, 11246, 8634),
  (121077, 11319, 8640), (121999, 11398, 8645), (122917, 11475, 8651), (123863, 11556, 8656), (124858, 11640, 8662),
  (125865, 11725, 8668), (126852, 11808, 8674), (127834, 11892, 8679), (128802, 11973, 8685), (129782, 12055, 8691),
  (130834, 12145, 8696), (131892, 12234, 8702), (132897, 12318, 8708), (133937, 12405, 8714), (134928, 12489, 8719),
  (135927, 12572, 8725), (136975, 12661, 8730), (138106, 12756, 8736), (139229, 12850, 8742), (140309, 12940, 8748),
  (141423, 13033, 8754), (142604, 13132, 8760), (143819, 13234, 8766), (144960, 13329, 8772), (146048, 13419, 8778),
  (147151, 13512, 8783), (148253, 13603, 8789), (149348, 13695, 8794), (150507, 13791, 8800), (151722, 13892, 8806),
  (153026, 14001, 8812), (154354, 14112, 8818), (155662, 14221, 8824), (156991, 14330, 8831), (158237, 14433, 8837),
  (159517, 14539, 8843), (160744, 14640, 8849), (162018, 14747, 8854)
]

def segs5 : List (ℕ × ℕ × ℕ) := [
  (163326, 14855, 8860), (164591, 14959, 8866), (165879, 15065, 8872), (167083, 15165, 8877), (168309, 15265, 8883),
  (169471, 15361, 8888), (170558, 15450, 8893), (171745, 15548, 8898), (172922, 15645, 8903), (174156, 15747, 8908),
  (175403, 15850, 8913), (176550, 15942, 8919), (177833, 16048, 8924), (179006, 16144, 8929), (180269, 16248, 8934),
  (181656, 16363, 8939), (182877, 16461, 8945), (184212, 16571, 8950), (185559, 16682, 8955), (186918, 16794, 8960),
  (188380, 16913, 8966), (189787, 17029, 8971), (191264, 17149, 8977), (192720, 17267, 8983), (194188, 17388, 8988),
  (195749, 17515, 8994), (197233, 17635, 9000), (198684, 17754, 9005), (200229, 17879, 9011), (201739, 18003, 9016),
  (203186, 18119, 9022), (204622, 18236, 9027), (206106, 18355, 9033), (207579, 18475, 9038), (209120, 18601, 9043),
  (210666, 18725, 9049), (212369, 18865, 9054), (214043, 19000, 9060), (215708, 19134, 9066), (217304, 19264, 9071),
  (218827, 19385, 9077), (220381, 19511, 9082), (222027, 19645, 9087), (223703, 19779, 9093), (225398, 19917, 9098),
  (227123, 20055, 9104), (228793, 20188, 9110), (230517, 20328, 9115), (232453, 20484, 9121), (234311, 20633, 9127),
  (236070, 20773, 9133), (237780, 20911, 9138), (239377, 21039, 9143), (241000, 21169, 9148), (242647, 21301, 9153),
  (244410, 21443, 9158), (246181, 21583, 9164), (247947, 21725, 9169), (249762, 21871, 9174), (251699, 22025, 9180),
  (253609, 22179, 9185), (255460, 22325, 9191), (257352, 22477, 9196), (259241, 22626, 9202), (261160, 22780, 9207),
  (263020, 22926, 9213), (264794, 23067, 9218), (266627, 23213, 9223), (268451, 23358, 9228), (270403, 23514, 9233),
  (272426, 23676, 9238), (274576, 23846, 9244), (276544, 24000, 9250), (278632, 24167, 9255), (280709, 24330, 9261),
  (282732, 24491, 9266), (284861, 24661, 9271), (287073, 24835, 9277), (289126, 24995, 9283), (291123, 25153, 9288),
  (293216, 25319, 9293), (295253, 25480, 9298), (297211, 25634, 9303), (299160, 25787, 9308), (301017, 25932, 9313),
  (302947, 26083, 9318), (304796, 26230, 9322), (306834, 26390, 9327), (308944, 26556, 9332), (310998, 26717, 9337),
  (313065, 26879, 9342), (315100, 27038, 9347), (317182, 27204, 9351)
]

def segs6 : List (ℕ × ℕ × ℕ) := [
  (319315, 27371, 9356), (321566, 27548, 9361), (323901, 27732, 9366), (326231, 27912, 9372), (328735, 28110, 9377),
  (331234, 28304, 9383), (333744, 28502, 9388), (336307, 28701, 9394), (338862, 28899, 9400), (341498, 29107, 9405),
  (344035, 29303, 9411), (346572, 29502, 9416), (349221, 29707, 9422), (351845, 29913, 9427), (354525, 30120, 9433),
  (357296, 30338, 9438), (359994, 30546, 9444), (362730, 30757, 9450), (365334, 30960, 9455), (368042, 31168, 9461),
  (370805, 31384, 9466), (373401, 31582, 9472), (375992, 31783, 9477), (378634, 31988, 9482), (381231, 32189, 9487),
  (383807, 32388, 9492), (386386, 32587, 9497), (389086, 32796, 9502), (391623, 32991, 9507), (394269, 33195, 9512),
  (397156, 33419, 9517), (399938, 33634, 9522), (402841, 33855, 9528), (405583, 34066, 9533), (408220, 34268, 9538),
  (410859, 34470, 9543), (413562, 34681, 9547), (416207, 34883, 9552), (418950, 35093, 9557), (421780, 35310, 9562),
  (424600, 35526, 9567), (427496, 35748, 9572), (430334, 35965, 9577), (433187, 36183, 9582), (436223, 36416, 9587),
  (439430, 36663, 9592), (442437, 36893, 9597), (445506, 37128, 9602), (448795, 37381, 9607), (451826, 37608, 9613),
  (455086, 37858, 9618), (458109, 38088, 9623), (461194, 38323, 9628), (464175, 38549, 9633), (467111, 38771, 9638),
  (469972, 38991, 9642), (473010, 39221, 9647), (476130, 39462, 9651), (479488, 39718, 9656), (482843, 39969, 9662),
  (486292, 40232, 9667), (489407, 40467, 9672), (492718, 40718, 9677), (496045, 40970, 9682), (499581, 41239, 9687),
  (503060, 41503, 9692), (506482, 41762, 9697), (509968, 42026, 9702), (513458, 42290, 9707), (516963, 42555, 9712),
  (520473, 42820, 9717), (524143, 43098, 9722), (527818, 43376, 9727), (531618, 43664, 9732), (535408, 43946, 9738),
  (539131, 44227, 9743), (542907, 44512, 9748), (546601, 44790, 9753), (550237, 45063, 9758), (553939, 45341, 9763),
  (557693, 45623, 9768), (561377, 45899, 9773), (565200, 46186, 9778), (568855, 46459, 9783), (572465, 46728, 9788),
  (576212, 47013, 9792), (580025, 47298, 9797), (583915, 47589, 9802), (587884, 47886, 9807), (592040, 48198, 9812),
  (595968, 48491, 9817), (600096, 48800, 9822), (604166, 49104, 9827)
]

def segs7 : List (ℕ × ℕ × ℕ) := [
  (608315, 49414, 9832), (612468, 49724, 9837), (616748, 50044, 9842), (621095, 50369, 9847), (625551, 50697, 9853),
  (629931, 51024, 9858), (634131, 51336, 9863), (638285, 51644, 9868), (642554, 51961, 9873), (646593, 52259, 9878),
  (650664, 52565, 9882), (654810, 52871, 9887), (659058, 53185, 9892), (663190, 53495, 9896), (667397, 53805, 9901),
  (671683, 54121, 9906), (675948, 54435, 9911), (680243, 54757, 9915), (684641, 55081, 9920), (689056, 55406, 9925),
  (693499, 55739, 9929), (697922, 56064, 9934), (702512, 56402, 9939), (707006, 56732, 9944), (711627, 57078, 9948),
  (716367, 57427, 9953), (721062, 57772, 9958), (725711, 58113, 9963), (730515, 58466, 9968), (735299, 58817, 9973),
  (740157, 59180, 9977), (745101, 59543, 9982), (749760, 59883, 9987), (754388, 60220, 9992), (759138, 60573, 9996),
  (763786, 60911, 10001), (768544, 61264, 10005), (773528, 61628, 10010), (778516, 61992, 10015), (783509, 62356, 10020),
  (788473, 62724, 10024), (793614, 63099, 10029), (798785, 63476, 10034), (804176, 63870, 10039), (809371, 64255, 10043),
  (814570, 64633, 10048), (819875, 65019, 10053), (825223, 65408, 10058), (830791, 65814, 10063), (836377, 66221, 10068),
  (841954, 66634, 10072), (847373, 67027, 10077), (852924, 67430, 10082), (858481, 67833, 10087), (864043, 68236, 10092),
  (869636, 68641, 10097), (875433, 69069, 10101), (881151, 69483, 10106), (887102, 69915, 10111), (893034, 70345, 10116),
  (898985, 70776, 10121), (905005, 71212, 10126), (910866, 71635, 10131), (917050, 72083, 10136), (923011, 72513, 10141),
  (928969, 72950, 10145), (935107, 73393, 10150), (941366, 73845, 10155), (947542, 74290, 10160), (953685, 74732, 10165),
  (959758, 75176, 10169), (965683, 75600, 10174), (971882, 76045, 10179), (978022, 76493, 10183), (984079, 76926, 10188),
  (990078, 77354, 10193), (995990, 77783, 10197), (1001843, 78207, 10201), (1007934, 78641, 10206), (1014143, 79092, 10210),
  (1020516, 79547, 10215), (1026889, 80010, 10219), (1033427, 80477, 10224), (1039959, 80943, 10229), (1046285, 81401, 10233),
  (1048576, 81865, 10238)
]

def allSegs : List (ℕ × ℕ × ℕ) :=
  segs0 ++ segs1 ++ segs2 ++ segs3 ++ segs4 ++ segs5 ++ segs6 ++ segs7

set_option maxRecDepth 100000 in
private lemma margins0_ok : checkMargins 5393 9006 segs0 = true := by decide +kernel

set_option maxRecDepth 100000 in
private lemma margins1_ok : checkMargins 9006 18051 segs1 = true := by decide +kernel

set_option maxRecDepth 100000 in
private lemma margins2_ok : checkMargins 18051 37108 segs2 = true := by decide +kernel

set_option maxRecDepth 100000 in
private lemma margins3_ok : checkMargins 37108 78363 segs3 = true := by decide +kernel

set_option maxRecDepth 100000 in
private lemma margins4_ok : checkMargins 78363 162019 segs4 = true := by decide +kernel

set_option maxRecDepth 100000 in
private lemma margins5_ok : checkMargins 162019 317183 segs5 = true := by decide +kernel

set_option maxRecDepth 100000 in
private lemma margins6_ok : checkMargins 317183 604167 segs6 = true := by decide +kernel

set_option maxRecDepth 100000 in
private lemma margins7_ok : checkMargins 604167 1048577 segs7 = true := by decide +kernel

private lemma allMargins_ok : checkMargins 5393 1048577 allSegs = true := by
  unfold allSegs
  exact checkMargins_append _ _ _ _ _
    (checkMargins_append _ _ _ _ _
      (checkMargins_append _ _ _ _ _
        (checkMargins_append _ _ _ _ _
          (checkMargins_append _ _ _ _ _
            (checkMargins_append _ _ _ _ _
              (checkMargins_append _ _ _ _ _ margins0_ok margins1_ok)
              margins2_ok)
            margins3_ok)
          margins4_ok)
        margins5_ok)
      margins6_ok)
    margins7_ok

def checkAllCounts : Bool :=
  let m := sieveMask
  let pop0 := popWidth 2697 m
  checkCounts (m >>> 2697) 5393 2697 pop0 allSegs

set_option maxRecDepth 200000 in
private lemma allCounts_ok : checkAllCounts = true := by decide +kernel

private lemma checkAllCounts_eq :
    checkAllCounts = checkCounts (sieveMask >>> 2697) 5393 2697 (popWidth 2697 sieveMask) allSegs := by
  unfold checkAllCounts
  rfl

theorem main_proof : OMA.R_Firoozbakht_firoozbakht_conjecture_consequence_R3_H1_R3.H1 := by
  intro n hlo hhi
  have hcnt : checkCounts (sieveMask >>> 2697) 5393 2697 (popWidth 2697 sieveMask) allSegs = true := by
    rw [← checkAllCounts_eq]
    exact allCounts_ok
  have h5393 : (5393 + 1) / 2 = 2697 := by decide
  rw [← h5393] at hcnt
  exact from_checks hhi allSegs 5393 (popWidth 2697 sieveMask)
    (by decide) hlo (by rw [h5393]; exact popWidth_exact 2697 sieveMask) allMargins_ok hcnt

end OMA.P_Firoozbakht_firoozbakht_conjecture_consequence_R3_H1_R3_H1

theorem OMA.solution : OMA.R_Firoozbakht_firoozbakht_conjecture_consequence_R3_H1_R3.H1 :=
  OMA.P_Firoozbakht_firoozbakht_conjecture_consequence_R3_H1_R3_H1.main_proof

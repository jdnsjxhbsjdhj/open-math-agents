import OMAReductions.R_oeis_a107360_R2
import Mathlib.NumberTheory.LucasLehmer
import Mathlib.Data.Nat.Digits.Lemmas
import Mathlib.NumberTheory.LucasPrimality
import Mathlib.Tactic.IntervalCases

/-! The positive exponent list agrees with Wagstaff, Two Mersenne Prime Conjectures
(2025), Section 2. Every primality assertion below has a kernel-checkable certificate. -/

namespace A107360Finite

/- The modular-residue argument follows the checked Lucas helper from
   proofs/oeis-a113889.R1.H1.R1.H2.lean. -/
private def bitExponent (e : ℕ) (bit : Bool) : ℕ :=
  if bit then e + e + 1 else e + e

private def bitRemainder (a m r : ℕ) (bit : Bool) : ℕ :=
  if bit then ((r * r) % m * (a % m)) % m else (r * r) % m

private theorem checkedBit {a m e r : ℕ} (h : a ^ e % m = r) (bit : Bool) :
    a ^ bitExponent e bit % m = bitRemainder a m r bit := by
  have hdouble : a ^ (e + e) % m = (r * r) % m := by
    rw [pow_add, Nat.mul_mod (a ^ e) (a ^ e) m, h]
  cases bit
  · exact hdouble
  · change a ^ (e + e + 1) % m = ((r * r) % m * (a % m)) % m
    rw [pow_succ, Nat.mul_mod (a ^ (e + e)) a m, hdouble]

private def chunkExponent (e : ℕ) (bits : List Bool) : ℕ := bits.foldl bitExponent e

private def chunkRemainder (a m r : ℕ) (bits : List Bool) : ℕ :=
  bits.foldl (bitRemainder a m) r

private theorem checkedChunk {a m e r e' r' : ℕ} (bits : List Bool)
    (h : a ^ e % m = r) (he : chunkExponent e bits = e')
    (hr : chunkRemainder a m r bits = r') : a ^ e' % m = r' := by
  rw [← he, ← hr]
  clear he hr
  induction bits generalizing e r with
  | nil => exact h
  | cons bit rest ih => exact ih (checkedBit h bit)

private def powerBits (e : ℕ) : List Bool :=
  (Nat.digits 2 e).reverse.map (fun bit => bit != 0)

private theorem certifyPower (a e m r : ℕ)
    (he : chunkExponent 0 (powerBits e) = e)
    (hr : chunkRemainder a m (1 % m) (powerBits e) = r) : a ^ e % m = r :=
  checkedChunk (powerBits e) (by simp) he hr

private theorem remainderAtExponent (a m e e' r : ℕ) (he : e = e')
    (h : a ^ e' % m = r) : a ^ e % m = r := he.symm ▸ h

private theorem remainderNotOneAtExponent (a m e e' r : ℕ) (he : e = e')
    (h : a ^ e' % m = r) (hr : r ≠ 1) : a ^ e % m ≠ 1 :=
  fun ho => hr ((remainderAtExponent a m e e' r he h).symm.trans ho)

private theorem primeFromFactors (p a : ℕ) (factors : List (ℕ × ℕ))
    (hprod : (factors.map (fun qk => qk.1 ^ qk.2)).prod = p - 1)
    (hpow : a ^ (p - 1) % p = 1)
    (hall : ∀ qk ∈ factors, a ^ ((p - 1) / qk.1) % p ≠ 1)
    (hp : 1 < p) (hL : ∀ qk ∈ factors, qk.1.Prime) : p.Prime := by
  have h1 : (1 : ℕ) % p = 1 := Nat.mod_eq_of_lt hp
  apply lucas_primality p (a : ZMod p)
  · rw [← Nat.cast_pow, ← ZMod.natCast_mod, hpow, Nat.cast_one]
  · intro q hq hdvd heq
    rw [← hprod] at hdvd
    obtain ⟨r, hr, hqr⟩ := (Prime.dvd_prod_iff hq.prime).mp hdvd
    obtain ⟨qk, hqk, rfl⟩ := List.mem_map.mp hr
    have hq' : q = qk.1 :=
      (Nat.prime_dvd_prime_iff_eq hq (hL qk hqk)).mp (hq.dvd_of_dvd_pow hqr)
    subst hq'
    apply hall qk hqk
    have h2 := (ZMod.natCast_eq_natCast_iff' (a ^ ((p - 1) / qk.1)) 1 p).mp
      (by rw [Nat.cast_pow, Nat.cast_one]; exact heq)
    rw [h1] at h2
    exact h2

private theorem prime_3 : Nat.Prime 3 := by decide +kernel

private theorem prime_11 : Nat.Prime 11 := by decide +kernel

private theorem prime_43 : Nat.Prime 43 := by decide +kernel

private theorem prime_2 : Nat.Prime 2 := by decide +kernel

private theorem prime_5 : Nat.Prime 5 := by decide +kernel

private theorem prime_7 : Nat.Prime 7 := by decide +kernel

private theorem prime_13 : Nat.Prime 13 := by decide +kernel

set_option maxRecDepth 10000 in
private theorem prime_2731 : Nat.Prime 2731 := by
  refine primeFromFactors 2731 3 [(2, 1), (3, 1), (5, 1), (7, 1), (13, 1)] (by decide +kernel) ?_ ?_ (by decide) ?_
  · exact remainderAtExponent 3 2731 (2731 - 1) 2730 1 (by decide +kernel)
      (certifyPower 3 2730 2731 1 (by decide +kernel) (by decide +kernel))
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    · exact remainderNotOneAtExponent 3 2731
        ((2731 - 1) / ((2, 1) : ℕ × ℕ).1) 1365 2730 (by decide +kernel)
        (certifyPower 3 1365 2731 2730 (by decide +kernel) (by decide +kernel)) (by decide)
    · exact remainderNotOneAtExponent 3 2731
        ((2731 - 1) / ((3, 1) : ℕ × ℕ).1) 910 2284 (by decide +kernel)
        (certifyPower 3 910 2731 2284 (by decide +kernel) (by decide +kernel)) (by decide)
    · exact remainderNotOneAtExponent 3 2731
        ((2731 - 1) / ((5, 1) : ℕ × ℕ).1) 546 1633 (by decide +kernel)
        (certifyPower 3 546 2731 1633 (by decide +kernel) (by decide +kernel)) (by decide)
    · exact remainderNotOneAtExponent 3 2731
        ((2731 - 1) / ((7, 1) : ℕ × ℕ).1) 390 1238 (by decide +kernel)
        (certifyPower 3 390 2731 1238 (by decide +kernel) (by decide +kernel)) (by decide)
    · exact remainderNotOneAtExponent 3 2731
        ((2731 - 1) / ((13, 1) : ℕ × ℕ).1) 210 1024 (by decide +kernel)
        (certifyPower 3 210 2731 1024 (by decide +kernel) (by decide +kernel)) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_5
    · exact prime_7
    · exact prime_13

private theorem prime_17 : Nat.Prime 17 := by decide +kernel

set_option maxRecDepth 10000 in
private theorem prime_257 : Nat.Prime 257 := by
  refine primeFromFactors 257 3 [(2, 8)] (by decide +kernel) ?_ ?_ (by decide) ?_
  · exact remainderAtExponent 3 257 (257 - 1) 256 1 (by decide +kernel)
      (certifyPower 3 256 257 1 (by decide +kernel) (by decide +kernel))
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl
    · exact remainderNotOneAtExponent 3 257
        ((257 - 1) / ((2, 8) : ℕ × ℕ).1) 128 256 (by decide +kernel)
        (certifyPower 3 128 257 256 (by decide +kernel) (by decide +kernel)) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl
    · exact prime_2

set_option maxRecDepth 10000 in
private theorem prime_43691 : Nat.Prime 43691 := by
  refine primeFromFactors 43691 6 [(2, 1), (5, 1), (17, 1), (257, 1)] (by decide +kernel) ?_ ?_ (by decide) ?_
  · exact remainderAtExponent 6 43691 (43691 - 1) 43690 1 (by decide +kernel)
      (certifyPower 6 43690 43691 1 (by decide +kernel) (by decide +kernel))
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · exact remainderNotOneAtExponent 6 43691
        ((43691 - 1) / ((2, 1) : ℕ × ℕ).1) 21845 43690 (by decide +kernel)
        (certifyPower 6 21845 43691 43690 (by decide +kernel) (by decide +kernel)) (by decide)
    · exact remainderNotOneAtExponent 6 43691
        ((43691 - 1) / ((5, 1) : ℕ × ℕ).1) 8738 39106 (by decide +kernel)
        (certifyPower 6 8738 43691 39106 (by decide +kernel) (by decide +kernel)) (by decide)
    · exact remainderNotOneAtExponent 6 43691
        ((43691 - 1) / ((17, 1) : ℕ × ℕ).1) 2570 21845 (by decide +kernel)
        (certifyPower 6 2570 43691 21845 (by decide +kernel) (by decide +kernel)) (by decide)
    · exact remainderNotOneAtExponent 6 43691
        ((43691 - 1) / ((257, 1) : ℕ × ℕ).1) 170 4157 (by decide +kernel)
        (certifyPower 6 170 43691 4157 (by decide +kernel) (by decide +kernel)) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_5
    · exact prime_17
    · exact prime_257

private theorem prime_19 : Nat.Prime 19 := by decide +kernel

private theorem prime_73 : Nat.Prime 73 := by decide +kernel

set_option maxRecDepth 10000 in
private theorem prime_174763 : Nat.Prime 174763 := by
  refine primeFromFactors 174763 17 [(2, 1), (3, 2), (7, 1), (19, 1), (73, 1)] (by decide +kernel) ?_ ?_ (by decide) ?_
  · exact remainderAtExponent 17 174763 (174763 - 1) 174762 1 (by decide +kernel)
      (certifyPower 17 174762 174763 1 (by decide +kernel) (by decide +kernel))
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    · exact remainderNotOneAtExponent 17 174763
        ((174763 - 1) / ((2, 1) : ℕ × ℕ).1) 87381 174762 (by decide +kernel)
        (certifyPower 17 87381 174763 174762 (by decide +kernel) (by decide +kernel)) (by decide)
    · exact remainderNotOneAtExponent 17 174763
        ((174763 - 1) / ((3, 2) : ℕ × ℕ).1) 58254 91079 (by decide +kernel)
        (certifyPower 17 58254 174763 91079 (by decide +kernel) (by decide +kernel)) (by decide)
    · exact remainderNotOneAtExponent 17 174763
        ((174763 - 1) / ((7, 1) : ℕ × ℕ).1) 24966 101386 (by decide +kernel)
        (certifyPower 17 24966 174763 101386 (by decide +kernel) (by decide +kernel)) (by decide)
    · exact remainderNotOneAtExponent 17 174763
        ((174763 - 1) / ((19, 1) : ℕ × ℕ).1) 9198 174755 (by decide +kernel)
        (certifyPower 17 9198 174763 174755 (by decide +kernel) (by decide +kernel)) (by decide)
    · exact remainderNotOneAtExponent 17 174763
        ((174763 - 1) / ((73, 1) : ℕ × ℕ).1) 2394 119245 (by decide +kernel)
        (certifyPower 17 2394 174763 119245 (by decide +kernel) (by decide +kernel)) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_7
    · exact prime_19
    · exact prime_73

private theorem prime_31 : Nat.Prime 31 := by decide +kernel

set_option maxRecDepth 10000 in
private theorem prime_151 : Nat.Prime 151 := by
  refine primeFromFactors 151 6 [(2, 1), (3, 1), (5, 2)] (by decide +kernel) ?_ ?_ (by decide) ?_
  · exact remainderAtExponent 6 151 (151 - 1) 150 1 (by decide +kernel)
      (certifyPower 6 150 151 1 (by decide +kernel) (by decide +kernel))
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · exact remainderNotOneAtExponent 6 151
        ((151 - 1) / ((2, 1) : ℕ × ℕ).1) 75 150 (by decide +kernel)
        (certifyPower 6 75 151 150 (by decide +kernel) (by decide +kernel)) (by decide)
    · exact remainderNotOneAtExponent 6 151
        ((151 - 1) / ((3, 1) : ℕ × ℕ).1) 50 32 (by decide +kernel)
        (certifyPower 6 50 151 32 (by decide +kernel) (by decide +kernel)) (by decide)
    · exact remainderNotOneAtExponent 6 151
        ((151 - 1) / ((5, 2) : ℕ × ℕ).1) 30 59 (by decide +kernel)
        (certifyPower 6 30 151 59 (by decide +kernel) (by decide +kernel)) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_5

set_option maxRecDepth 10000 in
private theorem prime_331 : Nat.Prime 331 := by
  refine primeFromFactors 331 3 [(2, 1), (3, 1), (5, 1), (11, 1)] (by decide +kernel) ?_ ?_ (by decide) ?_
  · exact remainderAtExponent 3 331 (331 - 1) 330 1 (by decide +kernel)
      (certifyPower 3 330 331 1 (by decide +kernel) (by decide +kernel))
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · exact remainderNotOneAtExponent 3 331
        ((331 - 1) / ((2, 1) : ℕ × ℕ).1) 165 330 (by decide +kernel)
        (certifyPower 3 165 331 330 (by decide +kernel) (by decide +kernel)) (by decide)
    · exact remainderNotOneAtExponent 3 331
        ((331 - 1) / ((3, 1) : ℕ × ℕ).1) 110 299 (by decide +kernel)
        (certifyPower 3 110 331 299 (by decide +kernel) (by decide +kernel)) (by decide)
    · exact remainderNotOneAtExponent 3 331
        ((331 - 1) / ((5, 1) : ℕ × ℕ).1) 66 64 (by decide +kernel)
        (certifyPower 3 66 331 64 (by decide +kernel) (by decide +kernel)) (by decide)
    · exact remainderNotOneAtExponent 3 331
        ((331 - 1) / ((11, 1) : ℕ × ℕ).1) 30 270 (by decide +kernel)
        (certifyPower 3 30 331 270 (by decide +kernel) (by decide +kernel)) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_5
    · exact prime_11

set_option maxRecDepth 10000 in
private theorem prime_715827883 : Nat.Prime 715827883 := by
  refine primeFromFactors 715827883 5 [(2, 1), (3, 1), (7, 1), (11, 1), (31, 1), (151, 1), (331, 1)] (by decide +kernel) ?_ ?_ (by decide) ?_
  · exact remainderAtExponent 5 715827883 (715827883 - 1) 715827882 1 (by decide +kernel)
      (certifyPower 5 715827882 715827883 1 (by decide +kernel) (by decide +kernel))
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact remainderNotOneAtExponent 5 715827883
        ((715827883 - 1) / ((2, 1) : ℕ × ℕ).1) 357913941 715827882 (by decide +kernel)
        (certifyPower 5 357913941 715827883 715827882 (by decide +kernel) (by decide +kernel)) (by decide)
    · exact remainderNotOneAtExponent 5 715827883
        ((715827883 - 1) / ((3, 1) : ℕ × ℕ).1) 238609294 151888732 (by decide +kernel)
        (certifyPower 5 238609294 715827883 151888732 (by decide +kernel) (by decide +kernel)) (by decide)
    · exact remainderNotOneAtExponent 5 715827883
        ((715827883 - 1) / ((7, 1) : ℕ × ℕ).1) 102261126 131416656 (by decide +kernel)
        (certifyPower 5 102261126 715827883 131416656 (by decide +kernel) (by decide +kernel)) (by decide)
    · exact remainderNotOneAtExponent 5 715827883
        ((715827883 - 1) / ((11, 1) : ℕ × ℕ).1) 65075262 423957234 (by decide +kernel)
        (certifyPower 5 65075262 715827883 423957234 (by decide +kernel) (by decide +kernel)) (by decide)
    · exact remainderNotOneAtExponent 5 715827883
        ((715827883 - 1) / ((31, 1) : ℕ × ℕ).1) 23091222 4096 (by decide +kernel)
        (certifyPower 5 23091222 715827883 4096 (by decide +kernel) (by decide +kernel)) (by decide)
    · exact remainderNotOneAtExponent 5 715827883
        ((715827883 - 1) / ((151, 1) : ℕ × ℕ).1) 4740582 451339760 (by decide +kernel)
        (certifyPower 5 4740582 715827883 451339760 (by decide +kernel) (by decide +kernel)) (by decide)
    · exact remainderNotOneAtExponent 5 715827883
        ((715827883 - 1) / ((331, 1) : ℕ × ℕ).1) 2162622 446444286 (by decide +kernel)
        (certifyPower 5 2162622 715827883 446444286 (by decide +kernel) (by decide +kernel)) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_7
    · exact prime_11
    · exact prime_31
    · exact prime_151
    · exact prime_331

private theorem prime_41 : Nat.Prime 41 := by decide +kernel

private theorem prime_61 : Nat.Prime 61 := by decide +kernel

set_option maxRecDepth 10000 in
private theorem prime_1321 : Nat.Prime 1321 := by
  refine primeFromFactors 1321 13 [(2, 3), (3, 1), (5, 1), (11, 1)] (by decide +kernel) ?_ ?_ (by decide) ?_
  · exact remainderAtExponent 13 1321 (1321 - 1) 1320 1 (by decide +kernel)
      (certifyPower 13 1320 1321 1 (by decide +kernel) (by decide +kernel))
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · exact remainderNotOneAtExponent 13 1321
        ((1321 - 1) / ((2, 3) : ℕ × ℕ).1) 660 1320 (by decide +kernel)
        (certifyPower 13 660 1321 1320 (by decide +kernel) (by decide +kernel)) (by decide)
    · exact remainderNotOneAtExponent 13 1321
        ((1321 - 1) / ((3, 1) : ℕ × ℕ).1) 440 297 (by decide +kernel)
        (certifyPower 13 440 1321 297 (by decide +kernel) (by decide +kernel)) (by decide)
    · exact remainderNotOneAtExponent 13 1321
        ((1321 - 1) / ((5, 1) : ℕ × ℕ).1) 264 133 (by decide +kernel)
        (certifyPower 13 264 1321 133 (by decide +kernel) (by decide +kernel)) (by decide)
    · exact remainderNotOneAtExponent 13 1321
        ((1321 - 1) / ((11, 1) : ℕ × ℕ).1) 120 925 (by decide +kernel)
        (certifyPower 13 120 1321 925 (by decide +kernel) (by decide +kernel)) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_5
    · exact prime_11

set_option maxRecDepth 10000 in
private theorem prime_768614336404564651 : Nat.Prime 768614336404564651 := by
  refine primeFromFactors 768614336404564651 3 [(2, 1), (3, 1), (5, 2), (7, 1), (11, 1), (13, 1), (31, 1), (41, 1), (61, 1), (151, 1), (331, 1), (1321, 1)] (by decide +kernel) ?_ ?_ (by decide) ?_
  · exact remainderAtExponent 3 768614336404564651 (768614336404564651 - 1) 768614336404564650 1 (by decide +kernel)
      (certifyPower 3 768614336404564650 768614336404564651 1 (by decide +kernel) (by decide +kernel))
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact remainderNotOneAtExponent 3 768614336404564651
        ((768614336404564651 - 1) / ((2, 1) : ℕ × ℕ).1) 384307168202282325 768614336404564650 (by decide +kernel)
        (certifyPower 3 384307168202282325 768614336404564651 768614336404564650 (by decide +kernel) (by decide +kernel)) (by decide)
    · exact remainderNotOneAtExponent 3 768614336404564651
        ((768614336404564651 - 1) / ((3, 1) : ℕ × ℕ).1) 256204778801521550 243065045915817725 (by decide +kernel)
        (certifyPower 3 256204778801521550 768614336404564651 243065045915817725 (by decide +kernel) (by decide +kernel)) (by decide)
    · exact remainderNotOneAtExponent 3 768614336404564651
        ((768614336404564651 - 1) / ((5, 2) : ℕ × ℕ).1) 153722867280912930 754529885435533861 (by decide +kernel)
        (certifyPower 3 153722867280912930 768614336404564651 754529885435533861 (by decide +kernel) (by decide +kernel)) (by decide)
    · exact remainderNotOneAtExponent 3 768614336404564651
        ((768614336404564651 - 1) / ((7, 1) : ℕ × ℕ).1) 109802048057794950 3782361620868430 (by decide +kernel)
        (certifyPower 3 109802048057794950 768614336404564651 3782361620868430 (by decide +kernel) (by decide +kernel)) (by decide)
    · exact remainderNotOneAtExponent 3 768614336404564651
        ((768614336404564651 - 1) / ((11, 1) : ℕ × ℕ).1) 69874030582233150 258177292182522579 (by decide +kernel)
        (certifyPower 3 69874030582233150 768614336404564651 258177292182522579 (by decide +kernel) (by decide +kernel)) (by decide)
    · exact remainderNotOneAtExponent 3 768614336404564651
        ((768614336404564651 - 1) / ((13, 1) : ℕ × ℕ).1) 59124179723428050 89030510150922805 (by decide +kernel)
        (certifyPower 3 59124179723428050 768614336404564651 89030510150922805 (by decide +kernel) (by decide +kernel)) (by decide)
    · exact remainderNotOneAtExponent 3 768614336404564651
        ((768614336404564651 - 1) / ((31, 1) : ℕ × ℕ).1) 24794010851760150 478446363355159889 (by decide +kernel)
        (certifyPower 3 24794010851760150 768614336404564651 478446363355159889 (by decide +kernel) (by decide +kernel)) (by decide)
    · exact remainderNotOneAtExponent 3 768614336404564651
        ((768614336404564651 - 1) / ((41, 1) : ℕ × ℕ).1) 18746691131818650 16212047901619696 (by decide +kernel)
        (certifyPower 3 18746691131818650 768614336404564651 16212047901619696 (by decide +kernel) (by decide +kernel)) (by decide)
    · exact remainderNotOneAtExponent 3 768614336404564651
        ((768614336404564651 - 1) / ((61, 1) : ℕ × ℕ).1) 12600235023025650 759607137149823659 (by decide +kernel)
        (certifyPower 3 12600235023025650 768614336404564651 759607137149823659 (by decide +kernel) (by decide +kernel)) (by decide)
    · exact remainderNotOneAtExponent 3 768614336404564651
        ((768614336404564651 - 1) / ((151, 1) : ℕ × ℕ).1) 5090161168242150 273041510166617890 (by decide +kernel)
        (certifyPower 3 5090161168242150 768614336404564651 273041510166617890 (by decide +kernel) (by decide +kernel)) (by decide)
    · exact remainderNotOneAtExponent 3 768614336404564651
        ((768614336404564651 - 1) / ((331, 1) : ℕ × ℕ).1) 2322097693065150 106391769181428972 (by decide +kernel)
        (certifyPower 3 2322097693065150 768614336404564651 106391769181428972 (by decide +kernel) (by decide +kernel)) (by decide)
    · exact remainderNotOneAtExponent 3 768614336404564651
        ((768614336404564651 - 1) / ((1321, 1) : ℕ × ℕ).1) 581842798186650 348054768387184126 (by decide +kernel)
        (certifyPower 3 581842798186650 768614336404564651 348054768387184126 (by decide +kernel) (by decide +kernel)) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_5
    · exact prime_7
    · exact prime_11
    · exact prime_13
    · exact prime_31
    · exact prime_41
    · exact prime_61
    · exact prime_151
    · exact prime_331
    · exact prime_1321

set_option maxRecDepth 10000 in
private theorem prime_127 : Nat.Prime 127 := by
  refine primeFromFactors 127 3 [(2, 1), (3, 2), (7, 1)] (by decide +kernel) ?_ ?_ (by decide) ?_
  · exact remainderAtExponent 3 127 (127 - 1) 126 1 (by decide +kernel)
      (certifyPower 3 126 127 1 (by decide +kernel) (by decide +kernel))
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · exact remainderNotOneAtExponent 3 127
        ((127 - 1) / ((2, 1) : ℕ × ℕ).1) 63 126 (by decide +kernel)
        (certifyPower 3 63 127 126 (by decide +kernel) (by decide +kernel)) (by decide)
    · exact remainderNotOneAtExponent 3 127
        ((127 - 1) / ((3, 2) : ℕ × ℕ).1) 42 107 (by decide +kernel)
        (certifyPower 3 42 127 107 (by decide +kernel) (by decide +kernel)) (by decide)
    · exact remainderNotOneAtExponent 3 127
        ((127 - 1) / ((7, 1) : ℕ × ℕ).1) 18 4 (by decide +kernel)
        (certifyPower 3 18 127 4 (by decide +kernel) (by decide +kernel)) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_7

set_option maxRecDepth 10000 in
private theorem prime_337 : Nat.Prime 337 := by
  refine primeFromFactors 337 10 [(2, 4), (3, 1), (7, 1)] (by decide +kernel) ?_ ?_ (by decide) ?_
  · exact remainderAtExponent 10 337 (337 - 1) 336 1 (by decide +kernel)
      (certifyPower 10 336 337 1 (by decide +kernel) (by decide +kernel))
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · exact remainderNotOneAtExponent 10 337
        ((337 - 1) / ((2, 4) : ℕ × ℕ).1) 168 336 (by decide +kernel)
        (certifyPower 10 168 337 336 (by decide +kernel) (by decide +kernel)) (by decide)
    · exact remainderNotOneAtExponent 10 337
        ((337 - 1) / ((3, 1) : ℕ × ℕ).1) 112 128 (by decide +kernel)
        (certifyPower 10 112 337 128 (by decide +kernel) (by decide +kernel)) (by decide)
    · exact remainderNotOneAtExponent 10 337
        ((337 - 1) / ((7, 1) : ℕ × ℕ).1) 48 175 (by decide +kernel)
        (certifyPower 10 48 337 175 (by decide +kernel) (by decide +kernel)) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_7

set_option maxRecDepth 10000 in
private theorem prime_5419 : Nat.Prime 5419 := by
  refine primeFromFactors 5419 3 [(2, 1), (3, 2), (7, 1), (43, 1)] (by decide +kernel) ?_ ?_ (by decide) ?_
  · exact remainderAtExponent 3 5419 (5419 - 1) 5418 1 (by decide +kernel)
      (certifyPower 3 5418 5419 1 (by decide +kernel) (by decide +kernel))
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · exact remainderNotOneAtExponent 3 5419
        ((5419 - 1) / ((2, 1) : ℕ × ℕ).1) 2709 5418 (by decide +kernel)
        (certifyPower 3 2709 5419 5418 (by decide +kernel) (by decide +kernel)) (by decide)
    · exact remainderNotOneAtExponent 3 5419
        ((5419 - 1) / ((3, 2) : ℕ × ℕ).1) 1806 5291 (by decide +kernel)
        (certifyPower 3 1806 5419 5291 (by decide +kernel) (by decide +kernel)) (by decide)
    · exact remainderNotOneAtExponent 3 5419
        ((5419 - 1) / ((7, 1) : ℕ × ℕ).1) 774 64 (by decide +kernel)
        (certifyPower 3 774 5419 64 (by decide +kernel) (by decide +kernel)) (by decide)
    · exact remainderNotOneAtExponent 3 5419
        ((5419 - 1) / ((43, 1) : ℕ × ℕ).1) 126 4406 (by decide +kernel)
        (certifyPower 3 126 5419 4406 (by decide +kernel) (by decide +kernel)) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_7
    · exact prime_43

private theorem prime_23 : Nat.Prime 23 := by decide +kernel

set_option maxRecDepth 10000 in
private theorem prime_92737 : Nat.Prime 92737 := by
  refine primeFromFactors 92737 5 [(2, 6), (3, 2), (7, 1), (23, 1)] (by decide +kernel) ?_ ?_ (by decide) ?_
  · exact remainderAtExponent 5 92737 (92737 - 1) 92736 1 (by decide +kernel)
      (certifyPower 5 92736 92737 1 (by decide +kernel) (by decide +kernel))
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · exact remainderNotOneAtExponent 5 92737
        ((92737 - 1) / ((2, 6) : ℕ × ℕ).1) 46368 92736 (by decide +kernel)
        (certifyPower 5 46368 92737 92736 (by decide +kernel) (by decide +kernel)) (by decide)
    · exact remainderNotOneAtExponent 5 92737
        ((92737 - 1) / ((3, 2) : ℕ × ℕ).1) 30912 35798 (by decide +kernel)
        (certifyPower 5 30912 92737 35798 (by decide +kernel) (by decide +kernel)) (by decide)
    · exact remainderNotOneAtExponent 5 92737
        ((92737 - 1) / ((7, 1) : ℕ × ℕ).1) 13248 8173 (by decide +kernel)
        (certifyPower 5 13248 92737 8173 (by decide +kernel) (by decide +kernel)) (by decide)
    · exact remainderNotOneAtExponent 5 92737
        ((92737 - 1) / ((23, 1) : ℕ × ℕ).1) 4032 1674 (by decide +kernel)
        (certifyPower 5 4032 92737 1674 (by decide +kernel) (by decide +kernel)) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_7
    · exact prime_23

set_option maxRecDepth 10000 in
private theorem prime_1289 : Nat.Prime 1289 := by
  refine primeFromFactors 1289 6 [(2, 3), (7, 1), (23, 1)] (by decide +kernel) ?_ ?_ (by decide) ?_
  · exact remainderAtExponent 6 1289 (1289 - 1) 1288 1 (by decide +kernel)
      (certifyPower 6 1288 1289 1 (by decide +kernel) (by decide +kernel))
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · exact remainderNotOneAtExponent 6 1289
        ((1289 - 1) / ((2, 3) : ℕ × ℕ).1) 644 1288 (by decide +kernel)
        (certifyPower 6 644 1289 1288 (by decide +kernel) (by decide +kernel)) (by decide)
    · exact remainderNotOneAtExponent 6 1289
        ((1289 - 1) / ((7, 1) : ℕ × ℕ).1) 184 1085 (by decide +kernel)
        (certifyPower 6 184 1289 1085 (by decide +kernel) (by decide +kernel)) (by decide)
    · exact remainderNotOneAtExponent 6 1289
        ((1289 - 1) / ((23, 1) : ℕ × ℕ).1) 56 916 (by decide +kernel)
        (certifyPower 6 56 1289 916 (by decide +kernel) (by decide +kernel)) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · exact prime_2
    · exact prime_7
    · exact prime_23

set_option maxRecDepth 10000 in
private theorem prime_649657 : Nat.Prime 649657 := by
  refine primeFromFactors 649657 5 [(2, 3), (3, 2), (7, 1), (1289, 1)] (by decide +kernel) ?_ ?_ (by decide) ?_
  · exact remainderAtExponent 5 649657 (649657 - 1) 649656 1 (by decide +kernel)
      (certifyPower 5 649656 649657 1 (by decide +kernel) (by decide +kernel))
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · exact remainderNotOneAtExponent 5 649657
        ((649657 - 1) / ((2, 3) : ℕ × ℕ).1) 324828 649656 (by decide +kernel)
        (certifyPower 5 324828 649657 649656 (by decide +kernel) (by decide +kernel)) (by decide)
    · exact remainderNotOneAtExponent 5 649657
        ((649657 - 1) / ((3, 2) : ℕ × ℕ).1) 216552 501475 (by decide +kernel)
        (certifyPower 5 216552 649657 501475 (by decide +kernel) (by decide +kernel)) (by decide)
    · exact remainderNotOneAtExponent 5 649657
        ((649657 - 1) / ((7, 1) : ℕ × ℕ).1) 92808 113858 (by decide +kernel)
        (certifyPower 5 92808 649657 113858 (by decide +kernel) (by decide +kernel)) (by decide)
    · exact remainderNotOneAtExponent 5 649657
        ((649657 - 1) / ((1289, 1) : ℕ × ℕ).1) 504 618205 (by decide +kernel)
        (certifyPower 5 504 649657 618205 (by decide +kernel) (by decide +kernel)) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_7
    · exact prime_1289

set_option maxRecDepth 10000 in
private theorem prime_699053 : Nat.Prime 699053 := by
  refine primeFromFactors 699053 2 [(2, 2), (174763, 1)] (by decide +kernel) ?_ ?_ (by decide) ?_
  · exact remainderAtExponent 2 699053 (699053 - 1) 699052 1 (by decide +kernel)
      (certifyPower 2 699052 699053 1 (by decide +kernel) (by decide +kernel))
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl
    · exact remainderNotOneAtExponent 2 699053
        ((699053 - 1) / ((2, 2) : ℕ × ℕ).1) 349526 699052 (by decide +kernel)
        (certifyPower 2 349526 699053 699052 (by decide +kernel) (by decide +kernel)) (by decide)
    · exact remainderNotOneAtExponent 2 699053
        ((699053 - 1) / ((174763, 1) : ℕ × ℕ).1) 4 16 (by decide +kernel)
        (certifyPower 2 4 699053 16 (by decide +kernel) (by decide +kernel)) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl
    · exact prime_2
    · exact prime_174763

set_option maxRecDepth 10000 in
private theorem prime_77158673929 : Nat.Prime 77158673929 := by
  refine primeFromFactors 77158673929 11 [(2, 3), (3, 3), (7, 1), (73, 1), (699053, 1)] (by decide +kernel) ?_ ?_ (by decide) ?_
  · exact remainderAtExponent 11 77158673929 (77158673929 - 1) 77158673928 1 (by decide +kernel)
      (certifyPower 11 77158673928 77158673929 1 (by decide +kernel) (by decide +kernel))
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    · exact remainderNotOneAtExponent 11 77158673929
        ((77158673929 - 1) / ((2, 3) : ℕ × ℕ).1) 38579336964 77158673928 (by decide +kernel)
        (certifyPower 11 38579336964 77158673929 77158673928 (by decide +kernel) (by decide +kernel)) (by decide)
    · exact remainderNotOneAtExponent 11 77158673929
        ((77158673929 - 1) / ((3, 3) : ℕ × ℕ).1) 25719557976 2097151 (by decide +kernel)
        (certifyPower 11 25719557976 77158673929 2097151 (by decide +kernel) (by decide +kernel)) (by decide)
    · exact remainderNotOneAtExponent 11 77158673929
        ((77158673929 - 1) / ((7, 1) : ℕ × ℕ).1) 11022667704 8589930496 (by decide +kernel)
        (certifyPower 11 11022667704 77158673929 8589930496 (by decide +kernel) (by decide +kernel)) (by decide)
    · exact remainderNotOneAtExponent 11 77158673929
        ((77158673929 - 1) / ((73, 1) : ℕ × ℕ).1) 1056968136 73884964140 (by decide +kernel)
        (certifyPower 11 1056968136 77158673929 73884964140 (by decide +kernel) (by decide +kernel)) (by decide)
    · exact remainderNotOneAtExponent 11 77158673929
        ((77158673929 - 1) / ((699053, 1) : ℕ × ℕ).1) 110376 43682531219 (by decide +kernel)
        (certifyPower 11 110376 77158673929 43682531219 (by decide +kernel) (by decide +kernel)) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_7
    · exact prime_73
    · exact prime_699053

set_option maxRecDepth 10000 in
private theorem prime_56713727820156410577229101238628035243 : Nat.Prime 56713727820156410577229101238628035243 := by
  refine primeFromFactors 56713727820156410577229101238628035243 3 [(2, 1), (3, 2), (7, 2), (19, 1), (43, 1), (73, 1), (127, 1), (337, 1), (5419, 1), (92737, 1), (649657, 1), (77158673929, 1)] (by decide +kernel) ?_ ?_ (by decide) ?_
  · exact remainderAtExponent 3 56713727820156410577229101238628035243 (56713727820156410577229101238628035243 - 1) 56713727820156410577229101238628035242 1 (by decide +kernel)
      (certifyPower 3 56713727820156410577229101238628035242 56713727820156410577229101238628035243 1 (by decide +kernel) (by decide +kernel))
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact remainderNotOneAtExponent 3 56713727820156410577229101238628035243
        ((56713727820156410577229101238628035243 - 1) / ((2, 1) : ℕ × ℕ).1) 28356863910078205288614550619314017621 56713727820156410577229101238628035242 (by decide +kernel)
        (certifyPower 3 28356863910078205288614550619314017621 56713727820156410577229101238628035243 56713727820156410577229101238628035242 (by decide +kernel) (by decide +kernel)) (by decide)
    · exact remainderNotOneAtExponent 3 56713727820156410577229101238628035243
        ((56713727820156410577229101238628035243 - 1) / ((3, 2) : ℕ × ℕ).1) 18904575940052136859076367079542678414 13898838222708156118891936879880683890 (by decide +kernel)
        (certifyPower 3 18904575940052136859076367079542678414 56713727820156410577229101238628035243 13898838222708156118891936879880683890 (by decide +kernel) (by decide +kernel)) (by decide)
    · exact remainderNotOneAtExponent 3 56713727820156410577229101238628035243
        ((56713727820156410577229101238628035243 - 1) / ((7, 2) : ℕ × ℕ).1) 8101961117165201511032728748375433606 22413134788282663057132454040641006030 (by decide +kernel)
        (certifyPower 3 8101961117165201511032728748375433606 56713727820156410577229101238628035243 22413134788282663057132454040641006030 (by decide +kernel) (by decide +kernel)) (by decide)
    · exact remainderNotOneAtExponent 3 56713727820156410577229101238628035243
        ((56713727820156410577229101238628035243 - 1) / ((19, 1) : ℕ × ℕ).1) 2984933043166126872485742170454107118 21686871186406268342679139743340261140 (by decide +kernel)
        (certifyPower 3 2984933043166126872485742170454107118 56713727820156410577229101238628035243 21686871186406268342679139743340261140 (by decide +kernel) (by decide +kernel)) (by decide)
    · exact remainderNotOneAtExponent 3 56713727820156410577229101238628035243
        ((56713727820156410577229101238628035243 - 1) / ((43, 1) : ℕ × ℕ).1) 1318923902794335129703002354386698494 48481389567981860097400250027525513468 (by decide +kernel)
        (certifyPower 3 1318923902794335129703002354386698494 56713727820156410577229101238628035243 48481389567981860097400250027525513468 (by decide +kernel) (by decide +kernel)) (by decide)
    · exact remainderNotOneAtExponent 3 56713727820156410577229101238628035243
        ((56713727820156410577229101238628035243 - 1) / ((73, 1) : ℕ × ℕ).1) 776900381098033021605878099159288154 54360113558161921598803107142848346327 (by decide +kernel)
        (certifyPower 3 776900381098033021605878099159288154 56713727820156410577229101238628035243 54360113558161921598803107142848346327 (by decide +kernel) (by decide +kernel)) (by decide)
    · exact remainderNotOneAtExponent 3 56713727820156410577229101238628035243
        ((56713727820156410577229101238628035243 - 1) / ((127, 1) : ℕ × ℕ).1) 446564785985483547852197647548252246 1024 (by decide +kernel)
        (certifyPower 3 446564785985483547852197647548252246 56713727820156410577229101238628035243 1024 (by decide +kernel) (by decide +kernel)) (by decide)
    · exact remainderNotOneAtExponent 3 56713727820156410577229101238628035243
        ((56713727820156410577229101238628035243 - 1) / ((337, 1) : ℕ × ℕ).1) 168289993531621396371599706939549066 16262741045374821133307621766389701814 (by decide +kernel)
        (certifyPower 3 168289993531621396371599706939549066 56713727820156410577229101238628035243 16262741045374821133307621766389701814 (by decide +kernel) (by decide +kernel)) (by decide)
    · exact remainderNotOneAtExponent 3 56713727820156410577229101238628035243
        ((56713727820156410577229101238628035243 - 1) / ((5419, 1) : ℕ × ℕ).1) 10465718365040858198418361549848318 47545762000174170391976693409797500763 (by decide +kernel)
        (certifyPower 3 10465718365040858198418361549848318 56713727820156410577229101238628035243 47545762000174170391976693409797500763 (by decide +kernel) (by decide +kernel)) (by decide)
    · exact remainderNotOneAtExponent 3 56713727820156410577229101238628035243
        ((56713727820156410577229101238628035243 - 1) / ((92737, 1) : ℕ × ℕ).1) 611554480090540028006395518925866 25499935037649012188329682365827475352 (by decide +kernel)
        (certifyPower 3 611554480090540028006395518925866 56713727820156410577229101238628035243 25499935037649012188329682365827475352 (by decide +kernel) (by decide +kernel)) (by decide)
    · exact remainderNotOneAtExponent 3 56713727820156410577229101238628035243
        ((56713727820156410577229101238628035243 - 1) / ((649657, 1) : ℕ × ℕ).1) 87297955413635827178386596678906 31216958263131545345602498431503910922 (by decide +kernel)
        (certifyPower 3 87297955413635827178386596678906 56713727820156410577229101238628035243 31216958263131545345602498431503910922 (by decide +kernel) (by decide +kernel)) (by decide)
    · exact remainderNotOneAtExponent 3 56713727820156410577229101238628035243
        ((56713727820156410577229101238628035243 - 1) / ((77158673929, 1) : ℕ × ℕ).1) 735027248813831938623143898 4890363098866336102523420127418625199 (by decide +kernel)
        (certifyPower 3 735027248813831938623143898 56713727820156410577229101238628035243 4890363098866336102523420127418625199 (by decide +kernel) (by decide +kernel)) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_7
    · exact prime_19
    · exact prime_43
    · exact prime_73
    · exact prime_127
    · exact prime_337
    · exact prime_5419
    · exact prime_92737
    · exact prime_649657
    · exact prime_77158673929


open OMA.S_oeis_a107360 (NA)

private abbrev boundedShape (p : ℕ) : Prop :=
  ∃ k : Fin 8, p = 2^k.val+1 ∨ p+1 = 2^k.val ∨ p = 4^k.val+3 ∨ p+3 = 4^k.val

private theorem boundedShape_of_NA {p : ℕ} (hp : p ≤ 127) (h : NA p) :
    boundedShape p := by
  obtain ⟨k, form⟩ := h
  have hk : k < 8 := by
    by_contra! hlarge
    have h2 := Nat.pow_le_pow_right (by decide : 0 < 2) hlarge
    have h4 := Nat.pow_le_pow_right (by decide : 0 < 4) hlarge
    rcases form with h | h | h | h <;> omega
  exact ⟨⟨k, hk⟩, form⟩

private theorem mersenne_pos {p : ℕ} (hp : 1 < p) (h : LucasLehmer.LucasLehmerTest p) :
    (2^p-1).Prime :=
  lucas_lehmer_sufficiency p hp h

private theorem mersenne_neg {p : ℕ} (hp : 3 ≤ p) (h : ¬ LucasLehmer.LucasLehmerTest p) :
    ¬ (2^p-1).Prime :=
  fun hprime => h (lucas_lehmer_necessity p hp hprime)

private abbrev wPrime (p : ℕ) : Prop := ((2^p+1)/3).Prime
private abbrev mPrime (p : ℕ) : Prop := (2^p-1).Prime
private def hits : Finset ℕ := {3, 5, 7, 13, 17, 19, 31, 61, 127}

private theorem from_positive {p : ℕ} (hNA : NA p) (hm : mPrime p) (hw : wPrime p)
    (hp : p ∈ hits) :
    (((NA p ∧ mPrime p) → wPrime p) ∧ ((NA p ∧ wPrime p) → mPrime p) ∧
      ((mPrime p ∧ wPrime p) → NA p)) ∧
      ((NA p ∧ mPrime p ∧ wPrime p) ↔ p ∈ hits) :=
  ⟨⟨fun _ => hw, fun _ => hm, fun _ => hNA⟩,
    ⟨fun _ => hp, fun _ => ⟨hNA, hm, hw⟩⟩⟩

private theorem from_negative {p : ℕ} (hm : ¬ mPrime p)
    (hw : NA p → ¬ wPrime p) (hp : p ∉ hits) :
    (((NA p ∧ mPrime p) → wPrime p) ∧ ((NA p ∧ wPrime p) → mPrime p) ∧
      ((mPrime p ∧ wPrime p) → NA p)) ∧
      ((NA p ∧ mPrime p ∧ wPrime p) ↔ p ∈ hits) :=
  ⟨⟨fun h => (hm h.2).elim, fun h => (hw h.1 h.2).elim, fun h => (hm h.1).elim⟩,
    ⟨fun h => (hm h.2.1).elim, fun h => (hp h).elim⟩⟩

private theorem from_no_shape_and_composite_quotient {p : ℕ} (hNA : ¬ NA p)
    (hw : ¬ wPrime p) (hp : p ∉ hits) :
    (((NA p ∧ mPrime p) → wPrime p) ∧ ((NA p ∧ wPrime p) → mPrime p) ∧
      ((mPrime p ∧ wPrime p) → NA p)) ∧
      ((NA p ∧ mPrime p ∧ wPrime p) ↔ p ∈ hits) :=
  ⟨⟨fun h => (hNA h.1).elim, fun h => (hNA h.1).elim, fun h => (hw h.2).elim⟩,
    ⟨fun h => (hNA h.1).elim, fun h => (hp h).elim⟩⟩

private theorem wagstaff_composite (p d : ℕ) (hd : d ∣ (2^p+1)/3)
    (h2 : 2 ≤ d) (hlt : d < (2^p+1)/3) : ¬ wPrime p :=
  Nat.not_prime_of_dvd_of_lt hd h2 hlt

set_option maxHeartbeats 6000000 in
private theorem finite : OMA.R_oeis_a107360_R2.H1 := by
  intro p hcap ho
  obtain ⟨k, rfl⟩ := ho
  have hk : k ≤ 63 := by omega
  clear hcap
  interval_cases k
  · exact from_negative (p := 1) (by decide) (fun _ => by decide) (by decide +kernel)
  · exact from_positive (p := 3) ⟨1, Or.inl rfl⟩
      (mersenne_pos (by decide) (by norm_num)) prime_3 (by decide +kernel)
  · exact from_positive (p := 5) ⟨2, Or.inl rfl⟩
      (mersenne_pos (by decide) (by norm_num)) prime_11 (by decide +kernel)
  · exact from_positive (p := 7) ⟨1, Or.inr (Or.inr (Or.inl rfl))⟩
      (mersenne_pos (by decide) (by norm_num)) prime_43 (by decide +kernel)
  · exact from_negative (p := 9) (mersenne_neg (by decide) (by norm_num))
      (fun _ => wagstaff_composite 9 3 (by decide +kernel) (by decide) (by decide +kernel))
      (by decide +kernel)
  · exact from_negative (p := 11) (mersenne_neg (by decide) (by norm_num))
      (fun h => ((by decide +kernel : ¬ boundedShape 11) (boundedShape_of_NA (by decide) h)).elim)
      (by decide +kernel)
  · exact from_positive (p := 13) ⟨2, Or.inr (Or.inr (Or.inr rfl))⟩
      (mersenne_pos (by decide) (by norm_num)) prime_2731 (by decide +kernel)
  · exact from_negative (p := 15) (mersenne_neg (by decide) (by norm_num))
      (fun _ => wagstaff_composite 15 3 (by decide +kernel) (by decide) (by decide +kernel))
      (by decide +kernel)
  · exact from_positive (p := 17) ⟨4, Or.inl rfl⟩
      (mersenne_pos (by decide) (by norm_num)) prime_43691 (by decide +kernel)
  · exact from_positive (p := 19) ⟨2, Or.inr (Or.inr (Or.inl rfl))⟩
      (mersenne_pos (by decide) (by norm_num)) prime_174763 (by decide +kernel)
  · exact from_negative (p := 21) (mersenne_neg (by decide) (by norm_num))
      (fun h => ((by decide +kernel : ¬ boundedShape 21) (boundedShape_of_NA (by decide) h)).elim)
      (by decide +kernel)
  · exact from_negative (p := 23) (mersenne_neg (by decide) (by norm_num))
      (fun h => ((by decide +kernel : ¬ boundedShape 23) (boundedShape_of_NA (by decide) h)).elim)
      (by decide +kernel)
  · exact from_negative (p := 25) (mersenne_neg (by decide) (by norm_num))
      (fun h => ((by decide +kernel : ¬ boundedShape 25) (boundedShape_of_NA (by decide) h)).elim)
      (by decide +kernel)
  · exact from_negative (p := 27) (mersenne_neg (by decide) (by norm_num))
      (fun h => ((by decide +kernel : ¬ boundedShape 27) (boundedShape_of_NA (by decide) h)).elim)
      (by decide +kernel)
  · exact from_negative (p := 29) (mersenne_neg (by decide) (by norm_num))
      (fun h => ((by decide +kernel : ¬ boundedShape 29) (boundedShape_of_NA (by decide) h)).elim)
      (by decide +kernel)
  · exact from_positive (p := 31) ⟨5, Or.inr (Or.inl rfl)⟩
      (mersenne_pos (by decide) (by norm_num)) prime_715827883 (by decide +kernel)
  · exact from_negative (p := 33) (mersenne_neg (by decide) (by norm_num))
      (fun _ => wagstaff_composite 33 3 (by decide +kernel) (by decide) (by decide +kernel))
      (by decide +kernel)
  · exact from_negative (p := 35) (mersenne_neg (by decide) (by norm_num))
      (fun h => ((by decide +kernel : ¬ boundedShape 35) (boundedShape_of_NA (by decide) h)).elim)
      (by decide +kernel)
  · exact from_negative (p := 37) (mersenne_neg (by decide) (by norm_num))
      (fun h => ((by decide +kernel : ¬ boundedShape 37) (boundedShape_of_NA (by decide) h)).elim)
      (by decide +kernel)
  · exact from_negative (p := 39) (mersenne_neg (by decide) (by norm_num))
      (fun h => ((by decide +kernel : ¬ boundedShape 39) (boundedShape_of_NA (by decide) h)).elim)
      (by decide +kernel)
  · exact from_negative (p := 41) (mersenne_neg (by decide) (by norm_num))
      (fun h => ((by decide +kernel : ¬ boundedShape 41) (boundedShape_of_NA (by decide) h)).elim)
      (by decide +kernel)
  · exact from_negative (p := 43) (mersenne_neg (by decide) (by norm_num))
      (fun h => ((by decide +kernel : ¬ boundedShape 43) (boundedShape_of_NA (by decide) h)).elim)
      (by decide +kernel)
  · exact from_negative (p := 45) (mersenne_neg (by decide) (by norm_num))
      (fun h => ((by decide +kernel : ¬ boundedShape 45) (boundedShape_of_NA (by decide) h)).elim)
      (by decide +kernel)
  · exact from_negative (p := 47) (mersenne_neg (by decide) (by norm_num))
      (fun h => ((by decide +kernel : ¬ boundedShape 47) (boundedShape_of_NA (by decide) h)).elim)
      (by decide +kernel)
  · exact from_negative (p := 49) (mersenne_neg (by decide) (by norm_num))
      (fun h => ((by decide +kernel : ¬ boundedShape 49) (boundedShape_of_NA (by decide) h)).elim)
      (by decide +kernel)
  · exact from_negative (p := 51) (mersenne_neg (by decide) (by norm_num))
      (fun h => ((by decide +kernel : ¬ boundedShape 51) (boundedShape_of_NA (by decide) h)).elim)
      (by decide +kernel)
  · exact from_negative (p := 53) (mersenne_neg (by decide) (by norm_num))
      (fun h => ((by decide +kernel : ¬ boundedShape 53) (boundedShape_of_NA (by decide) h)).elim)
      (by decide +kernel)
  · exact from_negative (p := 55) (mersenne_neg (by decide) (by norm_num))
      (fun h => ((by decide +kernel : ¬ boundedShape 55) (boundedShape_of_NA (by decide) h)).elim)
      (by decide +kernel)
  · exact from_negative (p := 57) (mersenne_neg (by decide) (by norm_num))
      (fun h => ((by decide +kernel : ¬ boundedShape 57) (boundedShape_of_NA (by decide) h)).elim)
      (by decide +kernel)
  · exact from_negative (p := 59) (mersenne_neg (by decide) (by norm_num))
      (fun h => ((by decide +kernel : ¬ boundedShape 59) (boundedShape_of_NA (by decide) h)).elim)
      (by decide +kernel)
  · exact from_positive (p := 61) ⟨3, Or.inr (Or.inr (Or.inr rfl))⟩
      (mersenne_pos (by decide) (by norm_num)) prime_768614336404564651 (by decide +kernel)
  · exact from_negative (p := 63) (mersenne_neg (by decide) (by norm_num))
      (fun _ => wagstaff_composite 63 3 (by decide +kernel) (by decide) (by decide +kernel))
      (by decide +kernel)
  · exact from_negative (p := 65) (mersenne_neg (by decide) (by norm_num))
      (fun _ => wagstaff_composite 65 11 (by decide +kernel) (by decide) (by decide +kernel))
      (by decide +kernel)
  · exact from_negative (p := 67) (mersenne_neg (by decide) (by norm_num))
      (fun _ => wagstaff_composite 67 7327657 (by decide +kernel) (by decide) (by decide +kernel))
      (by decide +kernel)
  · exact from_negative (p := 69) (mersenne_neg (by decide) (by norm_num))
      (fun h => ((by decide +kernel : ¬ boundedShape 69) (boundedShape_of_NA (by decide) h)).elim)
      (by decide +kernel)
  · exact from_negative (p := 71) (mersenne_neg (by decide) (by norm_num))
      (fun h => ((by decide +kernel : ¬ boundedShape 71) (boundedShape_of_NA (by decide) h)).elim)
      (by decide +kernel)
  · exact from_negative (p := 73) (mersenne_neg (by decide) (by norm_num))
      (fun h => ((by decide +kernel : ¬ boundedShape 73) (boundedShape_of_NA (by decide) h)).elim)
      (by decide +kernel)
  · exact from_negative (p := 75) (mersenne_neg (by decide) (by norm_num))
      (fun h => ((by decide +kernel : ¬ boundedShape 75) (boundedShape_of_NA (by decide) h)).elim)
      (by decide +kernel)
  · exact from_negative (p := 77) (mersenne_neg (by decide) (by norm_num))
      (fun h => ((by decide +kernel : ¬ boundedShape 77) (boundedShape_of_NA (by decide) h)).elim)
      (by decide +kernel)
  · exact from_negative (p := 79) (mersenne_neg (by decide) (by norm_num))
      (fun h => ((by decide +kernel : ¬ boundedShape 79) (boundedShape_of_NA (by decide) h)).elim)
      (by decide +kernel)
  · exact from_negative (p := 81) (mersenne_neg (by decide) (by norm_num))
      (fun h => ((by decide +kernel : ¬ boundedShape 81) (boundedShape_of_NA (by decide) h)).elim)
      (by decide +kernel)
  · exact from_negative (p := 83) (mersenne_neg (by decide) (by norm_num))
      (fun h => ((by decide +kernel : ¬ boundedShape 83) (boundedShape_of_NA (by decide) h)).elim)
      (by decide +kernel)
  · exact from_negative (p := 85) (mersenne_neg (by decide) (by norm_num))
      (fun h => ((by decide +kernel : ¬ boundedShape 85) (boundedShape_of_NA (by decide) h)).elim)
      (by decide +kernel)
  · exact from_negative (p := 87) (mersenne_neg (by decide) (by norm_num))
      (fun h => ((by decide +kernel : ¬ boundedShape 87) (boundedShape_of_NA (by decide) h)).elim)
      (by decide +kernel)
  · exact from_no_shape_and_composite_quotient (p := 89)
      (fun h => (by decide +kernel : ¬ boundedShape 89) (boundedShape_of_NA (by decide) h))
      (wagstaff_composite 89 179 (by decide +kernel) (by decide) (by decide +kernel))
      (by decide +kernel)
  · exact from_negative (p := 91) (mersenne_neg (by decide) (by norm_num))
      (fun h => ((by decide +kernel : ¬ boundedShape 91) (boundedShape_of_NA (by decide) h)).elim)
      (by decide +kernel)
  · exact from_negative (p := 93) (mersenne_neg (by decide) (by norm_num))
      (fun h => ((by decide +kernel : ¬ boundedShape 93) (boundedShape_of_NA (by decide) h)).elim)
      (by decide +kernel)
  · exact from_negative (p := 95) (mersenne_neg (by decide) (by norm_num))
      (fun h => ((by decide +kernel : ¬ boundedShape 95) (boundedShape_of_NA (by decide) h)).elim)
      (by decide +kernel)
  · exact from_negative (p := 97) (mersenne_neg (by decide) (by norm_num))
      (fun h => ((by decide +kernel : ¬ boundedShape 97) (boundedShape_of_NA (by decide) h)).elim)
      (by decide +kernel)
  · exact from_negative (p := 99) (mersenne_neg (by decide) (by norm_num))
      (fun h => ((by decide +kernel : ¬ boundedShape 99) (boundedShape_of_NA (by decide) h)).elim)
      (by decide +kernel)
  · exact from_negative (p := 101) (mersenne_neg (by decide) (by norm_num))
      (fun h => ((by decide +kernel : ¬ boundedShape 101) (boundedShape_of_NA (by decide) h)).elim)
      (by decide +kernel)
  · exact from_negative (p := 103) (mersenne_neg (by decide) (by norm_num))
      (fun h => ((by decide +kernel : ¬ boundedShape 103) (boundedShape_of_NA (by decide) h)).elim)
      (by decide +kernel)
  · exact from_negative (p := 105) (mersenne_neg (by decide) (by norm_num))
      (fun h => ((by decide +kernel : ¬ boundedShape 105) (boundedShape_of_NA (by decide) h)).elim)
      (by decide +kernel)
  · exact from_no_shape_and_composite_quotient (p := 107)
      (fun h => (by decide +kernel : ¬ boundedShape 107) (boundedShape_of_NA (by decide) h))
      (wagstaff_composite 107 643 (by decide +kernel) (by decide) (by decide +kernel))
      (by decide +kernel)
  · exact from_negative (p := 109) (mersenne_neg (by decide) (by norm_num))
      (fun h => ((by decide +kernel : ¬ boundedShape 109) (boundedShape_of_NA (by decide) h)).elim)
      (by decide +kernel)
  · exact from_negative (p := 111) (mersenne_neg (by decide) (by norm_num))
      (fun h => ((by decide +kernel : ¬ boundedShape 111) (boundedShape_of_NA (by decide) h)).elim)
      (by decide +kernel)
  · exact from_negative (p := 113) (mersenne_neg (by decide) (by norm_num))
      (fun h => ((by decide +kernel : ¬ boundedShape 113) (boundedShape_of_NA (by decide) h)).elim)
      (by decide +kernel)
  · exact from_negative (p := 115) (mersenne_neg (by decide) (by norm_num))
      (fun h => ((by decide +kernel : ¬ boundedShape 115) (boundedShape_of_NA (by decide) h)).elim)
      (by decide +kernel)
  · exact from_negative (p := 117) (mersenne_neg (by decide) (by norm_num))
      (fun h => ((by decide +kernel : ¬ boundedShape 117) (boundedShape_of_NA (by decide) h)).elim)
      (by decide +kernel)
  · exact from_negative (p := 119) (mersenne_neg (by decide) (by norm_num))
      (fun h => ((by decide +kernel : ¬ boundedShape 119) (boundedShape_of_NA (by decide) h)).elim)
      (by decide +kernel)
  · exact from_negative (p := 121) (mersenne_neg (by decide) (by norm_num))
      (fun h => ((by decide +kernel : ¬ boundedShape 121) (boundedShape_of_NA (by decide) h)).elim)
      (by decide +kernel)
  · exact from_negative (p := 123) (mersenne_neg (by decide) (by norm_num))
      (fun h => ((by decide +kernel : ¬ boundedShape 123) (boundedShape_of_NA (by decide) h)).elim)
      (by decide +kernel)
  · exact from_negative (p := 125) (mersenne_neg (by decide) (by norm_num))
      (fun h => ((by decide +kernel : ¬ boundedShape 125) (boundedShape_of_NA (by decide) h)).elim)
      (by decide +kernel)
  · exact from_positive (p := 127) ⟨7, Or.inr (Or.inl rfl)⟩
      (mersenne_pos (by decide) (by norm_num)) prime_56713727820156410577229101238628035243 (by decide +kernel)

end A107360Finite

theorem OMA.solution : OMA.R_oeis_a107360_R2.H1 := A107360Finite.finite

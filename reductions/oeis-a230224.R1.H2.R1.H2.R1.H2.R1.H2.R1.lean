import OMAReductions.R_oeis_a230224_R1_H2_R1_H2_R1_H2_R1
import Mathlib

/-! Threshold split for H2 of oeis-a230224.R1.H2.R1.H2.R1.H2.R1 at n = 3600 (cases in [3451, 3600]). -/

namespace OMA.R_oeis_a230224_R1_H2_R1_H2_R1_H2_R1_H2_R1

private lemma pow_bits (p a n : ℕ) :
    ((n.bits.foldr (fun b v => (if b then v * v * a else v * v) % p) 1 : ℕ) : ZMod p) = (a : ZMod p) ^ n := by
  induction n using Nat.binaryRec' with
  | zero => simp
  | bit b n hb ih =>
    rw [Nat.bits_append_bit n b hb, List.foldr_cons, ZMod.natCast_mod]
    cases b <;> simp [Nat.bit_val, Nat.cast_mul, ih, two_mul, pow_add]

private lemma lucas_prime (p a : ℕ) (factors : List ℕ) (h1 : 1 < p) (hf : factors.prod = p - 1)
    (hp : ∀ q ∈ factors, q.Prime)
    (hc : let v (n : ℕ) := n.bits.foldr (fun b t => (if b then t * t * a else t * t) % p) 1
      v (p - 1) = 1 ∧ factors.all (fun q => decide (v ((p - 1) / q) ≠ 1)) = true) : p.Prime := by
  let v (n : ℕ) := n.bits.foldr (fun b t => (if b then t * t * a else t * t) % p) 1
  change v (p - 1) = 1 ∧ factors.all (fun q => decide (v ((p - 1) / q) ≠ 1)) = true at hc
  have hpow (n : ℕ) : (v n : ZMod p) = (a : ZMod p) ^ n := pow_bits p a n
  have hlt (n : ℕ) : v n < p := by
    cases hb : n.bits with
    | nil => dsimp only [v]; rw [hb]; exact h1
    | cons b bs =>
      dsimp only [v]; rw [hb, List.foldr_cons]
      exact Nat.mod_lt _ (by omega)
  apply lucas_primality p (a : ZMod p)
  · rw [← hpow, hc.1, Nat.cast_one]
  · intro q hq hd
    have hmem : q ∈ factors := mem_list_primes_of_dvd_prod (Nat.prime_iff.mp hq)
      (fun b hb => Nat.prime_iff.mp (hp b hb)) (hf ▸ hd)
    have hv : v ((p - 1) / q) ≠ 1 := of_decide_eq_true (List.all_eq_true.mp hc.2 q hmem)
    rw [← hpow]
    intro heq
    haveI : Fact (1 < p) := ⟨h1⟩
    have := congr_arg ZMod.val heq
    rw [ZMod.val_natCast_of_lt (hlt _), ZMod.val_one] at this
    exact hv this

open OMA.S_oeis_a230224

private theorem exists_3451 : ∃ p q r s : ℕ, p ≤ q ∧ q ≤ r ∧ r ≤ s ∧ InA230223 p ∧ InA230223 q ∧ InA230223 r ∧ InA230223 s ∧ p + q + r + s = 2 * 3451 :=
  ⟨7, 37, 79, 6779, by norm_num, by norm_num, by norm_num, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, by norm_num⟩
private theorem exists_3452 : ∃ p q r s : ℕ, p ≤ q ∧ q ≤ r ∧ r ≤ s ∧ InA230223 p ∧ InA230223 q ∧ InA230223 r ∧ InA230223 s ∧ p + q + r + s = 2 * 3452 :=
  ⟨7, 11, 107, 6779, by norm_num, by norm_num, by norm_num, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, by norm_num⟩
private theorem exists_3453 : ∃ p q r s : ℕ, p ≤ q ∧ q ≤ r ∧ r ≤ s ∧ InA230223 p ∧ InA230223 q ∧ InA230223 r ∧ InA230223 s ∧ p + q + r + s = 2 * 3453 :=
  ⟨7, 7, 1031, 5861, by norm_num, by norm_num, by norm_num, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, by norm_num⟩
private theorem exists_3454 : ∃ p q r s : ℕ, p ≤ q ∧ q ≤ r ∧ r ≤ s ∧ InA230223 p ∧ InA230223 q ∧ InA230223 r ∧ InA230223 s ∧ p + q + r + s = 2 * 3454 :=
  ⟨7, 19, 521, 6361, by norm_num, by norm_num, by norm_num, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, by norm_num⟩
private theorem exists_3455 : ∃ p q r s : ℕ, p ≤ q ∧ q ≤ r ∧ r ≤ s ∧ InA230223 p ∧ InA230223 q ∧ InA230223 r ∧ InA230223 s ∧ p + q + r + s = 2 * 3455 :=
  ⟨7, 11, 1031, 5861, by norm_num, by norm_num, by norm_num, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, by norm_num⟩
private theorem exists_3456 : ∃ p q r s : ℕ, p ≤ q ∧ q ≤ r ∧ r ≤ s ∧ InA230223 p ∧ InA230223 q ∧ InA230223 r ∧ InA230223 s ∧ p + q + r + s = 2 * 3456 :=
  ⟨7, 7, 1601, 5297, by norm_num, by norm_num, by norm_num, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, by norm_num⟩
private theorem exists_3457 : ∃ p q r s : ℕ, p ≤ q ∧ q ≤ r ∧ r ≤ s ∧ InA230223 p ∧ InA230223 q ∧ InA230223 r ∧ InA230223 s ∧ p + q + r + s = 2 * 3457 :=
  ⟨7, 7, 2551, 4349, by norm_num, by norm_num, by norm_num, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, by norm_num⟩
private theorem exists_3458 : ∃ p q r s : ℕ, p ≤ q ∧ q ≤ r ∧ r ≤ s ∧ InA230223 p ∧ InA230223 q ∧ InA230223 r ∧ InA230223 s ∧ p + q + r + s = 2 * 3458 :=
  ⟨7, 7, 541, 6361, by norm_num, by norm_num, by norm_num, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, by norm_num⟩
private theorem exists_3459 : ∃ p q r s : ℕ, p ≤ q ∧ q ≤ r ∧ r ≤ s ∧ InA230223 p ∧ InA230223 q ∧ InA230223 r ∧ InA230223 s ∧ p + q + r + s = 2 * 3459 :=
  ⟨7, 11, 2551, 4349, by norm_num, by norm_num, by norm_num, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, by norm_num⟩
private theorem exists_3460 : ∃ p q r s : ℕ, p ≤ q ∧ q ≤ r ∧ r ≤ s ∧ InA230223 p ∧ InA230223 q ∧ InA230223 r ∧ InA230223 s ∧ p + q + r + s = 2 * 3460 :=
  ⟨7, 11, 541, 6361, by norm_num, by norm_num, by norm_num, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, by norm_num⟩
private theorem exists_3461 : ∃ p q r s : ℕ, p ≤ q ∧ q ≤ r ∧ r ≤ s ∧ InA230223 p ∧ InA230223 q ∧ InA230223 r ∧ InA230223 s ∧ p + q + r + s = 2 * 3461 :=
  ⟨7, 17, 1601, 5297, by norm_num, by norm_num, by norm_num, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, by norm_num⟩
private theorem exists_3462 : ∃ p q r s : ℕ, p ≤ q ∧ q ≤ r ∧ r ≤ s ∧ InA230223 p ∧ InA230223 q ∧ InA230223 r ∧ InA230223 s ∧ p + q + r + s = 2 * 3462 :=
  ⟨7, 7, 131, 6779, by norm_num, by norm_num, by norm_num, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, by norm_num⟩
private theorem exists_3463 : ∃ p q r s : ℕ, p ≤ q ∧ q ≤ r ∧ r ≤ s ∧ InA230223 p ∧ InA230223 q ∧ InA230223 r ∧ InA230223 s ∧ p + q + r + s = 2 * 3463 :=
  ⟨7, 17, 541, 6361, by norm_num, by norm_num, by norm_num, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, by norm_num⟩
private theorem exists_3464 : ∃ p q r s : ℕ, p ≤ q ∧ q ≤ r ∧ r ≤ s ∧ InA230223 p ∧ InA230223 q ∧ InA230223 r ∧ InA230223 s ∧ p + q + r + s = 2 * 3464 :=
  ⟨7, 11, 131, 6779, by norm_num, by norm_num, by norm_num, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, by norm_num⟩
private theorem exists_3465 : ∃ p q r s : ℕ, p ≤ q ∧ q ≤ r ∧ r ≤ s ∧ InA230223 p ∧ InA230223 q ∧ InA230223 r ∧ InA230223 s ∧ p + q + r + s = 2 * 3465 :=
  ⟨7, 31, 1031, 5861, by norm_num, by norm_num, by norm_num, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, by norm_num⟩
private theorem exists_3466 : ∃ p q r s : ℕ, p ≤ q ∧ q ≤ r ∧ r ≤ s ∧ InA230223 p ∧ InA230223 q ∧ InA230223 r ∧ InA230223 s ∧ p + q + r + s = 2 * 3466 :=
  ⟨7, 7, 1951, 4967, by norm_num, by norm_num, by norm_num, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, by norm_num⟩
private theorem exists_3467 : ∃ p q r s : ℕ, p ≤ q ∧ q ≤ r ∧ r ≤ s ∧ InA230223 p ∧ InA230223 q ∧ InA230223 r ∧ InA230223 s ∧ p + q + r + s = 2 * 3467 :=
  ⟨7, 17, 131, 6779, by norm_num, by norm_num, by norm_num, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, by norm_num⟩
private theorem exists_3468 : ∃ p q r s : ℕ, p ≤ q ∧ q ≤ r ∧ r ≤ s ∧ InA230223 p ∧ InA230223 q ∧ InA230223 r ∧ InA230223 s ∧ p + q + r + s = 2 * 3468 :=
  ⟨7, 11, 1951, 4967, by norm_num, by norm_num, by norm_num, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, by norm_num⟩
private theorem exists_3469 : ∃ p q r s : ℕ, p ≤ q ∧ q ≤ r ∧ r ≤ s ∧ InA230223 p ∧ InA230223 q ∧ InA230223 r ∧ InA230223 s ∧ p + q + r + s = 2 * 3469 :=
  ⟨7, 31, 2551, 4349, by norm_num, by norm_num, by norm_num, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, by norm_num⟩
private theorem exists_3470 : ∃ p q r s : ℕ, p ≤ q ∧ q ≤ r ∧ r ≤ s ∧ InA230223 p ∧ InA230223 q ∧ InA230223 r ∧ InA230223 s ∧ p + q + r + s = 2 * 3470 :=
  ⟨7, 31, 541, 6361, by norm_num, by norm_num, by norm_num, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, by norm_num⟩
private theorem exists_3471 : ∃ p q r s : ℕ, p ≤ q ∧ q ≤ r ∧ r ≤ s ∧ InA230223 p ∧ InA230223 q ∧ InA230223 r ∧ InA230223 s ∧ p + q + r + s = 2 * 3471 :=
  ⟨7, 17, 1951, 4967, by norm_num, by norm_num, by norm_num, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, by norm_num⟩
private theorem exists_3472 : ∃ p q r s : ℕ, p ≤ q ∧ q ≤ r ∧ r ≤ s ∧ InA230223 p ∧ InA230223 q ∧ InA230223 r ∧ InA230223 s ∧ p + q + r + s = 2 * 3472 :=
  ⟨7, 7, 151, 6779, by norm_num, by norm_num, by norm_num, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, by norm_num⟩
private theorem exists_3473 : ∃ p q r s : ℕ, p ≤ q ∧ q ≤ r ∧ r ≤ s ∧ InA230223 p ∧ InA230223 q ∧ InA230223 r ∧ InA230223 s ∧ p + q + r + s = 2 * 3473 :=
  ⟨7, 37, 541, 6361, by norm_num, by norm_num, by norm_num, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, by norm_num⟩
private theorem exists_3474 : ∃ p q r s : ℕ, p ≤ q ∧ q ≤ r ∧ r ≤ s ∧ InA230223 p ∧ InA230223 q ∧ InA230223 r ∧ InA230223 s ∧ p + q + r + s = 2 * 3474 :=
  ⟨7, 11, 151, 6779, by norm_num, by norm_num, by norm_num, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, by norm_num⟩
private theorem exists_3475 : ∃ p q r s : ℕ, p ≤ q ∧ q ≤ r ∧ r ≤ s ∧ InA230223 p ∧ InA230223 q ∧ InA230223 r ∧ InA230223 s ∧ p + q + r + s = 2 * 3475 :=
  ⟨7, 7, 157, 6779, by norm_num, by norm_num, by norm_num, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, by norm_num⟩
private theorem exists_3476 : ∃ p q r s : ℕ, p ≤ q ∧ q ≤ r ∧ r ≤ s ∧ InA230223 p ∧ InA230223 q ∧ InA230223 r ∧ InA230223 s ∧ p + q + r + s = 2 * 3476 :=
  ⟨7, 7, 229, 6709, by norm_num, by norm_num, by norm_num, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, by norm_num⟩
private theorem exists_3477 : ∃ p q r s : ℕ, p ≤ q ∧ q ≤ r ∧ r ≤ s ∧ InA230223 p ∧ InA230223 q ∧ InA230223 r ∧ InA230223 s ∧ p + q + r + s = 2 * 3477 :=
  ⟨7, 11, 157, 6779, by norm_num, by norm_num, by norm_num, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, by norm_num⟩
private theorem exists_3478 : ∃ p q r s : ℕ, p ≤ q ∧ q ≤ r ∧ r ≤ s ∧ InA230223 p ∧ InA230223 q ∧ InA230223 r ∧ InA230223 s ∧ p + q + r + s = 2 * 3478 :=
  ⟨7, 11, 229, 6709, by norm_num, by norm_num, by norm_num, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, by norm_num⟩
private theorem exists_3479 : ∃ p q r s : ℕ, p ≤ q ∧ q ≤ r ∧ r ≤ s ∧ InA230223 p ∧ InA230223 q ∧ InA230223 r ∧ InA230223 s ∧ p + q + r + s = 2 * 3479 :=
  ⟨7, 59, 1031, 5861, by norm_num, by norm_num, by norm_num, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, by norm_num⟩
private theorem exists_3480 : ∃ p q r s : ℕ, p ≤ q ∧ q ≤ r ∧ r ≤ s ∧ InA230223 p ∧ InA230223 q ∧ InA230223 r ∧ InA230223 s ∧ p + q + r + s = 2 * 3480 :=
  ⟨7, 17, 157, 6779, by norm_num, by norm_num, by norm_num, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, by norm_num⟩
private theorem exists_3481 : ∃ p q r s : ℕ, p ≤ q ∧ q ≤ r ∧ r ≤ s ∧ InA230223 p ∧ InA230223 q ∧ InA230223 r ∧ InA230223 s ∧ p + q + r + s = 2 * 3481 :=
  ⟨7, 17, 229, 6709, by norm_num, by norm_num, by norm_num, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, by norm_num⟩
private theorem exists_3482 : ∃ p q r s : ℕ, p ≤ q ∧ q ≤ r ∧ r ≤ s ∧ InA230223 p ∧ InA230223 q ∧ InA230223 r ∧ InA230223 s ∧ p + q + r + s = 2 * 3482 :=
  ⟨7, 19, 229, 6709, by norm_num, by norm_num, by norm_num, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, by norm_num⟩
private theorem exists_3483 : ∃ p q r s : ℕ, p ≤ q ∧ q ≤ r ∧ r ≤ s ∧ InA230223 p ∧ InA230223 q ∧ InA230223 r ∧ InA230223 s ∧ p + q + r + s = 2 * 3483 :=
  ⟨7, 59, 2551, 4349, by norm_num, by norm_num, by norm_num, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, by norm_num⟩
private theorem exists_3484 : ∃ p q r s : ℕ, p ≤ q ∧ q ≤ r ∧ r ≤ s ∧ InA230223 p ∧ InA230223 q ∧ InA230223 r ∧ InA230223 s ∧ p + q + r + s = 2 * 3484 :=
  ⟨7, 7, 1307, 5647, by norm_num, by norm_num, by norm_num, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, by norm_num⟩
private theorem exists_3485 : ∃ p q r s : ℕ, p ≤ q ∧ q ≤ r ∧ r ≤ s ∧ InA230223 p ∧ InA230223 q ∧ InA230223 r ∧ InA230223 s ∧ p + q + r + s = 2 * 3485 :=
  ⟨7, 131, 3251, 3581, by norm_num, by norm_num, by norm_num, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, by norm_num⟩
private theorem exists_3486 : ∃ p q r s : ℕ, p ≤ q ∧ q ≤ r ∧ r ≤ s ∧ InA230223 p ∧ InA230223 q ∧ InA230223 r ∧ InA230223 s ∧ p + q + r + s = 2 * 3486 :=
  ⟨7, 11, 1307, 5647, by norm_num, by norm_num, by norm_num, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, by norm_num⟩
private theorem exists_3487 : ∃ p q r s : ℕ, p ≤ q ∧ q ≤ r ∧ r ≤ s ∧ InA230223 p ∧ InA230223 q ∧ InA230223 r ∧ InA230223 s ∧ p + q + r + s = 2 * 3487 :=
  ⟨7, 31, 157, 6779, by norm_num, by norm_num, by norm_num, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, by norm_num⟩
private theorem exists_3488 : ∃ p q r s : ℕ, p ≤ q ∧ q ≤ r ∧ r ≤ s ∧ InA230223 p ∧ InA230223 q ∧ InA230223 r ∧ InA230223 s ∧ p + q + r + s = 2 * 3488 :=
  ⟨7, 31, 229, 6709, by norm_num, by norm_num, by norm_num, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, by norm_num⟩
private theorem exists_3489 : ∃ p q r s : ℕ, p ≤ q ∧ q ≤ r ∧ r ≤ s ∧ InA230223 p ∧ InA230223 q ∧ InA230223 r ∧ InA230223 s ∧ p + q + r + s = 2 * 3489 :=
  ⟨7, 7, 1487, 5477, by norm_num, by norm_num, by norm_num, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, by norm_num⟩
private theorem exists_3490 : ∃ p q r s : ℕ, p ≤ q ∧ q ≤ r ∧ r ≤ s ∧ InA230223 p ∧ InA230223 q ∧ InA230223 r ∧ InA230223 s ∧ p + q + r + s = 2 * 3490 :=
  ⟨7, 7, 2749, 4217, by norm_num, by norm_num, by norm_num, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, by norm_num⟩
private theorem exists_3491 : ∃ p q r s : ℕ, p ≤ q ∧ q ≤ r ∧ r ≤ s ∧ InA230223 p ∧ InA230223 q ∧ InA230223 r ∧ InA230223 s ∧ p + q + r + s = 2 * 3491 :=
  ⟨7, 11, 1487, 5477, by norm_num, by norm_num, by norm_num, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, by norm_num⟩
private theorem exists_3492 : ∃ p q r s : ℕ, p ≤ q ∧ q ≤ r ∧ r ≤ s ∧ InA230223 p ∧ InA230223 q ∧ InA230223 r ∧ InA230223 s ∧ p + q + r + s = 2 * 3492 :=
  ⟨7, 11, 2749, 4217, by norm_num, by norm_num, by norm_num, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, by norm_num⟩
private theorem exists_3493 : ∃ p q r s : ℕ, p ≤ q ∧ q ≤ r ∧ r ≤ s ∧ InA230223 p ∧ InA230223 q ∧ InA230223 r ∧ InA230223 s ∧ p + q + r + s = 2 * 3493 :=
  ⟨7, 7, 3391, 3581, by norm_num, by norm_num, by norm_num, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, by norm_num⟩
private theorem exists_3494 : ∃ p q r s : ℕ, p ≤ q ∧ q ≤ r ∧ r ≤ s ∧ InA230223 p ∧ InA230223 q ∧ InA230223 r ∧ InA230223 s ∧ p + q + r + s = 2 * 3494 :=
  ⟨7, 17, 1487, 5477, by norm_num, by norm_num, by norm_num, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, by norm_num⟩
private theorem exists_3495 : ∃ p q r s : ℕ, p ≤ q ∧ q ≤ r ∧ r ≤ s ∧ InA230223 p ∧ InA230223 q ∧ InA230223 r ∧ InA230223 s ∧ p + q + r + s = 2 * 3495 :=
  ⟨7, 11, 3391, 3581, by norm_num, by norm_num, by norm_num, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, by norm_num⟩
private theorem exists_3496 : ∃ p q r s : ℕ, p ≤ q ∧ q ≤ r ∧ r ≤ s ∧ InA230223 p ∧ InA230223 q ∧ InA230223 r ∧ InA230223 s ∧ p + q + r + s = 2 * 3496 :=
  ⟨7, 19, 2749, 4217, by norm_num, by norm_num, by norm_num, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, by norm_num⟩
private theorem exists_3497 : ∃ p q r s : ℕ, p ≤ q ∧ q ≤ r ∧ r ≤ s ∧ InA230223 p ∧ InA230223 q ∧ InA230223 r ∧ InA230223 s ∧ p + q + r + s = 2 * 3497 :=
  ⟨7, 479, 1031, 5477, by norm_num, by norm_num, by norm_num, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, by norm_num⟩
private theorem exists_3498 : ∃ p q r s : ℕ, p ≤ q ∧ q ≤ r ∧ r ≤ s ∧ InA230223 p ∧ InA230223 q ∧ InA230223 r ∧ InA230223 s ∧ p + q + r + s = 2 * 3498 :=
  ⟨7, 17, 3391, 3581, by norm_num, by norm_num, by norm_num, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, by norm_num⟩
private theorem exists_3499 : ∃ p q r s : ℕ, p ≤ q ∧ q ≤ r ∧ r ≤ s ∧ InA230223 p ∧ InA230223 q ∧ InA230223 r ∧ InA230223 s ∧ p + q + r + s = 2 * 3499 :=
  ⟨7, 7, 2767, 4217, by norm_num, by norm_num, by norm_num, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, by norm_num⟩
private theorem exists_3500 : ∃ p q r s : ℕ, p ≤ q ∧ q ≤ r ∧ r ≤ s ∧ InA230223 p ∧ InA230223 q ∧ InA230223 r ∧ InA230223 s ∧ p + q + r + s = 2 * 3500 :=
  ⟨7, 7, 787, 6199, by norm_num, by norm_num, by norm_num, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, by norm_num⟩
private theorem exists_3501 : ∃ p q r s : ℕ, p ≤ q ∧ q ≤ r ∧ r ≤ s ∧ InA230223 p ∧ InA230223 q ∧ InA230223 r ∧ InA230223 s ∧ p + q + r + s = 2 * 3501 :=
  ⟨7, 11, 2767, 4217, by norm_num, by norm_num, by norm_num, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, by norm_num⟩
private theorem exists_3502 : ∃ p q r s : ℕ, p ≤ q ∧ q ≤ r ∧ r ≤ s ∧ InA230223 p ∧ InA230223 q ∧ InA230223 r ∧ InA230223 s ∧ p + q + r + s = 2 * 3502 :=
  ⟨7, 11, 787, 6199, by norm_num, by norm_num, by norm_num, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, by norm_num⟩
private theorem exists_3503 : ∃ p q r s : ℕ, p ≤ q ∧ q ≤ r ∧ r ≤ s ∧ InA230223 p ∧ InA230223 q ∧ InA230223 r ∧ InA230223 s ∧ p + q + r + s = 2 * 3503 :=
  ⟨7, 107, 1031, 5861, by norm_num, by norm_num, by norm_num, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, by norm_num⟩
private theorem exists_3504 : ∃ p q r s : ℕ, p ≤ q ∧ q ≤ r ∧ r ≤ s ∧ InA230223 p ∧ InA230223 q ∧ InA230223 r ∧ InA230223 s ∧ p + q + r + s = 2 * 3504 :=
  ⟨7, 7, 1697, 5297, by norm_num, by norm_num, by norm_num, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, by norm_num⟩
private theorem exists_3505 : ∃ p q r s : ℕ, p ≤ q ∧ q ≤ r ∧ r ≤ s ∧ InA230223 p ∧ InA230223 q ∧ InA230223 r ∧ InA230223 s ∧ p + q + r + s = 2 * 3505 :=
  ⟨7, 17, 787, 6199, by norm_num, by norm_num, by norm_num, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, by norm_num⟩
private theorem exists_3506 : ∃ p q r s : ℕ, p ≤ q ∧ q ≤ r ∧ r ≤ s ∧ InA230223 p ∧ InA230223 q ∧ InA230223 r ∧ InA230223 s ∧ p + q + r + s = 2 * 3506 :=
  ⟨7, 7, 2551, 4447, by norm_num, by norm_num, by norm_num, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, by norm_num⟩
private theorem exists_3507 : ∃ p q r s : ℕ, p ≤ q ∧ q ≤ r ∧ r ≤ s ∧ InA230223 p ∧ InA230223 q ∧ InA230223 r ∧ InA230223 s ∧ p + q + r + s = 2 * 3507 :=
  ⟨7, 7, 1601, 5399, by norm_num, by norm_num, by norm_num, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, by norm_num⟩
private theorem exists_3508 : ∃ p q r s : ℕ, p ≤ q ∧ q ≤ r ∧ r ≤ s ∧ InA230223 p ∧ InA230223 q ∧ InA230223 r ∧ InA230223 s ∧ p + q + r + s = 2 * 3508 :=
  ⟨7, 11, 2551, 4447, by norm_num, by norm_num, by norm_num, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, by norm_num⟩
private theorem exists_3509 : ∃ p q r s : ℕ, p ≤ q ∧ q ≤ r ∧ r ≤ s ∧ InA230223 p ∧ InA230223 q ∧ InA230223 r ∧ InA230223 s ∧ p + q + r + s = 2 * 3509 :=
  ⟨7, 11, 1601, 5399, by norm_num, by norm_num, by norm_num, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, by norm_num⟩
private theorem exists_3510 : ∃ p q r s : ℕ, p ≤ q ∧ q ≤ r ∧ r ≤ s ∧ InA230223 p ∧ InA230223 q ∧ InA230223 r ∧ InA230223 s ∧ p + q + r + s = 2 * 3510 :=
  ⟨7, 19, 1697, 5297, by norm_num, by norm_num, by norm_num, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, by norm_num⟩
private theorem exists_3511 : ∃ p q r s : ℕ, p ≤ q ∧ q ≤ r ∧ r ≤ s ∧ InA230223 p ∧ InA230223 q ∧ InA230223 r ∧ InA230223 s ∧ p + q + r + s = 2 * 3511 :=
  ⟨7, 7, 229, 6779, by norm_num, by norm_num, by norm_num, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, by norm_num⟩
private theorem exists_3512 : ∃ p q r s : ℕ, p ≤ q ∧ q ≤ r ∧ r ≤ s ∧ InA230223 p ∧ InA230223 q ∧ InA230223 r ∧ InA230223 s ∧ p + q + r + s = 2 * 3512 :=
  ⟨7, 17, 1601, 5399, by norm_num, by norm_num, by norm_num, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, by norm_num⟩
private theorem exists_3513 : ∃ p q r s : ℕ, p ≤ q ∧ q ≤ r ∧ r ≤ s ∧ InA230223 p ∧ InA230223 q ∧ InA230223 r ∧ InA230223 s ∧ p + q + r + s = 2 * 3513 :=
  ⟨7, 11, 229, 6779, by norm_num, by norm_num, by norm_num, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, by norm_num⟩
private theorem exists_3514 : ∃ p q r s : ℕ, p ≤ q ∧ q ≤ r ∧ r ≤ s ∧ InA230223 p ∧ InA230223 q ∧ InA230223 r ∧ InA230223 s ∧ p + q + r + s = 2 * 3514 :=
  ⟨7, 37, 2767, 4217, by norm_num, by norm_num, by norm_num, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, by norm_num⟩
private theorem exists_3515 : ∃ p q r s : ℕ, p ≤ q ∧ q ≤ r ∧ r ≤ s ∧ InA230223 p ∧ InA230223 q ∧ InA230223 r ∧ InA230223 s ∧ p + q + r + s = 2 * 3515 :=
  ⟨7, 37, 787, 6199, by norm_num, by norm_num, by norm_num, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, by norm_num⟩
private theorem exists_3516 : ∃ p q r s : ℕ, p ≤ q ∧ q ≤ r ∧ r ≤ s ∧ InA230223 p ∧ InA230223 q ∧ InA230223 r ∧ InA230223 s ∧ p + q + r + s = 2 * 3516 :=
  ⟨7, 17, 229, 6779, by norm_num, by norm_num, by norm_num, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, by norm_num⟩
private theorem exists_3517 : ∃ p q r s : ℕ, p ≤ q ∧ q ≤ r ∧ r ≤ s ∧ InA230223 p ∧ InA230223 q ∧ InA230223 r ∧ InA230223 s ∧ p + q + r + s = 2 * 3517 :=
  ⟨7, 19, 229, 6779, by norm_num, by norm_num, by norm_num, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, by norm_num⟩
private theorem exists_3518 : ∃ p q r s : ℕ, p ≤ q ∧ q ≤ r ∧ r ≤ s ∧ InA230223 p ∧ InA230223 q ∧ InA230223 r ∧ InA230223 s ∧ p + q + r + s = 2 * 3518 :=
  ⟨7, 31, 2551, 4447, by norm_num, by norm_num, by norm_num, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, by norm_num⟩
private theorem exists_3519 : ∃ p q r s : ℕ, p ≤ q ∧ q ≤ r ∧ r ≤ s ∧ InA230223 p ∧ InA230223 q ∧ InA230223 r ∧ InA230223 s ∧ p + q + r + s = 2 * 3519 :=
  ⟨7, 31, 1601, 5399, by norm_num, by norm_num, by norm_num, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, by norm_num⟩
private theorem exists_3520 : ∃ p q r s : ℕ, p ≤ q ∧ q ≤ r ∧ r ≤ s ∧ InA230223 p ∧ InA230223 q ∧ InA230223 r ∧ InA230223 s ∧ p + q + r + s = 2 * 3520 :=
  ⟨7, 7, 317, 6709, by norm_num, by norm_num, by norm_num, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, by norm_num⟩
private theorem exists_3521 : ∃ p q r s : ℕ, p ≤ q ∧ q ≤ r ∧ r ≤ s ∧ InA230223 p ∧ InA230223 q ∧ InA230223 r ∧ InA230223 s ∧ p + q + r + s = 2 * 3521 :=
  ⟨7, 7, 1381, 5647, by norm_num, by norm_num, by norm_num, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, by norm_num⟩
private theorem exists_3522 : ∃ p q r s : ℕ, p ≤ q ∧ q ≤ r ∧ r ≤ s ∧ InA230223 p ∧ InA230223 q ∧ InA230223 r ∧ InA230223 s ∧ p + q + r + s = 2 * 3522 :=
  ⟨7, 7, 3449, 3581, by norm_num, by norm_num, by norm_num, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, by norm_num⟩
private theorem exists_3523 : ∃ p q r s : ℕ, p ≤ q ∧ q ≤ r ∧ r ≤ s ∧ InA230223 p ∧ InA230223 q ∧ InA230223 r ∧ InA230223 s ∧ p + q + r + s = 2 * 3523 :=
  ⟨7, 11, 1381, 5647, by norm_num, by norm_num, by norm_num, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, by norm_num⟩
private theorem exists_3524 : ∃ p q r s : ℕ, p ≤ q ∧ q ≤ r ∧ r ≤ s ∧ InA230223 p ∧ InA230223 q ∧ InA230223 r ∧ InA230223 s ∧ p + q + r + s = 2 * 3524 :=
  ⟨7, 11, 3449, 3581, by norm_num, by norm_num, by norm_num, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, by norm_num⟩
private theorem exists_3525 : ∃ p q r s : ℕ, p ≤ q ∧ q ≤ r ∧ r ≤ s ∧ InA230223 p ∧ InA230223 q ∧ InA230223 r ∧ InA230223 s ∧ p + q + r + s = 2 * 3525 :=
  ⟨7, 17, 317, 6709, by norm_num, by norm_num, by norm_num, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, by norm_num⟩
private theorem exists_3526 : ∃ p q r s : ℕ, p ≤ q ∧ q ≤ r ∧ r ≤ s ∧ InA230223 p ∧ InA230223 q ∧ InA230223 r ∧ InA230223 s ∧ p + q + r + s = 2 * 3526 :=
  ⟨7, 17, 1381, 5647, by norm_num, by norm_num, by norm_num, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, by norm_num⟩
private theorem exists_3527 : ∃ p q r s : ℕ, p ≤ q ∧ q ≤ r ∧ r ≤ s ∧ InA230223 p ∧ InA230223 q ∧ InA230223 r ∧ InA230223 s ∧ p + q + r + s = 2 * 3527 :=
  ⟨7, 17, 3449, 3581, by norm_num, by norm_num, by norm_num, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, by norm_num⟩
private theorem exists_3528 : ∃ p q r s : ℕ, p ≤ q ∧ q ≤ r ∧ r ≤ s ∧ InA230223 p ∧ InA230223 q ∧ InA230223 r ∧ InA230223 s ∧ p + q + r + s = 2 * 3528 :=
  ⟨7, 7, 1181, 5861, by norm_num, by norm_num, by norm_num, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, by norm_num⟩
private theorem exists_3529 : ∃ p q r s : ℕ, p ≤ q ∧ q ≤ r ∧ r ≤ s ∧ InA230223 p ∧ InA230223 q ∧ InA230223 r ∧ InA230223 s ∧ p + q + r + s = 2 * 3529 :=
  ⟨7, 7, 1747, 5297, by norm_num, by norm_num, by norm_num, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, by norm_num⟩
private theorem exists_3530 : ∃ p q r s : ℕ, p ≤ q ∧ q ≤ r ∧ r ≤ s ∧ InA230223 p ∧ InA230223 q ∧ InA230223 r ∧ InA230223 s ∧ p + q + r + s = 2 * 3530 :=
  ⟨7, 11, 1181, 5861, by norm_num, by norm_num, by norm_num, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, by norm_num⟩
private theorem exists_3531 : ∃ p q r s : ℕ, p ≤ q ∧ q ≤ r ∧ r ≤ s ∧ InA230223 p ∧ InA230223 q ∧ InA230223 r ∧ InA230223 s ∧ p + q + r + s = 2 * 3531 :=
  ⟨7, 11, 1747, 5297, by norm_num, by norm_num, by norm_num, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, by norm_num⟩
private theorem exists_3532 : ∃ p q r s : ℕ, p ≤ q ∧ q ≤ r ∧ r ≤ s ∧ InA230223 p ∧ InA230223 q ∧ InA230223 r ∧ InA230223 s ∧ p + q + r + s = 2 * 3532 :=
  ⟨7, 31, 317, 6709, by norm_num, by norm_num, by norm_num, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, by norm_num⟩
private theorem exists_3533 : ∃ p q r s : ℕ, p ≤ q ∧ q ≤ r ∧ r ≤ s ∧ InA230223 p ∧ InA230223 q ∧ InA230223 r ∧ InA230223 s ∧ p + q + r + s = 2 * 3533 :=
  ⟨7, 17, 1181, 5861, by norm_num, by norm_num, by norm_num, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, by norm_num⟩
private theorem exists_3534 : ∃ p q r s : ℕ, p ≤ q ∧ q ≤ r ∧ r ≤ s ∧ InA230223 p ∧ InA230223 q ∧ InA230223 r ∧ InA230223 s ∧ p + q + r + s = 2 * 3534 :=
  ⟨7, 17, 1747, 5297, by norm_num, by norm_num, by norm_num, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, by norm_num⟩
private theorem exists_3535 : ∃ p q r s : ℕ, p ≤ q ∧ q ≤ r ∧ r ≤ s ∧ InA230223 p ∧ InA230223 q ∧ InA230223 r ∧ InA230223 s ∧ p + q + r + s = 2 * 3535 :=
  ⟨7, 7, 787, 6269, by norm_num, by norm_num, by norm_num, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, by norm_num⟩
private theorem exists_3536 : ∃ p q r s : ℕ, p ≤ q ∧ q ≤ r ∧ r ≤ s ∧ InA230223 p ∧ InA230223 q ∧ InA230223 r ∧ InA230223 s ∧ p + q + r + s = 2 * 3536 :=
  ⟨7, 37, 1381, 5647, by norm_num, by norm_num, by norm_num, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, by norm_num⟩
private theorem exists_3537 : ∃ p q r s : ℕ, p ≤ q ∧ q ≤ r ∧ r ≤ s ∧ InA230223 p ∧ InA230223 q ∧ InA230223 r ∧ InA230223 s ∧ p + q + r + s = 2 * 3537 :=
  ⟨7, 11, 787, 6269, by norm_num, by norm_num, by norm_num, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, by norm_num⟩
private theorem exists_3538 : ∃ p q r s : ℕ, p ≤ q ∧ q ≤ r ∧ r ≤ s ∧ InA230223 p ∧ InA230223 q ∧ InA230223 r ∧ InA230223 s ∧ p + q + r + s = 2 * 3538 :=
  ⟨7, 131, 229, 6709, by norm_num, by norm_num, by norm_num, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, by norm_num⟩
private theorem exists_3539 : ∃ p q r s : ℕ, p ≤ q ∧ q ≤ r ∧ r ≤ s ∧ InA230223 p ∧ InA230223 q ∧ InA230223 r ∧ InA230223 s ∧ p + q + r + s = 2 * 3539 :=
  ⟨7, 107, 1487, 5477, by norm_num, by norm_num, by norm_num, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, by norm_num⟩
private theorem exists_3540 : ∃ p q r s : ℕ, p ≤ q ∧ q ≤ r ∧ r ≤ s ∧ InA230223 p ∧ InA230223 q ∧ InA230223 r ∧ InA230223 s ∧ p + q + r + s = 2 * 3540 :=
  ⟨7, 17, 787, 6269, by norm_num, by norm_num, by norm_num, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, by norm_num⟩
private theorem exists_3541 : ∃ p q r s : ℕ, p ≤ q ∧ q ≤ r ∧ r ≤ s ∧ InA230223 p ∧ InA230223 q ∧ InA230223 r ∧ InA230223 s ∧ p + q + r + s = 2 * 3541 :=
  ⟨7, 19, 787, 6269, by norm_num, by norm_num, by norm_num, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, by norm_num⟩
private theorem exists_3542 : ∃ p q r s : ℕ, p ≤ q ∧ q ≤ r ∧ r ≤ s ∧ InA230223 p ∧ InA230223 q ∧ InA230223 r ∧ InA230223 s ∧ p + q + r + s = 2 * 3542 :=
  ⟨7, 47, 3449, 3581, by norm_num, by norm_num, by norm_num, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, by norm_num⟩
private theorem exists_3543 : ∃ p q r s : ℕ, p ≤ q ∧ q ≤ r ∧ r ≤ s ∧ InA230223 p ∧ InA230223 q ∧ InA230223 r ∧ InA230223 s ∧ p + q + r + s = 2 * 3543 :=
  ⟨7, 37, 1181, 5861, by norm_num, by norm_num, by norm_num, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, by norm_num⟩
private theorem exists_3544 : ∃ p q r s : ℕ, p ≤ q ∧ q ≤ r ∧ r ≤ s ∧ InA230223 p ∧ InA230223 q ∧ InA230223 r ∧ InA230223 s ∧ p + q + r + s = 2 * 3544 :=
  ⟨7, 37, 1747, 5297, by norm_num, by norm_num, by norm_num, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, by norm_num⟩
private theorem exists_3545 : ∃ p q r s : ℕ, p ≤ q ∧ q ≤ r ∧ r ≤ s ∧ InA230223 p ∧ InA230223 q ∧ InA230223 r ∧ InA230223 s ∧ p + q + r + s = 2 * 3545 :=
  ⟨7, 7, 367, 6709, by norm_num, by norm_num, by norm_num, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, by norm_num⟩
private theorem exists_3546 : ∃ p q r s : ℕ, p ≤ q ∧ q ≤ r ∧ r ≤ s ∧ InA230223 p ∧ InA230223 q ∧ InA230223 r ∧ InA230223 s ∧ p + q + r + s = 2 * 3546 :=
  ⟨7, 7, 1601, 5477, by norm_num, by norm_num, by norm_num, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, by norm_num⟩
private theorem exists_3547 : ∃ p q r s : ℕ, p ≤ q ∧ q ≤ r ∧ r ≤ s ∧ InA230223 p ∧ InA230223 q ∧ InA230223 r ∧ InA230223 s ∧ p + q + r + s = 2 * 3547 :=
  ⟨7, 11, 367, 6709, by norm_num, by norm_num, by norm_num, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, by norm_num⟩
private theorem exists_3548 : ∃ p q r s : ℕ, p ≤ q ∧ q ≤ r ∧ r ≤ s ∧ InA230223 p ∧ InA230223 q ∧ InA230223 r ∧ InA230223 s ∧ p + q + r + s = 2 * 3548 :=
  ⟨7, 11, 1601, 5477, by norm_num, by norm_num, by norm_num, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, by norm_num⟩
private theorem exists_3549 : ∃ p q r s : ℕ, p ≤ q ∧ q ≤ r ∧ r ≤ s ∧ InA230223 p ∧ InA230223 q ∧ InA230223 r ∧ InA230223 s ∧ p + q + r + s = 2 * 3549 :=
  ⟨7, 47, 1747, 5297, by norm_num, by norm_num, by norm_num, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, by norm_num⟩
private theorem exists_3550 : ∃ p q r s : ℕ, p ≤ q ∧ q ≤ r ∧ r ≤ s ∧ InA230223 p ∧ InA230223 q ∧ InA230223 r ∧ InA230223 s ∧ p + q + r + s = 2 * 3550 :=
  ⟨7, 17, 367, 6709, by norm_num, by norm_num, by norm_num, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, by norm_num⟩
private theorem exists_3551 : ∃ p q r s : ℕ, p ≤ q ∧ q ≤ r ∧ r ≤ s ∧ InA230223 p ∧ InA230223 q ∧ InA230223 r ∧ InA230223 s ∧ p + q + r + s = 2 * 3551 :=
  ⟨7, 17, 1601, 5477, by norm_num, by norm_num, by norm_num, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, by norm_num⟩
private theorem exists_3552 : ∃ p q r s : ℕ, p ≤ q ∧ q ≤ r ∧ r ≤ s ∧ InA230223 p ∧ InA230223 q ∧ InA230223 r ∧ InA230223 s ∧ p + q + r + s = 2 * 3552 :=
  ⟨7, 19, 1601, 5477, by norm_num, by norm_num, by norm_num, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, by norm_num⟩
private theorem exists_3553 : ∃ p q r s : ℕ, p ≤ q ∧ q ≤ r ∧ r ≤ s ∧ InA230223 p ∧ InA230223 q ∧ InA230223 r ∧ InA230223 s ∧ p + q + r + s = 2 * 3553 :=
  ⟨7, 317, 3391, 3391, by norm_num, by norm_num, by norm_num, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, by norm_num⟩
private theorem exists_3554 : ∃ p q r s : ℕ, p ≤ q ∧ q ≤ r ∧ r ≤ s ∧ InA230223 p ∧ InA230223 q ∧ InA230223 r ∧ InA230223 s ∧ p + q + r + s = 2 * 3554 :=
  ⟨7, 59, 1181, 5861, by norm_num, by norm_num, by norm_num, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, by norm_num⟩
private theorem exists_3555 : ∃ p q r s : ℕ, p ≤ q ∧ q ≤ r ∧ r ≤ s ∧ InA230223 p ∧ InA230223 q ∧ InA230223 r ∧ InA230223 s ∧ p + q + r + s = 2 * 3555 :=
  ⟨7, 7, 317, 6779, by norm_num, by norm_num, by norm_num, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, by norm_num⟩
private theorem exists_3556 : ∃ p q r s : ℕ, p ≤ q ∧ q ≤ r ∧ r ≤ s ∧ InA230223 p ∧ InA230223 q ∧ InA230223 r ∧ InA230223 s ∧ p + q + r + s = 2 * 3556 :=
  ⟨7, 7, 2749, 4349, by norm_num, by norm_num, by norm_num, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, by norm_num⟩
private theorem exists_3557 : ∃ p q r s : ℕ, p ≤ q ∧ q ≤ r ∧ r ≤ s ∧ InA230223 p ∧ InA230223 q ∧ InA230223 r ∧ InA230223 s ∧ p + q + r + s = 2 * 3557 :=
  ⟨7, 7, 739, 6361, by norm_num, by norm_num, by norm_num, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, by norm_num⟩
private theorem exists_3558 : ∃ p q r s : ℕ, p ≤ q ∧ q ≤ r ∧ r ≤ s ∧ InA230223 p ∧ InA230223 q ∧ InA230223 r ∧ InA230223 s ∧ p + q + r + s = 2 * 3558 :=
  ⟨7, 11, 2749, 4349, by norm_num, by norm_num, by norm_num, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, by norm_num⟩
private theorem exists_3559 : ∃ p q r s : ℕ, p ≤ q ∧ q ≤ r ∧ r ≤ s ∧ InA230223 p ∧ InA230223 q ∧ InA230223 r ∧ InA230223 s ∧ p + q + r + s = 2 * 3559 :=
  ⟨7, 11, 739, 6361, by norm_num, by norm_num, by norm_num, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, by norm_num⟩
private theorem exists_3560 : ∃ p q r s : ℕ, p ≤ q ∧ q ≤ r ∧ r ≤ s ∧ InA230223 p ∧ InA230223 q ∧ InA230223 r ∧ InA230223 s ∧ p + q + r + s = 2 * 3560 :=
  ⟨7, 17, 317, 6779, by norm_num, by norm_num, by norm_num, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, by norm_num⟩
private theorem exists_3561 : ∃ p q r s : ℕ, p ≤ q ∧ q ≤ r ∧ r ≤ s ∧ InA230223 p ∧ InA230223 q ∧ InA230223 r ∧ InA230223 s ∧ p + q + r + s = 2 * 3561 :=
  ⟨7, 17, 2749, 4349, by norm_num, by norm_num, by norm_num, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, by norm_num⟩
private theorem exists_3562 : ∃ p q r s : ℕ, p ≤ q ∧ q ≤ r ∧ r ≤ s ∧ InA230223 p ∧ InA230223 q ∧ InA230223 r ∧ InA230223 s ∧ p + q + r + s = 2 * 3562 :=
  ⟨7, 17, 739, 6361, by norm_num, by norm_num, by norm_num, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, by norm_num⟩
private theorem exists_3563 : ∃ p q r s : ℕ, p ≤ q ∧ q ≤ r ∧ r ≤ s ∧ InA230223 p ∧ InA230223 q ∧ InA230223 r ∧ InA230223 s ∧ p + q + r + s = 2 * 3563 :=
  ⟨7, 19, 739, 6361, by norm_num, by norm_num, by norm_num, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, by norm_num⟩
private theorem exists_3564 : ∃ p q r s : ℕ, p ≤ q ∧ q ≤ r ∧ r ≤ s ∧ InA230223 p ∧ InA230223 q ∧ InA230223 r ∧ InA230223 s ∧ p + q + r + s = 2 * 3564 :=
  ⟨7, 79, 1181, 5861, by norm_num, by norm_num, by norm_num, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, by norm_num⟩
private theorem exists_3565 : ∃ p q r s : ℕ, p ≤ q ∧ q ≤ r ∧ r ≤ s ∧ InA230223 p ∧ InA230223 q ∧ InA230223 r ∧ InA230223 s ∧ p + q + r + s = 2 * 3565 :=
  ⟨7, 7, 7, 7109, by norm_num, by norm_num, by norm_num, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, by norm_num⟩
private theorem exists_3566 : ∃ p q r s : ℕ, p ≤ q ∧ q ≤ r ∧ r ≤ s ∧ InA230223 p ∧ InA230223 q ∧ InA230223 r ∧ InA230223 s ∧ p + q + r + s = 2 * 3566 :=
  ⟨7, 7, 409, 6709, by norm_num, by norm_num, by norm_num, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, by norm_num⟩
private theorem exists_3567 : ∃ p q r s : ℕ, p ≤ q ∧ q ≤ r ∧ r ≤ s ∧ InA230223 p ∧ InA230223 q ∧ InA230223 r ∧ InA230223 s ∧ p + q + r + s = 2 * 3567 :=
  ⟨7, 7, 11, 7109, by norm_num, by norm_num, by norm_num, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, by norm_num⟩
private theorem exists_3568 : ∃ p q r s : ℕ, p ≤ q ∧ q ≤ r ∧ r ≤ s ∧ InA230223 p ∧ InA230223 q ∧ InA230223 r ∧ InA230223 s ∧ p + q + r + s = 2 * 3568 :=
  ⟨7, 11, 409, 6709, by norm_num, by norm_num, by norm_num, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, by norm_num⟩
private theorem exists_3569 : ∃ p q r s : ℕ, p ≤ q ∧ q ≤ r ∧ r ≤ s ∧ InA230223 p ∧ InA230223 q ∧ InA230223 r ∧ InA230223 s ∧ p + q + r + s = 2 * 3569 :=
  ⟨7, 11, 11, 7109, by norm_num, by norm_num, by norm_num, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, by norm_num⟩
private theorem exists_3570 : ∃ p q r s : ℕ, p ≤ q ∧ q ≤ r ∧ r ≤ s ∧ InA230223 p ∧ InA230223 q ∧ InA230223 r ∧ InA230223 s ∧ p + q + r + s = 2 * 3570 :=
  ⟨7, 7, 17, 7109, by norm_num, by norm_num, by norm_num, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, by norm_num⟩
private theorem exists_3571 : ∃ p q r s : ℕ, p ≤ q ∧ q ≤ r ∧ r ≤ s ∧ InA230223 p ∧ InA230223 q ∧ InA230223 r ∧ InA230223 s ∧ p + q + r + s = 2 * 3571 :=
  ⟨7, 7, 19, 7109, by norm_num, by norm_num, by norm_num, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, by norm_num⟩
private theorem exists_3572 : ∃ p q r s : ℕ, p ≤ q ∧ q ≤ r ∧ r ≤ s ∧ InA230223 p ∧ InA230223 q ∧ InA230223 r ∧ InA230223 s ∧ p + q + r + s = 2 * 3572 :=
  ⟨7, 11, 17, 7109, by norm_num, by norm_num, by norm_num, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, by norm_num⟩
private theorem exists_3573 : ∃ p q r s : ℕ, p ≤ q ∧ q ≤ r ∧ r ≤ s ∧ InA230223 p ∧ InA230223 q ∧ InA230223 r ∧ InA230223 s ∧ p + q + r + s = 2 * 3573 :=
  ⟨7, 11, 19, 7109, by norm_num, by norm_num, by norm_num, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, by norm_num⟩
private theorem exists_3574 : ∃ p q r s : ℕ, p ≤ q ∧ q ≤ r ∧ r ≤ s ∧ InA230223 p ∧ InA230223 q ∧ InA230223 r ∧ InA230223 s ∧ p + q + r + s = 2 * 3574 :=
  ⟨7, 7, 1307, 5827, by norm_num, by norm_num, by norm_num, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, by norm_num⟩
private theorem exists_3575 : ∃ p q r s : ℕ, p ≤ q ∧ q ≤ r ∧ r ≤ s ∧ InA230223 p ∧ InA230223 q ∧ InA230223 r ∧ InA230223 s ∧ p + q + r + s = 2 * 3575 :=
  ⟨7, 17, 17, 7109, by norm_num, by norm_num, by norm_num, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, by norm_num⟩
private theorem exists_3576 : ∃ p q r s : ℕ, p ≤ q ∧ q ≤ r ∧ r ≤ s ∧ InA230223 p ∧ InA230223 q ∧ InA230223 r ∧ InA230223 s ∧ p + q + r + s = 2 * 3576 :=
  ⟨7, 11, 1307, 5827, by norm_num, by norm_num, by norm_num, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, by norm_num⟩
private theorem exists_3577 : ∃ p q r s : ℕ, p ≤ q ∧ q ≤ r ∧ r ≤ s ∧ InA230223 p ∧ InA230223 q ∧ InA230223 r ∧ InA230223 s ∧ p + q + r + s = 2 * 3577 :=
  ⟨7, 7, 31, 7109, by norm_num, by norm_num, by norm_num, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, by norm_num⟩
private theorem exists_3578 : ∃ p q r s : ℕ, p ≤ q ∧ q ≤ r ∧ r ≤ s ∧ InA230223 p ∧ InA230223 q ∧ InA230223 r ∧ InA230223 s ∧ p + q + r + s = 2 * 3578 :=
  ⟨7, 31, 409, 6709, by norm_num, by norm_num, by norm_num, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, by norm_num⟩
private theorem exists_3579 : ∃ p q r s : ℕ, p ≤ q ∧ q ≤ r ∧ r ≤ s ∧ InA230223 p ∧ InA230223 q ∧ InA230223 r ∧ InA230223 s ∧ p + q + r + s = 2 * 3579 :=
  ⟨7, 11, 31, 7109, by norm_num, by norm_num, by norm_num, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, by norm_num⟩
private theorem exists_3580 : ∃ p q r s : ℕ, p ≤ q ∧ q ≤ r ∧ r ≤ s ∧ InA230223 p ∧ InA230223 q ∧ InA230223 r ∧ InA230223 s ∧ p + q + r + s = 2 * 3580 :=
  ⟨7, 7, 37, 7109, by norm_num, by norm_num, by norm_num, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, by norm_num⟩
private theorem exists_3581 : ∃ p q r s : ℕ, p ≤ q ∧ q ≤ r ∧ r ≤ s ∧ InA230223 p ∧ InA230223 q ∧ InA230223 r ∧ InA230223 s ∧ p + q + r + s = 2 * 3581 :=
  ⟨7, 7, 787, 6361, by norm_num, by norm_num, by norm_num, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, by norm_num⟩
private theorem exists_3582 : ∃ p q r s : ℕ, p ≤ q ∧ q ≤ r ∧ r ≤ s ∧ InA230223 p ∧ InA230223 q ∧ InA230223 r ∧ InA230223 s ∧ p + q + r + s = 2 * 3582 :=
  ⟨7, 11, 37, 7109, by norm_num, by norm_num, by norm_num, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, by norm_num⟩
private theorem exists_3583 : ∃ p q r s : ℕ, p ≤ q ∧ q ≤ r ∧ r ≤ s ∧ InA230223 p ∧ InA230223 q ∧ InA230223 r ∧ InA230223 s ∧ p + q + r + s = 2 * 3583 :=
  ⟨7, 11, 787, 6361, by norm_num, by norm_num, by norm_num, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, by norm_num⟩
private theorem exists_3584 : ∃ p q r s : ℕ, p ≤ q ∧ q ≤ r ∧ r ≤ s ∧ InA230223 p ∧ InA230223 q ∧ InA230223 r ∧ InA230223 s ∧ p + q + r + s = 2 * 3584 :=
  ⟨7, 131, 3449, 3581, by norm_num, by norm_num, by norm_num, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, by norm_num⟩
private theorem exists_3585 : ∃ p q r s : ℕ, p ≤ q ∧ q ≤ r ∧ r ≤ s ∧ InA230223 p ∧ InA230223 q ∧ InA230223 r ∧ InA230223 s ∧ p + q + r + s = 2 * 3585 :=
  ⟨7, 7, 47, 7109, by norm_num, by norm_num, by norm_num, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, by norm_num⟩
private theorem exists_3586 : ∃ p q r s : ℕ, p ≤ q ∧ q ≤ r ∧ r ≤ s ∧ InA230223 p ∧ InA230223 q ∧ InA230223 r ∧ InA230223 s ∧ p + q + r + s = 2 * 3586 :=
  ⟨7, 17, 787, 6361, by norm_num, by norm_num, by norm_num, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, by norm_num⟩
private theorem exists_3587 : ∃ p q r s : ℕ, p ≤ q ∧ q ≤ r ∧ r ≤ s ∧ InA230223 p ∧ InA230223 q ∧ InA230223 r ∧ InA230223 s ∧ p + q + r + s = 2 * 3587 :=
  ⟨7, 11, 47, 7109, by norm_num, by norm_num, by norm_num, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, by norm_num⟩
private theorem exists_3588 : ∃ p q r s : ℕ, p ≤ q ∧ q ≤ r ∧ r ≤ s ∧ InA230223 p ∧ InA230223 q ∧ InA230223 r ∧ InA230223 s ∧ p + q + r + s = 2 * 3588 :=
  ⟨7, 7, 3581, 3581, by norm_num, by norm_num, by norm_num, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, by norm_num⟩
private theorem exists_3589 : ∃ p q r s : ℕ, p ≤ q ∧ q ≤ r ∧ r ≤ s ∧ InA230223 p ∧ InA230223 q ∧ InA230223 r ∧ InA230223 s ∧ p + q + r + s = 2 * 3589 :=
  ⟨7, 31, 31, 7109, by norm_num, by norm_num, by norm_num, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, by norm_num⟩
private theorem exists_3590 : ∃ p q r s : ℕ, p ≤ q ∧ q ≤ r ∧ r ≤ s ∧ InA230223 p ∧ InA230223 q ∧ InA230223 r ∧ InA230223 s ∧ p + q + r + s = 2 * 3590 :=
  ⟨7, 11, 3581, 3581, by norm_num, by norm_num, by norm_num, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, by norm_num⟩
private theorem exists_3591 : ∃ p q r s : ℕ, p ≤ q ∧ q ≤ r ∧ r ≤ s ∧ InA230223 p ∧ InA230223 q ∧ InA230223 r ∧ InA230223 s ∧ p + q + r + s = 2 * 3591 :=
  ⟨7, 7, 59, 7109, by norm_num, by norm_num, by norm_num, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, by norm_num⟩
private theorem exists_3592 : ∃ p q r s : ℕ, p ≤ q ∧ q ≤ r ∧ r ≤ s ∧ InA230223 p ∧ InA230223 q ∧ InA230223 r ∧ InA230223 s ∧ p + q + r + s = 2 * 3592 :=
  ⟨7, 31, 37, 7109, by norm_num, by norm_num, by norm_num, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, by norm_num⟩
private theorem exists_3593 : ∃ p q r s : ℕ, p ≤ q ∧ q ≤ r ∧ r ≤ s ∧ InA230223 p ∧ InA230223 q ∧ InA230223 r ∧ InA230223 s ∧ p + q + r + s = 2 * 3593 :=
  ⟨7, 11, 59, 7109, by norm_num, by norm_num, by norm_num, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, by norm_num⟩
private theorem exists_3594 : ∃ p q r s : ℕ, p ≤ q ∧ q ≤ r ∧ r ≤ s ∧ InA230223 p ∧ InA230223 q ∧ InA230223 r ∧ InA230223 s ∧ p + q + r + s = 2 * 3594 :=
  ⟨7, 7, 1697, 5477, by norm_num, by norm_num, by norm_num, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, by norm_num⟩
private theorem exists_3595 : ∃ p q r s : ℕ, p ≤ q ∧ q ≤ r ∧ r ≤ s ∧ InA230223 p ∧ InA230223 q ∧ InA230223 r ∧ InA230223 s ∧ p + q + r + s = 2 * 3595 :=
  ⟨7, 37, 37, 7109, by norm_num, by norm_num, by norm_num, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, by norm_num⟩
private theorem exists_3596 : ∃ p q r s : ℕ, p ≤ q ∧ q ≤ r ∧ r ≤ s ∧ InA230223 p ∧ InA230223 q ∧ InA230223 r ∧ InA230223 s ∧ p + q + r + s = 2 * 3596 :=
  ⟨7, 11, 1697, 5477, by norm_num, by norm_num, by norm_num, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, by norm_num⟩
private theorem exists_3597 : ∃ p q r s : ℕ, p ≤ q ∧ q ≤ r ∧ r ≤ s ∧ InA230223 p ∧ InA230223 q ∧ InA230223 r ∧ InA230223 s ∧ p + q + r + s = 2 * 3597 :=
  ⟨7, 19, 59, 7109, by norm_num, by norm_num, by norm_num, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, by norm_num⟩
private theorem exists_3598 : ∃ p q r s : ℕ, p ≤ q ∧ q ≤ r ∧ r ≤ s ∧ InA230223 p ∧ InA230223 q ∧ InA230223 r ∧ InA230223 s ∧ p + q + r + s = 2 * 3598 :=
  ⟨7, 7, 3251, 3931, by norm_num, by norm_num, by norm_num, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, by norm_num⟩
private theorem exists_3599 : ∃ p q r s : ℕ, p ≤ q ∧ q ≤ r ∧ r ≤ s ∧ InA230223 p ∧ InA230223 q ∧ InA230223 r ∧ InA230223 s ∧ p + q + r + s = 2 * 3599 :=
  ⟨7, 17, 1697, 5477, by norm_num, by norm_num, by norm_num, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, by norm_num⟩
private theorem exists_3600 : ∃ p q r s : ℕ, p ≤ q ∧ q ≤ r ∧ r ≤ s ∧ InA230223 p ∧ InA230223 q ∧ InA230223 r ∧ InA230223 s ∧ p + q + r + s = 2 * 3600 :=
  ⟨7, 11, 3251, 3931, by norm_num, by norm_num, by norm_num, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, by norm_num⟩

private theorem block_3451_3475 (n : ℕ) (hlo : 3451 ≤ n) (hhi : n ≤ 3475) :
    ∃ p q r s : ℕ, p ≤ q ∧ q ≤ r ∧ r ≤ s ∧ InA230223 p ∧ InA230223 q ∧ InA230223 r ∧ InA230223 s ∧ p + q + r + s = 2 * n := by
  interval_cases n
  · exact exists_3451
  · exact exists_3452
  · exact exists_3453
  · exact exists_3454
  · exact exists_3455
  · exact exists_3456
  · exact exists_3457
  · exact exists_3458
  · exact exists_3459
  · exact exists_3460
  · exact exists_3461
  · exact exists_3462
  · exact exists_3463
  · exact exists_3464
  · exact exists_3465
  · exact exists_3466
  · exact exists_3467
  · exact exists_3468
  · exact exists_3469
  · exact exists_3470
  · exact exists_3471
  · exact exists_3472
  · exact exists_3473
  · exact exists_3474
  · exact exists_3475
private theorem block_3476_3500 (n : ℕ) (hlo : 3476 ≤ n) (hhi : n ≤ 3500) :
    ∃ p q r s : ℕ, p ≤ q ∧ q ≤ r ∧ r ≤ s ∧ InA230223 p ∧ InA230223 q ∧ InA230223 r ∧ InA230223 s ∧ p + q + r + s = 2 * n := by
  interval_cases n
  · exact exists_3476
  · exact exists_3477
  · exact exists_3478
  · exact exists_3479
  · exact exists_3480
  · exact exists_3481
  · exact exists_3482
  · exact exists_3483
  · exact exists_3484
  · exact exists_3485
  · exact exists_3486
  · exact exists_3487
  · exact exists_3488
  · exact exists_3489
  · exact exists_3490
  · exact exists_3491
  · exact exists_3492
  · exact exists_3493
  · exact exists_3494
  · exact exists_3495
  · exact exists_3496
  · exact exists_3497
  · exact exists_3498
  · exact exists_3499
  · exact exists_3500
private theorem block_3501_3525 (n : ℕ) (hlo : 3501 ≤ n) (hhi : n ≤ 3525) :
    ∃ p q r s : ℕ, p ≤ q ∧ q ≤ r ∧ r ≤ s ∧ InA230223 p ∧ InA230223 q ∧ InA230223 r ∧ InA230223 s ∧ p + q + r + s = 2 * n := by
  interval_cases n
  · exact exists_3501
  · exact exists_3502
  · exact exists_3503
  · exact exists_3504
  · exact exists_3505
  · exact exists_3506
  · exact exists_3507
  · exact exists_3508
  · exact exists_3509
  · exact exists_3510
  · exact exists_3511
  · exact exists_3512
  · exact exists_3513
  · exact exists_3514
  · exact exists_3515
  · exact exists_3516
  · exact exists_3517
  · exact exists_3518
  · exact exists_3519
  · exact exists_3520
  · exact exists_3521
  · exact exists_3522
  · exact exists_3523
  · exact exists_3524
  · exact exists_3525
private theorem block_3526_3550 (n : ℕ) (hlo : 3526 ≤ n) (hhi : n ≤ 3550) :
    ∃ p q r s : ℕ, p ≤ q ∧ q ≤ r ∧ r ≤ s ∧ InA230223 p ∧ InA230223 q ∧ InA230223 r ∧ InA230223 s ∧ p + q + r + s = 2 * n := by
  interval_cases n
  · exact exists_3526
  · exact exists_3527
  · exact exists_3528
  · exact exists_3529
  · exact exists_3530
  · exact exists_3531
  · exact exists_3532
  · exact exists_3533
  · exact exists_3534
  · exact exists_3535
  · exact exists_3536
  · exact exists_3537
  · exact exists_3538
  · exact exists_3539
  · exact exists_3540
  · exact exists_3541
  · exact exists_3542
  · exact exists_3543
  · exact exists_3544
  · exact exists_3545
  · exact exists_3546
  · exact exists_3547
  · exact exists_3548
  · exact exists_3549
  · exact exists_3550
private theorem block_3551_3575 (n : ℕ) (hlo : 3551 ≤ n) (hhi : n ≤ 3575) :
    ∃ p q r s : ℕ, p ≤ q ∧ q ≤ r ∧ r ≤ s ∧ InA230223 p ∧ InA230223 q ∧ InA230223 r ∧ InA230223 s ∧ p + q + r + s = 2 * n := by
  interval_cases n
  · exact exists_3551
  · exact exists_3552
  · exact exists_3553
  · exact exists_3554
  · exact exists_3555
  · exact exists_3556
  · exact exists_3557
  · exact exists_3558
  · exact exists_3559
  · exact exists_3560
  · exact exists_3561
  · exact exists_3562
  · exact exists_3563
  · exact exists_3564
  · exact exists_3565
  · exact exists_3566
  · exact exists_3567
  · exact exists_3568
  · exact exists_3569
  · exact exists_3570
  · exact exists_3571
  · exact exists_3572
  · exact exists_3573
  · exact exists_3574
  · exact exists_3575
private theorem block_3576_3600 (n : ℕ) (hlo : 3576 ≤ n) (hhi : n ≤ 3600) :
    ∃ p q r s : ℕ, p ≤ q ∧ q ≤ r ∧ r ≤ s ∧ InA230223 p ∧ InA230223 q ∧ InA230223 r ∧ InA230223 s ∧ p + q + r + s = 2 * n := by
  interval_cases n
  · exact exists_3576
  · exact exists_3577
  · exact exists_3578
  · exact exists_3579
  · exact exists_3580
  · exact exists_3581
  · exact exists_3582
  · exact exists_3583
  · exact exists_3584
  · exact exists_3585
  · exact exists_3586
  · exact exists_3587
  · exact exists_3588
  · exact exists_3589
  · exact exists_3590
  · exact exists_3591
  · exact exists_3592
  · exact exists_3593
  · exact exists_3594
  · exact exists_3595
  · exact exists_3596
  · exact exists_3597
  · exact exists_3598
  · exact exists_3599
  · exact exists_3600

private theorem of_range (n : ℕ) (hlo : 3451 ≤ n) (hN : n ≤ 3600) :
    ∃ p q r s : ℕ, p ≤ q ∧ q ≤ r ∧ r ≤ s ∧ InA230223 p ∧ InA230223 q ∧ InA230223 r ∧ InA230223 s ∧ p + q + r + s = 2 * n := by
  rcases Nat.lt_or_ge n 3476 with h3476 | h3476
  · exact block_3451_3475 n hlo (Nat.lt_succ_iff.mp h3476)
  rcases Nat.lt_or_ge n 3501 with h3501 | h3501
  · exact block_3476_3500 n h3476 (Nat.lt_succ_iff.mp h3501)
  rcases Nat.lt_or_ge n 3526 with h3526 | h3526
  · exact block_3501_3525 n h3501 (Nat.lt_succ_iff.mp h3526)
  rcases Nat.lt_or_ge n 3551 with h3551 | h3551
  · exact block_3526_3550 n h3526 (Nat.lt_succ_iff.mp h3551)
  rcases Nat.lt_or_ge n 3576 with h3576 | h3576
  · exact block_3551_3575 n h3551 (Nat.lt_succ_iff.mp h3576)
  exact block_3576_3600 n h3576 hN

def H1 : Prop := ∀ n : ℕ, 3450 < n → n ≤ 3600 → ∃ p q r s : ℕ, p ≤ q ∧ q ≤ r ∧ r ≤ s ∧ InA230223 p ∧ InA230223 q ∧ InA230223 r ∧ InA230223 s ∧ p + q + r + s = 2 * n

def H2 : Prop := ∀ n : ℕ, 3600 < n → ∃ p q r s : ℕ, p ≤ q ∧ q ≤ r ∧ r ≤ s ∧ InA230223 p ∧ InA230223 q ∧ InA230223 r ∧ InA230223 s ∧ p + q + r + s = 2 * n

theorem H1_holds : H1 := by
  intro n hlo hhi
  have hl : 3451 ≤ n := by omega
  exact of_range n hl hhi

theorem main : H1 → H2 → OMA.R_oeis_a230224_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 n hlo
  by_cases hle : n ≤ 3600
  · exact h1 n hlo hle
  · exact h2 n (by omega)

end OMA.R_oeis_a230224_R1_H2_R1_H2_R1_H2_R1_H2_R1

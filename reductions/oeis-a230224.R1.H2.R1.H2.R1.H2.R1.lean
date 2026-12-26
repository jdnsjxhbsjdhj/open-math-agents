import OMAReductions.R_oeis_a230224_R1_H2_R1_H2_R1
import Mathlib

/-! Threshold split for H2 of oeis-a230224.R1.H2.R1.H2.R1 at n = 3450 (cases in [3301, 3450]). -/

namespace OMA.R_oeis_a230224_R1_H2_R1_H2_R1_H2_R1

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

private theorem exists_3301 : ∃ p q r s : ℕ, p ≤ q ∧ q ≤ r ∧ r ≤ s ∧ InA230223 p ∧ InA230223 q ∧ InA230223 r ∧ InA230223 s ∧ p + q + r + s = 2 * 3301 :=
  ⟨7, 7, 1601, 4987, by norm_num, by norm_num, by norm_num, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, by norm_num⟩
private theorem exists_3302 : ∃ p q r s : ℕ, p ≤ q ∧ q ≤ r ∧ r ≤ s ∧ InA230223 p ∧ InA230223 q ∧ InA230223 r ∧ InA230223 s ∧ p + q + r + s = 2 * 3302 :=
  ⟨7, 7, 229, 6361, by norm_num, by norm_num, by norm_num, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, by norm_num⟩
private theorem exists_3303 : ∃ p q r s : ℕ, p ≤ q ∧ q ≤ r ∧ r ≤ s ∧ InA230223 p ∧ InA230223 q ∧ InA230223 r ∧ InA230223 s ∧ p + q + r + s = 2 * 3303 :=
  ⟨7, 11, 1601, 4987, by norm_num, by norm_num, by norm_num, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, by norm_num⟩
private theorem exists_3304 : ∃ p q r s : ℕ, p ≤ q ∧ q ≤ r ∧ r ≤ s ∧ InA230223 p ∧ InA230223 q ∧ InA230223 r ∧ InA230223 s ∧ p + q + r + s = 2 * 3304 :=
  ⟨7, 11, 229, 6361, by norm_num, by norm_num, by norm_num, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, by norm_num⟩
private theorem exists_3305 : ∃ p q r s : ℕ, p ≤ q ∧ q ≤ r ∧ r ≤ s ∧ InA230223 p ∧ InA230223 q ∧ InA230223 r ∧ InA230223 s ∧ p + q + r + s = 2 * 3305 :=
  ⟨7, 17, 317, 6269, by norm_num, by norm_num, by norm_num, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, by norm_num⟩
private theorem exists_3306 : ∃ p q r s : ℕ, p ≤ q ∧ q ≤ r ∧ r ≤ s ∧ InA230223 p ∧ InA230223 q ∧ InA230223 r ∧ InA230223 s ∧ p + q + r + s = 2 * 3306 :=
  ⟨7, 17, 1601, 4987, by norm_num, by norm_num, by norm_num, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, by norm_num⟩
private theorem exists_3307 : ∃ p q r s : ℕ, p ≤ q ∧ q ≤ r ∧ r ≤ s ∧ InA230223 p ∧ InA230223 q ∧ InA230223 r ∧ InA230223 s ∧ p + q + r + s = 2 * 3307 :=
  ⟨7, 7, 739, 5861, by norm_num, by norm_num, by norm_num, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, by norm_num⟩
private theorem exists_3308 : ∃ p q r s : ℕ, p ≤ q ∧ q ≤ r ∧ r ≤ s ∧ InA230223 p ∧ InA230223 q ∧ InA230223 r ∧ InA230223 s ∧ p + q + r + s = 2 * 3308 :=
  ⟨7, 19, 229, 6361, by norm_num, by norm_num, by norm_num, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, by norm_num⟩
private theorem exists_3309 : ∃ p q r s : ℕ, p ≤ q ∧ q ≤ r ∧ r ≤ s ∧ InA230223 p ∧ InA230223 q ∧ InA230223 r ∧ InA230223 s ∧ p + q + r + s = 2 * 3309 :=
  ⟨7, 7, 1307, 5297, by norm_num, by norm_num, by norm_num, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, by norm_num⟩
private theorem exists_3310 : ∃ p q r s : ℕ, p ≤ q ∧ q ≤ r ∧ r ≤ s ∧ InA230223 p ∧ InA230223 q ∧ InA230223 r ∧ InA230223 s ∧ p + q + r + s = 2 * 3310 :=
  ⟨7, 7, 1697, 4909, by norm_num, by norm_num, by norm_num, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, by norm_num⟩
private theorem exists_3311 : ∃ p q r s : ℕ, p ≤ q ∧ q ≤ r ∧ r ≤ s ∧ InA230223 p ∧ InA230223 q ∧ InA230223 r ∧ InA230223 s ∧ p + q + r + s = 2 * 3311 :=
  ⟨7, 7, 409, 6199, by norm_num, by norm_num, by norm_num, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, by norm_num⟩
private theorem exists_3312 : ∃ p q r s : ℕ, p ≤ q ∧ q ≤ r ∧ r ≤ s ∧ InA230223 p ∧ InA230223 q ∧ InA230223 r ∧ InA230223 s ∧ p + q + r + s = 2 * 3312 :=
  ⟨7, 11, 1697, 4909, by norm_num, by norm_num, by norm_num, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, by norm_num⟩
private theorem exists_3313 : ∃ p q r s : ℕ, p ≤ q ∧ q ≤ r ∧ r ≤ s ∧ InA230223 p ∧ InA230223 q ∧ InA230223 r ∧ InA230223 s ∧ p + q + r + s = 2 * 3313 :=
  ⟨7, 11, 409, 6199, by norm_num, by norm_num, by norm_num, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, by norm_num⟩
private theorem exists_3314 : ∃ p q r s : ℕ, p ≤ q ∧ q ≤ r ∧ r ≤ s ∧ InA230223 p ∧ InA230223 q ∧ InA230223 r ∧ InA230223 s ∧ p + q + r + s = 2 * 3314 :=
  ⟨7, 7, 787, 5827, by norm_num, by norm_num, by norm_num, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, by norm_num⟩
private theorem exists_3315 : ∃ p q r s : ℕ, p ≤ q ∧ q ≤ r ∧ r ≤ s ∧ InA230223 p ∧ InA230223 q ∧ InA230223 r ∧ InA230223 s ∧ p + q + r + s = 2 * 3315 :=
  ⟨7, 17, 1697, 4909, by norm_num, by norm_num, by norm_num, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, by norm_num⟩
private theorem exists_3316 : ∃ p q r s : ℕ, p ≤ q ∧ q ≤ r ∧ r ≤ s ∧ InA230223 p ∧ InA230223 q ∧ InA230223 r ∧ InA230223 s ∧ p + q + r + s = 2 * 3316 :=
  ⟨7, 11, 787, 5827, by norm_num, by norm_num, by norm_num, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, by norm_num⟩
private theorem exists_3317 : ∃ p q r s : ℕ, p ≤ q ∧ q ≤ r ∧ r ≤ s ∧ InA230223 p ∧ InA230223 q ∧ InA230223 r ∧ InA230223 s ∧ p + q + r + s = 2 * 3317 :=
  ⟨7, 19, 409, 6199, by norm_num, by norm_num, by norm_num, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, by norm_num⟩
private theorem exists_3318 : ∃ p q r s : ℕ, p ≤ q ∧ q ≤ r ∧ r ≤ s ∧ InA230223 p ∧ InA230223 q ∧ InA230223 r ∧ InA230223 s ∧ p + q + r + s = 2 * 3318 :=
  ⟨7, 131, 229, 6269, by norm_num, by norm_num, by norm_num, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, by norm_num⟩
private theorem exists_3319 : ∃ p q r s : ℕ, p ≤ q ∧ q ≤ r ∧ r ≤ s ∧ InA230223 p ∧ InA230223 q ∧ InA230223 r ∧ InA230223 s ∧ p + q + r + s = 2 * 3319 :=
  ⟨7, 17, 787, 5827, by norm_num, by norm_num, by norm_num, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, by norm_num⟩
private theorem exists_3320 : ∃ p q r s : ℕ, p ≤ q ∧ q ≤ r ∧ r ≤ s ∧ InA230223 p ∧ InA230223 q ∧ InA230223 r ∧ InA230223 s ∧ p + q + r + s = 2 * 3320 :=
  ⟨7, 19, 787, 5827, by norm_num, by norm_num, by norm_num, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, by norm_num⟩
private theorem exists_3321 : ∃ p q r s : ℕ, p ≤ q ∧ q ≤ r ∧ r ≤ s ∧ InA230223 p ∧ InA230223 q ∧ InA230223 r ∧ InA230223 s ∧ p + q + r + s = 2 * 3321 :=
  ⟨7, 31, 1307, 5297, by norm_num, by norm_num, by norm_num, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, by norm_num⟩
private theorem exists_3322 : ∃ p q r s : ℕ, p ≤ q ∧ q ≤ r ∧ r ≤ s ∧ InA230223 p ∧ InA230223 q ∧ InA230223 r ∧ InA230223 s ∧ p + q + r + s = 2 * 3322 :=
  ⟨7, 7, 431, 6199, by norm_num, by norm_num, by norm_num, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, by norm_num⟩
private theorem exists_3323 : ∃ p q r s : ℕ, p ≤ q ∧ q ≤ r ∧ r ≤ s ∧ InA230223 p ∧ InA230223 q ∧ InA230223 r ∧ InA230223 s ∧ p + q + r + s = 2 * 3323 :=
  ⟨7, 31, 409, 6199, by norm_num, by norm_num, by norm_num, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, by norm_num⟩
private theorem exists_3324 : ∃ p q r s : ℕ, p ≤ q ∧ q ≤ r ∧ r ≤ s ∧ InA230223 p ∧ InA230223 q ∧ InA230223 r ∧ InA230223 s ∧ p + q + r + s = 2 * 3324 :=
  ⟨7, 11, 431, 6199, by norm_num, by norm_num, by norm_num, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, by norm_num⟩
private theorem exists_3325 : ∃ p q r s : ℕ, p ≤ q ∧ q ≤ r ∧ r ≤ s ∧ InA230223 p ∧ InA230223 q ∧ InA230223 r ∧ InA230223 s ∧ p + q + r + s = 2 * 3325 :=
  ⟨7, 7, 367, 6269, by norm_num, by norm_num, by norm_num, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, by norm_num⟩
private theorem exists_3326 : ∃ p q r s : ℕ, p ≤ q ∧ q ≤ r ∧ r ≤ s ∧ InA230223 p ∧ InA230223 q ∧ InA230223 r ∧ InA230223 s ∧ p + q + r + s = 2 * 3326 :=
  ⟨7, 31, 787, 5827, by norm_num, by norm_num, by norm_num, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, by norm_num⟩
private theorem exists_3327 : ∃ p q r s : ℕ, p ≤ q ∧ q ≤ r ∧ r ≤ s ∧ InA230223 p ∧ InA230223 q ∧ InA230223 r ∧ InA230223 s ∧ p + q + r + s = 2 * 3327 :=
  ⟨7, 11, 367, 6269, by norm_num, by norm_num, by norm_num, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, by norm_num⟩
private theorem exists_3328 : ∃ p q r s : ℕ, p ≤ q ∧ q ≤ r ∧ r ≤ s ∧ InA230223 p ∧ InA230223 q ∧ InA230223 r ∧ InA230223 s ∧ p + q + r + s = 2 * 3328 :=
  ⟨7, 7, 3251, 3391, by norm_num, by norm_num, by norm_num, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, by norm_num⟩
private theorem exists_3329 : ∃ p q r s : ℕ, p ≤ q ∧ q ≤ r ∧ r ≤ s ∧ InA230223 p ∧ InA230223 q ∧ InA230223 r ∧ InA230223 s ∧ p + q + r + s = 2 * 3329 :=
  ⟨7, 37, 787, 5827, by norm_num, by norm_num, by norm_num, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, by norm_num⟩
private theorem exists_3330 : ∃ p q r s : ℕ, p ≤ q ∧ q ≤ r ∧ r ≤ s ∧ InA230223 p ∧ InA230223 q ∧ InA230223 r ∧ InA230223 s ∧ p + q + r + s = 2 * 3330 :=
  ⟨7, 11, 3251, 3391, by norm_num, by norm_num, by norm_num, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, by norm_num⟩
private theorem exists_3331 : ∃ p q r s : ℕ, p ≤ q ∧ q ≤ r ∧ r ≤ s ∧ InA230223 p ∧ InA230223 q ∧ InA230223 r ∧ InA230223 s ∧ p + q + r + s = 2 * 3331 :=
  ⟨7, 7, 787, 5861, by norm_num, by norm_num, by norm_num, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, by norm_num⟩
private theorem exists_3332 : ∃ p q r s : ℕ, p ≤ q ∧ q ≤ r ∧ r ≤ s ∧ InA230223 p ∧ InA230223 q ∧ InA230223 r ∧ InA230223 s ∧ p + q + r + s = 2 * 3332 :=
  ⟨7, 229, 229, 6199, by norm_num, by norm_num, by norm_num, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, by norm_num⟩
private theorem exists_3333 : ∃ p q r s : ℕ, p ≤ q ∧ q ≤ r ∧ r ≤ s ∧ InA230223 p ∧ InA230223 q ∧ InA230223 r ∧ InA230223 s ∧ p + q + r + s = 2 * 3333 :=
  ⟨7, 11, 787, 5861, by norm_num, by norm_num, by norm_num, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, by norm_num⟩
private theorem exists_3334 : ∃ p q r s : ℕ, p ≤ q ∧ q ≤ r ∧ r ≤ s ∧ InA230223 p ∧ InA230223 q ∧ InA230223 r ∧ InA230223 s ∧ p + q + r + s = 2 * 3334 :=
  ⟨7, 19, 3251, 3391, by norm_num, by norm_num, by norm_num, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, by norm_num⟩
private theorem exists_3335 : ∃ p q r s : ℕ, p ≤ q ∧ q ≤ r ∧ r ≤ s ∧ InA230223 p ∧ InA230223 q ∧ InA230223 r ∧ InA230223 s ∧ p + q + r + s = 2 * 3335 :=
  ⟨7, 7, 1747, 4909, by norm_num, by norm_num, by norm_num, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, by norm_num⟩
private theorem exists_3336 : ∃ p q r s : ℕ, p ≤ q ∧ q ≤ r ∧ r ≤ s ∧ InA230223 p ∧ InA230223 q ∧ InA230223 r ∧ InA230223 s ∧ p + q + r + s = 2 * 3336 :=
  ⟨7, 7, 1181, 5477, by norm_num, by norm_num, by norm_num, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, by norm_num⟩
private theorem exists_3337 : ∃ p q r s : ℕ, p ≤ q ∧ q ≤ r ∧ r ≤ s ∧ InA230223 p ∧ InA230223 q ∧ InA230223 r ∧ InA230223 s ∧ p + q + r + s = 2 * 3337 :=
  ⟨7, 11, 1747, 4909, by norm_num, by norm_num, by norm_num, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, by norm_num⟩
private theorem exists_3338 : ∃ p q r s : ℕ, p ≤ q ∧ q ≤ r ∧ r ≤ s ∧ InA230223 p ∧ InA230223 q ∧ InA230223 r ∧ InA230223 s ∧ p + q + r + s = 2 * 3338 :=
  ⟨7, 11, 1181, 5477, by norm_num, by norm_num, by norm_num, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, by norm_num⟩
private theorem exists_3339 : ∃ p q r s : ℕ, p ≤ q ∧ q ≤ r ∧ r ≤ s ∧ InA230223 p ∧ InA230223 q ∧ InA230223 r ∧ InA230223 s ∧ p + q + r + s = 2 * 3339 :=
  ⟨7, 7, 1697, 4967, by norm_num, by norm_num, by norm_num, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, by norm_num⟩
private theorem exists_3340 : ∃ p q r s : ℕ, p ≤ q ∧ q ≤ r ∧ r ≤ s ∧ InA230223 p ∧ InA230223 q ∧ InA230223 r ∧ InA230223 s ∧ p + q + r + s = 2 * 3340 :=
  ⟨7, 17, 1747, 4909, by norm_num, by norm_num, by norm_num, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, by norm_num⟩
private theorem exists_3341 : ∃ p q r s : ℕ, p ≤ q ∧ q ≤ r ∧ r ≤ s ∧ InA230223 p ∧ InA230223 q ∧ InA230223 r ∧ InA230223 s ∧ p + q + r + s = 2 * 3341 :=
  ⟨7, 11, 1697, 4967, by norm_num, by norm_num, by norm_num, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, by norm_num⟩
private theorem exists_3342 : ∃ p q r s : ℕ, p ≤ q ∧ q ≤ r ∧ r ≤ s ∧ InA230223 p ∧ InA230223 q ∧ InA230223 r ∧ InA230223 s ∧ p + q + r + s = 2 * 3342 :=
  ⟨7, 19, 1181, 5477, by norm_num, by norm_num, by norm_num, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, by norm_num⟩
private theorem exists_3343 : ∃ p q r s : ℕ, p ≤ q ∧ q ≤ r ∧ r ≤ s ∧ InA230223 p ∧ InA230223 q ∧ InA230223 r ∧ InA230223 s ∧ p + q + r + s = 2 * 3343 :=
  ⟨7, 7, 1951, 4721, by norm_num, by norm_num, by norm_num, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, by norm_num⟩
private theorem exists_3344 : ∃ p q r s : ℕ, p ≤ q ∧ q ≤ r ∧ r ≤ s ∧ InA230223 p ∧ InA230223 q ∧ InA230223 r ∧ InA230223 s ∧ p + q + r + s = 2 * 3344 :=
  ⟨7, 17, 1697, 4967, by norm_num, by norm_num, by norm_num, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, by norm_num⟩
private theorem exists_3345 : ∃ p q r s : ℕ, p ≤ q ∧ q ≤ r ∧ r ≤ s ∧ InA230223 p ∧ InA230223 q ∧ InA230223 r ∧ InA230223 s ∧ p + q + r + s = 2 * 3345 :=
  ⟨7, 11, 1951, 4721, by norm_num, by norm_num, by norm_num, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, by norm_num⟩
private theorem exists_3346 : ∃ p q r s : ℕ, p ≤ q ∧ q ≤ r ∧ r ≤ s ∧ InA230223 p ∧ InA230223 q ∧ InA230223 r ∧ InA230223 s ∧ p + q + r + s = 2 * 3346 :=
  ⟨7, 7, 317, 6361, by norm_num, by norm_num, by norm_num, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, by norm_num⟩
private theorem exists_3347 : ∃ p q r s : ℕ, p ≤ q ∧ q ≤ r ∧ r ≤ s ∧ InA230223 p ∧ InA230223 q ∧ InA230223 r ∧ InA230223 s ∧ p + q + r + s = 2 * 3347 :=
  ⟨7, 7, 2749, 3931, by norm_num, by norm_num, by norm_num, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, by norm_num⟩
private theorem exists_3348 : ∃ p q r s : ℕ, p ≤ q ∧ q ≤ r ∧ r ≤ s ∧ InA230223 p ∧ InA230223 q ∧ InA230223 r ∧ InA230223 s ∧ p + q + r + s = 2 * 3348 :=
  ⟨7, 11, 317, 6361, by norm_num, by norm_num, by norm_num, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, by norm_num⟩
private theorem exists_3349 : ∃ p q r s : ℕ, p ≤ q ∧ q ≤ r ∧ r ≤ s ∧ InA230223 p ∧ InA230223 q ∧ InA230223 r ∧ InA230223 s ∧ p + q + r + s = 2 * 3349 :=
  ⟨7, 7, 1697, 4987, by norm_num, by norm_num, by norm_num, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, by norm_num⟩
private theorem exists_3350 : ∃ p q r s : ℕ, p ≤ q ∧ q ≤ r ∧ r ≤ s ∧ InA230223 p ∧ InA230223 q ∧ InA230223 r ∧ InA230223 s ∧ p + q + r + s = 2 * 3350 :=
  ⟨7, 37, 1747, 4909, by norm_num, by norm_num, by norm_num, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, by norm_num⟩
private theorem exists_3351 : ∃ p q r s : ℕ, p ≤ q ∧ q ≤ r ∧ r ≤ s ∧ InA230223 p ∧ InA230223 q ∧ InA230223 r ∧ InA230223 s ∧ p + q + r + s = 2 * 3351 :=
  ⟨7, 11, 1697, 4987, by norm_num, by norm_num, by norm_num, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, by norm_num⟩
private theorem exists_3352 : ∃ p q r s : ℕ, p ≤ q ∧ q ≤ r ∧ r ≤ s ∧ InA230223 p ∧ InA230223 q ∧ InA230223 r ∧ InA230223 s ∧ p + q + r + s = 2 * 3352 :=
  ⟨7, 17, 2749, 3931, by norm_num, by norm_num, by norm_num, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, by norm_num⟩
private theorem exists_3353 : ∃ p q r s : ℕ, p ≤ q ∧ q ≤ r ∧ r ≤ s ∧ InA230223 p ∧ InA230223 q ∧ InA230223 r ∧ InA230223 s ∧ p + q + r + s = 2 * 3353 :=
  ⟨7, 19, 2749, 3931, by norm_num, by norm_num, by norm_num, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, by norm_num⟩
private theorem exists_3354 : ∃ p q r s : ℕ, p ≤ q ∧ q ≤ r ∧ r ≤ s ∧ InA230223 p ∧ InA230223 q ∧ InA230223 r ∧ InA230223 s ∧ p + q + r + s = 2 * 3354 :=
  ⟨7, 17, 1697, 4987, by norm_num, by norm_num, by norm_num, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, by norm_num⟩
private theorem exists_3355 : ∃ p q r s : ℕ, p ≤ q ∧ q ≤ r ∧ r ≤ s ∧ InA230223 p ∧ InA230223 q ∧ InA230223 r ∧ InA230223 s ∧ p + q + r + s = 2 * 3355 :=
  ⟨7, 19, 1697, 4987, by norm_num, by norm_num, by norm_num, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, by norm_num⟩
private theorem exists_3356 : ∃ p q r s : ℕ, p ≤ q ∧ q ≤ r ∧ r ≤ s ∧ InA230223 p ∧ InA230223 q ∧ InA230223 r ∧ InA230223 s ∧ p + q + r + s = 2 * 3356 :=
  ⟨7, 7, 499, 6199, by norm_num, by norm_num, by norm_num, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, by norm_num⟩
private theorem exists_3357 : ∃ p q r s : ℕ, p ≤ q ∧ q ≤ r ∧ r ≤ s ∧ InA230223 p ∧ InA230223 q ∧ InA230223 r ∧ InA230223 s ∧ p + q + r + s = 2 * 3357 :=
  ⟨7, 7, 431, 6269, by norm_num, by norm_num, by norm_num, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, by norm_num⟩
private theorem exists_3358 : ∃ p q r s : ℕ, p ≤ q ∧ q ≤ r ∧ r ≤ s ∧ InA230223 p ∧ InA230223 q ∧ InA230223 r ∧ InA230223 s ∧ p + q + r + s = 2 * 3358 :=
  ⟨7, 11, 499, 6199, by norm_num, by norm_num, by norm_num, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, by norm_num⟩
private theorem exists_3359 : ∃ p q r s : ℕ, p ≤ q ∧ q ≤ r ∧ r ≤ s ∧ InA230223 p ∧ InA230223 q ∧ InA230223 r ∧ InA230223 s ∧ p + q + r + s = 2 * 3359 :=
  ⟨7, 11, 431, 6269, by norm_num, by norm_num, by norm_num, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, by norm_num⟩
private theorem exists_3360 : ∃ p q r s : ℕ, p ≤ q ∧ q ≤ r ∧ r ≤ s ∧ InA230223 p ∧ InA230223 q ∧ InA230223 r ∧ InA230223 s ∧ p + q + r + s = 2 * 3360 :=
  ⟨7, 7, 1307, 5399, by norm_num, by norm_num, by norm_num, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, by norm_num⟩
private theorem exists_3361 : ∃ p q r s : ℕ, p ≤ q ∧ q ≤ r ∧ r ≤ s ∧ InA230223 p ∧ InA230223 q ∧ InA230223 r ∧ InA230223 s ∧ p + q + r + s = 2 * 3361 :=
  ⟨7, 17, 499, 6199, by norm_num, by norm_num, by norm_num, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, by norm_num⟩
private theorem exists_3362 : ∃ p q r s : ℕ, p ≤ q ∧ q ≤ r ∧ r ≤ s ∧ InA230223 p ∧ InA230223 q ∧ InA230223 r ∧ InA230223 s ∧ p + q + r + s = 2 * 3362 :=
  ⟨7, 11, 1307, 5399, by norm_num, by norm_num, by norm_num, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, by norm_num⟩
private theorem exists_3363 : ∃ p q r s : ℕ, p ≤ q ∧ q ≤ r ∧ r ≤ s ∧ InA230223 p ∧ InA230223 q ∧ InA230223 r ∧ InA230223 s ∧ p + q + r + s = 2 * 3363 :=
  ⟨7, 19, 431, 6269, by norm_num, by norm_num, by norm_num, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, by norm_num⟩
private theorem exists_3364 : ∃ p q r s : ℕ, p ≤ q ∧ q ≤ r ∧ r ≤ s ∧ InA230223 p ∧ InA230223 q ∧ InA230223 r ∧ InA230223 s ∧ p + q + r + s = 2 * 3364 :=
  ⟨7, 7, 1747, 4967, by norm_num, by norm_num, by norm_num, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, by norm_num⟩
private theorem exists_3365 : ∃ p q r s : ℕ, p ≤ q ∧ q ≤ r ∧ r ≤ s ∧ InA230223 p ∧ InA230223 q ∧ InA230223 r ∧ InA230223 s ∧ p + q + r + s = 2 * 3365 :=
  ⟨7, 7, 7, 6709, by norm_num, by norm_num, by norm_num, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, by norm_num⟩
private theorem exists_3366 : ∃ p q r s : ℕ, p ≤ q ∧ q ≤ r ∧ r ≤ s ∧ InA230223 p ∧ InA230223 q ∧ InA230223 r ∧ InA230223 s ∧ p + q + r + s = 2 * 3366 :=
  ⟨7, 11, 1747, 4967, by norm_num, by norm_num, by norm_num, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, by norm_num⟩
private theorem exists_3367 : ∃ p q r s : ℕ, p ≤ q ∧ q ≤ r ∧ r ≤ s ∧ InA230223 p ∧ InA230223 q ∧ InA230223 r ∧ InA230223 s ∧ p + q + r + s = 2 * 3367 :=
  ⟨7, 7, 11, 6709, by norm_num, by norm_num, by norm_num, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, by norm_num⟩
private theorem exists_3368 : ∃ p q r s : ℕ, p ≤ q ∧ q ≤ r ∧ r ≤ s ∧ InA230223 p ∧ InA230223 q ∧ InA230223 r ∧ InA230223 s ∧ p + q + r + s = 2 * 3368 :=
  ⟨7, 31, 499, 6199, by norm_num, by norm_num, by norm_num, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, by norm_num⟩
private theorem exists_3369 : ∃ p q r s : ℕ, p ≤ q ∧ q ≤ r ∧ r ≤ s ∧ InA230223 p ∧ InA230223 q ∧ InA230223 r ∧ InA230223 s ∧ p + q + r + s = 2 * 3369 :=
  ⟨7, 11, 11, 6709, by norm_num, by norm_num, by norm_num, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, by norm_num⟩
private theorem exists_3370 : ∃ p q r s : ℕ, p ≤ q ∧ q ≤ r ∧ r ≤ s ∧ InA230223 p ∧ InA230223 q ∧ InA230223 r ∧ InA230223 s ∧ p + q + r + s = 2 * 3370 :=
  ⟨7, 7, 17, 6709, by norm_num, by norm_num, by norm_num, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, by norm_num⟩
private theorem exists_3371 : ∃ p q r s : ℕ, p ≤ q ∧ q ≤ r ∧ r ≤ s ∧ InA230223 p ∧ InA230223 q ∧ InA230223 r ∧ InA230223 s ∧ p + q + r + s = 2 * 3371 :=
  ⟨7, 7, 19, 6709, by norm_num, by norm_num, by norm_num, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, by norm_num⟩
private theorem exists_3372 : ∃ p q r s : ℕ, p ≤ q ∧ q ≤ r ∧ r ≤ s ∧ InA230223 p ∧ InA230223 q ∧ InA230223 r ∧ InA230223 s ∧ p + q + r + s = 2 * 3372 :=
  ⟨7, 11, 17, 6709, by norm_num, by norm_num, by norm_num, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, by norm_num⟩
private theorem exists_3373 : ∃ p q r s : ℕ, p ≤ q ∧ q ≤ r ∧ r ≤ s ∧ InA230223 p ∧ InA230223 q ∧ InA230223 r ∧ InA230223 s ∧ p + q + r + s = 2 * 3373 :=
  ⟨7, 11, 19, 6709, by norm_num, by norm_num, by norm_num, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, by norm_num⟩
private theorem exists_3374 : ∃ p q r s : ℕ, p ≤ q ∧ q ≤ r ∧ r ≤ s ∧ InA230223 p ∧ InA230223 q ∧ InA230223 r ∧ InA230223 s ∧ p + q + r + s = 2 * 3374 :=
  ⟨7, 7, 1747, 4987, by norm_num, by norm_num, by norm_num, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, by norm_num⟩
private theorem exists_3375 : ∃ p q r s : ℕ, p ≤ q ∧ q ≤ r ∧ r ≤ s ∧ InA230223 p ∧ InA230223 q ∧ InA230223 r ∧ InA230223 s ∧ p + q + r + s = 2 * 3375 :=
  ⟨7, 17, 17, 6709, by norm_num, by norm_num, by norm_num, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, by norm_num⟩
private theorem exists_3376 : ∃ p q r s : ℕ, p ≤ q ∧ q ≤ r ∧ r ≤ s ∧ InA230223 p ∧ InA230223 q ∧ InA230223 r ∧ InA230223 s ∧ p + q + r + s = 2 * 3376 :=
  ⟨7, 11, 1747, 4987, by norm_num, by norm_num, by norm_num, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, by norm_num⟩
private theorem exists_3377 : ∃ p q r s : ℕ, p ≤ q ∧ q ≤ r ∧ r ≤ s ∧ InA230223 p ∧ InA230223 q ∧ InA230223 r ∧ InA230223 s ∧ p + q + r + s = 2 * 3377 :=
  ⟨7, 7, 31, 6709, by norm_num, by norm_num, by norm_num, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, by norm_num⟩
private theorem exists_3378 : ∃ p q r s : ℕ, p ≤ q ∧ q ≤ r ∧ r ≤ s ∧ InA230223 p ∧ InA230223 q ∧ InA230223 r ∧ InA230223 s ∧ p + q + r + s = 2 * 3378 :=
  ⟨7, 107, 3251, 3391, by norm_num, by norm_num, by norm_num, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, by norm_num⟩
private theorem exists_3379 : ∃ p q r s : ℕ, p ≤ q ∧ q ≤ r ∧ r ≤ s ∧ InA230223 p ∧ InA230223 q ∧ InA230223 r ∧ InA230223 s ∧ p + q + r + s = 2 * 3379 :=
  ⟨7, 11, 31, 6709, by norm_num, by norm_num, by norm_num, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, by norm_num⟩
private theorem exists_3380 : ∃ p q r s : ℕ, p ≤ q ∧ q ≤ r ∧ r ≤ s ∧ InA230223 p ∧ InA230223 q ∧ InA230223 r ∧ InA230223 s ∧ p + q + r + s = 2 * 3380 :=
  ⟨7, 7, 37, 6709, by norm_num, by norm_num, by norm_num, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, by norm_num⟩
private theorem exists_3381 : ∃ p q r s : ℕ, p ≤ q ∧ q ≤ r ∧ r ≤ s ∧ InA230223 p ∧ InA230223 q ∧ InA230223 r ∧ InA230223 s ∧ p + q + r + s = 2 * 3381 :=
  ⟨7, 7, 479, 6269, by norm_num, by norm_num, by norm_num, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, by norm_num⟩
private theorem exists_3382 : ∃ p q r s : ℕ, p ≤ q ∧ q ≤ r ∧ r ≤ s ∧ InA230223 p ∧ InA230223 q ∧ InA230223 r ∧ InA230223 s ∧ p + q + r + s = 2 * 3382 :=
  ⟨7, 11, 37, 6709, by norm_num, by norm_num, by norm_num, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, by norm_num⟩
private theorem exists_3383 : ∃ p q r s : ℕ, p ≤ q ∧ q ≤ r ∧ r ≤ s ∧ InA230223 p ∧ InA230223 q ∧ InA230223 r ∧ InA230223 s ∧ p + q + r + s = 2 * 3383 :=
  ⟨7, 11, 479, 6269, by norm_num, by norm_num, by norm_num, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, by norm_num⟩
private theorem exists_3384 : ∃ p q r s : ℕ, p ≤ q ∧ q ≤ r ∧ r ≤ s ∧ InA230223 p ∧ InA230223 q ∧ InA230223 r ∧ InA230223 s ∧ p + q + r + s = 2 * 3384 :=
  ⟨7, 47, 1747, 4967, by norm_num, by norm_num, by norm_num, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, by norm_num⟩
private theorem exists_3385 : ∃ p q r s : ℕ, p ≤ q ∧ q ≤ r ∧ r ≤ s ∧ InA230223 p ∧ InA230223 q ∧ InA230223 r ∧ InA230223 s ∧ p + q + r + s = 2 * 3385 :=
  ⟨7, 7, 47, 6709, by norm_num, by norm_num, by norm_num, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, by norm_num⟩
private theorem exists_3386 : ∃ p q r s : ℕ, p ≤ q ∧ q ≤ r ∧ r ≤ s ∧ InA230223 p ∧ InA230223 q ∧ InA230223 r ∧ InA230223 s ∧ p + q + r + s = 2 * 3386 :=
  ⟨7, 17, 479, 6269, by norm_num, by norm_num, by norm_num, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, by norm_num⟩
private theorem exists_3387 : ∃ p q r s : ℕ, p ≤ q ∧ q ≤ r ∧ r ≤ s ∧ InA230223 p ∧ InA230223 q ∧ InA230223 r ∧ InA230223 s ∧ p + q + r + s = 2 * 3387 :=
  ⟨7, 11, 47, 6709, by norm_num, by norm_num, by norm_num, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, by norm_num⟩
private theorem exists_3388 : ∃ p q r s : ℕ, p ≤ q ∧ q ≤ r ∧ r ≤ s ∧ InA230223 p ∧ InA230223 q ∧ InA230223 r ∧ InA230223 s ∧ p + q + r + s = 2 * 3388 :=
  ⟨7, 367, 541, 5861, by norm_num, by norm_num, by norm_num, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, by norm_num⟩
private theorem exists_3389 : ∃ p q r s : ℕ, p ≤ q ∧ q ≤ r ∧ r ≤ s ∧ InA230223 p ∧ InA230223 q ∧ InA230223 r ∧ InA230223 s ∧ p + q + r + s = 2 * 3389 :=
  ⟨7, 31, 31, 6709, by norm_num, by norm_num, by norm_num, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, by norm_num⟩
private theorem exists_3390 : ∃ p q r s : ℕ, p ≤ q ∧ q ≤ r ∧ r ≤ s ∧ InA230223 p ∧ InA230223 q ∧ InA230223 r ∧ InA230223 s ∧ p + q + r + s = 2 * 3390 :=
  ⟨7, 17, 47, 6709, by norm_num, by norm_num, by norm_num, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, by norm_num⟩
private theorem exists_3391 : ∃ p q r s : ℕ, p ≤ q ∧ q ≤ r ∧ r ≤ s ∧ InA230223 p ∧ InA230223 q ∧ InA230223 r ∧ InA230223 s ∧ p + q + r + s = 2 * 3391 :=
  ⟨7, 7, 59, 6709, by norm_num, by norm_num, by norm_num, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, by norm_num⟩
private theorem exists_3392 : ∃ p q r s : ℕ, p ≤ q ∧ q ≤ r ∧ r ≤ s ∧ InA230223 p ∧ InA230223 q ∧ InA230223 r ∧ InA230223 s ∧ p + q + r + s = 2 * 3392 :=
  ⟨7, 7, 409, 6361, by norm_num, by norm_num, by norm_num, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, by norm_num⟩
private theorem exists_3393 : ∃ p q r s : ℕ, p ≤ q ∧ q ≤ r ∧ r ≤ s ∧ InA230223 p ∧ InA230223 q ∧ InA230223 r ∧ InA230223 s ∧ p + q + r + s = 2 * 3393 :=
  ⟨7, 11, 59, 6709, by norm_num, by norm_num, by norm_num, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, by norm_num⟩
private theorem exists_3394 : ∃ p q r s : ℕ, p ≤ q ∧ q ≤ r ∧ r ≤ s ∧ InA230223 p ∧ InA230223 q ∧ InA230223 r ∧ InA230223 s ∧ p + q + r + s = 2 * 3394 :=
  ⟨7, 11, 409, 6361, by norm_num, by norm_num, by norm_num, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, by norm_num⟩
private theorem exists_3395 : ∃ p q r s : ℕ, p ≤ q ∧ q ≤ r ∧ r ≤ s ∧ InA230223 p ∧ InA230223 q ∧ InA230223 r ∧ InA230223 s ∧ p + q + r + s = 2 * 3395 :=
  ⟨7, 37, 37, 6709, by norm_num, by norm_num, by norm_num, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, by norm_num⟩
private theorem exists_3396 : ∃ p q r s : ℕ, p ≤ q ∧ q ≤ r ∧ r ≤ s ∧ InA230223 p ∧ InA230223 q ∧ InA230223 r ∧ InA230223 s ∧ p + q + r + s = 2 * 3396 :=
  ⟨7, 17, 59, 6709, by norm_num, by norm_num, by norm_num, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, by norm_num⟩
private theorem exists_3397 : ∃ p q r s : ℕ, p ≤ q ∧ q ≤ r ∧ r ≤ s ∧ InA230223 p ∧ InA230223 q ∧ InA230223 r ∧ InA230223 s ∧ p + q + r + s = 2 * 3397 :=
  ⟨7, 7, 1381, 5399, by norm_num, by norm_num, by norm_num, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, by norm_num⟩
private theorem exists_3398 : ∃ p q r s : ℕ, p ≤ q ∧ q ≤ r ∧ r ≤ s ∧ InA230223 p ∧ InA230223 q ∧ InA230223 r ∧ InA230223 s ∧ p + q + r + s = 2 * 3398 :=
  ⟨7, 7, 3391, 3391, by norm_num, by norm_num, by norm_num, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, by norm_num⟩
private theorem exists_3399 : ∃ p q r s : ℕ, p ≤ q ∧ q ≤ r ∧ r ≤ s ∧ InA230223 p ∧ InA230223 q ∧ InA230223 r ∧ InA230223 s ∧ p + q + r + s = 2 * 3399 :=
  ⟨7, 7, 1307, 5477, by norm_num, by norm_num, by norm_num, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, by norm_num⟩
private theorem exists_3400 : ∃ p q r s : ℕ, p ≤ q ∧ q ≤ r ∧ r ≤ s ∧ InA230223 p ∧ InA230223 q ∧ InA230223 r ∧ InA230223 s ∧ p + q + r + s = 2 * 3400 :=
  ⟨7, 7, 7, 6779, by norm_num, by norm_num, by norm_num, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, by norm_num⟩
private theorem exists_3401 : ∃ p q r s : ℕ, p ≤ q ∧ q ≤ r ∧ r ≤ s ∧ InA230223 p ∧ InA230223 q ∧ InA230223 r ∧ InA230223 s ∧ p + q + r + s = 2 * 3401 :=
  ⟨7, 7, 79, 6709, by norm_num, by norm_num, by norm_num, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, by norm_num⟩
private theorem exists_3402 : ∃ p q r s : ℕ, p ≤ q ∧ q ≤ r ∧ r ≤ s ∧ InA230223 p ∧ InA230223 q ∧ InA230223 r ∧ InA230223 s ∧ p + q + r + s = 2 * 3402 :=
  ⟨7, 7, 11, 6779, by norm_num, by norm_num, by norm_num, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, by norm_num⟩
private theorem exists_3403 : ∃ p q r s : ℕ, p ≤ q ∧ q ≤ r ∧ r ≤ s ∧ InA230223 p ∧ InA230223 q ∧ InA230223 r ∧ InA230223 s ∧ p + q + r + s = 2 * 3403 :=
  ⟨7, 7, 431, 6361, by norm_num, by norm_num, by norm_num, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, by norm_num⟩
private theorem exists_3404 : ∃ p q r s : ℕ, p ≤ q ∧ q ≤ r ∧ r ≤ s ∧ InA230223 p ∧ InA230223 q ∧ InA230223 r ∧ InA230223 s ∧ p + q + r + s = 2 * 3404 :=
  ⟨7, 11, 11, 6779, by norm_num, by norm_num, by norm_num, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, by norm_num⟩
private theorem exists_3405 : ∃ p q r s : ℕ, p ≤ q ∧ q ≤ r ∧ r ≤ s ∧ InA230223 p ∧ InA230223 q ∧ InA230223 r ∧ InA230223 s ∧ p + q + r + s = 2 * 3405 :=
  ⟨7, 7, 17, 6779, by norm_num, by norm_num, by norm_num, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, by norm_num⟩
private theorem exists_3406 : ∃ p q r s : ℕ, p ≤ q ∧ q ≤ r ∧ r ≤ s ∧ InA230223 p ∧ InA230223 q ∧ InA230223 r ∧ InA230223 s ∧ p + q + r + s = 2 * 3406 :=
  ⟨7, 7, 19, 6779, by norm_num, by norm_num, by norm_num, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, by norm_num⟩
private theorem exists_3407 : ∃ p q r s : ℕ, p ≤ q ∧ q ≤ r ∧ r ≤ s ∧ InA230223 p ∧ InA230223 q ∧ InA230223 r ∧ InA230223 s ∧ p + q + r + s = 2 * 3407 :=
  ⟨7, 11, 17, 6779, by norm_num, by norm_num, by norm_num, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, by norm_num⟩
private theorem exists_3408 : ∃ p q r s : ℕ, p ≤ q ∧ q ≤ r ∧ r ≤ s ∧ InA230223 p ∧ InA230223 q ∧ InA230223 r ∧ InA230223 s ∧ p + q + r + s = 2 * 3408 :=
  ⟨7, 11, 19, 6779, by norm_num, by norm_num, by norm_num, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, by norm_num⟩
private theorem exists_3409 : ∃ p q r s : ℕ, p ≤ q ∧ q ≤ r ∧ r ≤ s ∧ InA230223 p ∧ InA230223 q ∧ InA230223 r ∧ InA230223 s ∧ p + q + r + s = 2 * 3409 :=
  ⟨7, 19, 431, 6361, by norm_num, by norm_num, by norm_num, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, by norm_num⟩
private theorem exists_3410 : ∃ p q r s : ℕ, p ≤ q ∧ q ≤ r ∧ r ≤ s ∧ InA230223 p ∧ InA230223 q ∧ InA230223 r ∧ InA230223 s ∧ p + q + r + s = 2 * 3410 :=
  ⟨7, 17, 17, 6779, by norm_num, by norm_num, by norm_num, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, by norm_num⟩
private theorem exists_3411 : ∃ p q r s : ℕ, p ≤ q ∧ q ≤ r ∧ r ≤ s ∧ InA230223 p ∧ InA230223 q ∧ InA230223 r ∧ InA230223 s ∧ p + q + r + s = 2 * 3411 :=
  ⟨7, 17, 19, 6779, by norm_num, by norm_num, by norm_num, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, by norm_num⟩
private theorem exists_3412 : ∃ p q r s : ℕ, p ≤ q ∧ q ≤ r ∧ r ≤ s ∧ InA230223 p ∧ InA230223 q ∧ InA230223 r ∧ InA230223 s ∧ p + q + r + s = 2 * 3412 :=
  ⟨7, 7, 31, 6779, by norm_num, by norm_num, by norm_num, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, by norm_num⟩
private theorem exists_3413 : ∃ p q r s : ℕ, p ≤ q ∧ q ≤ r ∧ r ≤ s ∧ InA230223 p ∧ InA230223 q ∧ InA230223 r ∧ InA230223 s ∧ p + q + r + s = 2 * 3413 :=
  ⟨7, 31, 79, 6709, by norm_num, by norm_num, by norm_num, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, by norm_num⟩
private theorem exists_3414 : ∃ p q r s : ℕ, p ≤ q ∧ q ≤ r ∧ r ≤ s ∧ InA230223 p ∧ InA230223 q ∧ InA230223 r ∧ InA230223 s ∧ p + q + r + s = 2 * 3414 :=
  ⟨7, 11, 31, 6779, by norm_num, by norm_num, by norm_num, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, by norm_num⟩
private theorem exists_3415 : ∃ p q r s : ℕ, p ≤ q ∧ q ≤ r ∧ r ≤ s ∧ InA230223 p ∧ InA230223 q ∧ InA230223 r ∧ InA230223 s ∧ p + q + r + s = 2 * 3415 :=
  ⟨7, 7, 37, 6779, by norm_num, by norm_num, by norm_num, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, by norm_num⟩
private theorem exists_3416 : ∃ p q r s : ℕ, p ≤ q ∧ q ≤ r ∧ r ≤ s ∧ InA230223 p ∧ InA230223 q ∧ InA230223 r ∧ InA230223 s ∧ p + q + r + s = 2 * 3416 :=
  ⟨7, 37, 79, 6709, by norm_num, by norm_num, by norm_num, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, by norm_num⟩
private theorem exists_3417 : ∃ p q r s : ℕ, p ≤ q ∧ q ≤ r ∧ r ≤ s ∧ InA230223 p ∧ InA230223 q ∧ InA230223 r ∧ InA230223 s ∧ p + q + r + s = 2 * 3417 :=
  ⟨7, 11, 37, 6779, by norm_num, by norm_num, by norm_num, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, by norm_num⟩
private theorem exists_3418 : ∃ p q r s : ℕ, p ≤ q ∧ q ≤ r ∧ r ≤ s ∧ InA230223 p ∧ InA230223 q ∧ InA230223 r ∧ InA230223 s ∧ p + q + r + s = 2 * 3418 :=
  ⟨7, 19, 31, 6779, by norm_num, by norm_num, by norm_num, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, by norm_num⟩
private theorem exists_3419 : ∃ p q r s : ℕ, p ≤ q ∧ q ≤ r ∧ r ≤ s ∧ InA230223 p ∧ InA230223 q ∧ InA230223 r ∧ InA230223 s ∧ p + q + r + s = 2 * 3419 :=
  ⟨7, 47, 1307, 5477, by norm_num, by norm_num, by norm_num, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, by norm_num⟩
private theorem exists_3420 : ∃ p q r s : ℕ, p ≤ q ∧ q ≤ r ∧ r ≤ s ∧ InA230223 p ∧ InA230223 q ∧ InA230223 r ∧ InA230223 s ∧ p + q + r + s = 2 * 3420 :=
  ⟨7, 7, 47, 6779, by norm_num, by norm_num, by norm_num, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, by norm_num⟩
private theorem exists_3421 : ∃ p q r s : ℕ, p ≤ q ∧ q ≤ r ∧ r ≤ s ∧ InA230223 p ∧ InA230223 q ∧ InA230223 r ∧ InA230223 s ∧ p + q + r + s = 2 * 3421 :=
  ⟨7, 7, 1181, 5647, by norm_num, by norm_num, by norm_num, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, by norm_num⟩
private theorem exists_3422 : ∃ p q r s : ℕ, p ≤ q ∧ q ≤ r ∧ r ≤ s ∧ InA230223 p ∧ InA230223 q ∧ InA230223 r ∧ InA230223 s ∧ p + q + r + s = 2 * 3422 :=
  ⟨7, 11, 47, 6779, by norm_num, by norm_num, by norm_num, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, by norm_num⟩
private theorem exists_3423 : ∃ p q r s : ℕ, p ≤ q ∧ q ≤ r ∧ r ≤ s ∧ InA230223 p ∧ InA230223 q ∧ InA230223 r ∧ InA230223 s ∧ p + q + r + s = 2 * 3423 :=
  ⟨7, 7, 3251, 3581, by norm_num, by norm_num, by norm_num, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, by norm_num⟩
private theorem exists_3424 : ∃ p q r s : ℕ, p ≤ q ∧ q ≤ r ∧ r ≤ s ∧ InA230223 p ∧ InA230223 q ∧ InA230223 r ∧ InA230223 s ∧ p + q + r + s = 2 * 3424 :=
  ⟨7, 31, 31, 6779, by norm_num, by norm_num, by norm_num, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, by norm_num⟩
private theorem exists_3425 : ∃ p q r s : ℕ, p ≤ q ∧ q ≤ r ∧ r ≤ s ∧ InA230223 p ∧ InA230223 q ∧ InA230223 r ∧ InA230223 s ∧ p + q + r + s = 2 * 3425 :=
  ⟨7, 11, 3251, 3581, by norm_num, by norm_num, by norm_num, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, by norm_num⟩
private theorem exists_3426 : ∃ p q r s : ℕ, p ≤ q ∧ q ≤ r ∧ r ≤ s ∧ InA230223 p ∧ InA230223 q ∧ InA230223 r ∧ InA230223 s ∧ p + q + r + s = 2 * 3426 :=
  ⟨7, 7, 59, 6779, by norm_num, by norm_num, by norm_num, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, by norm_num⟩
private theorem exists_3427 : ∃ p q r s : ℕ, p ≤ q ∧ q ≤ r ∧ r ≤ s ∧ InA230223 p ∧ InA230223 q ∧ InA230223 r ∧ InA230223 s ∧ p + q + r + s = 2 * 3427 :=
  ⟨7, 7, 131, 6709, by norm_num, by norm_num, by norm_num, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, by norm_num⟩
private theorem exists_3428 : ∃ p q r s : ℕ, p ≤ q ∧ q ≤ r ∧ r ≤ s ∧ InA230223 p ∧ InA230223 q ∧ InA230223 r ∧ InA230223 s ∧ p + q + r + s = 2 * 3428 :=
  ⟨7, 11, 59, 6779, by norm_num, by norm_num, by norm_num, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, by norm_num⟩
private theorem exists_3429 : ∃ p q r s : ℕ, p ≤ q ∧ q ≤ r ∧ r ≤ s ∧ InA230223 p ∧ InA230223 q ∧ InA230223 r ∧ InA230223 s ∧ p + q + r + s = 2 * 3429 :=
  ⟨7, 11, 131, 6709, by norm_num, by norm_num, by norm_num, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, by norm_num⟩
private theorem exists_3430 : ∃ p q r s : ℕ, p ≤ q ∧ q ≤ r ∧ r ≤ s ∧ InA230223 p ∧ InA230223 q ∧ InA230223 r ∧ InA230223 s ∧ p + q + r + s = 2 * 3430 :=
  ⟨7, 37, 37, 6779, by norm_num, by norm_num, by norm_num, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, by norm_num⟩
private theorem exists_3431 : ∃ p q r s : ℕ, p ≤ q ∧ q ≤ r ∧ r ≤ s ∧ InA230223 p ∧ InA230223 q ∧ InA230223 r ∧ InA230223 s ∧ p + q + r + s = 2 * 3431 :=
  ⟨7, 7, 2917, 3931, by norm_num, by norm_num, by norm_num, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, by norm_num⟩
private theorem exists_3432 : ∃ p q r s : ℕ, p ≤ q ∧ q ≤ r ∧ r ≤ s ∧ InA230223 p ∧ InA230223 q ∧ InA230223 r ∧ InA230223 s ∧ p + q + r + s = 2 * 3432 :=
  ⟨7, 17, 131, 6709, by norm_num, by norm_num, by norm_num, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, by norm_num⟩
private theorem exists_3433 : ∃ p q r s : ℕ, p ≤ q ∧ q ≤ r ∧ r ≤ s ∧ InA230223 p ∧ InA230223 q ∧ InA230223 r ∧ InA230223 s ∧ p + q + r + s = 2 * 3433 :=
  ⟨7, 11, 2917, 3931, by norm_num, by norm_num, by norm_num, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, by norm_num⟩
private theorem exists_3434 : ∃ p q r s : ℕ, p ≤ q ∧ q ≤ r ∧ r ≤ s ∧ InA230223 p ∧ InA230223 q ∧ InA230223 r ∧ InA230223 s ∧ p + q + r + s = 2 * 3434 :=
  ⟨7, 79, 3391, 3391, by norm_num, by norm_num, by norm_num, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, by norm_num⟩
private theorem exists_3435 : ∃ p q r s : ℕ, p ≤ q ∧ q ≤ r ∧ r ≤ s ∧ InA230223 p ∧ InA230223 q ∧ InA230223 r ∧ InA230223 s ∧ p + q + r + s = 2 * 3435 :=
  ⟨7, 31, 3251, 3581, by norm_num, by norm_num, by norm_num, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, by norm_num⟩
private theorem exists_3436 : ∃ p q r s : ℕ, p ≤ q ∧ q ≤ r ∧ r ≤ s ∧ InA230223 p ∧ InA230223 q ∧ InA230223 r ∧ InA230223 s ∧ p + q + r + s = 2 * 3436 :=
  ⟨7, 7, 79, 6779, by norm_num, by norm_num, by norm_num, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, by norm_num⟩
private theorem exists_3437 : ∃ p q r s : ℕ, p ≤ q ∧ q ≤ r ∧ r ≤ s ∧ InA230223 p ∧ InA230223 q ∧ InA230223 r ∧ InA230223 s ∧ p + q + r + s = 2 * 3437 :=
  ⟨7, 7, 151, 6709, by norm_num, by norm_num, by norm_num, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, by norm_num⟩
private theorem exists_3438 : ∃ p q r s : ℕ, p ≤ q ∧ q ≤ r ∧ r ≤ s ∧ InA230223 p ∧ InA230223 q ∧ InA230223 r ∧ InA230223 s ∧ p + q + r + s = 2 * 3438 :=
  ⟨7, 11, 79, 6779, by norm_num, by norm_num, by norm_num, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, by norm_num⟩
private theorem exists_3439 : ∃ p q r s : ℕ, p ≤ q ∧ q ≤ r ∧ r ≤ s ∧ InA230223 p ∧ InA230223 q ∧ InA230223 r ∧ InA230223 s ∧ p + q + r + s = 2 * 3439 :=
  ⟨7, 11, 151, 6709, by norm_num, by norm_num, by norm_num, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, by norm_num⟩
private theorem exists_3440 : ∃ p q r s : ℕ, p ≤ q ∧ q ≤ r ∧ r ≤ s ∧ InA230223 p ∧ InA230223 q ∧ InA230223 r ∧ InA230223 s ∧ p + q + r + s = 2 * 3440 :=
  ⟨7, 7, 157, 6709, by norm_num, by norm_num, by norm_num, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, by norm_num⟩
private theorem exists_3441 : ∃ p q r s : ℕ, p ≤ q ∧ q ≤ r ∧ r ≤ s ∧ InA230223 p ∧ InA230223 q ∧ InA230223 r ∧ InA230223 s ∧ p + q + r + s = 2 * 3441 :=
  ⟨7, 17, 79, 6779, by norm_num, by norm_num, by norm_num, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, by norm_num⟩
private theorem exists_3442 : ∃ p q r s : ℕ, p ≤ q ∧ q ≤ r ∧ r ≤ s ∧ InA230223 p ∧ InA230223 q ∧ InA230223 r ∧ InA230223 s ∧ p + q + r + s = 2 * 3442 :=
  ⟨7, 11, 157, 6709, by norm_num, by norm_num, by norm_num, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, by norm_num⟩
private theorem exists_3443 : ∃ p q r s : ℕ, p ≤ q ∧ q ≤ r ∧ r ≤ s ∧ InA230223 p ∧ InA230223 q ∧ InA230223 r ∧ InA230223 s ∧ p + q + r + s = 2 * 3443 :=
  ⟨7, 19, 151, 6709, by norm_num, by norm_num, by norm_num, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, by norm_num⟩
private theorem exists_3444 : ∃ p q r s : ℕ, p ≤ q ∧ q ≤ r ∧ r ≤ s ∧ InA230223 p ∧ InA230223 q ∧ InA230223 r ∧ InA230223 s ∧ p + q + r + s = 2 * 3444 :=
  ⟨7, 479, 541, 5861, by norm_num, by norm_num, by norm_num, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, by norm_num⟩
private theorem exists_3445 : ∃ p q r s : ℕ, p ≤ q ∧ q ≤ r ∧ r ≤ s ∧ InA230223 p ∧ InA230223 q ∧ InA230223 r ∧ InA230223 s ∧ p + q + r + s = 2 * 3445 :=
  ⟨7, 17, 157, 6709, by norm_num, by norm_num, by norm_num, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, by norm_num⟩
private theorem exists_3446 : ∃ p q r s : ℕ, p ≤ q ∧ q ≤ r ∧ r ≤ s ∧ InA230223 p ∧ InA230223 q ∧ InA230223 r ∧ InA230223 s ∧ p + q + r + s = 2 * 3446 :=
  ⟨7, 19, 157, 6709, by norm_num, by norm_num, by norm_num, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, by norm_num⟩
private theorem exists_3447 : ∃ p q r s : ℕ, p ≤ q ∧ q ≤ r ∧ r ≤ s ∧ InA230223 p ∧ InA230223 q ∧ InA230223 r ∧ InA230223 s ∧ p + q + r + s = 2 * 3447 :=
  ⟨7, 47, 131, 6709, by norm_num, by norm_num, by norm_num, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, by norm_num⟩
private theorem exists_3448 : ∃ p q r s : ℕ, p ≤ q ∧ q ≤ r ∧ r ≤ s ∧ InA230223 p ∧ InA230223 q ∧ InA230223 r ∧ InA230223 s ∧ p + q + r + s = 2 * 3448 :=
  ⟨7, 7, 521, 6361, by norm_num, by norm_num, by norm_num, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, by norm_num⟩
private theorem exists_3449 : ∃ p q r s : ℕ, p ≤ q ∧ q ≤ r ∧ r ≤ s ∧ InA230223 p ∧ InA230223 q ∧ InA230223 r ∧ InA230223 s ∧ p + q + r + s = 2 * 3449 :=
  ⟨7, 31, 151, 6709, by norm_num, by norm_num, by norm_num, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, by norm_num⟩
private theorem exists_3450 : ∃ p q r s : ℕ, p ≤ q ∧ q ≤ r ∧ r ≤ s ∧ InA230223 p ∧ InA230223 q ∧ InA230223 r ∧ InA230223 s ∧ p + q + r + s = 2 * 3450 :=
  ⟨7, 7, 107, 6779, by norm_num, by norm_num, by norm_num, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, by norm_num⟩

private theorem block_3301_3325 (n : ℕ) (hlo : 3301 ≤ n) (hhi : n ≤ 3325) :
    ∃ p q r s : ℕ, p ≤ q ∧ q ≤ r ∧ r ≤ s ∧ InA230223 p ∧ InA230223 q ∧ InA230223 r ∧ InA230223 s ∧ p + q + r + s = 2 * n := by
  interval_cases n
  · exact exists_3301
  · exact exists_3302
  · exact exists_3303
  · exact exists_3304
  · exact exists_3305
  · exact exists_3306
  · exact exists_3307
  · exact exists_3308
  · exact exists_3309
  · exact exists_3310
  · exact exists_3311
  · exact exists_3312
  · exact exists_3313
  · exact exists_3314
  · exact exists_3315
  · exact exists_3316
  · exact exists_3317
  · exact exists_3318
  · exact exists_3319
  · exact exists_3320
  · exact exists_3321
  · exact exists_3322
  · exact exists_3323
  · exact exists_3324
  · exact exists_3325
private theorem block_3326_3350 (n : ℕ) (hlo : 3326 ≤ n) (hhi : n ≤ 3350) :
    ∃ p q r s : ℕ, p ≤ q ∧ q ≤ r ∧ r ≤ s ∧ InA230223 p ∧ InA230223 q ∧ InA230223 r ∧ InA230223 s ∧ p + q + r + s = 2 * n := by
  interval_cases n
  · exact exists_3326
  · exact exists_3327
  · exact exists_3328
  · exact exists_3329
  · exact exists_3330
  · exact exists_3331
  · exact exists_3332
  · exact exists_3333
  · exact exists_3334
  · exact exists_3335
  · exact exists_3336
  · exact exists_3337
  · exact exists_3338
  · exact exists_3339
  · exact exists_3340
  · exact exists_3341
  · exact exists_3342
  · exact exists_3343
  · exact exists_3344
  · exact exists_3345
  · exact exists_3346
  · exact exists_3347
  · exact exists_3348
  · exact exists_3349
  · exact exists_3350
private theorem block_3351_3375 (n : ℕ) (hlo : 3351 ≤ n) (hhi : n ≤ 3375) :
    ∃ p q r s : ℕ, p ≤ q ∧ q ≤ r ∧ r ≤ s ∧ InA230223 p ∧ InA230223 q ∧ InA230223 r ∧ InA230223 s ∧ p + q + r + s = 2 * n := by
  interval_cases n
  · exact exists_3351
  · exact exists_3352
  · exact exists_3353
  · exact exists_3354
  · exact exists_3355
  · exact exists_3356
  · exact exists_3357
  · exact exists_3358
  · exact exists_3359
  · exact exists_3360
  · exact exists_3361
  · exact exists_3362
  · exact exists_3363
  · exact exists_3364
  · exact exists_3365
  · exact exists_3366
  · exact exists_3367
  · exact exists_3368
  · exact exists_3369
  · exact exists_3370
  · exact exists_3371
  · exact exists_3372
  · exact exists_3373
  · exact exists_3374
  · exact exists_3375
private theorem block_3376_3400 (n : ℕ) (hlo : 3376 ≤ n) (hhi : n ≤ 3400) :
    ∃ p q r s : ℕ, p ≤ q ∧ q ≤ r ∧ r ≤ s ∧ InA230223 p ∧ InA230223 q ∧ InA230223 r ∧ InA230223 s ∧ p + q + r + s = 2 * n := by
  interval_cases n
  · exact exists_3376
  · exact exists_3377
  · exact exists_3378
  · exact exists_3379
  · exact exists_3380
  · exact exists_3381
  · exact exists_3382
  · exact exists_3383
  · exact exists_3384
  · exact exists_3385
  · exact exists_3386
  · exact exists_3387
  · exact exists_3388
  · exact exists_3389
  · exact exists_3390
  · exact exists_3391
  · exact exists_3392
  · exact exists_3393
  · exact exists_3394
  · exact exists_3395
  · exact exists_3396
  · exact exists_3397
  · exact exists_3398
  · exact exists_3399
  · exact exists_3400
private theorem block_3401_3425 (n : ℕ) (hlo : 3401 ≤ n) (hhi : n ≤ 3425) :
    ∃ p q r s : ℕ, p ≤ q ∧ q ≤ r ∧ r ≤ s ∧ InA230223 p ∧ InA230223 q ∧ InA230223 r ∧ InA230223 s ∧ p + q + r + s = 2 * n := by
  interval_cases n
  · exact exists_3401
  · exact exists_3402
  · exact exists_3403
  · exact exists_3404
  · exact exists_3405
  · exact exists_3406
  · exact exists_3407
  · exact exists_3408
  · exact exists_3409
  · exact exists_3410
  · exact exists_3411
  · exact exists_3412
  · exact exists_3413
  · exact exists_3414
  · exact exists_3415
  · exact exists_3416
  · exact exists_3417
  · exact exists_3418
  · exact exists_3419
  · exact exists_3420
  · exact exists_3421
  · exact exists_3422
  · exact exists_3423
  · exact exists_3424
  · exact exists_3425
private theorem block_3426_3450 (n : ℕ) (hlo : 3426 ≤ n) (hhi : n ≤ 3450) :
    ∃ p q r s : ℕ, p ≤ q ∧ q ≤ r ∧ r ≤ s ∧ InA230223 p ∧ InA230223 q ∧ InA230223 r ∧ InA230223 s ∧ p + q + r + s = 2 * n := by
  interval_cases n
  · exact exists_3426
  · exact exists_3427
  · exact exists_3428
  · exact exists_3429
  · exact exists_3430
  · exact exists_3431
  · exact exists_3432
  · exact exists_3433
  · exact exists_3434
  · exact exists_3435
  · exact exists_3436
  · exact exists_3437
  · exact exists_3438
  · exact exists_3439
  · exact exists_3440
  · exact exists_3441
  · exact exists_3442
  · exact exists_3443
  · exact exists_3444
  · exact exists_3445
  · exact exists_3446
  · exact exists_3447
  · exact exists_3448
  · exact exists_3449
  · exact exists_3450

private theorem of_range (n : ℕ) (hlo : 3301 ≤ n) (hN : n ≤ 3450) :
    ∃ p q r s : ℕ, p ≤ q ∧ q ≤ r ∧ r ≤ s ∧ InA230223 p ∧ InA230223 q ∧ InA230223 r ∧ InA230223 s ∧ p + q + r + s = 2 * n := by
  rcases Nat.lt_or_ge n 3326 with h3326 | h3326
  · exact block_3301_3325 n hlo (Nat.lt_succ_iff.mp h3326)
  rcases Nat.lt_or_ge n 3351 with h3351 | h3351
  · exact block_3326_3350 n h3326 (Nat.lt_succ_iff.mp h3351)
  rcases Nat.lt_or_ge n 3376 with h3376 | h3376
  · exact block_3351_3375 n h3351 (Nat.lt_succ_iff.mp h3376)
  rcases Nat.lt_or_ge n 3401 with h3401 | h3401
  · exact block_3376_3400 n h3376 (Nat.lt_succ_iff.mp h3401)
  rcases Nat.lt_or_ge n 3426 with h3426 | h3426
  · exact block_3401_3425 n h3401 (Nat.lt_succ_iff.mp h3426)
  exact block_3426_3450 n h3426 hN

def H1 : Prop := ∀ n : ℕ, 3300 < n → n ≤ 3450 → ∃ p q r s : ℕ, p ≤ q ∧ q ≤ r ∧ r ≤ s ∧ InA230223 p ∧ InA230223 q ∧ InA230223 r ∧ InA230223 s ∧ p + q + r + s = 2 * n

def H2 : Prop := ∀ n : ℕ, 3450 < n → ∃ p q r s : ℕ, p ≤ q ∧ q ≤ r ∧ r ≤ s ∧ InA230223 p ∧ InA230223 q ∧ InA230223 r ∧ InA230223 s ∧ p + q + r + s = 2 * n

theorem H1_holds : H1 := by
  intro n hlo hhi
  have hl : 3301 ≤ n := by omega
  exact of_range n hl hhi

theorem main : H1 → H2 → OMA.R_oeis_a230224_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 n hlo
  by_cases hle : n ≤ 3450
  · exact h1 n hlo hle
  · exact h2 n (by omega)

end OMA.R_oeis_a230224_R1_H2_R1_H2_R1_H2_R1

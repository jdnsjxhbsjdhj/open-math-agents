import OMAReductions.R_oeis_a230224_R1_H2_R1_H2_R1_H2_R1_H2_R1
import Mathlib

/-! Threshold split for H2 of oeis-a230224.R1.H2.R1.H2.R1.H2.R1.H2.R1 at n = 3750 (cases in [3601, 3750]). -/

namespace OMA.R_oeis_a230224_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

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

private theorem exists_3601 : ∃ p q r s : ℕ, p ≤ q ∧ q ≤ r ∧ r ≤ s ∧ InA230223 p ∧ InA230223 q ∧ InA230223 r ∧ InA230223 s ∧ p + q + r + s = 2 * 3601 :=
  ⟨7, 7, 79, 7109, by norm_num, by norm_num, by norm_num, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, by norm_num⟩
private theorem exists_3602 : ∃ p q r s : ℕ, p ≤ q ∧ q ≤ r ∧ r ≤ s ∧ InA230223 p ∧ InA230223 q ∧ InA230223 r ∧ InA230223 s ∧ p + q + r + s = 2 * 3602 :=
  ⟨7, 7, 2551, 4639, by norm_num, by norm_num, by norm_num, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, by norm_num⟩
private theorem exists_3603 : ∃ p q r s : ℕ, p ≤ q ∧ q ≤ r ∧ r ≤ s ∧ InA230223 p ∧ InA230223 q ∧ InA230223 r ∧ InA230223 s ∧ p + q + r + s = 2 * 3603 :=
  ⟨7, 11, 79, 7109, by norm_num, by norm_num, by norm_num, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, by norm_num⟩
private theorem exists_3604 : ∃ p q r s : ℕ, p ≤ q ∧ q ≤ r ∧ r ≤ s ∧ InA230223 p ∧ InA230223 q ∧ InA230223 r ∧ InA230223 s ∧ p + q + r + s = 2 * 3604 :=
  ⟨7, 11, 2551, 4639, by norm_num, by norm_num, by norm_num, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, by norm_num⟩
private theorem exists_3605 : ∃ p q r s : ℕ, p ≤ q ∧ q ≤ r ∧ r ≤ s ∧ InA230223 p ∧ InA230223 q ∧ InA230223 r ∧ InA230223 s ∧ p + q + r + s = 2 * 3605 :=
  ⟨7, 7, 2749, 4447, by norm_num, by norm_num, by norm_num, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, by norm_num⟩
private theorem exists_3606 : ∃ p q r s : ℕ, p ≤ q ∧ q ≤ r ∧ r ≤ s ∧ InA230223 p ∧ InA230223 q ∧ InA230223 r ∧ InA230223 s ∧ p + q + r + s = 2 * 3606 :=
  ⟨7, 17, 79, 7109, by norm_num, by norm_num, by norm_num, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, by norm_num⟩
private theorem exists_3607 : ∃ p q r s : ℕ, p ≤ q ∧ q ≤ r ∧ r ≤ s ∧ InA230223 p ∧ InA230223 q ∧ InA230223 r ∧ InA230223 s ∧ p + q + r + s = 2 * 3607 :=
  ⟨7, 11, 2749, 4447, by norm_num, by norm_num, by norm_num, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, by norm_num⟩
private theorem exists_3608 : ∃ p q r s : ℕ, p ≤ q ∧ q ≤ r ∧ r ≤ s ∧ InA230223 p ∧ InA230223 q ∧ InA230223 r ∧ InA230223 s ∧ p + q + r + s = 2 * 3608 :=
  ⟨7, 19, 2551, 4639, by norm_num, by norm_num, by norm_num, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, by norm_num⟩
private theorem exists_3609 : ∃ p q r s : ℕ, p ≤ q ∧ q ≤ r ∧ r ≤ s ∧ InA230223 p ∧ InA230223 q ∧ InA230223 r ∧ InA230223 s ∧ p + q + r + s = 2 * 3609 :=
  ⟨7, 37, 1697, 5477, by norm_num, by norm_num, by norm_num, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, by norm_num⟩
private theorem exists_3610 : ∃ p q r s : ℕ, p ≤ q ∧ q ≤ r ∧ r ≤ s ∧ InA230223 p ∧ InA230223 q ∧ InA230223 r ∧ InA230223 s ∧ p + q + r + s = 2 * 3610 :=
  ⟨7, 17, 2749, 4447, by norm_num, by norm_num, by norm_num, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, by norm_num⟩
private theorem exists_3611 : ∃ p q r s : ℕ, p ≤ q ∧ q ≤ r ∧ r ≤ s ∧ InA230223 p ∧ InA230223 q ∧ InA230223 r ∧ InA230223 s ∧ p + q + r + s = 2 * 3611 :=
  ⟨7, 7, 499, 6709, by norm_num, by norm_num, by norm_num, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, by norm_num⟩
private theorem exists_3612 : ∃ p q r s : ℕ, p ≤ q ∧ q ≤ r ∧ r ≤ s ∧ InA230223 p ∧ InA230223 q ∧ InA230223 r ∧ InA230223 s ∧ p + q + r + s = 2 * 3612 :=
  ⟨7, 7, 431, 6779, by norm_num, by norm_num, by norm_num, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, by norm_num⟩
private theorem exists_3613 : ∃ p q r s : ℕ, p ≤ q ∧ q ≤ r ∧ r ≤ s ∧ InA230223 p ∧ InA230223 q ∧ InA230223 r ∧ InA230223 s ∧ p + q + r + s = 2 * 3613 :=
  ⟨7, 11, 499, 6709, by norm_num, by norm_num, by norm_num, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, by norm_num⟩
private theorem exists_3614 : ∃ p q r s : ℕ, p ≤ q ∧ q ≤ r ∧ r ≤ s ∧ InA230223 p ∧ InA230223 q ∧ InA230223 r ∧ InA230223 s ∧ p + q + r + s = 2 * 3614 :=
  ⟨7, 7, 2767, 4447, by norm_num, by norm_num, by norm_num, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, by norm_num⟩
private theorem exists_3615 : ∃ p q r s : ℕ, p ≤ q ∧ q ≤ r ∧ r ≤ s ∧ InA230223 p ∧ InA230223 q ∧ InA230223 r ∧ InA230223 s ∧ p + q + r + s = 2 * 3615 :=
  ⟨7, 7, 107, 7109, by norm_num, by norm_num, by norm_num, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, by norm_num⟩
private theorem exists_3616 : ∃ p q r s : ℕ, p ≤ q ∧ q ≤ r ∧ r ≤ s ∧ InA230223 p ∧ InA230223 q ∧ InA230223 r ∧ InA230223 s ∧ p + q + r + s = 2 * 3616 :=
  ⟨7, 11, 2767, 4447, by norm_num, by norm_num, by norm_num, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, by norm_num⟩
private theorem exists_3617 : ∃ p q r s : ℕ, p ≤ q ∧ q ≤ r ∧ r ≤ s ∧ InA230223 p ∧ InA230223 q ∧ InA230223 r ∧ InA230223 s ∧ p + q + r + s = 2 * 3617 :=
  ⟨7, 11, 107, 7109, by norm_num, by norm_num, by norm_num, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, by norm_num⟩
private theorem exists_3618 : ∃ p q r s : ℕ, p ≤ q ∧ q ≤ r ∧ r ≤ s ∧ InA230223 p ∧ InA230223 q ∧ InA230223 r ∧ InA230223 s ∧ p + q + r + s = 2 * 3618 :=
  ⟨7, 19, 431, 6779, by norm_num, by norm_num, by norm_num, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, by norm_num⟩
private theorem exists_3619 : ∃ p q r s : ℕ, p ≤ q ∧ q ≤ r ∧ r ≤ s ∧ InA230223 p ∧ InA230223 q ∧ InA230223 r ∧ InA230223 s ∧ p + q + r + s = 2 * 3619 :=
  ⟨7, 7, 1747, 5477, by norm_num, by norm_num, by norm_num, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, by norm_num⟩
private theorem exists_3620 : ∃ p q r s : ℕ, p ≤ q ∧ q ≤ r ∧ r ≤ s ∧ InA230223 p ∧ InA230223 q ∧ InA230223 r ∧ InA230223 s ∧ p + q + r + s = 2 * 3620 :=
  ⟨7, 17, 107, 7109, by norm_num, by norm_num, by norm_num, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, by norm_num⟩
private theorem exists_3621 : ∃ p q r s : ℕ, p ≤ q ∧ q ≤ r ∧ r ≤ s ∧ InA230223 p ∧ InA230223 q ∧ InA230223 r ∧ InA230223 s ∧ p + q + r + s = 2 * 3621 :=
  ⟨7, 11, 1747, 5477, by norm_num, by norm_num, by norm_num, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, by norm_num⟩
private theorem exists_3622 : ∃ p q r s : ℕ, p ≤ q ∧ q ≤ r ∧ r ≤ s ∧ InA230223 p ∧ InA230223 q ∧ InA230223 r ∧ InA230223 s ∧ p + q + r + s = 2 * 3622 :=
  ⟨7, 7, 521, 6709, by norm_num, by norm_num, by norm_num, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, by norm_num⟩
private theorem exists_3623 : ∃ p q r s : ℕ, p ≤ q ∧ q ≤ r ∧ r ≤ s ∧ InA230223 p ∧ InA230223 q ∧ InA230223 r ∧ InA230223 s ∧ p + q + r + s = 2 * 3623 :=
  ⟨7, 31, 499, 6709, by norm_num, by norm_num, by norm_num, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, by norm_num⟩
private theorem exists_3624 : ∃ p q r s : ℕ, p ≤ q ∧ q ≤ r ∧ r ≤ s ∧ InA230223 p ∧ InA230223 q ∧ InA230223 r ∧ InA230223 s ∧ p + q + r + s = 2 * 3624 :=
  ⟨7, 11, 521, 6709, by norm_num, by norm_num, by norm_num, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, by norm_num⟩
private theorem exists_3625 : ∃ p q r s : ℕ, p ≤ q ∧ q ≤ r ∧ r ≤ s ∧ InA230223 p ∧ InA230223 q ∧ InA230223 r ∧ InA230223 s ∧ p + q + r + s = 2 * 3625 :=
  ⟨7, 19, 1747, 5477, by norm_num, by norm_num, by norm_num, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, by norm_num⟩
private theorem exists_3626 : ∃ p q r s : ℕ, p ≤ q ∧ q ≤ r ∧ r ≤ s ∧ InA230223 p ∧ InA230223 q ∧ InA230223 r ∧ InA230223 s ∧ p + q + r + s = 2 * 3626 :=
  ⟨7, 31, 2767, 4447, by norm_num, by norm_num, by norm_num, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, by norm_num⟩
private theorem exists_3627 : ∃ p q r s : ℕ, p ≤ q ∧ q ≤ r ∧ r ≤ s ∧ InA230223 p ∧ InA230223 q ∧ InA230223 r ∧ InA230223 s ∧ p + q + r + s = 2 * 3627 :=
  ⟨7, 7, 131, 7109, by norm_num, by norm_num, by norm_num, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, by norm_num⟩
private theorem exists_3628 : ∃ p q r s : ℕ, p ≤ q ∧ q ≤ r ∧ r ≤ s ∧ InA230223 p ∧ InA230223 q ∧ InA230223 r ∧ InA230223 s ∧ p + q + r + s = 2 * 3628 :=
  ⟨7, 7, 1381, 5861, by norm_num, by norm_num, by norm_num, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, by norm_num⟩
private theorem exists_3629 : ∃ p q r s : ℕ, p ≤ q ∧ q ≤ r ∧ r ≤ s ∧ InA230223 p ∧ InA230223 q ∧ InA230223 r ∧ InA230223 s ∧ p + q + r + s = 2 * 3629 :=
  ⟨7, 11, 131, 7109, by norm_num, by norm_num, by norm_num, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, by norm_num⟩
private theorem exists_3630 : ∃ p q r s : ℕ, p ≤ q ∧ q ≤ r ∧ r ≤ s ∧ InA230223 p ∧ InA230223 q ∧ InA230223 r ∧ InA230223 s ∧ p + q + r + s = 2 * 3630 :=
  ⟨7, 11, 1381, 5861, by norm_num, by norm_num, by norm_num, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, by norm_num⟩
private theorem exists_3631 : ∃ p q r s : ℕ, p ≤ q ∧ q ≤ r ∧ r ≤ s ∧ InA230223 p ∧ InA230223 q ∧ InA230223 r ∧ InA230223 s ∧ p + q + r + s = 2 * 3631 :=
  ⟨7, 7, 1601, 5647, by norm_num, by norm_num, by norm_num, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, by norm_num⟩
private theorem exists_3632 : ∃ p q r s : ℕ, p ≤ q ∧ q ≤ r ∧ r ≤ s ∧ InA230223 p ∧ InA230223 q ∧ InA230223 r ∧ InA230223 s ∧ p + q + r + s = 2 * 3632 :=
  ⟨7, 7, 541, 6709, by norm_num, by norm_num, by norm_num, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, by norm_num⟩
private theorem exists_3633 : ∃ p q r s : ℕ, p ≤ q ∧ q ≤ r ∧ r ≤ s ∧ InA230223 p ∧ InA230223 q ∧ InA230223 r ∧ InA230223 s ∧ p + q + r + s = 2 * 3633 :=
  ⟨7, 11, 1601, 5647, by norm_num, by norm_num, by norm_num, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, by norm_num⟩
private theorem exists_3634 : ∃ p q r s : ℕ, p ≤ q ∧ q ≤ r ∧ r ≤ s ∧ InA230223 p ∧ InA230223 q ∧ InA230223 r ∧ InA230223 s ∧ p + q + r + s = 2 * 3634 :=
  ⟨7, 11, 541, 6709, by norm_num, by norm_num, by norm_num, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, by norm_num⟩
private theorem exists_3635 : ∃ p q r s : ℕ, p ≤ q ∧ q ≤ r ∧ r ≤ s ∧ InA230223 p ∧ InA230223 q ∧ InA230223 r ∧ InA230223 s ∧ p + q + r + s = 2 * 3635 :=
  ⟨7, 47, 107, 7109, by norm_num, by norm_num, by norm_num, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, by norm_num⟩
private theorem exists_3636 : ∃ p q r s : ℕ, p ≤ q ∧ q ≤ r ∧ r ≤ s ∧ InA230223 p ∧ InA230223 q ∧ InA230223 r ∧ InA230223 s ∧ p + q + r + s = 2 * 3636 :=
  ⟨7, 7, 479, 6779, by norm_num, by norm_num, by norm_num, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, by norm_num⟩
private theorem exists_3637 : ∃ p q r s : ℕ, p ≤ q ∧ q ≤ r ∧ r ≤ s ∧ InA230223 p ∧ InA230223 q ∧ InA230223 r ∧ InA230223 s ∧ p + q + r + s = 2 * 3637 :=
  ⟨7, 7, 151, 7109, by norm_num, by norm_num, by norm_num, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, by norm_num⟩
private theorem exists_3638 : ∃ p q r s : ℕ, p ≤ q ∧ q ≤ r ∧ r ≤ s ∧ InA230223 p ∧ InA230223 q ∧ InA230223 r ∧ InA230223 s ∧ p + q + r + s = 2 * 3638 :=
  ⟨7, 11, 479, 6779, by norm_num, by norm_num, by norm_num, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, by norm_num⟩
private theorem exists_3639 : ∃ p q r s : ℕ, p ≤ q ∧ q ≤ r ∧ r ≤ s ∧ InA230223 p ∧ InA230223 q ∧ InA230223 r ∧ InA230223 s ∧ p + q + r + s = 2 * 3639 :=
  ⟨7, 11, 151, 7109, by norm_num, by norm_num, by norm_num, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, by norm_num⟩
private theorem exists_3640 : ∃ p q r s : ℕ, p ≤ q ∧ q ≤ r ∧ r ≤ s ∧ InA230223 p ∧ InA230223 q ∧ InA230223 r ∧ InA230223 s ∧ p + q + r + s = 2 * 3640 :=
  ⟨7, 7, 157, 7109, by norm_num, by norm_num, by norm_num, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, by norm_num⟩
private theorem exists_3641 : ∃ p q r s : ℕ, p ≤ q ∧ q ≤ r ∧ r ≤ s ∧ InA230223 p ∧ InA230223 q ∧ InA230223 r ∧ InA230223 s ∧ p + q + r + s = 2 * 3641 :=
  ⟨7, 17, 479, 6779, by norm_num, by norm_num, by norm_num, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, by norm_num⟩
private theorem exists_3642 : ∃ p q r s : ℕ, p ≤ q ∧ q ≤ r ∧ r ≤ s ∧ InA230223 p ∧ InA230223 q ∧ InA230223 r ∧ InA230223 s ∧ p + q + r + s = 2 * 3642 :=
  ⟨7, 11, 157, 7109, by norm_num, by norm_num, by norm_num, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, by norm_num⟩
private theorem exists_3643 : ∃ p q r s : ℕ, p ≤ q ∧ q ≤ r ∧ r ≤ s ∧ InA230223 p ∧ InA230223 q ∧ InA230223 r ∧ InA230223 s ∧ p + q + r + s = 2 * 3643 :=
  ⟨7, 7, 2551, 4721, by norm_num, by norm_num, by norm_num, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, by norm_num⟩
private theorem exists_3644 : ∃ p q r s : ℕ, p ≤ q ∧ q ≤ r ∧ r ≤ s ∧ InA230223 p ∧ InA230223 q ∧ InA230223 r ∧ InA230223 s ∧ p + q + r + s = 2 * 3644 :=
  ⟨7, 31, 541, 6709, by norm_num, by norm_num, by norm_num, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, by norm_num⟩
private theorem exists_3645 : ∃ p q r s : ℕ, p ≤ q ∧ q ≤ r ∧ r ≤ s ∧ InA230223 p ∧ InA230223 q ∧ InA230223 r ∧ InA230223 s ∧ p + q + r + s = 2 * 3645 :=
  ⟨7, 11, 2551, 4721, by norm_num, by norm_num, by norm_num, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, by norm_num⟩
private theorem exists_3646 : ∃ p q r s : ℕ, p ≤ q ∧ q ≤ r ∧ r ≤ s ∧ InA230223 p ∧ InA230223 q ∧ InA230223 r ∧ InA230223 s ∧ p + q + r + s = 2 * 3646 :=
  ⟨7, 7, 499, 6779, by norm_num, by norm_num, by norm_num, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, by norm_num⟩
private theorem exists_3647 : ∃ p q r s : ℕ, p ≤ q ∧ q ≤ r ∧ r ≤ s ∧ InA230223 p ∧ InA230223 q ∧ InA230223 r ∧ InA230223 s ∧ p + q + r + s = 2 * 3647 :=
  ⟨7, 37, 541, 6709, by norm_num, by norm_num, by norm_num, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, by norm_num⟩
private theorem exists_3648 : ∃ p q r s : ℕ, p ≤ q ∧ q ≤ r ∧ r ≤ s ∧ InA230223 p ∧ InA230223 q ∧ InA230223 r ∧ InA230223 s ∧ p + q + r + s = 2 * 3648 :=
  ⟨7, 11, 499, 6779, by norm_num, by norm_num, by norm_num, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, by norm_num⟩
private theorem exists_3649 : ∃ p q r s : ℕ, p ≤ q ∧ q ≤ r ∧ r ≤ s ∧ InA230223 p ∧ InA230223 q ∧ InA230223 r ∧ InA230223 s ∧ p + q + r + s = 2 * 3649 :=
  ⟨7, 19, 2551, 4721, by norm_num, by norm_num, by norm_num, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, by norm_num⟩
private theorem exists_3650 : ∃ p q r s : ℕ, p ≤ q ∧ q ≤ r ∧ r ≤ s ∧ InA230223 p ∧ InA230223 q ∧ InA230223 r ∧ InA230223 s ∧ p + q + r + s = 2 * 3650 :=
  ⟨7, 79, 2767, 4447, by norm_num, by norm_num, by norm_num, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, by norm_num⟩
private theorem exists_3651 : ∃ p q r s : ℕ, p ≤ q ∧ q ≤ r ∧ r ≤ s ∧ InA230223 p ∧ InA230223 q ∧ InA230223 r ∧ InA230223 s ∧ p + q + r + s = 2 * 3651 :=
  ⟨7, 17, 499, 6779, by norm_num, by norm_num, by norm_num, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, by norm_num⟩
private theorem exists_3652 : ∃ p q r s : ℕ, p ≤ q ∧ q ≤ r ∧ r ≤ s ∧ InA230223 p ∧ InA230223 q ∧ InA230223 r ∧ InA230223 s ∧ p + q + r + s = 2 * 3652 :=
  ⟨7, 19, 499, 6779, by norm_num, by norm_num, by norm_num, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, by norm_num⟩
private theorem exists_3653 : ∃ p q r s : ℕ, p ≤ q ∧ q ≤ r ∧ r ≤ s ∧ InA230223 p ∧ InA230223 q ∧ InA230223 r ∧ InA230223 s ∧ p + q + r + s = 2 * 3653 :=
  ⟨7, 59, 131, 7109, by norm_num, by norm_num, by norm_num, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, by norm_num⟩
private theorem exists_3654 : ∃ p q r s : ℕ, p ≤ q ∧ q ≤ r ∧ r ≤ s ∧ InA230223 p ∧ InA230223 q ∧ InA230223 r ∧ InA230223 s ∧ p + q + r + s = 2 * 3654 :=
  ⟨7, 59, 1381, 5861, by norm_num, by norm_num, by norm_num, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, by norm_num⟩
private theorem exists_3655 : ∃ p q r s : ℕ, p ≤ q ∧ q ≤ r ∧ r ≤ s ∧ InA230223 p ∧ InA230223 q ∧ InA230223 r ∧ InA230223 s ∧ p + q + r + s = 2 * 3655 :=
  ⟨7, 31, 2551, 4721, by norm_num, by norm_num, by norm_num, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, by norm_num⟩
private theorem exists_3656 : ∃ p q r s : ℕ, p ≤ q ∧ q ≤ r ∧ r ≤ s ∧ InA230223 p ∧ InA230223 q ∧ InA230223 r ∧ InA230223 s ∧ p + q + r + s = 2 * 3656 :=
  ⟨7, 47, 479, 6779, by norm_num, by norm_num, by norm_num, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, by norm_num⟩
private theorem exists_3657 : ∃ p q r s : ℕ, p ≤ q ∧ q ≤ r ∧ r ≤ s ∧ InA230223 p ∧ InA230223 q ∧ InA230223 r ∧ InA230223 s ∧ p + q + r + s = 2 * 3657 :=
  ⟨7, 7, 521, 6779, by norm_num, by norm_num, by norm_num, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, by norm_num⟩
private theorem exists_3658 : ∃ p q r s : ℕ, p ≤ q ∧ q ≤ r ∧ r ≤ s ∧ InA230223 p ∧ InA230223 q ∧ InA230223 r ∧ InA230223 s ∧ p + q + r + s = 2 * 3658 :=
  ⟨7, 31, 499, 6779, by norm_num, by norm_num, by norm_num, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, by norm_num⟩
private theorem exists_3659 : ∃ p q r s : ℕ, p ≤ q ∧ q ≤ r ∧ r ≤ s ∧ InA230223 p ∧ InA230223 q ∧ InA230223 r ∧ InA230223 s ∧ p + q + r + s = 2 * 3659 :=
  ⟨7, 11, 521, 6779, by norm_num, by norm_num, by norm_num, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, by norm_num⟩
private theorem exists_3660 : ∃ p q r s : ℕ, p ≤ q ∧ q ≤ r ∧ r ≤ s ∧ InA230223 p ∧ InA230223 q ∧ InA230223 r ∧ InA230223 s ∧ p + q + r + s = 2 * 3660 :=
  ⟨7, 47, 157, 7109, by norm_num, by norm_num, by norm_num, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, by norm_num⟩
private theorem exists_3661 : ∃ p q r s : ℕ, p ≤ q ∧ q ≤ r ∧ r ≤ s ∧ InA230223 p ∧ InA230223 q ∧ InA230223 r ∧ InA230223 s ∧ p + q + r + s = 2 * 3661 :=
  ⟨7, 37, 499, 6779, by norm_num, by norm_num, by norm_num, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, by norm_num⟩
private theorem exists_3662 : ∃ p q r s : ℕ, p ≤ q ∧ q ≤ r ∧ r ≤ s ∧ InA230223 p ∧ InA230223 q ∧ InA230223 r ∧ InA230223 s ∧ p + q + r + s = 2 * 3662 :=
  ⟨7, 17, 521, 6779, by norm_num, by norm_num, by norm_num, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, by norm_num⟩
private theorem exists_3663 : ∃ p q r s : ℕ, p ≤ q ∧ q ≤ r ∧ r ≤ s ∧ InA230223 p ∧ InA230223 q ∧ InA230223 r ∧ InA230223 s ∧ p + q + r + s = 2 * 3663 :=
  ⟨7, 19, 521, 6779, by norm_num, by norm_num, by norm_num, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, by norm_num⟩
private theorem exists_3664 : ∃ p q r s : ℕ, p ≤ q ∧ q ≤ r ∧ r ≤ s ∧ InA230223 p ∧ InA230223 q ∧ InA230223 r ∧ InA230223 s ∧ p + q + r + s = 2 * 3664 :=
  ⟨7, 7, 1487, 5827, by norm_num, by norm_num, by norm_num, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, by norm_num⟩
private theorem exists_3665 : ∃ p q r s : ℕ, p ≤ q ∧ q ≤ r ∧ r ≤ s ∧ InA230223 p ∧ InA230223 q ∧ InA230223 r ∧ InA230223 s ∧ p + q + r + s = 2 * 3665 :=
  ⟨7, 7, 2749, 4567, by norm_num, by norm_num, by norm_num, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, by norm_num⟩
private theorem exists_3666 : ∃ p q r s : ℕ, p ≤ q ∧ q ≤ r ∧ r ≤ s ∧ InA230223 p ∧ InA230223 q ∧ InA230223 r ∧ InA230223 s ∧ p + q + r + s = 2 * 3666 :=
  ⟨7, 11, 1487, 5827, by norm_num, by norm_num, by norm_num, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, by norm_num⟩
private theorem exists_3667 : ∃ p q r s : ℕ, p ≤ q ∧ q ≤ r ∧ r ≤ s ∧ InA230223 p ∧ InA230223 q ∧ InA230223 r ∧ InA230223 s ∧ p + q + r + s = 2 * 3667 :=
  ⟨7, 7, 541, 6779, by norm_num, by norm_num, by norm_num, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, by norm_num⟩
private theorem exists_3668 : ∃ p q r s : ℕ, p ≤ q ∧ q ≤ r ∧ r ≤ s ∧ InA230223 p ∧ InA230223 q ∧ InA230223 r ∧ InA230223 s ∧ p + q + r + s = 2 * 3668 :=
  ⟨7, 7, 3391, 3931, by norm_num, by norm_num, by norm_num, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, by norm_num⟩
private theorem exists_3669 : ∃ p q r s : ℕ, p ≤ q ∧ q ≤ r ∧ r ≤ s ∧ InA230223 p ∧ InA230223 q ∧ InA230223 r ∧ InA230223 s ∧ p + q + r + s = 2 * 3669 :=
  ⟨7, 11, 541, 6779, by norm_num, by norm_num, by norm_num, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, by norm_num⟩
private theorem exists_3670 : ∃ p q r s : ℕ, p ≤ q ∧ q ≤ r ∧ r ≤ s ∧ InA230223 p ∧ InA230223 q ∧ InA230223 r ∧ InA230223 s ∧ p + q + r + s = 2 * 3670 :=
  ⟨7, 11, 3391, 3931, by norm_num, by norm_num, by norm_num, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, by norm_num⟩
private theorem exists_3671 : ∃ p q r s : ℕ, p ≤ q ∧ q ≤ r ∧ r ≤ s ∧ InA230223 p ∧ InA230223 q ∧ InA230223 r ∧ InA230223 s ∧ p + q + r + s = 2 * 3671 :=
  ⟨7, 19, 2749, 4567, by norm_num, by norm_num, by norm_num, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, by norm_num⟩
private theorem exists_3672 : ∃ p q r s : ℕ, p ≤ q ∧ q ≤ r ∧ r ≤ s ∧ InA230223 p ∧ InA230223 q ∧ InA230223 r ∧ InA230223 s ∧ p + q + r + s = 2 * 3672 :=
  ⟨7, 17, 541, 6779, by norm_num, by norm_num, by norm_num, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, by norm_num⟩
private theorem exists_3673 : ∃ p q r s : ℕ, p ≤ q ∧ q ≤ r ∧ r ≤ s ∧ InA230223 p ∧ InA230223 q ∧ InA230223 r ∧ InA230223 s ∧ p + q + r + s = 2 * 3673 :=
  ⟨7, 17, 3391, 3931, by norm_num, by norm_num, by norm_num, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, by norm_num⟩
private theorem exists_3674 : ∃ p q r s : ℕ, p ≤ q ∧ q ≤ r ∧ r ≤ s ∧ InA230223 p ∧ InA230223 q ∧ InA230223 r ∧ InA230223 s ∧ p + q + r + s = 2 * 3674 :=
  ⟨7, 7, 2767, 4567, by norm_num, by norm_num, by norm_num, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, by norm_num⟩
private theorem exists_3675 : ∃ p q r s : ℕ, p ≤ q ∧ q ≤ r ∧ r ≤ s ∧ InA230223 p ∧ InA230223 q ∧ InA230223 r ∧ InA230223 s ∧ p + q + r + s = 2 * 3675 :=
  ⟨7, 317, 317, 6709, by norm_num, by norm_num, by norm_num, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, by norm_num⟩
private theorem exists_3676 : ∃ p q r s : ℕ, p ≤ q ∧ q ≤ r ∧ r ≤ s ∧ InA230223 p ∧ InA230223 q ∧ InA230223 r ∧ InA230223 s ∧ p + q + r + s = 2 * 3676 :=
  ⟨7, 7, 229, 7109, by norm_num, by norm_num, by norm_num, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, by norm_num⟩
private theorem exists_3677 : ∃ p q r s : ℕ, p ≤ q ∧ q ≤ r ∧ r ≤ s ∧ InA230223 p ∧ InA230223 q ∧ InA230223 r ∧ InA230223 s ∧ p + q + r + s = 2 * 3677 :=
  ⟨7, 31, 2749, 4567, by norm_num, by norm_num, by norm_num, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, by norm_num⟩
private theorem exists_3678 : ∃ p q r s : ℕ, p ≤ q ∧ q ≤ r ∧ r ≤ s ∧ InA230223 p ∧ InA230223 q ∧ InA230223 r ∧ InA230223 s ∧ p + q + r + s = 2 * 3678 :=
  ⟨7, 11, 229, 7109, by norm_num, by norm_num, by norm_num, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, by norm_num⟩
private theorem exists_3679 : ∃ p q r s : ℕ, p ≤ q ∧ q ≤ r ∧ r ≤ s ∧ InA230223 p ∧ InA230223 q ∧ InA230223 r ∧ InA230223 s ∧ p + q + r + s = 2 * 3679 :=
  ⟨7, 7, 1697, 5647, by norm_num, by norm_num, by norm_num, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, by norm_num⟩
private theorem exists_3680 : ∃ p q r s : ℕ, p ≤ q ∧ q ≤ r ∧ r ≤ s ∧ InA230223 p ∧ InA230223 q ∧ InA230223 r ∧ InA230223 s ∧ p + q + r + s = 2 * 3680 :=
  ⟨7, 19, 2767, 4567, by norm_num, by norm_num, by norm_num, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, by norm_num⟩
private theorem exists_3681 : ∃ p q r s : ℕ, p ≤ q ∧ q ≤ r ∧ r ≤ s ∧ InA230223 p ∧ InA230223 q ∧ InA230223 r ∧ InA230223 s ∧ p + q + r + s = 2 * 3681 :=
  ⟨7, 7, 1487, 5861, by norm_num, by norm_num, by norm_num, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, by norm_num⟩
private theorem exists_3682 : ∃ p q r s : ℕ, p ≤ q ∧ q ≤ r ∧ r ≤ s ∧ InA230223 p ∧ InA230223 q ∧ InA230223 r ∧ InA230223 s ∧ p + q + r + s = 2 * 3682 :=
  ⟨7, 7, 1951, 5399, by norm_num, by norm_num, by norm_num, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, by norm_num⟩
private theorem exists_3683 : ∃ p q r s : ℕ, p ≤ q ∧ q ≤ r ∧ r ≤ s ∧ InA230223 p ∧ InA230223 q ∧ InA230223 r ∧ InA230223 s ∧ p + q + r + s = 2 * 3683 :=
  ⟨7, 11, 1487, 5861, by norm_num, by norm_num, by norm_num, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, by norm_num⟩
private theorem exists_3684 : ∃ p q r s : ℕ, p ≤ q ∧ q ≤ r ∧ r ≤ s ∧ InA230223 p ∧ InA230223 q ∧ InA230223 r ∧ InA230223 s ∧ p + q + r + s = 2 * 3684 :=
  ⟨7, 11, 1951, 5399, by norm_num, by norm_num, by norm_num, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, by norm_num⟩
private theorem exists_3685 : ∃ p q r s : ℕ, p ≤ q ∧ q ≤ r ∧ r ≤ s ∧ InA230223 p ∧ InA230223 q ∧ InA230223 r ∧ InA230223 s ∧ p + q + r + s = 2 * 3685 :=
  ⟨7, 19, 1697, 5647, by norm_num, by norm_num, by norm_num, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, by norm_num⟩
private theorem exists_3686 : ∃ p q r s : ℕ, p ≤ q ∧ q ≤ r ∧ r ≤ s ∧ InA230223 p ∧ InA230223 q ∧ InA230223 r ∧ InA230223 s ∧ p + q + r + s = 2 * 3686 :=
  ⟨7, 17, 1487, 5861, by norm_num, by norm_num, by norm_num, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, by norm_num⟩
private theorem exists_3687 : ∃ p q r s : ℕ, p ≤ q ∧ q ≤ r ∧ r ≤ s ∧ InA230223 p ∧ InA230223 q ∧ InA230223 r ∧ InA230223 s ∧ p + q + r + s = 2 * 3687 :=
  ⟨7, 17, 1951, 5399, by norm_num, by norm_num, by norm_num, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, by norm_num⟩
private theorem exists_3688 : ∃ p q r s : ℕ, p ≤ q ∧ q ≤ r ∧ r ≤ s ∧ InA230223 p ∧ InA230223 q ∧ InA230223 r ∧ InA230223 s ∧ p + q + r + s = 2 * 3688 :=
  ⟨7, 19, 1951, 5399, by norm_num, by norm_num, by norm_num, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, by norm_num⟩
private theorem exists_3689 : ∃ p q r s : ℕ, p ≤ q ∧ q ≤ r ∧ r ≤ s ∧ InA230223 p ∧ InA230223 q ∧ InA230223 r ∧ InA230223 s ∧ p + q + r + s = 2 * 3689 :=
  ⟨7, 7, 2917, 4447, by norm_num, by norm_num, by norm_num, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, by norm_num⟩
private theorem exists_3690 : ∃ p q r s : ℕ, p ≤ q ∧ q ≤ r ∧ r ≤ s ∧ InA230223 p ∧ InA230223 q ∧ InA230223 r ∧ InA230223 s ∧ p + q + r + s = 2 * 3690 :=
  ⟨7, 59, 1487, 5827, by norm_num, by norm_num, by norm_num, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, by norm_num⟩
private theorem exists_3691 : ∃ p q r s : ℕ, p ≤ q ∧ q ≤ r ∧ r ≤ s ∧ InA230223 p ∧ InA230223 q ∧ InA230223 r ∧ InA230223 s ∧ p + q + r + s = 2 * 3691 :=
  ⟨7, 11, 2917, 4447, by norm_num, by norm_num, by norm_num, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, by norm_num⟩
private theorem exists_3692 : ∃ p q r s : ℕ, p ≤ q ∧ q ≤ r ∧ r ≤ s ∧ InA230223 p ∧ InA230223 q ∧ InA230223 r ∧ InA230223 s ∧ p + q + r + s = 2 * 3692 :=
  ⟨7, 229, 787, 6361, by norm_num, by norm_num, by norm_num, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, by norm_num⟩
private theorem exists_3693 : ∃ p q r s : ℕ, p ≤ q ∧ q ≤ r ∧ r ≤ s ∧ InA230223 p ∧ InA230223 q ∧ InA230223 r ∧ InA230223 s ∧ p + q + r + s = 2 * 3693 :=
  ⟨7, 31, 1487, 5861, by norm_num, by norm_num, by norm_num, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, by norm_num⟩
private theorem exists_3694 : ∃ p q r s : ℕ, p ≤ q ∧ q ≤ r ∧ r ≤ s ∧ InA230223 p ∧ InA230223 q ∧ InA230223 r ∧ InA230223 s ∧ p + q + r + s = 2 * 3694 :=
  ⟨7, 17, 2917, 4447, by norm_num, by norm_num, by norm_num, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, by norm_num⟩
private theorem exists_3695 : ∃ p q r s : ℕ, p ≤ q ∧ q ≤ r ∧ r ≤ s ∧ InA230223 p ∧ InA230223 q ∧ InA230223 r ∧ InA230223 s ∧ p + q + r + s = 2 * 3695 :=
  ⟨7, 19, 2917, 4447, by norm_num, by norm_num, by norm_num, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, by norm_num⟩
private theorem exists_3696 : ∃ p q r s : ℕ, p ≤ q ∧ q ≤ r ∧ r ≤ s ∧ InA230223 p ∧ InA230223 q ∧ InA230223 r ∧ InA230223 s ∧ p + q + r + s = 2 * 3696 :=
  ⟨7, 37, 1487, 5861, by norm_num, by norm_num, by norm_num, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, by norm_num⟩
private theorem exists_3697 : ∃ p q r s : ℕ, p ≤ q ∧ q ≤ r ∧ r ≤ s ∧ InA230223 p ∧ InA230223 q ∧ InA230223 r ∧ InA230223 s ∧ p + q + r + s = 2 * 3697 :=
  ⟨7, 7, 1181, 6199, by norm_num, by norm_num, by norm_num, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, by norm_num⟩
private theorem exists_3698 : ∃ p q r s : ℕ, p ≤ q ∧ q ≤ r ∧ r ≤ s ∧ InA230223 p ∧ InA230223 q ∧ InA230223 r ∧ InA230223 s ∧ p + q + r + s = 2 * 3698 :=
  ⟨7, 131, 479, 6779, by norm_num, by norm_num, by norm_num, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, by norm_num⟩
private theorem exists_3699 : ∃ p q r s : ℕ, p ≤ q ∧ q ≤ r ∧ r ≤ s ∧ InA230223 p ∧ InA230223 q ∧ InA230223 r ∧ InA230223 s ∧ p + q + r + s = 2 * 3699 :=
  ⟨7, 11, 1181, 6199, by norm_num, by norm_num, by norm_num, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, by norm_num⟩
private theorem exists_3700 : ∃ p q r s : ℕ, p ≤ q ∧ q ≤ r ∧ r ≤ s ∧ InA230223 p ∧ InA230223 q ∧ InA230223 r ∧ InA230223 s ∧ p + q + r + s = 2 * 3700 :=
  ⟨7, 59, 2767, 4567, by norm_num, by norm_num, by norm_num, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, by norm_num⟩
private theorem exists_3701 : ∃ p q r s : ℕ, p ≤ q ∧ q ≤ r ∧ r ≤ s ∧ InA230223 p ∧ InA230223 q ∧ InA230223 r ∧ InA230223 s ∧ p + q + r + s = 2 * 3701 :=
  ⟨7, 7, 2749, 4639, by norm_num, by norm_num, by norm_num, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, by norm_num⟩
private theorem exists_3702 : ∃ p q r s : ℕ, p ≤ q ∧ q ≤ r ∧ r ≤ s ∧ InA230223 p ∧ InA230223 q ∧ InA230223 r ∧ InA230223 s ∧ p + q + r + s = 2 * 3702 :=
  ⟨7, 17, 1181, 6199, by norm_num, by norm_num, by norm_num, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, by norm_num⟩
private theorem exists_3703 : ∃ p q r s : ℕ, p ≤ q ∧ q ≤ r ∧ r ≤ s ∧ InA230223 p ∧ InA230223 q ∧ InA230223 r ∧ InA230223 s ∧ p + q + r + s = 2 * 3703 :=
  ⟨7, 7, 1031, 6361, by norm_num, by norm_num, by norm_num, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, by norm_num⟩
private theorem exists_3704 : ∃ p q r s : ℕ, p ≤ q ∧ q ≤ r ∧ r ≤ s ∧ InA230223 p ∧ InA230223 q ∧ InA230223 r ∧ InA230223 s ∧ p + q + r + s = 2 * 3704 :=
  ⟨7, 7, 1747, 5647, by norm_num, by norm_num, by norm_num, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, by norm_num⟩
private theorem exists_3705 : ∃ p q r s : ℕ, p ≤ q ∧ q ≤ r ∧ r ≤ s ∧ InA230223 p ∧ InA230223 q ∧ InA230223 r ∧ InA230223 s ∧ p + q + r + s = 2 * 3705 :=
  ⟨7, 11, 1031, 6361, by norm_num, by norm_num, by norm_num, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, by norm_num⟩
private theorem exists_3706 : ∃ p q r s : ℕ, p ≤ q ∧ q ≤ r ∧ r ≤ s ∧ InA230223 p ∧ InA230223 q ∧ InA230223 r ∧ InA230223 s ∧ p + q + r + s = 2 * 3706 :=
  ⟨7, 11, 1747, 5647, by norm_num, by norm_num, by norm_num, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, by norm_num⟩
private theorem exists_3707 : ∃ p q r s : ℕ, p ≤ q ∧ q ≤ r ∧ r ≤ s ∧ InA230223 p ∧ InA230223 q ∧ InA230223 r ∧ InA230223 s ∧ p + q + r + s = 2 * 3707 :=
  ⟨7, 19, 2749, 4639, by norm_num, by norm_num, by norm_num, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, by norm_num⟩
private theorem exists_3708 : ∃ p q r s : ℕ, p ≤ q ∧ q ≤ r ∧ r ≤ s ∧ InA230223 p ∧ InA230223 q ∧ InA230223 r ∧ InA230223 s ∧ p + q + r + s = 2 * 3708 :=
  ⟨7, 17, 1031, 6361, by norm_num, by norm_num, by norm_num, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, by norm_num⟩
private theorem exists_3709 : ∃ p q r s : ℕ, p ≤ q ∧ q ≤ r ∧ r ≤ s ∧ InA230223 p ∧ InA230223 q ∧ InA230223 r ∧ InA230223 s ∧ p + q + r + s = 2 * 3709 :=
  ⟨7, 17, 1747, 5647, by norm_num, by norm_num, by norm_num, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, by norm_num⟩
private theorem exists_3710 : ∃ p q r s : ℕ, p ≤ q ∧ q ≤ r ∧ r ≤ s ∧ InA230223 p ∧ InA230223 q ∧ InA230223 r ∧ InA230223 s ∧ p + q + r + s = 2 * 3710 :=
  ⟨7, 7, 2767, 4639, by norm_num, by norm_num, by norm_num, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, by norm_num⟩
private theorem exists_3711 : ∃ p q r s : ℕ, p ≤ q ∧ q ≤ r ∧ r ≤ s ∧ InA230223 p ∧ InA230223 q ∧ InA230223 r ∧ InA230223 s ∧ p + q + r + s = 2 * 3711 :=
  ⟨7, 157, 479, 6779, by norm_num, by norm_num, by norm_num, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, by norm_num⟩
private theorem exists_3712 : ∃ p q r s : ℕ, p ≤ q ∧ q ≤ r ∧ r ≤ s ∧ InA230223 p ∧ InA230223 q ∧ InA230223 r ∧ InA230223 s ∧ p + q + r + s = 2 * 3712 :=
  ⟨7, 11, 2767, 4639, by norm_num, by norm_num, by norm_num, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, by norm_num⟩
private theorem exists_3713 : ∃ p q r s : ℕ, p ≤ q ∧ q ≤ r ∧ r ≤ s ∧ InA230223 p ∧ InA230223 q ∧ InA230223 r ∧ InA230223 s ∧ p + q + r + s = 2 * 3713 :=
  ⟨7, 31, 2749, 4639, by norm_num, by norm_num, by norm_num, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, by norm_num⟩
private theorem exists_3714 : ∃ p q r s : ℕ, p ≤ q ∧ q ≤ r ∧ r ≤ s ∧ InA230223 p ∧ InA230223 q ∧ InA230223 r ∧ InA230223 s ∧ p + q + r + s = 2 * 3714 :=
  ⟨7, 107, 1487, 5827, by norm_num, by norm_num, by norm_num, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, by norm_num⟩
private theorem exists_3715 : ∃ p q r s : ℕ, p ≤ q ∧ q ≤ r ∧ r ≤ s ∧ InA230223 p ∧ InA230223 q ∧ InA230223 r ∧ InA230223 s ∧ p + q + r + s = 2 * 3715 :=
  ⟨7, 17, 2767, 4639, by norm_num, by norm_num, by norm_num, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, by norm_num⟩
private theorem exists_3716 : ∃ p q r s : ℕ, p ≤ q ∧ q ≤ r ∧ r ≤ s ∧ InA230223 p ∧ InA230223 q ∧ InA230223 r ∧ InA230223 s ∧ p + q + r + s = 2 * 3716 :=
  ⟨7, 19, 2767, 4639, by norm_num, by norm_num, by norm_num, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, by norm_num⟩
private theorem exists_3717 : ∃ p q r s : ℕ, p ≤ q ∧ q ≤ r ∧ r ≤ s ∧ InA230223 p ∧ InA230223 q ∧ InA230223 r ∧ InA230223 s ∧ p + q + r + s = 2 * 3717 :=
  ⟨7, 47, 1181, 6199, by norm_num, by norm_num, by norm_num, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, by norm_num⟩
private theorem exists_3718 : ∃ p q r s : ℕ, p ≤ q ∧ q ≤ r ∧ r ≤ s ∧ InA230223 p ∧ InA230223 q ∧ InA230223 r ∧ InA230223 s ∧ p + q + r + s = 2 * 3718 :=
  ⟨7, 37, 1031, 6361, by norm_num, by norm_num, by norm_num, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, by norm_num⟩
private theorem exists_3719 : ∃ p q r s : ℕ, p ≤ q ∧ q ≤ r ∧ r ≤ s ∧ InA230223 p ∧ InA230223 q ∧ InA230223 r ∧ InA230223 s ∧ p + q + r + s = 2 * 3719 :=
  ⟨7, 37, 1747, 5647, by norm_num, by norm_num, by norm_num, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, by norm_num⟩
private theorem exists_3720 : ∃ p q r s : ℕ, p ≤ q ∧ q ≤ r ∧ r ≤ s ∧ InA230223 p ∧ InA230223 q ∧ InA230223 r ∧ InA230223 s ∧ p + q + r + s = 2 * 3720 :=
  ⟨7, 7, 317, 7109, by norm_num, by norm_num, by norm_num, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, by norm_num⟩
private theorem exists_3721 : ∃ p q r s : ℕ, p ≤ q ∧ q ≤ r ∧ r ≤ s ∧ InA230223 p ∧ InA230223 q ∧ InA230223 r ∧ InA230223 s ∧ p + q + r + s = 2 * 3721 :=
  ⟨7, 7, 1601, 5827, by norm_num, by norm_num, by norm_num, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, by norm_num⟩
private theorem exists_3722 : ∃ p q r s : ℕ, p ≤ q ∧ q ≤ r ∧ r ≤ s ∧ InA230223 p ∧ InA230223 q ∧ InA230223 r ∧ InA230223 s ∧ p + q + r + s = 2 * 3722 :=
  ⟨7, 11, 317, 7109, by norm_num, by norm_num, by norm_num, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, by norm_num⟩
private theorem exists_3723 : ∃ p q r s : ℕ, p ≤ q ∧ q ≤ r ∧ r ≤ s ∧ InA230223 p ∧ InA230223 q ∧ InA230223 r ∧ InA230223 s ∧ p + q + r + s = 2 * 3723 :=
  ⟨7, 11, 1601, 5827, by norm_num, by norm_num, by norm_num, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, by norm_num⟩
private theorem exists_3724 : ∃ p q r s : ℕ, p ≤ q ∧ q ≤ r ∧ r ≤ s ∧ InA230223 p ∧ InA230223 q ∧ InA230223 r ∧ InA230223 s ∧ p + q + r + s = 2 * 3724 :=
  ⟨7, 47, 1747, 5647, by norm_num, by norm_num, by norm_num, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, by norm_num⟩
private theorem exists_3725 : ∃ p q r s : ℕ, p ≤ q ∧ q ≤ r ∧ r ≤ s ∧ InA230223 p ∧ InA230223 q ∧ InA230223 r ∧ InA230223 s ∧ p + q + r + s = 2 * 3725 :=
  ⟨7, 17, 317, 7109, by norm_num, by norm_num, by norm_num, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, by norm_num⟩
private theorem exists_3726 : ∃ p q r s : ℕ, p ≤ q ∧ q ≤ r ∧ r ≤ s ∧ InA230223 p ∧ InA230223 q ∧ InA230223 r ∧ InA230223 s ∧ p + q + r + s = 2 * 3726 :=
  ⟨7, 17, 1601, 5827, by norm_num, by norm_num, by norm_num, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, by norm_num⟩
private theorem exists_3727 : ∃ p q r s : ℕ, p ≤ q ∧ q ≤ r ∧ r ≤ s ∧ InA230223 p ∧ InA230223 q ∧ InA230223 r ∧ InA230223 s ∧ p + q + r + s = 2 * 3727 :=
  ⟨7, 19, 1601, 5827, by norm_num, by norm_num, by norm_num, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, by norm_num⟩
private theorem exists_3728 : ∃ p q r s : ℕ, p ≤ q ∧ q ≤ r ∧ r ≤ s ∧ InA230223 p ∧ InA230223 q ∧ InA230223 r ∧ InA230223 s ∧ p + q + r + s = 2 * 3728 :=
  ⟨7, 1031, 1697, 4721, by norm_num, by norm_num, by norm_num, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, by norm_num⟩
private theorem exists_3729 : ∃ p q r s : ℕ, p ≤ q ∧ q ≤ r ∧ r ≤ s ∧ InA230223 p ∧ InA230223 q ∧ InA230223 r ∧ InA230223 s ∧ p + q + r + s = 2 * 3729 :=
  ⟨7, 59, 1031, 6361, by norm_num, by norm_num, by norm_num, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, by norm_num⟩
private theorem exists_3730 : ∃ p q r s : ℕ, p ≤ q ∧ q ≤ r ∧ r ≤ s ∧ InA230223 p ∧ InA230223 q ∧ InA230223 r ∧ InA230223 s ∧ p + q + r + s = 2 * 3730 :=
  ⟨7, 47, 2767, 4639, by norm_num, by norm_num, by norm_num, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, by norm_num⟩
private theorem exists_3731 : ∃ p q r s : ℕ, p ≤ q ∧ q ≤ r ∧ r ≤ s ∧ InA230223 p ∧ InA230223 q ∧ InA230223 r ∧ InA230223 s ∧ p + q + r + s = 2 * 3731 :=
  ⟨7, 7, 739, 6709, by norm_num, by norm_num, by norm_num, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, by norm_num⟩
private theorem exists_3732 : ∃ p q r s : ℕ, p ≤ q ∧ q ≤ r ∧ r ≤ s ∧ InA230223 p ∧ InA230223 q ∧ InA230223 r ∧ InA230223 s ∧ p + q + r + s = 2 * 3732 :=
  ⟨7, 7, 1181, 6269, by norm_num, by norm_num, by norm_num, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, by norm_num⟩
private theorem exists_3733 : ∃ p q r s : ℕ, p ≤ q ∧ q ≤ r ∧ r ≤ s ∧ InA230223 p ∧ InA230223 q ∧ InA230223 r ∧ InA230223 s ∧ p + q + r + s = 2 * 3733 :=
  ⟨7, 11, 739, 6709, by norm_num, by norm_num, by norm_num, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, by norm_num⟩
private theorem exists_3734 : ∃ p q r s : ℕ, p ≤ q ∧ q ≤ r ∧ r ≤ s ∧ InA230223 p ∧ InA230223 q ∧ InA230223 r ∧ InA230223 s ∧ p + q + r + s = 2 * 3734 :=
  ⟨7, 11, 1181, 6269, by norm_num, by norm_num, by norm_num, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, by norm_num⟩
private theorem exists_3735 : ∃ p q r s : ℕ, p ≤ q ∧ q ≤ r ∧ r ≤ s ∧ InA230223 p ∧ InA230223 q ∧ InA230223 r ∧ InA230223 s ∧ p + q + r + s = 2 * 3735 :=
  ⟨7, 37, 317, 7109, by norm_num, by norm_num, by norm_num, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, by norm_num⟩
private theorem exists_3736 : ∃ p q r s : ℕ, p ≤ q ∧ q ≤ r ∧ r ≤ s ∧ InA230223 p ∧ InA230223 q ∧ InA230223 r ∧ InA230223 s ∧ p + q + r + s = 2 * 3736 :=
  ⟨7, 17, 739, 6709, by norm_num, by norm_num, by norm_num, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, by norm_num⟩
private theorem exists_3737 : ∃ p q r s : ℕ, p ≤ q ∧ q ≤ r ∧ r ≤ s ∧ InA230223 p ∧ InA230223 q ∧ InA230223 r ∧ InA230223 s ∧ p + q + r + s = 2 * 3737 :=
  ⟨7, 7, 2551, 4909, by norm_num, by norm_num, by norm_num, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, by norm_num⟩
private theorem exists_3738 : ∃ p q r s : ℕ, p ≤ q ∧ q ≤ r ∧ r ≤ s ∧ InA230223 p ∧ InA230223 q ∧ InA230223 r ∧ InA230223 s ∧ p + q + r + s = 2 * 3738 :=
  ⟨7, 7, 1601, 5861, by norm_num, by norm_num, by norm_num, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, by norm_num⟩
private theorem exists_3739 : ∃ p q r s : ℕ, p ≤ q ∧ q ≤ r ∧ r ≤ s ∧ InA230223 p ∧ InA230223 q ∧ InA230223 r ∧ InA230223 s ∧ p + q + r + s = 2 * 3739 :=
  ⟨7, 11, 2551, 4909, by norm_num, by norm_num, by norm_num, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, by norm_num⟩
private theorem exists_3740 : ∃ p q r s : ℕ, p ≤ q ∧ q ≤ r ∧ r ≤ s ∧ InA230223 p ∧ InA230223 q ∧ InA230223 r ∧ InA230223 s ∧ p + q + r + s = 2 * 3740 :=
  ⟨7, 11, 1601, 5861, by norm_num, by norm_num, by norm_num, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, by norm_num⟩
private theorem exists_3741 : ∃ p q r s : ℕ, p ≤ q ∧ q ≤ r ∧ r ≤ s ∧ InA230223 p ∧ InA230223 q ∧ InA230223 r ∧ InA230223 s ∧ p + q + r + s = 2 * 3741 :=
  ⟨7, 7, 3251, 4217, by norm_num, by norm_num, by norm_num, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, by norm_num⟩
private theorem exists_3742 : ∃ p q r s : ℕ, p ≤ q ∧ q ≤ r ∧ r ≤ s ∧ InA230223 p ∧ InA230223 q ∧ InA230223 r ∧ InA230223 s ∧ p + q + r + s = 2 * 3742 :=
  ⟨7, 7, 2749, 4721, by norm_num, by norm_num, by norm_num, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, by norm_num⟩
private theorem exists_3743 : ∃ p q r s : ℕ, p ≤ q ∧ q ≤ r ∧ r ≤ s ∧ InA230223 p ∧ InA230223 q ∧ InA230223 r ∧ InA230223 s ∧ p + q + r + s = 2 * 3743 :=
  ⟨7, 11, 3251, 4217, by norm_num, by norm_num, by norm_num, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, by norm_num⟩
private theorem exists_3744 : ∃ p q r s : ℕ, p ≤ q ∧ q ≤ r ∧ r ≤ s ∧ InA230223 p ∧ InA230223 q ∧ InA230223 r ∧ InA230223 s ∧ p + q + r + s = 2 * 3744 :=
  ⟨7, 11, 2749, 4721, by norm_num, by norm_num, by norm_num, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, by norm_num⟩
private theorem exists_3745 : ∃ p q r s : ℕ, p ≤ q ∧ q ≤ r ∧ r ≤ s ∧ InA230223 p ∧ InA230223 q ∧ InA230223 r ∧ InA230223 s ∧ p + q + r + s = 2 * 3745 :=
  ⟨7, 7, 367, 7109, by norm_num, by norm_num, by norm_num, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, by norm_num⟩
private theorem exists_3746 : ∃ p q r s : ℕ, p ≤ q ∧ q ≤ r ∧ r ≤ s ∧ InA230223 p ∧ InA230223 q ∧ InA230223 r ∧ InA230223 s ∧ p + q + r + s = 2 * 3746 :=
  ⟨7, 17, 3251, 4217, by norm_num, by norm_num, by norm_num, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, by norm_num⟩
private theorem exists_3747 : ∃ p q r s : ℕ, p ≤ q ∧ q ≤ r ∧ r ≤ s ∧ InA230223 p ∧ InA230223 q ∧ InA230223 r ∧ InA230223 s ∧ p + q + r + s = 2 * 3747 :=
  ⟨7, 11, 367, 7109, by norm_num, by norm_num, by norm_num, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, by norm_num⟩
private theorem exists_3748 : ∃ p q r s : ℕ, p ≤ q ∧ q ≤ r ∧ r ≤ s ∧ InA230223 p ∧ InA230223 q ∧ InA230223 r ∧ InA230223 s ∧ p + q + r + s = 2 * 3748 :=
  ⟨7, 19, 2749, 4721, by norm_num, by norm_num, by norm_num, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, by norm_num⟩
private theorem exists_3749 : ∃ p q r s : ℕ, p ≤ q ∧ q ≤ r ∧ r ≤ s ∧ InA230223 p ∧ InA230223 q ∧ InA230223 r ∧ InA230223 s ∧ p + q + r + s = 2 * 3749 :=
  ⟨7, 7, 2917, 4567, by norm_num, by norm_num, by norm_num, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, by norm_num⟩
private theorem exists_3750 : ∃ p q r s : ℕ, p ≤ q ∧ q ≤ r ∧ r ≤ s ∧ InA230223 p ∧ InA230223 q ∧ InA230223 r ∧ InA230223 s ∧ p + q + r + s = 2 * 3750 :=
  ⟨7, 17, 367, 7109, by norm_num, by norm_num, by norm_num, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, by norm_num⟩

private theorem block_3601_3625 (n : ℕ) (hlo : 3601 ≤ n) (hhi : n ≤ 3625) :
    ∃ p q r s : ℕ, p ≤ q ∧ q ≤ r ∧ r ≤ s ∧ InA230223 p ∧ InA230223 q ∧ InA230223 r ∧ InA230223 s ∧ p + q + r + s = 2 * n := by
  interval_cases n
  · exact exists_3601
  · exact exists_3602
  · exact exists_3603
  · exact exists_3604
  · exact exists_3605
  · exact exists_3606
  · exact exists_3607
  · exact exists_3608
  · exact exists_3609
  · exact exists_3610
  · exact exists_3611
  · exact exists_3612
  · exact exists_3613
  · exact exists_3614
  · exact exists_3615
  · exact exists_3616
  · exact exists_3617
  · exact exists_3618
  · exact exists_3619
  · exact exists_3620
  · exact exists_3621
  · exact exists_3622
  · exact exists_3623
  · exact exists_3624
  · exact exists_3625
private theorem block_3626_3650 (n : ℕ) (hlo : 3626 ≤ n) (hhi : n ≤ 3650) :
    ∃ p q r s : ℕ, p ≤ q ∧ q ≤ r ∧ r ≤ s ∧ InA230223 p ∧ InA230223 q ∧ InA230223 r ∧ InA230223 s ∧ p + q + r + s = 2 * n := by
  interval_cases n
  · exact exists_3626
  · exact exists_3627
  · exact exists_3628
  · exact exists_3629
  · exact exists_3630
  · exact exists_3631
  · exact exists_3632
  · exact exists_3633
  · exact exists_3634
  · exact exists_3635
  · exact exists_3636
  · exact exists_3637
  · exact exists_3638
  · exact exists_3639
  · exact exists_3640
  · exact exists_3641
  · exact exists_3642
  · exact exists_3643
  · exact exists_3644
  · exact exists_3645
  · exact exists_3646
  · exact exists_3647
  · exact exists_3648
  · exact exists_3649
  · exact exists_3650
private theorem block_3651_3675 (n : ℕ) (hlo : 3651 ≤ n) (hhi : n ≤ 3675) :
    ∃ p q r s : ℕ, p ≤ q ∧ q ≤ r ∧ r ≤ s ∧ InA230223 p ∧ InA230223 q ∧ InA230223 r ∧ InA230223 s ∧ p + q + r + s = 2 * n := by
  interval_cases n
  · exact exists_3651
  · exact exists_3652
  · exact exists_3653
  · exact exists_3654
  · exact exists_3655
  · exact exists_3656
  · exact exists_3657
  · exact exists_3658
  · exact exists_3659
  · exact exists_3660
  · exact exists_3661
  · exact exists_3662
  · exact exists_3663
  · exact exists_3664
  · exact exists_3665
  · exact exists_3666
  · exact exists_3667
  · exact exists_3668
  · exact exists_3669
  · exact exists_3670
  · exact exists_3671
  · exact exists_3672
  · exact exists_3673
  · exact exists_3674
  · exact exists_3675
private theorem block_3676_3700 (n : ℕ) (hlo : 3676 ≤ n) (hhi : n ≤ 3700) :
    ∃ p q r s : ℕ, p ≤ q ∧ q ≤ r ∧ r ≤ s ∧ InA230223 p ∧ InA230223 q ∧ InA230223 r ∧ InA230223 s ∧ p + q + r + s = 2 * n := by
  interval_cases n
  · exact exists_3676
  · exact exists_3677
  · exact exists_3678
  · exact exists_3679
  · exact exists_3680
  · exact exists_3681
  · exact exists_3682
  · exact exists_3683
  · exact exists_3684
  · exact exists_3685
  · exact exists_3686
  · exact exists_3687
  · exact exists_3688
  · exact exists_3689
  · exact exists_3690
  · exact exists_3691
  · exact exists_3692
  · exact exists_3693
  · exact exists_3694
  · exact exists_3695
  · exact exists_3696
  · exact exists_3697
  · exact exists_3698
  · exact exists_3699
  · exact exists_3700
private theorem block_3701_3725 (n : ℕ) (hlo : 3701 ≤ n) (hhi : n ≤ 3725) :
    ∃ p q r s : ℕ, p ≤ q ∧ q ≤ r ∧ r ≤ s ∧ InA230223 p ∧ InA230223 q ∧ InA230223 r ∧ InA230223 s ∧ p + q + r + s = 2 * n := by
  interval_cases n
  · exact exists_3701
  · exact exists_3702
  · exact exists_3703
  · exact exists_3704
  · exact exists_3705
  · exact exists_3706
  · exact exists_3707
  · exact exists_3708
  · exact exists_3709
  · exact exists_3710
  · exact exists_3711
  · exact exists_3712
  · exact exists_3713
  · exact exists_3714
  · exact exists_3715
  · exact exists_3716
  · exact exists_3717
  · exact exists_3718
  · exact exists_3719
  · exact exists_3720
  · exact exists_3721
  · exact exists_3722
  · exact exists_3723
  · exact exists_3724
  · exact exists_3725
private theorem block_3726_3750 (n : ℕ) (hlo : 3726 ≤ n) (hhi : n ≤ 3750) :
    ∃ p q r s : ℕ, p ≤ q ∧ q ≤ r ∧ r ≤ s ∧ InA230223 p ∧ InA230223 q ∧ InA230223 r ∧ InA230223 s ∧ p + q + r + s = 2 * n := by
  interval_cases n
  · exact exists_3726
  · exact exists_3727
  · exact exists_3728
  · exact exists_3729
  · exact exists_3730
  · exact exists_3731
  · exact exists_3732
  · exact exists_3733
  · exact exists_3734
  · exact exists_3735
  · exact exists_3736
  · exact exists_3737
  · exact exists_3738
  · exact exists_3739
  · exact exists_3740
  · exact exists_3741
  · exact exists_3742
  · exact exists_3743
  · exact exists_3744
  · exact exists_3745
  · exact exists_3746
  · exact exists_3747
  · exact exists_3748
  · exact exists_3749
  · exact exists_3750

private theorem of_range (n : ℕ) (hlo : 3601 ≤ n) (hN : n ≤ 3750) :
    ∃ p q r s : ℕ, p ≤ q ∧ q ≤ r ∧ r ≤ s ∧ InA230223 p ∧ InA230223 q ∧ InA230223 r ∧ InA230223 s ∧ p + q + r + s = 2 * n := by
  rcases Nat.lt_or_ge n 3626 with h3626 | h3626
  · exact block_3601_3625 n hlo (Nat.lt_succ_iff.mp h3626)
  rcases Nat.lt_or_ge n 3651 with h3651 | h3651
  · exact block_3626_3650 n h3626 (Nat.lt_succ_iff.mp h3651)
  rcases Nat.lt_or_ge n 3676 with h3676 | h3676
  · exact block_3651_3675 n h3651 (Nat.lt_succ_iff.mp h3676)
  rcases Nat.lt_or_ge n 3701 with h3701 | h3701
  · exact block_3676_3700 n h3676 (Nat.lt_succ_iff.mp h3701)
  rcases Nat.lt_or_ge n 3726 with h3726 | h3726
  · exact block_3701_3725 n h3701 (Nat.lt_succ_iff.mp h3726)
  exact block_3726_3750 n h3726 hN

def H1 : Prop := ∀ n : ℕ, 3600 < n → n ≤ 3750 → ∃ p q r s : ℕ, p ≤ q ∧ q ≤ r ∧ r ≤ s ∧ InA230223 p ∧ InA230223 q ∧ InA230223 r ∧ InA230223 s ∧ p + q + r + s = 2 * n

def H2 : Prop := ∀ n : ℕ, 3750 < n → ∃ p q r s : ℕ, p ≤ q ∧ q ≤ r ∧ r ≤ s ∧ InA230223 p ∧ InA230223 q ∧ InA230223 r ∧ InA230223 s ∧ p + q + r + s = 2 * n

theorem H1_holds : H1 := by
  intro n hlo hhi
  have hl : 3601 ≤ n := by omega
  exact of_range n hl hhi

theorem main : H1 → H2 → OMA.R_oeis_a230224_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 n hlo
  by_cases hle : n ≤ 3750
  · exact h1 n hlo hle
  · exact h2 n (by omega)

end OMA.R_oeis_a230224_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

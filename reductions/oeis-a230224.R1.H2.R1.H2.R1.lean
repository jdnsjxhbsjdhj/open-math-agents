import OMAReductions.R_oeis_a230224_R1_H2_R1
import Mathlib

/-! Threshold split for H2 of oeis-a230224.R1.H2.R1 at n = 3300 (cases in [3151, 3300]). -/

namespace OMA.R_oeis_a230224_R1_H2_R1_H2_R1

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

private theorem exists_3151 : ∃ p q r s : ℕ, p ≤ q ∧ q ≤ r ∧ r ≤ s ∧ InA230223 p ∧ InA230223 q ∧ InA230223 r ∧ InA230223 s ∧ p + q + r + s = 2 * 3151 :=
  ⟨7, 7, 19, 6269, by norm_num, by norm_num, by norm_num, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, by norm_num⟩
private theorem exists_3152 : ∃ p q r s : ℕ, p ≤ q ∧ q ≤ r ∧ r ≤ s ∧ InA230223 p ∧ InA230223 q ∧ InA230223 r ∧ InA230223 s ∧ p + q + r + s = 2 * 3152 :=
  ⟨7, 7, 1381, 4909, by norm_num, by norm_num, by norm_num, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, by norm_num⟩
private theorem exists_3153 : ∃ p q r s : ℕ, p ≤ q ∧ q ≤ r ∧ r ≤ s ∧ InA230223 p ∧ InA230223 q ∧ InA230223 r ∧ InA230223 s ∧ p + q + r + s = 2 * 3153 :=
  ⟨7, 7, 431, 5861, by norm_num, by norm_num, by norm_num, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, by norm_num⟩
private theorem exists_3154 : ∃ p q r s : ℕ, p ≤ q ∧ q ≤ r ∧ r ≤ s ∧ InA230223 p ∧ InA230223 q ∧ InA230223 r ∧ InA230223 s ∧ p + q + r + s = 2 * 3154 :=
  ⟨7, 7, 1307, 4987, by norm_num, by norm_num, by norm_num, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, by norm_num⟩
private theorem exists_3155 : ∃ p q r s : ℕ, p ≤ q ∧ q ≤ r ∧ r ≤ s ∧ InA230223 p ∧ InA230223 q ∧ InA230223 r ∧ InA230223 s ∧ p + q + r + s = 2 * 3155 :=
  ⟨7, 11, 431, 5861, by norm_num, by norm_num, by norm_num, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, by norm_num⟩
private theorem exists_3156 : ∃ p q r s : ℕ, p ≤ q ∧ q ≤ r ∧ r ≤ s ∧ InA230223 p ∧ InA230223 q ∧ InA230223 r ∧ InA230223 s ∧ p + q + r + s = 2 * 3156 :=
  ⟨7, 11, 1307, 4987, by norm_num, by norm_num, by norm_num, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, by norm_num⟩
private theorem exists_3157 : ∃ p q r s : ℕ, p ≤ q ∧ q ≤ r ∧ r ≤ s ∧ InA230223 p ∧ InA230223 q ∧ InA230223 r ∧ InA230223 s ∧ p + q + r + s = 2 * 3157 :=
  ⟨7, 7, 31, 6269, by norm_num, by norm_num, by norm_num, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, by norm_num⟩
private theorem exists_3158 : ∃ p q r s : ℕ, p ≤ q ∧ q ≤ r ∧ r ≤ s ∧ InA230223 p ∧ InA230223 q ∧ InA230223 r ∧ InA230223 s ∧ p + q + r + s = 2 * 3158 :=
  ⟨7, 17, 431, 5861, by norm_num, by norm_num, by norm_num, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, by norm_num⟩
private theorem exists_3159 : ∃ p q r s : ℕ, p ≤ q ∧ q ≤ r ∧ r ≤ s ∧ InA230223 p ∧ InA230223 q ∧ InA230223 r ∧ InA230223 s ∧ p + q + r + s = 2 * 3159 :=
  ⟨7, 11, 31, 6269, by norm_num, by norm_num, by norm_num, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, by norm_num⟩
private theorem exists_3160 : ∃ p q r s : ℕ, p ≤ q ∧ q ≤ r ∧ r ≤ s ∧ InA230223 p ∧ InA230223 q ∧ InA230223 r ∧ InA230223 s ∧ p + q + r + s = 2 * 3160 :=
  ⟨7, 7, 37, 6269, by norm_num, by norm_num, by norm_num, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, by norm_num⟩
private theorem exists_3161 : ∃ p q r s : ℕ, p ≤ q ∧ q ≤ r ∧ r ≤ s ∧ InA230223 p ∧ InA230223 q ∧ InA230223 r ∧ InA230223 s ∧ p + q + r + s = 2 * 3161 :=
  ⟨7, 7, 2917, 3391, by norm_num, by norm_num, by norm_num, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, by norm_num⟩
private theorem exists_3162 : ∃ p q r s : ℕ, p ≤ q ∧ q ≤ r ∧ r ≤ s ∧ InA230223 p ∧ InA230223 q ∧ InA230223 r ∧ InA230223 s ∧ p + q + r + s = 2 * 3162 :=
  ⟨7, 11, 37, 6269, by norm_num, by norm_num, by norm_num, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, by norm_num⟩
private theorem exists_3163 : ∃ p q r s : ℕ, p ≤ q ∧ q ≤ r ∧ r ≤ s ∧ InA230223 p ∧ InA230223 q ∧ InA230223 r ∧ InA230223 s ∧ p + q + r + s = 2 * 3163 :=
  ⟨7, 11, 2917, 3391, by norm_num, by norm_num, by norm_num, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, by norm_num⟩
private theorem exists_3164 : ∃ p q r s : ℕ, p ≤ q ∧ q ≤ r ∧ r ≤ s ∧ InA230223 p ∧ InA230223 q ∧ InA230223 r ∧ InA230223 s ∧ p + q + r + s = 2 * 3164 :=
  ⟨7, 7, 1747, 4567, by norm_num, by norm_num, by norm_num, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, by norm_num⟩
private theorem exists_3165 : ∃ p q r s : ℕ, p ≤ q ∧ q ≤ r ∧ r ≤ s ∧ InA230223 p ∧ InA230223 q ∧ InA230223 r ∧ InA230223 s ∧ p + q + r + s = 2 * 3165 :=
  ⟨7, 7, 47, 6269, by norm_num, by norm_num, by norm_num, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, by norm_num⟩
private theorem exists_3166 : ∃ p q r s : ℕ, p ≤ q ∧ q ≤ r ∧ r ≤ s ∧ InA230223 p ∧ InA230223 q ∧ InA230223 r ∧ InA230223 s ∧ p + q + r + s = 2 * 3166 :=
  ⟨7, 11, 1747, 4567, by norm_num, by norm_num, by norm_num, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, by norm_num⟩
private theorem exists_3167 : ∃ p q r s : ℕ, p ≤ q ∧ q ≤ r ∧ r ≤ s ∧ InA230223 p ∧ InA230223 q ∧ InA230223 r ∧ InA230223 s ∧ p + q + r + s = 2 * 3167 :=
  ⟨7, 11, 47, 6269, by norm_num, by norm_num, by norm_num, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, by norm_num⟩
private theorem exists_3168 : ∃ p q r s : ℕ, p ≤ q ∧ q ≤ r ∧ r ≤ s ∧ InA230223 p ∧ InA230223 q ∧ InA230223 r ∧ InA230223 s ∧ p + q + r + s = 2 * 3168 :=
  ⟨7, 7, 1601, 4721, by norm_num, by norm_num, by norm_num, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, by norm_num⟩
private theorem exists_3169 : ∃ p q r s : ℕ, p ≤ q ∧ q ≤ r ∧ r ≤ s ∧ InA230223 p ∧ InA230223 q ∧ InA230223 r ∧ InA230223 s ∧ p + q + r + s = 2 * 3169 :=
  ⟨7, 17, 1747, 4567, by norm_num, by norm_num, by norm_num, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, by norm_num⟩
private theorem exists_3170 : ∃ p q r s : ℕ, p ≤ q ∧ q ≤ r ∧ r ≤ s ∧ InA230223 p ∧ InA230223 q ∧ InA230223 r ∧ InA230223 s ∧ p + q + r + s = 2 * 3170 :=
  ⟨7, 7, 499, 5827, by norm_num, by norm_num, by norm_num, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, by norm_num⟩
private theorem exists_3171 : ∃ p q r s : ℕ, p ≤ q ∧ q ≤ r ∧ r ≤ s ∧ InA230223 p ∧ InA230223 q ∧ InA230223 r ∧ InA230223 s ∧ p + q + r + s = 2 * 3171 :=
  ⟨7, 7, 59, 6269, by norm_num, by norm_num, by norm_num, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, by norm_num⟩
private theorem exists_3172 : ∃ p q r s : ℕ, p ≤ q ∧ q ≤ r ∧ r ≤ s ∧ InA230223 p ∧ InA230223 q ∧ InA230223 r ∧ InA230223 s ∧ p + q + r + s = 2 * 3172 :=
  ⟨7, 7, 131, 6199, by norm_num, by norm_num, by norm_num, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, by norm_num⟩
private theorem exists_3173 : ∃ p q r s : ℕ, p ≤ q ∧ q ≤ r ∧ r ≤ s ∧ InA230223 p ∧ InA230223 q ∧ InA230223 r ∧ InA230223 s ∧ p + q + r + s = 2 * 3173 :=
  ⟨7, 11, 59, 6269, by norm_num, by norm_num, by norm_num, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, by norm_num⟩
private theorem exists_3174 : ∃ p q r s : ℕ, p ≤ q ∧ q ≤ r ∧ r ≤ s ∧ InA230223 p ∧ InA230223 q ∧ InA230223 r ∧ InA230223 s ∧ p + q + r + s = 2 * 3174 :=
  ⟨7, 11, 131, 6199, by norm_num, by norm_num, by norm_num, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, by norm_num⟩
private theorem exists_3175 : ∃ p q r s : ℕ, p ≤ q ∧ q ≤ r ∧ r ≤ s ∧ InA230223 p ∧ InA230223 q ∧ InA230223 r ∧ InA230223 s ∧ p + q + r + s = 2 * 3175 :=
  ⟨7, 7, 1697, 4639, by norm_num, by norm_num, by norm_num, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, by norm_num⟩
private theorem exists_3176 : ∃ p q r s : ℕ, p ≤ q ∧ q ≤ r ∧ r ≤ s ∧ InA230223 p ∧ InA230223 q ∧ InA230223 r ∧ InA230223 s ∧ p + q + r + s = 2 * 3176 :=
  ⟨7, 17, 59, 6269, by norm_num, by norm_num, by norm_num, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, by norm_num⟩
private theorem exists_3177 : ∃ p q r s : ℕ, p ≤ q ∧ q ≤ r ∧ r ≤ s ∧ InA230223 p ∧ InA230223 q ∧ InA230223 r ∧ InA230223 s ∧ p + q + r + s = 2 * 3177 :=
  ⟨7, 7, 479, 5861, by norm_num, by norm_num, by norm_num, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, by norm_num⟩
private theorem exists_3178 : ∃ p q r s : ℕ, p ≤ q ∧ q ≤ r ∧ r ≤ s ∧ InA230223 p ∧ InA230223 q ∧ InA230223 r ∧ InA230223 s ∧ p + q + r + s = 2 * 3178 :=
  ⟨7, 19, 131, 6199, by norm_num, by norm_num, by norm_num, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, by norm_num⟩
private theorem exists_3179 : ∃ p q r s : ℕ, p ≤ q ∧ q ≤ r ∧ r ≤ s ∧ InA230223 p ∧ InA230223 q ∧ InA230223 r ∧ InA230223 s ∧ p + q + r + s = 2 * 3179 :=
  ⟨7, 11, 479, 5861, by norm_num, by norm_num, by norm_num, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, by norm_num⟩
private theorem exists_3180 : ∃ p q r s : ℕ, p ≤ q ∧ q ≤ r ∧ r ≤ s ∧ InA230223 p ∧ InA230223 q ∧ InA230223 r ∧ InA230223 s ∧ p + q + r + s = 2 * 3180 :=
  ⟨7, 17, 1697, 4639, by norm_num, by norm_num, by norm_num, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, by norm_num⟩
private theorem exists_3181 : ∃ p q r s : ℕ, p ≤ q ∧ q ≤ r ∧ r ≤ s ∧ InA230223 p ∧ InA230223 q ∧ InA230223 r ∧ InA230223 s ∧ p + q + r + s = 2 * 3181 :=
  ⟨7, 7, 79, 6269, by norm_num, by norm_num, by norm_num, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, by norm_num⟩
private theorem exists_3182 : ∃ p q r s : ℕ, p ≤ q ∧ q ≤ r ∧ r ≤ s ∧ InA230223 p ∧ InA230223 q ∧ InA230223 r ∧ InA230223 s ∧ p + q + r + s = 2 * 3182 :=
  ⟨7, 7, 151, 6199, by norm_num, by norm_num, by norm_num, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, by norm_num⟩
private theorem exists_3183 : ∃ p q r s : ℕ, p ≤ q ∧ q ≤ r ∧ r ≤ s ∧ InA230223 p ∧ InA230223 q ∧ InA230223 r ∧ InA230223 s ∧ p + q + r + s = 2 * 3183 :=
  ⟨7, 11, 79, 6269, by norm_num, by norm_num, by norm_num, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, by norm_num⟩
private theorem exists_3184 : ∃ p q r s : ℕ, p ≤ q ∧ q ≤ r ∧ r ≤ s ∧ InA230223 p ∧ InA230223 q ∧ InA230223 r ∧ InA230223 s ∧ p + q + r + s = 2 * 3184 :=
  ⟨7, 11, 151, 6199, by norm_num, by norm_num, by norm_num, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, by norm_num⟩
private theorem exists_3185 : ∃ p q r s : ℕ, p ≤ q ∧ q ≤ r ∧ r ≤ s ∧ InA230223 p ∧ InA230223 q ∧ InA230223 r ∧ InA230223 s ∧ p + q + r + s = 2 * 3185 :=
  ⟨7, 7, 157, 6199, by norm_num, by norm_num, by norm_num, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, by norm_num⟩
private theorem exists_3186 : ∃ p q r s : ℕ, p ≤ q ∧ q ≤ r ∧ r ≤ s ∧ InA230223 p ∧ InA230223 q ∧ InA230223 r ∧ InA230223 s ∧ p + q + r + s = 2 * 3186 :=
  ⟨7, 17, 79, 6269, by norm_num, by norm_num, by norm_num, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, by norm_num⟩
private theorem exists_3187 : ∃ p q r s : ℕ, p ≤ q ∧ q ≤ r ∧ r ≤ s ∧ InA230223 p ∧ InA230223 q ∧ InA230223 r ∧ InA230223 s ∧ p + q + r + s = 2 * 3187 :=
  ⟨7, 7, 499, 5861, by norm_num, by norm_num, by norm_num, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, by norm_num⟩
private theorem exists_3188 : ∃ p q r s : ℕ, p ≤ q ∧ q ≤ r ∧ r ≤ s ∧ InA230223 p ∧ InA230223 q ∧ InA230223 r ∧ InA230223 s ∧ p + q + r + s = 2 * 3188 :=
  ⟨7, 19, 151, 6199, by norm_num, by norm_num, by norm_num, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, by norm_num⟩
private theorem exists_3189 : ∃ p q r s : ℕ, p ≤ q ∧ q ≤ r ∧ r ≤ s ∧ InA230223 p ∧ InA230223 q ∧ InA230223 r ∧ InA230223 s ∧ p + q + r + s = 2 * 3189 :=
  ⟨7, 11, 499, 5861, by norm_num, by norm_num, by norm_num, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, by norm_num⟩
private theorem exists_3190 : ∃ p q r s : ℕ, p ≤ q ∧ q ≤ r ∧ r ≤ s ∧ InA230223 p ∧ InA230223 q ∧ InA230223 r ∧ InA230223 s ∧ p + q + r + s = 2 * 3190 :=
  ⟨7, 7, 2917, 3449, by norm_num, by norm_num, by norm_num, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, by norm_num⟩
private theorem exists_3191 : ∃ p q r s : ℕ, p ≤ q ∧ q ≤ r ∧ r ≤ s ∧ InA230223 p ∧ InA230223 q ∧ InA230223 r ∧ InA230223 s ∧ p + q + r + s = 2 * 3191 :=
  ⟨7, 7, 7, 6361, by norm_num, by norm_num, by norm_num, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, by norm_num⟩
private theorem exists_3192 : ∃ p q r s : ℕ, p ≤ q ∧ q ≤ r ∧ r ≤ s ∧ InA230223 p ∧ InA230223 q ∧ InA230223 r ∧ InA230223 s ∧ p + q + r + s = 2 * 3192 :=
  ⟨7, 11, 2917, 3449, by norm_num, by norm_num, by norm_num, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, by norm_num⟩
private theorem exists_3193 : ∃ p q r s : ℕ, p ≤ q ∧ q ≤ r ∧ r ≤ s ∧ InA230223 p ∧ InA230223 q ∧ InA230223 r ∧ InA230223 s ∧ p + q + r + s = 2 * 3193 :=
  ⟨7, 7, 11, 6361, by norm_num, by norm_num, by norm_num, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, by norm_num⟩
private theorem exists_3194 : ∃ p q r s : ℕ, p ≤ q ∧ q ≤ r ∧ r ≤ s ∧ InA230223 p ∧ InA230223 q ∧ InA230223 r ∧ InA230223 s ∧ p + q + r + s = 2 * 3194 :=
  ⟨7, 31, 151, 6199, by norm_num, by norm_num, by norm_num, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, by norm_num⟩
private theorem exists_3195 : ∃ p q r s : ℕ, p ≤ q ∧ q ≤ r ∧ r ≤ s ∧ InA230223 p ∧ InA230223 q ∧ InA230223 r ∧ InA230223 s ∧ p + q + r + s = 2 * 3195 :=
  ⟨7, 7, 107, 6269, by norm_num, by norm_num, by norm_num, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, by norm_num⟩
private theorem exists_3196 : ∃ p q r s : ℕ, p ≤ q ∧ q ≤ r ∧ r ≤ s ∧ InA230223 p ∧ InA230223 q ∧ InA230223 r ∧ InA230223 s ∧ p + q + r + s = 2 * 3196 :=
  ⟨7, 7, 17, 6361, by norm_num, by norm_num, by norm_num, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, by norm_num⟩
private theorem exists_3197 : ∃ p q r s : ℕ, p ≤ q ∧ q ≤ r ∧ r ≤ s ∧ InA230223 p ∧ InA230223 q ∧ InA230223 r ∧ InA230223 s ∧ p + q + r + s = 2 * 3197 :=
  ⟨7, 7, 19, 6361, by norm_num, by norm_num, by norm_num, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, by norm_num⟩
private theorem exists_3198 : ∃ p q r s : ℕ, p ≤ q ∧ q ≤ r ∧ r ≤ s ∧ InA230223 p ∧ InA230223 q ∧ InA230223 r ∧ InA230223 s ∧ p + q + r + s = 2 * 3198 :=
  ⟨7, 7, 521, 5861, by norm_num, by norm_num, by norm_num, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, by norm_num⟩
private theorem exists_3199 : ∃ p q r s : ℕ, p ≤ q ∧ q ≤ r ∧ r ≤ s ∧ InA230223 p ∧ InA230223 q ∧ InA230223 r ∧ InA230223 s ∧ p + q + r + s = 2 * 3199 :=
  ⟨7, 11, 19, 6361, by norm_num, by norm_num, by norm_num, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, by norm_num⟩
private theorem exists_3200 : ∃ p q r s : ℕ, p ≤ q ∧ q ≤ r ∧ r ≤ s ∧ InA230223 p ∧ InA230223 q ∧ InA230223 r ∧ InA230223 s ∧ p + q + r + s = 2 * 3200 :=
  ⟨7, 7, 739, 5647, by norm_num, by norm_num, by norm_num, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, by norm_num⟩
private theorem exists_3201 : ∃ p q r s : ℕ, p ≤ q ∧ q ≤ r ∧ r ≤ s ∧ InA230223 p ∧ InA230223 q ∧ InA230223 r ∧ InA230223 s ∧ p + q + r + s = 2 * 3201 :=
  ⟨7, 17, 17, 6361, by norm_num, by norm_num, by norm_num, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, by norm_num⟩
private theorem exists_3202 : ∃ p q r s : ℕ, p ≤ q ∧ q ≤ r ∧ r ≤ s ∧ InA230223 p ∧ InA230223 q ∧ InA230223 r ∧ InA230223 s ∧ p + q + r + s = 2 * 3202 :=
  ⟨7, 11, 739, 5647, by norm_num, by norm_num, by norm_num, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, by norm_num⟩
private theorem exists_3203 : ∃ p q r s : ℕ, p ≤ q ∧ q ≤ r ∧ r ≤ s ∧ InA230223 p ∧ InA230223 q ∧ InA230223 r ∧ InA230223 s ∧ p + q + r + s = 2 * 3203 :=
  ⟨7, 7, 31, 6361, by norm_num, by norm_num, by norm_num, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, by norm_num⟩
private theorem exists_3204 : ∃ p q r s : ℕ, p ≤ q ∧ q ≤ r ∧ r ≤ s ∧ InA230223 p ∧ InA230223 q ∧ InA230223 r ∧ InA230223 s ∧ p + q + r + s = 2 * 3204 :=
  ⟨7, 19, 521, 5861, by norm_num, by norm_num, by norm_num, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, by norm_num⟩
private theorem exists_3205 : ∃ p q r s : ℕ, p ≤ q ∧ q ≤ r ∧ r ≤ s ∧ InA230223 p ∧ InA230223 q ∧ InA230223 r ∧ InA230223 s ∧ p + q + r + s = 2 * 3205 :=
  ⟨7, 7, 1487, 4909, by norm_num, by norm_num, by norm_num, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, by norm_num⟩
private theorem exists_3206 : ∃ p q r s : ℕ, p ≤ q ∧ q ≤ r ∧ r ≤ s ∧ InA230223 p ∧ InA230223 q ∧ InA230223 r ∧ InA230223 s ∧ p + q + r + s = 2 * 3206 :=
  ⟨7, 7, 37, 6361, by norm_num, by norm_num, by norm_num, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, by norm_num⟩
private theorem exists_3207 : ∃ p q r s : ℕ, p ≤ q ∧ q ≤ r ∧ r ≤ s ∧ InA230223 p ∧ InA230223 q ∧ InA230223 r ∧ InA230223 s ∧ p + q + r + s = 2 * 3207 :=
  ⟨7, 7, 131, 6269, by norm_num, by norm_num, by norm_num, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, by norm_num⟩
private theorem exists_3208 : ∃ p q r s : ℕ, p ≤ q ∧ q ≤ r ∧ r ≤ s ∧ InA230223 p ∧ InA230223 q ∧ InA230223 r ∧ InA230223 s ∧ p + q + r + s = 2 * 3208 :=
  ⟨7, 7, 541, 5861, by norm_num, by norm_num, by norm_num, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, by norm_num⟩
private theorem exists_3209 : ∃ p q r s : ℕ, p ≤ q ∧ q ≤ r ∧ r ≤ s ∧ InA230223 p ∧ InA230223 q ∧ InA230223 r ∧ InA230223 s ∧ p + q + r + s = 2 * 3209 :=
  ⟨7, 11, 131, 6269, by norm_num, by norm_num, by norm_num, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, by norm_num⟩
private theorem exists_3210 : ∃ p q r s : ℕ, p ≤ q ∧ q ≤ r ∧ r ≤ s ∧ InA230223 p ∧ InA230223 q ∧ InA230223 r ∧ InA230223 s ∧ p + q + r + s = 2 * 3210 :=
  ⟨7, 11, 541, 5861, by norm_num, by norm_num, by norm_num, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, by norm_num⟩
private theorem exists_3211 : ∃ p q r s : ℕ, p ≤ q ∧ q ≤ r ∧ r ≤ s ∧ InA230223 p ∧ InA230223 q ∧ InA230223 r ∧ InA230223 s ∧ p + q + r + s = 2 * 3211 :=
  ⟨7, 7, 47, 6361, by norm_num, by norm_num, by norm_num, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, by norm_num⟩
private theorem exists_3212 : ∃ p q r s : ℕ, p ≤ q ∧ q ≤ r ∧ r ≤ s ∧ InA230223 p ∧ InA230223 q ∧ InA230223 r ∧ InA230223 s ∧ p + q + r + s = 2 * 3212 :=
  ⟨7, 17, 131, 6269, by norm_num, by norm_num, by norm_num, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, by norm_num⟩
private theorem exists_3213 : ∃ p q r s : ℕ, p ≤ q ∧ q ≤ r ∧ r ≤ s ∧ InA230223 p ∧ InA230223 q ∧ InA230223 r ∧ InA230223 s ∧ p + q + r + s = 2 * 3213 :=
  ⟨7, 11, 47, 6361, by norm_num, by norm_num, by norm_num, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, by norm_num⟩
private theorem exists_3214 : ∃ p q r s : ℕ, p ≤ q ∧ q ≤ r ∧ r ≤ s ∧ InA230223 p ∧ InA230223 q ∧ InA230223 r ∧ InA230223 s ∧ p + q + r + s = 2 * 3214 :=
  ⟨7, 19, 541, 5861, by norm_num, by norm_num, by norm_num, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, by norm_num⟩
private theorem exists_3215 : ∃ p q r s : ℕ, p ≤ q ∧ q ≤ r ∧ r ≤ s ∧ InA230223 p ∧ InA230223 q ∧ InA230223 r ∧ InA230223 s ∧ p + q + r + s = 2 * 3215 :=
  ⟨7, 31, 31, 6361, by norm_num, by norm_num, by norm_num, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, by norm_num⟩
private theorem exists_3216 : ∃ p q r s : ℕ, p ≤ q ∧ q ≤ r ∧ r ≤ s ∧ InA230223 p ∧ InA230223 q ∧ InA230223 r ∧ InA230223 s ∧ p + q + r + s = 2 * 3216 :=
  ⟨7, 7, 1697, 4721, by norm_num, by norm_num, by norm_num, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, by norm_num⟩
private theorem exists_3217 : ∃ p q r s : ℕ, p ≤ q ∧ q ≤ r ∧ r ≤ s ∧ InA230223 p ∧ InA230223 q ∧ InA230223 r ∧ InA230223 s ∧ p + q + r + s = 2 * 3217 :=
  ⟨7, 7, 59, 6361, by norm_num, by norm_num, by norm_num, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, by norm_num⟩
private theorem exists_3218 : ∃ p q r s : ℕ, p ≤ q ∧ q ≤ r ∧ r ≤ s ∧ InA230223 p ∧ InA230223 q ∧ InA230223 r ∧ InA230223 s ∧ p + q + r + s = 2 * 3218 :=
  ⟨7, 11, 1697, 4721, by norm_num, by norm_num, by norm_num, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, by norm_num⟩
private theorem exists_3219 : ∃ p q r s : ℕ, p ≤ q ∧ q ≤ r ∧ r ≤ s ∧ InA230223 p ∧ InA230223 q ∧ InA230223 r ∧ InA230223 s ∧ p + q + r + s = 2 * 3219 :=
  ⟨7, 11, 59, 6361, by norm_num, by norm_num, by norm_num, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, by norm_num⟩
private theorem exists_3220 : ∃ p q r s : ℕ, p ≤ q ∧ q ≤ r ∧ r ≤ s ∧ InA230223 p ∧ InA230223 q ∧ InA230223 r ∧ InA230223 s ∧ p + q + r + s = 2 * 3220 :=
  ⟨7, 7, 157, 6269, by norm_num, by norm_num, by norm_num, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, by norm_num⟩
private theorem exists_3221 : ∃ p q r s : ℕ, p ≤ q ∧ q ≤ r ∧ r ≤ s ∧ InA230223 p ∧ InA230223 q ∧ InA230223 r ∧ InA230223 s ∧ p + q + r + s = 2 * 3221 :=
  ⟨7, 7, 229, 6199, by norm_num, by norm_num, by norm_num, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, by norm_num⟩
private theorem exists_3222 : ∃ p q r s : ℕ, p ≤ q ∧ q ≤ r ∧ r ≤ s ∧ InA230223 p ∧ InA230223 q ∧ InA230223 r ∧ InA230223 s ∧ p + q + r + s = 2 * 3222 :=
  ⟨7, 7, 1031, 5399, by norm_num, by norm_num, by norm_num, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, by norm_num⟩
private theorem exists_3223 : ∃ p q r s : ℕ, p ≤ q ∧ q ≤ r ∧ r ≤ s ∧ InA230223 p ∧ InA230223 q ∧ InA230223 r ∧ InA230223 s ∧ p + q + r + s = 2 * 3223 :=
  ⟨7, 11, 229, 6199, by norm_num, by norm_num, by norm_num, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, by norm_num⟩
private theorem exists_3224 : ∃ p q r s : ℕ, p ≤ q ∧ q ≤ r ∧ r ≤ s ∧ InA230223 p ∧ InA230223 q ∧ InA230223 r ∧ InA230223 s ∧ p + q + r + s = 2 * 3224 :=
  ⟨7, 7, 787, 5647, by norm_num, by norm_num, by norm_num, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, by norm_num⟩
private theorem exists_3225 : ∃ p q r s : ℕ, p ≤ q ∧ q ≤ r ∧ r ≤ s ∧ InA230223 p ∧ InA230223 q ∧ InA230223 r ∧ InA230223 s ∧ p + q + r + s = 2 * 3225 :=
  ⟨7, 17, 157, 6269, by norm_num, by norm_num, by norm_num, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, by norm_num⟩
private theorem exists_3226 : ∃ p q r s : ℕ, p ≤ q ∧ q ≤ r ∧ r ≤ s ∧ InA230223 p ∧ InA230223 q ∧ InA230223 r ∧ InA230223 s ∧ p + q + r + s = 2 * 3226 :=
  ⟨7, 11, 787, 5647, by norm_num, by norm_num, by norm_num, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, by norm_num⟩
private theorem exists_3227 : ∃ p q r s : ℕ, p ≤ q ∧ q ≤ r ∧ r ≤ s ∧ InA230223 p ∧ InA230223 q ∧ InA230223 r ∧ InA230223 s ∧ p + q + r + s = 2 * 3227 :=
  ⟨7, 7, 79, 6361, by norm_num, by norm_num, by norm_num, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, by norm_num⟩
private theorem exists_3228 : ∃ p q r s : ℕ, p ≤ q ∧ q ≤ r ∧ r ≤ s ∧ InA230223 p ∧ InA230223 q ∧ InA230223 r ∧ InA230223 s ∧ p + q + r + s = 2 * 3228 :=
  ⟨7, 19, 1031, 5399, by norm_num, by norm_num, by norm_num, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, by norm_num⟩
private theorem exists_3229 : ∃ p q r s : ℕ, p ≤ q ∧ q ≤ r ∧ r ≤ s ∧ InA230223 p ∧ InA230223 q ∧ InA230223 r ∧ InA230223 s ∧ p + q + r + s = 2 * 3229 :=
  ⟨7, 11, 79, 6361, by norm_num, by norm_num, by norm_num, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, by norm_num⟩
private theorem exists_3230 : ∃ p q r s : ℕ, p ≤ q ∧ q ≤ r ∧ r ≤ s ∧ InA230223 p ∧ InA230223 q ∧ InA230223 r ∧ InA230223 s ∧ p + q + r + s = 2 * 3230 :=
  ⟨7, 19, 787, 5647, by norm_num, by norm_num, by norm_num, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, by norm_num⟩
private theorem exists_3231 : ∃ p q r s : ℕ, p ≤ q ∧ q ≤ r ∧ r ≤ s ∧ InA230223 p ∧ InA230223 q ∧ InA230223 r ∧ InA230223 s ∧ p + q + r + s = 2 * 3231 :=
  ⟨7, 37, 1697, 4721, by norm_num, by norm_num, by norm_num, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, by norm_num⟩
private theorem exists_3232 : ∃ p q r s : ℕ, p ≤ q ∧ q ≤ r ∧ r ≤ s ∧ InA230223 p ∧ InA230223 q ∧ InA230223 r ∧ InA230223 s ∧ p + q + r + s = 2 * 3232 :=
  ⟨7, 17, 79, 6361, by norm_num, by norm_num, by norm_num, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, by norm_num⟩
private theorem exists_3233 : ∃ p q r s : ℕ, p ≤ q ∧ q ≤ r ∧ r ≤ s ∧ InA230223 p ∧ InA230223 q ∧ InA230223 r ∧ InA230223 s ∧ p + q + r + s = 2 * 3233 :=
  ⟨7, 19, 79, 6361, by norm_num, by norm_num, by norm_num, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, by norm_num⟩
private theorem exists_3234 : ∃ p q r s : ℕ, p ≤ q ∧ q ≤ r ∧ r ≤ s ∧ InA230223 p ∧ InA230223 q ∧ InA230223 r ∧ InA230223 s ∧ p + q + r + s = 2 * 3234 :=
  ⟨7, 7, 1487, 4967, by norm_num, by norm_num, by norm_num, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, by norm_num⟩
private theorem exists_3235 : ∃ p q r s : ℕ, p ≤ q ∧ q ≤ r ∧ r ≤ s ∧ InA230223 p ∧ InA230223 q ∧ InA230223 r ∧ InA230223 s ∧ p + q + r + s = 2 * 3235 :=
  ⟨7, 37, 157, 6269, by norm_num, by norm_num, by norm_num, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, by norm_num⟩
private theorem exists_3236 : ∃ p q r s : ℕ, p ≤ q ∧ q ≤ r ∧ r ≤ s ∧ InA230223 p ∧ InA230223 q ∧ InA230223 r ∧ InA230223 s ∧ p + q + r + s = 2 * 3236 :=
  ⟨7, 11, 1487, 4967, by norm_num, by norm_num, by norm_num, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, by norm_num⟩
private theorem exists_3237 : ∃ p q r s : ℕ, p ≤ q ∧ q ≤ r ∧ r ≤ s ∧ InA230223 p ∧ InA230223 q ∧ InA230223 r ∧ InA230223 s ∧ p + q + r + s = 2 * 3237 :=
  ⟨7, 37, 1031, 5399, by norm_num, by norm_num, by norm_num, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, by norm_num⟩
private theorem exists_3238 : ∃ p q r s : ℕ, p ≤ q ∧ q ≤ r ∧ r ≤ s ∧ InA230223 p ∧ InA230223 q ∧ InA230223 r ∧ InA230223 s ∧ p + q + r + s = 2 * 3238 :=
  ⟨7, 229, 1601, 4639, by norm_num, by norm_num, by norm_num, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, by norm_num⟩
private theorem exists_3239 : ∃ p q r s : ℕ, p ≤ q ∧ q ≤ r ∧ r ≤ s ∧ InA230223 p ∧ InA230223 q ∧ InA230223 r ∧ InA230223 s ∧ p + q + r + s = 2 * 3239 :=
  ⟨7, 17, 1487, 4967, by norm_num, by norm_num, by norm_num, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, by norm_num⟩
private theorem exists_3240 : ∃ p q r s : ℕ, p ≤ q ∧ q ≤ r ∧ r ≤ s ∧ InA230223 p ∧ InA230223 q ∧ InA230223 r ∧ InA230223 s ∧ p + q + r + s = 2 * 3240 :=
  ⟨7, 19, 1487, 4967, by norm_num, by norm_num, by norm_num, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, by norm_num⟩
private theorem exists_3241 : ∃ p q r s : ℕ, p ≤ q ∧ q ≤ r ∧ r ≤ s ∧ InA230223 p ∧ InA230223 q ∧ InA230223 r ∧ InA230223 s ∧ p + q + r + s = 2 * 3241 :=
  ⟨7, 7, 107, 6361, by norm_num, by norm_num, by norm_num, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, by norm_num⟩
private theorem exists_3242 : ∃ p q r s : ℕ, p ≤ q ∧ q ≤ r ∧ r ≤ s ∧ InA230223 p ∧ InA230223 q ∧ InA230223 r ∧ InA230223 s ∧ p + q + r + s = 2 * 3242 :=
  ⟨7, 37, 79, 6361, by norm_num, by norm_num, by norm_num, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, by norm_num⟩
private theorem exists_3243 : ∃ p q r s : ℕ, p ≤ q ∧ q ≤ r ∧ r ≤ s ∧ InA230223 p ∧ InA230223 q ∧ InA230223 r ∧ InA230223 s ∧ p + q + r + s = 2 * 3243 :=
  ⟨7, 11, 107, 6361, by norm_num, by norm_num, by norm_num, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, by norm_num⟩
private theorem exists_3244 : ∃ p q r s : ℕ, p ≤ q ∧ q ≤ r ∧ r ≤ s ∧ InA230223 p ∧ InA230223 q ∧ InA230223 r ∧ InA230223 s ∧ p + q + r + s = 2 * 3244 :=
  ⟨7, 7, 1487, 4987, by norm_num, by norm_num, by norm_num, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, by norm_num⟩
private theorem exists_3245 : ∃ p q r s : ℕ, p ≤ q ∧ q ≤ r ∧ r ≤ s ∧ InA230223 p ∧ InA230223 q ∧ InA230223 r ∧ InA230223 s ∧ p + q + r + s = 2 * 3245 :=
  ⟨7, 107, 107, 6269, by norm_num, by norm_num, by norm_num, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, by norm_num⟩
private theorem exists_3246 : ∃ p q r s : ℕ, p ≤ q ∧ q ≤ r ∧ r ≤ s ∧ InA230223 p ∧ InA230223 q ∧ InA230223 r ∧ InA230223 s ∧ p + q + r + s = 2 * 3246 :=
  ⟨7, 7, 1181, 5297, by norm_num, by norm_num, by norm_num, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, by norm_num⟩
private theorem exists_3247 : ∃ p q r s : ℕ, p ≤ q ∧ q ≤ r ∧ r ≤ s ∧ InA230223 p ∧ InA230223 q ∧ InA230223 r ∧ InA230223 s ∧ p + q + r + s = 2 * 3247 :=
  ⟨7, 19, 107, 6361, by norm_num, by norm_num, by norm_num, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, by norm_num⟩
private theorem exists_3248 : ∃ p q r s : ℕ, p ≤ q ∧ q ≤ r ∧ r ≤ s ∧ InA230223 p ∧ InA230223 q ∧ InA230223 r ∧ InA230223 s ∧ p + q + r + s = 2 * 3248 :=
  ⟨7, 7, 2551, 3931, by norm_num, by norm_num, by norm_num, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, by norm_num⟩
private theorem exists_3249 : ∃ p q r s : ℕ, p ≤ q ∧ q ≤ r ∧ r ≤ s ∧ InA230223 p ∧ InA230223 q ∧ InA230223 r ∧ InA230223 s ∧ p + q + r + s = 2 * 3249 :=
  ⟨7, 17, 1487, 4987, by norm_num, by norm_num, by norm_num, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, by norm_num⟩
private theorem exists_3250 : ∃ p q r s : ℕ, p ≤ q ∧ q ≤ r ∧ r ≤ s ∧ InA230223 p ∧ InA230223 q ∧ InA230223 r ∧ InA230223 s ∧ p + q + r + s = 2 * 3250 :=
  ⟨7, 11, 2551, 3931, by norm_num, by norm_num, by norm_num, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, by norm_num⟩
private theorem exists_3251 : ∃ p q r s : ℕ, p ≤ q ∧ q ≤ r ∧ r ≤ s ∧ InA230223 p ∧ InA230223 q ∧ InA230223 r ∧ InA230223 s ∧ p + q + r + s = 2 * 3251 :=
  ⟨7, 17, 1181, 5297, by norm_num, by norm_num, by norm_num, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, by norm_num⟩
private theorem exists_3252 : ∃ p q r s : ℕ, p ≤ q ∧ q ≤ r ∧ r ≤ s ∧ InA230223 p ∧ InA230223 q ∧ InA230223 r ∧ InA230223 s ∧ p + q + r + s = 2 * 3252 :=
  ⟨7, 19, 1181, 5297, by norm_num, by norm_num, by norm_num, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, by norm_num⟩
private theorem exists_3253 : ∃ p q r s : ℕ, p ≤ q ∧ q ≤ r ∧ r ≤ s ∧ InA230223 p ∧ InA230223 q ∧ InA230223 r ∧ InA230223 s ∧ p + q + r + s = 2 * 3253 :=
  ⟨7, 7, 131, 6361, by norm_num, by norm_num, by norm_num, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, by norm_num⟩
private theorem exists_3254 : ∃ p q r s : ℕ, p ≤ q ∧ q ≤ r ∧ r ≤ s ∧ InA230223 p ∧ InA230223 q ∧ InA230223 r ∧ InA230223 s ∧ p + q + r + s = 2 * 3254 :=
  ⟨7, 19, 2551, 3931, by norm_num, by norm_num, by norm_num, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, by norm_num⟩
private theorem exists_3255 : ∃ p q r s : ℕ, p ≤ q ∧ q ≤ r ∧ r ≤ s ∧ InA230223 p ∧ InA230223 q ∧ InA230223 r ∧ InA230223 s ∧ p + q + r + s = 2 * 3255 :=
  ⟨7, 11, 131, 6361, by norm_num, by norm_num, by norm_num, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, by norm_num⟩
private theorem exists_3256 : ∃ p q r s : ℕ, p ≤ q ∧ q ≤ r ∧ r ≤ s ∧ InA230223 p ∧ InA230223 q ∧ InA230223 r ∧ InA230223 s ∧ p + q + r + s = 2 * 3256 :=
  ⟨7, 7, 229, 6269, by norm_num, by norm_num, by norm_num, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, by norm_num⟩
private theorem exists_3257 : ∃ p q r s : ℕ, p ≤ q ∧ q ≤ r ∧ r ≤ s ∧ InA230223 p ∧ InA230223 q ∧ InA230223 r ∧ InA230223 s ∧ p + q + r + s = 2 * 3257 :=
  ⟨7, 79, 229, 6199, by norm_num, by norm_num, by norm_num, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, by norm_num⟩
private theorem exists_3258 : ∃ p q r s : ℕ, p ≤ q ∧ q ≤ r ∧ r ≤ s ∧ InA230223 p ∧ InA230223 q ∧ InA230223 r ∧ InA230223 s ∧ p + q + r + s = 2 * 3258 :=
  ⟨7, 7, 3251, 3251, by norm_num, by norm_num, by norm_num, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, by norm_num⟩
private theorem exists_3259 : ∃ p q r s : ℕ, p ≤ q ∧ q ≤ r ∧ r ≤ s ∧ InA230223 p ∧ InA230223 q ∧ InA230223 r ∧ InA230223 s ∧ p + q + r + s = 2 * 3259 :=
  ⟨7, 19, 131, 6361, by norm_num, by norm_num, by norm_num, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, by norm_num⟩
private theorem exists_3260 : ∃ p q r s : ℕ, p ≤ q ∧ q ≤ r ∧ r ≤ s ∧ InA230223 p ∧ InA230223 q ∧ InA230223 r ∧ InA230223 s ∧ p + q + r + s = 2 * 3260 :=
  ⟨7, 11, 3251, 3251, by norm_num, by norm_num, by norm_num, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, by norm_num⟩
private theorem exists_3261 : ∃ p q r s : ℕ, p ≤ q ∧ q ≤ r ∧ r ≤ s ∧ InA230223 p ∧ InA230223 q ∧ InA230223 r ∧ InA230223 s ∧ p + q + r + s = 2 * 3261 :=
  ⟨7, 7, 1031, 5477, by norm_num, by norm_num, by norm_num, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, by norm_num⟩
private theorem exists_3262 : ∃ p q r s : ℕ, p ≤ q ∧ q ≤ r ∧ r ≤ s ∧ InA230223 p ∧ InA230223 q ∧ InA230223 r ∧ InA230223 s ∧ p + q + r + s = 2 * 3262 :=
  ⟨7, 7, 1601, 4909, by norm_num, by norm_num, by norm_num, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, by norm_num⟩
private theorem exists_3263 : ∃ p q r s : ℕ, p ≤ q ∧ q ≤ r ∧ r ≤ s ∧ InA230223 p ∧ InA230223 q ∧ InA230223 r ∧ InA230223 s ∧ p + q + r + s = 2 * 3263 :=
  ⟨7, 7, 151, 6361, by norm_num, by norm_num, by norm_num, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, by norm_num⟩
private theorem exists_3264 : ∃ p q r s : ℕ, p ≤ q ∧ q ≤ r ∧ r ≤ s ∧ InA230223 p ∧ InA230223 q ∧ InA230223 r ∧ InA230223 s ∧ p + q + r + s = 2 * 3264 :=
  ⟨7, 11, 1601, 4909, by norm_num, by norm_num, by norm_num, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, by norm_num⟩
private theorem exists_3265 : ∃ p q r s : ℕ, p ≤ q ∧ q ≤ r ∧ r ≤ s ∧ InA230223 p ∧ InA230223 q ∧ InA230223 r ∧ InA230223 s ∧ p + q + r + s = 2 * 3265 :=
  ⟨7, 7, 317, 6199, by norm_num, by norm_num, by norm_num, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, by norm_num⟩
private theorem exists_3266 : ∃ p q r s : ℕ, p ≤ q ∧ q ≤ r ∧ r ≤ s ∧ InA230223 p ∧ InA230223 q ∧ InA230223 r ∧ InA230223 s ∧ p + q + r + s = 2 * 3266 :=
  ⟨7, 7, 157, 6361, by norm_num, by norm_num, by norm_num, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, by norm_num⟩
private theorem exists_3267 : ∃ p q r s : ℕ, p ≤ q ∧ q ≤ r ∧ r ≤ s ∧ InA230223 p ∧ InA230223 q ∧ InA230223 r ∧ InA230223 s ∧ p + q + r + s = 2 * 3267 :=
  ⟨7, 11, 317, 6199, by norm_num, by norm_num, by norm_num, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, by norm_num⟩
private theorem exists_3268 : ∃ p q r s : ℕ, p ≤ q ∧ q ≤ r ∧ r ≤ s ∧ InA230223 p ∧ InA230223 q ∧ InA230223 r ∧ InA230223 s ∧ p + q + r + s = 2 * 3268 :=
  ⟨7, 11, 157, 6361, by norm_num, by norm_num, by norm_num, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, by norm_num⟩
private theorem exists_3269 : ∃ p q r s : ℕ, p ≤ q ∧ q ≤ r ∧ r ≤ s ∧ InA230223 p ∧ InA230223 q ∧ InA230223 r ∧ InA230223 s ∧ p + q + r + s = 2 * 3269 :=
  ⟨7, 19, 151, 6361, by norm_num, by norm_num, by norm_num, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, by norm_num⟩
private theorem exists_3270 : ∃ p q r s : ℕ, p ≤ q ∧ q ≤ r ∧ r ≤ s ∧ InA230223 p ∧ InA230223 q ∧ InA230223 r ∧ InA230223 s ∧ p + q + r + s = 2 * 3270 :=
  ⟨7, 17, 317, 6199, by norm_num, by norm_num, by norm_num, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, by norm_num⟩
private theorem exists_3271 : ∃ p q r s : ℕ, p ≤ q ∧ q ≤ r ∧ r ≤ s ∧ InA230223 p ∧ InA230223 q ∧ InA230223 r ∧ InA230223 s ∧ p + q + r + s = 2 * 3271 :=
  ⟨7, 17, 157, 6361, by norm_num, by norm_num, by norm_num, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, by norm_num⟩
private theorem exists_3272 : ∃ p q r s : ℕ, p ≤ q ∧ q ≤ r ∧ r ≤ s ∧ InA230223 p ∧ InA230223 q ∧ InA230223 r ∧ InA230223 s ∧ p + q + r + s = 2 * 3272 :=
  ⟨7, 19, 157, 6361, by norm_num, by norm_num, by norm_num, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, by norm_num⟩
private theorem exists_3273 : ∃ p q r s : ℕ, p ≤ q ∧ q ≤ r ∧ r ≤ s ∧ InA230223 p ∧ InA230223 q ∧ InA230223 r ∧ InA230223 s ∧ p + q + r + s = 2 * 3273 :=
  ⟨7, 31, 1031, 5477, by norm_num, by norm_num, by norm_num, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, by norm_num⟩
private theorem exists_3274 : ∃ p q r s : ℕ, p ≤ q ∧ q ≤ r ∧ r ≤ s ∧ InA230223 p ∧ InA230223 q ∧ InA230223 r ∧ InA230223 s ∧ p + q + r + s = 2 * 3274 :=
  ⟨7, 31, 1601, 4909, by norm_num, by norm_num, by norm_num, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, by norm_num⟩
private theorem exists_3275 : ∃ p q r s : ℕ, p ≤ q ∧ q ≤ r ∧ r ≤ s ∧ InA230223 p ∧ InA230223 q ∧ InA230223 r ∧ InA230223 s ∧ p + q + r + s = 2 * 3275 :=
  ⟨7, 31, 151, 6361, by norm_num, by norm_num, by norm_num, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, by norm_num⟩
private theorem exists_3276 : ∃ p q r s : ℕ, p ≤ q ∧ q ≤ r ∧ r ≤ s ∧ InA230223 p ∧ InA230223 q ∧ InA230223 r ∧ InA230223 s ∧ p + q + r + s = 2 * 3276 :=
  ⟨7, 37, 1031, 5477, by norm_num, by norm_num, by norm_num, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, by norm_num⟩
private theorem exists_3277 : ∃ p q r s : ℕ, p ≤ q ∧ q ≤ r ∧ r ≤ s ∧ InA230223 p ∧ InA230223 q ∧ InA230223 r ∧ InA230223 s ∧ p + q + r + s = 2 * 3277 :=
  ⟨7, 31, 317, 6199, by norm_num, by norm_num, by norm_num, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, by norm_num⟩
private theorem exists_3278 : ∃ p q r s : ℕ, p ≤ q ∧ q ≤ r ∧ r ≤ s ∧ InA230223 p ∧ InA230223 q ∧ InA230223 r ∧ InA230223 s ∧ p + q + r + s = 2 * 3278 :=
  ⟨7, 31, 157, 6361, by norm_num, by norm_num, by norm_num, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, by norm_num⟩
private theorem exists_3279 : ∃ p q r s : ℕ, p ≤ q ∧ q ≤ r ∧ r ≤ s ∧ InA230223 p ∧ InA230223 q ∧ InA230223 r ∧ InA230223 s ∧ p + q + r + s = 2 * 3279 :=
  ⟨7, 59, 131, 6361, by norm_num, by norm_num, by norm_num, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, by norm_num⟩
private theorem exists_3280 : ∃ p q r s : ℕ, p ≤ q ∧ q ≤ r ∧ r ≤ s ∧ InA230223 p ∧ InA230223 q ∧ InA230223 r ∧ InA230223 s ∧ p + q + r + s = 2 * 3280 :=
  ⟨7, 37, 317, 6199, by norm_num, by norm_num, by norm_num, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, by norm_num⟩
private theorem exists_3281 : ∃ p q r s : ℕ, p ≤ q ∧ q ≤ r ∧ r ≤ s ∧ InA230223 p ∧ InA230223 q ∧ InA230223 r ∧ InA230223 s ∧ p + q + r + s = 2 * 3281 :=
  ⟨7, 37, 157, 6361, by norm_num, by norm_num, by norm_num, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, by norm_num⟩
private theorem exists_3282 : ∃ p q r s : ℕ, p ≤ q ∧ q ≤ r ∧ r ≤ s ∧ InA230223 p ∧ InA230223 q ∧ InA230223 r ∧ InA230223 s ∧ p + q + r + s = 2 * 3282 :=
  ⟨7, 47, 1601, 4909, by norm_num, by norm_num, by norm_num, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, by norm_num⟩
private theorem exists_3283 : ∃ p q r s : ℕ, p ≤ q ∧ q ≤ r ∧ r ≤ s ∧ InA230223 p ∧ InA230223 q ∧ InA230223 r ∧ InA230223 s ∧ p + q + r + s = 2 * 3283 :=
  ⟨7, 47, 151, 6361, by norm_num, by norm_num, by norm_num, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, by norm_num⟩
private theorem exists_3284 : ∃ p q r s : ℕ, p ≤ q ∧ q ≤ r ∧ r ≤ s ∧ InA230223 p ∧ InA230223 q ∧ InA230223 r ∧ InA230223 s ∧ p + q + r + s = 2 * 3284 :=
  ⟨7, 59, 3251, 3251, by norm_num, by norm_num, by norm_num, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, by norm_num⟩
private theorem exists_3285 : ∃ p q r s : ℕ, p ≤ q ∧ q ≤ r ∧ r ≤ s ∧ InA230223 p ∧ InA230223 q ∧ InA230223 r ∧ InA230223 s ∧ p + q + r + s = 2 * 3285 :=
  ⟨7, 47, 317, 6199, by norm_num, by norm_num, by norm_num, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, by norm_num⟩
private theorem exists_3286 : ∃ p q r s : ℕ, p ≤ q ∧ q ≤ r ∧ r ≤ s ∧ InA230223 p ∧ InA230223 q ∧ InA230223 r ∧ InA230223 s ∧ p + q + r + s = 2 * 3286 :=
  ⟨7, 47, 157, 6361, by norm_num, by norm_num, by norm_num, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, by norm_num⟩
private theorem exists_3287 : ∃ p q r s : ℕ, p ≤ q ∧ q ≤ r ∧ r ≤ s ∧ InA230223 p ∧ InA230223 q ∧ InA230223 r ∧ InA230223 s ∧ p + q + r + s = 2 * 3287 :=
  ⟨7, 59, 1031, 5477, by norm_num, by norm_num, by norm_num, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, by norm_num⟩
private theorem exists_3288 : ∃ p q r s : ℕ, p ≤ q ∧ q ≤ r ∧ r ≤ s ∧ InA230223 p ∧ InA230223 q ∧ InA230223 r ∧ InA230223 s ∧ p + q + r + s = 2 * 3288 :=
  ⟨7, 59, 1601, 4909, by norm_num, by norm_num, by norm_num, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, by norm_num⟩
private theorem exists_3289 : ∃ p q r s : ℕ, p ≤ q ∧ q ≤ r ∧ r ≤ s ∧ InA230223 p ∧ InA230223 q ∧ InA230223 r ∧ InA230223 s ∧ p + q + r + s = 2 * 3289 :=
  ⟨7, 59, 151, 6361, by norm_num, by norm_num, by norm_num, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, by norm_num⟩
private theorem exists_3290 : ∃ p q r s : ℕ, p ≤ q ∧ q ≤ r ∧ r ≤ s ∧ InA230223 p ∧ InA230223 q ∧ InA230223 r ∧ InA230223 s ∧ p + q + r + s = 2 * 3290 :=
  ⟨7, 7, 367, 6199, by norm_num, by norm_num, by norm_num, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, by norm_num⟩
private theorem exists_3291 : ∃ p q r s : ℕ, p ≤ q ∧ q ≤ r ∧ r ≤ s ∧ InA230223 p ∧ InA230223 q ∧ InA230223 r ∧ InA230223 s ∧ p + q + r + s = 2 * 3291 :=
  ⟨7, 7, 1601, 4967, by norm_num, by norm_num, by norm_num, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, by norm_num⟩
private theorem exists_3292 : ∃ p q r s : ℕ, p ≤ q ∧ q ≤ r ∧ r ≤ s ∧ InA230223 p ∧ InA230223 q ∧ InA230223 r ∧ InA230223 s ∧ p + q + r + s = 2 * 3292 :=
  ⟨7, 11, 367, 6199, by norm_num, by norm_num, by norm_num, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, by norm_num⟩
private theorem exists_3293 : ∃ p q r s : ℕ, p ≤ q ∧ q ≤ r ∧ r ≤ s ∧ InA230223 p ∧ InA230223 q ∧ InA230223 r ∧ InA230223 s ∧ p + q + r + s = 2 * 3293 :=
  ⟨7, 11, 1601, 4967, by norm_num, by norm_num, by norm_num, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, by norm_num⟩
private theorem exists_3294 : ∃ p q r s : ℕ, p ≤ q ∧ q ≤ r ∧ r ≤ s ∧ InA230223 p ∧ InA230223 q ∧ InA230223 r ∧ InA230223 s ∧ p + q + r + s = 2 * 3294 :=
  ⟨7, 79, 3251, 3251, by norm_num, by norm_num, by norm_num, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, by norm_num⟩
private theorem exists_3295 : ∃ p q r s : ℕ, p ≤ q ∧ q ≤ r ∧ r ≤ s ∧ InA230223 p ∧ InA230223 q ∧ InA230223 r ∧ InA230223 s ∧ p + q + r + s = 2 * 3295 :=
  ⟨7, 17, 367, 6199, by norm_num, by norm_num, by norm_num, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, by norm_num⟩
private theorem exists_3296 : ∃ p q r s : ℕ, p ≤ q ∧ q ≤ r ∧ r ≤ s ∧ InA230223 p ∧ InA230223 q ∧ InA230223 r ∧ InA230223 s ∧ p + q + r + s = 2 * 3296 :=
  ⟨7, 17, 1601, 4967, by norm_num, by norm_num, by norm_num, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, by norm_num⟩
private theorem exists_3297 : ∃ p q r s : ℕ, p ≤ q ∧ q ≤ r ∧ r ≤ s ∧ InA230223 p ∧ InA230223 q ∧ InA230223 r ∧ InA230223 s ∧ p + q + r + s = 2 * 3297 :=
  ⟨7, 7, 1181, 5399, by norm_num, by norm_num, by norm_num, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, by norm_num⟩
private theorem exists_3298 : ∃ p q r s : ℕ, p ≤ q ∧ q ≤ r ∧ r ≤ s ∧ InA230223 p ∧ InA230223 q ∧ InA230223 r ∧ InA230223 s ∧ p + q + r + s = 2 * 3298 :=
  ⟨7, 79, 1601, 4909, by norm_num, by norm_num, by norm_num, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, by norm_num⟩
private theorem exists_3299 : ∃ p q r s : ℕ, p ≤ q ∧ q ≤ r ∧ r ≤ s ∧ InA230223 p ∧ InA230223 q ∧ InA230223 r ∧ InA230223 s ∧ p + q + r + s = 2 * 3299 :=
  ⟨7, 11, 1181, 5399, by norm_num, by norm_num, by norm_num, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, by norm_num⟩
private theorem exists_3300 : ∃ p q r s : ℕ, p ≤ q ∧ q ≤ r ∧ r ≤ s ∧ InA230223 p ∧ InA230223 q ∧ InA230223 r ∧ InA230223 s ∧ p + q + r + s = 2 * 3300 :=
  ⟨7, 7, 317, 6269, by norm_num, by norm_num, by norm_num, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩, by norm_num⟩

private theorem block_3151_3175 (n : ℕ) (hlo : 3151 ≤ n) (hhi : n ≤ 3175) :
    ∃ p q r s : ℕ, p ≤ q ∧ q ≤ r ∧ r ≤ s ∧ InA230223 p ∧ InA230223 q ∧ InA230223 r ∧ InA230223 s ∧ p + q + r + s = 2 * n := by
  interval_cases n
  · exact exists_3151
  · exact exists_3152
  · exact exists_3153
  · exact exists_3154
  · exact exists_3155
  · exact exists_3156
  · exact exists_3157
  · exact exists_3158
  · exact exists_3159
  · exact exists_3160
  · exact exists_3161
  · exact exists_3162
  · exact exists_3163
  · exact exists_3164
  · exact exists_3165
  · exact exists_3166
  · exact exists_3167
  · exact exists_3168
  · exact exists_3169
  · exact exists_3170
  · exact exists_3171
  · exact exists_3172
  · exact exists_3173
  · exact exists_3174
  · exact exists_3175
private theorem block_3176_3200 (n : ℕ) (hlo : 3176 ≤ n) (hhi : n ≤ 3200) :
    ∃ p q r s : ℕ, p ≤ q ∧ q ≤ r ∧ r ≤ s ∧ InA230223 p ∧ InA230223 q ∧ InA230223 r ∧ InA230223 s ∧ p + q + r + s = 2 * n := by
  interval_cases n
  · exact exists_3176
  · exact exists_3177
  · exact exists_3178
  · exact exists_3179
  · exact exists_3180
  · exact exists_3181
  · exact exists_3182
  · exact exists_3183
  · exact exists_3184
  · exact exists_3185
  · exact exists_3186
  · exact exists_3187
  · exact exists_3188
  · exact exists_3189
  · exact exists_3190
  · exact exists_3191
  · exact exists_3192
  · exact exists_3193
  · exact exists_3194
  · exact exists_3195
  · exact exists_3196
  · exact exists_3197
  · exact exists_3198
  · exact exists_3199
  · exact exists_3200
private theorem block_3201_3225 (n : ℕ) (hlo : 3201 ≤ n) (hhi : n ≤ 3225) :
    ∃ p q r s : ℕ, p ≤ q ∧ q ≤ r ∧ r ≤ s ∧ InA230223 p ∧ InA230223 q ∧ InA230223 r ∧ InA230223 s ∧ p + q + r + s = 2 * n := by
  interval_cases n
  · exact exists_3201
  · exact exists_3202
  · exact exists_3203
  · exact exists_3204
  · exact exists_3205
  · exact exists_3206
  · exact exists_3207
  · exact exists_3208
  · exact exists_3209
  · exact exists_3210
  · exact exists_3211
  · exact exists_3212
  · exact exists_3213
  · exact exists_3214
  · exact exists_3215
  · exact exists_3216
  · exact exists_3217
  · exact exists_3218
  · exact exists_3219
  · exact exists_3220
  · exact exists_3221
  · exact exists_3222
  · exact exists_3223
  · exact exists_3224
  · exact exists_3225
private theorem block_3226_3250 (n : ℕ) (hlo : 3226 ≤ n) (hhi : n ≤ 3250) :
    ∃ p q r s : ℕ, p ≤ q ∧ q ≤ r ∧ r ≤ s ∧ InA230223 p ∧ InA230223 q ∧ InA230223 r ∧ InA230223 s ∧ p + q + r + s = 2 * n := by
  interval_cases n
  · exact exists_3226
  · exact exists_3227
  · exact exists_3228
  · exact exists_3229
  · exact exists_3230
  · exact exists_3231
  · exact exists_3232
  · exact exists_3233
  · exact exists_3234
  · exact exists_3235
  · exact exists_3236
  · exact exists_3237
  · exact exists_3238
  · exact exists_3239
  · exact exists_3240
  · exact exists_3241
  · exact exists_3242
  · exact exists_3243
  · exact exists_3244
  · exact exists_3245
  · exact exists_3246
  · exact exists_3247
  · exact exists_3248
  · exact exists_3249
  · exact exists_3250
private theorem block_3251_3275 (n : ℕ) (hlo : 3251 ≤ n) (hhi : n ≤ 3275) :
    ∃ p q r s : ℕ, p ≤ q ∧ q ≤ r ∧ r ≤ s ∧ InA230223 p ∧ InA230223 q ∧ InA230223 r ∧ InA230223 s ∧ p + q + r + s = 2 * n := by
  interval_cases n
  · exact exists_3251
  · exact exists_3252
  · exact exists_3253
  · exact exists_3254
  · exact exists_3255
  · exact exists_3256
  · exact exists_3257
  · exact exists_3258
  · exact exists_3259
  · exact exists_3260
  · exact exists_3261
  · exact exists_3262
  · exact exists_3263
  · exact exists_3264
  · exact exists_3265
  · exact exists_3266
  · exact exists_3267
  · exact exists_3268
  · exact exists_3269
  · exact exists_3270
  · exact exists_3271
  · exact exists_3272
  · exact exists_3273
  · exact exists_3274
  · exact exists_3275
private theorem block_3276_3300 (n : ℕ) (hlo : 3276 ≤ n) (hhi : n ≤ 3300) :
    ∃ p q r s : ℕ, p ≤ q ∧ q ≤ r ∧ r ≤ s ∧ InA230223 p ∧ InA230223 q ∧ InA230223 r ∧ InA230223 s ∧ p + q + r + s = 2 * n := by
  interval_cases n
  · exact exists_3276
  · exact exists_3277
  · exact exists_3278
  · exact exists_3279
  · exact exists_3280
  · exact exists_3281
  · exact exists_3282
  · exact exists_3283
  · exact exists_3284
  · exact exists_3285
  · exact exists_3286
  · exact exists_3287
  · exact exists_3288
  · exact exists_3289
  · exact exists_3290
  · exact exists_3291
  · exact exists_3292
  · exact exists_3293
  · exact exists_3294
  · exact exists_3295
  · exact exists_3296
  · exact exists_3297
  · exact exists_3298
  · exact exists_3299
  · exact exists_3300

private theorem of_range (n : ℕ) (hlo : 3151 ≤ n) (hN : n ≤ 3300) :
    ∃ p q r s : ℕ, p ≤ q ∧ q ≤ r ∧ r ≤ s ∧ InA230223 p ∧ InA230223 q ∧ InA230223 r ∧ InA230223 s ∧ p + q + r + s = 2 * n := by
  rcases Nat.lt_or_ge n 3176 with h3176 | h3176
  · exact block_3151_3175 n hlo (Nat.lt_succ_iff.mp h3176)
  rcases Nat.lt_or_ge n 3201 with h3201 | h3201
  · exact block_3176_3200 n h3176 (Nat.lt_succ_iff.mp h3201)
  rcases Nat.lt_or_ge n 3226 with h3226 | h3226
  · exact block_3201_3225 n h3201 (Nat.lt_succ_iff.mp h3226)
  rcases Nat.lt_or_ge n 3251 with h3251 | h3251
  · exact block_3226_3250 n h3226 (Nat.lt_succ_iff.mp h3251)
  rcases Nat.lt_or_ge n 3276 with h3276 | h3276
  · exact block_3251_3275 n h3251 (Nat.lt_succ_iff.mp h3276)
  exact block_3276_3300 n h3276 hN

def H1 : Prop := ∀ n : ℕ, 3150 < n → n ≤ 3300 → ∃ p q r s : ℕ, p ≤ q ∧ q ≤ r ∧ r ≤ s ∧ InA230223 p ∧ InA230223 q ∧ InA230223 r ∧ InA230223 s ∧ p + q + r + s = 2 * n

def H2 : Prop := ∀ n : ℕ, 3300 < n → ∃ p q r s : ℕ, p ≤ q ∧ q ≤ r ∧ r ≤ s ∧ InA230223 p ∧ InA230223 q ∧ InA230223 r ∧ InA230223 s ∧ p + q + r + s = 2 * n

theorem H1_holds : H1 := by
  intro n hlo hhi
  have hl : 3151 ≤ n := by omega
  exact of_range n hl hhi

theorem main : H1 → H2 → OMA.R_oeis_a230224_R1_H2_R1.H2 := by
  intro h1 h2 n hlo
  by_cases hle : n ≤ 3300
  · exact h1 n hlo hle
  · exact h2 n (by omega)

end OMA.R_oeis_a230224_R1_H2_R1_H2_R1

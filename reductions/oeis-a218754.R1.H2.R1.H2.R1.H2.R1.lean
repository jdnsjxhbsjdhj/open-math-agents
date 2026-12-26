import OMAReductions.R_oeis_a218754_R1_H2_R1_H2_R1
import Mathlib

/-! Threshold split for H2 of oeis-a218754.R1.H2.R1.H2.R1 at n = 3450 (cases in [3301, 3450]). -/

namespace OMA.R_oeis_a218754_R1_H2_R1_H2_R1_H2_R1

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

private theorem exists_3301 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 3301 = p + OMA.S_oeis_a218754.c 3301 * q ∧ 2 * q ≤ 3301 ∧ (p ^ 2 + 3 * p * q + q ^ 2).Prime :=
  by exact ⟨2903, 199, (by norm_num), by norm_num, by decide, by norm_num, (lucas_prime 10200101 3 [2, 2, 5, 5, 102001] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩) (by decide))⟩
private theorem exists_3302 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 3302 = p + OMA.S_oeis_a218754.c 3302 * q ∧ 2 * q ≤ 3302 ∧ (p ^ 2 + 3 * p * q + q ^ 2).Prime :=
  by exact ⟨3259, 43, (by norm_num), by norm_num, by decide, by norm_num, (lucas_prime 11043341 2 [2, 2, 5, 7, 11, 71, 101] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩)⟩) (by decide))⟩
private theorem exists_3303 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 3303 = p + OMA.S_oeis_a218754.c 3303 * q ∧ 2 * q ≤ 3303 ∧ (p ^ 2 + 3 * p * q + q ^ 2).Prime :=
  by exact ⟨3299, 2, (by norm_num), by norm_num, by decide, by norm_num, (lucas_prime 10903199 13 [2, 5451599] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩) (by decide))⟩
private theorem exists_3304 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 3304 = p + OMA.S_oeis_a218754.c 3304 * q ∧ 2 * q ≤ 3304 ∧ (p ^ 2 + 3 * p * q + q ^ 2).Prime :=
  by exact ⟨3221, 83, (by norm_num), by norm_num, by decide, by norm_num, (lucas_prime 11183759 11 [2, 173, 32323] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩) (by decide))⟩
private theorem exists_3305 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 3305 = p + OMA.S_oeis_a218754.c 3305 * q ∧ 2 * q ≤ 3305 ∧ (p ^ 2 + 3 * p * q + q ^ 2).Prime :=
  by exact ⟨2467, 419, (by norm_num), by norm_num, by decide, by norm_num, (lucas_prime 9362669 2 [2, 2, 7, 19, 17599] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩) (by decide))⟩
private theorem exists_3306 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 3306 = p + OMA.S_oeis_a218754.c 3306 * q ∧ 2 * q ≤ 3306 ∧ (p ^ 2 + 3 * p * q + q ^ 2).Prime :=
  by exact ⟨3299, 7, (by norm_num), by norm_num, by decide, by norm_num, (lucas_prime 10952729 3 [2, 2, 2, 463, 2957] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩) (by decide))⟩
private theorem exists_3307 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 3307 = p + OMA.S_oeis_a218754.c 3307 * q ∧ 2 * q ≤ 3307 ∧ (p ^ 2 + 3 * p * q + q ^ 2).Prime :=
  by exact ⟨2753, 277, (by norm_num), by norm_num, by decide, by norm_num, (lucas_prime 9943481 3 [2, 2, 2, 5, 248587] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩) (by decide))⟩
private theorem exists_3308 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 3308 = p + OMA.S_oeis_a218754.c 3308 * q ∧ 2 * q ≤ 3308 ∧ (p ^ 2 + 3 * p * q + q ^ 2).Prime :=
  by exact ⟨3037, 271, (by norm_num), by norm_num, by decide, by norm_num, (lucas_prime 11765891 6 [2, 5, 1176589] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩) (by decide))⟩
private theorem exists_3309 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 3309 = p + OMA.S_oeis_a218754.c 3309 * q ∧ 2 * q ≤ 3309 ∧ (p ^ 2 + 3 * p * q + q ^ 2).Prime :=
  by exact ⟨2851, 229, (by norm_num), by norm_num, by decide, by norm_num, (lucas_prime 10139279 13 [2, 5069639] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩) (by decide))⟩
private theorem exists_3310 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 3310 = p + OMA.S_oeis_a218754.c 3310 * q ∧ 2 * q ≤ 3310 ∧ (p ^ 2 + 3 * p * q + q ^ 2).Prime :=
  by exact ⟨3299, 11, (by norm_num), by norm_num, by decide, by norm_num, (lucas_prime 10992389 2 [2, 2, 11, 249827] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩) (by decide))⟩
private theorem exists_3311 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 3311 = p + OMA.S_oeis_a218754.c 3311 * q ∧ 2 * q ≤ 3311 ∧ (p ^ 2 + 3 * p * q + q ^ 2).Prime :=
  by exact ⟨3229, 41, (by norm_num), by norm_num, by decide, by norm_num, (lucas_prime 10825289 3 [2, 2, 2, 19, 229, 311] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩) (by decide))⟩
private theorem exists_3312 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 3312 = p + OMA.S_oeis_a218754.c 3312 * q ∧ 2 * q ≤ 3312 ∧ (p ^ 2 + 3 * p * q + q ^ 2).Prime :=
  by exact ⟨3229, 83, (by norm_num), by norm_num, by decide, by norm_num, (lucas_prime 11237351 11 [2, 5, 5, 379, 593] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩) (by decide))⟩
private theorem exists_3313 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 3313 = p + OMA.S_oeis_a218754.c 3313 * q ∧ 2 * q ≤ 3313 ∧ (p ^ 2 + 3 * p * q + q ^ 2).Prime :=
  by exact ⟨3299, 7, (by norm_num), by norm_num, by decide, by norm_num, (lucas_prime 10952729 3 [2, 2, 2, 463, 2957] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩) (by decide))⟩
private theorem exists_3314 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 3314 = p + OMA.S_oeis_a218754.c 3314 * q ∧ 2 * q ≤ 3314 ∧ (p ^ 2 + 3 * p * q + q ^ 2).Prime :=
  by exact ⟨3253, 61, (by norm_num), by norm_num, by decide, by norm_num, (lucas_prime 11181029 2 [2, 2, 41, 79, 863] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩) (by decide))⟩
private theorem exists_3315 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 3315 = p + OMA.S_oeis_a218754.c 3315 * q ∧ 2 * q ≤ 3315 ∧ (p ^ 2 + 3 * p * q + q ^ 2).Prime :=
  by exact ⟨3257, 29, (by norm_num), by norm_num, by decide, by norm_num, (lucas_prime 10892249 3 [2, 2, 2, 23, 59197] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩) (by decide))⟩
private theorem exists_3316 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 3316 = p + OMA.S_oeis_a218754.c 3316 * q ∧ 2 * q ≤ 3316 ∧ (p ^ 2 + 3 * p * q + q ^ 2).Prime :=
  by exact ⟨3257, 59, (by norm_num), by norm_num, by decide, by norm_num, (lucas_prime 11188019 2 [2, 5594009] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩) (by decide))⟩
private theorem exists_3317 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 3317 = p + OMA.S_oeis_a218754.c 3317 * q ∧ 2 * q ≤ 3317 ∧ (p ^ 2 + 3 * p * q + q ^ 2).Prime :=
  by exact ⟨2083, 617, (by norm_num), by norm_num, by decide, by norm_num, (lucas_prime 8575211 6 [2, 5, 7, 122503] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩) (by decide))⟩
private theorem exists_3318 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 3318 = p + OMA.S_oeis_a218754.c 3318 * q ∧ 2 * q ≤ 3318 ∧ (p ^ 2 + 3 * p * q + q ^ 2).Prime :=
  by exact ⟨3221, 97, (by norm_num), by norm_num, by decide, by norm_num, (lucas_prime 11321561 3 [2, 2, 2, 5, 349, 811] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩) (by decide))⟩
private theorem exists_3319 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 3319 = p + OMA.S_oeis_a218754.c 3319 * q ∧ 2 * q ≤ 3319 ∧ (p ^ 2 + 3 * p * q + q ^ 2).Prime :=
  by exact ⟨2861, 229, (by norm_num), by norm_num, by decide, by norm_num, (lucas_prime 10203269 2 [2, 2, 37, 71, 971] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩) (by decide))⟩
private theorem exists_3320 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 3320 = p + OMA.S_oeis_a218754.c 3320 * q ∧ 2 * q ≤ 3320 ∧ (p ^ 2 + 3 * p * q + q ^ 2).Prime :=
  by exact ⟨3313, 7, (by norm_num), by norm_num, by decide, by norm_num, (lucas_prime 11045591 7 [2, 5, 1104559] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩) (by decide))⟩
private theorem exists_3321 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 3321 = p + OMA.S_oeis_a218754.c 3321 * q ∧ 2 * q ≤ 3321 ∧ (p ^ 2 + 3 * p * q + q ^ 2).Prime :=
  by exact ⟨3299, 11, (by norm_num), by norm_num, by decide, by norm_num, (lucas_prime 10992389 2 [2, 2, 11, 249827] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩) (by decide))⟩
private theorem exists_3322 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 3322 = p + OMA.S_oeis_a218754.c 3322 * q ∧ 2 * q ≤ 3322 ∧ (p ^ 2 + 3 * p * q + q ^ 2).Prime :=
  by exact ⟨3209, 113, (by norm_num), by norm_num, by decide, by norm_num, (lucas_prime 11398301 2 [2, 2, 5, 5, 113983] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩) (by decide))⟩
private theorem exists_3323 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 3323 = p + OMA.S_oeis_a218754.c 3323 * q ∧ 2 * q ≤ 3323 ∧ (p ^ 2 + 3 * p * q + q ^ 2).Prime :=
  by exact ⟨3319, 2, (by norm_num), by norm_num, by decide, by norm_num, (lucas_prime 11035679 7 [2, 5517839] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩) (by decide))⟩
private theorem exists_3324 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 3324 = p + OMA.S_oeis_a218754.c 3324 * q ∧ 2 * q ≤ 3324 ∧ (p ^ 2 + 3 * p * q + q ^ 2).Prime :=
  by exact ⟨3271, 53, (by norm_num), by norm_num, by decide, by norm_num, (lucas_prime 11222339 2 [2, 5611169] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩) (by decide))⟩
private theorem exists_3325 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 3325 = p + OMA.S_oeis_a218754.c 3325 * q ∧ 2 * q ≤ 3325 ∧ (p ^ 2 + 3 * p * q + q ^ 2).Prime :=
  by exact ⟨3203, 61, (by norm_num), by norm_num, by decide, by norm_num, (lucas_prime 10849079 13 [2, 373, 14543] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩) (by decide))⟩
private theorem exists_3326 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 3326 = p + OMA.S_oeis_a218754.c 3326 * q ∧ 2 * q ≤ 3326 ∧ (p ^ 2 + 3 * p * q + q ^ 2).Prime :=
  by exact ⟨3307, 19, (by norm_num), by norm_num, by decide, by norm_num, (lucas_prime 11125109 2 [2, 2, 19, 146383] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩) (by decide))⟩
private theorem exists_3327 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 3327 = p + OMA.S_oeis_a218754.c 3327 * q ∧ 2 * q ≤ 3327 ∧ (p ^ 2 + 3 * p * q + q ^ 2).Prime :=
  by exact ⟨3313, 7, (by norm_num), by norm_num, by decide, by norm_num, (lucas_prime 11045591 7 [2, 5, 1104559] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩) (by decide))⟩
private theorem exists_3328 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 3328 = p + OMA.S_oeis_a218754.c 3328 * q ∧ 2 * q ≤ 3328 ∧ (p ^ 2 + 3 * p * q + q ^ 2).Prime :=
  by exact ⟨3011, 317, (by norm_num), by norm_num, by decide, by norm_num, (lucas_prime 12030071 14 [2, 5, 13, 29, 3191] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩) (by decide))⟩
private theorem exists_3329 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 3329 = p + OMA.S_oeis_a218754.c 3329 * q ∧ 2 * q ≤ 3329 ∧ (p ^ 2 + 3 * p * q + q ^ 2).Prime :=
  by exact ⟨3271, 29, (by norm_num), by norm_num, by decide, by norm_num, (lucas_prime 10984859 2 [2, 1289, 4261] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩) (by decide))⟩
private theorem exists_3330 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 3330 = p + OMA.S_oeis_a218754.c 3330 * q ∧ 2 * q ≤ 3330 ∧ (p ^ 2 + 3 * p * q + q ^ 2).Prime :=
  by exact ⟨3323, 7, (by norm_num), by norm_num, by decide, by norm_num, (lucas_prime 11112161 3 [2, 2, 2, 2, 2, 5, 199, 349] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩) (by decide))⟩
private theorem exists_3331 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 3331 = p + OMA.S_oeis_a218754.c 3331 * q ∧ 2 * q ≤ 3331 ∧ (p ^ 2 + 3 * p * q + q ^ 2).Prime :=
  by exact ⟨2129, 601, (by norm_num), by norm_num, by decide, by norm_num, (lucas_prime 8732429 2 [2, 2, 2183107] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩) (by decide))⟩
private theorem exists_3332 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 3332 = p + OMA.S_oeis_a218754.c 3332 * q ∧ 2 * q ≤ 3332 ∧ (p ^ 2 + 3 * p * q + q ^ 2).Prime :=
  by exact ⟨3313, 19, (by norm_num), by norm_num, by decide, by norm_num, (lucas_prime 11165171 2 [2, 5, 907, 1231] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩) (by decide))⟩
private theorem exists_3333 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 3333 = p + OMA.S_oeis_a218754.c 3333 * q ∧ 2 * q ≤ 3333 ∧ (p ^ 2 + 3 * p * q + q ^ 2).Prime :=
  by exact ⟨3329, 2, (by norm_num), by norm_num, by decide, by norm_num, (lucas_prime 11102219 2 [2, 5551109] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩) (by decide))⟩
private theorem exists_3334 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 3334 = p + OMA.S_oeis_a218754.c 3334 * q ∧ 2 * q ≤ 3334 ∧ (p ^ 2 + 3 * p * q + q ^ 2).Prime :=
  by exact ⟨3331, 3, (by norm_num), by norm_num, by decide, by norm_num, (lucas_prime 11125549 2 [2, 2, 3, 3, 7, 7, 7, 17, 53] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩) (by decide))⟩
private theorem exists_3335 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 3335 = p + OMA.S_oeis_a218754.c 3335 * q ∧ 2 * q ≤ 3335 ∧ (p ^ 2 + 3 * p * q + q ^ 2).Prime :=
  by exact ⟨3253, 41, (by norm_num), by norm_num, by decide, by norm_num, (lucas_prime 10983809 3 [2, 2, 2, 2, 2, 2, 2, 11, 29, 269] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩) (by decide))⟩
private theorem exists_3336 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 3336 = p + OMA.S_oeis_a218754.c 3336 * q ∧ 2 * q ≤ 3336 ∧ (p ^ 2 + 3 * p * q + q ^ 2).Prime :=
  by exact ⟨3331, 5, (by norm_num), by norm_num, by decide, by norm_num, (lucas_prime 11145551 7 [2, 5, 5, 13, 13, 1319] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩) (by decide))⟩
private theorem exists_3337 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 3337 = p + OMA.S_oeis_a218754.c 3337 * q ∧ 2 * q ≤ 3337 ∧ (p ^ 2 + 3 * p * q + q ^ 2).Prime :=
  by exact ⟨3331, 3, (by norm_num), by norm_num, by decide, by norm_num, (lucas_prime 11125549 2 [2, 2, 3, 3, 7, 7, 7, 17, 53] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩) (by decide))⟩
private theorem exists_3338 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 3338 = p + OMA.S_oeis_a218754.c 3338 * q ∧ 2 * q ≤ 3338 ∧ (p ^ 2 + 3 * p * q + q ^ 2).Prime :=
  by exact ⟨3061, 277, (by norm_num), by norm_num, by decide, by norm_num, (lucas_prime 11990141 2 [2, 2, 5, 19, 139, 227] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩) (by decide))⟩
private theorem exists_3339 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 3339 = p + OMA.S_oeis_a218754.c 3339 * q ∧ 2 * q ≤ 3339 ∧ (p ^ 2 + 3 * p * q + q ^ 2).Prime :=
  by exact ⟨3301, 19, (by norm_num), by norm_num, by decide, by norm_num, (lucas_prime 11085119 11 [2, 11, 503869] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩) (by decide))⟩
private theorem exists_3340 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 3340 = p + OMA.S_oeis_a218754.c 3340 * q ∧ 2 * q ≤ 3340 ∧ (p ^ 2 + 3 * p * q + q ^ 2).Prime :=
  by exact ⟨3299, 41, (by norm_num), by norm_num, by decide, by norm_num, (lucas_prime 11290859 2 [2, 197, 28657] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩) (by decide))⟩
private theorem exists_3341 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 3341 = p + OMA.S_oeis_a218754.c 3341 * q ∧ 2 * q ≤ 3341 ∧ (p ^ 2 + 3 * p * q + q ^ 2).Prime :=
  by exact ⟨3331, 5, (by norm_num), by norm_num, by decide, by norm_num, (lucas_prime 11145551 7 [2, 5, 5, 13, 13, 1319] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩) (by decide))⟩
private theorem exists_3342 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 3342 = p + OMA.S_oeis_a218754.c 3342 * q ∧ 2 * q ≤ 3342 ∧ (p ^ 2 + 3 * p * q + q ^ 2).Prime :=
  by exact ⟨3253, 89, (by norm_num), by norm_num, by decide, by norm_num, (lucas_prime 11458481 3 [2, 2, 2, 2, 5, 11, 29, 449] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩) (by decide))⟩
private theorem exists_3343 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 3343 = p + OMA.S_oeis_a218754.c 3343 * q ∧ 2 * q ≤ 3343 ∧ (p ^ 2 + 3 * p * q + q ^ 2).Prime :=
  by exact ⟨3329, 7, (by norm_num), by norm_num, by decide, by norm_num, (lucas_prime 11152199 7 [2, 5576099] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩) (by decide))⟩
private theorem exists_3344 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 3344 = p + OMA.S_oeis_a218754.c 3344 * q ∧ 2 * q ≤ 3344 ∧ (p ^ 2 + 3 * p * q + q ^ 2).Prime :=
  by exact ⟨3271, 73, (by norm_num), by norm_num, by decide, by norm_num, (lucas_prime 11421119 13 [2, 503, 11353] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩) (by decide))⟩
private theorem exists_3345 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 3345 = p + OMA.S_oeis_a218754.c 3345 * q ∧ 2 * q ≤ 3345 ∧ (p ^ 2 + 3 * p * q + q ^ 2).Prime :=
  by exact ⟨3307, 19, (by norm_num), by norm_num, by decide, by norm_num, (lucas_prime 11125109 2 [2, 2, 19, 146383] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩) (by decide))⟩
private theorem exists_3346 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 3346 = p + OMA.S_oeis_a218754.c 3346 * q ∧ 2 * q ≤ 3346 ∧ (p ^ 2 + 3 * p * q + q ^ 2).Prime :=
  by exact ⟨3299, 47, (by norm_num), by norm_num, by decide, by norm_num, (lucas_prime 11350769 3 [2, 2, 2, 2, 11, 11, 11, 13, 41] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩) (by decide))⟩
private theorem exists_3347 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 3347 = p + OMA.S_oeis_a218754.c 3347 * q ∧ 2 * q ≤ 3347 ∧ (p ^ 2 + 3 * p * q + q ^ 2).Prime :=
  by exact ⟨3313, 17, (by norm_num), by norm_num, by decide, by norm_num, (lucas_prime 11145221 2 [2, 2, 5, 557261] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩) (by decide))⟩
private theorem exists_3348 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 3348 = p + OMA.S_oeis_a218754.c 3348 * q ∧ 2 * q ≤ 3348 ∧ (p ^ 2 + 3 * p * q + q ^ 2).Prime :=
  by exact ⟨3331, 17, (by norm_num), by norm_num, by decide, by norm_num, (lucas_prime 11265731 2 [2, 5, 7, 17, 9467] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩) (by decide))⟩
private theorem exists_3349 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 3349 = p + OMA.S_oeis_a218754.c 3349 * q ∧ 2 * q ≤ 3349 ∧ (p ^ 2 + 3 * p * q + q ^ 2).Prime :=
  by exact ⟨2591, 379, (by norm_num), by norm_num, by decide, by norm_num, (lucas_prime 9802889 3 [2, 2, 2, 1225361] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩) (by decide))⟩
private theorem exists_3350 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 3350 = p + OMA.S_oeis_a218754.c 3350 * q ∧ 2 * q ≤ 3350 ∧ (p ^ 2 + 3 * p * q + q ^ 2).Prime :=
  by exact ⟨3307, 43, (by norm_num), by norm_num, by decide, by norm_num, (lucas_prime 11364701 2 [2, 2, 5, 5, 113647] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩) (by decide))⟩
private theorem exists_3351 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 3351 = p + OMA.S_oeis_a218754.c 3351 * q ∧ 2 * q ≤ 3351 ∧ (p ^ 2 + 3 * p * q + q ^ 2).Prime :=
  by exact ⟨3313, 19, (by norm_num), by norm_num, by decide, by norm_num, (lucas_prime 11165171 2 [2, 5, 907, 1231] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩) (by decide))⟩
private theorem exists_3352 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 3352 = p + OMA.S_oeis_a218754.c 3352 * q ∧ 2 * q ≤ 3352 ∧ (p ^ 2 + 3 * p * q + q ^ 2).Prime :=
  by exact ⟨3347, 5, (by norm_num), by norm_num, by decide, by norm_num, (lucas_prime 11252639 13 [2, 29, 131, 1481] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩) (by decide))⟩
private theorem exists_3353 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 3353 = p + OMA.S_oeis_a218754.c 3353 * q ∧ 2 * q ≤ 3353 ∧ (p ^ 2 + 3 * p * q + q ^ 2).Prime :=
  by exact ⟨3259, 47, (by norm_num), by norm_num, by decide, by norm_num, (lucas_prime 11082809 6 [2, 2, 2, 11, 125941] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩) (by decide))⟩
private theorem exists_3354 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 3354 = p + OMA.S_oeis_a218754.c 3354 * q ∧ 2 * q ≤ 3354 ∧ (p ^ 2 + 3 * p * q + q ^ 2).Prime :=
  by exact ⟨3331, 23, (by norm_num), by norm_num, by decide, by norm_num, (lucas_prime 11325929 3 [2, 2, 2, 1415741] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩) (by decide))⟩
private theorem exists_3355 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 3355 = p + OMA.S_oeis_a218754.c 3355 * q ∧ 2 * q ≤ 3355 ∧ (p ^ 2 + 3 * p * q + q ^ 2).Prime :=
  by exact ⟨3221, 67, (by norm_num), by norm_num, by decide, by norm_num, (lucas_prime 11026751 7 [2, 5, 5, 5, 7, 6301] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩) (by decide))⟩
private theorem exists_3356 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 3356 = p + OMA.S_oeis_a218754.c 3356 * q ∧ 2 * q ≤ 3356 ∧ (p ^ 2 + 3 * p * q + q ^ 2).Prime :=
  by exact ⟨2749, 607, (by norm_num), by norm_num, by decide, by norm_num, (lucas_prime 12931379 2 [2, 107, 60427] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩) (by decide))⟩
private theorem exists_3357 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 3357 = p + OMA.S_oeis_a218754.c 3357 * q ∧ 2 * q ≤ 3357 ∧ (p ^ 2 + 3 * p * q + q ^ 2).Prime :=
  by exact ⟨3347, 5, (by norm_num), by norm_num, by decide, by norm_num, (lucas_prime 11252639 13 [2, 29, 131, 1481] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩) (by decide))⟩
private theorem exists_3358 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 3358 = p + OMA.S_oeis_a218754.c 3358 * q ∧ 2 * q ≤ 3358 ∧ (p ^ 2 + 3 * p * q + q ^ 2).Prime :=
  by exact ⟨3347, 11, (by norm_num), by norm_num, by decide, by norm_num, (lucas_prime 11312981 2 [2, 2, 5, 7, 19, 4253] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩) (by decide))⟩
private theorem exists_3359 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 3359 = p + OMA.S_oeis_a218754.c 3359 * q ∧ 2 * q ≤ 3359 ∧ (p ^ 2 + 3 * p * q + q ^ 2).Prime :=
  by exact ⟨3217, 71, (by norm_num), by norm_num, by decide, by norm_num, (lucas_prime 11039351 7 [2, 5, 5, 7, 31541] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩) (by decide))⟩
private theorem exists_3360 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 3360 = p + OMA.S_oeis_a218754.c 3360 * q ∧ 2 * q ≤ 3360 ∧ (p ^ 2 + 3 * p * q + q ^ 2).Prime :=
  by exact ⟨3347, 13, (by norm_num), by norm_num, by decide, by norm_num, (lucas_prime 11333111 11 [2, 5, 47, 24113] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩) (by decide))⟩
private theorem exists_3361 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 3361 = p + OMA.S_oeis_a218754.c 3361 * q ∧ 2 * q ≤ 3361 ∧ (p ^ 2 + 3 * p * q + q ^ 2).Prime :=
  by exact ⟨2879, 241, (by norm_num), by norm_num, by decide, by norm_num, (lucas_prime 10428239 17 [2, 5214119] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩) (by decide))⟩
private theorem exists_3362 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 3362 = p + OMA.S_oeis_a218754.c 3362 * q ∧ 2 * q ≤ 3362 ∧ (p ^ 2 + 3 * p * q + q ^ 2).Prime :=
  by exact ⟨3343, 19, (by norm_num), by norm_num, by decide, by norm_num, (lucas_prime 11366561 6 [2, 2, 2, 2, 2, 5, 19, 3739] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩) (by decide))⟩
private theorem exists_3363 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 3363 = p + OMA.S_oeis_a218754.c 3363 * q ∧ 2 * q ≤ 3363 ∧ (p ^ 2 + 3 * p * q + q ^ 2).Prime :=
  by exact ⟨3217, 73, (by norm_num), by norm_num, by decide, by norm_num, (lucas_prime 11058941 2 [2, 2, 5, 31, 17837] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩) (by decide))⟩
private theorem exists_3364 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 3364 = p + OMA.S_oeis_a218754.c 3364 * q ∧ 2 * q ≤ 3364 ∧ (p ^ 2 + 3 * p * q + q ^ 2).Prime :=
  by exact ⟨2963, 401, (by norm_num), by norm_num, by decide, by norm_num, (lucas_prime 12504659 2 [2, 43, 97, 1499] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩) (by decide))⟩
private theorem exists_3365 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 3365 = p + OMA.S_oeis_a218754.c 3365 * q ∧ 2 * q ≤ 3365 ∧ (p ^ 2 + 3 * p * q + q ^ 2).Prime :=
  by exact ⟨3361, 2, (by norm_num), by norm_num, by decide, by norm_num, (lucas_prime 11316491 6 [2, 5, 653, 1733] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩) (by decide))⟩
private theorem exists_3366 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 3366 = p + OMA.S_oeis_a218754.c 3366 * q ∧ 2 * q ≤ 3366 ∧ (p ^ 2 + 3 * p * q + q ^ 2).Prime :=
  by exact ⟨3329, 37, (by norm_num), by norm_num, by decide, by norm_num, (lucas_prime 11453129 3 [2, 2, 2, 37, 38693] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩) (by decide))⟩
private theorem exists_3367 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 3367 = p + OMA.S_oeis_a218754.c 3367 * q ∧ 2 * q ≤ 3367 ∧ (p ^ 2 + 3 * p * q + q ^ 2).Prime :=
  by exact ⟨3041, 163, (by norm_num), by norm_num, by decide, by norm_num, (lucas_prime 10761299 2 [2, 5380649] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩) (by decide))⟩
private theorem exists_3368 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 3368 = p + OMA.S_oeis_a218754.c 3368 * q ∧ 2 * q ≤ 3368 ∧ (p ^ 2 + 3 * p * q + q ^ 2).Prime :=
  by exact ⟨3037, 331, (by norm_num), by norm_num, by decide, by norm_num, (lucas_prime 12348671 11 [2, 5, 19, 103, 631] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩) (by decide))⟩
private theorem exists_3369 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 3369 = p + OMA.S_oeis_a218754.c 3369 * q ∧ 2 * q ≤ 3369 ∧ (p ^ 2 + 3 * p * q + q ^ 2).Prime :=
  by exact ⟨3347, 11, (by norm_num), by norm_num, by decide, by norm_num, (lucas_prime 11312981 2 [2, 2, 5, 7, 19, 4253] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩) (by decide))⟩
private theorem exists_3370 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 3370 = p + OMA.S_oeis_a218754.c 3370 * q ∧ 2 * q ≤ 3370 ∧ (p ^ 2 + 3 * p * q + q ^ 2).Prime :=
  by exact ⟨3359, 11, (by norm_num), by norm_num, by decide, by norm_num, (lucas_prime 11393849 3 [2, 2, 2, 1424231] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩) (by decide))⟩
private theorem exists_3371 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 3371 = p + OMA.S_oeis_a218754.c 3371 * q ∧ 2 * q ≤ 3371 ∧ (p ^ 2 + 3 * p * q + q ^ 2).Prime :=
  by exact ⟨3229, 71, (by norm_num), by norm_num, by decide, by norm_num, (lucas_prime 11119259 2 [2, 17, 23, 59, 241] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩) (by decide))⟩
private theorem exists_3372 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 3372 = p + OMA.S_oeis_a218754.c 3372 * q ∧ 2 * q ≤ 3372 ∧ (p ^ 2 + 3 * p * q + q ^ 2).Prime :=
  by exact ⟨3089, 283, (by norm_num), by norm_num, by decide, by norm_num, (lucas_prime 12244571 2 [2, 5, 13, 131, 719] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩) (by decide))⟩
private theorem exists_3373 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 3373 = p + OMA.S_oeis_a218754.c 3373 * q ∧ 2 * q ≤ 3373 ∧ (p ^ 2 + 3 * p * q + q ^ 2).Prime :=
  by exact ⟨3347, 13, (by norm_num), by norm_num, by decide, by norm_num, (lucas_prime 11333111 11 [2, 5, 47, 24113] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩) (by decide))⟩
private theorem exists_3374 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 3374 = p + OMA.S_oeis_a218754.c 3374 * q ∧ 2 * q ≤ 3374 ∧ (p ^ 2 + 3 * p * q + q ^ 2).Prime :=
  by exact ⟨3371, 3, (by norm_num), by norm_num, by decide, by norm_num, (lucas_prime 11393989 2 [2, 2, 3, 31, 109, 281] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩) (by decide))⟩
private theorem exists_3375 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 3375 = p + OMA.S_oeis_a218754.c 3375 * q ∧ 2 * q ≤ 3375 ∧ (p ^ 2 + 3 * p * q + q ^ 2).Prime :=
  by exact ⟨3329, 23, (by norm_num), by norm_num, by decide, by norm_num, (lucas_prime 11312471 7 [2, 5, 13, 173, 503] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩) (by decide))⟩
private theorem exists_3376 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 3376 = p + OMA.S_oeis_a218754.c 3376 * q ∧ 2 * q ≤ 3376 ∧ (p ^ 2 + 3 * p * q + q ^ 2).Prime :=
  by exact ⟨3359, 17, (by norm_num), by norm_num, by decide, by norm_num, (lucas_prime 11454479 11 [2, 7, 29, 89, 317] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩) (by decide))⟩
private theorem exists_3377 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 3377 = p + OMA.S_oeis_a218754.c 3377 * q ∧ 2 * q ≤ 3377 ∧ (p ^ 2 + 3 * p * q + q ^ 2).Prime :=
  by exact ⟨3373, 2, (by norm_num), by norm_num, by decide, by norm_num, (lucas_prime 11397371 2 [2, 5, 67, 17011] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩) (by decide))⟩
private theorem exists_3378 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 3378 = p + OMA.S_oeis_a218754.c 3378 * q ∧ 2 * q ≤ 3378 ∧ (p ^ 2 + 3 * p * q + q ^ 2).Prime :=
  by exact ⟨3373, 5, (by norm_num), by norm_num, by decide, by norm_num, (lucas_prime 11427749 2 [2, 2, 641, 4457] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩) (by decide))⟩
private theorem exists_3379 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 3379 = p + OMA.S_oeis_a218754.c 3379 * q ∧ 2 * q ≤ 3379 ∧ (p ^ 2 + 3 * p * q + q ^ 2).Prime :=
  by exact ⟨3221, 79, (by norm_num), by norm_num, by decide, by norm_num, (lucas_prime 11144459 2 [2, 13, 428633] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩) (by decide))⟩
private theorem exists_3380 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 3380 = p + OMA.S_oeis_a218754.c 3380 * q ∧ 2 * q ≤ 3380 ∧ (p ^ 2 + 3 * p * q + q ^ 2).Prime :=
  by exact ⟨3253, 127, (by norm_num), by norm_num, by decide, by norm_num, (lucas_prime 11837531 2 [2, 5, 1183753] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩) (by decide))⟩
private theorem exists_3381 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 3381 = p + OMA.S_oeis_a218754.c 3381 * q ∧ 2 * q ≤ 3381 ∧ (p ^ 2 + 3 * p * q + q ^ 2).Prime :=
  by exact ⟨3359, 11, (by norm_num), by norm_num, by decide, by norm_num, (lucas_prime 11393849 3 [2, 2, 2, 1424231] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩) (by decide))⟩
private theorem exists_3382 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 3382 = p + OMA.S_oeis_a218754.c 3382 * q ∧ 2 * q ≤ 3382 ∧ (p ^ 2 + 3 * p * q + q ^ 2).Prime :=
  by exact ⟨3359, 23, (by norm_num), by norm_num, by decide, by norm_num, (lucas_prime 11515181 2 [2, 2, 5, 23, 25033] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩) (by decide))⟩
private theorem exists_3383 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 3383 = p + OMA.S_oeis_a218754.c 3383 * q ∧ 2 * q ≤ 3383 ∧ (p ^ 2 + 3 * p * q + q ^ 2).Prime :=
  by exact ⟨3373, 5, (by norm_num), by norm_num, by decide, by norm_num, (lucas_prime 11427749 2 [2, 2, 641, 4457] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩) (by decide))⟩
private theorem exists_3384 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 3384 = p + OMA.S_oeis_a218754.c 3384 * q ∧ 2 * q ≤ 3384 ∧ (p ^ 2 + 3 * p * q + q ^ 2).Prime :=
  by exact ⟨3371, 13, (by norm_num), by norm_num, by decide, by norm_num, (lucas_prime 11495279 11 [2, 127, 167, 271] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩) (by decide))⟩
private theorem exists_3385 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 3385 = p + OMA.S_oeis_a218754.c 3385 * q ∧ 2 * q ≤ 3385 ∧ (p ^ 2 + 3 * p * q + q ^ 2).Prime :=
  by exact ⟨3371, 7, (by norm_num), by norm_num, by decide, by norm_num, (lucas_prime 11434481 3 [2, 2, 2, 2, 5, 37, 3863] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩)⟩) (by decide))⟩
private theorem exists_3386 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 3386 = p + OMA.S_oeis_a218754.c 3386 * q ∧ 2 * q ≤ 3386 ∧ (p ^ 2 + 3 * p * q + q ^ 2).Prime :=
  by exact ⟨3187, 199, (by norm_num), by norm_num, by decide, by norm_num, (lucas_prime 12099209 3 [2, 2, 2, 11, 137491] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩) (by decide))⟩
private theorem exists_3387 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 3387 = p + OMA.S_oeis_a218754.c 3387 * q ∧ 2 * q ≤ 3387 ∧ (p ^ 2 + 3 * p * q + q ^ 2).Prime :=
  by exact ⟨3221, 83, (by norm_num), by norm_num, by decide, by norm_num, (lucas_prime 11183759 11 [2, 173, 32323] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩) (by decide))⟩
private theorem exists_3388 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 3388 = p + OMA.S_oeis_a218754.c 3388 * q ∧ 2 * q ≤ 3388 ∧ (p ^ 2 + 3 * p * q + q ^ 2).Prime :=
  by exact ⟨3371, 17, (by norm_num), by norm_num, by decide, by norm_num, (lucas_prime 11535851 2 [2, 5, 5, 19, 12143] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩) (by decide))⟩
private theorem exists_3389 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 3389 = p + OMA.S_oeis_a218754.c 3389 * q ∧ 2 * q ≤ 3389 ∧ (p ^ 2 + 3 * p * q + q ^ 2).Prime :=
  by exact ⟨3187, 101, (by norm_num), by norm_num, by decide, by norm_num, (lucas_prime 11132831 13 [2, 5, 419, 2657] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩) (by decide))⟩
private theorem exists_3390 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 3390 = p + OMA.S_oeis_a218754.c 3390 * q ∧ 2 * q ≤ 3390 ∧ (p ^ 2 + 3 * p * q + q ^ 2).Prime :=
  by exact ⟨3359, 31, (by norm_num), by norm_num, by decide, by norm_num, (lucas_prime 11596229 2 [2, 2, 7, 137, 3023] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩) (by decide))⟩
private theorem exists_3391 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 3391 = p + OMA.S_oeis_a218754.c 3391 * q ∧ 2 * q ≤ 3391 ∧ (p ^ 2 + 3 * p * q + q ^ 2).Prime :=
  by exact ⟨3089, 151, (by norm_num), by norm_num, by decide, by norm_num, (lucas_prime 10964039 7 [2, 5482019] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩) (by decide))⟩
private theorem exists_3392 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 3392 = p + OMA.S_oeis_a218754.c 3392 * q ∧ 2 * q ≤ 3392 ∧ (p ^ 2 + 3 * p * q + q ^ 2).Prime :=
  by exact ⟨3389, 3, (by norm_num), by norm_num, by decide, by norm_num, (lucas_prime 11515831 15 [2, 3, 5, 43, 79, 113] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩) (by decide))⟩
private theorem exists_3393 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 3393 = p + OMA.S_oeis_a218754.c 3393 * q ∧ 2 * q ≤ 3393 ∧ (p ^ 2 + 3 * p * q + q ^ 2).Prime :=
  by exact ⟨3359, 17, (by norm_num), by norm_num, by decide, by norm_num, (lucas_prime 11454479 11 [2, 7, 29, 89, 317] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩) (by decide))⟩
private theorem exists_3394 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 3394 = p + OMA.S_oeis_a218754.c 3394 * q ∧ 2 * q ≤ 3394 ∧ (p ^ 2 + 3 * p * q + q ^ 2).Prime :=
  by exact ⟨3389, 5, (by norm_num), by norm_num, by decide, by norm_num, (lucas_prime 11536181 2 [2, 2, 5, 89, 6481] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩) (by decide))⟩
private theorem exists_3395 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 3395 = p + OMA.S_oeis_a218754.c 3395 * q ∧ 2 * q ≤ 3395 ∧ (p ^ 2 + 3 * p * q + q ^ 2).Prime :=
  by exact ⟨3391, 2, (by norm_num), by norm_num, by decide, by norm_num, (lucas_prime 11519231 11 [2, 5, 47, 24509] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩) (by decide))⟩
private theorem exists_3396 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 3396 = p + OMA.S_oeis_a218754.c 3396 * q ∧ 2 * q ≤ 3396 ∧ (p ^ 2 + 3 * p * q + q ^ 2).Prime :=
  by exact ⟨3389, 7, (by norm_num), by norm_num, by decide, by norm_num, (lucas_prime 11556539 2 [2, 7, 825467] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩) (by decide))⟩
private theorem exists_3397 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 3397 = p + OMA.S_oeis_a218754.c 3397 * q ∧ 2 * q ≤ 3397 ∧ (p ^ 2 + 3 * p * q + q ^ 2).Prime :=
  by exact ⟨3371, 13, (by norm_num), by norm_num, by decide, by norm_num, (lucas_prime 11495279 11 [2, 127, 167, 271] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩) (by decide))⟩
private theorem exists_3398 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 3398 = p + OMA.S_oeis_a218754.c 3398 * q ∧ 2 * q ≤ 3398 ∧ (p ^ 2 + 3 * p * q + q ^ 2).Prime :=
  by exact ⟨3271, 127, (by norm_num), by norm_num, by decide, by norm_num, (lucas_prime 11961821 2 [2, 2, 5, 13, 13, 3539] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩) (by decide))⟩
private theorem exists_3399 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 3399 = p + OMA.S_oeis_a218754.c 3399 * q ∧ 2 * q ≤ 3399 ∧ (p ^ 2 + 3 * p * q + q ^ 2).Prime :=
  by exact ⟨3389, 5, (by norm_num), by norm_num, by decide, by norm_num, (lucas_prime 11536181 2 [2, 2, 5, 89, 6481] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩) (by decide))⟩
private theorem exists_3400 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 3400 = p + OMA.S_oeis_a218754.c 3400 * q ∧ 2 * q ≤ 3400 ∧ (p ^ 2 + 3 * p * q + q ^ 2).Prime :=
  by exact ⟨3347, 53, (by norm_num), by norm_num, by decide, by norm_num, (lucas_prime 11737391 14 [2, 5, 7, 167677] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩) (by decide))⟩
private theorem exists_3401 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 3401 = p + OMA.S_oeis_a218754.c 3401 * q ∧ 2 * q ≤ 3401 ∧ (p ^ 2 + 3 * p * q + q ^ 2).Prime :=
  by exact ⟨2539, 431, (by norm_num), by norm_num, by decide, by norm_num, (lucas_prime 9915209 3 [2, 2, 2, 23, 53887] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩) (by decide))⟩
private theorem exists_3402 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 3402 = p + OMA.S_oeis_a218754.c 3402 * q ∧ 2 * q ≤ 3402 ∧ (p ^ 2 + 3 * p * q + q ^ 2).Prime :=
  by exact ⟨3373, 29, (by norm_num), by norm_num, by decide, by norm_num, (lucas_prime 11671421 2 [2, 2, 5, 601, 971] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩) (by decide))⟩
private theorem exists_3403 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 3403 = p + OMA.S_oeis_a218754.c 3403 * q ∧ 2 * q ≤ 3403 ∧ (p ^ 2 + 3 * p * q + q ^ 2).Prime :=
  by exact ⟨3389, 7, (by norm_num), by norm_num, by decide, by norm_num, (lucas_prime 11556539 2 [2, 7, 825467] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩) (by decide))⟩
private theorem exists_3404 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 3404 = p + OMA.S_oeis_a218754.c 3404 * q ∧ 2 * q ≤ 3404 ∧ (p ^ 2 + 3 * p * q + q ^ 2).Prime :=
  by exact ⟨3253, 151, (by norm_num), by norm_num, by decide, by norm_num, (lucas_prime 12078419 2 [2, 11, 549019] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩) (by decide))⟩
private theorem exists_3405 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 3405 = p + OMA.S_oeis_a218754.c 3405 * q ∧ 2 * q ≤ 3405 ∧ (p ^ 2 + 3 * p * q + q ^ 2).Prime :=
  by exact ⟨3371, 17, (by norm_num), by norm_num, by decide, by norm_num, (lucas_prime 11535851 2 [2, 5, 5, 19, 12143] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩) (by decide))⟩
private theorem exists_3406 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 3406 = p + OMA.S_oeis_a218754.c 3406 * q ∧ 2 * q ≤ 3406 ∧ (p ^ 2 + 3 * p * q + q ^ 2).Prime :=
  by exact ⟨3359, 47, (by norm_num), by norm_num, by decide, by norm_num, (lucas_prime 11758709 2 [2, 2, 13, 226129] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩) (by decide))⟩
private theorem exists_3407 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 3407 = p + OMA.S_oeis_a218754.c 3407 * q ∧ 2 * q ≤ 3407 ∧ (p ^ 2 + 3 * p * q + q ^ 2).Prime :=
  by exact ⟨3061, 173, (by norm_num), by norm_num, by decide, by norm_num, (lucas_prime 10988309 2 [2, 2, 19, 144583] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩) (by decide))⟩
private theorem exists_3408 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 3408 = p + OMA.S_oeis_a218754.c 3408 * q ∧ 2 * q ≤ 3408 ∧ (p ^ 2 + 3 * p * q + q ^ 2).Prime :=
  by exact ⟨3301, 107, (by norm_num), by norm_num, by decide, by norm_num, (lucas_prime 11967671 7 [2, 5, 11, 13, 8369] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩) (by decide))⟩
private theorem exists_3409 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 3409 = p + OMA.S_oeis_a218754.c 3409 * q ∧ 2 * q ≤ 3409 ∧ (p ^ 2 + 3 * p * q + q ^ 2).Prime :=
  by exact ⟨3347, 31, (by norm_num), by norm_num, by decide, by norm_num, (lucas_prime 11514641 6 [2, 2, 2, 2, 5, 31, 4643] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩)⟩) (by decide))⟩
private theorem exists_3410 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 3410 = p + OMA.S_oeis_a218754.c 3410 * q ∧ 2 * q ≤ 3410 ∧ (p ^ 2 + 3 * p * q + q ^ 2).Prime :=
  by exact ⟨3407, 3, (by norm_num), by norm_num, by decide, by norm_num, (lucas_prime 11638321 11 [2, 2, 2, 2, 3, 5, 71, 683] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩) (by decide))⟩
private theorem exists_3411 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 3411 = p + OMA.S_oeis_a218754.c 3411 * q ∧ 2 * q ≤ 3411 ∧ (p ^ 2 + 3 * p * q + q ^ 2).Prime :=
  by exact ⟨3329, 41, (by norm_num), by norm_num, by decide, by norm_num, (lucas_prime 11493389 2 [2, 2, 2873347] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩) (by decide))⟩
private theorem exists_3412 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 3412 = p + OMA.S_oeis_a218754.c 3412 * q ∧ 2 * q ≤ 3412 ∧ (p ^ 2 + 3 * p * q + q ^ 2).Prime :=
  by exact ⟨3389, 23, (by norm_num), by norm_num, by decide, by norm_num, (lucas_prime 11719691 2 [2, 5, 1171969] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩) (by decide))⟩
private theorem exists_3413 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 3413 = p + OMA.S_oeis_a218754.c 3413 * q ∧ 2 * q ≤ 3413 ∧ (p ^ 2 + 3 * p * q + q ^ 2).Prime :=
  by exact ⟨3407, 3, (by norm_num), by norm_num, by decide, by norm_num, (lucas_prime 11638321 11 [2, 2, 2, 2, 3, 5, 71, 683] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩) (by decide))⟩
private theorem exists_3414 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 3414 = p + OMA.S_oeis_a218754.c 3414 * q ∧ 2 * q ≤ 3414 ∧ (p ^ 2 + 3 * p * q + q ^ 2).Prime :=
  by exact ⟨3313, 101, (by norm_num), by norm_num, by decide, by norm_num, (lucas_prime 11990009 3 [2, 2, 2, 1498751] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩) (by decide))⟩
private theorem exists_3415 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 3415 = p + OMA.S_oeis_a218754.c 3415 * q ∧ 2 * q ≤ 3415 ∧ (p ^ 2 + 3 * p * q + q ^ 2).Prime :=
  by exact ⟨3221, 97, (by norm_num), by norm_num, by decide, by norm_num, (lucas_prime 11321561 3 [2, 2, 2, 5, 349, 811] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩) (by decide))⟩
private theorem exists_3416 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 3416 = p + OMA.S_oeis_a218754.c 3416 * q ∧ 2 * q ≤ 3416 ∧ (p ^ 2 + 3 * p * q + q ^ 2).Prime :=
  by exact ⟨3319, 97, (by norm_num), by norm_num, by decide, by norm_num, (lucas_prime 11990999 11 [2, 809, 7411] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩) (by decide))⟩
private theorem exists_3417 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 3417 = p + OMA.S_oeis_a218754.c 3417 * q ∧ 2 * q ≤ 3417 ∧ (p ^ 2 + 3 * p * q + q ^ 2).Prime :=
  by exact ⟨3371, 23, (by norm_num), by norm_num, by decide, by norm_num, (lucas_prime 11596769 3 [2, 2, 2, 2, 2, 41, 8839] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩)⟩) (by decide))⟩
private theorem exists_3418 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 3418 = p + OMA.S_oeis_a218754.c 3418 * q ∧ 2 * q ≤ 3418 ∧ (p ^ 2 + 3 * p * q + q ^ 2).Prime :=
  by exact ⟨3251, 167, (by norm_num), by norm_num, by decide, by norm_num, (lucas_prime 12225641 3 [2, 2, 2, 5, 7, 47, 929] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩)⟩) (by decide))⟩
private theorem exists_3419 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 3419 = p + OMA.S_oeis_a218754.c 3419 * q ∧ 2 * q ≤ 3419 ∧ (p ^ 2 + 3 * p * q + q ^ 2).Prime :=
  by exact ⟨3301, 59, (by norm_num), by norm_num, by decide, by norm_num, (lucas_prime 11484359 29 [2, 53, 108343] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩) (by decide))⟩
private theorem exists_3420 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 3420 = p + OMA.S_oeis_a218754.c 3420 * q ∧ 2 * q ≤ 3420 ∧ (p ^ 2 + 3 * p * q + q ^ 2).Prime :=
  by exact ⟨3407, 13, (by norm_num), by norm_num, by decide, by norm_num, (lucas_prime 11740691 2 [2, 5, 13, 90313] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩) (by decide))⟩
private theorem exists_3421 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 3421 = p + OMA.S_oeis_a218754.c 3421 * q ∧ 2 * q ≤ 3421 ∧ (p ^ 2 + 3 * p * q + q ^ 2).Prime :=
  by exact ⟨3359, 31, (by norm_num), by norm_num, by decide, by norm_num, (lucas_prime 11596229 2 [2, 2, 7, 137, 3023] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩) (by decide))⟩
private theorem exists_3422 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 3422 = p + OMA.S_oeis_a218754.c 3422 * q ∧ 2 * q ≤ 3422 ∧ (p ^ 2 + 3 * p * q + q ^ 2).Prime :=
  by exact ⟨3313, 109, (by norm_num), by norm_num, by decide, by norm_num, (lucas_prime 12071201 3 [2, 2, 2, 2, 2, 5, 5, 79, 191] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩) (by decide))⟩
private theorem exists_3423 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 3423 = p + OMA.S_oeis_a218754.c 3423 * q ∧ 2 * q ≤ 3423 ∧ (p ^ 2 + 3 * p * q + q ^ 2).Prime :=
  by exact ⟨3229, 97, (by norm_num), by norm_num, by decide, by norm_num, (lucas_prime 11375489 3 [2, 2, 2, 2, 2, 2, 2, 181, 491] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩) (by decide))⟩
private theorem exists_3424 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 3424 = p + OMA.S_oeis_a218754.c 3424 * q ∧ 2 * q ≤ 3424 ∧ (p ^ 2 + 3 * p * q + q ^ 2).Prime :=
  by exact ⟨3413, 11, (by norm_num), by norm_num, by decide, by norm_num, (lucas_prime 11761319 11 [2, 109, 53951] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩) (by decide))⟩
private theorem exists_3425 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 3425 = p + OMA.S_oeis_a218754.c 3425 * q ∧ 2 * q ≤ 3425 ∧ (p ^ 2 + 3 * p * q + q ^ 2).Prime :=
  by exact ⟨3343, 41, (by norm_num), by norm_num, by decide, by norm_num, (lucas_prime 11588519 13 [2, 19, 304961] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩) (by decide))⟩
private theorem exists_3426 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 3426 = p + OMA.S_oeis_a218754.c 3426 * q ∧ 2 * q ≤ 3426 ∧ (p ^ 2 + 3 * p * q + q ^ 2).Prime :=
  by exact ⟨3407, 19, (by norm_num), by norm_num, by decide, by norm_num, (lucas_prime 11802209 3 [2, 2, 2, 2, 2, 11, 33529] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩)⟩) (by decide))⟩
private theorem exists_3427 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 3427 = p + OMA.S_oeis_a218754.c 3427 * q ∧ 2 * q ≤ 3427 ∧ (p ^ 2 + 3 * p * q + q ^ 2).Prime :=
  by exact ⟨2693, 367, (by norm_num), by norm_num, by decide, by norm_num, (lucas_prime 10351931 2 [2, 5, 113, 9161] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩) (by decide))⟩
private theorem exists_3428 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 3428 = p + OMA.S_oeis_a218754.c 3428 * q ∧ 2 * q ≤ 3428 ∧ (p ^ 2 + 3 * p * q + q ^ 2).Prime :=
  by exact ⟨3391, 37, (by norm_num), by norm_num, by decide, by norm_num, (lucas_prime 11876651 2 [2, 5, 5, 179, 1327] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩) (by decide))⟩
private theorem exists_3429 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 3429 = p + OMA.S_oeis_a218754.c 3429 * q ∧ 2 * q ≤ 3429 ∧ (p ^ 2 + 3 * p * q + q ^ 2).Prime :=
  by exact ⟨3347, 41, (by norm_num), by norm_num, by decide, by norm_num, (lucas_prime 11615771 2 [2, 5, 131, 8867] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩) (by decide))⟩
private theorem exists_3430 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 3430 = p + OMA.S_oeis_a218754.c 3430 * q ∧ 2 * q ≤ 3430 ∧ (p ^ 2 + 3 * p * q + q ^ 2).Prime :=
  by exact ⟨3407, 23, (by norm_num), by norm_num, by decide, by norm_num, (lucas_prime 11843261 2 [2, 2, 5, 11, 13, 41, 101] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩)⟩) (by decide))⟩
private theorem exists_3431 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 3431 = p + OMA.S_oeis_a218754.c 3431 * q ∧ 2 * q ≤ 3431 ∧ (p ^ 2 + 3 * p * q + q ^ 2).Prime :=
  by exact ⟨3373, 29, (by norm_num), by norm_num, by decide, by norm_num, (lucas_prime 11671421 2 [2, 2, 5, 601, 971] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩) (by decide))⟩
private theorem exists_3432 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 3432 = p + OMA.S_oeis_a218754.c 3432 * q ∧ 2 * q ≤ 3432 ∧ (p ^ 2 + 3 * p * q + q ^ 2).Prime :=
  by exact ⟨3413, 19, (by norm_num), by norm_num, by decide, by norm_num, (lucas_prime 11843471 19 [2, 5, 1184347] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩) (by decide))⟩
private theorem exists_3433 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 3433 = p + OMA.S_oeis_a218754.c 3433 * q ∧ 2 * q ≤ 3433 ∧ (p ^ 2 + 3 * p * q + q ^ 2).Prime :=
  by exact ⟨3407, 13, (by norm_num), by norm_num, by decide, by norm_num, (lucas_prime 11740691 2 [2, 5, 13, 90313] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩) (by decide))⟩
private theorem exists_3434 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 3434 = p + OMA.S_oeis_a218754.c 3434 * q ∧ 2 * q ≤ 3434 ∧ (p ^ 2 + 3 * p * q + q ^ 2).Prime :=
  by exact ⟨3163, 271, (by norm_num), by norm_num, by decide, by norm_num, (lucas_prime 12649529 3 [2, 2, 2, 1581191] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩) (by decide))⟩
private theorem exists_3435 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 3435 = p + OMA.S_oeis_a218754.c 3435 * q ∧ 2 * q ≤ 3435 ∧ (p ^ 2 + 3 * p * q + q ^ 2).Prime :=
  by exact ⟨3413, 11, (by norm_num), by norm_num, by decide, by norm_num, (lucas_prime 11761319 11 [2, 109, 53951] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩) (by decide))⟩
private theorem exists_3436 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 3436 = p + OMA.S_oeis_a218754.c 3436 * q ∧ 2 * q ≤ 3436 ∧ (p ^ 2 + 3 * p * q + q ^ 2).Prime :=
  by exact ⟨3389, 47, (by norm_num), by norm_num, by decide, by norm_num, (lucas_prime 11965379 2 [2, 5982689] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩) (by decide))⟩
private theorem exists_3437 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 3437 = p + OMA.S_oeis_a218754.c 3437 * q ∧ 2 * q ≤ 3437 ∧ (p ^ 2 + 3 * p * q + q ^ 2).Prime :=
  by exact ⟨3343, 47, (by norm_num), by norm_num, by decide, by norm_num, (lucas_prime 11649221 2 [2, 2, 5, 11, 52951] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩) (by decide))⟩
private theorem exists_3438 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 3438 = p + OMA.S_oeis_a218754.c 3438 * q ∧ 2 * q ≤ 3438 ∧ (p ^ 2 + 3 * p * q + q ^ 2).Prime :=
  by exact ⟨3041, 397, (by norm_num), by norm_num, by decide, by norm_num, (lucas_prime 13027121 3 [2, 2, 2, 2, 5, 162839] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩) (by decide))⟩
private theorem exists_3439 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 3439 = p + OMA.S_oeis_a218754.c 3439 * q ∧ 2 * q ≤ 3439 ∧ (p ^ 2 + 3 * p * q + q ^ 2).Prime :=
  by exact ⟨2357, 541, (by norm_num), by norm_num, by decide, by norm_num, (lucas_prime 9673541 2 [2, 2, 5, 41, 47, 251] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩) (by decide))⟩
private theorem exists_3440 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 3440 = p + OMA.S_oeis_a218754.c 3440 * q ∧ 2 * q ≤ 3440 ∧ (p ^ 2 + 3 * p * q + q ^ 2).Prime :=
  by exact ⟨3373, 67, (by norm_num), by norm_num, by decide, by norm_num, (lucas_prime 12059591 17 [2, 5, 23, 52433] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩) (by decide))⟩
private theorem exists_3441 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 3441 = p + OMA.S_oeis_a218754.c 3441 * q ∧ 2 * q ≤ 3441 ∧ (p ^ 2 + 3 * p * q + q ^ 2).Prime :=
  by exact ⟨2939, 251, (by norm_num), by norm_num, by decide, by norm_num, (lucas_prime 10913789 2 [2, 2, 2728447] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩) (by decide))⟩
private theorem exists_3442 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 3442 = p + OMA.S_oeis_a218754.c 3442 * q ∧ 2 * q ≤ 3442 ∧ (p ^ 2 + 3 * p * q + q ^ 2).Prime :=
  by exact ⟨3203, 239, (by norm_num), by norm_num, by decide, by norm_num, (lucas_prime 12612881 3 [2, 2, 2, 2, 5, 7, 101, 223] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩) (by decide))⟩
private theorem exists_3443 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 3443 = p + OMA.S_oeis_a218754.c 3443 * q ∧ 2 * q ≤ 3443 ∧ (p ^ 2 + 3 * p * q + q ^ 2).Prime :=
  by exact ⟨3229, 107, (by norm_num), by norm_num, by decide, by norm_num, (lucas_prime 11474399 17 [2, 13, 173, 2551] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩) (by decide))⟩
private theorem exists_3444 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 3444 = p + OMA.S_oeis_a218754.c 3444 * q ∧ 2 * q ≤ 3444 ∧ (p ^ 2 + 3 * p * q + q ^ 2).Prime :=
  by exact ⟨3251, 193, (by norm_num), by norm_num, by decide, by norm_num, (lucas_prime 12488579 2 [2, 6244289] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩) (by decide))⟩
private theorem exists_3445 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 3445 = p + OMA.S_oeis_a218754.c 3445 * q ∧ 2 * q ≤ 3445 ∧ (p ^ 2 + 3 * p * q + q ^ 2).Prime :=
  by exact ⟨3407, 19, (by norm_num), by norm_num, by decide, by norm_num, (lucas_prime 11802209 3 [2, 2, 2, 2, 2, 11, 33529] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩)⟩) (by decide))⟩
private theorem exists_3446 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 3446 = p + OMA.S_oeis_a218754.c 3446 * q ∧ 2 * q ≤ 3446 ∧ (p ^ 2 + 3 * p * q + q ^ 2).Prime :=
  by exact ⟨3079, 367, (by norm_num), by norm_num, by decide, by norm_num, (lucas_prime 13004909 2 [2, 2, 7, 37, 12553] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩) (by decide))⟩
private theorem exists_3447 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 3447 = p + OMA.S_oeis_a218754.c 3447 * q ∧ 2 * q ≤ 3447 ∧ (p ^ 2 + 3 * p * q + q ^ 2).Prime :=
  by exact ⟨3301, 73, (by norm_num), by norm_num, by decide, by norm_num, (lucas_prime 11624849 3 [2, 2, 2, 2, 139, 5227] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩) (by decide))⟩
private theorem exists_3448 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 3448 = p + OMA.S_oeis_a218754.c 3448 * q ∧ 2 * q ≤ 3448 ∧ (p ^ 2 + 3 * p * q + q ^ 2).Prime :=
  by exact ⟨2927, 521, (by norm_num), by norm_num, by decide, by norm_num, (lucas_prime 13413671 13 [2, 5, 137, 9791] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩) (by decide))⟩
private theorem exists_3449 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 3449 = p + OMA.S_oeis_a218754.c 3449 * q ∧ 2 * q ≤ 3449 ∧ (p ^ 2 + 3 * p * q + q ^ 2).Prime :=
  by exact ⟨3067, 191, (by norm_num), by norm_num, by decide, by norm_num, (lucas_prime 11200361 3 [2, 2, 2, 5, 280009] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩) (by decide))⟩
private theorem exists_3450 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 3450 = p + OMA.S_oeis_a218754.c 3450 * q ∧ 2 * q ≤ 3450 ∧ (p ^ 2 + 3 * p * q + q ^ 2).Prime :=
  by exact ⟨3413, 37, (by norm_num), by norm_num, by decide, by norm_num, (lucas_prime 12028781 2 [2, 2, 5, 601439] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩) (by decide))⟩

private theorem block_3301_3325 (n : ℕ) (hlo : 3301 ≤ n) (hhi : n ≤ 3325) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ n = p + OMA.S_oeis_a218754.c n * q ∧ 2 * q ≤ n ∧ (p ^ 2 + 3 * p * q + q ^ 2).Prime := by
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
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ n = p + OMA.S_oeis_a218754.c n * q ∧ 2 * q ≤ n ∧ (p ^ 2 + 3 * p * q + q ^ 2).Prime := by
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
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ n = p + OMA.S_oeis_a218754.c n * q ∧ 2 * q ≤ n ∧ (p ^ 2 + 3 * p * q + q ^ 2).Prime := by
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
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ n = p + OMA.S_oeis_a218754.c n * q ∧ 2 * q ≤ n ∧ (p ^ 2 + 3 * p * q + q ^ 2).Prime := by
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
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ n = p + OMA.S_oeis_a218754.c n * q ∧ 2 * q ≤ n ∧ (p ^ 2 + 3 * p * q + q ^ 2).Prime := by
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
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ n = p + OMA.S_oeis_a218754.c n * q ∧ 2 * q ≤ n ∧ (p ^ 2 + 3 * p * q + q ^ 2).Prime := by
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
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ n = p + OMA.S_oeis_a218754.c n * q ∧ 2 * q ≤ n ∧ (p ^ 2 + 3 * p * q + q ^ 2).Prime := by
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

def H1 : Prop := ∀ n : ℕ, 3300 < n → n ≤ 3450 → ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ n = p + OMA.S_oeis_a218754.c n * q ∧ 2 * q ≤ n ∧ (p ^ 2 + 3 * p * q + q ^ 2).Prime

def H2 : Prop := ∀ n : ℕ, 3450 < n → ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ n = p + OMA.S_oeis_a218754.c n * q ∧ 2 * q ≤ n ∧ (p ^ 2 + 3 * p * q + q ^ 2).Prime

theorem H1_holds : H1 := by
  intro n hlo hhi
  have hl : 3301 ≤ n := by omega
  exact of_range n hl hhi

theorem main : H1 → H2 → OMA.R_oeis_a218754_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 n hlo
  by_cases hle : n ≤ 3450
  · exact h1 n hlo hle
  · exact h2 n (by omega)

end OMA.R_oeis_a218754_R1_H2_R1_H2_R1_H2_R1

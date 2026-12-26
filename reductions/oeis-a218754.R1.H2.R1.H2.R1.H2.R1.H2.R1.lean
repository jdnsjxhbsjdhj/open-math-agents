import OMAReductions.R_oeis_a218754_R1_H2_R1_H2_R1_H2_R1
import Mathlib

/-! Threshold split for H2 of oeis-a218754.R1.H2.R1.H2.R1.H2.R1 at n = 3600 (cases in [3451, 3600]). -/

namespace OMA.R_oeis_a218754_R1_H2_R1_H2_R1_H2_R1_H2_R1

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

private theorem exists_3451 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 3451 = p + OMA.S_oeis_a218754.c 3451 * q ∧ 2 * q ≤ 3451 ∧ (p ^ 2 + 3 * p * q + q ^ 2).Prime :=
  by exact ⟨3413, 19, (by norm_num), by norm_num, by decide, by norm_num, (lucas_prime 11843471 19 [2, 5, 1184347] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩) (by decide))⟩
private theorem exists_3452 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 3452 = p + OMA.S_oeis_a218754.c 3452 * q ∧ 2 * q ≤ 3452 ∧ (p ^ 2 + 3 * p * q + q ^ 2).Prime :=
  by exact ⟨3373, 79, (by norm_num), by norm_num, by decide, by norm_num, (lucas_prime 12182771 2 [2, 5, 1218277] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩) (by decide))⟩
private theorem exists_3453 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 3453 = p + OMA.S_oeis_a218754.c 3453 * q ∧ 2 * q ≤ 3453 ∧ (p ^ 2 + 3 * p * q + q ^ 2).Prime :=
  by exact ⟨3407, 23, (by norm_num), by norm_num, by decide, by norm_num, (lucas_prime 11843261 2 [2, 2, 5, 11, 13, 41, 101] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩)⟩) (by decide))⟩
private theorem exists_3454 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 3454 = p + OMA.S_oeis_a218754.c 3454 * q ∧ 2 * q ≤ 3454 ∧ (p ^ 2 + 3 * p * q + q ^ 2).Prime :=
  by exact ⟨3449, 5, (by norm_num), by norm_num, by decide, by norm_num, (lucas_prime 11947361 7 [2, 2, 2, 2, 2, 5, 89, 839] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩) (by decide))⟩
private theorem exists_3455 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 3455 = p + OMA.S_oeis_a218754.c 3455 * q ∧ 2 * q ≤ 3455 ∧ (p ^ 2 + 3 * p * q + q ^ 2).Prime :=
  by exact ⟨3109, 173, (by norm_num), by norm_num, by decide, by norm_num, (lucas_prime 11309381 2 [2, 2, 5, 565469] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩) (by decide))⟩
private theorem exists_3456 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 3456 = p + OMA.S_oeis_a218754.c 3456 * q ∧ 2 * q ≤ 3456 ∧ (p ^ 2 + 3 * p * q + q ^ 2).Prime :=
  by exact ⟨3389, 67, (by norm_num), by norm_num, by decide, by norm_num, (lucas_prime 12170999 7 [2, 7, 73, 11909] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩) (by decide))⟩
private theorem exists_3457 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 3457 = p + OMA.S_oeis_a218754.c 3457 * q ∧ 2 * q ≤ 3457 ∧ (p ^ 2 + 3 * p * q + q ^ 2).Prime :=
  by exact ⟨3323, 67, (by norm_num), by norm_num, by decide, by norm_num, (lucas_prime 11714741 2 [2, 2, 5, 585737] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩) (by decide))⟩
private theorem exists_3458 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 3458 = p + OMA.S_oeis_a218754.c 3458 * q ∧ 2 * q ≤ 3458 ∧ (p ^ 2 + 3 * p * q + q ^ 2).Prime :=
  by exact ⟨3391, 67, (by norm_num), by norm_num, by decide, by norm_num, (lucas_prime 12184961 3 [2, 2, 2, 2, 2, 2, 2, 5, 79, 241] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩) (by decide))⟩
private theorem exists_3459 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 3459 = p + OMA.S_oeis_a218754.c 3459 * q ∧ 2 * q ≤ 3459 ∧ (p ^ 2 + 3 * p * q + q ^ 2).Prime :=
  by exact ⟨3449, 5, (by norm_num), by norm_num, by decide, by norm_num, (lucas_prime 11947361 7 [2, 2, 2, 2, 2, 5, 89, 839] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩) (by decide))⟩
private theorem exists_3460 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 3460 = p + OMA.S_oeis_a218754.c 3460 * q ∧ 2 * q ≤ 3460 ∧ (p ^ 2 + 3 * p * q + q ^ 2).Prime :=
  by exact ⟨3457, 3, (by norm_num), by norm_num, by decide, by norm_num, (lucas_prime 11981971 3 [2, 3, 3, 5, 7, 7, 11, 13, 19] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩) (by decide))⟩
private theorem exists_3461 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 3461 = p + OMA.S_oeis_a218754.c 3461 * q ∧ 2 * q ≤ 3461 ∧ (p ^ 2 + 3 * p * q + q ^ 2).Prime :=
  by exact ⟨3343, 59, (by norm_num), by norm_num, by decide, by norm_num, (lucas_prime 11770841 3 [2, 2, 2, 5, 103, 2857] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩) (by decide))⟩
private theorem exists_3462 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 3462 = p + OMA.S_oeis_a218754.c 3462 * q ∧ 2 * q ≤ 3462 ∧ (p ^ 2 + 3 * p * q + q ^ 2).Prime :=
  by exact ⟨3449, 13, (by norm_num), by norm_num, by decide, by norm_num, (lucas_prime 12030281 3 [2, 2, 2, 5, 300757] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩) (by decide))⟩
private theorem exists_3463 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 3463 = p + OMA.S_oeis_a218754.c 3463 * q ∧ 2 * q ≤ 3463 ∧ (p ^ 2 + 3 * p * q + q ^ 2).Prime :=
  by exact ⟨3457, 3, (by norm_num), by norm_num, by decide, by norm_num, (lucas_prime 11981971 3 [2, 3, 3, 5, 7, 7, 11, 13, 19] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩) (by decide))⟩
private theorem exists_3464 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 3464 = p + OMA.S_oeis_a218754.c 3464 * q ∧ 2 * q ≤ 3464 ∧ (p ^ 2 + 3 * p * q + q ^ 2).Prime :=
  by exact ⟨3361, 103, (by norm_num), by norm_num, by decide, by norm_num, (lucas_prime 12345479 11 [2, 19, 19, 17099] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩) (by decide))⟩
private theorem exists_3465 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 3465 = p + OMA.S_oeis_a218754.c 3465 * q ∧ 2 * q ≤ 3465 ∧ (p ^ 2 + 3 * p * q + q ^ 2).Prime :=
  by exact ⟨3461, 2, (by norm_num), by norm_num, by decide, by norm_num, (lucas_prime 11999291 2 [2, 5, 1199929] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩) (by decide))⟩
private theorem exists_3466 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 3466 = p + OMA.S_oeis_a218754.c 3466 * q ∧ 2 * q ≤ 3466 ∧ (p ^ 2 + 3 * p * q + q ^ 2).Prime :=
  by exact ⟨3461, 5, (by norm_num), by norm_num, by decide, by norm_num, (lucas_prime 12030461 3 [2, 2, 5, 13, 46271] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩) (by decide))⟩
private theorem exists_3467 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 3467 = p + OMA.S_oeis_a218754.c 3467 * q ∧ 2 * q ≤ 3467 ∧ (p ^ 2 + 3 * p * q + q ^ 2).Prime :=
  by exact ⟨3001, 233, (by norm_num), by norm_num, by decide, by norm_num, (lucas_prime 11157989 2 [2, 2, 47, 59351] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩) (by decide))⟩
private theorem exists_3468 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 3468 = p + OMA.S_oeis_a218754.c 3468 * q ∧ 2 * q ≤ 3468 ∧ (p ^ 2 + 3 * p * q + q ^ 2).Prime :=
  by exact ⟨3371, 97, (by norm_num), by norm_num, by decide, by norm_num, (lucas_prime 12354011 2 [2, 5, 59, 20939] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩) (by decide))⟩
private theorem exists_3469 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 3469 = p + OMA.S_oeis_a218754.c 3469 * q ∧ 2 * q ≤ 3469 ∧ (p ^ 2 + 3 * p * q + q ^ 2).Prime :=
  by exact ⟨3167, 151, (by norm_num), by norm_num, by decide, by norm_num, (lucas_prime 11487341 2 [2, 2, 5, 574367] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩) (by decide))⟩
private theorem exists_3470 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 3470 = p + OMA.S_oeis_a218754.c 3470 * q ∧ 2 * q ≤ 3470 ∧ (p ^ 2 + 3 * p * q + q ^ 2).Prime :=
  by exact ⟨3319, 151, (by norm_num), by norm_num, by decide, by norm_num, (lucas_prime 12542069 2 [2, 2, 7, 11, 43, 947] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩) (by decide))⟩
private theorem exists_3471 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 3471 = p + OMA.S_oeis_a218754.c 3471 * q ∧ 2 * q ≤ 3471 ∧ (p ^ 2 + 3 * p * q + q ^ 2).Prime :=
  by exact ⟨3461, 5, (by norm_num), by norm_num, by decide, by norm_num, (lucas_prime 12030461 3 [2, 2, 5, 13, 46271] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩) (by decide))⟩
private theorem exists_3472 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 3472 = p + OMA.S_oeis_a218754.c 3472 * q ∧ 2 * q ≤ 3472 ∧ (p ^ 2 + 3 * p * q + q ^ 2).Prime :=
  by exact ⟨3467, 5, (by norm_num), by norm_num, by decide, by norm_num, (lucas_prime 12072119 11 [2, 179, 33721] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩) (by decide))⟩
private theorem exists_3473 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 3473 = p + OMA.S_oeis_a218754.c 3473 * q ∧ 2 * q ≤ 3473 ∧ (p ^ 2 + 3 * p * q + q ^ 2).Prime :=
  by exact ⟨3019, 227, (by norm_num), by norm_num, by decide, by norm_num, (lucas_prime 11221829 2 [2, 2, 2805457] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩) (by decide))⟩
private theorem exists_3474 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 3474 = p + OMA.S_oeis_a218754.c 3474 * q ∧ 2 * q ≤ 3474 ∧ (p ^ 2 + 3 * p * q + q ^ 2).Prime :=
  by exact ⟨3461, 13, (by norm_num), by norm_num, by decide, by norm_num, (lucas_prime 12113669 14 [2, 2, 7, 432631] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩) (by decide))⟩
private theorem exists_3475 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 3475 = p + OMA.S_oeis_a218754.c 3475 * q ∧ 2 * q ≤ 3475 ∧ (p ^ 2 + 3 * p * q + q ^ 2).Prime :=
  by exact ⟨3449, 13, (by norm_num), by norm_num, by decide, by norm_num, (lucas_prime 12030281 3 [2, 2, 2, 5, 300757] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩) (by decide))⟩
private theorem exists_3476 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 3476 = p + OMA.S_oeis_a218754.c 3476 * q ∧ 2 * q ≤ 3476 ∧ (p ^ 2 + 3 * p * q + q ^ 2).Prime :=
  by exact ⟨3169, 307, (by norm_num), by norm_num, by decide, by norm_num, (lucas_prime 13055459 2 [2, 13, 502133] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩) (by decide))⟩
private theorem exists_3477 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 3477 = p + OMA.S_oeis_a218754.c 3477 * q ∧ 2 * q ≤ 3477 ∧ (p ^ 2 + 3 * p * q + q ^ 2).Prime :=
  by exact ⟨3467, 5, (by norm_num), by norm_num, by decide, by norm_num, (lucas_prime 12072119 11 [2, 179, 33721] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩) (by decide))⟩
private theorem exists_3478 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 3478 = p + OMA.S_oeis_a218754.c 3478 * q ∧ 2 * q ≤ 3478 ∧ (p ^ 2 + 3 * p * q + q ^ 2).Prime :=
  by exact ⟨2621, 857, (by norm_num), by norm_num, by decide, by norm_num, (lucas_prime 14342681 7 [2, 2, 2, 5, 11, 37, 881] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩)⟩) (by decide))⟩
private theorem exists_3479 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 3479 = p + OMA.S_oeis_a218754.c 3479 * q ∧ 2 * q ≤ 3479 ∧ (p ^ 2 + 3 * p * q + q ^ 2).Prime :=
  by exact ⟨3301, 89, (by norm_num), by norm_num, by decide, by norm_num, (lucas_prime 11785889 3 [2, 2, 2, 2, 2, 97, 3797] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩)⟩) (by decide))⟩
private theorem exists_3480 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 3480 = p + OMA.S_oeis_a218754.c 3480 * q ∧ 2 * q ≤ 3480 ∧ (p ^ 2 + 3 * p * q + q ^ 2).Prime :=
  by exact ⟨3463, 17, (by norm_num), by norm_num, by decide, by norm_num, (lucas_prime 12169271 7 [2, 5, 29, 29, 1447] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩) (by decide))⟩
private theorem exists_3481 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 3481 = p + OMA.S_oeis_a218754.c 3481 * q ∧ 2 * q ≤ 3481 ∧ (p ^ 2 + 3 * p * q + q ^ 2).Prime :=
  by exact ⟨3359, 61, (by norm_num), by norm_num, by decide, by norm_num, (lucas_prime 11901299 2 [2, 5950649] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩) (by decide))⟩
private theorem exists_3482 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 3482 = p + OMA.S_oeis_a218754.c 3482 * q ∧ 2 * q ≤ 3482 ∧ (p ^ 2 + 3 * p * q + q ^ 2).Prime :=
  by exact ⟨3253, 229, (by norm_num), by norm_num, by decide, by norm_num, (lucas_prime 12869261 2 [2, 2, 5, 643463] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩) (by decide))⟩
private theorem exists_3483 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 3483 = p + OMA.S_oeis_a218754.c 3483 * q ∧ 2 * q ≤ 3483 ∧ (p ^ 2 + 3 * p * q + q ^ 2).Prime :=
  by exact ⟨3449, 17, (by norm_num), by norm_num, by decide, by norm_num, (lucas_prime 12071789 2 [2, 2, 3017947] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩) (by decide))⟩
private theorem exists_3484 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 3484 = p + OMA.S_oeis_a218754.c 3484 * q ∧ 2 * q ≤ 3484 ∧ (p ^ 2 + 3 * p * q + q ^ 2).Prime :=
  by exact ⟨3461, 23, (by norm_num), by norm_num, by decide, by norm_num, (lucas_prime 12217859 2 [2, 6108929] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩) (by decide))⟩
private theorem exists_3485 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 3485 = p + OMA.S_oeis_a218754.c 3485 * q ∧ 2 * q ≤ 3485 ∧ (p ^ 2 + 3 * p * q + q ^ 2).Prime :=
  by exact ⟨2371, 557, (by norm_num), by norm_num, by decide, by norm_num, (lucas_prime 9893831 23 [2, 5, 17, 58199] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩) (by decide))⟩
private theorem exists_3486 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 3486 = p + OMA.S_oeis_a218754.c 3486 * q ∧ 2 * q ≤ 3486 ∧ (p ^ 2 + 3 * p * q + q ^ 2).Prime :=
  by exact ⟨3469, 17, (by norm_num), by norm_num, by decide, by norm_num, (lucas_prime 12211169 3 [2, 2, 2, 2, 2, 17, 22447] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩)⟩) (by decide))⟩
private theorem exists_3487 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 3487 = p + OMA.S_oeis_a218754.c 3487 * q ∧ 2 * q ≤ 3487 ∧ (p ^ 2 + 3 * p * q + q ^ 2).Prime :=
  by exact ⟨3461, 13, (by norm_num), by norm_num, by decide, by norm_num, (lucas_prime 12113669 14 [2, 2, 7, 432631] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩) (by decide))⟩
private theorem exists_3488 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 3488 = p + OMA.S_oeis_a218754.c 3488 * q ∧ 2 * q ≤ 3488 ∧ (p ^ 2 + 3 * p * q + q ^ 2).Prime :=
  by exact ⟨3457, 31, (by norm_num), by norm_num, by decide, by norm_num, (lucas_prime 12273311 7 [2, 5, 7, 175333] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩) (by decide))⟩
private theorem exists_3489 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 3489 = p + OMA.S_oeis_a218754.c 3489 * q ∧ 2 * q ≤ 3489 ∧ (p ^ 2 + 3 * p * q + q ^ 2).Prime :=
  by exact ⟨2791, 349, (by norm_num), by norm_num, by decide, by norm_num, (lucas_prime 10833659 2 [2, 11, 17, 83, 349] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩) (by decide))⟩
private theorem exists_3490 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 3490 = p + OMA.S_oeis_a218754.c 3490 * q ∧ 2 * q ≤ 3490 ∧ (p ^ 2 + 3 * p * q + q ^ 2).Prime :=
  by exact ⟨3461, 29, (by norm_num), by norm_num, by decide, by norm_num, (lucas_prime 12280469 2 [2, 2, 3070117] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩) (by decide))⟩
private theorem exists_3491 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 3491 = p + OMA.S_oeis_a218754.c 3491 * q ∧ 2 * q ≤ 3491 ∧ (p ^ 2 + 3 * p * q + q ^ 2).Prime :=
  by exact ⟨3433, 29, (by norm_num), by norm_num, by decide, by norm_num, (lucas_prime 12085001 3 [2, 2, 2, 5, 5, 5, 5, 2417] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩) (by decide))⟩
private theorem exists_3492 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 3492 = p + OMA.S_oeis_a218754.c 3492 * q ∧ 2 * q ≤ 3492 ∧ (p ^ 2 + 3 * p * q + q ^ 2).Prime :=
  by exact ⟨3433, 59, (by norm_num), by norm_num, by decide, by norm_num, (lucas_prime 12396611 2 [2, 5, 1239661] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩) (by decide))⟩
private theorem exists_3493 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 3493 = p + OMA.S_oeis_a218754.c 3493 * q ∧ 2 * q ≤ 3493 ∧ (p ^ 2 + 3 * p * q + q ^ 2).Prime :=
  by exact ⟨2579, 457, (by norm_num), by norm_num, by decide, by norm_num, (lucas_prime 10395899 2 [2, 131, 39679] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩) (by decide))⟩
private theorem exists_3494 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 3494 = p + OMA.S_oeis_a218754.c 3494 * q ∧ 2 * q ≤ 3494 ∧ (p ^ 2 + 3 * p * q + q ^ 2).Prime :=
  by exact ⟨3491, 3, (by norm_num), by norm_num, by decide, by norm_num, (lucas_prime 12218509 6 [2, 2, 3, 3, 97, 3499] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩) (by decide))⟩
private theorem exists_3495 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 3495 = p + OMA.S_oeis_a218754.c 3495 * q ∧ 2 * q ≤ 3495 ∧ (p ^ 2 + 3 * p * q + q ^ 2).Prime :=
  by exact ⟨3413, 41, (by norm_num), by norm_num, by decide, by norm_num, (lucas_prime 12070049 3 [2, 2, 2, 2, 2, 347, 1087] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩)⟩) (by decide))⟩
private theorem exists_3496 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 3496 = p + OMA.S_oeis_a218754.c 3496 * q ∧ 2 * q ≤ 3496 ∧ (p ^ 2 + 3 * p * q + q ^ 2).Prime :=
  by exact ⟨3407, 89, (by norm_num), by norm_num, by decide, by norm_num, (lucas_prime 12525239 11 [2, 11, 149, 3821] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩) (by decide))⟩
private theorem exists_3497 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 3497 = p + OMA.S_oeis_a218754.c 3497 * q ∧ 2 * q ≤ 3497 ∧ (p ^ 2 + 3 * p * q + q ^ 2).Prime :=
  by exact ⟨3491, 3, (by norm_num), by norm_num, by decide, by norm_num, (lucas_prime 12218509 6 [2, 2, 3, 3, 97, 3499] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩) (by decide))⟩
private theorem exists_3498 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 3498 = p + OMA.S_oeis_a218754.c 3498 * q ∧ 2 * q ≤ 3498 ∧ (p ^ 2 + 3 * p * q + q ^ 2).Prime :=
  by exact ⟨3467, 31, (by norm_num), by norm_num, by decide, by norm_num, (lucas_prime 12343481 3 [2, 2, 2, 5, 308587] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩) (by decide))⟩
private theorem exists_3499 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 3499 = p + OMA.S_oeis_a218754.c 3499 * q ∧ 2 * q ≤ 3499 ∧ (p ^ 2 + 3 * p * q + q ^ 2).Prime :=
  by exact ⟨3041, 229, (by norm_num), by norm_num, by decide, by norm_num, (lucas_prime 11389289 3 [2, 2, 2, 641, 2221] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩) (by decide))⟩
private theorem exists_3500 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 3500 = p + OMA.S_oeis_a218754.c 3500 * q ∧ 2 * q ≤ 3500 ∧ (p ^ 2 + 3 * p * q + q ^ 2).Prime :=
  by exact ⟨3469, 31, (by norm_num), by norm_num, by decide, by norm_num, (lucas_prime 12357539 2 [2, 17, 29, 83, 151] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩) (by decide))⟩
private theorem exists_3501 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 3501 = p + OMA.S_oeis_a218754.c 3501 * q ∧ 2 * q ≤ 3501 ∧ (p ^ 2 + 3 * p * q + q ^ 2).Prime :=
  by exact ⟨3359, 71, (by norm_num), by norm_num, by decide, by norm_num, (lucas_prime 12003389 2 [2, 2, 3000847] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩) (by decide))⟩
private theorem exists_3502 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 3502 = p + OMA.S_oeis_a218754.c 3502 * q ∧ 2 * q ≤ 3502 ∧ (p ^ 2 + 3 * p * q + q ^ 2).Prime :=
  by exact ⟨3499, 3, (by norm_num), by norm_num, by decide, by norm_num, (lucas_prime 12274501 14 [2, 2, 3, 5, 5, 5, 7, 7, 167] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩) (by decide))⟩
private theorem exists_3503 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 3503 = p + OMA.S_oeis_a218754.c 3503 * q ∧ 2 * q ≤ 3503 ∧ (p ^ 2 + 3 * p * q + q ^ 2).Prime :=
  by exact ⟨3469, 17, (by norm_num), by norm_num, by decide, by norm_num, (lucas_prime 12211169 3 [2, 2, 2, 2, 2, 17, 22447] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩)⟩) (by decide))⟩
private theorem exists_3504 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 3504 = p + OMA.S_oeis_a218754.c 3504 * q ∧ 2 * q ≤ 3504 ∧ (p ^ 2 + 3 * p * q + q ^ 2).Prime :=
  by exact ⟨3461, 43, (by norm_num), by norm_num, by decide, by norm_num, (lucas_prime 12426839 37 [2, 101, 61519] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩) (by decide))⟩
private theorem exists_3505 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 3505 = p + OMA.S_oeis_a218754.c 3505 * q ∧ 2 * q ≤ 3505 ∧ (p ^ 2 + 3 * p * q + q ^ 2).Prime :=
  by exact ⟨3499, 3, (by norm_num), by norm_num, by decide, by norm_num, (lucas_prime 12274501 14 [2, 2, 3, 5, 5, 5, 7, 7, 167] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩) (by decide))⟩
private theorem exists_3506 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 3506 = p + OMA.S_oeis_a218754.c 3506 * q ∧ 2 * q ≤ 3506 ∧ (p ^ 2 + 3 * p * q + q ^ 2).Prime :=
  by exact ⟨3499, 7, (by norm_num), by norm_num, by decide, by norm_num, (lucas_prime 12316529 3 [2, 2, 2, 2, 7, 277, 397] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩)⟩) (by decide))⟩
private theorem exists_3507 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 3507 = p + OMA.S_oeis_a218754.c 3507 * q ∧ 2 * q ≤ 3507 ∧ (p ^ 2 + 3 * p * q + q ^ 2).Prime :=
  by exact ⟨3461, 23, (by norm_num), by norm_num, by decide, by norm_num, (lucas_prime 12217859 2 [2, 6108929] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩) (by decide))⟩
private theorem exists_3508 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 3508 = p + OMA.S_oeis_a218754.c 3508 * q ∧ 2 * q ≤ 3508 ∧ (p ^ 2 + 3 * p * q + q ^ 2).Prime :=
  by exact ⟨3491, 17, (by norm_num), by norm_num, by decide, by norm_num, (lucas_prime 12365411 2 [2, 5, 1236541] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩) (by decide))⟩
private theorem exists_3509 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 3509 = p + OMA.S_oeis_a218754.c 3509 * q ∧ 2 * q ≤ 3509 ∧ (p ^ 2 + 3 * p * q + q ^ 2).Prime :=
  by exact ⟨3391, 59, (by norm_num), by norm_num, by decide, by norm_num, (lucas_prime 12102569 3 [2, 2, 2, 389, 3889] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩) (by decide))⟩
private theorem exists_3510 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 3510 = p + OMA.S_oeis_a218754.c 3510 * q ∧ 2 * q ≤ 3510 ∧ (p ^ 2 + 3 * p * q + q ^ 2).Prime :=
  by exact ⟨3467, 43, (by norm_num), by norm_num, by decide, by norm_num, (lucas_prime 12469181 3 [2, 2, 5, 103, 6053] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩) (by decide))⟩
private theorem exists_3511 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 3511 = p + OMA.S_oeis_a218754.c 3511 * q ∧ 2 * q ≤ 3511 ∧ (p ^ 2 + 3 * p * q + q ^ 2).Prime :=
  by exact ⟨2633, 439, (by norm_num), by norm_num, by decide, by norm_num, (lucas_prime 10593071 11 [2, 5, 19, 127, 439] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩) (by decide))⟩
private theorem exists_3512 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 3512 = p + OMA.S_oeis_a218754.c 3512 * q ∧ 2 * q ≤ 3512 ∧ (p ^ 2 + 3 * p * q + q ^ 2).Prime :=
  by exact ⟨3319, 193, (by norm_num), by norm_num, by decide, by norm_num, (lucas_prime 12974711 7 [2, 5, 7, 7, 26479] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩) (by decide))⟩
private theorem exists_3513 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 3513 = p + OMA.S_oeis_a218754.c 3513 * q ∧ 2 * q ≤ 3513 ∧ (p ^ 2 + 3 * p * q + q ^ 2).Prime :=
  by exact ⟨3499, 7, (by norm_num), by norm_num, by decide, by norm_num, (lucas_prime 12316529 3 [2, 2, 2, 2, 7, 277, 397] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩)⟩) (by decide))⟩
private theorem exists_3514 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 3514 = p + OMA.S_oeis_a218754.c 3514 * q ∧ 2 * q ≤ 3514 ∧ (p ^ 2 + 3 * p * q + q ^ 2).Prime :=
  by exact ⟨3323, 191, (by norm_num), by norm_num, by decide, by norm_num, (lucas_prime 12982889 3 [2, 2, 2, 1622861] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩) (by decide))⟩
private theorem exists_3515 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 3515 = p + OMA.S_oeis_a218754.c 3515 * q ∧ 2 * q ≤ 3515 ∧ (p ^ 2 + 3 * p * q + q ^ 2).Prime :=
  by exact ⟨3433, 41, (by norm_num), by norm_num, by decide, by norm_num, (lucas_prime 12209429 3 [2, 2, 7, 7, 7, 11, 809] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩)⟩) (by decide))⟩
private theorem exists_3516 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 3516 = p + OMA.S_oeis_a218754.c 3516 * q ∧ 2 * q ≤ 3516 ∧ (p ^ 2 + 3 * p * q + q ^ 2).Prime :=
  by exact ⟨3407, 109, (by norm_num), by norm_num, by decide, by norm_num, (lucas_prime 12733619 2 [2, 67, 95027] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩) (by decide))⟩
private theorem exists_3517 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 3517 = p + OMA.S_oeis_a218754.c 3517 * q ∧ 2 * q ≤ 3517 ∧ (p ^ 2 + 3 * p * q + q ^ 2).Prime :=
  by exact ⟨71, 1723, (by norm_num), by norm_num, by decide, by norm_num, (lucas_prime 3340769 3 [2, 2, 2, 2, 2, 104399] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩) (by decide))⟩
private theorem exists_3518 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 3518 = p + OMA.S_oeis_a218754.c 3518 * q ∧ 2 * q ≤ 3518 ∧ (p ^ 2 + 3 * p * q + q ^ 2).Prime :=
  by exact ⟨3181, 337, (by norm_num), by norm_num, by decide, by norm_num, (lucas_prime 13448321 3 [2, 2, 2, 2, 2, 2, 2, 5, 21013] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩) (by decide))⟩
private theorem exists_3519 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 3519 = p + OMA.S_oeis_a218754.c 3519 * q ∧ 2 * q ≤ 3519 ∧ (p ^ 2 + 3 * p * q + q ^ 2).Prime :=
  by exact ⟨3461, 29, (by norm_num), by norm_num, by decide, by norm_num, (lucas_prime 12280469 2 [2, 2, 3070117] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩) (by decide))⟩
private theorem exists_3520 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 3520 = p + OMA.S_oeis_a218754.c 3520 * q ∧ 2 * q ≤ 3520 ∧ (p ^ 2 + 3 * p * q + q ^ 2).Prime :=
  by exact ⟨3413, 107, (by norm_num), by norm_num, by decide, by norm_num, (lucas_prime 12755591 7 [2, 5, 1275559] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩) (by decide))⟩
private theorem exists_3521 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 3521 = p + OMA.S_oeis_a218754.c 3521 * q ∧ 2 * q ≤ 3521 ∧ (p ^ 2 + 3 * p * q + q ^ 2).Prime :=
  by exact ⟨3319, 101, (by norm_num), by norm_num, by decide, by norm_num, (lucas_prime 12031619 2 [2, 1201, 5009] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩) (by decide))⟩
private theorem exists_3522 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 3522 = p + OMA.S_oeis_a218754.c 3522 * q ∧ 2 * q ≤ 3522 ∧ (p ^ 2 + 3 * p * q + q ^ 2).Prime :=
  by exact ⟨3499, 23, (by norm_num), by norm_num, by decide, by norm_num, (lucas_prime 12484961 3 [2, 2, 2, 2, 2, 5, 78031] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩)⟩) (by decide))⟩
private theorem exists_3523 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 3523 = p + OMA.S_oeis_a218754.c 3523 * q ∧ 2 * q ≤ 3523 ∧ (p ^ 2 + 3 * p * q + q ^ 2).Prime :=
  by exact ⟨3389, 67, (by norm_num), by norm_num, by decide, by norm_num, (lucas_prime 12170999 7 [2, 7, 73, 11909] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩) (by decide))⟩
private theorem exists_3524 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 3524 = p + OMA.S_oeis_a218754.c 3524 * q ∧ 2 * q ≤ 3524 ∧ (p ^ 2 + 3 * p * q + q ^ 2).Prime :=
  by exact ⟨3331, 193, (by norm_num), by norm_num, by decide, by norm_num, (lucas_prime 13061459 2 [2, 157, 41597] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩) (by decide))⟩
private theorem exists_3525 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 3525 = p + OMA.S_oeis_a218754.c 3525 * q ∧ 2 * q ≤ 3525 ∧ (p ^ 2 + 3 * p * q + q ^ 2).Prime :=
  by exact ⟨3491, 17, (by norm_num), by norm_num, by decide, by norm_num, (lucas_prime 12365411 2 [2, 5, 1236541] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩) (by decide))⟩
private theorem exists_3526 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 3526 = p + OMA.S_oeis_a218754.c 3526 * q ∧ 2 * q ≤ 3526 ∧ (p ^ 2 + 3 * p * q + q ^ 2).Prime :=
  by exact ⟨3389, 137, (by norm_num), by norm_num, by decide, by norm_num, (lucas_prime 12896969 3 [2, 2, 2, 7, 230303] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩) (by decide))⟩
private theorem exists_3527 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 3527 = p + OMA.S_oeis_a218754.c 3527 * q ∧ 2 * q ≤ 3527 ∧ (p ^ 2 + 3 * p * q + q ^ 2).Prime :=
  by exact ⟨3301, 113, (by norm_num), by norm_num, by decide, by norm_num, (lucas_prime 12028409 3 [2, 2, 2, 7, 347, 619] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩) (by decide))⟩
private theorem exists_3528 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 3528 = p + OMA.S_oeis_a218754.c 3528 * q ∧ 2 * q ≤ 3528 ∧ (p ^ 2 + 3 * p * q + q ^ 2).Prime :=
  by exact ⟨3517, 11, (by norm_num), by norm_num, by decide, by norm_num, (lucas_prime 12485471 13 [2, 5, 19, 65713] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩) (by decide))⟩
private theorem exists_3529 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 3529 = p + OMA.S_oeis_a218754.c 3529 * q ∧ 2 * q ≤ 3529 ∧ (p ^ 2 + 3 * p * q + q ^ 2).Prime :=
  by exact ⟨3467, 31, (by norm_num), by norm_num, by decide, by norm_num, (lucas_prime 12343481 3 [2, 2, 2, 5, 308587] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩) (by decide))⟩
private theorem exists_3530 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 3530 = p + OMA.S_oeis_a218754.c 3530 * q ∧ 2 * q ≤ 3530 ∧ (p ^ 2 + 3 * p * q + q ^ 2).Prime :=
  by exact ⟨3511, 19, (by norm_num), by norm_num, by decide, by norm_num, (lucas_prime 12527609 3 [2, 2, 2, 37, 42323] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩) (by decide))⟩
private theorem exists_3531 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 3531 = p + OMA.S_oeis_a218754.c 3531 * q ∧ 2 * q ≤ 3531 ∧ (p ^ 2 + 3 * p * q + q ^ 2).Prime :=
  by exact ⟨3469, 31, (by norm_num), by norm_num, by decide, by norm_num, (lucas_prime 12357539 2 [2, 17, 29, 83, 151] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩) (by decide))⟩
private theorem exists_3532 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 3532 = p + OMA.S_oeis_a218754.c 3532 * q ∧ 2 * q ≤ 3532 ∧ (p ^ 2 + 3 * p * q + q ^ 2).Prime :=
  by exact ⟨3089, 443, (by norm_num), by norm_num, by decide, by norm_num, (lucas_prime 13843451 2 [2, 5, 5, 276869] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩) (by decide))⟩
private theorem exists_3533 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 3533 = p + OMA.S_oeis_a218754.c 3533 * q ∧ 2 * q ≤ 3533 ∧ (p ^ 2 + 3 * p * q + q ^ 2).Prime :=
  by exact ⟨3187, 173, (by norm_num), by norm_num, by decide, by norm_num, (lucas_prime 11840951 11 [2, 5, 5, 11, 21529] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩) (by decide))⟩
private theorem exists_3534 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 3534 = p + OMA.S_oeis_a218754.c 3534 * q ∧ 2 * q ≤ 3534 ∧ (p ^ 2 + 3 * p * q + q ^ 2).Prime :=
  by exact ⟨3491, 43, (by norm_num), by norm_num, by decide, by norm_num, (lucas_prime 12639269 2 [2, 2, 107, 29531] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩) (by decide))⟩
private theorem exists_3535 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 3535 = p + OMA.S_oeis_a218754.c 3535 * q ∧ 2 * q ≤ 3535 ∧ (p ^ 2 + 3 * p * q + q ^ 2).Prime :=
  by exact ⟨3329, 103, (by norm_num), by norm_num, by decide, by norm_num, (lucas_prime 12121511 19 [2, 5, 17, 113, 631] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩) (by decide))⟩
private theorem exists_3536 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 3536 = p + OMA.S_oeis_a218754.c 3536 * q ∧ 2 * q ≤ 3536 ∧ (p ^ 2 + 3 * p * q + q ^ 2).Prime :=
  by exact ⟨3517, 19, (by norm_num), by norm_num, by decide, by norm_num, (lucas_prime 12570119 7 [2, 11, 571369] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩) (by decide))⟩
private theorem exists_3537 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 3537 = p + OMA.S_oeis_a218754.c 3537 * q ∧ 2 * q ≤ 3537 ∧ (p ^ 2 + 3 * p * q + q ^ 2).Prime :=
  by exact ⟨3463, 37, (by norm_num), by norm_num, by decide, by norm_num, (lucas_prime 12378131 10 [2, 5, 1237813] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩) (by decide))⟩
private theorem exists_3538 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 3538 = p + OMA.S_oeis_a218754.c 3538 * q ∧ 2 * q ≤ 3538 ∧ (p ^ 2 + 3 * p * q + q ^ 2).Prime :=
  by exact ⟨3527, 11, (by norm_num), by norm_num, by decide, by norm_num, (lucas_prime 12556241 3 [2, 2, 2, 2, 5, 31, 61, 83] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩) (by decide))⟩
private theorem exists_3539 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 3539 = p + OMA.S_oeis_a218754.c 3539 * q ∧ 2 * q ≤ 3539 ∧ (p ^ 2 + 3 * p * q + q ^ 2).Prime :=
  by exact ⟨3517, 11, (by norm_num), by norm_num, by decide, by norm_num, (lucas_prime 12485471 13 [2, 5, 19, 65713] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩) (by decide))⟩
private theorem exists_3540 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 3540 = p + OMA.S_oeis_a218754.c 3540 * q ∧ 2 * q ≤ 3540 ∧ (p ^ 2 + 3 * p * q + q ^ 2).Prime :=
  by exact ⟨3533, 7, (by norm_num), by norm_num, by decide, by norm_num, (lucas_prime 12556331 6 [2, 5, 1255633] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩) (by decide))⟩
private theorem exists_3541 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 3541 = p + OMA.S_oeis_a218754.c 3541 * q ∧ 2 * q ≤ 3541 ∧ (p ^ 2 + 3 * p * q + q ^ 2).Prime :=
  by exact ⟨3323, 109, (by norm_num), by norm_num, by decide, by norm_num, (lucas_prime 12140831 29 [2, 5, 13, 61, 1531] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩) (by decide))⟩
private theorem exists_3542 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 3542 = p + OMA.S_oeis_a218754.c 3542 * q ∧ 2 * q ≤ 3542 ∧ (p ^ 2 + 3 * p * q + q ^ 2).Prime :=
  by exact ⟨3539, 3, (by norm_num), by norm_num, by decide, by norm_num, (lucas_prime 12556381 2 [2, 2, 3, 5, 59, 3547] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩) (by decide))⟩
private theorem exists_3543 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 3543 = p + OMA.S_oeis_a218754.c 3543 * q ∧ 2 * q ≤ 3543 ∧ (p ^ 2 + 3 * p * q + q ^ 2).Prime :=
  by exact ⟨3539, 2, (by norm_num), by norm_num, by decide, by norm_num, (lucas_prime 12545759 7 [2, 6272879] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩) (by decide))⟩
private theorem exists_3544 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 3544 = p + OMA.S_oeis_a218754.c 3544 * q ∧ 2 * q ≤ 3544 ∧ (p ^ 2 + 3 * p * q + q ^ 2).Prime :=
  by exact ⟨3251, 293, (by norm_num), by norm_num, by decide, by norm_num, (lucas_prime 13512479 7 [2, 7, 965177] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩) (by decide))⟩
private theorem exists_3545 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 3545 = p + OMA.S_oeis_a218754.c 3545 * q ∧ 2 * q ≤ 3545 ∧ (p ^ 2 + 3 * p * q + q ^ 2).Prime :=
  by exact ⟨3539, 3, (by norm_num), by norm_num, by decide, by norm_num, (lucas_prime 12556381 2 [2, 2, 3, 5, 59, 3547] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩) (by decide))⟩
private theorem exists_3546 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 3546 = p + OMA.S_oeis_a218754.c 3546 * q ∧ 2 * q ≤ 3546 ∧ (p ^ 2 + 3 * p * q + q ^ 2).Prime :=
  by exact ⟨3517, 29, (by norm_num), by norm_num, by decide, by norm_num, (lucas_prime 12676109 2 [2, 2, 3169027] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩) (by decide))⟩
private theorem exists_3547 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 3547 = p + OMA.S_oeis_a218754.c 3547 * q ∧ 2 * q ≤ 3547 ∧ (p ^ 2 + 3 * p * q + q ^ 2).Prime :=
  by exact ⟨3533, 7, (by norm_num), by norm_num, by decide, by norm_num, (lucas_prime 12556331 6 [2, 5, 1255633] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩) (by decide))⟩
private theorem exists_3548 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 3548 = p + OMA.S_oeis_a218754.c 3548 * q ∧ 2 * q ≤ 3548 ∧ (p ^ 2 + 3 * p * q + q ^ 2).Prime :=
  by exact ⟨3391, 157, (by norm_num), by norm_num, by decide, by norm_num, (lucas_prime 13120691 6 [2, 5, 11, 181, 659] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩) (by decide))⟩
private theorem exists_3549 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 3549 = p + OMA.S_oeis_a218754.c 3549 * q ∧ 2 * q ≤ 3549 ∧ (p ^ 2 + 3 * p * q + q ^ 2).Prime :=
  by exact ⟨3527, 11, (by norm_num), by norm_num, by decide, by norm_num, (lucas_prime 12556241 3 [2, 2, 2, 2, 5, 31, 61, 83] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩) (by decide))⟩
private theorem exists_3550 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 3550 = p + OMA.S_oeis_a218754.c 3550 * q ∧ 2 * q ≤ 3550 ∧ (p ^ 2 + 3 * p * q + q ^ 2).Prime :=
  by exact ⟨3539, 11, (by norm_num), by norm_num, by decide, by norm_num, (lucas_prime 12641429 2 [2, 2, 31, 97, 1051] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩) (by decide))⟩
private theorem exists_3551 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 3551 = p + OMA.S_oeis_a218754.c 3551 * q ∧ 2 * q ≤ 3551 ∧ (p ^ 2 + 3 * p * q + q ^ 2).Prime :=
  by exact ⟨3433, 59, (by norm_num), by norm_num, by decide, by norm_num, (lucas_prime 12396611 2 [2, 5, 1239661] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩) (by decide))⟩
private theorem exists_3552 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 3552 = p + OMA.S_oeis_a218754.c 3552 * q ∧ 2 * q ≤ 3552 ∧ (p ^ 2 + 3 * p * q + q ^ 2).Prime :=
  by exact ⟨3547, 5, (by norm_num), by norm_num, by decide, by norm_num, (lucas_prime 12634439 11 [2, 6317219] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩) (by decide))⟩
private theorem exists_3553 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 3553 = p + OMA.S_oeis_a218754.c 3553 * q ∧ 2 * q ≤ 3553 ∧ (p ^ 2 + 3 * p * q + q ^ 2).Prime :=
  by exact ⟨3467, 43, (by norm_num), by norm_num, by decide, by norm_num, (lucas_prime 12469181 3 [2, 2, 5, 103, 6053] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩) (by decide))⟩
private theorem exists_3554 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 3554 = p + OMA.S_oeis_a218754.c 3554 * q ∧ 2 * q ≤ 3554 ∧ (p ^ 2 + 3 * p * q + q ^ 2).Prime :=
  by exact ⟨3541, 13, (by norm_num), by norm_num, by decide, by norm_num, (lucas_prime 12676949 2 [2, 2, 3169237] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩) (by decide))⟩
private theorem exists_3555 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 3555 = p + OMA.S_oeis_a218754.c 3555 * q ∧ 2 * q ≤ 3555 ∧ (p ^ 2 + 3 * p * q + q ^ 2).Prime :=
  by exact ⟨3517, 19, (by norm_num), by norm_num, by decide, by norm_num, (lucas_prime 12570119 7 [2, 11, 571369] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩) (by decide))⟩
private theorem exists_3556 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 3556 = p + OMA.S_oeis_a218754.c 3556 * q ∧ 2 * q ≤ 3556 ∧ (p ^ 2 + 3 * p * q + q ^ 2).Prime :=
  by exact ⟨3527, 29, (by norm_num), by norm_num, by decide, by norm_num, (lucas_prime 12747419 2 [2, 6373709] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩) (by decide))⟩
private theorem exists_3557 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 3557 = p + OMA.S_oeis_a218754.c 3557 * q ∧ 2 * q ≤ 3557 ∧ (p ^ 2 + 3 * p * q + q ^ 2).Prime :=
  by exact ⟨3547, 5, (by norm_num), by norm_num, by decide, by norm_num, (lucas_prime 12634439 11 [2, 6317219] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩) (by decide))⟩
private theorem exists_3558 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 3558 = p + OMA.S_oeis_a218754.c 3558 * q ∧ 2 * q ≤ 3558 ∧ (p ^ 2 + 3 * p * q + q ^ 2).Prime :=
  by exact ⟨3517, 41, (by norm_num), by norm_num, by decide, by norm_num, (lucas_prime 12803561 3 [2, 2, 2, 5, 7, 11, 4157] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩)⟩) (by decide))⟩
private theorem exists_3559 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 3559 = p + OMA.S_oeis_a218754.c 3559 * q ∧ 2 * q ≤ 3559 ∧ (p ^ 2 + 3 * p * q + q ^ 2).Prime :=
  by exact ⟨3257, 151, (by norm_num), by norm_num, by decide, by norm_num, (lucas_prime 12106271 7 [2, 5, 11, 157, 701] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩) (by decide))⟩
private theorem exists_3560 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 3560 = p + OMA.S_oeis_a218754.c 3560 * q ∧ 2 * q ≤ 3560 ∧ (p ^ 2 + 3 * p * q + q ^ 2).Prime :=
  by exact ⟨3463, 97, (by norm_num), by norm_num, by decide, by norm_num, (lucas_prime 13009511 7 [2, 5, 283, 4597] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩) (by decide))⟩
private theorem exists_3561 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 3561 = p + OMA.S_oeis_a218754.c 3561 * q ∧ 2 * q ≤ 3561 ∧ (p ^ 2 + 3 * p * q + q ^ 2).Prime :=
  by exact ⟨3539, 11, (by norm_num), by norm_num, by decide, by norm_num, (lucas_prime 12641429 2 [2, 2, 31, 97, 1051] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩) (by decide))⟩
private theorem exists_3562 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 3562 = p + OMA.S_oeis_a218754.c 3562 * q ∧ 2 * q ≤ 3562 ∧ (p ^ 2 + 3 * p * q + q ^ 2).Prime :=
  by exact ⟨3533, 29, (by norm_num), by norm_num, by decide, by norm_num, (lucas_prime 12790301 2 [2, 2, 5, 5, 23, 67, 83] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩)⟩) (by decide))⟩
private theorem exists_3563 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 3563 = p + OMA.S_oeis_a218754.c 3563 * q ∧ 2 * q ≤ 3563 ∧ (p ^ 2 + 3 * p * q + q ^ 2).Prime :=
  by exact ⟨3517, 23, (by norm_num), by norm_num, by decide, by norm_num, (lucas_prime 12612491 2 [2, 5, 11, 114659] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩) (by decide))⟩
private theorem exists_3564 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 3564 = p + OMA.S_oeis_a218754.c 3564 * q ∧ 2 * q ≤ 3564 ∧ (p ^ 2 + 3 * p * q + q ^ 2).Prime :=
  by exact ⟨3559, 5, (by norm_num), by norm_num, by decide, by norm_num, (lucas_prime 12719891 2 [2, 5, 139, 9151] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩) (by decide))⟩
private theorem exists_3565 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 3565 = p + OMA.S_oeis_a218754.c 3565 * q ∧ 2 * q ≤ 3565 ∧ (p ^ 2 + 3 * p * q + q ^ 2).Prime :=
  by exact ⟨3539, 13, (by norm_num), by norm_num, by decide, by norm_num, (lucas_prime 12662711 17 [2, 5, 1266271] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩) (by decide))⟩
private theorem exists_3566 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 3566 = p + OMA.S_oeis_a218754.c 3566 * q ∧ 2 * q ≤ 3566 ∧ (p ^ 2 + 3 * p * q + q ^ 2).Prime :=
  by exact ⟨3499, 67, (by norm_num), by norm_num, by decide, by norm_num, (lucas_prime 12950789 2 [2, 2, 61, 53077] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩) (by decide))⟩
private theorem exists_3567 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 3567 = p + OMA.S_oeis_a218754.c 3567 * q ∧ 2 * q ≤ 3567 ∧ (p ^ 2 + 3 * p * q + q ^ 2).Prime :=
  by exact ⟨3541, 13, (by norm_num), by norm_num, by decide, by norm_num, (lucas_prime 12676949 2 [2, 2, 3169237] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩) (by decide))⟩
private theorem exists_3568 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 3568 = p + OMA.S_oeis_a218754.c 3568 * q ∧ 2 * q ≤ 3568 ∧ (p ^ 2 + 3 * p * q + q ^ 2).Prime :=
  by exact ⟨3461, 107, (by norm_num), by norm_num, by decide, by norm_num, (lucas_prime 13100951 17 [2, 5, 5, 59, 4441] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩) (by decide))⟩
private theorem exists_3569 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 3569 = p + OMA.S_oeis_a218754.c 3569 * q ∧ 2 * q ≤ 3569 ∧ (p ^ 2 + 3 * p * q + q ^ 2).Prime :=
  by exact ⟨3559, 5, (by norm_num), by norm_num, by decide, by norm_num, (lucas_prime 12719891 2 [2, 5, 139, 9151] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩) (by decide))⟩
private theorem exists_3570 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 3570 = p + OMA.S_oeis_a218754.c 3570 * q ∧ 2 * q ≤ 3570 ∧ (p ^ 2 + 3 * p * q + q ^ 2).Prime :=
  by exact ⟨3541, 29, (by norm_num), by norm_num, by decide, by norm_num, (lucas_prime 12847589 2 [2, 2, 13, 247069] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩) (by decide))⟩
private theorem exists_3571 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 3571 = p + OMA.S_oeis_a218754.c 3571 * q ∧ 2 * q ≤ 3571 ∧ (p ^ 2 + 3 * p * q + q ^ 2).Prime :=
  by exact ⟨3533, 19, (by norm_num), by norm_num, by decide, by norm_num, (lucas_prime 12683831 17 [2, 5, 19, 241, 277] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩) (by decide))⟩
private theorem exists_3572 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 3572 = p + OMA.S_oeis_a218754.c 3572 * q ∧ 2 * q ≤ 3572 ∧ (p ^ 2 + 3 * p * q + q ^ 2).Prime :=
  by exact ⟨3499, 73, (by norm_num), by norm_num, by decide, by norm_num, (lucas_prime 13014611 6 [2, 5, 7, 185923] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩) (by decide))⟩
private theorem exists_3573 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 3573 = p + OMA.S_oeis_a218754.c 3573 * q ∧ 2 * q ≤ 3573 ∧ (p ^ 2 + 3 * p * q + q ^ 2).Prime :=
  by exact ⟨3499, 37, (by norm_num), by norm_num, by decide, by norm_num, (lucas_prime 12632759 19 [2, 19, 332441] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩) (by decide))⟩
private theorem exists_3574 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 3574 = p + OMA.S_oeis_a218754.c 3574 * q ∧ 2 * q ≤ 3574 ∧ (p ^ 2 + 3 * p * q + q ^ 2).Prime :=
  by exact ⟨3533, 41, (by norm_num), by norm_num, by decide, by norm_num, (lucas_prime 12918329 3 [2, 2, 2, 19, 37, 2297] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩) (by decide))⟩
private theorem exists_3575 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 3575 = p + OMA.S_oeis_a218754.c 3575 * q ∧ 2 * q ≤ 3575 ∧ (p ^ 2 + 3 * p * q + q ^ 2).Prime :=
  by exact ⟨3571, 2, (by norm_num), by norm_num, by decide, by norm_num, (lucas_prime 12773471 7 [2, 5, 101, 12647] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩) (by decide))⟩
private theorem exists_3576 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 3576 = p + OMA.S_oeis_a218754.c 3576 * q ∧ 2 * q ≤ 3576 ∧ (p ^ 2 + 3 * p * q + q ^ 2).Prime :=
  by exact ⟨3467, 109, (by norm_num), by norm_num, by decide, by norm_num, (lucas_prime 13165679 7 [2, 6582839] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩) (by decide))⟩
private theorem exists_3577 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 3577 = p + OMA.S_oeis_a218754.c 3577 * q ∧ 2 * q ≤ 3577 ∧ (p ^ 2 + 3 * p * q + q ^ 2).Prime :=
  by exact ⟨3491, 43, (by norm_num), by norm_num, by decide, by norm_num, (lucas_prime 12639269 2 [2, 2, 107, 29531] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩) (by decide))⟩
private theorem exists_3578 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 3578 = p + OMA.S_oeis_a218754.c 3578 * q ∧ 2 * q ≤ 3578 ∧ (p ^ 2 + 3 * p * q + q ^ 2).Prime :=
  by exact ⟨3571, 7, (by norm_num), by norm_num, by decide, by norm_num, (lucas_prime 12827081 3 [2, 2, 2, 5, 7, 61, 751] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩)⟩) (by decide))⟩
private theorem exists_3579 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 3579 = p + OMA.S_oeis_a218754.c 3579 * q ∧ 2 * q ≤ 3579 ∧ (p ^ 2 + 3 * p * q + q ^ 2).Prime :=
  by exact ⟨3217, 181, (by norm_num), by norm_num, by decide, by norm_num, (lucas_prime 12128681 3 [2, 2, 2, 5, 303217] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩) (by decide))⟩
private theorem exists_3580 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 3580 = p + OMA.S_oeis_a218754.c 3580 * q ∧ 2 * q ≤ 3580 ∧ (p ^ 2 + 3 * p * q + q ^ 2).Prime :=
  by exact ⟨3539, 41, (by norm_num), by norm_num, by decide, by norm_num, (lucas_prime 12961499 2 [2, 11, 589159] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩) (by decide))⟩
private theorem exists_3581 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 3581 = p + OMA.S_oeis_a218754.c 3581 * q ∧ 2 * q ≤ 3581 ∧ (p ^ 2 + 3 * p * q + q ^ 2).Prime :=
  by exact ⟨3019, 281, (by norm_num), by norm_num, by decide, by norm_num, (lucas_prime 11738339 2 [2, 5869169] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩) (by decide))⟩
private theorem exists_3582 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 3582 = p + OMA.S_oeis_a218754.c 3582 * q ∧ 2 * q ≤ 3582 ∧ (p ^ 2 + 3 * p * q + q ^ 2).Prime :=
  by exact ⟨3539, 43, (by norm_num), by norm_num, by decide, by norm_num, (lucas_prime 12982901 2 [2, 2, 5, 5, 7, 17, 1091] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩)⟩) (by decide))⟩
private theorem exists_3583 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 3583 = p + OMA.S_oeis_a218754.c 3583 * q ∧ 2 * q ≤ 3583 ∧ (p ^ 2 + 3 * p * q + q ^ 2).Prime :=
  by exact ⟨3257, 163, (by norm_num), by norm_num, by decide, by norm_num, (lucas_prime 12227291 2 [2, 5, 1222729] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩) (by decide))⟩
private theorem exists_3584 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 3584 = p + OMA.S_oeis_a218754.c 3584 * q ∧ 2 * q ≤ 3584 ∧ (p ^ 2 + 3 * p * q + q ^ 2).Prime :=
  by exact ⟨3571, 13, (by norm_num), by norm_num, by decide, by norm_num, (lucas_prime 12891479 17 [2, 6445739] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩) (by decide))⟩
private theorem exists_3585 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 3585 = p + OMA.S_oeis_a218754.c 3585 * q ∧ 2 * q ≤ 3585 ∧ (p ^ 2 + 3 * p * q + q ^ 2).Prime :=
  by exact ⟨3571, 7, (by norm_num), by norm_num, by decide, by norm_num, (lucas_prime 12827081 3 [2, 2, 2, 5, 7, 61, 751] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩)⟩) (by decide))⟩
private theorem exists_3586 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 3586 = p + OMA.S_oeis_a218754.c 3586 * q ∧ 2 * q ≤ 3586 ∧ (p ^ 2 + 3 * p * q + q ^ 2).Prime :=
  by exact ⟨3581, 5, (by norm_num), by norm_num, by decide, by norm_num, (lucas_prime 12877301 2 [2, 2, 5, 5, 131, 983] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩) (by decide))⟩
private theorem exists_3587 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 3587 = p + OMA.S_oeis_a218754.c 3587 * q ∧ 2 * q ≤ 3587 ∧ (p ^ 2 + 3 * p * q + q ^ 2).Prime :=
  by exact ⟨3373, 107, (by norm_num), by norm_num, by decide, by norm_num, (lucas_prime 12471311 13 [2, 5, 709, 1759] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩) (by decide))⟩
private theorem exists_3588 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 3588 = p + OMA.S_oeis_a218754.c 3588 * q ∧ 2 * q ≤ 3588 ∧ (p ^ 2 + 3 * p * q + q ^ 2).Prime :=
  by exact ⟨3571, 17, (by norm_num), by norm_num, by decide, by norm_num, (lucas_prime 12934451 2 [2, 5, 5, 17, 15217] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩) (by decide))⟩
private theorem exists_3589 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 3589 = p + OMA.S_oeis_a218754.c 3589 * q ∧ 2 * q ≤ 3589 ∧ (p ^ 2 + 3 * p * q + q ^ 2).Prime :=
  by exact ⟨3467, 61, (by norm_num), by norm_num, by decide, by norm_num, (lucas_prime 12658271 13 [2, 5, 1265827] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩) (by decide))⟩
private theorem exists_3590 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 3590 = p + OMA.S_oeis_a218754.c 3590 * q ∧ 2 * q ≤ 3590 ∧ (p ^ 2 + 3 * p * q + q ^ 2).Prime :=
  by exact ⟨3583, 7, (by norm_num), by norm_num, by decide, by norm_num, (lucas_prime 12913181 2 [2, 2, 5, 7, 92237] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩) (by decide))⟩
private theorem exists_3591 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 3591 = p + OMA.S_oeis_a218754.c 3591 * q ∧ 2 * q ≤ 3591 ∧ (p ^ 2 + 3 * p * q + q ^ 2).Prime :=
  by exact ⟨3581, 5, (by norm_num), by norm_num, by decide, by norm_num, (lucas_prime 12877301 2 [2, 2, 5, 5, 131, 983] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩) (by decide))⟩
private theorem exists_3592 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 3592 = p + OMA.S_oeis_a218754.c 3592 * q ∧ 2 * q ≤ 3592 ∧ (p ^ 2 + 3 * p * q + q ^ 2).Prime :=
  by exact ⟨3323, 269, (by norm_num), by norm_num, by decide, by norm_num, (lucas_prime 13796351 7 [2, 5, 5, 17, 16231] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩) (by decide))⟩
private theorem exists_3593 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 3593 = p + OMA.S_oeis_a218754.c 3593 * q ∧ 2 * q ≤ 3593 ∧ (p ^ 2 + 3 * p * q + q ^ 2).Prime :=
  by exact ⟨3259, 167, (by norm_num), by norm_num, by decide, by norm_num, (lucas_prime 12281729 3 [2, 2, 2, 2, 2, 2, 2, 229, 419] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩) (by decide))⟩
private theorem exists_3594 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 3594 = p + OMA.S_oeis_a218754.c 3594 * q ∧ 2 * q ≤ 3594 ∧ (p ^ 2 + 3 * p * q + q ^ 2).Prime :=
  by exact ⟨3583, 11, (by norm_num), by norm_num, by decide, by norm_num, (lucas_prime 12956249 3 [2, 2, 2, 1619531] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩) (by decide))⟩
private theorem exists_3595 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 3595 = p + OMA.S_oeis_a218754.c 3595 * q ∧ 2 * q ≤ 3595 ∧ (p ^ 2 + 3 * p * q + q ^ 2).Prime :=
  by exact ⟨3461, 67, (by norm_num), by norm_num, by decide, by norm_num, (lucas_prime 12678671 11 [2, 5, 1123, 1129] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩) (by decide))⟩
private theorem exists_3596 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 3596 = p + OMA.S_oeis_a218754.c 3596 * q ∧ 2 * q ≤ 3596 ∧ (p ^ 2 + 3 * p * q + q ^ 2).Prime :=
  by exact ⟨3529, 67, (by norm_num), by norm_num, by decide, by norm_num, (lucas_prime 13167659 2 [2, 7, 940547] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩) (by decide))⟩
private theorem exists_3597 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 3597 = p + OMA.S_oeis_a218754.c 3597 * q ∧ 2 * q ≤ 3597 ∧ (p ^ 2 + 3 * p * q + q ^ 2).Prime :=
  by exact ⟨3583, 7, (by norm_num), by norm_num, by decide, by norm_num, (lucas_prime 12913181 2 [2, 2, 5, 7, 92237] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩) (by decide))⟩
private theorem exists_3598 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 3598 = p + OMA.S_oeis_a218754.c 3598 * q ∧ 2 * q ≤ 3598 ∧ (p ^ 2 + 3 * p * q + q ^ 2).Prime :=
  by exact ⟨3593, 5, (by norm_num), by norm_num, by decide, by norm_num, (lucas_prime 12963569 3 [2, 2, 2, 2, 810223] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩) (by decide))⟩
private theorem exists_3599 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 3599 = p + OMA.S_oeis_a218754.c 3599 * q ∧ 2 * q ≤ 3599 ∧ (p ^ 2 + 3 * p * q + q ^ 2).Prime :=
  by exact ⟨3541, 29, (by norm_num), by norm_num, by decide, by norm_num, (lucas_prime 12847589 2 [2, 2, 13, 247069] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩) (by decide))⟩
private theorem exists_3600 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 3600 = p + OMA.S_oeis_a218754.c 3600 * q ∧ 2 * q ≤ 3600 ∧ (p ^ 2 + 3 * p * q + q ^ 2).Prime :=
  by exact ⟨3583, 17, (by norm_num), by norm_num, by decide, by norm_num, (lucas_prime 13020911 7 [2, 5, 7, 186013] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩) (by decide))⟩

private theorem block_3451_3475 (n : ℕ) (hlo : 3451 ≤ n) (hhi : n ≤ 3475) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ n = p + OMA.S_oeis_a218754.c n * q ∧ 2 * q ≤ n ∧ (p ^ 2 + 3 * p * q + q ^ 2).Prime := by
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
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ n = p + OMA.S_oeis_a218754.c n * q ∧ 2 * q ≤ n ∧ (p ^ 2 + 3 * p * q + q ^ 2).Prime := by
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
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ n = p + OMA.S_oeis_a218754.c n * q ∧ 2 * q ≤ n ∧ (p ^ 2 + 3 * p * q + q ^ 2).Prime := by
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
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ n = p + OMA.S_oeis_a218754.c n * q ∧ 2 * q ≤ n ∧ (p ^ 2 + 3 * p * q + q ^ 2).Prime := by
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
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ n = p + OMA.S_oeis_a218754.c n * q ∧ 2 * q ≤ n ∧ (p ^ 2 + 3 * p * q + q ^ 2).Prime := by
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
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ n = p + OMA.S_oeis_a218754.c n * q ∧ 2 * q ≤ n ∧ (p ^ 2 + 3 * p * q + q ^ 2).Prime := by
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
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ n = p + OMA.S_oeis_a218754.c n * q ∧ 2 * q ≤ n ∧ (p ^ 2 + 3 * p * q + q ^ 2).Prime := by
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

def H1 : Prop := ∀ n : ℕ, 3450 < n → n ≤ 3600 → ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ n = p + OMA.S_oeis_a218754.c n * q ∧ 2 * q ≤ n ∧ (p ^ 2 + 3 * p * q + q ^ 2).Prime

def H2 : Prop := ∀ n : ℕ, 3600 < n → ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ n = p + OMA.S_oeis_a218754.c n * q ∧ 2 * q ≤ n ∧ (p ^ 2 + 3 * p * q + q ^ 2).Prime

theorem H1_holds : H1 := by
  intro n hlo hhi
  have hl : 3451 ≤ n := by omega
  exact of_range n hl hhi

theorem main : H1 → H2 → OMA.R_oeis_a218754_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 n hlo
  by_cases hle : n ≤ 3600
  · exact h1 n hlo hle
  · exact h2 n (by omega)

end OMA.R_oeis_a218754_R1_H2_R1_H2_R1_H2_R1_H2_R1

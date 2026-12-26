import OMAReductions.R_oeis_a218754_R1_H2_R1_H2_R1_H2_R1_H2_R1
import Mathlib

/-! Threshold split for H2 of oeis-a218754.R1.H2.R1.H2.R1.H2.R1.H2.R1 at n = 3750 (cases in [3601, 3750]). -/

namespace OMA.R_oeis_a218754_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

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

private theorem exists_3601 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 3601 = p + OMA.S_oeis_a218754.c 3601 * q ∧ 2 * q ≤ 3601 ∧ (p ^ 2 + 3 * p * q + q ^ 2).Prime :=
  by exact ⟨3539, 31, (by norm_num), by norm_num, by decide, by norm_num, (lucas_prime 12854609 3 [2, 2, 2, 2, 13, 23, 2687] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩)⟩) (by decide))⟩
private theorem exists_3602 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 3602 = p + OMA.S_oeis_a218754.c 3602 * q ∧ 2 * q ≤ 3602 ∧ (p ^ 2 + 3 * p * q + q ^ 2).Prime :=
  by exact ⟨3499, 103, (by norm_num), by norm_num, by decide, by norm_num, (lucas_prime 13334801 3 [2, 2, 2, 2, 5, 5, 17, 37, 53] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩) (by decide))⟩
private theorem exists_3603 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 3603 = p + OMA.S_oeis_a218754.c 3603 * q ∧ 2 * q ≤ 3603 ∧ (p ^ 2 + 3 * p * q + q ^ 2).Prime :=
  by exact ⟨3593, 5, (by norm_num), by norm_num, by decide, by norm_num, (lucas_prime 12963569 3 [2, 2, 2, 2, 810223] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩) (by decide))⟩
private theorem exists_3604 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 3604 = p + OMA.S_oeis_a218754.c 3604 * q ∧ 2 * q ≤ 3604 ∧ (p ^ 2 + 3 * p * q + q ^ 2).Prime :=
  by exact ⟨3491, 113, (by norm_num), by norm_num, by decide, by norm_num, (lucas_prime 13383299 2 [2, 409, 16361] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩) (by decide))⟩
private theorem exists_3605 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 3605 = p + OMA.S_oeis_a218754.c 3605 * q ∧ 2 * q ≤ 3605 ∧ (p ^ 2 + 3 * p * q + q ^ 2).Prime :=
  by exact ⟨3583, 11, (by norm_num), by norm_num, by decide, by norm_num, (lucas_prime 12956249 3 [2, 2, 2, 1619531] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩) (by decide))⟩
private theorem exists_3606 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 3606 = p + OMA.S_oeis_a218754.c 3606 * q ∧ 2 * q ≤ 3606 ∧ (p ^ 2 + 3 * p * q + q ^ 2).Prime :=
  by exact ⟨3539, 67, (by norm_num), by norm_num, by decide, by norm_num, (lucas_prime 13240349 3 [2, 2, 11, 17, 31, 571] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩) (by decide))⟩
private theorem exists_3607 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 3607 = p + OMA.S_oeis_a218754.c 3607 * q ∧ 2 * q ≤ 3607 ∧ (p ^ 2 + 3 * p * q + q ^ 2).Prime :=
  by exact ⟨3413, 97, (by norm_num), by norm_num, by decide, by norm_num, (lucas_prime 12651161 3 [2, 2, 2, 5, 359, 881] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩) (by decide))⟩
private theorem exists_3608 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 3608 = p + OMA.S_oeis_a218754.c 3608 * q ∧ 2 * q ≤ 3608 ∧ (p ^ 2 + 3 * p * q + q ^ 2).Prime :=
  by exact ⟨3541, 67, (by norm_num), by norm_num, by decide, by norm_num, (lucas_prime 13254911 13 [2, 5, 1325491] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩) (by decide))⟩
private theorem exists_3609 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 3609 = p + OMA.S_oeis_a218754.c 3609 * q ∧ 2 * q ≤ 3609 ∧ (p ^ 2 + 3 * p * q + q ^ 2).Prime :=
  by exact ⟨3547, 31, (by norm_num), by norm_num, by decide, by norm_num, (lucas_prime 12912041 3 [2, 2, 2, 5, 43, 7507] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩) (by decide))⟩
private theorem exists_3610 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 3610 = p + OMA.S_oeis_a218754.c 3610 * q ∧ 2 * q ≤ 3610 ∧ (p ^ 2 + 3 * p * q + q ^ 2).Prime :=
  by exact ⟨3359, 251, (by norm_num), by norm_num, by decide, by norm_num, (lucas_prime 13875209 3 [2, 2, 2, 1734401] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩) (by decide))⟩
private theorem exists_3611 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 3611 = p + OMA.S_oeis_a218754.c 3611 * q ∧ 2 * q ≤ 3611 ∧ (p ^ 2 + 3 * p * q + q ^ 2).Prime :=
  by exact ⟨3529, 41, (by norm_num), by norm_num, by decide, by norm_num, (lucas_prime 12889589 2 [2, 2, 3222397] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩) (by decide))⟩
private theorem exists_3612 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 3612 = p + OMA.S_oeis_a218754.c 3612 * q ∧ 2 * q ≤ 3612 ∧ (p ^ 2 + 3 * p * q + q ^ 2).Prime :=
  by exact ⟨3593, 19, (by norm_num), by norm_num, by decide, by norm_num, (lucas_prime 13114811 6 [2, 5, 1311481] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩) (by decide))⟩
private theorem exists_3613 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 3613 = p + OMA.S_oeis_a218754.c 3613 * q ∧ 2 * q ≤ 3613 ∧ (p ^ 2 + 3 * p * q + q ^ 2).Prime :=
  by exact ⟨3167, 223, (by norm_num), by norm_num, by decide, by norm_num, (lucas_prime 12198341 3 [2, 2, 5, 7, 11, 89, 89] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩)⟩) (by decide))⟩
private theorem exists_3614 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 3614 = p + OMA.S_oeis_a218754.c 3614 * q ∧ 2 * q ≤ 3614 ∧ (p ^ 2 + 3 * p * q + q ^ 2).Prime :=
  by exact ⟨3343, 271, (by norm_num), by norm_num, by decide, by norm_num, (lucas_prime 13966949 2 [2, 2, 89, 39233] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩) (by decide))⟩
private theorem exists_3615 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 3615 = p + OMA.S_oeis_a218754.c 3615 * q ∧ 2 * q ≤ 3615 ∧ (p ^ 2 + 3 * p * q + q ^ 2).Prime :=
  by exact ⟨3533, 41, (by norm_num), by norm_num, by decide, by norm_num, (lucas_prime 12918329 3 [2, 2, 2, 19, 37, 2297] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩) (by decide))⟩
private theorem exists_3616 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 3616 = p + OMA.S_oeis_a218754.c 3616 * q ∧ 2 * q ≤ 3616 ∧ (p ^ 2 + 3 * p * q + q ^ 2).Prime :=
  by exact ⟨3557, 59, (by norm_num), by norm_num, by decide, by norm_num, (lucas_prime 13285319 11 [2, 6642659] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩) (by decide))⟩
private theorem exists_3617 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 3617 = p + OMA.S_oeis_a218754.c 3617 * q ∧ 2 * q ≤ 3617 ∧ (p ^ 2 + 3 * p * q + q ^ 2).Prime :=
  by exact ⟨3583, 17, (by norm_num), by norm_num, by decide, by norm_num, (lucas_prime 13020911 7 [2, 5, 7, 186013] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩) (by decide))⟩
private theorem exists_3618 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 3618 = p + OMA.S_oeis_a218754.c 3618 * q ∧ 2 * q ≤ 3618 ∧ (p ^ 2 + 3 * p * q + q ^ 2).Prime :=
  by exact ⟨3557, 61, (by norm_num), by norm_num, by decide, by norm_num, (lucas_prime 13306901 2 [2, 2, 5, 5, 133069] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩) (by decide))⟩
private theorem exists_3619 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 3619 = p + OMA.S_oeis_a218754.c 3619 * q ∧ 2 * q ≤ 3619 ∧ (p ^ 2 + 3 * p * q + q ^ 2).Prime :=
  by exact ⟨3221, 199, (by norm_num), by norm_num, by decide, by norm_num, (lucas_prime 12337379 2 [2, 6168689] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩) (by decide))⟩
private theorem exists_3620 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 3620 = p + OMA.S_oeis_a218754.c 3620 * q ∧ 2 * q ≤ 3620 ∧ (p ^ 2 + 3 * p * q + q ^ 2).Prime :=
  by exact ⟨3617, 3, (by norm_num), by norm_num, by decide, by norm_num, (lucas_prime 13115251 7 [2, 3, 3, 3, 5, 5, 5, 29, 67] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩) (by decide))⟩
private theorem exists_3621 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 3621 = p + OMA.S_oeis_a218754.c 3621 * q ∧ 2 * q ≤ 3621 ∧ (p ^ 2 + 3 * p * q + q ^ 2).Prime :=
  by exact ⟨3539, 41, (by norm_num), by norm_num, by decide, by norm_num, (lucas_prime 12961499 2 [2, 11, 589159] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩) (by decide))⟩
private theorem exists_3622 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 3622 = p + OMA.S_oeis_a218754.c 3622 * q ∧ 2 * q ≤ 3622 ∧ (p ^ 2 + 3 * p * q + q ^ 2).Prime :=
  by exact ⟨3449, 173, (by norm_num), by norm_num, by decide, by norm_num, (lucas_prime 13715561 3 [2, 2, 2, 5, 342889] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩) (by decide))⟩
private theorem exists_3623 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 3623 = p + OMA.S_oeis_a218754.c 3623 * q ∧ 2 * q ≤ 3623 ∧ (p ^ 2 + 3 * p * q + q ^ 2).Prime :=
  by exact ⟨3617, 3, (by norm_num), by norm_num, by decide, by norm_num, (lucas_prime 13115251 7 [2, 3, 3, 3, 5, 5, 5, 29, 67] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩) (by decide))⟩
private theorem exists_3624 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 3624 = p + OMA.S_oeis_a218754.c 3624 * q ∧ 2 * q ≤ 3624 ∧ (p ^ 2 + 3 * p * q + q ^ 2).Prime :=
  by exact ⟨3511, 113, (by norm_num), by norm_num, by decide, by norm_num, (lucas_prime 13530119 7 [2, 7, 23, 42019] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩) (by decide))⟩
private theorem exists_3625 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 3625 = p + OMA.S_oeis_a218754.c 3625 * q ∧ 2 * q ≤ 3625 ∧ (p ^ 2 + 3 * p * q + q ^ 2).Prime :=
  by exact ⟨3539, 43, (by norm_num), by norm_num, by decide, by norm_num, (lucas_prime 12982901 2 [2, 2, 5, 5, 7, 17, 1091] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩)⟩) (by decide))⟩
private theorem exists_3626 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 3626 = p + OMA.S_oeis_a218754.c 3626 * q ∧ 2 * q ≤ 3626 ∧ (p ^ 2 + 3 * p * q + q ^ 2).Prime :=
  by exact ⟨3547, 79, (by norm_num), by norm_num, by decide, by norm_num, (lucas_prime 13428089 3 [2, 2, 2, 47, 71, 503] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩) (by decide))⟩
private theorem exists_3627 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 3627 = p + OMA.S_oeis_a218754.c 3627 * q ∧ 2 * q ≤ 3627 ∧ (p ^ 2 + 3 * p * q + q ^ 2).Prime :=
  by exact ⟨3413, 107, (by norm_num), by norm_num, by decide, by norm_num, (lucas_prime 12755591 7 [2, 5, 1275559] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩) (by decide))⟩
private theorem exists_3628 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 3628 = p + OMA.S_oeis_a218754.c 3628 * q ∧ 2 * q ≤ 3628 ∧ (p ^ 2 + 3 * p * q + q ^ 2).Prime :=
  by exact ⟨3623, 5, (by norm_num), by norm_num, by decide, by norm_num, (lucas_prime 13180499 2 [2, 103, 109, 587] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩) (by decide))⟩
private theorem exists_3629 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 3629 = p + OMA.S_oeis_a218754.c 3629 * q ∧ 2 * q ≤ 3629 ∧ (p ^ 2 + 3 * p * q + q ^ 2).Prime :=
  by exact ⟨3571, 29, (by norm_num), by norm_num, by decide, by norm_num, (lucas_prime 13063559 11 [2, 6531779] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩) (by decide))⟩
private theorem exists_3630 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 3630 = p + OMA.S_oeis_a218754.c 3630 * q ∧ 2 * q ≤ 3630 ∧ (p ^ 2 + 3 * p * q + q ^ 2).Prime :=
  by exact ⟨3583, 47, (by norm_num), by norm_num, by decide, by norm_num, (lucas_prime 13345301 2 [2, 2, 5, 5, 113, 1181] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩) (by decide))⟩
private theorem exists_3631 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 3631 = p + OMA.S_oeis_a218754.c 3631 * q ∧ 2 * q ≤ 3631 ∧ (p ^ 2 + 3 * p * q + q ^ 2).Prime :=
  by exact ⟨3593, 19, (by norm_num), by norm_num, by decide, by norm_num, (lucas_prime 13114811 6 [2, 5, 1311481] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩) (by decide))⟩
private theorem exists_3632 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 3632 = p + OMA.S_oeis_a218754.c 3632 * q ∧ 2 * q ≤ 3632 ∧ (p ^ 2 + 3 * p * q + q ^ 2).Prime :=
  by exact ⟨3433, 199, (by norm_num), by norm_num, by decide, by norm_num, (lucas_prime 13874591 11 [2, 5, 1163, 1193] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩) (by decide))⟩
private theorem exists_3633 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 3633 = p + OMA.S_oeis_a218754.c 3633 * q ∧ 2 * q ≤ 3633 ∧ (p ^ 2 + 3 * p * q + q ^ 2).Prime :=
  by exact ⟨3623, 5, (by norm_num), by norm_num, by decide, by norm_num, (lucas_prime 13180499 2 [2, 103, 109, 587] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩) (by decide))⟩
private theorem exists_3634 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 3634 = p + OMA.S_oeis_a218754.c 3634 * q ∧ 2 * q ≤ 3634 ∧ (p ^ 2 + 3 * p * q + q ^ 2).Prime :=
  by exact ⟨3623, 11, (by norm_num), by norm_num, by decide, by norm_num, (lucas_prime 13245809 3 [2, 2, 2, 2, 29, 28547] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩) (by decide))⟩
private theorem exists_3635 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 3635 = p + OMA.S_oeis_a218754.c 3635 * q ∧ 2 * q ≤ 3635 ∧ (p ^ 2 + 3 * p * q + q ^ 2).Prime :=
  by exact ⟨3541, 47, (by norm_num), by norm_num, by decide, by norm_num, (lucas_prime 13040171 2 [2, 5, 11, 11, 13, 829] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩) (by decide))⟩
private theorem exists_3636 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 3636 = p + OMA.S_oeis_a218754.c 3636 * q ∧ 2 * q ≤ 3636 ∧ (p ^ 2 + 3 * p * q + q ^ 2).Prime :=
  by exact ⟨3539, 97, (by norm_num), by norm_num, by decide, by norm_num, (lucas_prime 13563779 2 [2, 89, 181, 421] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩) (by decide))⟩
private theorem exists_3637 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 3637 = p + OMA.S_oeis_a218754.c 3637 * q ∧ 2 * q ≤ 3637 ∧ (p ^ 2 + 3 * p * q + q ^ 2).Prime :=
  by exact ⟨3251, 193, (by norm_num), by norm_num, by decide, by norm_num, (lucas_prime 12488579 2 [2, 6244289] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩) (by decide))⟩
private theorem exists_3638 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 3638 = p + OMA.S_oeis_a218754.c 3638 * q ∧ 2 * q ≤ 3638 ∧ (p ^ 2 + 3 * p * q + q ^ 2).Prime :=
  by exact ⟨3571, 67, (by norm_num), by norm_num, by decide, by norm_num, (lucas_prime 13474301 2 [2, 2, 5, 5, 7, 19249] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩) (by decide))⟩
private theorem exists_3639 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 3639 = p + OMA.S_oeis_a218754.c 3639 * q ∧ 2 * q ≤ 3639 ∧ (p ^ 2 + 3 * p * q + q ^ 2).Prime :=
  by exact ⟨3461, 89, (by norm_num), by norm_num, by decide, by norm_num, (lucas_prime 12910529 6 [2, 2, 2, 2, 2, 2, 61, 3307] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩) (by decide))⟩
private theorem exists_3640 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 3640 = p + OMA.S_oeis_a218754.c 3640 * q ∧ 2 * q ≤ 3640 ∧ (p ^ 2 + 3 * p * q + q ^ 2).Prime :=
  by exact ⟨3617, 23, (by norm_num), by norm_num, by decide, by norm_num, (lucas_prime 13332791 19 [2, 5, 31, 41, 1049] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩) (by decide))⟩
private theorem exists_3641 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 3641 = p + OMA.S_oeis_a218754.c 3641 * q ∧ 2 * q ≤ 3641 ∧ (p ^ 2 + 3 * p * q + q ^ 2).Prime :=
  by exact ⟨3499, 71, (by norm_num), by norm_num, by decide, by norm_num, (lucas_prime 12993329 3 [2, 2, 2, 2, 863, 941] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩) (by decide))⟩
private theorem exists_3642 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 3642 = p + OMA.S_oeis_a218754.c 3642 * q ∧ 2 * q ≤ 3642 ∧ (p ^ 2 + 3 * p * q + q ^ 2).Prime :=
  by exact ⟨3533, 109, (by norm_num), by norm_num, by decide, by norm_num, (lucas_prime 13649261 2 [2, 2, 5, 682463] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩) (by decide))⟩
private theorem exists_3643 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 3643 = p + OMA.S_oeis_a218754.c 3643 * q ∧ 2 * q ≤ 3643 ∧ (p ^ 2 + 3 * p * q + q ^ 2).Prime :=
  by exact ⟨3557, 43, (by norm_num), by norm_num, by decide, by norm_num, (lucas_prime 13112951 13 [2, 5, 5, 17, 15427] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩) (by decide))⟩
private theorem exists_3644 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 3644 = p + OMA.S_oeis_a218754.c 3644 * q ∧ 2 * q ≤ 3644 ∧ (p ^ 2 + 3 * p * q + q ^ 2).Prime :=
  by exact ⟨3583, 61, (by norm_num), by norm_num, by decide, by norm_num, (lucas_prime 13497299 2 [2, 53, 223, 571] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩) (by decide))⟩
private theorem exists_3645 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 3645 = p + OMA.S_oeis_a218754.c 3645 * q ∧ 2 * q ≤ 3645 ∧ (p ^ 2 + 3 * p * q + q ^ 2).Prime :=
  by exact ⟨3623, 11, (by norm_num), by norm_num, by decide, by norm_num, (lucas_prime 13245809 3 [2, 2, 2, 2, 29, 28547] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩) (by decide))⟩
private theorem exists_3646 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 3646 = p + OMA.S_oeis_a218754.c 3646 * q ∧ 2 * q ≤ 3646 ∧ (p ^ 2 + 3 * p * q + q ^ 2).Prime :=
  by exact ⟨3557, 89, (by norm_num), by norm_num, by decide, by norm_num, (lucas_prime 13609889 3 [2, 2, 2, 2, 2, 425309] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩) (by decide))⟩
private theorem exists_3647 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 3647 = p + OMA.S_oeis_a218754.c 3647 * q ∧ 2 * q ≤ 3647 ∧ (p ^ 2 + 3 * p * q + q ^ 2).Prime :=
  by exact ⟨3643, 2, (by norm_num), by norm_num, by decide, by norm_num, (lucas_prime 13293311 11 [2, 5, 23, 29, 1993] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩) (by decide))⟩
private theorem exists_3648 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 3648 = p + OMA.S_oeis_a218754.c 3648 * q ∧ 2 * q ≤ 3648 ∧ (p ^ 2 + 3 * p * q + q ^ 2).Prime :=
  by exact ⟨3643, 5, (by norm_num), by norm_num, by decide, by norm_num, (lucas_prime 13326119 7 [2, 13, 512543] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩) (by decide))⟩
private theorem exists_3649 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 3649 = p + OMA.S_oeis_a218754.c 3649 * q ∧ 2 * q ≤ 3649 ∧ (p ^ 2 + 3 * p * q + q ^ 2).Prime :=
  by exact ⟨3371, 139, (by norm_num), by norm_num, by decide, by norm_num, (lucas_prime 12788669 2 [2, 2, 3197167] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩) (by decide))⟩
private theorem exists_3650 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 3650 = p + OMA.S_oeis_a218754.c 3650 * q ∧ 2 * q ≤ 3650 ∧ (p ^ 2 + 3 * p * q + q ^ 2).Prime :=
  by exact ⟨3607, 43, (by norm_num), by norm_num, by decide, by norm_num, (lucas_prime 13477601 3 [2, 2, 2, 2, 2, 5, 5, 17, 991] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩) (by decide))⟩
private theorem exists_3651 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 3651 = p + OMA.S_oeis_a218754.c 3651 * q ∧ 2 * q ≤ 3651 ∧ (p ^ 2 + 3 * p * q + q ^ 2).Prime :=
  by exact ⟨3389, 131, (by norm_num), by norm_num, by decide, by norm_num, (lucas_prime 12834359 13 [2, 6417179] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩) (by decide))⟩
private theorem exists_3652 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 3652 = p + OMA.S_oeis_a218754.c 3652 * q ∧ 2 * q ≤ 3652 ∧ (p ^ 2 + 3 * p * q + q ^ 2).Prime :=
  by exact ⟨3593, 59, (by norm_num), by norm_num, by decide, by norm_num, (lucas_prime 13549091 10 [2, 5, 19, 29, 2459] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩) (by decide))⟩
private theorem exists_3653 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 3653 = p + OMA.S_oeis_a218754.c 3653 * q ∧ 2 * q ≤ 3653 ∧ (p ^ 2 + 3 * p * q + q ^ 2).Prime :=
  by exact ⟨3643, 5, (by norm_num), by norm_num, by decide, by norm_num, (lucas_prime 13326119 7 [2, 13, 512543] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩) (by decide))⟩
private theorem exists_3654 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 3654 = p + OMA.S_oeis_a218754.c 3654 * q ∧ 2 * q ≤ 3654 ∧ (p ^ 2 + 3 * p * q + q ^ 2).Prime :=
  by exact ⟨3391, 263, (by norm_num), by norm_num, by decide, by norm_num, (lucas_prime 14243549 2 [2, 2, 11, 323717] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩) (by decide))⟩
private theorem exists_3655 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 3655 = p + OMA.S_oeis_a218754.c 3655 * q ∧ 2 * q ≤ 3655 ∧ (p ^ 2 + 3 * p * q + q ^ 2).Prime :=
  by exact ⟨3209, 223, (by norm_num), by norm_num, by decide, by norm_num, (lucas_prime 12494231 21 [2, 5, 7, 178489] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩) (by decide))⟩
private theorem exists_3656 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 3656 = p + OMA.S_oeis_a218754.c 3656 * q ∧ 2 * q ≤ 3656 ∧ (p ^ 2 + 3 * p * q + q ^ 2).Prime :=
  by exact ⟨3529, 127, (by norm_num), by norm_num, by decide, by norm_num, (lucas_prime 13814519 11 [2, 6907259] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩) (by decide))⟩
private theorem exists_3657 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 3657 = p + OMA.S_oeis_a218754.c 3657 * q ∧ 2 * q ≤ 3657 ∧ (p ^ 2 + 3 * p * q + q ^ 2).Prime :=
  by exact ⟨3491, 83, (by norm_num), by norm_num, by decide, by norm_num, (lucas_prime 13063229 2 [2, 2, 43, 53, 1433] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩) (by decide))⟩
private theorem exists_3658 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 3658 = p + OMA.S_oeis_a218754.c 3658 * q ∧ 2 * q ≤ 3658 ∧ (p ^ 2 + 3 * p * q + q ^ 2).Prime :=
  by exact ⟨3347, 311, (by norm_num), by norm_num, by decide, by norm_num, (lucas_prime 14421881 3 [2, 2, 2, 5, 11, 73, 449] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩)⟩) (by decide))⟩
private theorem exists_3659 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 3659 = p + OMA.S_oeis_a218754.c 3659 * q ∧ 2 * q ≤ 3659 ∧ (p ^ 2 + 3 * p * q + q ^ 2).Prime :=
  by exact ⟨3361, 149, (by norm_num), by norm_num, by decide, by norm_num, (lucas_prime 12820889 3 [2, 2, 2, 1602611] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩) (by decide))⟩
private theorem exists_3660 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 3660 = p + OMA.S_oeis_a218754.c 3660 * q ∧ 2 * q ≤ 3660 ∧ (p ^ 2 + 3 * p * q + q ^ 2).Prime :=
  by exact ⟨3631, 29, (by norm_num), by norm_num, by decide, by norm_num, (lucas_prime 13500899 2 [2, 1327, 5087] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩) (by decide))⟩
private theorem exists_3661 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 3661 = p + OMA.S_oeis_a218754.c 3661 * q ∧ 2 * q ≤ 3661 ∧ (p ^ 2 + 3 * p * q + q ^ 2).Prime :=
  by exact ⟨3539, 61, (by norm_num), by norm_num, by decide, by norm_num, (lucas_prime 13175879 13 [2, 61, 107999] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩) (by decide))⟩
private theorem exists_3662 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 3662 = p + OMA.S_oeis_a218754.c 3662 * q ∧ 2 * q ≤ 3662 ∧ (p ^ 2 + 3 * p * q + q ^ 2).Prime :=
  by exact ⟨3559, 103, (by norm_num), by norm_num, by decide, by norm_num, (lucas_prime 13776821 3 [2, 2, 5, 41, 53, 317] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩) (by decide))⟩
private theorem exists_3663 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 3663 = p + OMA.S_oeis_a218754.c 3663 * q ∧ 2 * q ≤ 3663 ∧ (p ^ 2 + 3 * p * q + q ^ 2).Prime :=
  by exact ⟨3617, 23, (by norm_num), by norm_num, by decide, by norm_num, (lucas_prime 13332791 19 [2, 5, 31, 41, 1049] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩) (by decide))⟩
private theorem exists_3664 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 3664 = p + OMA.S_oeis_a218754.c 3664 * q ∧ 2 * q ≤ 3664 ∧ (p ^ 2 + 3 * p * q + q ^ 2).Prime :=
  by exact ⟨3659, 5, (by norm_num), by norm_num, by decide, by norm_num, (lucas_prime 13443191 13 [2, 5, 1344319] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩) (by decide))⟩
private theorem exists_3665 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 3665 = p + OMA.S_oeis_a218754.c 3665 * q ∧ 2 * q ≤ 3665 ∧ (p ^ 2 + 3 * p * q + q ^ 2).Prime :=
  by exact ⟨3319, 173, (by norm_num), by norm_num, by decide, by norm_num, (lucas_prime 12768251 11 [2, 5, 5, 5, 11, 4643] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩) (by decide))⟩
private theorem exists_3666 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 3666 = p + OMA.S_oeis_a218754.c 3666 * q ∧ 2 * q ≤ 3666 ∧ (p ^ 2 + 3 * p * q + q ^ 2).Prime :=
  by exact ⟨3637, 29, (by norm_num), by norm_num, by decide, by norm_num, (lucas_prime 13545029 2 [2, 2, 7, 483751] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩) (by decide))⟩
private theorem exists_3667 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 3667 = p + OMA.S_oeis_a218754.c 3667 * q ∧ 2 * q ≤ 3667 ∧ (p ^ 2 + 3 * p * q + q ^ 2).Prime :=
  by exact ⟨2801, 433, (by norm_num), by norm_num, by decide, by norm_num, (lucas_prime 11671589 2 [2, 2, 17, 171641] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩) (by decide))⟩
private theorem exists_3668 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 3668 = p + OMA.S_oeis_a218754.c 3668 * q ∧ 2 * q ≤ 3668 ∧ (p ^ 2 + 3 * p * q + q ^ 2).Prime :=
  by exact ⟨3391, 277, (by norm_num), by norm_num, by decide, by norm_num, (lucas_prime 14393531 6 [2, 5, 691, 2083] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩) (by decide))⟩
private theorem exists_3669 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 3669 = p + OMA.S_oeis_a218754.c 3669 * q ∧ 2 * q ≤ 3669 ∧ (p ^ 2 + 3 * p * q + q ^ 2).Prime :=
  by exact ⟨3659, 5, (by norm_num), by norm_num, by decide, by norm_num, (lucas_prime 13443191 13 [2, 5, 1344319] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩) (by decide))⟩
private theorem exists_3670 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 3670 = p + OMA.S_oeis_a218754.c 3670 * q ∧ 2 * q ≤ 3670 ∧ (p ^ 2 + 3 * p * q + q ^ 2).Prime :=
  by exact ⟨3623, 47, (by norm_num), by norm_num, by decide, by norm_num, (lucas_prime 13639181 2 [2, 2, 5, 263, 2593] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩) (by decide))⟩
private theorem exists_3671 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 3671 = p + OMA.S_oeis_a218754.c 3671 * q ∧ 2 * q ≤ 3671 ∧ (p ^ 2 + 3 * p * q + q ^ 2).Prime :=
  by exact ⟨3313, 179, (by norm_num), by norm_num, by decide, by norm_num, (lucas_prime 12787091 2 [2, 5, 1278709] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩) (by decide))⟩
private theorem exists_3672 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 3672 = p + OMA.S_oeis_a218754.c 3672 * q ∧ 2 * q ≤ 3672 ∧ (p ^ 2 + 3 * p * q + q ^ 2).Prime :=
  by exact ⟨3643, 29, (by norm_num), by norm_num, by decide, by norm_num, (lucas_prime 13589231 13 [2, 5, 479, 2837] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩) (by decide))⟩
private theorem exists_3673 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 3673 = p + OMA.S_oeis_a218754.c 3673 * q ∧ 2 * q ≤ 3673 ∧ (p ^ 2 + 3 * p * q + q ^ 2).Prime :=
  by exact ⟨3539, 67, (by norm_num), by norm_num, by decide, by norm_num, (lucas_prime 13240349 3 [2, 2, 11, 17, 31, 571] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩) (by decide))⟩
private theorem exists_3674 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 3674 = p + OMA.S_oeis_a218754.c 3674 * q ∧ 2 * q ≤ 3674 ∧ (p ^ 2 + 3 * p * q + q ^ 2).Prime :=
  by exact ⟨3643, 31, (by norm_num), by norm_num, by decide, by norm_num, (lucas_prime 13611209 3 [2, 2, 2, 13, 29, 4513] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩) (by decide))⟩
private theorem exists_3675 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 3675 = p + OMA.S_oeis_a218754.c 3675 * q ∧ 2 * q ≤ 3675 ∧ (p ^ 2 + 3 * p * q + q ^ 2).Prime :=
  by exact ⟨3671, 2, (by norm_num), by norm_num, by decide, by norm_num, (lucas_prime 13498271 13 [2, 5, 1349827] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩) (by decide))⟩
private theorem exists_3676 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 3676 = p + OMA.S_oeis_a218754.c 3676 * q ∧ 2 * q ≤ 3676 ∧ (p ^ 2 + 3 * p * q + q ^ 2).Prime :=
  by exact ⟨3089, 587, (by norm_num), by norm_num, by decide, by norm_num, (lucas_prime 15326219 2 [2, 7663109] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩) (by decide))⟩
private theorem exists_3677 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 3677 = p + OMA.S_oeis_a218754.c 3677 * q ∧ 2 * q ≤ 3677 ∧ (p ^ 2 + 3 * p * q + q ^ 2).Prime :=
  by exact ⟨3583, 47, (by norm_num), by norm_num, by decide, by norm_num, (lucas_prime 13345301 2 [2, 2, 5, 5, 113, 1181] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩) (by decide))⟩
private theorem exists_3678 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 3678 = p + OMA.S_oeis_a218754.c 3678 * q ∧ 2 * q ≤ 3678 ∧ (p ^ 2 + 3 * p * q + q ^ 2).Prime :=
  by exact ⟨3671, 7, (by norm_num), by norm_num, by decide, by norm_num, (lucas_prime 13553381 2 [2, 2, 5, 311, 2179] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩) (by decide))⟩
private theorem exists_3679 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 3679 = p + OMA.S_oeis_a218754.c 3679 * q ∧ 2 * q ≤ 3679 ∧ (p ^ 2 + 3 * p * q + q ^ 2).Prime :=
  by exact ⟨3617, 31, (by norm_num), by norm_num, by decide, by norm_num, (lucas_prime 13420031 7 [2, 5, 13, 103231] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩) (by decide))⟩
private theorem exists_3680 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 3680 = p + OMA.S_oeis_a218754.c 3680 * q ∧ 2 * q ≤ 3680 ∧ (p ^ 2 + 3 * p * q + q ^ 2).Prime :=
  by exact ⟨3677, 3, (by norm_num), by norm_num, by decide, by norm_num, (lucas_prime 13553431 6 [2, 3, 5, 11, 67, 613] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩) (by decide))⟩
private theorem exists_3681 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 3681 = p + OMA.S_oeis_a218754.c 3681 * q ∧ 2 * q ≤ 3681 ∧ (p ^ 2 + 3 * p * q + q ^ 2).Prime :=
  by exact ⟨3299, 191, (by norm_num), by norm_num, by decide, by norm_num, (lucas_prime 12810209 3 [2, 2, 2, 2, 2, 97, 4127] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩)⟩) (by decide))⟩
private theorem exists_3682 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 3682 = p + OMA.S_oeis_a218754.c 3682 * q ∧ 2 * q ≤ 3682 ∧ (p ^ 2 + 3 * p * q + q ^ 2).Prime :=
  by exact ⟨3449, 233, (by norm_num), by norm_num, by decide, by norm_num, (lucas_prime 14360741 2 [2, 2, 5, 23, 31219] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩) (by decide))⟩
private theorem exists_3683 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 3683 = p + OMA.S_oeis_a218754.c 3683 * q ∧ 2 * q ≤ 3683 ∧ (p ^ 2 + 3 * p * q + q ^ 2).Prime :=
  by exact ⟨3677, 3, (by norm_num), by norm_num, by decide, by norm_num, (lucas_prime 13553431 6 [2, 3, 5, 11, 67, 613] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩) (by decide))⟩
private theorem exists_3684 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 3684 = p + OMA.S_oeis_a218754.c 3684 * q ∧ 2 * q ≤ 3684 ∧ (p ^ 2 + 3 * p * q + q ^ 2).Prime :=
  by exact ⟨3671, 13, (by norm_num), by norm_num, by decide, by norm_num, (lucas_prime 13619579 2 [2, 7, 972827] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩) (by decide))⟩
private theorem exists_3685 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 3685 = p + OMA.S_oeis_a218754.c 3685 * q ∧ 2 * q ≤ 3685 ∧ (p ^ 2 + 3 * p * q + q ^ 2).Prime :=
  by exact ⟨3671, 7, (by norm_num), by norm_num, by decide, by norm_num, (lucas_prime 13553381 2 [2, 2, 5, 311, 2179] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩) (by decide))⟩
private theorem exists_3686 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 3686 = p + OMA.S_oeis_a218754.c 3686 * q ∧ 2 * q ≤ 3686 ∧ (p ^ 2 + 3 * p * q + q ^ 2).Prime :=
  by exact ⟨3559, 127, (by norm_num), by norm_num, by decide, by norm_num, (lucas_prime 14038589 2 [2, 2, 227, 15461] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩) (by decide))⟩
private theorem exists_3687 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 3687 = p + OMA.S_oeis_a218754.c 3687 * q ∧ 2 * q ≤ 3687 ∧ (p ^ 2 + 3 * p * q + q ^ 2).Prime :=
  by exact ⟨3581, 53, (by norm_num), by norm_num, by decide, by norm_num, (lucas_prime 13395749 2 [2, 2, 3348937] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩) (by decide))⟩
private theorem exists_3688 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 3688 = p + OMA.S_oeis_a218754.c 3688 * q ∧ 2 * q ≤ 3688 ∧ (p ^ 2 + 3 * p * q + q ^ 2).Prime :=
  by exact ⟨3581, 107, (by norm_num), by norm_num, by decide, by norm_num, (lucas_prime 13984511 7 [2, 5, 1398451] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩) (by decide))⟩
private theorem exists_3689 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 3689 = p + OMA.S_oeis_a218754.c 3689 * q ∧ 2 * q ≤ 3689 ∧ (p ^ 2 + 3 * p * q + q ^ 2).Prime :=
  by exact ⟨3631, 29, (by norm_num), by norm_num, by decide, by norm_num, (lucas_prime 13500899 2 [2, 1327, 5087] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩) (by decide))⟩
private theorem exists_3690 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 3690 = p + OMA.S_oeis_a218754.c 3690 * q ∧ 2 * q ≤ 3690 ∧ (p ^ 2 + 3 * p * q + q ^ 2).Prime :=
  by exact ⟨3673, 17, (by norm_num), by norm_num, by decide, by norm_num, (lucas_prime 13678541 2 [2, 2, 5, 17, 40231] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩) (by decide))⟩
private theorem exists_3691 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 3691 = p + OMA.S_oeis_a218754.c 3691 * q ∧ 2 * q ≤ 3691 ∧ (p ^ 2 + 3 * p * q + q ^ 2).Prime :=
  by exact ⟨2609, 541, (by norm_num), by norm_num, by decide, by norm_num, (lucas_prime 11333969 3 [2, 2, 2, 2, 17, 41669] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩) (by decide))⟩
private theorem exists_3692 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 3692 = p + OMA.S_oeis_a218754.c 3692 * q ∧ 2 * q ≤ 3692 ∧ (p ^ 2 + 3 * p * q + q ^ 2).Prime :=
  by exact ⟨3673, 19, (by norm_num), by norm_num, by decide, by norm_num, (lucas_prime 13700651 2 [2, 5, 5, 101, 2713] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩) (by decide))⟩
private theorem exists_3693 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 3693 = p + OMA.S_oeis_a218754.c 3693 * q ∧ 2 * q ≤ 3693 ∧ (p ^ 2 + 3 * p * q + q ^ 2).Prime :=
  by exact ⟨3607, 43, (by norm_num), by norm_num, by decide, by norm_num, (lucas_prime 13477601 3 [2, 2, 2, 2, 2, 5, 5, 17, 991] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩) (by decide))⟩
private theorem exists_3694 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 3694 = p + OMA.S_oeis_a218754.c 3694 * q ∧ 2 * q ≤ 3694 ∧ (p ^ 2 + 3 * p * q + q ^ 2).Prime :=
  by exact ⟨3011, 683, (by norm_num), by norm_num, by decide, by norm_num, (lucas_prime 15702149 2 [2, 2, 7, 7, 11, 7283] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩) (by decide))⟩
private theorem exists_3695 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 3695 = p + OMA.S_oeis_a218754.c 3695 * q ∧ 2 * q ≤ 3695 ∧ (p ^ 2 + 3 * p * q + q ^ 2).Prime :=
  by exact ⟨3637, 29, (by norm_num), by norm_num, by decide, by norm_num, (lucas_prime 13545029 2 [2, 2, 7, 483751] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩) (by decide))⟩
private theorem exists_3696 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 3696 = p + OMA.S_oeis_a218754.c 3696 * q ∧ 2 * q ≤ 3696 ∧ (p ^ 2 + 3 * p * q + q ^ 2).Prime :=
  by exact ⟨3659, 37, (by norm_num), by norm_num, by decide, by norm_num, (lucas_prime 13795799 17 [2, 6897899] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩) (by decide))⟩
private theorem exists_3697 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 3697 = p + OMA.S_oeis_a218754.c 3697 * q ∧ 2 * q ≤ 3697 ∧ (p ^ 2 + 3 * p * q + q ^ 2).Prime :=
  by exact ⟨3671, 13, (by norm_num), by norm_num, by decide, by norm_num, (lucas_prime 13619579 2 [2, 7, 972827] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩) (by decide))⟩
private theorem exists_3698 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 3698 = p + OMA.S_oeis_a218754.c 3698 * q ∧ 2 * q ≤ 3698 ∧ (p ^ 2 + 3 * p * q + q ^ 2).Prime :=
  by exact ⟨3361, 337, (by norm_num), by norm_num, by decide, by norm_num, (lucas_prime 14807861 2 [2, 2, 5, 23, 32191] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩) (by decide))⟩
private theorem exists_3699 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 3699 = p + OMA.S_oeis_a218754.c 3699 * q ∧ 2 * q ≤ 3699 ∧ (p ^ 2 + 3 * p * q + q ^ 2).Prime :=
  by exact ⟨3037, 331, (by norm_num), by norm_num, by decide, by norm_num, (lucas_prime 12348671 11 [2, 5, 19, 103, 631] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩) (by decide))⟩
private theorem exists_3700 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 3700 = p + OMA.S_oeis_a218754.c 3700 * q ∧ 2 * q ≤ 3700 ∧ (p ^ 2 + 3 * p * q + q ^ 2).Prime :=
  by exact ⟨3527, 173, (by norm_num), by norm_num, by decide, by norm_num, (lucas_prime 14300171 6 [2, 5, 191, 7487] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩) (by decide))⟩
private theorem exists_3701 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 3701 = p + OMA.S_oeis_a218754.c 3701 * q ∧ 2 * q ≤ 3701 ∧ (p ^ 2 + 3 * p * q + q ^ 2).Prime :=
  by exact ⟨3643, 29, (by norm_num), by norm_num, by decide, by norm_num, (lucas_prime 13589231 13 [2, 5, 479, 2837] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩) (by decide))⟩
private theorem exists_3702 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 3702 = p + OMA.S_oeis_a218754.c 3702 * q ∧ 2 * q ≤ 3702 ∧ (p ^ 2 + 3 * p * q + q ^ 2).Prime :=
  by exact ⟨3697, 5, (by norm_num), by norm_num, by decide, by norm_num, (lucas_prime 13723289 3 [2, 2, 2, 1715411] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩) (by decide))⟩
private theorem exists_3703 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 3703 = p + OMA.S_oeis_a218754.c 3703 * q ∧ 2 * q ≤ 3703 ∧ (p ^ 2 + 3 * p * q + q ^ 2).Prime :=
  by exact ⟨2789, 457, (by norm_num), by norm_num, by decide, by norm_num, (lucas_prime 11811089 3 [2, 2, 2, 2, 107, 6899] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩) (by decide))⟩
private theorem exists_3704 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 3704 = p + OMA.S_oeis_a218754.c 3704 * q ∧ 2 * q ≤ 3704 ∧ (p ^ 2 + 3 * p * q + q ^ 2).Prime :=
  by exact ⟨3701, 3, (by norm_num), by norm_num, by decide, by norm_num, (lucas_prime 13730719 6 [2, 3, 617, 3709] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩) (by decide))⟩
private theorem exists_3705 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 3705 = p + OMA.S_oeis_a218754.c 3705 * q ∧ 2 * q ≤ 3705 ∧ (p ^ 2 + 3 * p * q + q ^ 2).Prime :=
  by exact ⟨3701, 2, (by norm_num), by norm_num, by decide, by norm_num, (lucas_prime 13719611 2 [2, 5, 29, 47309] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩) (by decide))⟩
private theorem exists_3706 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 3706 = p + OMA.S_oeis_a218754.c 3706 * q ∧ 2 * q ≤ 3706 ∧ (p ^ 2 + 3 * p * q + q ^ 2).Prime :=
  by exact ⟨3617, 89, (by norm_num), by norm_num, by decide, by norm_num, (lucas_prime 14056349 2 [2, 2, 17, 421, 491] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩) (by decide))⟩
private theorem exists_3707 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 3707 = p + OMA.S_oeis_a218754.c 3707 * q ∧ 2 * q ≤ 3707 ∧ (p ^ 2 + 3 * p * q + q ^ 2).Prime :=
  by exact ⟨3701, 3, (by norm_num), by norm_num, by decide, by norm_num, (lucas_prime 13730719 6 [2, 3, 617, 3709] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩) (by decide))⟩
private theorem exists_3708 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 3708 = p + OMA.S_oeis_a218754.c 3708 * q ∧ 2 * q ≤ 3708 ∧ (p ^ 2 + 3 * p * q + q ^ 2).Prime :=
  by exact ⟨3691, 17, (by norm_num), by norm_num, by decide, by norm_num, (lucas_prime 13812011 2 [2, 5, 797, 1733] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩) (by decide))⟩
private theorem exists_3709 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 3709 = p + OMA.S_oeis_a218754.c 3709 * q ∧ 2 * q ≤ 3709 ∧ (p ^ 2 + 3 * p * q + q ^ 2).Prime :=
  by exact ⟨2711, 499, (by norm_num), by norm_num, by decide, by norm_num, (lucas_prime 11656889 3 [2, 2, 2, 1457111] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩) (by decide))⟩
private theorem exists_3710 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 3710 = p + OMA.S_oeis_a218754.c 3710 * q ∧ 2 * q ≤ 3710 ∧ (p ^ 2 + 3 * p * q + q ^ 2).Prime :=
  by exact ⟨3583, 127, (by norm_num), by norm_num, by decide, by norm_num, (lucas_prime 14219141 3 [2, 2, 5, 13, 17, 3217] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩) (by decide))⟩
private theorem exists_3711 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 3711 = p + OMA.S_oeis_a218754.c 3711 * q ∧ 2 * q ≤ 3711 ∧ (p ^ 2 + 3 * p * q + q ^ 2).Prime :=
  by exact ⟨3673, 19, (by norm_num), by norm_num, by decide, by norm_num, (lucas_prime 13700651 2 [2, 5, 5, 101, 2713] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩) (by decide))⟩
private theorem exists_3712 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 3712 = p + OMA.S_oeis_a218754.c 3712 * q ∧ 2 * q ≤ 3712 ∧ (p ^ 2 + 3 * p * q + q ^ 2).Prime :=
  by exact ⟨3533, 179, (by norm_num), by norm_num, by decide, by norm_num, (lucas_prime 14411351 11 [2, 5, 5, 288227] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩) (by decide))⟩
private theorem exists_3713 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 3713 = p + OMA.S_oeis_a218754.c 3713 * q ∧ 2 * q ≤ 3713 ∧ (p ^ 2 + 3 * p * q + q ^ 2).Prime :=
  by exact ⟨3499, 107, (by norm_num), by norm_num, by decide, by norm_num, (lucas_prime 13377629 2 [2, 2, 11, 23, 13219] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩) (by decide))⟩
private theorem exists_3714 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 3714 = p + OMA.S_oeis_a218754.c 3714 * q ∧ 2 * q ≤ 3714 ∧ (p ^ 2 + 3 * p * q + q ^ 2).Prime :=
  by exact ⟨3701, 13, (by norm_num), by norm_num, by decide, by norm_num, (lucas_prime 13841909 2 [2, 2, 883, 3919] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩) (by decide))⟩
private theorem exists_3715 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 3715 = p + OMA.S_oeis_a218754.c 3715 * q ∧ 2 * q ≤ 3715 ∧ (p ^ 2 + 3 * p * q + q ^ 2).Prime :=
  by exact ⟨3413, 151, (by norm_num), by norm_num, by decide, by norm_num, (lucas_prime 13217459 2 [2, 53, 124693] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩) (by decide))⟩
private theorem exists_3716 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 3716 = p + OMA.S_oeis_a218754.c 3716 * q ∧ 2 * q ≤ 3716 ∧ (p ^ 2 + 3 * p * q + q ^ 2).Prime :=
  by exact ⟨3709, 7, (by norm_num), by norm_num, by decide, by norm_num, (lucas_prime 13834619 6 [2, 7, 31, 127, 251] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩) (by decide))⟩
private theorem exists_3717 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 3717 = p + OMA.S_oeis_a218754.c 3717 * q ∧ 2 * q ≤ 3717 ∧ (p ^ 2 + 3 * p * q + q ^ 2).Prime :=
  by exact ⟨3631, 43, (by norm_num), by norm_num, by decide, by norm_num, (lucas_prime 13654409 3 [2, 2, 2, 1706801] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩) (by decide))⟩
private theorem exists_3718 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 3718 = p + OMA.S_oeis_a218754.c 3718 * q ∧ 2 * q ≤ 3718 ∧ (p ^ 2 + 3 * p * q + q ^ 2).Prime :=
  by exact ⟨3701, 17, (by norm_num), by norm_num, by decide, by norm_num, (lucas_prime 13886441 3 [2, 2, 2, 5, 347161] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩) (by decide))⟩
private theorem exists_3719 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 3719 = p + OMA.S_oeis_a218754.c 3719 * q ∧ 2 * q ≤ 3719 ∧ (p ^ 2 + 3 * p * q + q ^ 2).Prime :=
  by exact ⟨3457, 131, (by norm_num), by norm_num, by decide, by norm_num, (lucas_prime 13326611 7 [2, 5, 11, 121151] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩) (by decide))⟩
private theorem exists_3720 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 3720 = p + OMA.S_oeis_a218754.c 3720 * q ∧ 2 * q ≤ 3720 ∧ (p ^ 2 + 3 * p * q + q ^ 2).Prime :=
  by exact ⟨3697, 23, (by norm_num), by norm_num, by decide, by norm_num, (lucas_prime 13923431 7 [2, 5, 569, 2447] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩) (by decide))⟩
private theorem exists_3721 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 3721 = p + OMA.S_oeis_a218754.c 3721 * q ∧ 2 * q ≤ 3721 ∧ (p ^ 2 + 3 * p * q + q ^ 2).Prime :=
  by exact ⟨3299, 211, (by norm_num), by norm_num, by decide, by norm_num, (lucas_prime 13016189 2 [2, 2, 41, 79367] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩) (by decide))⟩
private theorem exists_3722 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 3722 = p + OMA.S_oeis_a218754.c 3722 * q ∧ 2 * q ≤ 3722 ∧ (p ^ 2 + 3 * p * q + q ^ 2).Prime :=
  by exact ⟨3583, 139, (by norm_num), by norm_num, by decide, by norm_num, (lucas_prime 14351321 3 [2, 2, 2, 5, 358783] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩) (by decide))⟩
private theorem exists_3723 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 3723 = p + OMA.S_oeis_a218754.c 3723 * q ∧ 2 * q ≤ 3723 ∧ (p ^ 2 + 3 * p * q + q ^ 2).Prime :=
  by exact ⟨3709, 7, (by norm_num), by norm_num, by decide, by norm_num, (lucas_prime 13834619 6 [2, 7, 31, 127, 251] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩) (by decide))⟩
private theorem exists_3724 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 3724 = p + OMA.S_oeis_a218754.c 3724 * q ∧ 2 * q ≤ 3724 ∧ (p ^ 2 + 3 * p * q + q ^ 2).Prime :=
  by exact ⟨3413, 311, (by norm_num), by norm_num, by decide, by norm_num, (lucas_prime 14929619 2 [2, 11, 101, 6719] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩) (by decide))⟩
private theorem exists_3725 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 3725 = p + OMA.S_oeis_a218754.c 3725 * q ∧ 2 * q ≤ 3725 ∧ (p ^ 2 + 3 * p * q + q ^ 2).Prime :=
  by exact ⟨3691, 17, (by norm_num), by norm_num, by decide, by norm_num, (lucas_prime 13812011 2 [2, 5, 797, 1733] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩) (by decide))⟩
private theorem exists_3726 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 3726 = p + OMA.S_oeis_a218754.c 3726 * q ∧ 2 * q ≤ 3726 ∧ (p ^ 2 + 3 * p * q + q ^ 2).Prime :=
  by exact ⟨3719, 7, (by norm_num), by norm_num, by decide, by norm_num, (lucas_prime 13909109 2 [2, 2, 53, 65609] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩) (by decide))⟩
private theorem exists_3727 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 3727 = p + OMA.S_oeis_a218754.c 3727 * q ∧ 2 * q ≤ 3727 ∧ (p ^ 2 + 3 * p * q + q ^ 2).Prime :=
  by exact ⟨3701, 13, (by norm_num), by norm_num, by decide, by norm_num, (lucas_prime 13841909 2 [2, 2, 883, 3919] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩) (by decide))⟩
private theorem exists_3728 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 3728 = p + OMA.S_oeis_a218754.c 3728 * q ∧ 2 * q ≤ 3728 ∧ (p ^ 2 + 3 * p * q + q ^ 2).Prime :=
  by exact ⟨3691, 37, (by norm_num), by norm_num, by decide, by norm_num, (lucas_prime 14034551 13 [2, 5, 5, 29, 9679] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩) (by decide))⟩
private theorem exists_3729 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 3729 = p + OMA.S_oeis_a218754.c 3729 * q ∧ 2 * q ≤ 3729 ∧ (p ^ 2 + 3 * p * q + q ^ 2).Prime :=
  by exact ⟨3571, 79, (by norm_num), by norm_num, by decide, by norm_num, (lucas_prime 13604609 3 [2, 2, 2, 2, 2, 2, 2, 2, 19, 2797] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩) (by decide))⟩
private theorem exists_3730 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 3730 = p + OMA.S_oeis_a218754.c 3730 * q ∧ 2 * q ≤ 3730 ∧ (p ^ 2 + 3 * p * q + q ^ 2).Prime :=
  by exact ⟨3581, 149, (by norm_num), by norm_num, by decide, by norm_num, (lucas_prime 14446469 2 [2, 2, 271, 13327] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩) (by decide))⟩
private theorem exists_3731 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 3731 = p + OMA.S_oeis_a218754.c 3731 * q ∧ 2 * q ≤ 3731 ∧ (p ^ 2 + 3 * p * q + q ^ 2).Prime :=
  by exact ⟨3673, 29, (by norm_num), by norm_num, by decide, by norm_num, (lucas_prime 13811321 6 [2, 2, 2, 5, 487, 709] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩) (by decide))⟩
private theorem exists_3732 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 3732 = p + OMA.S_oeis_a218754.c 3732 * q ∧ 2 * q ≤ 3732 ∧ (p ^ 2 + 3 * p * q + q ^ 2).Prime :=
  by exact ⟨3623, 109, (by norm_num), by norm_num, by decide, by norm_num, (lucas_prime 14322731 2 [2, 5, 1432273] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩) (by decide))⟩
private theorem exists_3733 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 3733 = p + OMA.S_oeis_a218754.c 3733 * q ∧ 2 * q ≤ 3733 ∧ (p ^ 2 + 3 * p * q + q ^ 2).Prime :=
  by exact ⟨3719, 7, (by norm_num), by norm_num, by decide, by norm_num, (lucas_prime 13909109 2 [2, 2, 53, 65609] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩) (by decide))⟩
private theorem exists_3734 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 3734 = p + OMA.S_oeis_a218754.c 3734 * q ∧ 2 * q ≤ 3734 ∧ (p ^ 2 + 3 * p * q + q ^ 2).Prime :=
  by exact ⟨3691, 43, (by norm_num), by norm_num, by decide, by norm_num, (lucas_prime 14101469 2 [2, 2, 3525367] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩) (by decide))⟩
private theorem exists_3735 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 3735 = p + OMA.S_oeis_a218754.c 3735 * q ∧ 2 * q ≤ 3735 ∧ (p ^ 2 + 3 * p * q + q ^ 2).Prime :=
  by exact ⟨3701, 17, (by norm_num), by norm_num, by decide, by norm_num, (lucas_prime 13886441 3 [2, 2, 2, 5, 347161] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩) (by decide))⟩
private theorem exists_3736 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 3736 = p + OMA.S_oeis_a218754.c 3736 * q ∧ 2 * q ≤ 3736 ∧ (p ^ 2 + 3 * p * q + q ^ 2).Prime :=
  by exact ⟨3677, 59, (by norm_num), by norm_num, by decide, by norm_num, (lucas_prime 14174639 13 [2, 53, 133723] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩) (by decide))⟩
private theorem exists_3737 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 3737 = p + OMA.S_oeis_a218754.c 3737 * q ∧ 2 * q ≤ 3737 ∧ (p ^ 2 + 3 * p * q + q ^ 2).Prime :=
  by exact ⟨3643, 47, (by norm_num), by norm_num, by decide, by norm_num, (lucas_prime 13787321 3 [2, 2, 2, 5, 344683] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩) (by decide))⟩
private theorem exists_3738 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 3738 = p + OMA.S_oeis_a218754.c 3738 * q ∧ 2 * q ≤ 3738 ∧ (p ^ 2 + 3 * p * q + q ^ 2).Prime :=
  by exact ⟨3733, 5, (by norm_num), by norm_num, by decide, by norm_num, (lucas_prime 13991309 2 [2, 2, 3497827] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩) (by decide))⟩
private theorem exists_3739 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 3739 = p + OMA.S_oeis_a218754.c 3739 * q ∧ 2 * q ≤ 3739 ∧ (p ^ 2 + 3 * p * q + q ^ 2).Prime :=
  by exact ⟨3677, 31, (by norm_num), by norm_num, by decide, by norm_num, (lucas_prime 13863251 2 [2, 5, 5, 5, 23, 2411] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩) (by decide))⟩
private theorem exists_3740 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 3740 = p + OMA.S_oeis_a218754.c 3740 * q ∧ 2 * q ≤ 3740 ∧ (p ^ 2 + 3 * p * q + q ^ 2).Prime :=
  by exact ⟨3643, 97, (by norm_num), by norm_num, by decide, by norm_num, (lucas_prime 14340971 2 [2, 5, 7, 204871] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩) (by decide))⟩
private theorem exists_3741 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 3741 = p + OMA.S_oeis_a218754.c 3741 * q ∧ 2 * q ≤ 3741 ∧ (p ^ 2 + 3 * p * q + q ^ 2).Prime :=
  by exact ⟨3079, 331, (by norm_num), by norm_num, by decide, by norm_num, (lucas_prime 12647249 3 [2, 2, 2, 2, 29, 97, 281] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩)⟩) (by decide))⟩
private theorem exists_3742 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 3742 = p + OMA.S_oeis_a218754.c 3742 * q ∧ 2 * q ≤ 3742 ∧ (p ^ 2 + 3 * p * q + q ^ 2).Prime :=
  by exact ⟨3323, 419, (by norm_num), by norm_num, by decide, by norm_num, (lucas_prime 15394901 2 [2, 2, 5, 5, 153949] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩) (by decide))⟩
private theorem exists_3743 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 3743 = p + OMA.S_oeis_a218754.c 3743 * q ∧ 2 * q ≤ 3743 ∧ (p ^ 2 + 3 * p * q + q ^ 2).Prime :=
  by exact ⟨3733, 5, (by norm_num), by norm_num, by decide, by norm_num, (lucas_prime 13991309 2 [2, 2, 3497827] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩) (by decide))⟩
private theorem exists_3744 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 3744 = p + OMA.S_oeis_a218754.c 3744 * q ∧ 2 * q ≤ 3744 ∧ (p ^ 2 + 3 * p * q + q ^ 2).Prime :=
  by exact ⟨3671, 73, (by norm_num), by norm_num, by decide, by norm_num, (lucas_prime 14285519 23 [2, 13, 549443] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩) (by decide))⟩
private theorem exists_3745 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 3745 = p + OMA.S_oeis_a218754.c 3745 * q ∧ 2 * q ≤ 3745 ∧ (p ^ 2 + 3 * p * q + q ^ 2).Prime :=
  by exact ⟨2591, 577, (by norm_num), by norm_num, by decide, by norm_num, (lucas_prime 11531231 17 [2, 5, 1153123] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩) (by decide))⟩
private theorem exists_3746 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 3746 = p + OMA.S_oeis_a218754.c 3746 * q ∧ 2 * q ≤ 3746 ∧ (p ^ 2 + 3 * p * q + q ^ 2).Prime :=
  by exact ⟨3637, 109, (by norm_num), by norm_num, by decide, by norm_num, (lucas_prime 14428949 2 [2, 2, 3607237] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩) (by decide))⟩
private theorem exists_3747 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 3747 = p + OMA.S_oeis_a218754.c 3747 * q ∧ 2 * q ≤ 3747 ∧ (p ^ 2 + 3 * p * q + q ^ 2).Prime :=
  by exact ⟨3613, 67, (by norm_num), by norm_num, by decide, by norm_num, (lucas_prime 13784471 7 [2, 5, 7, 191, 1031] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩) (by decide))⟩
private theorem exists_3748 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 3748 = p + OMA.S_oeis_a218754.c 3748 * q ∧ 2 * q ≤ 3748 ∧ (p ^ 2 + 3 * p * q + q ^ 2).Prime :=
  by exact ⟨3491, 257, (by norm_num), by norm_num, by decide, by norm_num, (lucas_prime 14944691 2 [2, 5, 107, 13967] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩) (by decide))⟩
private theorem exists_3749 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 3749 = p + OMA.S_oeis_a218754.c 3749 * q ∧ 2 * q ≤ 3749 ∧ (p ^ 2 + 3 * p * q + q ^ 2).Prime :=
  by exact ⟨3571, 89, (by norm_num), by norm_num, by decide, by norm_num, (lucas_prime 13713419 2 [2, 191, 35899] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩) (by decide))⟩
private theorem exists_3750 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 3750 = p + OMA.S_oeis_a218754.c 3750 * q ∧ 2 * q ≤ 3750 ∧ (p ^ 2 + 3 * p * q + q ^ 2).Prime :=
  by exact ⟨3727, 23, (by norm_num), by norm_num, by decide, by norm_num, (lucas_prime 14148221 2 [2, 2, 5, 23, 30757] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩) (by decide))⟩

private theorem block_3601_3625 (n : ℕ) (hlo : 3601 ≤ n) (hhi : n ≤ 3625) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ n = p + OMA.S_oeis_a218754.c n * q ∧ 2 * q ≤ n ∧ (p ^ 2 + 3 * p * q + q ^ 2).Prime := by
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
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ n = p + OMA.S_oeis_a218754.c n * q ∧ 2 * q ≤ n ∧ (p ^ 2 + 3 * p * q + q ^ 2).Prime := by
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
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ n = p + OMA.S_oeis_a218754.c n * q ∧ 2 * q ≤ n ∧ (p ^ 2 + 3 * p * q + q ^ 2).Prime := by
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
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ n = p + OMA.S_oeis_a218754.c n * q ∧ 2 * q ≤ n ∧ (p ^ 2 + 3 * p * q + q ^ 2).Prime := by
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
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ n = p + OMA.S_oeis_a218754.c n * q ∧ 2 * q ≤ n ∧ (p ^ 2 + 3 * p * q + q ^ 2).Prime := by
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
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ n = p + OMA.S_oeis_a218754.c n * q ∧ 2 * q ≤ n ∧ (p ^ 2 + 3 * p * q + q ^ 2).Prime := by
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
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ n = p + OMA.S_oeis_a218754.c n * q ∧ 2 * q ≤ n ∧ (p ^ 2 + 3 * p * q + q ^ 2).Prime := by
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

def H1 : Prop := ∀ n : ℕ, 3600 < n → n ≤ 3750 → ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ n = p + OMA.S_oeis_a218754.c n * q ∧ 2 * q ≤ n ∧ (p ^ 2 + 3 * p * q + q ^ 2).Prime

def H2 : Prop := ∀ n : ℕ, 3750 < n → ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ n = p + OMA.S_oeis_a218754.c n * q ∧ 2 * q ≤ n ∧ (p ^ 2 + 3 * p * q + q ^ 2).Prime

theorem H1_holds : H1 := by
  intro n hlo hhi
  have hl : 3601 ≤ n := by omega
  exact of_range n hl hhi

theorem main : H1 → H2 → OMA.R_oeis_a218754_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 n hlo
  by_cases hle : n ≤ 3750
  · exact h1 n hlo hle
  · exact h2 n (by omega)

end OMA.R_oeis_a218754_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

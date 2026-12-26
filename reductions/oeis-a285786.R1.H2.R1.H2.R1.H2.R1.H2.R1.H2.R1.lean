import OMAReductions.R_oeis_a285786_R1_H2_R1_H2_R1_H2_R1_H2_R1
import Mathlib

/-! Threshold split for H2 of oeis-a285786.R1.H2.R1.H2.R1.H2.R1.H2.R1 at k = 750 (cases in [601, 750]). -/

namespace OMA.R_oeis_a285786_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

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

private theorem exists_601 : ∃ p : ℕ, Nat.Prime p ∧ (601 + 1) ^ 2 < p ∧ p < (601 + 1) * (601 + 2) :=
  ⟨362407, (lucas_prime 362407 5 [2, 3, 11, 17, 17, 19] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_602 : ∃ p : ℕ, Nat.Prime p ∧ (602 + 1) ^ 2 < p ∧ p < (602 + 1) * (602 + 2) :=
  ⟨363611, (lucas_prime 363611 2 [2, 5, 13, 2797] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_603 : ∃ p : ℕ, Nat.Prime p ∧ (603 + 1) ^ 2 < p ∧ p < (603 + 1) * (603 + 2) :=
  ⟨364829, (lucas_prime 364829 2 [2, 2, 223, 409] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_604 : ∃ p : ℕ, Nat.Prime p ∧ (604 + 1) ^ 2 < p ∧ p < (604 + 1) * (604 + 2) :=
  ⟨366029, (lucas_prime 366029 2 [2, 2, 13, 7039] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_605 : ∃ p : ℕ, Nat.Prime p ∧ (605 + 1) ^ 2 < p ∧ p < (605 + 1) * (605 + 2) :=
  ⟨367243, (lucas_prime 367243 5 [2, 3, 97, 631] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_606 : ∃ p : ℕ, Nat.Prime p ∧ (606 + 1) ^ 2 < p ∧ p < (606 + 1) * (606 + 2) :=
  ⟨368453, (lucas_prime 368453 2 [2, 2, 7, 13159] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_607 : ∃ p : ℕ, Nat.Prime p ∧ (607 + 1) ^ 2 < p ∧ p < (607 + 1) * (607 + 2) :=
  ⟨369673, (lucas_prime 369673 5 [2, 2, 2, 3, 73, 211] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_608 : ∃ p : ℕ, Nat.Prime p ∧ (608 + 1) ^ 2 < p ∧ p < (608 + 1) * (608 + 2) :=
  ⟨370883, (lucas_prime 370883 2 [2, 185441] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_609 : ∃ p : ℕ, Nat.Prime p ∧ (609 + 1) ^ 2 < p ∧ p < (609 + 1) * (609 + 2) :=
  ⟨372107, (lucas_prime 372107 5 [2, 7, 7, 3797] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_610 : ∃ p : ℕ, Nat.Prime p ∧ (610 + 1) ^ 2 < p ∧ p < (610 + 1) * (610 + 2) :=
  ⟨373327, (lucas_prime 373327 3 [2, 3, 43, 1447] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_611 : ∃ p : ℕ, Nat.Prime p ∧ (611 + 1) ^ 2 < p ∧ p < (611 + 1) * (611 + 2) :=
  ⟨374557, (lucas_prime 374557 2 [2, 2, 3, 7, 7, 7, 7, 13] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_612 : ∃ p : ℕ, Nat.Prime p ∧ (612 + 1) ^ 2 < p ∧ p < (612 + 1) * (612 + 2) :=
  ⟨375773, (lucas_prime 375773 2 [2, 2, 37, 2539] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_613 : ∃ p : ℕ, Nat.Prime p ∧ (613 + 1) ^ 2 < p ∧ p < (613 + 1) * (613 + 2) :=
  ⟨377011, (lucas_prime 377011 3 [2, 3, 3, 5, 59, 71] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_614 : ∃ p : ℕ, Nat.Prime p ∧ (614 + 1) ^ 2 < p ∧ p < (614 + 1) * (614 + 2) :=
  ⟨378229, (lucas_prime 378229 6 [2, 2, 3, 43, 733] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_615 : ∃ p : ℕ, Nat.Prime p ∧ (615 + 1) ^ 2 < p ∧ p < (615 + 1) * (615 + 2) :=
  ⟨379459, (lucas_prime 379459 2 [2, 3, 3, 3, 7027] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_616 : ∃ p : ℕ, Nat.Prime p ∧ (616 + 1) ^ 2 < p ∧ p < (616 + 1) * (616 + 2) :=
  ⟨380707, (lucas_prime 380707 2 [2, 3, 107, 593] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_617 : ∃ p : ℕ, Nat.Prime p ∧ (617 + 1) ^ 2 < p ∧ p < (617 + 1) * (617 + 2) :=
  ⟨381937, (lucas_prime 381937 5 [2, 2, 2, 2, 3, 73, 109] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_618 : ∃ p : ℕ, Nat.Prime p ∧ (618 + 1) ^ 2 < p ∧ p < (618 + 1) * (618 + 2) :=
  ⟨383171, (lucas_prime 383171 2 [2, 5, 38317] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_619 : ∃ p : ℕ, Nat.Prime p ∧ (619 + 1) ^ 2 < p ∧ p < (619 + 1) * (619 + 2) :=
  ⟨384403, (lucas_prime 384403 2 [2, 3, 64067] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_620 : ∃ p : ℕ, Nat.Prime p ∧ (620 + 1) ^ 2 < p ∧ p < (620 + 1) * (620 + 2) :=
  ⟨385657, (lucas_prime 385657 5 [2, 2, 2, 3, 16069] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_621 : ∃ p : ℕ, Nat.Prime p ∧ (621 + 1) ^ 2 < p ∧ p < (621 + 1) * (621 + 2) :=
  ⟨386887, (lucas_prime 386887 6 [2, 3, 17, 3793] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_622 : ∃ p : ℕ, Nat.Prime p ∧ (622 + 1) ^ 2 < p ∧ p < (622 + 1) * (622 + 2) :=
  ⟨388133, (lucas_prime 388133 2 [2, 2, 19, 5107] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_623 : ∃ p : ℕ, Nat.Prime p ∧ (623 + 1) ^ 2 < p ∧ p < (623 + 1) * (623 + 2) :=
  ⟨389381, (lucas_prime 389381 2 [2, 2, 5, 19469] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_624 : ∃ p : ℕ, Nat.Prime p ∧ (624 + 1) ^ 2 < p ∧ p < (624 + 1) * (624 + 2) :=
  ⟨390647, (lucas_prime 390647 5 [2, 37, 5279] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_625 : ∃ p : ℕ, Nat.Prime p ∧ (625 + 1) ^ 2 < p ∧ p < (625 + 1) * (625 + 2) :=
  ⟨391879, (lucas_prime 391879 3 [2, 3, 3, 3, 3, 41, 59] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_626 : ∃ p : ℕ, Nat.Prime p ∧ (626 + 1) ^ 2 < p ∧ p < (626 + 1) * (626 + 2) :=
  ⟨393137, (lucas_prime 393137 3 [2, 2, 2, 2, 24571] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_627 : ∃ p : ℕ, Nat.Prime p ∧ (627 + 1) ^ 2 < p ∧ p < (627 + 1) * (627 + 2) :=
  ⟨394393, (lucas_prime 394393 5 [2, 2, 2, 3, 16433] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_628 : ∃ p : ℕ, Nat.Prime p ∧ (628 + 1) ^ 2 < p ∧ p < (628 + 1) * (628 + 2) :=
  ⟨395657, (lucas_prime 395657 3 [2, 2, 2, 19, 19, 137] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_629 : ∃ p : ℕ, Nat.Prime p ∧ (629 + 1) ^ 2 < p ∧ p < (629 + 1) * (629 + 2) :=
  ⟨396919, (lucas_prime 396919 6 [2, 3, 3, 22051] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_630 : ∃ p : ℕ, Nat.Prime p ∧ (630 + 1) ^ 2 < p ∧ p < (630 + 1) * (630 + 2) :=
  ⟨398171, (lucas_prime 398171 2 [2, 5, 29, 1373] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_631 : ∃ p : ℕ, Nat.Prime p ∧ (631 + 1) ^ 2 < p ∧ p < (631 + 1) * (631 + 2) :=
  ⟨399433, (lucas_prime 399433 7 [2, 2, 2, 3, 11, 17, 89] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_632 : ∃ p : ℕ, Nat.Prime p ∧ (632 + 1) ^ 2 < p ∧ p < (632 + 1) * (632 + 2) :=
  ⟨400703, (lucas_prime 400703 5 [2, 200351] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_633 : ∃ p : ℕ, Nat.Prime p ∧ (633 + 1) ^ 2 < p ∧ p < (633 + 1) * (633 + 2) :=
  ⟨401957, (lucas_prime 401957 2 [2, 2, 317, 317] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_634 : ∃ p : ℕ, Nat.Prime p ∧ (634 + 1) ^ 2 < p ∧ p < (634 + 1) * (634 + 2) :=
  ⟨403241, (lucas_prime 403241 7 [2, 2, 2, 5, 17, 593] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_635 : ∃ p : ℕ, Nat.Prime p ∧ (635 + 1) ^ 2 < p ∧ p < (635 + 1) * (635 + 2) :=
  ⟨404497, (lucas_prime 404497 5 [2, 2, 2, 2, 3, 3, 53, 53] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_636 : ∃ p : ℕ, Nat.Prime p ∧ (636 + 1) ^ 2 < p ∧ p < (636 + 1) * (636 + 2) :=
  ⟨405781, (lucas_prime 405781 2 [2, 2, 3, 5, 6763] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_637 : ∃ p : ℕ, Nat.Prime p ∧ (637 + 1) ^ 2 < p ∧ p < (637 + 1) * (637 + 2) :=
  ⟨407047, (lucas_prime 407047 6 [2, 3, 179, 379] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_638 : ∃ p : ℕ, Nat.Prime p ∧ (638 + 1) ^ 2 < p ∧ p < (638 + 1) * (638 + 2) :=
  ⟨408337, (lucas_prime 408337 5 [2, 2, 2, 2, 3, 47, 181] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_639 : ∃ p : ℕ, Nat.Prime p ∧ (639 + 1) ^ 2 < p ∧ p < (639 + 1) * (639 + 2) :=
  ⟨409609, (lucas_prime 409609 11 [2, 2, 2, 3, 3, 5689] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_640 : ∃ p : ℕ, Nat.Prime p ∧ (640 + 1) ^ 2 < p ∧ p < (640 + 1) * (640 + 2) :=
  ⟨410899, (lucas_prime 410899 3 [2, 3, 68483] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_641 : ∃ p : ℕ, Nat.Prime p ∧ (641 + 1) ^ 2 < p ∧ p < (641 + 1) * (641 + 2) :=
  ⟨412171, (lucas_prime 412171 2 [2, 3, 5, 11, 1249] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_642 : ∃ p : ℕ, Nat.Prime p ∧ (642 + 1) ^ 2 < p ∧ p < (642 + 1) * (642 + 2) :=
  ⟨413461, (lucas_prime 413461 2 [2, 2, 3, 3, 5, 2297] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_643 : ∃ p : ℕ, Nat.Prime p ∧ (643 + 1) ^ 2 < p ∧ p < (643 + 1) * (643 + 2) :=
  ⟨414737, (lucas_prime 414737 3 [2, 2, 2, 2, 7, 7, 23, 23] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_644 : ∃ p : ℕ, Nat.Prime p ∧ (644 + 1) ^ 2 < p ∧ p < (644 + 1) * (644 + 2) :=
  ⟨416071, (lucas_prime 416071 13 [2, 3, 3, 3, 5, 23, 67] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_645 : ∃ p : ℕ, Nat.Prime p ∧ (645 + 1) ^ 2 < p ∧ p < (645 + 1) * (645 + 2) :=
  ⟨417317, (lucas_prime 417317 2 [2, 2, 17, 17, 19, 19] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_646 : ∃ p : ℕ, Nat.Prime p ∧ (646 + 1) ^ 2 < p ∧ p < (646 + 1) * (646 + 2) :=
  ⟨418631, (lucas_prime 418631 11 [2, 5, 41863] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_647 : ∃ p : ℕ, Nat.Prime p ∧ (647 + 1) ^ 2 < p ∧ p < (647 + 1) * (647 + 2) :=
  ⟨419921, (lucas_prime 419921 3 [2, 2, 2, 2, 5, 29, 181] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_648 : ∃ p : ℕ, Nat.Prime p ∧ (648 + 1) ^ 2 < p ∧ p < (648 + 1) * (648 + 2) :=
  ⟨421207, (lucas_prime 421207 3 [2, 3, 70201] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_649 : ∃ p : ℕ, Nat.Prime p ∧ (649 + 1) ^ 2 < p ∧ p < (649 + 1) * (649 + 2) :=
  ⟨422537, (lucas_prime 422537 3 [2, 2, 2, 52817] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_650 : ∃ p : ℕ, Nat.Prime p ∧ (650 + 1) ^ 2 < p ∧ p < (650 + 1) * (650 + 2) :=
  ⟨423803, (lucas_prime 423803 2 [2, 313, 677] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_651 : ∃ p : ℕ, Nat.Prime p ∧ (651 + 1) ^ 2 < p ∧ p < (651 + 1) * (651 + 2) :=
  ⟨425107, (lucas_prime 425107 2 [2, 3, 3, 11, 19, 113] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_652 : ∃ p : ℕ, Nat.Prime p ∧ (652 + 1) ^ 2 < p ∧ p < (652 + 1) * (652 + 2) :=
  ⟨426421, (lucas_prime 426421 2 [2, 2, 3, 3, 5, 23, 103] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_653 : ∃ p : ℕ, Nat.Prime p ∧ (653 + 1) ^ 2 < p ∧ p < (653 + 1) * (653 + 2) :=
  ⟨427717, (lucas_prime 427717 2 [2, 2, 3, 3, 109, 109] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_654 : ∃ p : ℕ, Nat.Prime p ∧ (654 + 1) ^ 2 < p ∧ p < (654 + 1) * (654 + 2) :=
  ⟨429043, (lucas_prime 429043 2 [2, 3, 23, 3109] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_655 : ∃ p : ℕ, Nat.Prime p ∧ (655 + 1) ^ 2 < p ∧ p < (655 + 1) * (655 + 2) :=
  ⟨430343, (lucas_prime 430343 5 [2, 11, 31, 631] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_656 : ∃ p : ℕ, Nat.Prime p ∧ (656 + 1) ^ 2 < p ∧ p < (656 + 1) * (656 + 2) :=
  ⟨431657, (lucas_prime 431657 3 [2, 2, 2, 79, 683] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_657 : ∃ p : ℕ, Nat.Prime p ∧ (657 + 1) ^ 2 < p ∧ p < (657 + 1) * (657 + 2) :=
  ⟨432979, (lucas_prime 432979 2 [2, 3, 7, 13, 13, 61] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_658 : ∃ p : ℕ, Nat.Prime p ∧ (658 + 1) ^ 2 < p ∧ p < (658 + 1) * (658 + 2) :=
  ⟨434293, (lucas_prime 434293 2 [2, 2, 3, 36191] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_659 : ∃ p : ℕ, Nat.Prime p ∧ (659 + 1) ^ 2 < p ∧ p < (659 + 1) * (659 + 2) :=
  ⟨435619, (lucas_prime 435619 2 [2, 3, 3, 3, 3, 2689] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_660 : ∃ p : ℕ, Nat.Prime p ∧ (660 + 1) ^ 2 < p ∧ p < (660 + 1) * (660 + 2) :=
  ⟨436957, (lucas_prime 436957 5 [2, 2, 3, 13, 2801] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_661 : ∃ p : ℕ, Nat.Prime p ∧ (661 + 1) ^ 2 < p ∧ p < (661 + 1) * (661 + 2) :=
  ⟨438253, (lucas_prime 438253 11 [2, 2, 3, 59, 619] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_662 : ∃ p : ℕ, Nat.Prime p ∧ (662 + 1) ^ 2 < p ∧ p < (662 + 1) * (662 + 2) :=
  ⟨439573, (lucas_prime 439573 5 [2, 2, 3, 7, 5233] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_663 : ∃ p : ℕ, Nat.Prime p ∧ (663 + 1) ^ 2 < p ∧ p < (663 + 1) * (663 + 2) :=
  ⟨440903, (lucas_prime 440903 5 [2, 7, 7, 11, 409] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_664 : ∃ p : ℕ, Nat.Prime p ∧ (664 + 1) ^ 2 < p ∧ p < (664 + 1) * (664 + 2) :=
  ⟨442229, (lucas_prime 442229 2 [2, 2, 110557] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_665 : ∃ p : ℕ, Nat.Prime p ∧ (665 + 1) ^ 2 < p ∧ p < (665 + 1) * (665 + 2) :=
  ⟨443561, (lucas_prime 443561 3 [2, 2, 2, 5, 13, 853] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_666 : ∃ p : ℕ, Nat.Prime p ∧ (666 + 1) ^ 2 < p ∧ p < (666 + 1) * (666 + 2) :=
  ⟨444893, (lucas_prime 444893 2 [2, 2, 7, 15889] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_667 : ∃ p : ℕ, Nat.Prime p ∧ (667 + 1) ^ 2 < p ∧ p < (667 + 1) * (667 + 2) :=
  ⟨446227, (lucas_prime 446227 2 [2, 3, 11, 6761] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_668 : ∃ p : ℕ, Nat.Prime p ∧ (668 + 1) ^ 2 < p ∧ p < (668 + 1) * (668 + 2) :=
  ⟨447569, (lucas_prime 447569 3 [2, 2, 2, 2, 11, 2543] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_669 : ∃ p : ℕ, Nat.Prime p ∧ (669 + 1) ^ 2 < p ∧ p < (669 + 1) * (669 + 2) :=
  ⟨448907, (lucas_prime 448907 2 [2, 389, 577] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_670 : ∃ p : ℕ, Nat.Prime p ∧ (670 + 1) ^ 2 < p ∧ p < (670 + 1) * (670 + 2) :=
  ⟨450257, (lucas_prime 450257 3 [2, 2, 2, 2, 107, 263] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_671 : ∃ p : ℕ, Nat.Prime p ∧ (671 + 1) ^ 2 < p ∧ p < (671 + 1) * (671 + 2) :=
  ⟨451601, (lucas_prime 451601 3 [2, 2, 2, 2, 5, 5, 1129] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_672 : ∃ p : ℕ, Nat.Prime p ∧ (672 + 1) ^ 2 < p ∧ p < (672 + 1) * (672 + 2) :=
  ⟨452953, (lucas_prime 452953 10 [2, 2, 2, 3, 3, 3, 3, 3, 233] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_673 : ∃ p : ℕ, Nat.Prime p ∧ (673 + 1) ^ 2 < p ∧ p < (673 + 1) * (673 + 2) :=
  ⟨454277, (lucas_prime 454277 2 [2, 2, 337, 337] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_674 : ∃ p : ℕ, Nat.Prime p ∧ (674 + 1) ^ 2 < p ∧ p < (674 + 1) * (674 + 2) :=
  ⟨455627, (lucas_prime 455627 2 [2, 409, 557] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_675 : ∃ p : ℕ, Nat.Prime p ∧ (675 + 1) ^ 2 < p ∧ p < (675 + 1) * (675 + 2) :=
  ⟨456979, (lucas_prime 456979 2 [2, 3, 76163] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_676 : ∃ p : ℕ, Nat.Prime p ∧ (676 + 1) ^ 2 < p ∧ p < (676 + 1) * (676 + 2) :=
  ⟨458333, (lucas_prime 458333 2 [2, 2, 7, 16369] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_677 : ∃ p : ℕ, Nat.Prime p ∧ (677 + 1) ^ 2 < p ∧ p < (677 + 1) * (677 + 2) :=
  ⟨459691, (lucas_prime 459691 3 [2, 3, 5, 7, 11, 199] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_678 : ∃ p : ℕ, Nat.Prime p ∧ (678 + 1) ^ 2 < p ∧ p < (678 + 1) * (678 + 2) :=
  ⟨461051, (lucas_prime 461051 2 [2, 5, 5, 9221] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_679 : ∃ p : ℕ, Nat.Prime p ∧ (679 + 1) ^ 2 < p ∧ p < (679 + 1) * (679 + 2) :=
  ⟨462401, (lucas_prime 462401 3 [2, 2, 2, 2, 2, 2, 5, 5, 17, 17] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_680 : ∃ p : ℕ, Nat.Prime p ∧ (680 + 1) ^ 2 < p ∧ p < (680 + 1) * (680 + 2) :=
  ⟨463763, (lucas_prime 463763 2 [2, 13, 17837] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_681 : ∃ p : ℕ, Nat.Prime p ∧ (681 + 1) ^ 2 < p ∧ p < (681 + 1) * (681 + 2) :=
  ⟨465133, (lucas_prime 465133 5 [2, 2, 3, 83, 467] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_682 : ∃ p : ℕ, Nat.Prime p ∧ (682 + 1) ^ 2 < p ∧ p < (682 + 1) * (682 + 2) :=
  ⟨466517, (lucas_prime 466517 2 [2, 2, 223, 523] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_683 : ∃ p : ℕ, Nat.Prime p ∧ (683 + 1) ^ 2 < p ∧ p < (683 + 1) * (683 + 2) :=
  ⟨467867, (lucas_prime 467867 6 [2, 7, 23, 1453] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_684 : ∃ p : ℕ, Nat.Prime p ∧ (684 + 1) ^ 2 < p ∧ p < (684 + 1) * (684 + 2) :=
  ⟨469229, (lucas_prime 469229 2 [2, 2, 117307] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_685 : ∃ p : ℕ, Nat.Prime p ∧ (685 + 1) ^ 2 < p ∧ p < (685 + 1) * (685 + 2) :=
  ⟨470597, (lucas_prime 470597 2 [2, 2, 7, 7, 7, 7, 7, 7] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_686 : ∃ p : ℕ, Nat.Prime p ∧ (686 + 1) ^ 2 < p ∧ p < (686 + 1) * (686 + 2) :=
  ⟨471997, (lucas_prime 471997 2 [2, 2, 3, 3, 7, 1873] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_687 : ∃ p : ℕ, Nat.Prime p ∧ (687 + 1) ^ 2 < p ∧ p < (687 + 1) * (687 + 2) :=
  ⟨473351, (lucas_prime 473351 7 [2, 5, 5, 9467] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_688 : ∃ p : ℕ, Nat.Prime p ∧ (688 + 1) ^ 2 < p ∧ p < (688 + 1) * (688 + 2) :=
  ⟨474737, (lucas_prime 474737 3 [2, 2, 2, 2, 29671] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_689 : ∃ p : ℕ, Nat.Prime p ∧ (689 + 1) ^ 2 < p ∧ p < (689 + 1) * (689 + 2) :=
  ⟨476101, (lucas_prime 476101 6 [2, 2, 3, 3, 5, 5, 23, 23] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_690 : ∃ p : ℕ, Nat.Prime p ∧ (690 + 1) ^ 2 < p ∧ p < (690 + 1) * (690 + 2) :=
  ⟨477497, (lucas_prime 477497 3 [2, 2, 2, 17, 3511] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_691 : ∃ p : ℕ, Nat.Prime p ∧ (691 + 1) ^ 2 < p ∧ p < (691 + 1) * (691 + 2) :=
  ⟨478871, (lucas_prime 478871 21 [2, 5, 7, 6841] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_692 : ∃ p : ℕ, Nat.Prime p ∧ (692 + 1) ^ 2 < p ∧ p < (692 + 1) * (692 + 2) :=
  ⟨480287, (lucas_prime 480287 5 [2, 23, 53, 197] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_693 : ∃ p : ℕ, Nat.Prime p ∧ (693 + 1) ^ 2 < p ∧ p < (693 + 1) * (693 + 2) :=
  ⟨481639, (lucas_prime 481639 6 [2, 3, 80273] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_694 : ∃ p : ℕ, Nat.Prime p ∧ (694 + 1) ^ 2 < p ∧ p < (694 + 1) * (694 + 2) :=
  ⟨483031, (lucas_prime 483031 3 [2, 3, 3, 3, 5, 1789] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_695 : ∃ p : ℕ, Nat.Prime p ∧ (695 + 1) ^ 2 < p ∧ p < (695 + 1) * (695 + 2) :=
  ⟨484417, (lucas_prime 484417 7 [2, 2, 2, 2, 2, 2, 3, 3, 29, 29] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_696 : ∃ p : ℕ, Nat.Prime p ∧ (696 + 1) ^ 2 < p ∧ p < (696 + 1) * (696 + 2) :=
  ⟨485819, (lucas_prime 485819 2 [2, 449, 541] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_697 : ∃ p : ℕ, Nat.Prime p ∧ (697 + 1) ^ 2 < p ∧ p < (697 + 1) * (697 + 2) :=
  ⟨487211, (lucas_prime 487211 2 [2, 5, 83, 587] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_698 : ∃ p : ℕ, Nat.Prime p ∧ (698 + 1) ^ 2 < p ∧ p < (698 + 1) * (698 + 2) :=
  ⟨488603, (lucas_prime 488603 2 [2, 244301] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_699 : ∃ p : ℕ, Nat.Prime p ∧ (699 + 1) ^ 2 < p ∧ p < (699 + 1) * (699 + 2) :=
  ⟨490001, (lucas_prime 490001 6 [2, 2, 2, 2, 5, 5, 5, 5, 7, 7] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_700 : ∃ p : ℕ, Nat.Prime p ∧ (700 + 1) ^ 2 < p ∧ p < (700 + 1) * (700 + 2) :=
  ⟨491417, (lucas_prime 491417 3 [2, 2, 2, 19, 53, 61] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_701 : ∃ p : ℕ, Nat.Prime p ∧ (701 + 1) ^ 2 < p ∧ p < (701 + 1) * (701 + 2) :=
  ⟨492839, (lucas_prime 492839 7 [2, 31, 7949] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_702 : ∃ p : ℕ, Nat.Prime p ∧ (702 + 1) ^ 2 < p ∧ p < (702 + 1) * (702 + 2) :=
  ⟨494213, (lucas_prime 494213 2 [2, 2, 123553] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_703 : ∃ p : ℕ, Nat.Prime p ∧ (703 + 1) ^ 2 < p ∧ p < (703 + 1) * (703 + 2) :=
  ⟨495617, (lucas_prime 495617 3 [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 11, 11] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_704 : ∃ p : ℕ, Nat.Prime p ∧ (704 + 1) ^ 2 < p ∧ p < (704 + 1) * (704 + 2) :=
  ⟨497041, (lucas_prime 497041 11 [2, 2, 2, 2, 3, 5, 19, 109] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_705 : ∃ p : ℕ, Nat.Prime p ∧ (705 + 1) ^ 2 < p ∧ p < (705 + 1) * (705 + 2) :=
  ⟨498439, (lucas_prime 498439 3 [2, 3, 3, 27691] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_706 : ∃ p : ℕ, Nat.Prime p ∧ (706 + 1) ^ 2 < p ∧ p < (706 + 1) * (706 + 2) :=
  ⟨499853, (lucas_prime 499853 2 [2, 2, 19, 6577] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_707 : ∃ p : ℕ, Nat.Prime p ∧ (707 + 1) ^ 2 < p ∧ p < (707 + 1) * (707 + 2) :=
  ⟨501271, (lucas_prime 501271 12 [2, 3, 5, 7, 7, 11, 31] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_708 : ∃ p : ℕ, Nat.Prime p ∧ (708 + 1) ^ 2 < p ∧ p < (708 + 1) * (708 + 2) :=
  ⟨502687, (lucas_prime 502687 3 [2, 3, 3, 3, 3, 29, 107] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_709 : ∃ p : ℕ, Nat.Prime p ∧ (709 + 1) ^ 2 < p ∧ p < (709 + 1) * (709 + 2) :=
  ⟨504103, (lucas_prime 504103 5 [2, 3, 84017] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_710 : ∃ p : ℕ, Nat.Prime p ∧ (710 + 1) ^ 2 < p ∧ p < (710 + 1) * (710 + 2) :=
  ⟨505523, (lucas_prime 505523 2 [2, 252761] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_711 : ∃ p : ℕ, Nat.Prime p ∧ (711 + 1) ^ 2 < p ∧ p < (711 + 1) * (711 + 2) :=
  ⟨506963, (lucas_prime 506963 2 [2, 253481] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_712 : ∃ p : ℕ, Nat.Prime p ∧ (712 + 1) ^ 2 < p ∧ p < (712 + 1) * (712 + 2) :=
  ⟨508373, (lucas_prime 508373 2 [2, 2, 73, 1741] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_713 : ∃ p : ℕ, Nat.Prime p ∧ (713 + 1) ^ 2 < p ∧ p < (713 + 1) * (713 + 2) :=
  ⟨509797, (lucas_prime 509797 2 [2, 2, 3, 3, 7, 7, 17, 17] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_714 : ∃ p : ℕ, Nat.Prime p ∧ (714 + 1) ^ 2 < p ∧ p < (714 + 1) * (714 + 2) :=
  ⟨511237, (lucas_prime 511237 2 [2, 2, 3, 3, 11, 1291] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_715 : ∃ p : ℕ, Nat.Prime p ∧ (715 + 1) ^ 2 < p ∧ p < (715 + 1) * (715 + 2) :=
  ⟨512657, (lucas_prime 512657 3 [2, 2, 2, 2, 179, 179] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_716 : ∃ p : ℕ, Nat.Prime p ∧ (716 + 1) ^ 2 < p ∧ p < (716 + 1) * (716 + 2) :=
  ⟨514093, (lucas_prime 514093 6 [2, 2, 3, 42841] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_717 : ∃ p : ℕ, Nat.Prime p ∧ (717 + 1) ^ 2 < p ∧ p < (717 + 1) * (717 + 2) :=
  ⟨515539, (lucas_prime 515539 2 [2, 3, 3, 3, 9547] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_718 : ∃ p : ℕ, Nat.Prime p ∧ (718 + 1) ^ 2 < p ∧ p < (718 + 1) * (718 + 2) :=
  ⟨516973, (lucas_prime 516973 2 [2, 2, 3, 67, 643] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_719 : ∃ p : ℕ, Nat.Prime p ∧ (719 + 1) ^ 2 < p ∧ p < (719 + 1) * (719 + 2) :=
  ⟨518411, (lucas_prime 518411 2 [2, 5, 47, 1103] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_720 : ∃ p : ℕ, Nat.Prime p ∧ (720 + 1) ^ 2 < p ∧ p < (720 + 1) * (720 + 2) :=
  ⟨519863, (lucas_prime 519863 5 [2, 7, 71, 523] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_721 : ∃ p : ℕ, Nat.Prime p ∧ (721 + 1) ^ 2 < p ∧ p < (721 + 1) * (721 + 2) :=
  ⟨521299, (lucas_prime 521299 2 [2, 3, 3, 28961] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_722 : ∃ p : ℕ, Nat.Prime p ∧ (722 + 1) ^ 2 < p ∧ p < (722 + 1) * (722 + 2) :=
  ⟨522737, (lucas_prime 522737 3 [2, 2, 2, 2, 37, 883] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_723 : ∃ p : ℕ, Nat.Prime p ∧ (723 + 1) ^ 2 < p ∧ p < (723 + 1) * (723 + 2) :=
  ⟨524189, (lucas_prime 524189 3 [2, 2, 7, 97, 193] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_724 : ∃ p : ℕ, Nat.Prime p ∧ (724 + 1) ^ 2 < p ∧ p < (724 + 1) * (724 + 2) :=
  ⟨525641, (lucas_prime 525641 11 [2, 2, 2, 5, 17, 773] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_725 : ∃ p : ℕ, Nat.Prime p ∧ (725 + 1) ^ 2 < p ∧ p < (725 + 1) * (725 + 2) :=
  ⟨527081, (lucas_prime 527081 3 [2, 2, 2, 5, 13177] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_726 : ∃ p : ℕ, Nat.Prime p ∧ (726 + 1) ^ 2 < p ∧ p < (726 + 1) * (726 + 2) :=
  ⟨528559, (lucas_prime 528559 3 [2, 3, 88093] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_727 : ∃ p : ℕ, Nat.Prime p ∧ (727 + 1) ^ 2 < p ∧ p < (727 + 1) * (727 + 2) :=
  ⟨529987, (lucas_prime 529987 2 [2, 3, 19, 4649] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_728 : ∃ p : ℕ, Nat.Prime p ∧ (728 + 1) ^ 2 < p ∧ p < (728 + 1) * (728 + 2) :=
  ⟨531457, (lucas_prime 531457 5 [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 173] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_729 : ∃ p : ℕ, Nat.Prime p ∧ (729 + 1) ^ 2 < p ∧ p < (729 + 1) * (729 + 2) :=
  ⟨532907, (lucas_prime 532907 2 [2, 11, 24223] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_730 : ∃ p : ℕ, Nat.Prime p ∧ (730 + 1) ^ 2 < p ∧ p < (730 + 1) * (730 + 2) :=
  ⟨534367, (lucas_prime 534367 3 [2, 3, 3, 7, 4241] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_731 : ∃ p : ℕ, Nat.Prime p ∧ (731 + 1) ^ 2 < p ∧ p < (731 + 1) * (731 + 2) :=
  ⟨535849, (lucas_prime 535849 7 [2, 2, 2, 3, 83, 269] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_732 : ∃ p : ℕ, Nat.Prime p ∧ (732 + 1) ^ 2 < p ∧ p < (732 + 1) * (732 + 2) :=
  ⟨537307, (lucas_prime 537307 2 [2, 3, 7, 11, 1163] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_733 : ∃ p : ℕ, Nat.Prime p ∧ (733 + 1) ^ 2 < p ∧ p < (733 + 1) * (733 + 2) :=
  ⟨538763, (lucas_prime 538763 2 [2, 7, 29, 1327] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_734 : ∃ p : ℕ, Nat.Prime p ∧ (734 + 1) ^ 2 < p ∧ p < (734 + 1) * (734 + 2) :=
  ⟨540233, (lucas_prime 540233 3 [2, 2, 2, 7, 11, 877] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_735 : ∃ p : ℕ, Nat.Prime p ∧ (735 + 1) ^ 2 < p ∧ p < (735 + 1) * (735 + 2) :=
  ⟨541699, (lucas_prime 541699 2 [2, 3, 137, 659] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_736 : ∃ p : ℕ, Nat.Prime p ∧ (736 + 1) ^ 2 < p ∧ p < (736 + 1) * (736 + 2) :=
  ⟨543187, (lucas_prime 543187 7 [2, 3, 3, 3, 3, 7, 479] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_737 : ∃ p : ℕ, Nat.Prime p ∧ (737 + 1) ^ 2 < p ∧ p < (737 + 1) * (737 + 2) :=
  ⟨544651, (lucas_prime 544651 2 [2, 3, 5, 5, 3631] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_738 : ∃ p : ℕ, Nat.Prime p ∧ (738 + 1) ^ 2 < p ∧ p < (738 + 1) * (738 + 2) :=
  ⟨546137, (lucas_prime 546137 3 [2, 2, 2, 19, 3593] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_739 : ∃ p : ℕ, Nat.Prime p ∧ (739 + 1) ^ 2 < p ∧ p < (739 + 1) * (739 + 2) :=
  ⟨547601, (lucas_prime 547601 3 [2, 2, 2, 2, 5, 5, 37, 37] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_740 : ∃ p : ℕ, Nat.Prime p ∧ (740 + 1) ^ 2 < p ∧ p < (740 + 1) * (740 + 2) :=
  ⟨549089, (lucas_prime 549089 3 [2, 2, 2, 2, 2, 17159] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_741 : ∃ p : ℕ, Nat.Prime p ∧ (741 + 1) ^ 2 < p ∧ p < (741 + 1) * (741 + 2) :=
  ⟨550577, (lucas_prime 550577 3 [2, 2, 2, 2, 13, 2647] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_742 : ∃ p : ℕ, Nat.Prime p ∧ (742 + 1) ^ 2 < p ∧ p < (742 + 1) * (742 + 2) :=
  ⟨552053, (lucas_prime 552053 2 [2, 2, 79, 1747] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_743 : ∃ p : ℕ, Nat.Prime p ∧ (743 + 1) ^ 2 < p ∧ p < (743 + 1) * (743 + 2) :=
  ⟨553543, (lucas_prime 553543 5 [2, 3, 11, 8387] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_744 : ∃ p : ℕ, Nat.Prime p ∧ (744 + 1) ^ 2 < p ∧ p < (744 + 1) * (744 + 2) :=
  ⟨555029, (lucas_prime 555029 2 [2, 2, 19, 67, 109] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_745 : ∃ p : ℕ, Nat.Prime p ∧ (745 + 1) ^ 2 < p ∧ p < (745 + 1) * (745 + 2) :=
  ⟨556519, (lucas_prime 556519 6 [2, 3, 92753] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_746 : ∃ p : ℕ, Nat.Prime p ∧ (746 + 1) ^ 2 < p ∧ p < (746 + 1) * (746 + 2) :=
  ⟨558017, (lucas_prime 558017 3 [2, 2, 2, 2, 2, 2, 8719] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_747 : ∃ p : ℕ, Nat.Prime p ∧ (747 + 1) ^ 2 < p ∧ p < (747 + 1) * (747 + 2) :=
  ⟨559511, (lucas_prime 559511 7 [2, 5, 7, 7993] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_748 : ∃ p : ℕ, Nat.Prime p ∧ (748 + 1) ^ 2 < p ∧ p < (748 + 1) * (748 + 2) :=
  ⟨561019, (lucas_prime 561019 3 [2, 3, 93503] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_749 : ∃ p : ℕ, Nat.Prime p ∧ (749 + 1) ^ 2 < p ∧ p < (749 + 1) * (749 + 2) :=
  ⟨562501, (lucas_prime 562501 14 [2, 2, 3, 3, 5, 5, 5, 5, 5, 5] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_750 : ∃ p : ℕ, Nat.Prime p ∧ (750 + 1) ^ 2 < p ∧ p < (750 + 1) * (750 + 2) :=
  ⟨564013, (lucas_prime 564013 2 [2, 2, 3, 3, 15667] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩

private theorem block_601_625 (k : ℕ) (hlo : 601 ≤ k) (hhi : k ≤ 625) (h0 : (∃ m : ℕ, 150 ≤ m ∧ k * (k + 1) < 2 * m ^ 2 ∧ 2 * m ^ 2 < (k + 1) ^ 2)) :
    ∃ p : ℕ, Nat.Prime p ∧ (k + 1) ^ 2 < p ∧ p < (k + 1) * (k + 2) := by
  interval_cases k
  · exact exists_601
  · exact exists_602
  · exact exists_603
  · exact exists_604
  · exact exists_605
  · exact exists_606
  · exact exists_607
  · exact exists_608
  · exact exists_609
  · exact exists_610
  · exact exists_611
  · exact exists_612
  · exact exists_613
  · exact exists_614
  · exact exists_615
  · exact exists_616
  · exact exists_617
  · exact exists_618
  · exact exists_619
  · exact exists_620
  · exact exists_621
  · exact exists_622
  · exact exists_623
  · exact exists_624
  · exact exists_625
private theorem block_626_650 (k : ℕ) (hlo : 626 ≤ k) (hhi : k ≤ 650) (h0 : (∃ m : ℕ, 150 ≤ m ∧ k * (k + 1) < 2 * m ^ 2 ∧ 2 * m ^ 2 < (k + 1) ^ 2)) :
    ∃ p : ℕ, Nat.Prime p ∧ (k + 1) ^ 2 < p ∧ p < (k + 1) * (k + 2) := by
  interval_cases k
  · exact exists_626
  · exact exists_627
  · exact exists_628
  · exact exists_629
  · exact exists_630
  · exact exists_631
  · exact exists_632
  · exact exists_633
  · exact exists_634
  · exact exists_635
  · exact exists_636
  · exact exists_637
  · exact exists_638
  · exact exists_639
  · exact exists_640
  · exact exists_641
  · exact exists_642
  · exact exists_643
  · exact exists_644
  · exact exists_645
  · exact exists_646
  · exact exists_647
  · exact exists_648
  · exact exists_649
  · exact exists_650
private theorem block_651_675 (k : ℕ) (hlo : 651 ≤ k) (hhi : k ≤ 675) (h0 : (∃ m : ℕ, 150 ≤ m ∧ k * (k + 1) < 2 * m ^ 2 ∧ 2 * m ^ 2 < (k + 1) ^ 2)) :
    ∃ p : ℕ, Nat.Prime p ∧ (k + 1) ^ 2 < p ∧ p < (k + 1) * (k + 2) := by
  interval_cases k
  · exact exists_651
  · exact exists_652
  · exact exists_653
  · exact exists_654
  · exact exists_655
  · exact exists_656
  · exact exists_657
  · exact exists_658
  · exact exists_659
  · exact exists_660
  · exact exists_661
  · exact exists_662
  · exact exists_663
  · exact exists_664
  · exact exists_665
  · exact exists_666
  · exact exists_667
  · exact exists_668
  · exact exists_669
  · exact exists_670
  · exact exists_671
  · exact exists_672
  · exact exists_673
  · exact exists_674
  · exact exists_675
private theorem block_676_700 (k : ℕ) (hlo : 676 ≤ k) (hhi : k ≤ 700) (h0 : (∃ m : ℕ, 150 ≤ m ∧ k * (k + 1) < 2 * m ^ 2 ∧ 2 * m ^ 2 < (k + 1) ^ 2)) :
    ∃ p : ℕ, Nat.Prime p ∧ (k + 1) ^ 2 < p ∧ p < (k + 1) * (k + 2) := by
  interval_cases k
  · exact exists_676
  · exact exists_677
  · exact exists_678
  · exact exists_679
  · exact exists_680
  · exact exists_681
  · exact exists_682
  · exact exists_683
  · exact exists_684
  · exact exists_685
  · exact exists_686
  · exact exists_687
  · exact exists_688
  · exact exists_689
  · exact exists_690
  · exact exists_691
  · exact exists_692
  · exact exists_693
  · exact exists_694
  · exact exists_695
  · exact exists_696
  · exact exists_697
  · exact exists_698
  · exact exists_699
  · exact exists_700
private theorem block_701_725 (k : ℕ) (hlo : 701 ≤ k) (hhi : k ≤ 725) (h0 : (∃ m : ℕ, 150 ≤ m ∧ k * (k + 1) < 2 * m ^ 2 ∧ 2 * m ^ 2 < (k + 1) ^ 2)) :
    ∃ p : ℕ, Nat.Prime p ∧ (k + 1) ^ 2 < p ∧ p < (k + 1) * (k + 2) := by
  interval_cases k
  · exact exists_701
  · exact exists_702
  · exact exists_703
  · exact exists_704
  · exact exists_705
  · exact exists_706
  · exact exists_707
  · exact exists_708
  · exact exists_709
  · exact exists_710
  · exact exists_711
  · exact exists_712
  · exact exists_713
  · exact exists_714
  · exact exists_715
  · exact exists_716
  · exact exists_717
  · exact exists_718
  · exact exists_719
  · exact exists_720
  · exact exists_721
  · exact exists_722
  · exact exists_723
  · exact exists_724
  · exact exists_725
private theorem block_726_750 (k : ℕ) (hlo : 726 ≤ k) (hhi : k ≤ 750) (h0 : (∃ m : ℕ, 150 ≤ m ∧ k * (k + 1) < 2 * m ^ 2 ∧ 2 * m ^ 2 < (k + 1) ^ 2)) :
    ∃ p : ℕ, Nat.Prime p ∧ (k + 1) ^ 2 < p ∧ p < (k + 1) * (k + 2) := by
  interval_cases k
  · exact exists_726
  · exact exists_727
  · exact exists_728
  · exact exists_729
  · exact exists_730
  · exact exists_731
  · exact exists_732
  · exact exists_733
  · exact exists_734
  · exact exists_735
  · exact exists_736
  · exact exists_737
  · exact exists_738
  · exact exists_739
  · exact exists_740
  · exact exists_741
  · exact exists_742
  · exact exists_743
  · exact exists_744
  · exact exists_745
  · exact exists_746
  · exact exists_747
  · exact exists_748
  · exact exists_749
  · exact exists_750

private theorem of_range (k : ℕ) (hlo : 601 ≤ k) (hN : k ≤ 750) (h0 : (∃ m : ℕ, 150 ≤ m ∧ k * (k + 1) < 2 * m ^ 2 ∧ 2 * m ^ 2 < (k + 1) ^ 2)) :
    ∃ p : ℕ, Nat.Prime p ∧ (k + 1) ^ 2 < p ∧ p < (k + 1) * (k + 2) := by
  rcases Nat.lt_or_ge k 626 with h626 | h626
  · exact block_601_625 k hlo (Nat.lt_succ_iff.mp h626) h0
  rcases Nat.lt_or_ge k 651 with h651 | h651
  · exact block_626_650 k h626 (Nat.lt_succ_iff.mp h651) h0
  rcases Nat.lt_or_ge k 676 with h676 | h676
  · exact block_651_675 k h651 (Nat.lt_succ_iff.mp h676) h0
  rcases Nat.lt_or_ge k 701 with h701 | h701
  · exact block_676_700 k h676 (Nat.lt_succ_iff.mp h701) h0
  rcases Nat.lt_or_ge k 726 with h726 | h726
  · exact block_701_725 k h701 (Nat.lt_succ_iff.mp h726) h0
  exact block_726_750 k h726 hN h0

def H1 : Prop := ∀ k : ℕ, 600 < k → k ≤ 750 → (∃ m : ℕ, 150 ≤ m ∧ k * (k + 1) < 2 * m ^ 2 ∧ 2 * m ^ 2 < (k + 1) ^ 2) → ∃ p : ℕ, Nat.Prime p ∧ (k + 1) ^ 2 < p ∧ p < (k + 1) * (k + 2)

def H2 : Prop := ∀ k : ℕ, 750 < k → (∃ m : ℕ, 150 ≤ m ∧ k * (k + 1) < 2 * m ^ 2 ∧ 2 * m ^ 2 < (k + 1) ^ 2) → ∃ p : ℕ, Nat.Prime p ∧ (k + 1) ^ 2 < p ∧ p < (k + 1) * (k + 2)

theorem H1_holds : H1 := by
  intro k hlo hhi h0
  have hl : 601 ≤ k := by omega
  exact of_range k hl hhi h0

theorem main : H1 → H2 → OMA.R_oeis_a285786_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 k hlo a0
  by_cases hle : k ≤ 750
  · exact h1 k hlo hle a0
  · exact h2 k (by omega) a0

end OMA.R_oeis_a285786_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

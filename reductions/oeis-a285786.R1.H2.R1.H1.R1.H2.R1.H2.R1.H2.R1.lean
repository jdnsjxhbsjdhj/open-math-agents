import OMAReductions.R_oeis_a285786_R1_H2_R1_H1_R1_H2_R1_H2_R1
import Mathlib

/-! Threshold split for H2 of oeis-a285786.R1.H2.R1.H1.R1.H2.R1.H2.R1 at k = 750 (cases in [601, 750]). -/

namespace OMA.R_oeis_a285786_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1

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

private theorem exists_601 : ∃ p : ℕ, Nat.Prime p ∧ 601 * (601 + 1) < p ∧ p < (601 + 1) ^ 2 :=
  ⟨361807, (lucas_prime 361807 5 [2, 3, 47, 1283] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_602 : ∃ p : ℕ, Nat.Prime p ∧ 602 * (602 + 1) < p ∧ p < (602 + 1) ^ 2 :=
  ⟨363017, (lucas_prime 363017 3 [2, 2, 2, 45377] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_603 : ∃ p : ℕ, Nat.Prime p ∧ 603 * (603 + 1) < p ∧ p < (603 + 1) ^ 2 :=
  ⟨364213, (lucas_prime 364213 2 [2, 2, 3, 3, 67, 151] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_604 : ∃ p : ℕ, Nat.Prime p ∧ 604 * (604 + 1) < p ∧ p < (604 + 1) ^ 2 :=
  ⟨365423, (lucas_prime 365423 5 [2, 182711] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_605 : ∃ p : ℕ, Nat.Prime p ∧ 605 * (605 + 1) < p ∧ p < (605 + 1) ^ 2 :=
  ⟨366631, (lucas_prime 366631 6 [2, 3, 5, 11, 11, 101] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_606 : ∃ p : ℕ, Nat.Prime p ∧ 606 * (606 + 1) < p ∧ p < (606 + 1) ^ 2 :=
  ⟨367849, (lucas_prime 367849 7 [2, 2, 2, 3, 3, 3, 13, 131] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_607 : ∃ p : ℕ, Nat.Prime p ∧ 607 * (607 + 1) < p ∧ p < (607 + 1) ^ 2 :=
  ⟨369067, (lucas_prime 369067 2 [2, 3, 61511] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_608 : ∃ p : ℕ, Nat.Prime p ∧ 608 * (608 + 1) < p ∧ p < (608 + 1) ^ 2 :=
  ⟨370373, (lucas_prime 370373 2 [2, 2, 92593] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_609 : ∃ p : ℕ, Nat.Prime p ∧ 609 * (609 + 1) < p ∧ p < (609 + 1) ^ 2 :=
  ⟨371491, (lucas_prime 371491 2 [2, 3, 5, 7, 29, 61] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_610 : ∃ p : ℕ, Nat.Prime p ∧ 610 * (610 + 1) < p ∧ p < (610 + 1) ^ 2 :=
  ⟨372719, (lucas_prime 372719 7 [2, 157, 1187] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_611 : ∃ p : ℕ, Nat.Prime p ∧ 611 * (611 + 1) < p ∧ p < (611 + 1) ^ 2 :=
  ⟨373937, (lucas_prime 373937 3 [2, 2, 2, 2, 23371] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_612 : ∃ p : ℕ, Nat.Prime p ∧ 612 * (612 + 1) < p ∧ p < (612 + 1) ^ 2 :=
  ⟨375157, (lucas_prime 375157 5 [2, 2, 3, 3, 17, 613] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_613 : ∃ p : ℕ, Nat.Prime p ∧ 613 * (613 + 1) < p ∧ p < (613 + 1) ^ 2 :=
  ⟨376393, (lucas_prime 376393 5 [2, 2, 2, 3, 15683] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_614 : ∃ p : ℕ, Nat.Prime p ∧ 614 * (614 + 1) < p ∧ p < (614 + 1) ^ 2 :=
  ⟨377617, (lucas_prime 377617 5 [2, 2, 2, 2, 3, 7867] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_615 : ∃ p : ℕ, Nat.Prime p ∧ 615 * (615 + 1) < p ∧ p < (615 + 1) ^ 2 :=
  ⟨378869, (lucas_prime 378869 2 [2, 2, 7, 7, 1933] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_616 : ∃ p : ℕ, Nat.Prime p ∧ 616 * (616 + 1) < p ∧ p < (616 + 1) ^ 2 :=
  ⟨380117, (lucas_prime 380117 2 [2, 2, 11, 53, 163] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_617 : ∃ p : ℕ, Nat.Prime p ∧ 617 * (617 + 1) < p ∧ p < (617 + 1) ^ 2 :=
  ⟨381319, (lucas_prime 381319 3 [2, 3, 7, 7, 1297] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_618 : ∃ p : ℕ, Nat.Prime p ∧ 618 * (618 + 1) < p ∧ p < (618 + 1) ^ 2 :=
  ⟨382549, (lucas_prime 382549 2 [2, 2, 3, 71, 449] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_619 : ∃ p : ℕ, Nat.Prime p ∧ 619 * (619 + 1) < p ∧ p < (619 + 1) ^ 2 :=
  ⟨383791, (lucas_prime 383791 3 [2, 3, 5, 11, 1163] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_620 : ∃ p : ℕ, Nat.Prime p ∧ 620 * (620 + 1) < p ∧ p < (620 + 1) ^ 2 :=
  ⟨385027, (lucas_prime 385027 2 [2, 3, 64171] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_621 : ∃ p : ℕ, Nat.Prime p ∧ 621 * (621 + 1) < p ∧ p < (621 + 1) ^ 2 :=
  ⟨386263, (lucas_prime 386263 5 [2, 3, 3, 3, 23, 311] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_622 : ∃ p : ℕ, Nat.Prime p ∧ 622 * (622 + 1) < p ∧ p < (622 + 1) ^ 2 :=
  ⟨387509, (lucas_prime 387509 2 [2, 2, 11, 8807] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_623 : ∃ p : ℕ, Nat.Prime p ∧ 623 * (623 + 1) < p ∧ p < (623 + 1) ^ 2 :=
  ⟨388757, (lucas_prime 388757 2 [2, 2, 17, 5717] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_624 : ∃ p : ℕ, Nat.Prime p ∧ 624 * (624 + 1) < p ∧ p < (624 + 1) ^ 2 :=
  ⟨390001, (lucas_prime 390001 7 [2, 2, 2, 2, 3, 5, 5, 5, 5, 13] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_625 : ∃ p : ℕ, Nat.Prime p ∧ 625 * (625 + 1) < p ∧ p < (625 + 1) ^ 2 :=
  ⟨391273, (lucas_prime 391273 10 [2, 2, 2, 3, 7, 17, 137] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_626 : ∃ p : ℕ, Nat.Prime p ∧ 626 * (626 + 1) < p ∧ p < (626 + 1) ^ 2 :=
  ⟨392503, (lucas_prime 392503 3 [2, 3, 11, 19, 313] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_627 : ∃ p : ℕ, Nat.Prime p ∧ 627 * (627 + 1) < p ∧ p < (627 + 1) ^ 2 :=
  ⟨393761, (lucas_prime 393761 3 [2, 2, 2, 2, 2, 5, 23, 107] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_628 : ∃ p : ℕ, Nat.Prime p ∧ 628 * (628 + 1) < p ∧ p < (628 + 1) ^ 2 :=
  ⟨395023, (lucas_prime 395023 3 [2, 3, 65837] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_629 : ∃ p : ℕ, Nat.Prime p ∧ 629 * (629 + 1) < p ∧ p < (629 + 1) ^ 2 :=
  ⟨396293, (lucas_prime 396293 2 [2, 2, 13, 7621] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_630 : ∃ p : ℕ, Nat.Prime p ∧ 630 * (630 + 1) < p ∧ p < (630 + 1) ^ 2 :=
  ⟨397541, (lucas_prime 397541 2 [2, 2, 5, 11, 13, 139] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_631 : ∃ p : ℕ, Nat.Prime p ∧ 631 * (631 + 1) < p ∧ p < (631 + 1) ^ 2 :=
  ⟨398813, (lucas_prime 398813 2 [2, 2, 179, 557] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_632 : ∃ p : ℕ, Nat.Prime p ∧ 632 * (632 + 1) < p ∧ p < (632 + 1) ^ 2 :=
  ⟨400067, (lucas_prime 400067 2 [2, 200033] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_633 : ∃ p : ℕ, Nat.Prime p ∧ 633 * (633 + 1) < p ∧ p < (633 + 1) ^ 2 :=
  ⟨401329, (lucas_prime 401329 13 [2, 2, 2, 2, 3, 3, 3, 929] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_634 : ∃ p : ℕ, Nat.Prime p ∧ 634 * (634 + 1) < p ∧ p < (634 + 1) ^ 2 :=
  ⟨402593, (lucas_prime 402593 3 [2, 2, 2, 2, 2, 23, 547] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_635 : ∃ p : ℕ, Nat.Prime p ∧ 635 * (635 + 1) < p ∧ p < (635 + 1) ^ 2 :=
  ⟨403861, (lucas_prime 403861 6 [2, 2, 3, 5, 53, 127] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_636 : ∃ p : ℕ, Nat.Prime p ∧ 636 * (636 + 1) < p ∧ p < (636 + 1) ^ 2 :=
  ⟨405143, (lucas_prime 405143 5 [2, 167, 1213] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_637 : ∃ p : ℕ, Nat.Prime p ∧ 637 * (637 + 1) < p ∧ p < (637 + 1) ^ 2 :=
  ⟨406423, (lucas_prime 406423 3 [2, 3, 3, 67, 337] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_638 : ∃ p : ℕ, Nat.Prime p ∧ 638 * (638 + 1) < p ∧ p < (638 + 1) ^ 2 :=
  ⟨407699, (lucas_prime 407699 2 [2, 23, 8863] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_639 : ∃ p : ℕ, Nat.Prime p ∧ 639 * (639 + 1) < p ∧ p < (639 + 1) ^ 2 :=
  ⟨408971, (lucas_prime 408971 2 [2, 5, 40897] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_640 : ∃ p : ℕ, Nat.Prime p ∧ 640 * (640 + 1) < p ∧ p < (640 + 1) ^ 2 :=
  ⟨410243, (lucas_prime 410243 2 [2, 7, 29303] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_641 : ∃ p : ℕ, Nat.Prime p ∧ 641 * (641 + 1) < p ∧ p < (641 + 1) ^ 2 :=
  ⟨411527, (lucas_prime 411527 5 [2, 205763] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_642 : ∃ p : ℕ, Nat.Prime p ∧ 642 * (642 + 1) < p ∧ p < (642 + 1) ^ 2 :=
  ⟨412807, (lucas_prime 412807 3 [2, 3, 107, 643] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_643 : ∃ p : ℕ, Nat.Prime p ∧ 643 * (643 + 1) < p ∧ p < (643 + 1) ^ 2 :=
  ⟨414097, (lucas_prime 414097 7 [2, 2, 2, 2, 3, 8627] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_644 : ∃ p : ℕ, Nat.Prime p ∧ 644 * (644 + 1) < p ∧ p < (644 + 1) ^ 2 :=
  ⟨415381, (lucas_prime 415381 10 [2, 2, 3, 5, 7, 23, 43] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_645 : ∃ p : ℕ, Nat.Prime p ∧ 645 * (645 + 1) < p ∧ p < (645 + 1) ^ 2 :=
  ⟨416677, (lucas_prime 416677 2 [2, 2, 3, 13, 2671] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_646 : ∃ p : ℕ, Nat.Prime p ∧ 646 * (646 + 1) < p ∧ p < (646 + 1) ^ 2 :=
  ⟨417983, (lucas_prime 417983 5 [2, 208991] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_647 : ∃ p : ℕ, Nat.Prime p ∧ 647 * (647 + 1) < p ∧ p < (647 + 1) ^ 2 :=
  ⟨419261, (lucas_prime 419261 2 [2, 2, 5, 20963] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_648 : ∃ p : ℕ, Nat.Prime p ∧ 648 * (648 + 1) < p ∧ p < (648 + 1) ^ 2 :=
  ⟨420557, (lucas_prime 420557 2 [2, 2, 47, 2237] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_649 : ∃ p : ℕ, Nat.Prime p ∧ 649 * (649 + 1) < p ∧ p < (649 + 1) ^ 2 :=
  ⟨421891, (lucas_prime 421891 7 [2, 3, 5, 7, 7, 7, 41] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_650 : ∃ p : ℕ, Nat.Prime p ∧ 650 * (650 + 1) < p ∧ p < (650 + 1) ^ 2 :=
  ⟨423173, (lucas_prime 423173 2 [2, 2, 67, 1579] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_651 : ∃ p : ℕ, Nat.Prime p ∧ 651 * (651 + 1) < p ∧ p < (651 + 1) ^ 2 :=
  ⟨424471, (lucas_prime 424471 13 [2, 3, 5, 14149] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_652 : ∃ p : ℕ, Nat.Prime p ∧ 652 * (652 + 1) < p ∧ p < (652 + 1) ^ 2 :=
  ⟨425779, (lucas_prime 425779 3 [2, 3, 29, 2447] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_653 : ∃ p : ℕ, Nat.Prime p ∧ 653 * (653 + 1) < p ∧ p < (653 + 1) ^ 2 :=
  ⟨427067, (lucas_prime 427067 2 [2, 213533] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_654 : ∃ p : ℕ, Nat.Prime p ∧ 654 * (654 + 1) < p ∧ p < (654 + 1) ^ 2 :=
  ⟨428401, (lucas_prime 428401 19 [2, 2, 2, 2, 3, 3, 5, 5, 7, 17] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_655 : ∃ p : ℕ, Nat.Prime p ∧ 655 * (655 + 1) < p ∧ p < (655 + 1) ^ 2 :=
  ⟨429683, (lucas_prime 429683 5 [2, 11, 19531] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_656 : ∃ p : ℕ, Nat.Prime p ∧ 656 * (656 + 1) < p ∧ p < (656 + 1) ^ 2 :=
  ⟨430999, (lucas_prime 430999 3 [2, 3, 29, 2477] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_657 : ∃ p : ℕ, Nat.Prime p ∧ 657 * (657 + 1) < p ∧ p < (657 + 1) ^ 2 :=
  ⟨432317, (lucas_prime 432317 2 [2, 2, 108079] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_658 : ∃ p : ℕ, Nat.Prime p ∧ 658 * (658 + 1) < p ∧ p < (658 + 1) ^ 2 :=
  ⟨433627, (lucas_prime 433627 2 [2, 3, 72271] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_659 : ∃ p : ℕ, Nat.Prime p ∧ 659 * (659 + 1) < p ∧ p < (659 + 1) ^ 2 :=
  ⟨434947, (lucas_prime 434947 2 [2, 3, 71, 1021] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_660 : ∃ p : ℕ, Nat.Prime p ∧ 660 * (660 + 1) < p ∧ p < (660 + 1) ^ 2 :=
  ⟨436273, (lucas_prime 436273 5 [2, 2, 2, 2, 3, 61, 149] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_661 : ∃ p : ℕ, Nat.Prime p ∧ 661 * (661 + 1) < p ∧ p < (661 + 1) ^ 2 :=
  ⟨437587, (lucas_prime 437587 2 [2, 3, 72931] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_662 : ∃ p : ℕ, Nat.Prime p ∧ 662 * (662 + 1) < p ∧ p < (662 + 1) ^ 2 :=
  ⟨438913, (lucas_prime 438913 7 [2, 2, 2, 2, 2, 2, 2, 3, 3, 3, 127] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_663 : ∃ p : ℕ, Nat.Prime p ∧ 663 * (663 + 1) < p ∧ p < (663 + 1) ^ 2 :=
  ⟨440239, (lucas_prime 440239 3 [2, 3, 239, 307] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_664 : ∃ p : ℕ, Nat.Prime p ∧ 664 * (664 + 1) < p ∧ p < (664 + 1) ^ 2 :=
  ⟨441563, (lucas_prime 441563 2 [2, 11, 20071] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_665 : ∃ p : ℕ, Nat.Prime p ∧ 665 * (665 + 1) < p ∧ p < (665 + 1) ^ 2 :=
  ⟨442903, (lucas_prime 442903 3 [2, 3, 97, 761] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_666 : ∃ p : ℕ, Nat.Prime p ∧ 666 * (666 + 1) < p ∧ p < (666 + 1) ^ 2 :=
  ⟨444253, (lucas_prime 444253 2 [2, 2, 3, 37021] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_667 : ∃ p : ℕ, Nat.Prime p ∧ 667 * (667 + 1) < p ∧ p < (667 + 1) ^ 2 :=
  ⟨445567, (lucas_prime 445567 5 [2, 3, 11, 43, 157] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_668 : ∃ p : ℕ, Nat.Prime p ∧ 668 * (668 + 1) < p ∧ p < (668 + 1) ^ 2 :=
  ⟨446893, (lucas_prime 446893 2 [2, 2, 3, 167, 223] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_669 : ∃ p : ℕ, Nat.Prime p ∧ 669 * (669 + 1) < p ∧ p < (669 + 1) ^ 2 :=
  ⟨448241, (lucas_prime 448241 3 [2, 2, 2, 2, 5, 13, 431] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_670 : ∃ p : ℕ, Nat.Prime p ∧ 670 * (670 + 1) < p ∧ p < (670 + 1) ^ 2 :=
  ⟨449591, (lucas_prime 449591 7 [2, 5, 44959] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_671 : ∃ p : ℕ, Nat.Prime p ∧ 671 * (671 + 1) < p ∧ p < (671 + 1) ^ 2 :=
  ⟨450913, (lucas_prime 450913 13 [2, 2, 2, 2, 2, 3, 7, 11, 61] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_672 : ∃ p : ℕ, Nat.Prime p ∧ 672 * (672 + 1) < p ∧ p < (672 + 1) ^ 2 :=
  ⟨452269, (lucas_prime 452269 2 [2, 2, 3, 3, 17, 739] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_673 : ∃ p : ℕ, Nat.Prime p ∧ 673 * (673 + 1) < p ∧ p < (673 + 1) ^ 2 :=
  ⟨453617, (lucas_prime 453617 3 [2, 2, 2, 2, 28351] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_674 : ∃ p : ℕ, Nat.Prime p ∧ 674 * (674 + 1) < p ∧ p < (674 + 1) ^ 2 :=
  ⟨454967, (lucas_prime 454967 5 [2, 109, 2087] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_675 : ∃ p : ℕ, Nat.Prime p ∧ 675 * (675 + 1) < p ∧ p < (675 + 1) ^ 2 :=
  ⟨456329, (lucas_prime 456329 3 [2, 2, 2, 57041] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_676 : ∃ p : ℕ, Nat.Prime p ∧ 676 * (676 + 1) < p ∧ p < (676 + 1) ^ 2 :=
  ⟨457661, (lucas_prime 457661 10 [2, 2, 5, 7, 7, 467] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_677 : ∃ p : ℕ, Nat.Prime p ∧ 677 * (677 + 1) < p ∧ p < (677 + 1) ^ 2 :=
  ⟨459007, (lucas_prime 459007 3 [2, 3, 113, 677] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_678 : ∃ p : ℕ, Nat.Prime p ∧ 678 * (678 + 1) < p ∧ p < (678 + 1) ^ 2 :=
  ⟨460373, (lucas_prime 460373 2 [2, 2, 11, 10463] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_679 : ∃ p : ℕ, Nat.Prime p ∧ 679 * (679 + 1) < p ∧ p < (679 + 1) ^ 2 :=
  ⟨461801, (lucas_prime 461801 3 [2, 2, 2, 5, 5, 2309] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_680 : ∃ p : ℕ, Nat.Prime p ∧ 680 * (680 + 1) < p ∧ p < (680 + 1) ^ 2 :=
  ⟨463093, (lucas_prime 463093 2 [2, 2, 3, 7, 37, 149] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_681 : ∃ p : ℕ, Nat.Prime p ∧ 681 * (681 + 1) < p ∧ p < (681 + 1) ^ 2 :=
  ⟨464447, (lucas_prime 464447 5 [2, 181, 1283] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_682 : ∃ p : ℕ, Nat.Prime p ∧ 682 * (682 + 1) < p ∧ p < (682 + 1) ^ 2 :=
  ⟨465809, (lucas_prime 465809 6 [2, 2, 2, 2, 7, 4159] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_683 : ∃ p : ℕ, Nat.Prime p ∧ 683 * (683 + 1) < p ∧ p < (683 + 1) ^ 2 :=
  ⟨467183, (lucas_prime 467183 5 [2, 233591] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_684 : ∃ p : ℕ, Nat.Prime p ∧ 684 * (684 + 1) < p ∧ p < (684 + 1) ^ 2 :=
  ⟨468551, (lucas_prime 468551 13 [2, 5, 5, 9371] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_685 : ∃ p : ℕ, Nat.Prime p ∧ 685 * (685 + 1) < p ∧ p < (685 + 1) ^ 2 :=
  ⟨469919, (lucas_prime 469919 7 [2, 234959] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_686 : ∃ p : ℕ, Nat.Prime p ∧ 686 * (686 + 1) < p ∧ p < (686 + 1) ^ 2 :=
  ⟨471283, (lucas_prime 471283 2 [2, 3, 7, 7, 7, 229] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_687 : ∃ p : ℕ, Nat.Prime p ∧ 687 * (687 + 1) < p ∧ p < (687 + 1) ^ 2 :=
  ⟨472669, (lucas_prime 472669 6 [2, 2, 3, 7, 17, 331] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_688 : ∃ p : ℕ, Nat.Prime p ∧ 688 * (688 + 1) < p ∧ p < (688 + 1) ^ 2 :=
  ⟨474037, (lucas_prime 474037 5 [2, 2, 3, 39503] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_689 : ∃ p : ℕ, Nat.Prime p ∧ 689 * (689 + 1) < p ∧ p < (689 + 1) ^ 2 :=
  ⟨475417, (lucas_prime 475417 5 [2, 2, 2, 3, 3, 3, 31, 71] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_690 : ∃ p : ℕ, Nat.Prime p ∧ 690 * (690 + 1) < p ∧ p < (690 + 1) ^ 2 :=
  ⟨476803, (lucas_prime 476803 3 [2, 3, 3, 26489] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_691 : ∃ p : ℕ, Nat.Prime p ∧ 691 * (691 + 1) < p ∧ p < (691 + 1) ^ 2 :=
  ⟨478189, (lucas_prime 478189 2 [2, 2, 3, 3, 37, 359] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_692 : ∃ p : ℕ, Nat.Prime p ∧ 692 * (692 + 1) < p ∧ p < (692 + 1) ^ 2 :=
  ⟨479561, (lucas_prime 479561 6 [2, 2, 2, 5, 19, 631] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_693 : ∃ p : ℕ, Nat.Prime p ∧ 693 * (693 + 1) < p ∧ p < (693 + 1) ^ 2 :=
  ⟨480959, (lucas_prime 480959 13 [2, 240479] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_694 : ∃ p : ℕ, Nat.Prime p ∧ 694 * (694 + 1) < p ∧ p < (694 + 1) ^ 2 :=
  ⟨482347, (lucas_prime 482347 2 [2, 3, 3, 127, 211] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_695 : ∃ p : ℕ, Nat.Prime p ∧ 695 * (695 + 1) < p ∧ p < (695 + 1) ^ 2 :=
  ⟨483727, (lucas_prime 483727 3 [2, 3, 80621] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_696 : ∃ p : ℕ, Nat.Prime p ∧ 696 * (696 + 1) < p ∧ p < (696 + 1) ^ 2 :=
  ⟨485113, (lucas_prime 485113 5 [2, 2, 2, 3, 17, 29, 41] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_697 : ∃ p : ℕ, Nat.Prime p ∧ 697 * (697 + 1) < p ∧ p < (697 + 1) ^ 2 :=
  ⟨486509, (lucas_prime 486509 2 [2, 2, 11, 11057] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_698 : ∃ p : ℕ, Nat.Prime p ∧ 698 * (698 + 1) < p ∧ p < (698 + 1) ^ 2 :=
  ⟨487933, (lucas_prime 487933 11 [2, 2, 3, 73, 557] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_699 : ∃ p : ℕ, Nat.Prime p ∧ 699 * (699 + 1) < p ∧ p < (699 + 1) ^ 2 :=
  ⟨489329, (lucas_prime 489329 3 [2, 2, 2, 2, 7, 17, 257] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_700 : ∃ p : ℕ, Nat.Prime p ∧ 700 * (700 + 1) < p ∧ p < (700 + 1) ^ 2 :=
  ⟨490733, (lucas_prime 490733 2 [2, 2, 11, 19, 587] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_701 : ∃ p : ℕ, Nat.Prime p ∧ 701 * (701 + 1) < p ∧ p < (701 + 1) ^ 2 :=
  ⟨492103, (lucas_prime 492103 23 [2, 3, 3, 3, 13, 701] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_702 : ∃ p : ℕ, Nat.Prime p ∧ 702 * (702 + 1) < p ∧ p < (702 + 1) ^ 2 :=
  ⟨493523, (lucas_prime 493523 5 [2, 29, 67, 127] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_703 : ∃ p : ℕ, Nat.Prime p ∧ 703 * (703 + 1) < p ∧ p < (703 + 1) ^ 2 :=
  ⟨494917, (lucas_prime 494917 2 [2, 2, 3, 41243] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_704 : ∃ p : ℕ, Nat.Prime p ∧ 704 * (704 + 1) < p ∧ p < (704 + 1) ^ 2 :=
  ⟨496333, (lucas_prime 496333 2 [2, 2, 3, 3, 17, 811] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_705 : ∃ p : ℕ, Nat.Prime p ∧ 705 * (705 + 1) < p ∧ p < (705 + 1) ^ 2 :=
  ⟨497737, (lucas_prime 497737 5 [2, 2, 2, 3, 3, 31, 223] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_706 : ∃ p : ℕ, Nat.Prime p ∧ 706 * (706 + 1) < p ∧ p < (706 + 1) ^ 2 :=
  ⟨499151, (lucas_prime 499151 11 [2, 5, 5, 67, 149] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_707 : ∃ p : ℕ, Nat.Prime p ∧ 707 * (707 + 1) < p ∧ p < (707 + 1) ^ 2 :=
  ⟨500567, (lucas_prime 500567 5 [2, 11, 61, 373] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_708 : ∃ p : ℕ, Nat.Prime p ∧ 708 * (708 + 1) < p ∧ p < (708 + 1) ^ 2 :=
  ⟨501997, (lucas_prime 501997 2 [2, 2, 3, 11, 3803] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_709 : ∃ p : ℕ, Nat.Prime p ∧ 709 * (709 + 1) < p ∧ p < (709 + 1) ^ 2 :=
  ⟨503407, (lucas_prime 503407 3 [2, 3, 3, 27967] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_710 : ∃ p : ℕ, Nat.Prime p ∧ 710 * (710 + 1) < p ∧ p < (710 + 1) ^ 2 :=
  ⟨504817, (lucas_prime 504817 5 [2, 2, 2, 2, 3, 13, 809] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_711 : ∃ p : ℕ, Nat.Prime p ∧ 711 * (711 + 1) < p ∧ p < (711 + 1) ^ 2 :=
  ⟨506251, (lucas_prime 506251 3 [2, 3, 3, 3, 3, 5, 5, 5, 5, 5] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_712 : ∃ p : ℕ, Nat.Prime p ∧ 712 * (712 + 1) < p ∧ p < (712 + 1) ^ 2 :=
  ⟨507667, (lucas_prime 507667 2 [2, 3, 211, 401] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_713 : ∃ p : ℕ, Nat.Prime p ∧ 713 * (713 + 1) < p ∧ p < (713 + 1) ^ 2 :=
  ⟨509087, (lucas_prime 509087 5 [2, 19, 13397] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_714 : ∃ p : ℕ, Nat.Prime p ∧ 714 * (714 + 1) < p ∧ p < (714 + 1) ^ 2 :=
  ⟨510529, (lucas_prime 510529 11 [2, 2, 2, 2, 2, 2, 3, 2659] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_715 : ∃ p : ℕ, Nat.Prime p ∧ 715 * (715 + 1) < p ∧ p < (715 + 1) ^ 2 :=
  ⟨511961, (lucas_prime 511961 3 [2, 2, 2, 5, 12799] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_716 : ∃ p : ℕ, Nat.Prime p ∧ 716 * (716 + 1) < p ∧ p < (716 + 1) ^ 2 :=
  ⟨513397, (lucas_prime 513397 2 [2, 2, 3, 3, 13, 1097] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_717 : ∃ p : ℕ, Nat.Prime p ∧ 717 * (717 + 1) < p ∧ p < (717 + 1) ^ 2 :=
  ⟨514819, (lucas_prime 514819 2 [2, 3, 3, 37, 773] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_718 : ∃ p : ℕ, Nat.Prime p ∧ 718 * (718 + 1) < p ∧ p < (718 + 1) ^ 2 :=
  ⟨516247, (lucas_prime 516247 3 [2, 3, 139, 619] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_719 : ∃ p : ℕ, Nat.Prime p ∧ 719 * (719 + 1) < p ∧ p < (719 + 1) ^ 2 :=
  ⟨517711, (lucas_prime 517711 15 [2, 3, 5, 17257] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_720 : ∃ p : ℕ, Nat.Prime p ∧ 720 * (720 + 1) < p ∧ p < (720 + 1) ^ 2 :=
  ⟨519121, (lucas_prime 519121 23 [2, 2, 2, 2, 3, 3, 5, 7, 103] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_721 : ∃ p : ℕ, Nat.Prime p ∧ 721 * (721 + 1) < p ∧ p < (721 + 1) ^ 2 :=
  ⟨520567, (lucas_prime 520567 3 [2, 3, 53, 1637] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_722 : ∃ p : ℕ, Nat.Prime p ∧ 722 * (722 + 1) < p ∧ p < (722 + 1) ^ 2 :=
  ⟨522017, (lucas_prime 522017 3 [2, 2, 2, 2, 2, 11, 1483] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_723 : ∃ p : ℕ, Nat.Prime p ∧ 723 * (723 + 1) < p ∧ p < (723 + 1) ^ 2 :=
  ⟨523459, (lucas_prime 523459 2 [2, 3, 3, 13, 2237] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_724 : ∃ p : ℕ, Nat.Prime p ∧ 724 * (724 + 1) < p ∧ p < (724 + 1) ^ 2 :=
  ⟨524921, (lucas_prime 524921 7 [2, 2, 2, 5, 11, 1193] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_725 : ∃ p : ℕ, Nat.Prime p ∧ 725 * (725 + 1) < p ∧ p < (725 + 1) ^ 2 :=
  ⟨526367, (lucas_prime 526367 5 [2, 263183] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_726 : ∃ p : ℕ, Nat.Prime p ∧ 726 * (726 + 1) < p ∧ p < (726 + 1) ^ 2 :=
  ⟨527803, (lucas_prime 527803 3 [2, 3, 11, 11, 727] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_727 : ∃ p : ℕ, Nat.Prime p ∧ 727 * (727 + 1) < p ∧ p < (727 + 1) ^ 2 :=
  ⟨529259, (lucas_prime 529259 2 [2, 53, 4993] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_728 : ∃ p : ℕ, Nat.Prime p ∧ 728 * (728 + 1) < p ∧ p < (728 + 1) ^ 2 :=
  ⟨530713, (lucas_prime 530713 5 [2, 2, 2, 3, 3, 3, 3, 3, 3, 7, 13] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_729 : ∃ p : ℕ, Nat.Prime p ∧ 729 * (729 + 1) < p ∧ p < (729 + 1) ^ 2 :=
  ⟨532183, (lucas_prime 532183 3 [2, 3, 7, 12671] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_730 : ∃ p : ℕ, Nat.Prime p ∧ 730 * (730 + 1) < p ∧ p < (730 + 1) ^ 2 :=
  ⟨533633, (lucas_prime 533633 3 [2, 2, 2, 2, 2, 2, 2, 11, 379] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_731 : ∃ p : ℕ, Nat.Prime p ∧ 731 * (731 + 1) < p ∧ p < (731 + 1) ^ 2 :=
  ⟨535099, (lucas_prime 535099 3 [2, 3, 101, 883] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_732 : ∃ p : ℕ, Nat.Prime p ∧ 732 * (732 + 1) < p ∧ p < (732 + 1) ^ 2 :=
  ⟨536561, (lucas_prime 536561 3 [2, 2, 2, 2, 5, 19, 353] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_733 : ∃ p : ℕ, Nat.Prime p ∧ 733 * (733 + 1) < p ∧ p < (733 + 1) ^ 2 :=
  ⟨538049, (lucas_prime 538049 3 [2, 2, 2, 2, 2, 2, 7, 1201] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_734 : ∃ p : ℕ, Nat.Prime p ∧ 734 * (734 + 1) < p ∧ p < (734 + 1) ^ 2 :=
  ⟨539501, (lucas_prime 539501 3 [2, 2, 5, 5, 5, 13, 83] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_735 : ∃ p : ℕ, Nat.Prime p ∧ 735 * (735 + 1) < p ∧ p < (735 + 1) ^ 2 :=
  ⟨540961, (lucas_prime 540961 13 [2, 2, 2, 2, 2, 3, 5, 7, 7, 23] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_736 : ∃ p : ℕ, Nat.Prime p ∧ 736 * (736 + 1) < p ∧ p < (736 + 1) ^ 2 :=
  ⟨542441, (lucas_prime 542441 3 [2, 2, 2, 5, 71, 191] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_737 : ∃ p : ℕ, Nat.Prime p ∧ 737 * (737 + 1) < p ∧ p < (737 + 1) ^ 2 :=
  ⟨543911, (lucas_prime 543911 7 [2, 5, 109, 499] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_738 : ∃ p : ℕ, Nat.Prime p ∧ 738 * (738 + 1) < p ∧ p < (738 + 1) ^ 2 :=
  ⟨545387, (lucas_prime 545387 2 [2, 272693] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_739 : ∃ p : ℕ, Nat.Prime p ∧ 739 * (739 + 1) < p ∧ p < (739 + 1) ^ 2 :=
  ⟨546863, (lucas_prime 546863 5 [2, 127, 2153] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_740 : ∃ p : ℕ, Nat.Prime p ∧ 740 * (740 + 1) < p ∧ p < (740 + 1) ^ 2 :=
  ⟨548347, (lucas_prime 548347 2 [2, 3, 59, 1549] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_741 : ∃ p : ℕ, Nat.Prime p ∧ 741 * (741 + 1) < p ∧ p < (741 + 1) ^ 2 :=
  ⟨549833, (lucas_prime 549833 3 [2, 2, 2, 68729] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_742 : ∃ p : ℕ, Nat.Prime p ∧ 742 * (742 + 1) < p ∧ p < (742 + 1) ^ 2 :=
  ⟨551311, (lucas_prime 551311 6 [2, 3, 5, 17, 23, 47] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_743 : ∃ p : ℕ, Nat.Prime p ∧ 743 * (743 + 1) < p ∧ p < (743 + 1) ^ 2 :=
  ⟨552793, (lucas_prime 552793 5 [2, 2, 2, 3, 31, 743] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_744 : ∃ p : ℕ, Nat.Prime p ∧ 744 * (744 + 1) < p ∧ p < (744 + 1) ^ 2 :=
  ⟨554293, (lucas_prime 554293 5 [2, 2, 3, 3, 89, 173] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_745 : ∃ p : ℕ, Nat.Prime p ∧ 745 * (745 + 1) < p ∧ p < (745 + 1) ^ 2 :=
  ⟨555823, (lucas_prime 555823 7 [2, 3, 3, 3, 3, 47, 73] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_746 : ∃ p : ℕ, Nat.Prime p ∧ 746 * (746 + 1) < p ∧ p < (746 + 1) ^ 2 :=
  ⟨557269, (lucas_prime 557269 2 [2, 2, 3, 46439] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_747 : ∃ p : ℕ, Nat.Prime p ∧ 747 * (747 + 1) < p ∧ p < (747 + 1) ^ 2 :=
  ⟨558757, (lucas_prime 558757 5 [2, 2, 3, 3, 11, 17, 83] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_748 : ∃ p : ℕ, Nat.Prime p ∧ 748 * (748 + 1) < p ∧ p < (748 + 1) ^ 2 :=
  ⟨560281, (lucas_prime 560281 11 [2, 2, 2, 3, 5, 7, 23, 29] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_749 : ∃ p : ℕ, Nat.Prime p ∧ 749 * (749 + 1) < p ∧ p < (749 + 1) ^ 2 :=
  ⟨561761, (lucas_prime 561761 3 [2, 2, 2, 2, 2, 5, 3511] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_750 : ∃ p : ℕ, Nat.Prime p ∧ 750 * (750 + 1) < p ∧ p < (750 + 1) ^ 2 :=
  ⟨563263, (lucas_prime 563263 3 [2, 3, 7, 13411] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩

private theorem block_601_625 (k : ℕ) (hlo : 601 ≤ k) (hhi : k ≤ 625) (h0 : (∃ m : ℕ, 150 ≤ m ∧ k ^ 2 ≤ 2 * m ^ 2 ∧ 2 * m ^ 2 ≤ k * (k + 1))) :
    ∃ p : ℕ, Nat.Prime p ∧ k * (k + 1) < p ∧ p < (k + 1) ^ 2 := by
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
private theorem block_626_650 (k : ℕ) (hlo : 626 ≤ k) (hhi : k ≤ 650) (h0 : (∃ m : ℕ, 150 ≤ m ∧ k ^ 2 ≤ 2 * m ^ 2 ∧ 2 * m ^ 2 ≤ k * (k + 1))) :
    ∃ p : ℕ, Nat.Prime p ∧ k * (k + 1) < p ∧ p < (k + 1) ^ 2 := by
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
private theorem block_651_675 (k : ℕ) (hlo : 651 ≤ k) (hhi : k ≤ 675) (h0 : (∃ m : ℕ, 150 ≤ m ∧ k ^ 2 ≤ 2 * m ^ 2 ∧ 2 * m ^ 2 ≤ k * (k + 1))) :
    ∃ p : ℕ, Nat.Prime p ∧ k * (k + 1) < p ∧ p < (k + 1) ^ 2 := by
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
private theorem block_676_700 (k : ℕ) (hlo : 676 ≤ k) (hhi : k ≤ 700) (h0 : (∃ m : ℕ, 150 ≤ m ∧ k ^ 2 ≤ 2 * m ^ 2 ∧ 2 * m ^ 2 ≤ k * (k + 1))) :
    ∃ p : ℕ, Nat.Prime p ∧ k * (k + 1) < p ∧ p < (k + 1) ^ 2 := by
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
private theorem block_701_725 (k : ℕ) (hlo : 701 ≤ k) (hhi : k ≤ 725) (h0 : (∃ m : ℕ, 150 ≤ m ∧ k ^ 2 ≤ 2 * m ^ 2 ∧ 2 * m ^ 2 ≤ k * (k + 1))) :
    ∃ p : ℕ, Nat.Prime p ∧ k * (k + 1) < p ∧ p < (k + 1) ^ 2 := by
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
private theorem block_726_750 (k : ℕ) (hlo : 726 ≤ k) (hhi : k ≤ 750) (h0 : (∃ m : ℕ, 150 ≤ m ∧ k ^ 2 ≤ 2 * m ^ 2 ∧ 2 * m ^ 2 ≤ k * (k + 1))) :
    ∃ p : ℕ, Nat.Prime p ∧ k * (k + 1) < p ∧ p < (k + 1) ^ 2 := by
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

private theorem of_range (k : ℕ) (hlo : 601 ≤ k) (hN : k ≤ 750) (h0 : (∃ m : ℕ, 150 ≤ m ∧ k ^ 2 ≤ 2 * m ^ 2 ∧ 2 * m ^ 2 ≤ k * (k + 1))) :
    ∃ p : ℕ, Nat.Prime p ∧ k * (k + 1) < p ∧ p < (k + 1) ^ 2 := by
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

def H1 : Prop := ∀ k : ℕ, 600 < k → k ≤ 750 → (∃ m : ℕ, 150 ≤ m ∧ k ^ 2 ≤ 2 * m ^ 2 ∧ 2 * m ^ 2 ≤ k * (k + 1)) → ∃ p : ℕ, Nat.Prime p ∧ k * (k + 1) < p ∧ p < (k + 1) ^ 2

def H2 : Prop := ∀ k : ℕ, 750 < k → (∃ m : ℕ, 150 ≤ m ∧ k ^ 2 ≤ 2 * m ^ 2 ∧ 2 * m ^ 2 ≤ k * (k + 1)) → ∃ p : ℕ, Nat.Prime p ∧ k * (k + 1) < p ∧ p < (k + 1) ^ 2

theorem H1_holds : H1 := by
  intro k hlo hhi h0
  have hl : 601 ≤ k := by omega
  exact of_range k hl hhi h0

theorem main : H1 → H2 → OMA.R_oeis_a285786_R1_H2_R1_H1_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 k hlo a0
  by_cases hle : k ≤ 750
  · exact h1 k hlo hle a0
  · exact h2 k (by omega) a0

end OMA.R_oeis_a285786_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1

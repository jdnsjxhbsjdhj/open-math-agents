import OMAReductions.R_oeis_a212275_R1_H1_R1_H2_R1
import Mathlib

/-! Threshold split for H2 of oeis-a212275.R1.H1.R1.H2.R1 at c = 700 (cases in [551, 700]). -/

namespace OMA.R_oeis_a212275_R1_H1_R1_H2_R1_H2_R1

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

private theorem exists_551 (hc : 551 % 2 = 0) : ∃ t : ℕ, 0 < t ∧ Nat.Prime (4 * 551 ^ 2 * t ^ 2 + 1) :=
  absurd hc (by decide)
private theorem exists_552 (hc : 552 % 2 = 0) : ∃ t : ℕ, 0 < t ∧ Nat.Prime (4 * 552 ^ 2 * t ^ 2 + 1) :=
  ⟨11, by norm_num, (lucas_prime 147476737 5 [2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 11, 11, 23, 23] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩) (by decide))⟩
private theorem exists_553 (hc : 553 % 2 = 0) : ∃ t : ℕ, 0 < t ∧ Nat.Prime (4 * 553 ^ 2 * t ^ 2 + 1) :=
  absurd hc (by decide)
private theorem exists_554 (hc : 554 % 2 = 0) : ∃ t : ℕ, 0 < t ∧ Nat.Prime (4 * 554 ^ 2 * t ^ 2 + 1) :=
  ⟨15, by norm_num, (lucas_prime 276224401 13 [2, 2, 2, 2, 3, 3, 5, 5, 277, 277] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩) (by decide))⟩
private theorem exists_555 (hc : 555 % 2 = 0) : ∃ t : ℕ, 0 < t ∧ Nat.Prime (4 * 555 ^ 2 * t ^ 2 + 1) :=
  absurd hc (by decide)
private theorem exists_556 (hc : 556 % 2 = 0) : ∃ t : ℕ, 0 < t ∧ Nat.Prime (4 * 556 ^ 2 * t ^ 2 + 1) :=
  ⟨2, by norm_num, (lucas_prime 4946177 3 [2, 2, 2, 2, 2, 2, 2, 2, 139, 139] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩) (by decide))⟩
private theorem exists_557 (hc : 557 % 2 = 0) : ∃ t : ℕ, 0 < t ∧ Nat.Prime (4 * 557 ^ 2 * t ^ 2 + 1) :=
  absurd hc (by decide)
private theorem exists_558 (hc : 558 % 2 = 0) : ∃ t : ℕ, 0 < t ∧ Nat.Prime (4 * 558 ^ 2 * t ^ 2 + 1) :=
  ⟨11, by norm_num, (lucas_prime 150700177 5 [2, 2, 2, 2, 3, 3, 3, 3, 11, 11, 31, 31] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩) (by decide))⟩
private theorem exists_559 (hc : 559 % 2 = 0) : ∃ t : ℕ, 0 < t ∧ Nat.Prime (4 * 559 ^ 2 * t ^ 2 + 1) :=
  absurd hc (by decide)
private theorem exists_560 (hc : 560 % 2 = 0) : ∃ t : ℕ, 0 < t ∧ Nat.Prime (4 * 560 ^ 2 * t ^ 2 + 1) :=
  ⟨3, by norm_num, (lucas_prime 11289601 17 [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 5, 5, 7, 7] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩) (by decide))⟩
private theorem exists_561 (hc : 561 % 2 = 0) : ∃ t : ℕ, 0 < t ∧ Nat.Prime (4 * 561 ^ 2 * t ^ 2 + 1) :=
  absurd hc (by decide)
private theorem exists_562 (hc : 562 % 2 = 0) : ∃ t : ℕ, 0 < t ∧ Nat.Prime (4 * 562 ^ 2 * t ^ 2 + 1) :=
  ⟨1, by norm_num, (lucas_prime 1263377 3 [2, 2, 2, 2, 281, 281] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩) (by decide))⟩
private theorem exists_563 (hc : 563 % 2 = 0) : ∃ t : ℕ, 0 < t ∧ Nat.Prime (4 * 563 ^ 2 * t ^ 2 + 1) :=
  absurd hc (by decide)
private theorem exists_564 (hc : 564 % 2 = 0) : ∃ t : ℕ, 0 < t ∧ Nat.Prime (4 * 564 ^ 2 * t ^ 2 + 1) :=
  ⟨8, by norm_num, (lucas_prime 81432577 5 [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 47, 47] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩) (by decide))⟩
private theorem exists_565 (hc : 565 % 2 = 0) : ∃ t : ℕ, 0 < t ∧ Nat.Prime (4 * 565 ^ 2 * t ^ 2 + 1) :=
  absurd hc (by decide)
private theorem exists_566 (hc : 566 % 2 = 0) : ∃ t : ℕ, 0 < t ∧ Nat.Prime (4 * 566 ^ 2 * t ^ 2 + 1) :=
  ⟨10, by norm_num, (lucas_prime 128142401 3 [2, 2, 2, 2, 2, 2, 5, 5, 283, 283] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩) (by decide))⟩
private theorem exists_567 (hc : 567 % 2 = 0) : ∃ t : ℕ, 0 < t ∧ Nat.Prime (4 * 567 ^ 2 * t ^ 2 + 1) :=
  absurd hc (by decide)
private theorem exists_568 (hc : 568 % 2 = 0) : ∃ t : ℕ, 0 < t ∧ Nat.Prime (4 * 568 ^ 2 * t ^ 2 + 1) :=
  ⟨16, by norm_num, (lucas_prime 330366977 3 [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 71, 71] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩) (by decide))⟩
private theorem exists_569 (hc : 569 % 2 = 0) : ∃ t : ℕ, 0 < t ∧ Nat.Prime (4 * 569 ^ 2 * t ^ 2 + 1) :=
  absurd hc (by decide)
private theorem exists_570 (hc : 570 % 2 = 0) : ∃ t : ℕ, 0 < t ∧ Nat.Prime (4 * 570 ^ 2 * t ^ 2 + 1) :=
  ⟨1, by norm_num, (lucas_prime 1299601 11 [2, 2, 2, 2, 3, 3, 5, 5, 19, 19] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩) (by decide))⟩
private theorem exists_571 (hc : 571 % 2 = 0) : ∃ t : ℕ, 0 < t ∧ Nat.Prime (4 * 571 ^ 2 * t ^ 2 + 1) :=
  absurd hc (by decide)
private theorem exists_572 (hc : 572 % 2 = 0) : ∃ t : ℕ, 0 < t ∧ Nat.Prime (4 * 572 ^ 2 * t ^ 2 + 1) :=
  ⟨1, by norm_num, (lucas_prime 1308737 3 [2, 2, 2, 2, 2, 2, 11, 11, 13, 13] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩) (by decide))⟩
private theorem exists_573 (hc : 573 % 2 = 0) : ∃ t : ℕ, 0 < t ∧ Nat.Prime (4 * 573 ^ 2 * t ^ 2 + 1) :=
  absurd hc (by decide)
private theorem exists_574 (hc : 574 % 2 = 0) : ∃ t : ℕ, 0 < t ∧ Nat.Prime (4 * 574 ^ 2 * t ^ 2 + 1) :=
  ⟨10, by norm_num, (lucas_prime 131790401 3 [2, 2, 2, 2, 2, 2, 5, 5, 7, 7, 41, 41] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩) (by decide))⟩
private theorem exists_575 (hc : 575 % 2 = 0) : ∃ t : ℕ, 0 < t ∧ Nat.Prime (4 * 575 ^ 2 * t ^ 2 + 1) :=
  absurd hc (by decide)
private theorem exists_576 (hc : 576 % 2 = 0) : ∃ t : ℕ, 0 < t ∧ Nat.Prime (4 * 576 ^ 2 * t ^ 2 + 1) :=
  ⟨2, by norm_num, (lucas_prime 5308417 5 [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩) (by decide))⟩
private theorem exists_577 (hc : 577 % 2 = 0) : ∃ t : ℕ, 0 < t ∧ Nat.Prime (4 * 577 ^ 2 * t ^ 2 + 1) :=
  absurd hc (by decide)
private theorem exists_578 (hc : 578 % 2 = 0) : ∃ t : ℕ, 0 < t ∧ Nat.Prime (4 * 578 ^ 2 * t ^ 2 + 1) :=
  ⟨1, by norm_num, (lucas_prime 1336337 3 [2, 2, 2, 2, 17, 17, 17, 17] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩) (by decide))⟩
private theorem exists_579 (hc : 579 % 2 = 0) : ∃ t : ℕ, 0 < t ∧ Nat.Prime (4 * 579 ^ 2 * t ^ 2 + 1) :=
  absurd hc (by decide)
private theorem exists_580 (hc : 580 % 2 = 0) : ∃ t : ℕ, 0 < t ∧ Nat.Prime (4 * 580 ^ 2 * t ^ 2 + 1) :=
  ⟨2, by norm_num, (lucas_prime 5382401 6 [2, 2, 2, 2, 2, 2, 2, 2, 5, 5, 29, 29] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩) (by decide))⟩
private theorem exists_581 (hc : 581 % 2 = 0) : ∃ t : ℕ, 0 < t ∧ Nat.Prime (4 * 581 ^ 2 * t ^ 2 + 1) :=
  absurd hc (by decide)
private theorem exists_582 (hc : 582 % 2 = 0) : ∃ t : ℕ, 0 < t ∧ Nat.Prime (4 * 582 ^ 2 * t ^ 2 + 1) :=
  ⟨6, by norm_num, (lucas_prime 48776257 5 [2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 97, 97] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩) (by decide))⟩
private theorem exists_583 (hc : 583 % 2 = 0) : ∃ t : ℕ, 0 < t ∧ Nat.Prime (4 * 583 ^ 2 * t ^ 2 + 1) :=
  absurd hc (by decide)
private theorem exists_584 (hc : 584 % 2 = 0) : ∃ t : ℕ, 0 < t ∧ Nat.Prime (4 * 584 ^ 2 * t ^ 2 + 1) :=
  ⟨2, by norm_num, (lucas_prime 5456897 3 [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 73, 73] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩) (by decide))⟩
private theorem exists_585 (hc : 585 % 2 = 0) : ∃ t : ℕ, 0 < t ∧ Nat.Prime (4 * 585 ^ 2 * t ^ 2 + 1) :=
  absurd hc (by decide)
private theorem exists_586 (hc : 586 % 2 = 0) : ∃ t : ℕ, 0 < t ∧ Nat.Prime (4 * 586 ^ 2 * t ^ 2 + 1) :=
  ⟨3, by norm_num, (lucas_prime 12362257 7 [2, 2, 2, 2, 3, 3, 293, 293] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩) (by decide))⟩
private theorem exists_587 (hc : 587 % 2 = 0) : ∃ t : ℕ, 0 < t ∧ Nat.Prime (4 * 587 ^ 2 * t ^ 2 + 1) :=
  absurd hc (by decide)
private theorem exists_588 (hc : 588 % 2 = 0) : ∃ t : ℕ, 0 < t ∧ Nat.Prime (4 * 588 ^ 2 * t ^ 2 + 1) :=
  ⟨1, by norm_num, (lucas_prime 1382977 17 [2, 2, 2, 2, 2, 2, 3, 3, 7, 7, 7, 7] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩) (by decide))⟩
private theorem exists_589 (hc : 589 % 2 = 0) : ∃ t : ℕ, 0 < t ∧ Nat.Prime (4 * 589 ^ 2 * t ^ 2 + 1) :=
  absurd hc (by decide)
private theorem exists_590 (hc : 590 % 2 = 0) : ∃ t : ℕ, 0 < t ∧ Nat.Prime (4 * 590 ^ 2 * t ^ 2 + 1) :=
  ⟨2, by norm_num, (lucas_prime 5569601 6 [2, 2, 2, 2, 2, 2, 5, 5, 59, 59] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩) (by decide))⟩
private theorem exists_591 (hc : 591 % 2 = 0) : ∃ t : ℕ, 0 < t ∧ Nat.Prime (4 * 591 ^ 2 * t ^ 2 + 1) :=
  absurd hc (by decide)
private theorem exists_592 (hc : 592 % 2 = 0) : ∃ t : ℕ, 0 < t ∧ Nat.Prime (4 * 592 ^ 2 * t ^ 2 + 1) :=
  ⟨1, by norm_num, (lucas_prime 1401857 3 [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 37, 37] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩) (by decide))⟩
private theorem exists_593 (hc : 593 % 2 = 0) : ∃ t : ℕ, 0 < t ∧ Nat.Prime (4 * 593 ^ 2 * t ^ 2 + 1) :=
  absurd hc (by decide)
private theorem exists_594 (hc : 594 % 2 = 0) : ∃ t : ℕ, 0 < t ∧ Nat.Prime (4 * 594 ^ 2 * t ^ 2 + 1) :=
  ⟨18, by norm_num, (lucas_prime 457275457 5 [2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 11, 11] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩) (by decide))⟩
private theorem exists_595 (hc : 595 % 2 = 0) : ∃ t : ℕ, 0 < t ∧ Nat.Prime (4 * 595 ^ 2 * t ^ 2 + 1) :=
  absurd hc (by decide)
private theorem exists_596 (hc : 596 % 2 = 0) : ∃ t : ℕ, 0 < t ∧ Nat.Prime (4 * 596 ^ 2 * t ^ 2 + 1) :=
  ⟨5, by norm_num, (lucas_prime 35521601 3 [2, 2, 2, 2, 2, 2, 5, 5, 149, 149] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩) (by decide))⟩
private theorem exists_597 (hc : 597 % 2 = 0) : ∃ t : ℕ, 0 < t ∧ Nat.Prime (4 * 597 ^ 2 * t ^ 2 + 1) :=
  absurd hc (by decide)
private theorem exists_598 (hc : 598 % 2 = 0) : ∃ t : ℕ, 0 < t ∧ Nat.Prime (4 * 598 ^ 2 * t ^ 2 + 1) :=
  ⟨4, by norm_num, (lucas_prime 22886657 3 [2, 2, 2, 2, 2, 2, 2, 2, 13, 13, 23, 23] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩) (by decide))⟩
private theorem exists_599 (hc : 599 % 2 = 0) : ∃ t : ℕ, 0 < t ∧ Nat.Prime (4 * 599 ^ 2 * t ^ 2 + 1) :=
  absurd hc (by decide)
private theorem exists_600 (hc : 600 % 2 = 0) : ∃ t : ℕ, 0 < t ∧ Nat.Prime (4 * 600 ^ 2 * t ^ 2 + 1) :=
  ⟨8, by norm_num, (lucas_prime 92160001 11 [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 5, 5, 5, 5] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩) (by decide))⟩
private theorem exists_601 (hc : 601 % 2 = 0) : ∃ t : ℕ, 0 < t ∧ Nat.Prime (4 * 601 ^ 2 * t ^ 2 + 1) :=
  absurd hc (by decide)
private theorem exists_602 (hc : 602 % 2 = 0) : ∃ t : ℕ, 0 < t ∧ Nat.Prime (4 * 602 ^ 2 * t ^ 2 + 1) :=
  ⟨9, by norm_num, (lucas_prime 117418897 10 [2, 2, 2, 2, 3, 3, 3, 3, 7, 7, 43, 43] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩) (by decide))⟩
private theorem exists_603 (hc : 603 % 2 = 0) : ∃ t : ℕ, 0 < t ∧ Nat.Prime (4 * 603 ^ 2 * t ^ 2 + 1) :=
  absurd hc (by decide)
private theorem exists_604 (hc : 604 % 2 = 0) : ∃ t : ℕ, 0 < t ∧ Nat.Prime (4 * 604 ^ 2 * t ^ 2 + 1) :=
  ⟨3, by norm_num, (lucas_prime 13133377 5 [2, 2, 2, 2, 2, 2, 3, 3, 151, 151] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩) (by decide))⟩
private theorem exists_605 (hc : 605 % 2 = 0) : ∃ t : ℕ, 0 < t ∧ Nat.Prime (4 * 605 ^ 2 * t ^ 2 + 1) :=
  absurd hc (by decide)
private theorem exists_606 (hc : 606 % 2 = 0) : ∃ t : ℕ, 0 < t ∧ Nat.Prime (4 * 606 ^ 2 * t ^ 2 + 1) :=
  ⟨5, by norm_num, (lucas_prime 36723601 11 [2, 2, 2, 2, 3, 3, 5, 5, 101, 101] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩) (by decide))⟩
private theorem exists_607 (hc : 607 % 2 = 0) : ∃ t : ℕ, 0 < t ∧ Nat.Prime (4 * 607 ^ 2 * t ^ 2 + 1) :=
  absurd hc (by decide)
private theorem exists_608 (hc : 608 % 2 = 0) : ∃ t : ℕ, 0 < t ∧ Nat.Prime (4 * 608 ^ 2 * t ^ 2 + 1) :=
  ⟨11, by norm_num, (lucas_prime 178917377 3 [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 11, 11, 19, 19] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩) (by decide))⟩
private theorem exists_609 (hc : 609 % 2 = 0) : ∃ t : ℕ, 0 < t ∧ Nat.Prime (4 * 609 ^ 2 * t ^ 2 + 1) :=
  absurd hc (by decide)
private theorem exists_610 (hc : 610 % 2 = 0) : ∃ t : ℕ, 0 < t ∧ Nat.Prime (4 * 610 ^ 2 * t ^ 2 + 1) :=
  ⟨3, by norm_num, (lucas_prime 13395601 11 [2, 2, 2, 2, 3, 3, 5, 5, 61, 61] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩) (by decide))⟩
private theorem exists_611 (hc : 611 % 2 = 0) : ∃ t : ℕ, 0 < t ∧ Nat.Prime (4 * 611 ^ 2 * t ^ 2 + 1) :=
  absurd hc (by decide)
private theorem exists_612 (hc : 612 % 2 = 0) : ∃ t : ℕ, 0 < t ∧ Nat.Prime (4 * 612 ^ 2 * t ^ 2 + 1) :=
  ⟨5, by norm_num, (lucas_prime 37454401 7 [2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 5, 5, 17, 17] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩) (by decide))⟩
private theorem exists_613 (hc : 613 % 2 = 0) : ∃ t : ℕ, 0 < t ∧ Nat.Prime (4 * 613 ^ 2 * t ^ 2 + 1) :=
  absurd hc (by decide)
private theorem exists_614 (hc : 614 % 2 = 0) : ∃ t : ℕ, 0 < t ∧ Nat.Prime (4 * 614 ^ 2 * t ^ 2 + 1) :=
  ⟨2, by norm_num, (lucas_prime 6031937 3 [2, 2, 2, 2, 2, 2, 307, 307] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩) (by decide))⟩
private theorem exists_615 (hc : 615 % 2 = 0) : ∃ t : ℕ, 0 < t ∧ Nat.Prime (4 * 615 ^ 2 * t ^ 2 + 1) :=
  absurd hc (by decide)
private theorem exists_616 (hc : 616 % 2 = 0) : ∃ t : ℕ, 0 < t ∧ Nat.Prime (4 * 616 ^ 2 * t ^ 2 + 1) :=
  ⟨2, by norm_num, (lucas_prime 6071297 3 [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 7, 7, 11, 11] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩) (by decide))⟩
private theorem exists_617 (hc : 617 % 2 = 0) : ∃ t : ℕ, 0 < t ∧ Nat.Prime (4 * 617 ^ 2 * t ^ 2 + 1) :=
  absurd hc (by decide)
private theorem exists_618 (hc : 618 % 2 = 0) : ∃ t : ℕ, 0 < t ∧ Nat.Prime (4 * 618 ^ 2 * t ^ 2 + 1) :=
  ⟨4, by norm_num, (lucas_prime 24443137 10 [2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 103, 103] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩) (by decide))⟩
private theorem exists_619 (hc : 619 % 2 = 0) : ∃ t : ℕ, 0 < t ∧ Nat.Prime (4 * 619 ^ 2 * t ^ 2 + 1) :=
  absurd hc (by decide)
private theorem exists_620 (hc : 620 % 2 = 0) : ∃ t : ℕ, 0 < t ∧ Nat.Prime (4 * 620 ^ 2 * t ^ 2 + 1) :=
  ⟨7, by norm_num, (lucas_prime 75342401 3 [2, 2, 2, 2, 2, 2, 5, 5, 7, 7, 31, 31] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩) (by decide))⟩
private theorem exists_621 (hc : 621 % 2 = 0) : ∃ t : ℕ, 0 < t ∧ Nat.Prime (4 * 621 ^ 2 * t ^ 2 + 1) :=
  absurd hc (by decide)
private theorem exists_622 (hc : 622 % 2 = 0) : ∃ t : ℕ, 0 < t ∧ Nat.Prime (4 * 622 ^ 2 * t ^ 2 + 1) :=
  ⟨1, by norm_num, (lucas_prime 1547537 3 [2, 2, 2, 2, 311, 311] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩) (by decide))⟩
private theorem exists_623 (hc : 623 % 2 = 0) : ∃ t : ℕ, 0 < t ∧ Nat.Prime (4 * 623 ^ 2 * t ^ 2 + 1) :=
  absurd hc (by decide)
private theorem exists_624 (hc : 624 % 2 = 0) : ∃ t : ℕ, 0 < t ∧ Nat.Prime (4 * 624 ^ 2 * t ^ 2 + 1) :=
  ⟨2, by norm_num, (lucas_prime 6230017 10 [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 13, 13] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩) (by decide))⟩
private theorem exists_625 (hc : 625 % 2 = 0) : ∃ t : ℕ, 0 < t ∧ Nat.Prime (4 * 625 ^ 2 * t ^ 2 + 1) :=
  absurd hc (by decide)
private theorem exists_626 (hc : 626 % 2 = 0) : ∃ t : ℕ, 0 < t ∧ Nat.Prime (4 * 626 ^ 2 * t ^ 2 + 1) :=
  ⟨3, by norm_num, (lucas_prime 14107537 5 [2, 2, 2, 2, 3, 3, 313, 313] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩) (by decide))⟩
private theorem exists_627 (hc : 627 % 2 = 0) : ∃ t : ℕ, 0 < t ∧ Nat.Prime (4 * 627 ^ 2 * t ^ 2 + 1) :=
  absurd hc (by decide)
private theorem exists_628 (hc : 628 % 2 = 0) : ∃ t : ℕ, 0 < t ∧ Nat.Prime (4 * 628 ^ 2 * t ^ 2 + 1) :=
  ⟨6, by norm_num, (lucas_prime 56791297 7 [2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 157, 157] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩) (by decide))⟩
private theorem exists_629 (hc : 629 % 2 = 0) : ∃ t : ℕ, 0 < t ∧ Nat.Prime (4 * 629 ^ 2 * t ^ 2 + 1) :=
  absurd hc (by decide)
private theorem exists_630 (hc : 630 % 2 = 0) : ∃ t : ℕ, 0 < t ∧ Nat.Prime (4 * 630 ^ 2 * t ^ 2 + 1) :=
  ⟨13, by norm_num, (lucas_prime 268304401 17 [2, 2, 2, 2, 3, 3, 3, 3, 5, 5, 7, 7, 13, 13] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩) (by decide))⟩
private theorem exists_631 (hc : 631 % 2 = 0) : ∃ t : ℕ, 0 < t ∧ Nat.Prime (4 * 631 ^ 2 * t ^ 2 + 1) :=
  absurd hc (by decide)
private theorem exists_632 (hc : 632 % 2 = 0) : ∃ t : ℕ, 0 < t ∧ Nat.Prime (4 * 632 ^ 2 * t ^ 2 + 1) :=
  ⟨4, by norm_num, (lucas_prime 25563137 3 [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 79, 79] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩) (by decide))⟩
private theorem exists_633 (hc : 633 % 2 = 0) : ∃ t : ℕ, 0 < t ∧ Nat.Prime (4 * 633 ^ 2 * t ^ 2 + 1) :=
  absurd hc (by decide)
private theorem exists_634 (hc : 634 % 2 = 0) : ∃ t : ℕ, 0 < t ∧ Nat.Prime (4 * 634 ^ 2 * t ^ 2 + 1) :=
  ⟨2, by norm_num, (lucas_prime 6431297 3 [2, 2, 2, 2, 2, 2, 317, 317] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩) (by decide))⟩
private theorem exists_635 (hc : 635 % 2 = 0) : ∃ t : ℕ, 0 < t ∧ Nat.Prime (4 * 635 ^ 2 * t ^ 2 + 1) :=
  absurd hc (by decide)
private theorem exists_636 (hc : 636 % 2 = 0) : ∃ t : ℕ, 0 < t ∧ Nat.Prime (4 * 636 ^ 2 * t ^ 2 + 1) :=
  ⟨5, by norm_num, (lucas_prime 40449601 7 [2, 2, 2, 2, 2, 2, 3, 3, 5, 5, 53, 53] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩) (by decide))⟩
private theorem exists_637 (hc : 637 % 2 = 0) : ∃ t : ℕ, 0 < t ∧ Nat.Prime (4 * 637 ^ 2 * t ^ 2 + 1) :=
  absurd hc (by decide)
private theorem exists_638 (hc : 638 % 2 = 0) : ∃ t : ℕ, 0 < t ∧ Nat.Prime (4 * 638 ^ 2 * t ^ 2 + 1) :=
  ⟨1, by norm_num, (lucas_prime 1628177 3 [2, 2, 2, 2, 11, 11, 29, 29] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩) (by decide))⟩
private theorem exists_639 (hc : 639 % 2 = 0) : ∃ t : ℕ, 0 < t ∧ Nat.Prime (4 * 639 ^ 2 * t ^ 2 + 1) :=
  absurd hc (by decide)
private theorem exists_640 (hc : 640 % 2 = 0) : ∃ t : ℕ, 0 < t ∧ Nat.Prime (4 * 640 ^ 2 * t ^ 2 + 1) :=
  ⟨4, by norm_num, (lucas_prime 26214401 3 [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 5, 5] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩) (by decide))⟩
private theorem exists_641 (hc : 641 % 2 = 0) : ∃ t : ℕ, 0 < t ∧ Nat.Prime (4 * 641 ^ 2 * t ^ 2 + 1) :=
  absurd hc (by decide)
private theorem exists_642 (hc : 642 % 2 = 0) : ∃ t : ℕ, 0 < t ∧ Nat.Prime (4 * 642 ^ 2 * t ^ 2 + 1) :=
  ⟨5, by norm_num, (lucas_prime 41216401 17 [2, 2, 2, 2, 3, 3, 5, 5, 107, 107] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩) (by decide))⟩
private theorem exists_643 (hc : 643 % 2 = 0) : ∃ t : ℕ, 0 < t ∧ Nat.Prime (4 * 643 ^ 2 * t ^ 2 + 1) :=
  absurd hc (by decide)
private theorem exists_644 (hc : 644 % 2 = 0) : ∃ t : ℕ, 0 < t ∧ Nat.Prime (4 * 644 ^ 2 * t ^ 2 + 1) :=
  ⟨2, by norm_num, (lucas_prime 6635777 3 [2, 2, 2, 2, 2, 2, 2, 2, 7, 7, 23, 23] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩) (by decide))⟩
private theorem exists_645 (hc : 645 % 2 = 0) : ∃ t : ℕ, 0 < t ∧ Nat.Prime (4 * 645 ^ 2 * t ^ 2 + 1) :=
  absurd hc (by decide)
private theorem exists_646 (hc : 646 % 2 = 0) : ∃ t : ℕ, 0 < t ∧ Nat.Prime (4 * 646 ^ 2 * t ^ 2 + 1) :=
  ⟨5, by norm_num, (lucas_prime 41731601 3 [2, 2, 2, 2, 5, 5, 17, 17, 19, 19] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩) (by decide))⟩
private theorem exists_647 (hc : 647 % 2 = 0) : ∃ t : ℕ, 0 < t ∧ Nat.Prime (4 * 647 ^ 2 * t ^ 2 + 1) :=
  absurd hc (by decide)
private theorem exists_648 (hc : 648 % 2 = 0) : ∃ t : ℕ, 0 < t ∧ Nat.Prime (4 * 648 ^ 2 * t ^ 2 + 1) :=
  ⟨5, by norm_num, (lucas_prime 41990401 11 [2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 3, 3, 3, 3, 5, 5] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩) (by decide))⟩
private theorem exists_649 (hc : 649 % 2 = 0) : ∃ t : ℕ, 0 < t ∧ Nat.Prime (4 * 649 ^ 2 * t ^ 2 + 1) :=
  absurd hc (by decide)
private theorem exists_650 (hc : 650 % 2 = 0) : ∃ t : ℕ, 0 < t ∧ Nat.Prime (4 * 650 ^ 2 * t ^ 2 + 1) :=
  ⟨2, by norm_num, (lucas_prime 6760001 6 [2, 2, 2, 2, 2, 2, 5, 5, 5, 5, 13, 13] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩) (by decide))⟩
private theorem exists_651 (hc : 651 % 2 = 0) : ∃ t : ℕ, 0 < t ∧ Nat.Prime (4 * 651 ^ 2 * t ^ 2 + 1) :=
  absurd hc (by decide)
private theorem exists_652 (hc : 652 % 2 = 0) : ∃ t : ℕ, 0 < t ∧ Nat.Prime (4 * 652 ^ 2 * t ^ 2 + 1) :=
  ⟨16, by norm_num, (lucas_prime 435306497 3 [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 163, 163] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩) (by decide))⟩
private theorem exists_653 (hc : 653 % 2 = 0) : ∃ t : ℕ, 0 < t ∧ Nat.Prime (4 * 653 ^ 2 * t ^ 2 + 1) :=
  absurd hc (by decide)
private theorem exists_654 (hc : 654 % 2 = 0) : ∃ t : ℕ, 0 < t ∧ Nat.Prime (4 * 654 ^ 2 * t ^ 2 + 1) :=
  ⟨3, by norm_num, (lucas_prime 15397777 5 [2, 2, 2, 2, 3, 3, 3, 3, 109, 109] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩) (by decide))⟩
private theorem exists_655 (hc : 655 % 2 = 0) : ∃ t : ℕ, 0 < t ∧ Nat.Prime (4 * 655 ^ 2 * t ^ 2 + 1) :=
  absurd hc (by decide)
private theorem exists_656 (hc : 656 % 2 = 0) : ∃ t : ℕ, 0 < t ∧ Nat.Prime (4 * 656 ^ 2 * t ^ 2 + 1) :=
  ⟨2, by norm_num, (lucas_prime 6885377 3 [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 41, 41] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩) (by decide))⟩
private theorem exists_657 (hc : 657 % 2 = 0) : ∃ t : ℕ, 0 < t ∧ Nat.Prime (4 * 657 ^ 2 * t ^ 2 + 1) :=
  absurd hc (by decide)
private theorem exists_658 (hc : 658 % 2 = 0) : ∃ t : ℕ, 0 < t ∧ Nat.Prime (4 * 658 ^ 2 * t ^ 2 + 1) :=
  ⟨1, by norm_num, (lucas_prime 1731857 3 [2, 2, 2, 2, 7, 7, 47, 47] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩) (by decide))⟩
private theorem exists_659 (hc : 659 % 2 = 0) : ∃ t : ℕ, 0 < t ∧ Nat.Prime (4 * 659 ^ 2 * t ^ 2 + 1) :=
  absurd hc (by decide)
private theorem exists_660 (hc : 660 % 2 = 0) : ∃ t : ℕ, 0 < t ∧ Nat.Prime (4 * 660 ^ 2 * t ^ 2 + 1) :=
  ⟨1, by norm_num, (lucas_prime 1742401 7 [2, 2, 2, 2, 2, 2, 3, 3, 5, 5, 11, 11] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩) (by decide))⟩
private theorem exists_661 (hc : 661 % 2 = 0) : ∃ t : ℕ, 0 < t ∧ Nat.Prime (4 * 661 ^ 2 * t ^ 2 + 1) :=
  absurd hc (by decide)
private theorem exists_662 (hc : 662 % 2 = 0) : ∃ t : ℕ, 0 < t ∧ Nat.Prime (4 * 662 ^ 2 * t ^ 2 + 1) :=
  ⟨1, by norm_num, (lucas_prime 1752977 3 [2, 2, 2, 2, 331, 331] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩) (by decide))⟩
private theorem exists_663 (hc : 663 % 2 = 0) : ∃ t : ℕ, 0 < t ∧ Nat.Prime (4 * 663 ^ 2 * t ^ 2 + 1) :=
  absurd hc (by decide)
private theorem exists_664 (hc : 664 % 2 = 0) : ∃ t : ℕ, 0 < t ∧ Nat.Prime (4 * 664 ^ 2 * t ^ 2 + 1) :=
  ⟨3, by norm_num, (lucas_prime 15872257 5 [2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 83, 83] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩) (by decide))⟩
private theorem exists_665 (hc : 665 % 2 = 0) : ∃ t : ℕ, 0 < t ∧ Nat.Prime (4 * 665 ^ 2 * t ^ 2 + 1) :=
  absurd hc (by decide)
private theorem exists_666 (hc : 666 % 2 = 0) : ∃ t : ℕ, 0 < t ∧ Nat.Prime (4 * 666 ^ 2 * t ^ 2 + 1) :=
  ⟨2, by norm_num, (lucas_prime 7096897 5 [2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 37, 37] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩) (by decide))⟩
private theorem exists_667 (hc : 667 % 2 = 0) : ∃ t : ℕ, 0 < t ∧ Nat.Prime (4 * 667 ^ 2 * t ^ 2 + 1) :=
  absurd hc (by decide)
private theorem exists_668 (hc : 668 % 2 = 0) : ∃ t : ℕ, 0 < t ∧ Nat.Prime (4 * 668 ^ 2 * t ^ 2 + 1) :=
  ⟨4, by norm_num, (lucas_prime 28558337 3 [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 167, 167] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩) (by decide))⟩
private theorem exists_669 (hc : 669 % 2 = 0) : ∃ t : ℕ, 0 < t ∧ Nat.Prime (4 * 669 ^ 2 * t ^ 2 + 1) :=
  absurd hc (by decide)
private theorem exists_670 (hc : 670 % 2 = 0) : ∃ t : ℕ, 0 < t ∧ Nat.Prime (4 * 670 ^ 2 * t ^ 2 + 1) :=
  ⟨1, by norm_num, (lucas_prime 1795601 3 [2, 2, 2, 2, 5, 5, 67, 67] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩) (by decide))⟩
private theorem exists_671 (hc : 671 % 2 = 0) : ∃ t : ℕ, 0 < t ∧ Nat.Prime (4 * 671 ^ 2 * t ^ 2 + 1) :=
  absurd hc (by decide)
private theorem exists_672 (hc : 672 % 2 = 0) : ∃ t : ℕ, 0 < t ∧ Nat.Prime (4 * 672 ^ 2 * t ^ 2 + 1) :=
  ⟨6, by norm_num, (lucas_prime 65028097 10 [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 7, 7] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩) (by decide))⟩
private theorem exists_673 (hc : 673 % 2 = 0) : ∃ t : ℕ, 0 < t ∧ Nat.Prime (4 * 673 ^ 2 * t ^ 2 + 1) :=
  absurd hc (by decide)
private theorem exists_674 (hc : 674 % 2 = 0) : ∃ t : ℕ, 0 < t ∧ Nat.Prime (4 * 674 ^ 2 * t ^ 2 + 1) :=
  ⟨7, by norm_num, (lucas_prime 89038097 3 [2, 2, 2, 2, 7, 7, 337, 337] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩) (by decide))⟩
private theorem exists_675 (hc : 675 % 2 = 0) : ∃ t : ℕ, 0 < t ∧ Nat.Prime (4 * 675 ^ 2 * t ^ 2 + 1) :=
  absurd hc (by decide)
private theorem exists_676 (hc : 676 % 2 = 0) : ∃ t : ℕ, 0 < t ∧ Nat.Prime (4 * 676 ^ 2 * t ^ 2 + 1) :=
  ⟨3, by norm_num, (lucas_prime 16451137 5 [2, 2, 2, 2, 2, 2, 3, 3, 13, 13, 13, 13] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩) (by decide))⟩
private theorem exists_677 (hc : 677 % 2 = 0) : ∃ t : ℕ, 0 < t ∧ Nat.Prime (4 * 677 ^ 2 * t ^ 2 + 1) :=
  absurd hc (by decide)
private theorem exists_678 (hc : 678 % 2 = 0) : ∃ t : ℕ, 0 < t ∧ Nat.Prime (4 * 678 ^ 2 * t ^ 2 + 1) :=
  ⟨4, by norm_num, (lucas_prime 29419777 10 [2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 113, 113] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩) (by decide))⟩
private theorem exists_679 (hc : 679 % 2 = 0) : ∃ t : ℕ, 0 < t ∧ Nat.Prime (4 * 679 ^ 2 * t ^ 2 + 1) :=
  absurd hc (by decide)
private theorem exists_680 (hc : 680 % 2 = 0) : ∃ t : ℕ, 0 < t ∧ Nat.Prime (4 * 680 ^ 2 * t ^ 2 + 1) :=
  ⟨3, by norm_num, (lucas_prime 16646401 13 [2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 5, 5, 17, 17] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩) (by decide))⟩
private theorem exists_681 (hc : 681 % 2 = 0) : ∃ t : ℕ, 0 < t ∧ Nat.Prime (4 * 681 ^ 2 * t ^ 2 + 1) :=
  absurd hc (by decide)
private theorem exists_682 (hc : 682 % 2 = 0) : ∃ t : ℕ, 0 < t ∧ Nat.Prime (4 * 682 ^ 2 * t ^ 2 + 1) :=
  ⟨6, by norm_num, (lucas_prime 66977857 5 [2, 2, 2, 2, 2, 2, 3, 3, 11, 11, 31, 31] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩) (by decide))⟩
private theorem exists_683 (hc : 683 % 2 = 0) : ∃ t : ℕ, 0 < t ∧ Nat.Prime (4 * 683 ^ 2 * t ^ 2 + 1) :=
  absurd hc (by decide)
private theorem exists_684 (hc : 684 % 2 = 0) : ∃ t : ℕ, 0 < t ∧ Nat.Prime (4 * 684 ^ 2 * t ^ 2 + 1) :=
  ⟨2, by norm_num, (lucas_prime 7485697 5 [2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 19, 19] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩) (by decide))⟩
private theorem exists_685 (hc : 685 % 2 = 0) : ∃ t : ℕ, 0 < t ∧ Nat.Prime (4 * 685 ^ 2 * t ^ 2 + 1) :=
  absurd hc (by decide)
private theorem exists_686 (hc : 686 % 2 = 0) : ∃ t : ℕ, 0 < t ∧ Nat.Prime (4 * 686 ^ 2 * t ^ 2 + 1) :=
  ⟨17, by norm_num, (lucas_prime 544008977 3 [2, 2, 2, 2, 7, 7, 7, 7, 7, 7, 17, 17] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩) (by decide))⟩
private theorem exists_687 (hc : 687 % 2 = 0) : ∃ t : ℕ, 0 < t ∧ Nat.Prime (4 * 687 ^ 2 * t ^ 2 + 1) :=
  absurd hc (by decide)
private theorem exists_688 (hc : 688 % 2 = 0) : ∃ t : ℕ, 0 < t ∧ Nat.Prime (4 * 688 ^ 2 * t ^ 2 + 1) :=
  ⟨1, by norm_num, (lucas_prime 1893377 3 [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 43, 43] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩) (by decide))⟩
private theorem exists_689 (hc : 689 % 2 = 0) : ∃ t : ℕ, 0 < t ∧ Nat.Prime (4 * 689 ^ 2 * t ^ 2 + 1) :=
  absurd hc (by decide)
private theorem exists_690 (hc : 690 % 2 = 0) : ∃ t : ℕ, 0 < t ∧ Nat.Prime (4 * 690 ^ 2 * t ^ 2 + 1) :=
  ⟨2, by norm_num, (lucas_prime 7617601 7 [2, 2, 2, 2, 2, 2, 3, 3, 5, 5, 23, 23] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩) (by decide))⟩
private theorem exists_691 (hc : 691 % 2 = 0) : ∃ t : ℕ, 0 < t ∧ Nat.Prime (4 * 691 ^ 2 * t ^ 2 + 1) :=
  absurd hc (by decide)
private theorem exists_692 (hc : 692 % 2 = 0) : ∃ t : ℕ, 0 < t ∧ Nat.Prime (4 * 692 ^ 2 * t ^ 2 + 1) :=
  ⟨4, by norm_num, (lucas_prime 30647297 3 [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 173, 173] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩) (by decide))⟩
private theorem exists_693 (hc : 693 % 2 = 0) : ∃ t : ℕ, 0 < t ∧ Nat.Prime (4 * 693 ^ 2 * t ^ 2 + 1) :=
  absurd hc (by decide)
private theorem exists_694 (hc : 694 % 2 = 0) : ∃ t : ℕ, 0 < t ∧ Nat.Prime (4 * 694 ^ 2 * t ^ 2 + 1) :=
  ⟨2, by norm_num, (lucas_prime 7706177 3 [2, 2, 2, 2, 2, 2, 347, 347] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩) (by decide))⟩
private theorem exists_695 (hc : 695 % 2 = 0) : ∃ t : ℕ, 0 < t ∧ Nat.Prime (4 * 695 ^ 2 * t ^ 2 + 1) :=
  absurd hc (by decide)
private theorem exists_696 (hc : 696 % 2 = 0) : ∃ t : ℕ, 0 < t ∧ Nat.Prime (4 * 696 ^ 2 * t ^ 2 + 1) :=
  ⟨3, by norm_num, (lucas_prime 17438977 5 [2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 29, 29] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩) (by decide))⟩
private theorem exists_697 (hc : 697 % 2 = 0) : ∃ t : ℕ, 0 < t ∧ Nat.Prime (4 * 697 ^ 2 * t ^ 2 + 1) :=
  absurd hc (by decide)
private theorem exists_698 (hc : 698 % 2 = 0) : ∃ t : ℕ, 0 < t ∧ Nat.Prime (4 * 698 ^ 2 * t ^ 2 + 1) :=
  ⟨4, by norm_num, (lucas_prime 31181057 3 [2, 2, 2, 2, 2, 2, 2, 2, 349, 349] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩) (by decide))⟩
private theorem exists_699 (hc : 699 % 2 = 0) : ∃ t : ℕ, 0 < t ∧ Nat.Prime (4 * 699 ^ 2 * t ^ 2 + 1) :=
  absurd hc (by decide)
private theorem exists_700 (hc : 700 % 2 = 0) : ∃ t : ℕ, 0 < t ∧ Nat.Prime (4 * 700 ^ 2 * t ^ 2 + 1) :=
  ⟨8, by norm_num, (lucas_prime 125440001 3 [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 5, 5, 5, 5, 7, 7] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩) (by decide))⟩

private theorem block_551_575 (c : ℕ) (hlo : 551 ≤ c) (hhi : c ≤ 575) (h0 : c % 2 = 0) :
    ∃ t : ℕ, 0 < t ∧ Nat.Prime (4 * c ^ 2 * t ^ 2 + 1) := by
  interval_cases c
  · exact exists_551 h0
  · exact exists_552 h0
  · exact exists_553 h0
  · exact exists_554 h0
  · exact exists_555 h0
  · exact exists_556 h0
  · exact exists_557 h0
  · exact exists_558 h0
  · exact exists_559 h0
  · exact exists_560 h0
  · exact exists_561 h0
  · exact exists_562 h0
  · exact exists_563 h0
  · exact exists_564 h0
  · exact exists_565 h0
  · exact exists_566 h0
  · exact exists_567 h0
  · exact exists_568 h0
  · exact exists_569 h0
  · exact exists_570 h0
  · exact exists_571 h0
  · exact exists_572 h0
  · exact exists_573 h0
  · exact exists_574 h0
  · exact exists_575 h0
private theorem block_576_600 (c : ℕ) (hlo : 576 ≤ c) (hhi : c ≤ 600) (h0 : c % 2 = 0) :
    ∃ t : ℕ, 0 < t ∧ Nat.Prime (4 * c ^ 2 * t ^ 2 + 1) := by
  interval_cases c
  · exact exists_576 h0
  · exact exists_577 h0
  · exact exists_578 h0
  · exact exists_579 h0
  · exact exists_580 h0
  · exact exists_581 h0
  · exact exists_582 h0
  · exact exists_583 h0
  · exact exists_584 h0
  · exact exists_585 h0
  · exact exists_586 h0
  · exact exists_587 h0
  · exact exists_588 h0
  · exact exists_589 h0
  · exact exists_590 h0
  · exact exists_591 h0
  · exact exists_592 h0
  · exact exists_593 h0
  · exact exists_594 h0
  · exact exists_595 h0
  · exact exists_596 h0
  · exact exists_597 h0
  · exact exists_598 h0
  · exact exists_599 h0
  · exact exists_600 h0
private theorem block_601_625 (c : ℕ) (hlo : 601 ≤ c) (hhi : c ≤ 625) (h0 : c % 2 = 0) :
    ∃ t : ℕ, 0 < t ∧ Nat.Prime (4 * c ^ 2 * t ^ 2 + 1) := by
  interval_cases c
  · exact exists_601 h0
  · exact exists_602 h0
  · exact exists_603 h0
  · exact exists_604 h0
  · exact exists_605 h0
  · exact exists_606 h0
  · exact exists_607 h0
  · exact exists_608 h0
  · exact exists_609 h0
  · exact exists_610 h0
  · exact exists_611 h0
  · exact exists_612 h0
  · exact exists_613 h0
  · exact exists_614 h0
  · exact exists_615 h0
  · exact exists_616 h0
  · exact exists_617 h0
  · exact exists_618 h0
  · exact exists_619 h0
  · exact exists_620 h0
  · exact exists_621 h0
  · exact exists_622 h0
  · exact exists_623 h0
  · exact exists_624 h0
  · exact exists_625 h0
private theorem block_626_650 (c : ℕ) (hlo : 626 ≤ c) (hhi : c ≤ 650) (h0 : c % 2 = 0) :
    ∃ t : ℕ, 0 < t ∧ Nat.Prime (4 * c ^ 2 * t ^ 2 + 1) := by
  interval_cases c
  · exact exists_626 h0
  · exact exists_627 h0
  · exact exists_628 h0
  · exact exists_629 h0
  · exact exists_630 h0
  · exact exists_631 h0
  · exact exists_632 h0
  · exact exists_633 h0
  · exact exists_634 h0
  · exact exists_635 h0
  · exact exists_636 h0
  · exact exists_637 h0
  · exact exists_638 h0
  · exact exists_639 h0
  · exact exists_640 h0
  · exact exists_641 h0
  · exact exists_642 h0
  · exact exists_643 h0
  · exact exists_644 h0
  · exact exists_645 h0
  · exact exists_646 h0
  · exact exists_647 h0
  · exact exists_648 h0
  · exact exists_649 h0
  · exact exists_650 h0
private theorem block_651_675 (c : ℕ) (hlo : 651 ≤ c) (hhi : c ≤ 675) (h0 : c % 2 = 0) :
    ∃ t : ℕ, 0 < t ∧ Nat.Prime (4 * c ^ 2 * t ^ 2 + 1) := by
  interval_cases c
  · exact exists_651 h0
  · exact exists_652 h0
  · exact exists_653 h0
  · exact exists_654 h0
  · exact exists_655 h0
  · exact exists_656 h0
  · exact exists_657 h0
  · exact exists_658 h0
  · exact exists_659 h0
  · exact exists_660 h0
  · exact exists_661 h0
  · exact exists_662 h0
  · exact exists_663 h0
  · exact exists_664 h0
  · exact exists_665 h0
  · exact exists_666 h0
  · exact exists_667 h0
  · exact exists_668 h0
  · exact exists_669 h0
  · exact exists_670 h0
  · exact exists_671 h0
  · exact exists_672 h0
  · exact exists_673 h0
  · exact exists_674 h0
  · exact exists_675 h0
private theorem block_676_700 (c : ℕ) (hlo : 676 ≤ c) (hhi : c ≤ 700) (h0 : c % 2 = 0) :
    ∃ t : ℕ, 0 < t ∧ Nat.Prime (4 * c ^ 2 * t ^ 2 + 1) := by
  interval_cases c
  · exact exists_676 h0
  · exact exists_677 h0
  · exact exists_678 h0
  · exact exists_679 h0
  · exact exists_680 h0
  · exact exists_681 h0
  · exact exists_682 h0
  · exact exists_683 h0
  · exact exists_684 h0
  · exact exists_685 h0
  · exact exists_686 h0
  · exact exists_687 h0
  · exact exists_688 h0
  · exact exists_689 h0
  · exact exists_690 h0
  · exact exists_691 h0
  · exact exists_692 h0
  · exact exists_693 h0
  · exact exists_694 h0
  · exact exists_695 h0
  · exact exists_696 h0
  · exact exists_697 h0
  · exact exists_698 h0
  · exact exists_699 h0
  · exact exists_700 h0

private theorem of_range (c : ℕ) (hlo : 551 ≤ c) (hN : c ≤ 700) (h0 : c % 2 = 0) :
    ∃ t : ℕ, 0 < t ∧ Nat.Prime (4 * c ^ 2 * t ^ 2 + 1) := by
  rcases Nat.lt_or_ge c 576 with h576 | h576
  · exact block_551_575 c hlo (Nat.lt_succ_iff.mp h576) h0
  rcases Nat.lt_or_ge c 601 with h601 | h601
  · exact block_576_600 c h576 (Nat.lt_succ_iff.mp h601) h0
  rcases Nat.lt_or_ge c 626 with h626 | h626
  · exact block_601_625 c h601 (Nat.lt_succ_iff.mp h626) h0
  rcases Nat.lt_or_ge c 651 with h651 | h651
  · exact block_626_650 c h626 (Nat.lt_succ_iff.mp h651) h0
  rcases Nat.lt_or_ge c 676 with h676 | h676
  · exact block_651_675 c h651 (Nat.lt_succ_iff.mp h676) h0
  exact block_676_700 c h676 hN h0

def H1 : Prop := ∀ c : ℕ, 550 < c → c ≤ 700 → c % 2 = 0 → ∃ t : ℕ, 0 < t ∧ Nat.Prime (4 * c ^ 2 * t ^ 2 + 1)

def H2 : Prop := ∀ c : ℕ, 700 < c → c % 2 = 0 → ∃ t : ℕ, 0 < t ∧ Nat.Prime (4 * c ^ 2 * t ^ 2 + 1)

theorem H1_holds : H1 := by
  intro c hlo hhi h0
  have hl : 551 ≤ c := by omega
  exact of_range c hl hhi h0

theorem main : H1 → H2 → OMA.R_oeis_a212275_R1_H1_R1_H2_R1.H2 := by
  intro h1 h2 c hlo a0
  by_cases hle : c ≤ 700
  · exact h1 c hlo hle a0
  · exact h2 c (by omega) a0

end OMA.R_oeis_a212275_R1_H1_R1_H2_R1_H2_R1

import OMAReductions.R_oeis_a155860_R1_H2_R1_H2_R1_H2_R1_H2_R1
import Mathlib

/-! Threshold split for H2 of oeis-a155860.R1.H2.R1.H2.R1.H2.R1.H2.R1 at n = 650 (cases in [501, 650]). -/

namespace OMA.R_oeis_a155860_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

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

private theorem exists_501 (_ : (¬ ∃ a b : ℕ, 3 + 4 * 4 ^ a + 6 * 2 ^ b = 6 * 501 + 1)) : ∃ a b : ℕ, (6 * 501 + 1 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 0, (by norm_num)⟩
private theorem exists_502 (_ : (¬ ∃ a b : ℕ, 3 + 4 * 4 ^ a + 6 * 2 ^ b = 6 * 502 + 1)) : ∃ a b : ℕ, (6 * 502 + 1 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 1, (by norm_num)⟩
private theorem exists_503 (_ : (¬ ∃ a b : ℕ, 3 + 4 * 4 ^ a + 6 * 2 ^ b = 6 * 503 + 1)) : ∃ a b : ℕ, (6 * 503 + 1 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 0, (by norm_num)⟩
private theorem exists_504 (_ : (¬ ∃ a b : ℕ, 3 + 4 * 4 ^ a + 6 * 2 ^ b = 6 * 504 + 1)) : ∃ a b : ℕ, (6 * 504 + 1 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 1, (by norm_num)⟩
private theorem exists_505 (_ : (¬ ∃ a b : ℕ, 3 + 4 * 4 ^ a + 6 * 2 ^ b = 6 * 505 + 1)) : ∃ a b : ℕ, (6 * 505 + 1 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 0, (by norm_num)⟩
private theorem exists_506 (_ : (¬ ∃ a b : ℕ, 3 + 4 * 4 ^ a + 6 * 2 ^ b = 6 * 506 + 1)) : ∃ a b : ℕ, (6 * 506 + 1 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 1, (by norm_num)⟩
private theorem exists_507 (_ : (¬ ∃ a b : ℕ, 3 + 4 * 4 ^ a + 6 * 2 ^ b = 6 * 507 + 1)) : ∃ a b : ℕ, (6 * 507 + 1 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 6, (by norm_num)⟩
private theorem exists_508 (_ : (¬ ∃ a b : ℕ, 3 + 4 * 4 ^ a + 6 * 2 ^ b = 6 * 508 + 1)) : ∃ a b : ℕ, (6 * 508 + 1 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 0, (by norm_num)⟩
private theorem exists_509 (_ : (¬ ∃ a b : ℕ, 3 + 4 * 4 ^ a + 6 * 2 ^ b = 6 * 509 + 1)) : ∃ a b : ℕ, (6 * 509 + 1 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 1, (by norm_num)⟩
private theorem exists_510 (_ : (¬ ∃ a b : ℕ, 3 + 4 * 4 ^ a + 6 * 2 ^ b = 6 * 510 + 1)) : ∃ a b : ℕ, (6 * 510 + 1 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 3, (by norm_num)⟩
private theorem exists_511 (_ : (¬ ∃ a b : ℕ, 3 + 4 * 4 ^ a + 6 * 2 ^ b = 6 * 511 + 1)) : ∃ a b : ℕ, (6 * 511 + 1 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 2, (by norm_num)⟩
private theorem exists_512 (_ : (¬ ∃ a b : ℕ, 3 + 4 * 4 ^ a + 6 * 2 ^ b = 6 * 512 + 1)) : ∃ a b : ℕ, (6 * 512 + 1 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 3, (by norm_num)⟩
private theorem exists_513 (_ : (¬ ∃ a b : ℕ, 3 + 4 * 4 ^ a + 6 * 2 ^ b = 6 * 513 + 1)) : ∃ a b : ℕ, (6 * 513 + 1 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 6, (by norm_num)⟩
private theorem exists_514 (_ : (¬ ∃ a b : ℕ, 3 + 4 * 4 ^ a + 6 * 2 ^ b = 6 * 514 + 1)) : ∃ a b : ℕ, (6 * 514 + 1 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 6, (by norm_num)⟩
private theorem exists_515 (_ : (¬ ∃ a b : ℕ, 3 + 4 * 4 ^ a + 6 * 2 ^ b = 6 * 515 + 1)) : ∃ a b : ℕ, (6 * 515 + 1 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 0, (by norm_num)⟩
private theorem exists_516 (_ : (¬ ∃ a b : ℕ, 3 + 4 * 4 ^ a + 6 * 2 ^ b = 6 * 516 + 1)) : ∃ a b : ℕ, (6 * 516 + 1 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 0, (by norm_num)⟩
private theorem exists_517 (_ : (¬ ∃ a b : ℕ, 3 + 4 * 4 ^ a + 6 * 2 ^ b = 6 * 517 + 1)) : ∃ a b : ℕ, (6 * 517 + 1 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 1, (by norm_num)⟩
private theorem exists_518 (_ : (¬ ∃ a b : ℕ, 3 + 4 * 4 ^ a + 6 * 2 ^ b = 6 * 518 + 1)) : ∃ a b : ℕ, (6 * 518 + 1 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 2, (by norm_num)⟩
private theorem exists_519 (_ : (¬ ∃ a b : ℕ, 3 + 4 * 4 ^ a + 6 * 2 ^ b = 6 * 519 + 1)) : ∃ a b : ℕ, (6 * 519 + 1 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 2, (by norm_num)⟩
private theorem exists_520 (_ : (¬ ∃ a b : ℕ, 3 + 4 * 4 ^ a + 6 * 2 ^ b = 6 * 520 + 1)) : ∃ a b : ℕ, (6 * 520 + 1 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 4, (by norm_num)⟩
private theorem exists_521 (_ : (¬ ∃ a b : ℕ, 3 + 4 * 4 ^ a + 6 * 2 ^ b = 6 * 521 + 1)) : ∃ a b : ℕ, (6 * 521 + 1 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 0, (by norm_num)⟩
private theorem exists_522 (_ : (¬ ∃ a b : ℕ, 3 + 4 * 4 ^ a + 6 * 2 ^ b = 6 * 522 + 1)) : ∃ a b : ℕ, (6 * 522 + 1 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 1, (by norm_num)⟩
private theorem exists_523 (_ : (¬ ∃ a b : ℕ, 3 + 4 * 4 ^ a + 6 * 2 ^ b = 6 * 523 + 1)) : ∃ a b : ℕ, (6 * 523 + 1 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 3, (by norm_num)⟩
private theorem exists_524 (_ : (¬ ∃ a b : ℕ, 3 + 4 * 4 ^ a + 6 * 2 ^ b = 6 * 524 + 1)) : ∃ a b : ℕ, (6 * 524 + 1 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 0, (by norm_num)⟩
private theorem exists_525 (_ : (¬ ∃ a b : ℕ, 3 + 4 * 4 ^ a + 6 * 2 ^ b = 6 * 525 + 1)) : ∃ a b : ℕ, (6 * 525 + 1 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 1, (by norm_num)⟩
private theorem exists_526 (_ : (¬ ∃ a b : ℕ, 3 + 4 * 4 ^ a + 6 * 2 ^ b = 6 * 526 + 1)) : ∃ a b : ℕ, (6 * 526 + 1 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 5, (by norm_num)⟩
private theorem exists_527 (_ : (¬ ∃ a b : ℕ, 3 + 4 * 4 ^ a + 6 * 2 ^ b = 6 * 527 + 1)) : ∃ a b : ℕ, (6 * 527 + 1 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 2, (by norm_num)⟩
private theorem exists_528 (_ : (¬ ∃ a b : ℕ, 3 + 4 * 4 ^ a + 6 * 2 ^ b = 6 * 528 + 1)) : ∃ a b : ℕ, (6 * 528 + 1 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 3, (by norm_num)⟩
private theorem exists_529 (_ : (¬ ∃ a b : ℕ, 3 + 4 * 4 ^ a + 6 * 2 ^ b = 6 * 529 + 1)) : ∃ a b : ℕ, (6 * 529 + 1 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 0, (by norm_num)⟩
private theorem exists_530 (_ : (¬ ∃ a b : ℕ, 3 + 4 * 4 ^ a + 6 * 2 ^ b = 6 * 530 + 1)) : ∃ a b : ℕ, (6 * 530 + 1 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 1, (by norm_num)⟩
private theorem exists_531 (_ : (¬ ∃ a b : ℕ, 3 + 4 * 4 ^ a + 6 * 2 ^ b = 6 * 531 + 1)) : ∃ a b : ℕ, (6 * 531 + 1 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 3, (by norm_num)⟩
private theorem exists_532 (_ : (¬ ∃ a b : ℕ, 3 + 4 * 4 ^ a + 6 * 2 ^ b = 6 * 532 + 1)) : ∃ a b : ℕ, (6 * 532 + 1 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 2, (by norm_num)⟩
private theorem exists_533 (_ : (¬ ∃ a b : ℕ, 3 + 4 * 4 ^ a + 6 * 2 ^ b = 6 * 533 + 1)) : ∃ a b : ℕ, (6 * 533 + 1 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 0, (by norm_num)⟩
private theorem exists_534 (_ : (¬ ∃ a b : ℕ, 3 + 4 * 4 ^ a + 6 * 2 ^ b = 6 * 534 + 1)) : ∃ a b : ℕ, (6 * 534 + 1 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 1, (by norm_num)⟩
private theorem exists_535 (_ : (¬ ∃ a b : ℕ, 3 + 4 * 4 ^ a + 6 * 2 ^ b = 6 * 535 + 1)) : ∃ a b : ℕ, (6 * 535 + 1 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 0, (by norm_num)⟩
private theorem exists_536 (_ : (¬ ∃ a b : ℕ, 3 + 4 * 4 ^ a + 6 * 2 ^ b = 6 * 536 + 1)) : ∃ a b : ℕ, (6 * 536 + 1 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 0, (by norm_num)⟩
private theorem exists_537 (_ : (¬ ∃ a b : ℕ, 3 + 4 * 4 ^ a + 6 * 2 ^ b = 6 * 537 + 1)) : ∃ a b : ℕ, (6 * 537 + 1 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 1, (by norm_num)⟩
private theorem exists_538 (_ : (¬ ∃ a b : ℕ, 3 + 4 * 4 ^ a + 6 * 2 ^ b = 6 * 538 + 1)) : ∃ a b : ℕ, (6 * 538 + 1 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 0, (by norm_num)⟩
private theorem exists_539 (_ : (¬ ∃ a b : ℕ, 3 + 4 * 4 ^ a + 6 * 2 ^ b = 6 * 539 + 1)) : ∃ a b : ℕ, (6 * 539 + 1 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 1, (by norm_num)⟩
private theorem exists_540 (_ : (¬ ∃ a b : ℕ, 3 + 4 * 4 ^ a + 6 * 2 ^ b = 6 * 540 + 1)) : ∃ a b : ℕ, (6 * 540 + 1 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 3, (by norm_num)⟩
private theorem exists_541 (_ : (¬ ∃ a b : ℕ, 3 + 4 * 4 ^ a + 6 * 2 ^ b = 6 * 541 + 1)) : ∃ a b : ℕ, (6 * 541 + 1 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 2, (by norm_num)⟩
private theorem exists_542 (_ : (¬ ∃ a b : ℕ, 3 + 4 * 4 ^ a + 6 * 2 ^ b = 6 * 542 + 1)) : ∃ a b : ℕ, (6 * 542 + 1 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 3, (by norm_num)⟩
private theorem exists_543 (_ : (¬ ∃ a b : ℕ, 3 + 4 * 4 ^ a + 6 * 2 ^ b = 6 * 543 + 1)) : ∃ a b : ℕ, (6 * 543 + 1 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 0, (by norm_num)⟩
private theorem exists_544 (_ : (¬ ∃ a b : ℕ, 3 + 4 * 4 ^ a + 6 * 2 ^ b = 6 * 544 + 1)) : ∃ a b : ℕ, (6 * 544 + 1 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 0, (by norm_num)⟩
private theorem exists_545 (_ : (¬ ∃ a b : ℕ, 3 + 4 * 4 ^ a + 6 * 2 ^ b = 6 * 545 + 1)) : ∃ a b : ℕ, (6 * 545 + 1 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 1, (by norm_num)⟩
private theorem exists_546 (_ : (¬ ∃ a b : ℕ, 3 + 4 * 4 ^ a + 6 * 2 ^ b = 6 * 546 + 1)) : ∃ a b : ℕ, (6 * 546 + 1 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 2, (by norm_num)⟩
private theorem exists_547 (_ : (¬ ∃ a b : ℕ, 3 + 4 * 4 ^ a + 6 * 2 ^ b = 6 * 547 + 1)) : ∃ a b : ℕ, (6 * 547 + 1 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 2, (by norm_num)⟩
private theorem exists_548 (_ : (¬ ∃ a b : ℕ, 3 + 4 * 4 ^ a + 6 * 2 ^ b = 6 * 548 + 1)) : ∃ a b : ℕ, (6 * 548 + 1 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 4, (by norm_num)⟩
private theorem exists_549 (_ : (¬ ∃ a b : ℕ, 3 + 4 * 4 ^ a + 6 * 2 ^ b = 6 * 549 + 1)) : ∃ a b : ℕ, (6 * 549 + 1 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 6, (by norm_num)⟩
private theorem exists_550 (_ : (¬ ∃ a b : ℕ, 3 + 4 * 4 ^ a + 6 * 2 ^ b = 6 * 550 + 1)) : ∃ a b : ℕ, (6 * 550 + 1 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 3, (by norm_num)⟩
private theorem exists_551 (_ : (¬ ∃ a b : ℕ, 3 + 4 * 4 ^ a + 6 * 2 ^ b = 6 * 551 + 1)) : ∃ a b : ℕ, (6 * 551 + 1 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 0, (by norm_num)⟩
private theorem exists_552 (_ : (¬ ∃ a b : ℕ, 3 + 4 * 4 ^ a + 6 * 2 ^ b = 6 * 552 + 1)) : ∃ a b : ℕ, (6 * 552 + 1 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 1, (by norm_num)⟩
private theorem exists_553 (_ : (¬ ∃ a b : ℕ, 3 + 4 * 4 ^ a + 6 * 2 ^ b = 6 * 553 + 1)) : ∃ a b : ℕ, (6 * 553 + 1 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 4, (by norm_num)⟩
private theorem exists_554 (_ : (¬ ∃ a b : ℕ, 3 + 4 * 4 ^ a + 6 * 2 ^ b = 6 * 554 + 1)) : ∃ a b : ℕ, (6 * 554 + 1 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 2, (by norm_num)⟩
private theorem exists_555 (_ : (¬ ∃ a b : ℕ, 3 + 4 * 4 ^ a + 6 * 2 ^ b = 6 * 555 + 1)) : ∃ a b : ℕ, (6 * 555 + 1 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 0, (by norm_num)⟩
private theorem exists_556 (_ : (¬ ∃ a b : ℕ, 3 + 4 * 4 ^ a + 6 * 2 ^ b = 6 * 556 + 1)) : ∃ a b : ℕ, (6 * 556 + 1 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 0, (by norm_num)⟩
private theorem exists_557 (_ : (¬ ∃ a b : ℕ, 3 + 4 * 4 ^ a + 6 * 2 ^ b = 6 * 557 + 1)) : ∃ a b : ℕ, (6 * 557 + 1 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 1, (by norm_num)⟩
private theorem exists_558 (_ : (¬ ∃ a b : ℕ, 3 + 4 * 4 ^ a + 6 * 2 ^ b = 6 * 558 + 1)) : ∃ a b : ℕ, (6 * 558 + 1 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 2, (by norm_num)⟩
private theorem exists_559 (_ : (¬ ∃ a b : ℕ, 3 + 4 * 4 ^ a + 6 * 2 ^ b = 6 * 559 + 1)) : ∃ a b : ℕ, (6 * 559 + 1 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 0, (by norm_num)⟩
private theorem exists_560 (_ : (¬ ∃ a b : ℕ, 3 + 4 * 4 ^ a + 6 * 2 ^ b = 6 * 560 + 1)) : ∃ a b : ℕ, (6 * 560 + 1 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 1, (by norm_num)⟩
private theorem exists_561 (_ : (¬ ∃ a b : ℕ, 3 + 4 * 4 ^ a + 6 * 2 ^ b = 6 * 561 + 1)) : ∃ a b : ℕ, (6 * 561 + 1 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 0, (by norm_num)⟩
private theorem exists_562 (_ : (¬ ∃ a b : ℕ, 3 + 4 * 4 ^ a + 6 * 2 ^ b = 6 * 562 + 1)) : ∃ a b : ℕ, (6 * 562 + 1 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 1, (by norm_num)⟩
private theorem exists_563 (_ : (¬ ∃ a b : ℕ, 3 + 4 * 4 ^ a + 6 * 2 ^ b = 6 * 563 + 1)) : ∃ a b : ℕ, (6 * 563 + 1 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 0, (by norm_num)⟩
private theorem exists_564 (_ : (¬ ∃ a b : ℕ, 3 + 4 * 4 ^ a + 6 * 2 ^ b = 6 * 564 + 1)) : ∃ a b : ℕ, (6 * 564 + 1 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 1, (by norm_num)⟩
private theorem exists_565 (_ : (¬ ∃ a b : ℕ, 3 + 4 * 4 ^ a + 6 * 2 ^ b = 6 * 565 + 1)) : ∃ a b : ℕ, (6 * 565 + 1 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 7, (by norm_num)⟩
private theorem exists_566 (_ : (¬ ∃ a b : ℕ, 3 + 4 * 4 ^ a + 6 * 2 ^ b = 6 * 566 + 1)) : ∃ a b : ℕ, (6 * 566 + 1 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 0, (by norm_num)⟩
private theorem exists_567 (_ : (¬ ∃ a b : ℕ, 3 + 4 * 4 ^ a + 6 * 2 ^ b = 6 * 567 + 1)) : ∃ a b : ℕ, (6 * 567 + 1 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 1, (by norm_num)⟩
private theorem exists_568 (_ : (¬ ∃ a b : ℕ, 3 + 4 * 4 ^ a + 6 * 2 ^ b = 6 * 568 + 1)) : ∃ a b : ℕ, (6 * 568 + 1 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 3, (by norm_num)⟩
private theorem exists_569 (_ : (¬ ∃ a b : ℕ, 3 + 4 * 4 ^ a + 6 * 2 ^ b = 6 * 569 + 1)) : ∃ a b : ℕ, (6 * 569 + 1 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 0, (by norm_num)⟩
private theorem exists_570 (_ : (¬ ∃ a b : ℕ, 3 + 4 * 4 ^ a + 6 * 2 ^ b = 6 * 570 + 1)) : ∃ a b : ℕ, (6 * 570 + 1 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 0, (by norm_num)⟩
private theorem exists_571 (_ : (¬ ∃ a b : ℕ, 3 + 4 * 4 ^ a + 6 * 2 ^ b = 6 * 571 + 1)) : ∃ a b : ℕ, (6 * 571 + 1 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 1, (by norm_num)⟩
private theorem exists_572 (_ : (¬ ∃ a b : ℕ, 3 + 4 * 4 ^ a + 6 * 2 ^ b = 6 * 572 + 1)) : ∃ a b : ℕ, (6 * 572 + 1 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 2, (by norm_num)⟩
private theorem exists_573 (_ : (¬ ∃ a b : ℕ, 3 + 4 * 4 ^ a + 6 * 2 ^ b = 6 * 573 + 1)) : ∃ a b : ℕ, (6 * 573 + 1 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 2, (by norm_num)⟩
private theorem exists_574 (_ : (¬ ∃ a b : ℕ, 3 + 4 * 4 ^ a + 6 * 2 ^ b = 6 * 574 + 1)) : ∃ a b : ℕ, (6 * 574 + 1 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 4, (by norm_num)⟩
private theorem exists_575 (_ : (¬ ∃ a b : ℕ, 3 + 4 * 4 ^ a + 6 * 2 ^ b = 6 * 575 + 1)) : ∃ a b : ℕ, (6 * 575 + 1 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 5, (by norm_num)⟩
private theorem exists_576 (_ : (¬ ∃ a b : ℕ, 3 + 4 * 4 ^ a + 6 * 2 ^ b = 6 * 576 + 1)) : ∃ a b : ℕ, (6 * 576 + 1 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 0, (by norm_num)⟩
private theorem exists_577 (_ : (¬ ∃ a b : ℕ, 3 + 4 * 4 ^ a + 6 * 2 ^ b = 6 * 577 + 1)) : ∃ a b : ℕ, (6 * 577 + 1 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 1, (by norm_num)⟩
private theorem exists_578 (_ : (¬ ∃ a b : ℕ, 3 + 4 * 4 ^ a + 6 * 2 ^ b = 6 * 578 + 1)) : ∃ a b : ℕ, (6 * 578 + 1 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 0, (by norm_num)⟩
private theorem exists_579 (_ : (¬ ∃ a b : ℕ, 3 + 4 * 4 ^ a + 6 * 2 ^ b = 6 * 579 + 1)) : ∃ a b : ℕ, (6 * 579 + 1 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 0, (by norm_num)⟩
private theorem exists_580 (_ : (¬ ∃ a b : ℕ, 3 + 4 * 4 ^ a + 6 * 2 ^ b = 6 * 580 + 1)) : ∃ a b : ℕ, (6 * 580 + 1 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 1, (by norm_num)⟩
private theorem exists_581 (_ : (¬ ∃ a b : ℕ, 3 + 4 * 4 ^ a + 6 * 2 ^ b = 6 * 581 + 1)) : ∃ a b : ℕ, (6 * 581 + 1 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 2, (by norm_num)⟩
private theorem exists_582 (_ : (¬ ∃ a b : ℕ, 3 + 4 * 4 ^ a + 6 * 2 ^ b = 6 * 582 + 1)) : ∃ a b : ℕ, (6 * 582 + 1 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 2, (by norm_num)⟩
private theorem exists_583 (_ : (¬ ∃ a b : ℕ, 3 + 4 * 4 ^ a + 6 * 2 ^ b = 6 * 583 + 1)) : ∃ a b : ℕ, (6 * 583 + 1 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 0, (by norm_num)⟩
private theorem exists_584 (_ : (¬ ∃ a b : ℕ, 3 + 4 * 4 ^ a + 6 * 2 ^ b = 6 * 584 + 1)) : ∃ a b : ℕ, (6 * 584 + 1 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 1, (by norm_num)⟩
private theorem exists_585 (_ : (¬ ∃ a b : ℕ, 3 + 4 * 4 ^ a + 6 * 2 ^ b = 6 * 585 + 1)) : ∃ a b : ℕ, (6 * 585 + 1 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 3, (by norm_num)⟩
private theorem exists_586 (_ : (¬ ∃ a b : ℕ, 3 + 4 * 4 ^ a + 6 * 2 ^ b = 6 * 586 + 1)) : ∃ a b : ℕ, (6 * 586 + 1 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 2, (by norm_num)⟩
private theorem exists_587 (_ : (¬ ∃ a b : ℕ, 3 + 4 * 4 ^ a + 6 * 2 ^ b = 6 * 587 + 1)) : ∃ a b : ℕ, (6 * 587 + 1 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 5, (by norm_num)⟩
private theorem exists_588 (_ : (¬ ∃ a b : ℕ, 3 + 4 * 4 ^ a + 6 * 2 ^ b = 6 * 588 + 1)) : ∃ a b : ℕ, (6 * 588 + 1 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨1, 5, (by norm_num)⟩
private theorem exists_589 (_ : (¬ ∃ a b : ℕ, 3 + 4 * 4 ^ a + 6 * 2 ^ b = 6 * 589 + 1)) : ∃ a b : ℕ, (6 * 589 + 1 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 0, (by norm_num)⟩
private theorem exists_590 (_ : (¬ ∃ a b : ℕ, 3 + 4 * 4 ^ a + 6 * 2 ^ b = 6 * 590 + 1)) : ∃ a b : ℕ, (6 * 590 + 1 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 0, (by norm_num)⟩
private theorem exists_591 (_ : (¬ ∃ a b : ℕ, 3 + 4 * 4 ^ a + 6 * 2 ^ b = 6 * 591 + 1)) : ∃ a b : ℕ, (6 * 591 + 1 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 0, (by norm_num)⟩
private theorem exists_592 (_ : (¬ ∃ a b : ℕ, 3 + 4 * 4 ^ a + 6 * 2 ^ b = 6 * 592 + 1)) : ∃ a b : ℕ, (6 * 592 + 1 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 1, (by norm_num)⟩
private theorem exists_593 (_ : (¬ ∃ a b : ℕ, 3 + 4 * 4 ^ a + 6 * 2 ^ b = 6 * 593 + 1)) : ∃ a b : ℕ, (6 * 593 + 1 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 2, (by norm_num)⟩
private theorem exists_594 (_ : (¬ ∃ a b : ℕ, 3 + 4 * 4 ^ a + 6 * 2 ^ b = 6 * 594 + 1)) : ∃ a b : ℕ, (6 * 594 + 1 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 0, (by norm_num)⟩
private theorem exists_595 (_ : (¬ ∃ a b : ℕ, 3 + 4 * 4 ^ a + 6 * 2 ^ b = 6 * 595 + 1)) : ∃ a b : ℕ, (6 * 595 + 1 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 1, (by norm_num)⟩
private theorem exists_596 (_ : (¬ ∃ a b : ℕ, 3 + 4 * 4 ^ a + 6 * 2 ^ b = 6 * 596 + 1)) : ∃ a b : ℕ, (6 * 596 + 1 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 3, (by norm_num)⟩
private theorem exists_597 (_ : (¬ ∃ a b : ℕ, 3 + 4 * 4 ^ a + 6 * 2 ^ b = 6 * 597 + 1)) : ∃ a b : ℕ, (6 * 597 + 1 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 2, (by norm_num)⟩
private theorem exists_598 (_ : (¬ ∃ a b : ℕ, 3 + 4 * 4 ^ a + 6 * 2 ^ b = 6 * 598 + 1)) : ∃ a b : ℕ, (6 * 598 + 1 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 0, (by norm_num)⟩
private theorem exists_599 (_ : (¬ ∃ a b : ℕ, 3 + 4 * 4 ^ a + 6 * 2 ^ b = 6 * 599 + 1)) : ∃ a b : ℕ, (6 * 599 + 1 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 1, (by norm_num)⟩
private theorem exists_600 (_ : (¬ ∃ a b : ℕ, 3 + 4 * 4 ^ a + 6 * 2 ^ b = 6 * 600 + 1)) : ∃ a b : ℕ, (6 * 600 + 1 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 0, (by norm_num)⟩
private theorem exists_601 (_ : (¬ ∃ a b : ℕ, 3 + 4 * 4 ^ a + 6 * 2 ^ b = 6 * 601 + 1)) : ∃ a b : ℕ, (6 * 601 + 1 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 1, (by norm_num)⟩
private theorem exists_602 (_ : (¬ ∃ a b : ℕ, 3 + 4 * 4 ^ a + 6 * 2 ^ b = 6 * 602 + 1)) : ∃ a b : ℕ, (6 * 602 + 1 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 7, (by norm_num)⟩
private theorem exists_603 (_ : (¬ ∃ a b : ℕ, 3 + 4 * 4 ^ a + 6 * 2 ^ b = 6 * 603 + 1)) : ∃ a b : ℕ, (6 * 603 + 1 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 2, (by norm_num)⟩
private theorem exists_604 (_ : (¬ ∃ a b : ℕ, 3 + 4 * 4 ^ a + 6 * 2 ^ b = 6 * 604 + 1)) : ∃ a b : ℕ, (6 * 604 + 1 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 0, (by norm_num)⟩
private theorem exists_605 (_ : (¬ ∃ a b : ℕ, 3 + 4 * 4 ^ a + 6 * 2 ^ b = 6 * 605 + 1)) : ∃ a b : ℕ, (6 * 605 + 1 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 0, (by norm_num)⟩
private theorem exists_606 (_ : (¬ ∃ a b : ℕ, 3 + 4 * 4 ^ a + 6 * 2 ^ b = 6 * 606 + 1)) : ∃ a b : ℕ, (6 * 606 + 1 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 1, (by norm_num)⟩
private theorem exists_607 (_ : (¬ ∃ a b : ℕ, 3 + 4 * 4 ^ a + 6 * 2 ^ b = 6 * 607 + 1)) : ∃ a b : ℕ, (6 * 607 + 1 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 2, (by norm_num)⟩
private theorem exists_608 (_ : (¬ ∃ a b : ℕ, 3 + 4 * 4 ^ a + 6 * 2 ^ b = 6 * 608 + 1)) : ∃ a b : ℕ, (6 * 608 + 1 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 2, (by norm_num)⟩
private theorem exists_609 (_ : (¬ ∃ a b : ℕ, 3 + 4 * 4 ^ a + 6 * 2 ^ b = 6 * 609 + 1)) : ∃ a b : ℕ, (6 * 609 + 1 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 4, (by norm_num)⟩
private theorem exists_610 (_ : (¬ ∃ a b : ℕ, 3 + 4 * 4 ^ a + 6 * 2 ^ b = 6 * 610 + 1)) : ∃ a b : ℕ, (6 * 610 + 1 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 5, (by norm_num)⟩
private theorem exists_611 (_ : (¬ ∃ a b : ℕ, 3 + 4 * 4 ^ a + 6 * 2 ^ b = 6 * 611 + 1)) : ∃ a b : ℕ, (6 * 611 + 1 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 0, (by norm_num)⟩
private theorem exists_612 (_ : (¬ ∃ a b : ℕ, 3 + 4 * 4 ^ a + 6 * 2 ^ b = 6 * 612 + 1)) : ∃ a b : ℕ, (6 * 612 + 1 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 1, (by norm_num)⟩
private theorem exists_613 (_ : (¬ ∃ a b : ℕ, 3 + 4 * 4 ^ a + 6 * 2 ^ b = 6 * 613 + 1)) : ∃ a b : ℕ, (6 * 613 + 1 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 0, (by norm_num)⟩
private theorem exists_614 (_ : (¬ ∃ a b : ℕ, 3 + 4 * 4 ^ a + 6 * 2 ^ b = 6 * 614 + 1)) : ∃ a b : ℕ, (6 * 614 + 1 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 0, (by norm_num)⟩
private theorem exists_615 (_ : (¬ ∃ a b : ℕ, 3 + 4 * 4 ^ a + 6 * 2 ^ b = 6 * 615 + 1)) : ∃ a b : ℕ, (6 * 615 + 1 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 1, (by norm_num)⟩
private theorem exists_616 (_ : (¬ ∃ a b : ℕ, 3 + 4 * 4 ^ a + 6 * 2 ^ b = 6 * 616 + 1)) : ∃ a b : ℕ, (6 * 616 + 1 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 2, (by norm_num)⟩
private theorem exists_617 (_ : (¬ ∃ a b : ℕ, 3 + 4 * 4 ^ a + 6 * 2 ^ b = 6 * 617 + 1)) : ∃ a b : ℕ, (6 * 617 + 1 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 2, (by norm_num)⟩
private theorem exists_618 (_ : (¬ ∃ a b : ℕ, 3 + 4 * 4 ^ a + 6 * 2 ^ b = 6 * 618 + 1)) : ∃ a b : ℕ, (6 * 618 + 1 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 0, (by norm_num)⟩
private theorem exists_619 (_ : (¬ ∃ a b : ℕ, 3 + 4 * 4 ^ a + 6 * 2 ^ b = 6 * 619 + 1)) : ∃ a b : ℕ, (6 * 619 + 1 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 1, (by norm_num)⟩
private theorem exists_620 (_ : (¬ ∃ a b : ℕ, 3 + 4 * 4 ^ a + 6 * 2 ^ b = 6 * 620 + 1)) : ∃ a b : ℕ, (6 * 620 + 1 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 3, (by norm_num)⟩
private theorem exists_621 (_ : (¬ ∃ a b : ℕ, 3 + 4 * 4 ^ a + 6 * 2 ^ b = 6 * 621 + 1)) : ∃ a b : ℕ, (6 * 621 + 1 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 0, (by norm_num)⟩
private theorem exists_622 (_ : (¬ ∃ a b : ℕ, 3 + 4 * 4 ^ a + 6 * 2 ^ b = 6 * 622 + 1)) : ∃ a b : ℕ, (6 * 622 + 1 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 1, (by norm_num)⟩
private theorem exists_623 (_ : (¬ ∃ a b : ℕ, 3 + 4 * 4 ^ a + 6 * 2 ^ b = 6 * 623 + 1)) : ∃ a b : ℕ, (6 * 623 + 1 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 7, (by norm_num)⟩
private theorem exists_624 (_ : (¬ ∃ a b : ℕ, 3 + 4 * 4 ^ a + 6 * 2 ^ b = 6 * 624 + 1)) : ∃ a b : ℕ, (6 * 624 + 1 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 2, (by norm_num)⟩
private theorem exists_625 (_ : (¬ ∃ a b : ℕ, 3 + 4 * 4 ^ a + 6 * 2 ^ b = 6 * 625 + 1)) : ∃ a b : ℕ, (6 * 625 + 1 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 3, (by norm_num)⟩
private theorem exists_626 (_ : (¬ ∃ a b : ℕ, 3 + 4 * 4 ^ a + 6 * 2 ^ b = 6 * 626 + 1)) : ∃ a b : ℕ, (6 * 626 + 1 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 4, (by norm_num)⟩
private theorem exists_627 (_ : (¬ ∃ a b : ℕ, 3 + 4 * 4 ^ a + 6 * 2 ^ b = 6 * 627 + 1)) : ∃ a b : ℕ, (6 * 627 + 1 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨1, 4, (by norm_num)⟩
private theorem exists_628 (_ : (¬ ∃ a b : ℕ, 3 + 4 * 4 ^ a + 6 * 2 ^ b = 6 * 628 + 1)) : ∃ a b : ℕ, (6 * 628 + 1 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 0, (by norm_num)⟩
private theorem exists_629 (_ : (¬ ∃ a b : ℕ, 3 + 4 * 4 ^ a + 6 * 2 ^ b = 6 * 629 + 1)) : ∃ a b : ℕ, (6 * 629 + 1 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 0, (by norm_num)⟩
private theorem exists_630 (_ : (¬ ∃ a b : ℕ, 3 + 4 * 4 ^ a + 6 * 2 ^ b = 6 * 630 + 1)) : ∃ a b : ℕ, (6 * 630 + 1 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 1, (by norm_num)⟩
private theorem exists_631 (_ : (¬ ∃ a b : ℕ, 3 + 4 * 4 ^ a + 6 * 2 ^ b = 6 * 631 + 1)) : ∃ a b : ℕ, (6 * 631 + 1 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 0, (by norm_num)⟩
private theorem exists_632 (_ : (¬ ∃ a b : ℕ, 3 + 4 * 4 ^ a + 6 * 2 ^ b = 6 * 632 + 1)) : ∃ a b : ℕ, (6 * 632 + 1 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 1, (by norm_num)⟩
private theorem exists_633 (_ : (¬ ∃ a b : ℕ, 3 + 4 * 4 ^ a + 6 * 2 ^ b = 6 * 633 + 1)) : ∃ a b : ℕ, (6 * 633 + 1 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 4, (by norm_num)⟩
private theorem exists_634 (_ : (¬ ∃ a b : ℕ, 3 + 4 * 4 ^ a + 6 * 2 ^ b = 6 * 634 + 1)) : ∃ a b : ℕ, (6 * 634 + 1 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 0, (by norm_num)⟩
private theorem exists_635 (_ : (¬ ∃ a b : ℕ, 3 + 4 * 4 ^ a + 6 * 2 ^ b = 6 * 635 + 1)) : ∃ a b : ℕ, (6 * 635 + 1 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 0, (by norm_num)⟩
private theorem exists_636 (_ : (¬ ∃ a b : ℕ, 3 + 4 * 4 ^ a + 6 * 2 ^ b = 6 * 636 + 1)) : ∃ a b : ℕ, (6 * 636 + 1 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 1, (by norm_num)⟩
private theorem exists_637 (_ : (¬ ∃ a b : ℕ, 3 + 4 * 4 ^ a + 6 * 2 ^ b = 6 * 637 + 1)) : ∃ a b : ℕ, (6 * 637 + 1 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 2, (by norm_num)⟩
private theorem exists_638 (_ : (¬ ∃ a b : ℕ, 3 + 4 * 4 ^ a + 6 * 2 ^ b = 6 * 638 + 1)) : ∃ a b : ℕ, (6 * 638 + 1 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 0, (by norm_num)⟩
private theorem exists_639 (_ : (¬ ∃ a b : ℕ, 3 + 4 * 4 ^ a + 6 * 2 ^ b = 6 * 639 + 1)) : ∃ a b : ℕ, (6 * 639 + 1 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 1, (by norm_num)⟩
private theorem exists_640 (_ : (¬ ∃ a b : ℕ, 3 + 4 * 4 ^ a + 6 * 2 ^ b = 6 * 640 + 1)) : ∃ a b : ℕ, (6 * 640 + 1 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 0, (by norm_num)⟩
private theorem exists_641 (_ : (¬ ∃ a b : ℕ, 3 + 4 * 4 ^ a + 6 * 2 ^ b = 6 * 641 + 1)) : ∃ a b : ℕ, (6 * 641 + 1 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 1, (by norm_num)⟩
private theorem exists_642 (_ : (¬ ∃ a b : ℕ, 3 + 4 * 4 ^ a + 6 * 2 ^ b = 6 * 642 + 1)) : ∃ a b : ℕ, (6 * 642 + 1 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 3, (by norm_num)⟩
private theorem exists_643 (_ : (¬ ∃ a b : ℕ, 3 + 4 * 4 ^ a + 6 * 2 ^ b = 6 * 643 + 1)) : ∃ a b : ℕ, (6 * 643 + 1 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 0, (by norm_num)⟩
private theorem exists_644 (_ : (¬ ∃ a b : ℕ, 3 + 4 * 4 ^ a + 6 * 2 ^ b = 6 * 644 + 1)) : ∃ a b : ℕ, (6 * 644 + 1 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 1, (by norm_num)⟩
private theorem exists_645 (_ : (¬ ∃ a b : ℕ, 3 + 4 * 4 ^ a + 6 * 2 ^ b = 6 * 645 + 1)) : ∃ a b : ℕ, (6 * 645 + 1 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 0, (by norm_num)⟩
private theorem exists_646 (_ : (¬ ∃ a b : ℕ, 3 + 4 * 4 ^ a + 6 * 2 ^ b = 6 * 646 + 1)) : ∃ a b : ℕ, (6 * 646 + 1 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 1, (by norm_num)⟩
private theorem exists_647 (_ : (¬ ∃ a b : ℕ, 3 + 4 * 4 ^ a + 6 * 2 ^ b = 6 * 647 + 1)) : ∃ a b : ℕ, (6 * 647 + 1 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 3, (by norm_num)⟩
private theorem exists_648 (_ : (¬ ∃ a b : ℕ, 3 + 4 * 4 ^ a + 6 * 2 ^ b = 6 * 648 + 1)) : ∃ a b : ℕ, (6 * 648 + 1 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 0, (by norm_num)⟩
private theorem exists_649 (_ : (¬ ∃ a b : ℕ, 3 + 4 * 4 ^ a + 6 * 2 ^ b = 6 * 649 + 1)) : ∃ a b : ℕ, (6 * 649 + 1 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 1, (by norm_num)⟩
private theorem exists_650 (_ : (¬ ∃ a b : ℕ, 3 + 4 * 4 ^ a + 6 * 2 ^ b = 6 * 650 + 1)) : ∃ a b : ℕ, (6 * 650 + 1 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 3, (by norm_num)⟩

private theorem block_501_525 (n : ℕ) (hlo : 501 ≤ n) (hhi : n ≤ 525) (h0 : ¬ ∃ a b : ℕ, 3 + 4 * 4 ^ a + 6 * 2 ^ b = 6 * n + 1) :
    ∃ a b : ℕ, (6 * n + 1 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime := by
  interval_cases n
  · exact exists_501 h0
  · exact exists_502 h0
  · exact exists_503 h0
  · exact exists_504 h0
  · exact exists_505 h0
  · exact exists_506 h0
  · exact exists_507 h0
  · exact exists_508 h0
  · exact exists_509 h0
  · exact exists_510 h0
  · exact exists_511 h0
  · exact exists_512 h0
  · exact exists_513 h0
  · exact exists_514 h0
  · exact exists_515 h0
  · exact exists_516 h0
  · exact exists_517 h0
  · exact exists_518 h0
  · exact exists_519 h0
  · exact exists_520 h0
  · exact exists_521 h0
  · exact exists_522 h0
  · exact exists_523 h0
  · exact exists_524 h0
  · exact exists_525 h0
private theorem block_526_550 (n : ℕ) (hlo : 526 ≤ n) (hhi : n ≤ 550) (h0 : ¬ ∃ a b : ℕ, 3 + 4 * 4 ^ a + 6 * 2 ^ b = 6 * n + 1) :
    ∃ a b : ℕ, (6 * n + 1 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime := by
  interval_cases n
  · exact exists_526 h0
  · exact exists_527 h0
  · exact exists_528 h0
  · exact exists_529 h0
  · exact exists_530 h0
  · exact exists_531 h0
  · exact exists_532 h0
  · exact exists_533 h0
  · exact exists_534 h0
  · exact exists_535 h0
  · exact exists_536 h0
  · exact exists_537 h0
  · exact exists_538 h0
  · exact exists_539 h0
  · exact exists_540 h0
  · exact exists_541 h0
  · exact exists_542 h0
  · exact exists_543 h0
  · exact exists_544 h0
  · exact exists_545 h0
  · exact exists_546 h0
  · exact exists_547 h0
  · exact exists_548 h0
  · exact exists_549 h0
  · exact exists_550 h0
private theorem block_551_575 (n : ℕ) (hlo : 551 ≤ n) (hhi : n ≤ 575) (h0 : ¬ ∃ a b : ℕ, 3 + 4 * 4 ^ a + 6 * 2 ^ b = 6 * n + 1) :
    ∃ a b : ℕ, (6 * n + 1 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime := by
  interval_cases n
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
private theorem block_576_600 (n : ℕ) (hlo : 576 ≤ n) (hhi : n ≤ 600) (h0 : ¬ ∃ a b : ℕ, 3 + 4 * 4 ^ a + 6 * 2 ^ b = 6 * n + 1) :
    ∃ a b : ℕ, (6 * n + 1 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime := by
  interval_cases n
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
private theorem block_601_625 (n : ℕ) (hlo : 601 ≤ n) (hhi : n ≤ 625) (h0 : ¬ ∃ a b : ℕ, 3 + 4 * 4 ^ a + 6 * 2 ^ b = 6 * n + 1) :
    ∃ a b : ℕ, (6 * n + 1 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime := by
  interval_cases n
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
private theorem block_626_650 (n : ℕ) (hlo : 626 ≤ n) (hhi : n ≤ 650) (h0 : ¬ ∃ a b : ℕ, 3 + 4 * 4 ^ a + 6 * 2 ^ b = 6 * n + 1) :
    ∃ a b : ℕ, (6 * n + 1 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime := by
  interval_cases n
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

private theorem of_range (n : ℕ) (hlo : 501 ≤ n) (hN : n ≤ 650) (h0 : ¬ ∃ a b : ℕ, 3 + 4 * 4 ^ a + 6 * 2 ^ b = 6 * n + 1) :
    ∃ a b : ℕ, (6 * n + 1 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime := by
  rcases Nat.lt_or_ge n 526 with h526 | h526
  · exact block_501_525 n hlo (Nat.lt_succ_iff.mp h526) h0
  rcases Nat.lt_or_ge n 551 with h551 | h551
  · exact block_526_550 n h526 (Nat.lt_succ_iff.mp h551) h0
  rcases Nat.lt_or_ge n 576 with h576 | h576
  · exact block_551_575 n h551 (Nat.lt_succ_iff.mp h576) h0
  rcases Nat.lt_or_ge n 601 with h601 | h601
  · exact block_576_600 n h576 (Nat.lt_succ_iff.mp h601) h0
  rcases Nat.lt_or_ge n 626 with h626 | h626
  · exact block_601_625 n h601 (Nat.lt_succ_iff.mp h626) h0
  exact block_626_650 n h626 hN h0

def H1 : Prop := ∀ n : ℕ, 500 < n → n ≤ 650 → (¬ ∃ a b : ℕ, 3 + 4 * 4 ^ a + 6 * 2 ^ b = 6 * n + 1) → ∃ a b : ℕ, (6 * n + 1 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime

def H2 : Prop := ∀ n : ℕ, 650 < n → (¬ ∃ a b : ℕ, 3 + 4 * 4 ^ a + 6 * 2 ^ b = 6 * n + 1) → ∃ a b : ℕ, (6 * n + 1 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime

theorem H1_holds : H1 := by
  intro n hlo hhi h0
  have hl : 501 ≤ n := by omega
  exact of_range n hl hhi h0

theorem main : H1 → H2 → OMA.R_oeis_a155860_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 n hlo a0
  by_cases hle : n ≤ 650
  · exact h1 n hlo hle a0
  · exact h2 n (by omega) a0

end OMA.R_oeis_a155860_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

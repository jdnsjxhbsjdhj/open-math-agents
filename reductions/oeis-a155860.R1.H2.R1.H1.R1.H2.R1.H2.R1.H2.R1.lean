import OMAReductions.R_oeis_a155860_R1_H2_R1_H1_R1_H2_R1_H2_R1
import Mathlib

/-! Threshold split for H2 of oeis-a155860.R1.H2.R1.H1.R1.H2.R1.H2.R1 at n = 650 (cases in [501, 650]). -/

namespace OMA.R_oeis_a155860_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1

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

private theorem exists_501 : ∃ a b : ℕ, (6 * 501 + 3 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime ∨ (6 * 501 + 3 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 0, Or.inl (by norm_num)⟩
private theorem exists_502 : ∃ a b : ℕ, (6 * 502 + 3 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime ∨ (6 * 502 + 3 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 1, Or.inl (by norm_num)⟩
private theorem exists_503 : ∃ a b : ℕ, (6 * 503 + 3 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime ∨ (6 * 503 + 3 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 0, Or.inr (by norm_num)⟩
private theorem exists_504 : ∃ a b : ℕ, (6 * 504 + 3 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime ∨ (6 * 504 + 3 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 0, Or.inl (by norm_num)⟩
private theorem exists_505 : ∃ a b : ℕ, (6 * 505 + 3 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime ∨ (6 * 505 + 3 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 0, Or.inr (by norm_num)⟩
private theorem exists_506 : ∃ a b : ℕ, (6 * 506 + 3 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime ∨ (6 * 506 + 3 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 1, Or.inr (by norm_num)⟩
private theorem exists_507 : ∃ a b : ℕ, (6 * 507 + 3 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime ∨ (6 * 507 + 3 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 0, Or.inl (by norm_num)⟩
private theorem exists_508 : ∃ a b : ℕ, (6 * 508 + 3 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime ∨ (6 * 508 + 3 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 0, Or.inr (by norm_num)⟩
private theorem exists_509 : ∃ a b : ℕ, (6 * 509 + 3 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime ∨ (6 * 509 + 3 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 0, Or.inl (by norm_num)⟩
private theorem exists_510 : ∃ a b : ℕ, (6 * 510 + 3 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime ∨ (6 * 510 + 3 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 1, Or.inl (by norm_num)⟩
private theorem exists_511 : ∃ a b : ℕ, (6 * 511 + 3 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime ∨ (6 * 511 + 3 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 0, Or.inl (by norm_num)⟩
private theorem exists_512 : ∃ a b : ℕ, (6 * 512 + 3 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime ∨ (6 * 512 + 3 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 0, Or.inl (by norm_num)⟩
private theorem exists_513 : ∃ a b : ℕ, (6 * 513 + 3 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime ∨ (6 * 513 + 3 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 1, Or.inl (by norm_num)⟩
private theorem exists_514 : ∃ a b : ℕ, (6 * 514 + 3 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime ∨ (6 * 514 + 3 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 0, Or.inl (by norm_num)⟩
private theorem exists_515 : ∃ a b : ℕ, (6 * 515 + 3 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime ∨ (6 * 515 + 3 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 0, Or.inr (by norm_num)⟩
private theorem exists_516 : ∃ a b : ℕ, (6 * 516 + 3 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime ∨ (6 * 516 + 3 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 0, Or.inr (by norm_num)⟩
private theorem exists_517 : ∃ a b : ℕ, (6 * 517 + 3 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime ∨ (6 * 517 + 3 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 1, Or.inr (by norm_num)⟩
private theorem exists_518 : ∃ a b : ℕ, (6 * 518 + 3 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime ∨ (6 * 518 + 3 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 2, Or.inr (by norm_num)⟩
private theorem exists_519 : ∃ a b : ℕ, (6 * 519 + 3 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime ∨ (6 * 519 + 3 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 0, Or.inl (by norm_num)⟩
private theorem exists_520 : ∃ a b : ℕ, (6 * 520 + 3 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime ∨ (6 * 520 + 3 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 1, Or.inl (by norm_num)⟩
private theorem exists_521 : ∃ a b : ℕ, (6 * 521 + 3 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime ∨ (6 * 521 + 3 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 0, Or.inl (by norm_num)⟩
private theorem exists_522 : ∃ a b : ℕ, (6 * 522 + 3 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime ∨ (6 * 522 + 3 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 1, Or.inl (by norm_num)⟩
private theorem exists_523 : ∃ a b : ℕ, (6 * 523 + 3 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime ∨ (6 * 523 + 3 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 3, Or.inr (by norm_num)⟩
private theorem exists_524 : ∃ a b : ℕ, (6 * 524 + 3 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime ∨ (6 * 524 + 3 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 0, Or.inr (by norm_num)⟩
private theorem exists_525 : ∃ a b : ℕ, (6 * 525 + 3 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime ∨ (6 * 525 + 3 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 1, Or.inr (by norm_num)⟩
private theorem exists_526 : ∃ a b : ℕ, (6 * 526 + 3 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime ∨ (6 * 526 + 3 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 3, Or.inl (by norm_num)⟩
private theorem exists_527 : ∃ a b : ℕ, (6 * 527 + 3 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime ∨ (6 * 527 + 3 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 2, Or.inr (by norm_num)⟩
private theorem exists_528 : ∃ a b : ℕ, (6 * 528 + 3 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime ∨ (6 * 528 + 3 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 0, Or.inl (by norm_num)⟩
private theorem exists_529 : ∃ a b : ℕ, (6 * 529 + 3 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime ∨ (6 * 529 + 3 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 0, Or.inl (by norm_num)⟩
private theorem exists_530 : ∃ a b : ℕ, (6 * 530 + 3 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime ∨ (6 * 530 + 3 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 1, Or.inl (by norm_num)⟩
private theorem exists_531 : ∃ a b : ℕ, (6 * 531 + 3 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime ∨ (6 * 531 + 3 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 0, Or.inl (by norm_num)⟩
private theorem exists_532 : ∃ a b : ℕ, (6 * 532 + 3 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime ∨ (6 * 532 + 3 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 0, Or.inl (by norm_num)⟩
private theorem exists_533 : ∃ a b : ℕ, (6 * 533 + 3 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime ∨ (6 * 533 + 3 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 0, Or.inr (by norm_num)⟩
private theorem exists_534 : ∃ a b : ℕ, (6 * 534 + 3 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime ∨ (6 * 534 + 3 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 1, Or.inr (by norm_num)⟩
private theorem exists_535 : ∃ a b : ℕ, (6 * 535 + 3 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime ∨ (6 * 535 + 3 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 0, Or.inr (by norm_num)⟩
private theorem exists_536 : ∃ a b : ℕ, (6 * 536 + 3 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime ∨ (6 * 536 + 3 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 0, Or.inr (by norm_num)⟩
private theorem exists_537 : ∃ a b : ℕ, (6 * 537 + 3 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime ∨ (6 * 537 + 3 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 0, Or.inl (by norm_num)⟩
private theorem exists_538 : ∃ a b : ℕ, (6 * 538 + 3 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime ∨ (6 * 538 + 3 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 0, Or.inr (by norm_num)⟩
private theorem exists_539 : ∃ a b : ℕ, (6 * 539 + 3 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime ∨ (6 * 539 + 3 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 0, Or.inl (by norm_num)⟩
private theorem exists_540 : ∃ a b : ℕ, (6 * 540 + 3 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime ∨ (6 * 540 + 3 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 1, Or.inl (by norm_num)⟩
private theorem exists_541 : ∃ a b : ℕ, (6 * 541 + 3 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime ∨ (6 * 541 + 3 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 2, Or.inr (by norm_num)⟩
private theorem exists_542 : ∃ a b : ℕ, (6 * 542 + 3 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime ∨ (6 * 542 + 3 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 2, Or.inl (by norm_num)⟩
private theorem exists_543 : ∃ a b : ℕ, (6 * 543 + 3 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime ∨ (6 * 543 + 3 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 0, Or.inl (by norm_num)⟩
private theorem exists_544 : ∃ a b : ℕ, (6 * 544 + 3 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime ∨ (6 * 544 + 3 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 0, Or.inl (by norm_num)⟩
private theorem exists_545 : ∃ a b : ℕ, (6 * 545 + 3 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime ∨ (6 * 545 + 3 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 1, Or.inl (by norm_num)⟩
private theorem exists_546 : ∃ a b : ℕ, (6 * 546 + 3 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime ∨ (6 * 546 + 3 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 0, Or.inl (by norm_num)⟩
private theorem exists_547 : ∃ a b : ℕ, (6 * 547 + 3 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime ∨ (6 * 547 + 3 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 1, Or.inl (by norm_num)⟩
private theorem exists_548 : ∃ a b : ℕ, (6 * 548 + 3 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime ∨ (6 * 548 + 3 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 4, Or.inr (by norm_num)⟩
private theorem exists_549 : ∃ a b : ℕ, (6 * 549 + 3 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime ∨ (6 * 549 + 3 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 2, Or.inl (by norm_num)⟩
private theorem exists_550 : ∃ a b : ℕ, (6 * 550 + 3 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime ∨ (6 * 550 + 3 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 3, Or.inl (by norm_num)⟩
private theorem exists_551 : ∃ a b : ℕ, (6 * 551 + 3 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime ∨ (6 * 551 + 3 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 0, Or.inl (by norm_num)⟩
private theorem exists_552 : ∃ a b : ℕ, (6 * 552 + 3 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime ∨ (6 * 552 + 3 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 0, Or.inl (by norm_num)⟩
private theorem exists_553 : ∃ a b : ℕ, (6 * 553 + 3 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime ∨ (6 * 553 + 3 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 0, Or.inl (by norm_num)⟩
private theorem exists_554 : ∃ a b : ℕ, (6 * 554 + 3 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime ∨ (6 * 554 + 3 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 0, Or.inl (by norm_num)⟩
private theorem exists_555 : ∃ a b : ℕ, (6 * 555 + 3 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime ∨ (6 * 555 + 3 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 0, Or.inr (by norm_num)⟩
private theorem exists_556 : ∃ a b : ℕ, (6 * 556 + 3 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime ∨ (6 * 556 + 3 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 0, Or.inl (by norm_num)⟩
private theorem exists_557 : ∃ a b : ℕ, (6 * 557 + 3 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime ∨ (6 * 557 + 3 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 1, Or.inl (by norm_num)⟩
private theorem exists_558 : ∃ a b : ℕ, (6 * 558 + 3 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime ∨ (6 * 558 + 3 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 0, Or.inl (by norm_num)⟩
private theorem exists_559 : ∃ a b : ℕ, (6 * 559 + 3 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime ∨ (6 * 559 + 3 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 0, Or.inr (by norm_num)⟩
private theorem exists_560 : ∃ a b : ℕ, (6 * 560 + 3 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime ∨ (6 * 560 + 3 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 1, Or.inr (by norm_num)⟩
private theorem exists_561 : ∃ a b : ℕ, (6 * 561 + 3 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime ∨ (6 * 561 + 3 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 0, Or.inl (by norm_num)⟩
private theorem exists_562 : ∃ a b : ℕ, (6 * 562 + 3 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime ∨ (6 * 562 + 3 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 1, Or.inl (by norm_num)⟩
private theorem exists_563 : ∃ a b : ℕ, (6 * 563 + 3 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime ∨ (6 * 563 + 3 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 0, Or.inl (by norm_num)⟩
private theorem exists_564 : ∃ a b : ℕ, (6 * 564 + 3 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime ∨ (6 * 564 + 3 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 1, Or.inl (by norm_num)⟩
private theorem exists_565 : ∃ a b : ℕ, (6 * 565 + 3 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime ∨ (6 * 565 + 3 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 3, Or.inl (by norm_num)⟩
private theorem exists_566 : ∃ a b : ℕ, (6 * 566 + 3 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime ∨ (6 * 566 + 3 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 0, Or.inl (by norm_num)⟩
private theorem exists_567 : ∃ a b : ℕ, (6 * 567 + 3 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime ∨ (6 * 567 + 3 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 1, Or.inl (by norm_num)⟩
private theorem exists_568 : ∃ a b : ℕ, (6 * 568 + 3 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime ∨ (6 * 568 + 3 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 3, Or.inl (by norm_num)⟩
private theorem exists_569 : ∃ a b : ℕ, (6 * 569 + 3 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime ∨ (6 * 569 + 3 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 0, Or.inr (by norm_num)⟩
private theorem exists_570 : ∃ a b : ℕ, (6 * 570 + 3 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime ∨ (6 * 570 + 3 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 0, Or.inr (by norm_num)⟩
private theorem exists_571 : ∃ a b : ℕ, (6 * 571 + 3 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime ∨ (6 * 571 + 3 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 1, Or.inr (by norm_num)⟩
private theorem exists_572 : ∃ a b : ℕ, (6 * 572 + 3 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime ∨ (6 * 572 + 3 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 2, Or.inr (by norm_num)⟩
private theorem exists_573 : ∃ a b : ℕ, (6 * 573 + 3 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime ∨ (6 * 573 + 3 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 0, Or.inl (by norm_num)⟩
private theorem exists_574 : ∃ a b : ℕ, (6 * 574 + 3 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime ∨ (6 * 574 + 3 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 1, Or.inl (by norm_num)⟩
private theorem exists_575 : ∃ a b : ℕ, (6 * 575 + 3 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime ∨ (6 * 575 + 3 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 5, Or.inl (by norm_num)⟩
private theorem exists_576 : ∃ a b : ℕ, (6 * 576 + 3 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime ∨ (6 * 576 + 3 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 0, Or.inr (by norm_num)⟩
private theorem exists_577 : ∃ a b : ℕ, (6 * 577 + 3 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime ∨ (6 * 577 + 3 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 0, Or.inl (by norm_num)⟩
private theorem exists_578 : ∃ a b : ℕ, (6 * 578 + 3 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime ∨ (6 * 578 + 3 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 0, Or.inl (by norm_num)⟩
private theorem exists_579 : ∃ a b : ℕ, (6 * 579 + 3 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime ∨ (6 * 579 + 3 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 0, Or.inl (by norm_num)⟩
private theorem exists_580 : ∃ a b : ℕ, (6 * 580 + 3 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime ∨ (6 * 580 + 3 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 1, Or.inl (by norm_num)⟩
private theorem exists_581 : ∃ a b : ℕ, (6 * 581 + 3 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime ∨ (6 * 581 + 3 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 2, Or.inl (by norm_num)⟩
private theorem exists_582 : ∃ a b : ℕ, (6 * 582 + 3 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime ∨ (6 * 582 + 3 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 2, Or.inl (by norm_num)⟩
private theorem exists_583 : ∃ a b : ℕ, (6 * 583 + 3 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime ∨ (6 * 583 + 3 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 0, Or.inr (by norm_num)⟩
private theorem exists_584 : ∃ a b : ℕ, (6 * 584 + 3 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime ∨ (6 * 584 + 3 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 0, Or.inl (by norm_num)⟩
private theorem exists_585 : ∃ a b : ℕ, (6 * 585 + 3 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime ∨ (6 * 585 + 3 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 1, Or.inl (by norm_num)⟩
private theorem exists_586 : ∃ a b : ℕ, (6 * 586 + 3 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime ∨ (6 * 586 + 3 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 0, Or.inl (by norm_num)⟩
private theorem exists_587 : ∃ a b : ℕ, (6 * 587 + 3 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime ∨ (6 * 587 + 3 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 0, Or.inl (by norm_num)⟩
private theorem exists_588 : ∃ a b : ℕ, (6 * 588 + 3 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime ∨ (6 * 588 + 3 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 1, Or.inl (by norm_num)⟩
private theorem exists_589 : ∃ a b : ℕ, (6 * 589 + 3 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime ∨ (6 * 589 + 3 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 0, Or.inl (by norm_num)⟩
private theorem exists_590 : ∃ a b : ℕ, (6 * 590 + 3 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime ∨ (6 * 590 + 3 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 0, Or.inr (by norm_num)⟩
private theorem exists_591 : ∃ a b : ℕ, (6 * 591 + 3 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime ∨ (6 * 591 + 3 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 0, Or.inl (by norm_num)⟩
private theorem exists_592 : ∃ a b : ℕ, (6 * 592 + 3 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime ∨ (6 * 592 + 3 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 0, Or.inl (by norm_num)⟩
private theorem exists_593 : ∃ a b : ℕ, (6 * 593 + 3 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime ∨ (6 * 593 + 3 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 1, Or.inl (by norm_num)⟩
private theorem exists_594 : ∃ a b : ℕ, (6 * 594 + 3 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime ∨ (6 * 594 + 3 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 0, Or.inl (by norm_num)⟩
private theorem exists_595 : ∃ a b : ℕ, (6 * 595 + 3 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime ∨ (6 * 595 + 3 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 1, Or.inl (by norm_num)⟩
private theorem exists_596 : ∃ a b : ℕ, (6 * 596 + 3 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime ∨ (6 * 596 + 3 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 0, Or.inl (by norm_num)⟩
private theorem exists_597 : ∃ a b : ℕ, (6 * 597 + 3 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime ∨ (6 * 597 + 3 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 1, Or.inl (by norm_num)⟩
private theorem exists_598 : ∃ a b : ℕ, (6 * 598 + 3 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime ∨ (6 * 598 + 3 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 0, Or.inl (by norm_num)⟩
private theorem exists_599 : ∃ a b : ℕ, (6 * 599 + 3 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime ∨ (6 * 599 + 3 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 1, Or.inl (by norm_num)⟩
private theorem exists_600 : ∃ a b : ℕ, (6 * 600 + 3 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime ∨ (6 * 600 + 3 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 0, Or.inr (by norm_num)⟩
private theorem exists_601 : ∃ a b : ℕ, (6 * 601 + 3 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime ∨ (6 * 601 + 3 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 1, Or.inr (by norm_num)⟩
private theorem exists_602 : ∃ a b : ℕ, (6 * 602 + 3 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime ∨ (6 * 602 + 3 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 0, Or.inl (by norm_num)⟩
private theorem exists_603 : ∃ a b : ℕ, (6 * 603 + 3 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime ∨ (6 * 603 + 3 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 0, Or.inl (by norm_num)⟩
private theorem exists_604 : ∃ a b : ℕ, (6 * 604 + 3 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime ∨ (6 * 604 + 3 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 0, Or.inr (by norm_num)⟩
private theorem exists_605 : ∃ a b : ℕ, (6 * 605 + 3 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime ∨ (6 * 605 + 3 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 0, Or.inr (by norm_num)⟩
private theorem exists_606 : ∃ a b : ℕ, (6 * 606 + 3 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime ∨ (6 * 606 + 3 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 0, Or.inl (by norm_num)⟩
private theorem exists_607 : ∃ a b : ℕ, (6 * 607 + 3 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime ∨ (6 * 607 + 3 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 0, Or.inl (by norm_num)⟩
private theorem exists_608 : ∃ a b : ℕ, (6 * 608 + 3 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime ∨ (6 * 608 + 3 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 0, Or.inl (by norm_num)⟩
private theorem exists_609 : ∃ a b : ℕ, (6 * 609 + 3 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime ∨ (6 * 609 + 3 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 1, Or.inl (by norm_num)⟩
private theorem exists_610 : ∃ a b : ℕ, (6 * 610 + 3 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime ∨ (6 * 610 + 3 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 2, Or.inl (by norm_num)⟩
private theorem exists_611 : ∃ a b : ℕ, (6 * 611 + 3 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime ∨ (6 * 611 + 3 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 0, Or.inr (by norm_num)⟩
private theorem exists_612 : ∃ a b : ℕ, (6 * 612 + 3 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime ∨ (6 * 612 + 3 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 1, Or.inr (by norm_num)⟩
private theorem exists_613 : ∃ a b : ℕ, (6 * 613 + 3 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime ∨ (6 * 613 + 3 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 0, Or.inl (by norm_num)⟩
private theorem exists_614 : ∃ a b : ℕ, (6 * 614 + 3 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime ∨ (6 * 614 + 3 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 0, Or.inr (by norm_num)⟩
private theorem exists_615 : ∃ a b : ℕ, (6 * 615 + 3 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime ∨ (6 * 615 + 3 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 1, Or.inr (by norm_num)⟩
private theorem exists_616 : ∃ a b : ℕ, (6 * 616 + 3 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime ∨ (6 * 616 + 3 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 0, Or.inl (by norm_num)⟩
private theorem exists_617 : ∃ a b : ℕ, (6 * 617 + 3 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime ∨ (6 * 617 + 3 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 0, Or.inl (by norm_num)⟩
private theorem exists_618 : ∃ a b : ℕ, (6 * 618 + 3 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime ∨ (6 * 618 + 3 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 0, Or.inr (by norm_num)⟩
private theorem exists_619 : ∃ a b : ℕ, (6 * 619 + 3 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime ∨ (6 * 619 + 3 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 0, Or.inl (by norm_num)⟩
private theorem exists_620 : ∃ a b : ℕ, (6 * 620 + 3 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime ∨ (6 * 620 + 3 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 1, Or.inl (by norm_num)⟩
private theorem exists_621 : ∃ a b : ℕ, (6 * 621 + 3 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime ∨ (6 * 621 + 3 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 0, Or.inr (by norm_num)⟩
private theorem exists_622 : ∃ a b : ℕ, (6 * 622 + 3 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime ∨ (6 * 622 + 3 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 0, Or.inl (by norm_num)⟩
private theorem exists_623 : ∃ a b : ℕ, (6 * 623 + 3 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime ∨ (6 * 623 + 3 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 0, Or.inl (by norm_num)⟩
private theorem exists_624 : ∃ a b : ℕ, (6 * 624 + 3 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime ∨ (6 * 624 + 3 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 0, Or.inl (by norm_num)⟩
private theorem exists_625 : ∃ a b : ℕ, (6 * 625 + 3 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime ∨ (6 * 625 + 3 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 1, Or.inl (by norm_num)⟩
private theorem exists_626 : ∃ a b : ℕ, (6 * 626 + 3 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime ∨ (6 * 626 + 3 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 2, Or.inl (by norm_num)⟩
private theorem exists_627 : ∃ a b : ℕ, (6 * 627 + 3 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime ∨ (6 * 627 + 3 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 2, Or.inl (by norm_num)⟩
private theorem exists_628 : ∃ a b : ℕ, (6 * 628 + 3 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime ∨ (6 * 628 + 3 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 0, Or.inr (by norm_num)⟩
private theorem exists_629 : ∃ a b : ℕ, (6 * 629 + 3 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime ∨ (6 * 629 + 3 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 0, Or.inl (by norm_num)⟩
private theorem exists_630 : ∃ a b : ℕ, (6 * 630 + 3 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime ∨ (6 * 630 + 3 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 1, Or.inl (by norm_num)⟩
private theorem exists_631 : ∃ a b : ℕ, (6 * 631 + 3 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime ∨ (6 * 631 + 3 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 0, Or.inr (by norm_num)⟩
private theorem exists_632 : ∃ a b : ℕ, (6 * 632 + 3 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime ∨ (6 * 632 + 3 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 1, Or.inr (by norm_num)⟩
private theorem exists_633 : ∃ a b : ℕ, (6 * 633 + 3 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime ∨ (6 * 633 + 3 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 0, Or.inl (by norm_num)⟩
private theorem exists_634 : ∃ a b : ℕ, (6 * 634 + 3 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime ∨ (6 * 634 + 3 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 0, Or.inr (by norm_num)⟩
private theorem exists_635 : ∃ a b : ℕ, (6 * 635 + 3 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime ∨ (6 * 635 + 3 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 0, Or.inr (by norm_num)⟩
private theorem exists_636 : ∃ a b : ℕ, (6 * 636 + 3 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime ∨ (6 * 636 + 3 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 1, Or.inr (by norm_num)⟩
private theorem exists_637 : ∃ a b : ℕ, (6 * 637 + 3 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime ∨ (6 * 637 + 3 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 2, Or.inr (by norm_num)⟩
private theorem exists_638 : ∃ a b : ℕ, (6 * 638 + 3 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime ∨ (6 * 638 + 3 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 0, Or.inl (by norm_num)⟩
private theorem exists_639 : ∃ a b : ℕ, (6 * 639 + 3 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime ∨ (6 * 639 + 3 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 1, Or.inl (by norm_num)⟩
private theorem exists_640 : ∃ a b : ℕ, (6 * 640 + 3 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime ∨ (6 * 640 + 3 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 0, Or.inr (by norm_num)⟩
private theorem exists_641 : ∃ a b : ℕ, (6 * 641 + 3 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime ∨ (6 * 641 + 3 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 1, Or.inr (by norm_num)⟩
private theorem exists_642 : ∃ a b : ℕ, (6 * 642 + 3 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime ∨ (6 * 642 + 3 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 0, Or.inl (by norm_num)⟩
private theorem exists_643 : ∃ a b : ℕ, (6 * 643 + 3 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime ∨ (6 * 643 + 3 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 0, Or.inl (by norm_num)⟩
private theorem exists_644 : ∃ a b : ℕ, (6 * 644 + 3 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime ∨ (6 * 644 + 3 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 1, Or.inl (by norm_num)⟩
private theorem exists_645 : ∃ a b : ℕ, (6 * 645 + 3 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime ∨ (6 * 645 + 3 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 0, Or.inr (by norm_num)⟩
private theorem exists_646 : ∃ a b : ℕ, (6 * 646 + 3 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime ∨ (6 * 646 + 3 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 1, Or.inr (by norm_num)⟩
private theorem exists_647 : ∃ a b : ℕ, (6 * 647 + 3 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime ∨ (6 * 647 + 3 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 0, Or.inl (by norm_num)⟩
private theorem exists_648 : ∃ a b : ℕ, (6 * 648 + 3 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime ∨ (6 * 648 + 3 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 0, Or.inr (by norm_num)⟩
private theorem exists_649 : ∃ a b : ℕ, (6 * 649 + 3 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime ∨ (6 * 649 + 3 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 0, Or.inl (by norm_num)⟩
private theorem exists_650 : ∃ a b : ℕ, (6 * 650 + 3 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime ∨ (6 * 650 + 3 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 1, Or.inl (by norm_num)⟩

private theorem block_501_525 (n : ℕ) (hlo : 501 ≤ n) (hhi : n ≤ 525) :
    ∃ a b : ℕ, (6 * n + 3 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime ∨ (6 * n + 3 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime := by
  interval_cases n
  · exact exists_501
  · exact exists_502
  · exact exists_503
  · exact exists_504
  · exact exists_505
  · exact exists_506
  · exact exists_507
  · exact exists_508
  · exact exists_509
  · exact exists_510
  · exact exists_511
  · exact exists_512
  · exact exists_513
  · exact exists_514
  · exact exists_515
  · exact exists_516
  · exact exists_517
  · exact exists_518
  · exact exists_519
  · exact exists_520
  · exact exists_521
  · exact exists_522
  · exact exists_523
  · exact exists_524
  · exact exists_525
private theorem block_526_550 (n : ℕ) (hlo : 526 ≤ n) (hhi : n ≤ 550) :
    ∃ a b : ℕ, (6 * n + 3 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime ∨ (6 * n + 3 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime := by
  interval_cases n
  · exact exists_526
  · exact exists_527
  · exact exists_528
  · exact exists_529
  · exact exists_530
  · exact exists_531
  · exact exists_532
  · exact exists_533
  · exact exists_534
  · exact exists_535
  · exact exists_536
  · exact exists_537
  · exact exists_538
  · exact exists_539
  · exact exists_540
  · exact exists_541
  · exact exists_542
  · exact exists_543
  · exact exists_544
  · exact exists_545
  · exact exists_546
  · exact exists_547
  · exact exists_548
  · exact exists_549
  · exact exists_550
private theorem block_551_575 (n : ℕ) (hlo : 551 ≤ n) (hhi : n ≤ 575) :
    ∃ a b : ℕ, (6 * n + 3 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime ∨ (6 * n + 3 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime := by
  interval_cases n
  · exact exists_551
  · exact exists_552
  · exact exists_553
  · exact exists_554
  · exact exists_555
  · exact exists_556
  · exact exists_557
  · exact exists_558
  · exact exists_559
  · exact exists_560
  · exact exists_561
  · exact exists_562
  · exact exists_563
  · exact exists_564
  · exact exists_565
  · exact exists_566
  · exact exists_567
  · exact exists_568
  · exact exists_569
  · exact exists_570
  · exact exists_571
  · exact exists_572
  · exact exists_573
  · exact exists_574
  · exact exists_575
private theorem block_576_600 (n : ℕ) (hlo : 576 ≤ n) (hhi : n ≤ 600) :
    ∃ a b : ℕ, (6 * n + 3 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime ∨ (6 * n + 3 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime := by
  interval_cases n
  · exact exists_576
  · exact exists_577
  · exact exists_578
  · exact exists_579
  · exact exists_580
  · exact exists_581
  · exact exists_582
  · exact exists_583
  · exact exists_584
  · exact exists_585
  · exact exists_586
  · exact exists_587
  · exact exists_588
  · exact exists_589
  · exact exists_590
  · exact exists_591
  · exact exists_592
  · exact exists_593
  · exact exists_594
  · exact exists_595
  · exact exists_596
  · exact exists_597
  · exact exists_598
  · exact exists_599
  · exact exists_600
private theorem block_601_625 (n : ℕ) (hlo : 601 ≤ n) (hhi : n ≤ 625) :
    ∃ a b : ℕ, (6 * n + 3 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime ∨ (6 * n + 3 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime := by
  interval_cases n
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
private theorem block_626_650 (n : ℕ) (hlo : 626 ≤ n) (hhi : n ≤ 650) :
    ∃ a b : ℕ, (6 * n + 3 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime ∨ (6 * n + 3 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime := by
  interval_cases n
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

private theorem of_range (n : ℕ) (hlo : 501 ≤ n) (hN : n ≤ 650) :
    ∃ a b : ℕ, (6 * n + 3 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime ∨ (6 * n + 3 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime := by
  rcases Nat.lt_or_ge n 526 with h526 | h526
  · exact block_501_525 n hlo (Nat.lt_succ_iff.mp h526)
  rcases Nat.lt_or_ge n 551 with h551 | h551
  · exact block_526_550 n h526 (Nat.lt_succ_iff.mp h551)
  rcases Nat.lt_or_ge n 576 with h576 | h576
  · exact block_551_575 n h551 (Nat.lt_succ_iff.mp h576)
  rcases Nat.lt_or_ge n 601 with h601 | h601
  · exact block_576_600 n h576 (Nat.lt_succ_iff.mp h601)
  rcases Nat.lt_or_ge n 626 with h626 | h626
  · exact block_601_625 n h601 (Nat.lt_succ_iff.mp h626)
  exact block_626_650 n h626 hN

def H1 : Prop := ∀ n : ℕ, 500 < n → n ≤ 650 → ∃ a b : ℕ, (6 * n + 3 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime ∨ (6 * n + 3 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime

def H2 : Prop := ∀ n : ℕ, 650 < n → ∃ a b : ℕ, (6 * n + 3 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime ∨ (6 * n + 3 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime

theorem H1_holds : H1 := by
  intro n hlo hhi
  have hl : 501 ≤ n := by omega
  exact of_range n hl hhi

theorem main : H1 → H2 → OMA.R_oeis_a155860_R1_H2_R1_H1_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 n hlo
  by_cases hle : n ≤ 650
  · exact h1 n hlo hle
  · exact h2 n (by omega)

end OMA.R_oeis_a155860_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1

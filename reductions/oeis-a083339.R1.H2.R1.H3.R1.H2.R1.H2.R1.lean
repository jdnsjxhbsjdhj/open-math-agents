import OMAReductions.R_oeis_a083339_R1_H2_R1_H3_R1_H2_R1
import Mathlib

/-! Threshold split for H2 of oeis-a083339.R1.H2.R1.H3.R1.H2.R1 at k = 602 (cases in [453, 602]). -/

namespace OMA.R_oeis_a083339_R1_H2_R1_H3_R1_H2_R1_H2_R1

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

private theorem exists_453 (hm : 453 % 6 = 5) (hk : ¬ Nat.Prime 453) (hk2 : ¬ (2 * 453 - 3).Prime) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q % 6 = 5 ∧ r % 6 = 5 ∧ q + r = 2 * 453 :=
  have _ := hk; have _ := hk2; absurd hm (by decide)
private theorem exists_454 (hm : 454 % 6 = 5) (hk : ¬ Nat.Prime 454) (hk2 : ¬ (2 * 454 - 3).Prime) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q % 6 = 5 ∧ r % 6 = 5 ∧ q + r = 2 * 454 :=
  have _ := hk; have _ := hk2; absurd hm (by decide)
private theorem exists_455 (hm : 455 % 6 = 5) (hk : ¬ Nat.Prime 455) (hk2 : ¬ (2 * 455 - 3).Prime) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q % 6 = 5 ∧ r % 6 = 5 ∧ q + r = 2 * 455 :=
  have _ := hm; have _ := hk; absurd hk2 (by norm_num)
private theorem exists_456 (hm : 456 % 6 = 5) (hk : ¬ Nat.Prime 456) (hk2 : ¬ (2 * 456 - 3).Prime) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q % 6 = 5 ∧ r % 6 = 5 ∧ q + r = 2 * 456 :=
  have _ := hk; have _ := hk2; absurd hm (by decide)
private theorem exists_457 (hm : 457 % 6 = 5) (hk : ¬ Nat.Prime 457) (hk2 : ¬ (2 * 457 - 3).Prime) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q % 6 = 5 ∧ r % 6 = 5 ∧ q + r = 2 * 457 :=
  have _ := hk; have _ := hk2; absurd hm (by decide)
private theorem exists_458 (hm : 458 % 6 = 5) (hk : ¬ Nat.Prime 458) (hk2 : ¬ (2 * 458 - 3).Prime) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q % 6 = 5 ∧ r % 6 = 5 ∧ q + r = 2 * 458 :=
  have _ := hk; have _ := hk2; absurd hm (by decide)
private theorem exists_459 (hm : 459 % 6 = 5) (hk : ¬ Nat.Prime 459) (hk2 : ¬ (2 * 459 - 3).Prime) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q % 6 = 5 ∧ r % 6 = 5 ∧ q + r = 2 * 459 :=
  have _ := hk; have _ := hk2; absurd hm (by decide)
private theorem exists_460 (hm : 460 % 6 = 5) (hk : ¬ Nat.Prime 460) (hk2 : ¬ (2 * 460 - 3).Prime) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q % 6 = 5 ∧ r % 6 = 5 ∧ q + r = 2 * 460 :=
  have _ := hk; have _ := hk2; absurd hm (by decide)
private theorem exists_461 (hm : 461 % 6 = 5) (hk : ¬ Nat.Prime 461) (hk2 : ¬ (2 * 461 - 3).Prime) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q % 6 = 5 ∧ r % 6 = 5 ∧ q + r = 2 * 461 :=
  have _ := hm; have _ := hk2; absurd hk (by norm_num)
private theorem exists_462 (hm : 462 % 6 = 5) (hk : ¬ Nat.Prime 462) (hk2 : ¬ (2 * 462 - 3).Prime) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q % 6 = 5 ∧ r % 6 = 5 ∧ q + r = 2 * 462 :=
  have _ := hk; have _ := hk2; absurd hm (by decide)
private theorem exists_463 (hm : 463 % 6 = 5) (hk : ¬ Nat.Prime 463) (hk2 : ¬ (2 * 463 - 3).Prime) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q % 6 = 5 ∧ r % 6 = 5 ∧ q + r = 2 * 463 :=
  have _ := hk; have _ := hk2; absurd hm (by decide)
private theorem exists_464 (hm : 464 % 6 = 5) (hk : ¬ Nat.Prime 464) (hk2 : ¬ (2 * 464 - 3).Prime) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q % 6 = 5 ∧ r % 6 = 5 ∧ q + r = 2 * 464 :=
  have _ := hk; have _ := hk2; absurd hm (by decide)
private theorem exists_465 (hm : 465 % 6 = 5) (hk : ¬ Nat.Prime 465) (hk2 : ¬ (2 * 465 - 3).Prime) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q % 6 = 5 ∧ r % 6 = 5 ∧ q + r = 2 * 465 :=
  have _ := hk; have _ := hk2; absurd hm (by decide)
private theorem exists_466 (hm : 466 % 6 = 5) (hk : ¬ Nat.Prime 466) (hk2 : ¬ (2 * 466 - 3).Prime) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q % 6 = 5 ∧ r % 6 = 5 ∧ q + r = 2 * 466 :=
  have _ := hk; have _ := hk2; absurd hm (by decide)
private theorem exists_467 (hm : 467 % 6 = 5) (hk : ¬ Nat.Prime 467) (hk2 : ¬ (2 * 467 - 3).Prime) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q % 6 = 5 ∧ r % 6 = 5 ∧ q + r = 2 * 467 :=
  have _ := hm; have _ := hk2; absurd hk (by norm_num)
private theorem exists_468 (hm : 468 % 6 = 5) (hk : ¬ Nat.Prime 468) (hk2 : ¬ (2 * 468 - 3).Prime) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q % 6 = 5 ∧ r % 6 = 5 ∧ q + r = 2 * 468 :=
  have _ := hk; have _ := hk2; absurd hm (by decide)
private theorem exists_469 (hm : 469 % 6 = 5) (hk : ¬ Nat.Prime 469) (hk2 : ¬ (2 * 469 - 3).Prime) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q % 6 = 5 ∧ r % 6 = 5 ∧ q + r = 2 * 469 :=
  have _ := hk; have _ := hk2; absurd hm (by decide)
private theorem exists_470 (hm : 470 % 6 = 5) (hk : ¬ Nat.Prime 470) (hk2 : ¬ (2 * 470 - 3).Prime) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q % 6 = 5 ∧ r % 6 = 5 ∧ q + r = 2 * 470 :=
  have _ := hk; have _ := hk2; absurd hm (by decide)
private theorem exists_471 (hm : 471 % 6 = 5) (hk : ¬ Nat.Prime 471) (hk2 : ¬ (2 * 471 - 3).Prime) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q % 6 = 5 ∧ r % 6 = 5 ∧ q + r = 2 * 471 :=
  have _ := hk; have _ := hk2; absurd hm (by decide)
private theorem exists_472 (hm : 472 % 6 = 5) (hk : ¬ Nat.Prime 472) (hk2 : ¬ (2 * 472 - 3).Prime) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q % 6 = 5 ∧ r % 6 = 5 ∧ q + r = 2 * 472 :=
  have _ := hk; have _ := hk2; absurd hm (by decide)
private theorem exists_473 (hm : 473 % 6 = 5) (hk : ¬ Nat.Prime 473) (hk2 : ¬ (2 * 473 - 3).Prime) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q % 6 = 5 ∧ r % 6 = 5 ∧ q + r = 2 * 473 :=
  ⟨5, 941, (by norm_num), (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_474 (hm : 474 % 6 = 5) (hk : ¬ Nat.Prime 474) (hk2 : ¬ (2 * 474 - 3).Prime) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q % 6 = 5 ∧ r % 6 = 5 ∧ q + r = 2 * 474 :=
  have _ := hk; have _ := hk2; absurd hm (by decide)
private theorem exists_475 (hm : 475 % 6 = 5) (hk : ¬ Nat.Prime 475) (hk2 : ¬ (2 * 475 - 3).Prime) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q % 6 = 5 ∧ r % 6 = 5 ∧ q + r = 2 * 475 :=
  have _ := hk; have _ := hk2; absurd hm (by decide)
private theorem exists_476 (hm : 476 % 6 = 5) (hk : ¬ Nat.Prime 476) (hk2 : ¬ (2 * 476 - 3).Prime) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q % 6 = 5 ∧ r % 6 = 5 ∧ q + r = 2 * 476 :=
  have _ := hk; have _ := hk2; absurd hm (by decide)
private theorem exists_477 (hm : 477 % 6 = 5) (hk : ¬ Nat.Prime 477) (hk2 : ¬ (2 * 477 - 3).Prime) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q % 6 = 5 ∧ r % 6 = 5 ∧ q + r = 2 * 477 :=
  have _ := hk; have _ := hk2; absurd hm (by decide)
private theorem exists_478 (hm : 478 % 6 = 5) (hk : ¬ Nat.Prime 478) (hk2 : ¬ (2 * 478 - 3).Prime) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q % 6 = 5 ∧ r % 6 = 5 ∧ q + r = 2 * 478 :=
  have _ := hk; have _ := hk2; absurd hm (by decide)
private theorem exists_479 (hm : 479 % 6 = 5) (hk : ¬ Nat.Prime 479) (hk2 : ¬ (2 * 479 - 3).Prime) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q % 6 = 5 ∧ r % 6 = 5 ∧ q + r = 2 * 479 :=
  have _ := hm; have _ := hk2; absurd hk (by norm_num)
private theorem exists_480 (hm : 480 % 6 = 5) (hk : ¬ Nat.Prime 480) (hk2 : ¬ (2 * 480 - 3).Prime) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q % 6 = 5 ∧ r % 6 = 5 ∧ q + r = 2 * 480 :=
  have _ := hk; have _ := hk2; absurd hm (by decide)
private theorem exists_481 (hm : 481 % 6 = 5) (hk : ¬ Nat.Prime 481) (hk2 : ¬ (2 * 481 - 3).Prime) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q % 6 = 5 ∧ r % 6 = 5 ∧ q + r = 2 * 481 :=
  have _ := hk; have _ := hk2; absurd hm (by decide)
private theorem exists_482 (hm : 482 % 6 = 5) (hk : ¬ Nat.Prime 482) (hk2 : ¬ (2 * 482 - 3).Prime) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q % 6 = 5 ∧ r % 6 = 5 ∧ q + r = 2 * 482 :=
  have _ := hk; have _ := hk2; absurd hm (by decide)
private theorem exists_483 (hm : 483 % 6 = 5) (hk : ¬ Nat.Prime 483) (hk2 : ¬ (2 * 483 - 3).Prime) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q % 6 = 5 ∧ r % 6 = 5 ∧ q + r = 2 * 483 :=
  have _ := hk; have _ := hk2; absurd hm (by decide)
private theorem exists_484 (hm : 484 % 6 = 5) (hk : ¬ Nat.Prime 484) (hk2 : ¬ (2 * 484 - 3).Prime) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q % 6 = 5 ∧ r % 6 = 5 ∧ q + r = 2 * 484 :=
  have _ := hk; have _ := hk2; absurd hm (by decide)
private theorem exists_485 (hm : 485 % 6 = 5) (hk : ¬ Nat.Prime 485) (hk2 : ¬ (2 * 485 - 3).Prime) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q % 6 = 5 ∧ r % 6 = 5 ∧ q + r = 2 * 485 :=
  have _ := hm; have _ := hk; absurd hk2 (by norm_num)
private theorem exists_486 (hm : 486 % 6 = 5) (hk : ¬ Nat.Prime 486) (hk2 : ¬ (2 * 486 - 3).Prime) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q % 6 = 5 ∧ r % 6 = 5 ∧ q + r = 2 * 486 :=
  have _ := hk; have _ := hk2; absurd hm (by decide)
private theorem exists_487 (hm : 487 % 6 = 5) (hk : ¬ Nat.Prime 487) (hk2 : ¬ (2 * 487 - 3).Prime) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q % 6 = 5 ∧ r % 6 = 5 ∧ q + r = 2 * 487 :=
  have _ := hk; have _ := hk2; absurd hm (by decide)
private theorem exists_488 (hm : 488 % 6 = 5) (hk : ¬ Nat.Prime 488) (hk2 : ¬ (2 * 488 - 3).Prime) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q % 6 = 5 ∧ r % 6 = 5 ∧ q + r = 2 * 488 :=
  have _ := hk; have _ := hk2; absurd hm (by decide)
private theorem exists_489 (hm : 489 % 6 = 5) (hk : ¬ Nat.Prime 489) (hk2 : ¬ (2 * 489 - 3).Prime) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q % 6 = 5 ∧ r % 6 = 5 ∧ q + r = 2 * 489 :=
  have _ := hk; have _ := hk2; absurd hm (by decide)
private theorem exists_490 (hm : 490 % 6 = 5) (hk : ¬ Nat.Prime 490) (hk2 : ¬ (2 * 490 - 3).Prime) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q % 6 = 5 ∧ r % 6 = 5 ∧ q + r = 2 * 490 :=
  have _ := hk; have _ := hk2; absurd hm (by decide)
private theorem exists_491 (hm : 491 % 6 = 5) (hk : ¬ Nat.Prime 491) (hk2 : ¬ (2 * 491 - 3).Prime) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q % 6 = 5 ∧ r % 6 = 5 ∧ q + r = 2 * 491 :=
  have _ := hm; have _ := hk2; absurd hk (by norm_num)
private theorem exists_492 (hm : 492 % 6 = 5) (hk : ¬ Nat.Prime 492) (hk2 : ¬ (2 * 492 - 3).Prime) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q % 6 = 5 ∧ r % 6 = 5 ∧ q + r = 2 * 492 :=
  have _ := hk; have _ := hk2; absurd hm (by decide)
private theorem exists_493 (hm : 493 % 6 = 5) (hk : ¬ Nat.Prime 493) (hk2 : ¬ (2 * 493 - 3).Prime) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q % 6 = 5 ∧ r % 6 = 5 ∧ q + r = 2 * 493 :=
  have _ := hk; have _ := hk2; absurd hm (by decide)
private theorem exists_494 (hm : 494 % 6 = 5) (hk : ¬ Nat.Prime 494) (hk2 : ¬ (2 * 494 - 3).Prime) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q % 6 = 5 ∧ r % 6 = 5 ∧ q + r = 2 * 494 :=
  have _ := hk; have _ := hk2; absurd hm (by decide)
private theorem exists_495 (hm : 495 % 6 = 5) (hk : ¬ Nat.Prime 495) (hk2 : ¬ (2 * 495 - 3).Prime) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q % 6 = 5 ∧ r % 6 = 5 ∧ q + r = 2 * 495 :=
  have _ := hk; have _ := hk2; absurd hm (by decide)
private theorem exists_496 (hm : 496 % 6 = 5) (hk : ¬ Nat.Prime 496) (hk2 : ¬ (2 * 496 - 3).Prime) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q % 6 = 5 ∧ r % 6 = 5 ∧ q + r = 2 * 496 :=
  have _ := hk; have _ := hk2; absurd hm (by decide)
private theorem exists_497 (hm : 497 % 6 = 5) (hk : ¬ Nat.Prime 497) (hk2 : ¬ (2 * 497 - 3).Prime) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q % 6 = 5 ∧ r % 6 = 5 ∧ q + r = 2 * 497 :=
  have _ := hm; have _ := hk; absurd hk2 (by norm_num)
private theorem exists_498 (hm : 498 % 6 = 5) (hk : ¬ Nat.Prime 498) (hk2 : ¬ (2 * 498 - 3).Prime) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q % 6 = 5 ∧ r % 6 = 5 ∧ q + r = 2 * 498 :=
  have _ := hk; have _ := hk2; absurd hm (by decide)
private theorem exists_499 (hm : 499 % 6 = 5) (hk : ¬ Nat.Prime 499) (hk2 : ¬ (2 * 499 - 3).Prime) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q % 6 = 5 ∧ r % 6 = 5 ∧ q + r = 2 * 499 :=
  have _ := hk; have _ := hk2; absurd hm (by decide)
private theorem exists_500 (hm : 500 % 6 = 5) (hk : ¬ Nat.Prime 500) (hk2 : ¬ (2 * 500 - 3).Prime) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q % 6 = 5 ∧ r % 6 = 5 ∧ q + r = 2 * 500 :=
  have _ := hk; have _ := hk2; absurd hm (by decide)
private theorem exists_501 (hm : 501 % 6 = 5) (hk : ¬ Nat.Prime 501) (hk2 : ¬ (2 * 501 - 3).Prime) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q % 6 = 5 ∧ r % 6 = 5 ∧ q + r = 2 * 501 :=
  have _ := hk; have _ := hk2; absurd hm (by decide)
private theorem exists_502 (hm : 502 % 6 = 5) (hk : ¬ Nat.Prime 502) (hk2 : ¬ (2 * 502 - 3).Prime) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q % 6 = 5 ∧ r % 6 = 5 ∧ q + r = 2 * 502 :=
  have _ := hk; have _ := hk2; absurd hm (by decide)
private theorem exists_503 (hm : 503 % 6 = 5) (hk : ¬ Nat.Prime 503) (hk2 : ¬ (2 * 503 - 3).Prime) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q % 6 = 5 ∧ r % 6 = 5 ∧ q + r = 2 * 503 :=
  have _ := hm; have _ := hk2; absurd hk (by norm_num)
private theorem exists_504 (hm : 504 % 6 = 5) (hk : ¬ Nat.Prime 504) (hk2 : ¬ (2 * 504 - 3).Prime) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q % 6 = 5 ∧ r % 6 = 5 ∧ q + r = 2 * 504 :=
  have _ := hk; have _ := hk2; absurd hm (by decide)
private theorem exists_505 (hm : 505 % 6 = 5) (hk : ¬ Nat.Prime 505) (hk2 : ¬ (2 * 505 - 3).Prime) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q % 6 = 5 ∧ r % 6 = 5 ∧ q + r = 2 * 505 :=
  have _ := hk; have _ := hk2; absurd hm (by decide)
private theorem exists_506 (hm : 506 % 6 = 5) (hk : ¬ Nat.Prime 506) (hk2 : ¬ (2 * 506 - 3).Prime) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q % 6 = 5 ∧ r % 6 = 5 ∧ q + r = 2 * 506 :=
  have _ := hk; have _ := hk2; absurd hm (by decide)
private theorem exists_507 (hm : 507 % 6 = 5) (hk : ¬ Nat.Prime 507) (hk2 : ¬ (2 * 507 - 3).Prime) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q % 6 = 5 ∧ r % 6 = 5 ∧ q + r = 2 * 507 :=
  have _ := hk; have _ := hk2; absurd hm (by decide)
private theorem exists_508 (hm : 508 % 6 = 5) (hk : ¬ Nat.Prime 508) (hk2 : ¬ (2 * 508 - 3).Prime) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q % 6 = 5 ∧ r % 6 = 5 ∧ q + r = 2 * 508 :=
  have _ := hk; have _ := hk2; absurd hm (by decide)
private theorem exists_509 (hm : 509 % 6 = 5) (hk : ¬ Nat.Prime 509) (hk2 : ¬ (2 * 509 - 3).Prime) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q % 6 = 5 ∧ r % 6 = 5 ∧ q + r = 2 * 509 :=
  have _ := hm; have _ := hk2; absurd hk (by norm_num)
private theorem exists_510 (hm : 510 % 6 = 5) (hk : ¬ Nat.Prime 510) (hk2 : ¬ (2 * 510 - 3).Prime) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q % 6 = 5 ∧ r % 6 = 5 ∧ q + r = 2 * 510 :=
  have _ := hk; have _ := hk2; absurd hm (by decide)
private theorem exists_511 (hm : 511 % 6 = 5) (hk : ¬ Nat.Prime 511) (hk2 : ¬ (2 * 511 - 3).Prime) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q % 6 = 5 ∧ r % 6 = 5 ∧ q + r = 2 * 511 :=
  have _ := hk; have _ := hk2; absurd hm (by decide)
private theorem exists_512 (hm : 512 % 6 = 5) (hk : ¬ Nat.Prime 512) (hk2 : ¬ (2 * 512 - 3).Prime) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q % 6 = 5 ∧ r % 6 = 5 ∧ q + r = 2 * 512 :=
  have _ := hk; have _ := hk2; absurd hm (by decide)
private theorem exists_513 (hm : 513 % 6 = 5) (hk : ¬ Nat.Prime 513) (hk2 : ¬ (2 * 513 - 3).Prime) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q % 6 = 5 ∧ r % 6 = 5 ∧ q + r = 2 * 513 :=
  have _ := hk; have _ := hk2; absurd hm (by decide)
private theorem exists_514 (hm : 514 % 6 = 5) (hk : ¬ Nat.Prime 514) (hk2 : ¬ (2 * 514 - 3).Prime) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q % 6 = 5 ∧ r % 6 = 5 ∧ q + r = 2 * 514 :=
  have _ := hk; have _ := hk2; absurd hm (by decide)
private theorem exists_515 (hm : 515 % 6 = 5) (hk : ¬ Nat.Prime 515) (hk2 : ¬ (2 * 515 - 3).Prime) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q % 6 = 5 ∧ r % 6 = 5 ∧ q + r = 2 * 515 :=
  ⟨11, 1019, (by norm_num), (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_516 (hm : 516 % 6 = 5) (hk : ¬ Nat.Prime 516) (hk2 : ¬ (2 * 516 - 3).Prime) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q % 6 = 5 ∧ r % 6 = 5 ∧ q + r = 2 * 516 :=
  have _ := hk; have _ := hk2; absurd hm (by decide)
private theorem exists_517 (hm : 517 % 6 = 5) (hk : ¬ Nat.Prime 517) (hk2 : ¬ (2 * 517 - 3).Prime) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q % 6 = 5 ∧ r % 6 = 5 ∧ q + r = 2 * 517 :=
  have _ := hk; have _ := hk2; absurd hm (by decide)
private theorem exists_518 (hm : 518 % 6 = 5) (hk : ¬ Nat.Prime 518) (hk2 : ¬ (2 * 518 - 3).Prime) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q % 6 = 5 ∧ r % 6 = 5 ∧ q + r = 2 * 518 :=
  have _ := hk; have _ := hk2; absurd hm (by decide)
private theorem exists_519 (hm : 519 % 6 = 5) (hk : ¬ Nat.Prime 519) (hk2 : ¬ (2 * 519 - 3).Prime) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q % 6 = 5 ∧ r % 6 = 5 ∧ q + r = 2 * 519 :=
  have _ := hk; have _ := hk2; absurd hm (by decide)
private theorem exists_520 (hm : 520 % 6 = 5) (hk : ¬ Nat.Prime 520) (hk2 : ¬ (2 * 520 - 3).Prime) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q % 6 = 5 ∧ r % 6 = 5 ∧ q + r = 2 * 520 :=
  have _ := hk; have _ := hk2; absurd hm (by decide)
private theorem exists_521 (hm : 521 % 6 = 5) (hk : ¬ Nat.Prime 521) (hk2 : ¬ (2 * 521 - 3).Prime) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q % 6 = 5 ∧ r % 6 = 5 ∧ q + r = 2 * 521 :=
  have _ := hm; have _ := hk2; absurd hk (by norm_num)
private theorem exists_522 (hm : 522 % 6 = 5) (hk : ¬ Nat.Prime 522) (hk2 : ¬ (2 * 522 - 3).Prime) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q % 6 = 5 ∧ r % 6 = 5 ∧ q + r = 2 * 522 :=
  have _ := hk; have _ := hk2; absurd hm (by decide)
private theorem exists_523 (hm : 523 % 6 = 5) (hk : ¬ Nat.Prime 523) (hk2 : ¬ (2 * 523 - 3).Prime) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q % 6 = 5 ∧ r % 6 = 5 ∧ q + r = 2 * 523 :=
  have _ := hk; have _ := hk2; absurd hm (by decide)
private theorem exists_524 (hm : 524 % 6 = 5) (hk : ¬ Nat.Prime 524) (hk2 : ¬ (2 * 524 - 3).Prime) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q % 6 = 5 ∧ r % 6 = 5 ∧ q + r = 2 * 524 :=
  have _ := hk; have _ := hk2; absurd hm (by decide)
private theorem exists_525 (hm : 525 % 6 = 5) (hk : ¬ Nat.Prime 525) (hk2 : ¬ (2 * 525 - 3).Prime) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q % 6 = 5 ∧ r % 6 = 5 ∧ q + r = 2 * 525 :=
  have _ := hk; have _ := hk2; absurd hm (by decide)
private theorem exists_526 (hm : 526 % 6 = 5) (hk : ¬ Nat.Prime 526) (hk2 : ¬ (2 * 526 - 3).Prime) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q % 6 = 5 ∧ r % 6 = 5 ∧ q + r = 2 * 526 :=
  have _ := hk; have _ := hk2; absurd hm (by decide)
private theorem exists_527 (hm : 527 % 6 = 5) (hk : ¬ Nat.Prime 527) (hk2 : ¬ (2 * 527 - 3).Prime) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q % 6 = 5 ∧ r % 6 = 5 ∧ q + r = 2 * 527 :=
  have _ := hm; have _ := hk; absurd hk2 (by norm_num)
private theorem exists_528 (hm : 528 % 6 = 5) (hk : ¬ Nat.Prime 528) (hk2 : ¬ (2 * 528 - 3).Prime) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q % 6 = 5 ∧ r % 6 = 5 ∧ q + r = 2 * 528 :=
  have _ := hk; have _ := hk2; absurd hm (by decide)
private theorem exists_529 (hm : 529 % 6 = 5) (hk : ¬ Nat.Prime 529) (hk2 : ¬ (2 * 529 - 3).Prime) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q % 6 = 5 ∧ r % 6 = 5 ∧ q + r = 2 * 529 :=
  have _ := hk; have _ := hk2; absurd hm (by decide)
private theorem exists_530 (hm : 530 % 6 = 5) (hk : ¬ Nat.Prime 530) (hk2 : ¬ (2 * 530 - 3).Prime) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q % 6 = 5 ∧ r % 6 = 5 ∧ q + r = 2 * 530 :=
  have _ := hk; have _ := hk2; absurd hm (by decide)
private theorem exists_531 (hm : 531 % 6 = 5) (hk : ¬ Nat.Prime 531) (hk2 : ¬ (2 * 531 - 3).Prime) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q % 6 = 5 ∧ r % 6 = 5 ∧ q + r = 2 * 531 :=
  have _ := hk; have _ := hk2; absurd hm (by decide)
private theorem exists_532 (hm : 532 % 6 = 5) (hk : ¬ Nat.Prime 532) (hk2 : ¬ (2 * 532 - 3).Prime) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q % 6 = 5 ∧ r % 6 = 5 ∧ q + r = 2 * 532 :=
  have _ := hk; have _ := hk2; absurd hm (by decide)
private theorem exists_533 (hm : 533 % 6 = 5) (hk : ¬ Nat.Prime 533) (hk2 : ¬ (2 * 533 - 3).Prime) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q % 6 = 5 ∧ r % 6 = 5 ∧ q + r = 2 * 533 :=
  have _ := hm; have _ := hk; absurd hk2 (by norm_num)
private theorem exists_534 (hm : 534 % 6 = 5) (hk : ¬ Nat.Prime 534) (hk2 : ¬ (2 * 534 - 3).Prime) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q % 6 = 5 ∧ r % 6 = 5 ∧ q + r = 2 * 534 :=
  have _ := hk; have _ := hk2; absurd hm (by decide)
private theorem exists_535 (hm : 535 % 6 = 5) (hk : ¬ Nat.Prime 535) (hk2 : ¬ (2 * 535 - 3).Prime) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q % 6 = 5 ∧ r % 6 = 5 ∧ q + r = 2 * 535 :=
  have _ := hk; have _ := hk2; absurd hm (by decide)
private theorem exists_536 (hm : 536 % 6 = 5) (hk : ¬ Nat.Prime 536) (hk2 : ¬ (2 * 536 - 3).Prime) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q % 6 = 5 ∧ r % 6 = 5 ∧ q + r = 2 * 536 :=
  have _ := hk; have _ := hk2; absurd hm (by decide)
private theorem exists_537 (hm : 537 % 6 = 5) (hk : ¬ Nat.Prime 537) (hk2 : ¬ (2 * 537 - 3).Prime) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q % 6 = 5 ∧ r % 6 = 5 ∧ q + r = 2 * 537 :=
  have _ := hk; have _ := hk2; absurd hm (by decide)
private theorem exists_538 (hm : 538 % 6 = 5) (hk : ¬ Nat.Prime 538) (hk2 : ¬ (2 * 538 - 3).Prime) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q % 6 = 5 ∧ r % 6 = 5 ∧ q + r = 2 * 538 :=
  have _ := hk; have _ := hk2; absurd hm (by decide)
private theorem exists_539 (hm : 539 % 6 = 5) (hk : ¬ Nat.Prime 539) (hk2 : ¬ (2 * 539 - 3).Prime) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q % 6 = 5 ∧ r % 6 = 5 ∧ q + r = 2 * 539 :=
  ⟨17, 1061, (by norm_num), (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_540 (hm : 540 % 6 = 5) (hk : ¬ Nat.Prime 540) (hk2 : ¬ (2 * 540 - 3).Prime) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q % 6 = 5 ∧ r % 6 = 5 ∧ q + r = 2 * 540 :=
  have _ := hk; have _ := hk2; absurd hm (by decide)
private theorem exists_541 (hm : 541 % 6 = 5) (hk : ¬ Nat.Prime 541) (hk2 : ¬ (2 * 541 - 3).Prime) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q % 6 = 5 ∧ r % 6 = 5 ∧ q + r = 2 * 541 :=
  have _ := hk; have _ := hk2; absurd hm (by decide)
private theorem exists_542 (hm : 542 % 6 = 5) (hk : ¬ Nat.Prime 542) (hk2 : ¬ (2 * 542 - 3).Prime) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q % 6 = 5 ∧ r % 6 = 5 ∧ q + r = 2 * 542 :=
  have _ := hk; have _ := hk2; absurd hm (by decide)
private theorem exists_543 (hm : 543 % 6 = 5) (hk : ¬ Nat.Prime 543) (hk2 : ¬ (2 * 543 - 3).Prime) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q % 6 = 5 ∧ r % 6 = 5 ∧ q + r = 2 * 543 :=
  have _ := hk; have _ := hk2; absurd hm (by decide)
private theorem exists_544 (hm : 544 % 6 = 5) (hk : ¬ Nat.Prime 544) (hk2 : ¬ (2 * 544 - 3).Prime) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q % 6 = 5 ∧ r % 6 = 5 ∧ q + r = 2 * 544 :=
  have _ := hk; have _ := hk2; absurd hm (by decide)
private theorem exists_545 (hm : 545 % 6 = 5) (hk : ¬ Nat.Prime 545) (hk2 : ¬ (2 * 545 - 3).Prime) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q % 6 = 5 ∧ r % 6 = 5 ∧ q + r = 2 * 545 :=
  have _ := hm; have _ := hk; absurd hk2 (by norm_num)
private theorem exists_546 (hm : 546 % 6 = 5) (hk : ¬ Nat.Prime 546) (hk2 : ¬ (2 * 546 - 3).Prime) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q % 6 = 5 ∧ r % 6 = 5 ∧ q + r = 2 * 546 :=
  have _ := hk; have _ := hk2; absurd hm (by decide)
private theorem exists_547 (hm : 547 % 6 = 5) (hk : ¬ Nat.Prime 547) (hk2 : ¬ (2 * 547 - 3).Prime) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q % 6 = 5 ∧ r % 6 = 5 ∧ q + r = 2 * 547 :=
  have _ := hk; have _ := hk2; absurd hm (by decide)
private theorem exists_548 (hm : 548 % 6 = 5) (hk : ¬ Nat.Prime 548) (hk2 : ¬ (2 * 548 - 3).Prime) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q % 6 = 5 ∧ r % 6 = 5 ∧ q + r = 2 * 548 :=
  have _ := hk; have _ := hk2; absurd hm (by decide)
private theorem exists_549 (hm : 549 % 6 = 5) (hk : ¬ Nat.Prime 549) (hk2 : ¬ (2 * 549 - 3).Prime) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q % 6 = 5 ∧ r % 6 = 5 ∧ q + r = 2 * 549 :=
  have _ := hk; have _ := hk2; absurd hm (by decide)
private theorem exists_550 (hm : 550 % 6 = 5) (hk : ¬ Nat.Prime 550) (hk2 : ¬ (2 * 550 - 3).Prime) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q % 6 = 5 ∧ r % 6 = 5 ∧ q + r = 2 * 550 :=
  have _ := hk; have _ := hk2; absurd hm (by decide)
private theorem exists_551 (hm : 551 % 6 = 5) (hk : ¬ Nat.Prime 551) (hk2 : ¬ (2 * 551 - 3).Prime) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q % 6 = 5 ∧ r % 6 = 5 ∧ q + r = 2 * 551 :=
  ⟨5, 1097, (by norm_num), (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_552 (hm : 552 % 6 = 5) (hk : ¬ Nat.Prime 552) (hk2 : ¬ (2 * 552 - 3).Prime) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q % 6 = 5 ∧ r % 6 = 5 ∧ q + r = 2 * 552 :=
  have _ := hk; have _ := hk2; absurd hm (by decide)
private theorem exists_553 (hm : 553 % 6 = 5) (hk : ¬ Nat.Prime 553) (hk2 : ¬ (2 * 553 - 3).Prime) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q % 6 = 5 ∧ r % 6 = 5 ∧ q + r = 2 * 553 :=
  have _ := hk; have _ := hk2; absurd hm (by decide)
private theorem exists_554 (hm : 554 % 6 = 5) (hk : ¬ Nat.Prime 554) (hk2 : ¬ (2 * 554 - 3).Prime) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q % 6 = 5 ∧ r % 6 = 5 ∧ q + r = 2 * 554 :=
  have _ := hk; have _ := hk2; absurd hm (by decide)
private theorem exists_555 (hm : 555 % 6 = 5) (hk : ¬ Nat.Prime 555) (hk2 : ¬ (2 * 555 - 3).Prime) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q % 6 = 5 ∧ r % 6 = 5 ∧ q + r = 2 * 555 :=
  have _ := hk; have _ := hk2; absurd hm (by decide)
private theorem exists_556 (hm : 556 % 6 = 5) (hk : ¬ Nat.Prime 556) (hk2 : ¬ (2 * 556 - 3).Prime) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q % 6 = 5 ∧ r % 6 = 5 ∧ q + r = 2 * 556 :=
  have _ := hk; have _ := hk2; absurd hm (by decide)
private theorem exists_557 (hm : 557 % 6 = 5) (hk : ¬ Nat.Prime 557) (hk2 : ¬ (2 * 557 - 3).Prime) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q % 6 = 5 ∧ r % 6 = 5 ∧ q + r = 2 * 557 :=
  have _ := hm; have _ := hk2; absurd hk (by norm_num)
private theorem exists_558 (hm : 558 % 6 = 5) (hk : ¬ Nat.Prime 558) (hk2 : ¬ (2 * 558 - 3).Prime) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q % 6 = 5 ∧ r % 6 = 5 ∧ q + r = 2 * 558 :=
  have _ := hk; have _ := hk2; absurd hm (by decide)
private theorem exists_559 (hm : 559 % 6 = 5) (hk : ¬ Nat.Prime 559) (hk2 : ¬ (2 * 559 - 3).Prime) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q % 6 = 5 ∧ r % 6 = 5 ∧ q + r = 2 * 559 :=
  have _ := hk; have _ := hk2; absurd hm (by decide)
private theorem exists_560 (hm : 560 % 6 = 5) (hk : ¬ Nat.Prime 560) (hk2 : ¬ (2 * 560 - 3).Prime) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q % 6 = 5 ∧ r % 6 = 5 ∧ q + r = 2 * 560 :=
  have _ := hk; have _ := hk2; absurd hm (by decide)
private theorem exists_561 (hm : 561 % 6 = 5) (hk : ¬ Nat.Prime 561) (hk2 : ¬ (2 * 561 - 3).Prime) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q % 6 = 5 ∧ r % 6 = 5 ∧ q + r = 2 * 561 :=
  have _ := hk; have _ := hk2; absurd hm (by decide)
private theorem exists_562 (hm : 562 % 6 = 5) (hk : ¬ Nat.Prime 562) (hk2 : ¬ (2 * 562 - 3).Prime) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q % 6 = 5 ∧ r % 6 = 5 ∧ q + r = 2 * 562 :=
  have _ := hk; have _ := hk2; absurd hm (by decide)
private theorem exists_563 (hm : 563 % 6 = 5) (hk : ¬ Nat.Prime 563) (hk2 : ¬ (2 * 563 - 3).Prime) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q % 6 = 5 ∧ r % 6 = 5 ∧ q + r = 2 * 563 :=
  have _ := hm; have _ := hk2; absurd hk (by norm_num)
private theorem exists_564 (hm : 564 % 6 = 5) (hk : ¬ Nat.Prime 564) (hk2 : ¬ (2 * 564 - 3).Prime) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q % 6 = 5 ∧ r % 6 = 5 ∧ q + r = 2 * 564 :=
  have _ := hk; have _ := hk2; absurd hm (by decide)
private theorem exists_565 (hm : 565 % 6 = 5) (hk : ¬ Nat.Prime 565) (hk2 : ¬ (2 * 565 - 3).Prime) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q % 6 = 5 ∧ r % 6 = 5 ∧ q + r = 2 * 565 :=
  have _ := hk; have _ := hk2; absurd hm (by decide)
private theorem exists_566 (hm : 566 % 6 = 5) (hk : ¬ Nat.Prime 566) (hk2 : ¬ (2 * 566 - 3).Prime) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q % 6 = 5 ∧ r % 6 = 5 ∧ q + r = 2 * 566 :=
  have _ := hk; have _ := hk2; absurd hm (by decide)
private theorem exists_567 (hm : 567 % 6 = 5) (hk : ¬ Nat.Prime 567) (hk2 : ¬ (2 * 567 - 3).Prime) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q % 6 = 5 ∧ r % 6 = 5 ∧ q + r = 2 * 567 :=
  have _ := hk; have _ := hk2; absurd hm (by decide)
private theorem exists_568 (hm : 568 % 6 = 5) (hk : ¬ Nat.Prime 568) (hk2 : ¬ (2 * 568 - 3).Prime) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q % 6 = 5 ∧ r % 6 = 5 ∧ q + r = 2 * 568 :=
  have _ := hk; have _ := hk2; absurd hm (by decide)
private theorem exists_569 (hm : 569 % 6 = 5) (hk : ¬ Nat.Prime 569) (hk2 : ¬ (2 * 569 - 3).Prime) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q % 6 = 5 ∧ r % 6 = 5 ∧ q + r = 2 * 569 :=
  have _ := hm; have _ := hk2; absurd hk (by norm_num)
private theorem exists_570 (hm : 570 % 6 = 5) (hk : ¬ Nat.Prime 570) (hk2 : ¬ (2 * 570 - 3).Prime) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q % 6 = 5 ∧ r % 6 = 5 ∧ q + r = 2 * 570 :=
  have _ := hk; have _ := hk2; absurd hm (by decide)
private theorem exists_571 (hm : 571 % 6 = 5) (hk : ¬ Nat.Prime 571) (hk2 : ¬ (2 * 571 - 3).Prime) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q % 6 = 5 ∧ r % 6 = 5 ∧ q + r = 2 * 571 :=
  have _ := hk; have _ := hk2; absurd hm (by decide)
private theorem exists_572 (hm : 572 % 6 = 5) (hk : ¬ Nat.Prime 572) (hk2 : ¬ (2 * 572 - 3).Prime) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q % 6 = 5 ∧ r % 6 = 5 ∧ q + r = 2 * 572 :=
  have _ := hk; have _ := hk2; absurd hm (by decide)
private theorem exists_573 (hm : 573 % 6 = 5) (hk : ¬ Nat.Prime 573) (hk2 : ¬ (2 * 573 - 3).Prime) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q % 6 = 5 ∧ r % 6 = 5 ∧ q + r = 2 * 573 :=
  have _ := hk; have _ := hk2; absurd hm (by decide)
private theorem exists_574 (hm : 574 % 6 = 5) (hk : ¬ Nat.Prime 574) (hk2 : ¬ (2 * 574 - 3).Prime) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q % 6 = 5 ∧ r % 6 = 5 ∧ q + r = 2 * 574 :=
  have _ := hk; have _ := hk2; absurd hm (by decide)
private theorem exists_575 (hm : 575 % 6 = 5) (hk : ¬ Nat.Prime 575) (hk2 : ¬ (2 * 575 - 3).Prime) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q % 6 = 5 ∧ r % 6 = 5 ∧ q + r = 2 * 575 :=
  ⟨41, 1109, (by norm_num), (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_576 (hm : 576 % 6 = 5) (hk : ¬ Nat.Prime 576) (hk2 : ¬ (2 * 576 - 3).Prime) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q % 6 = 5 ∧ r % 6 = 5 ∧ q + r = 2 * 576 :=
  have _ := hk; have _ := hk2; absurd hm (by decide)
private theorem exists_577 (hm : 577 % 6 = 5) (hk : ¬ Nat.Prime 577) (hk2 : ¬ (2 * 577 - 3).Prime) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q % 6 = 5 ∧ r % 6 = 5 ∧ q + r = 2 * 577 :=
  have _ := hk; have _ := hk2; absurd hm (by decide)
private theorem exists_578 (hm : 578 % 6 = 5) (hk : ¬ Nat.Prime 578) (hk2 : ¬ (2 * 578 - 3).Prime) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q % 6 = 5 ∧ r % 6 = 5 ∧ q + r = 2 * 578 :=
  have _ := hk; have _ := hk2; absurd hm (by decide)
private theorem exists_579 (hm : 579 % 6 = 5) (hk : ¬ Nat.Prime 579) (hk2 : ¬ (2 * 579 - 3).Prime) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q % 6 = 5 ∧ r % 6 = 5 ∧ q + r = 2 * 579 :=
  have _ := hk; have _ := hk2; absurd hm (by decide)
private theorem exists_580 (hm : 580 % 6 = 5) (hk : ¬ Nat.Prime 580) (hk2 : ¬ (2 * 580 - 3).Prime) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q % 6 = 5 ∧ r % 6 = 5 ∧ q + r = 2 * 580 :=
  have _ := hk; have _ := hk2; absurd hm (by decide)
private theorem exists_581 (hm : 581 % 6 = 5) (hk : ¬ Nat.Prime 581) (hk2 : ¬ (2 * 581 - 3).Prime) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q % 6 = 5 ∧ r % 6 = 5 ∧ q + r = 2 * 581 :=
  ⟨11, 1151, (by norm_num), (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_582 (hm : 582 % 6 = 5) (hk : ¬ Nat.Prime 582) (hk2 : ¬ (2 * 582 - 3).Prime) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q % 6 = 5 ∧ r % 6 = 5 ∧ q + r = 2 * 582 :=
  have _ := hk; have _ := hk2; absurd hm (by decide)
private theorem exists_583 (hm : 583 % 6 = 5) (hk : ¬ Nat.Prime 583) (hk2 : ¬ (2 * 583 - 3).Prime) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q % 6 = 5 ∧ r % 6 = 5 ∧ q + r = 2 * 583 :=
  have _ := hk; have _ := hk2; absurd hm (by decide)
private theorem exists_584 (hm : 584 % 6 = 5) (hk : ¬ Nat.Prime 584) (hk2 : ¬ (2 * 584 - 3).Prime) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q % 6 = 5 ∧ r % 6 = 5 ∧ q + r = 2 * 584 :=
  have _ := hk; have _ := hk2; absurd hm (by decide)
private theorem exists_585 (hm : 585 % 6 = 5) (hk : ¬ Nat.Prime 585) (hk2 : ¬ (2 * 585 - 3).Prime) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q % 6 = 5 ∧ r % 6 = 5 ∧ q + r = 2 * 585 :=
  have _ := hk; have _ := hk2; absurd hm (by decide)
private theorem exists_586 (hm : 586 % 6 = 5) (hk : ¬ Nat.Prime 586) (hk2 : ¬ (2 * 586 - 3).Prime) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q % 6 = 5 ∧ r % 6 = 5 ∧ q + r = 2 * 586 :=
  have _ := hk; have _ := hk2; absurd hm (by decide)
private theorem exists_587 (hm : 587 % 6 = 5) (hk : ¬ Nat.Prime 587) (hk2 : ¬ (2 * 587 - 3).Prime) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q % 6 = 5 ∧ r % 6 = 5 ∧ q + r = 2 * 587 :=
  have _ := hm; have _ := hk2; absurd hk (by norm_num)
private theorem exists_588 (hm : 588 % 6 = 5) (hk : ¬ Nat.Prime 588) (hk2 : ¬ (2 * 588 - 3).Prime) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q % 6 = 5 ∧ r % 6 = 5 ∧ q + r = 2 * 588 :=
  have _ := hk; have _ := hk2; absurd hm (by decide)
private theorem exists_589 (hm : 589 % 6 = 5) (hk : ¬ Nat.Prime 589) (hk2 : ¬ (2 * 589 - 3).Prime) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q % 6 = 5 ∧ r % 6 = 5 ∧ q + r = 2 * 589 :=
  have _ := hk; have _ := hk2; absurd hm (by decide)
private theorem exists_590 (hm : 590 % 6 = 5) (hk : ¬ Nat.Prime 590) (hk2 : ¬ (2 * 590 - 3).Prime) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q % 6 = 5 ∧ r % 6 = 5 ∧ q + r = 2 * 590 :=
  have _ := hk; have _ := hk2; absurd hm (by decide)
private theorem exists_591 (hm : 591 % 6 = 5) (hk : ¬ Nat.Prime 591) (hk2 : ¬ (2 * 591 - 3).Prime) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q % 6 = 5 ∧ r % 6 = 5 ∧ q + r = 2 * 591 :=
  have _ := hk; have _ := hk2; absurd hm (by decide)
private theorem exists_592 (hm : 592 % 6 = 5) (hk : ¬ Nat.Prime 592) (hk2 : ¬ (2 * 592 - 3).Prime) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q % 6 = 5 ∧ r % 6 = 5 ∧ q + r = 2 * 592 :=
  have _ := hk; have _ := hk2; absurd hm (by decide)
private theorem exists_593 (hm : 593 % 6 = 5) (hk : ¬ Nat.Prime 593) (hk2 : ¬ (2 * 593 - 3).Prime) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q % 6 = 5 ∧ r % 6 = 5 ∧ q + r = 2 * 593 :=
  have _ := hm; have _ := hk2; absurd hk (by norm_num)
private theorem exists_594 (hm : 594 % 6 = 5) (hk : ¬ Nat.Prime 594) (hk2 : ¬ (2 * 594 - 3).Prime) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q % 6 = 5 ∧ r % 6 = 5 ∧ q + r = 2 * 594 :=
  have _ := hk; have _ := hk2; absurd hm (by decide)
private theorem exists_595 (hm : 595 % 6 = 5) (hk : ¬ Nat.Prime 595) (hk2 : ¬ (2 * 595 - 3).Prime) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q % 6 = 5 ∧ r % 6 = 5 ∧ q + r = 2 * 595 :=
  have _ := hk; have _ := hk2; absurd hm (by decide)
private theorem exists_596 (hm : 596 % 6 = 5) (hk : ¬ Nat.Prime 596) (hk2 : ¬ (2 * 596 - 3).Prime) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q % 6 = 5 ∧ r % 6 = 5 ∧ q + r = 2 * 596 :=
  have _ := hk; have _ := hk2; absurd hm (by decide)
private theorem exists_597 (hm : 597 % 6 = 5) (hk : ¬ Nat.Prime 597) (hk2 : ¬ (2 * 597 - 3).Prime) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q % 6 = 5 ∧ r % 6 = 5 ∧ q + r = 2 * 597 :=
  have _ := hk; have _ := hk2; absurd hm (by decide)
private theorem exists_598 (hm : 598 % 6 = 5) (hk : ¬ Nat.Prime 598) (hk2 : ¬ (2 * 598 - 3).Prime) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q % 6 = 5 ∧ r % 6 = 5 ∧ q + r = 2 * 598 :=
  have _ := hk; have _ := hk2; absurd hm (by decide)
private theorem exists_599 (hm : 599 % 6 = 5) (hk : ¬ Nat.Prime 599) (hk2 : ¬ (2 * 599 - 3).Prime) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q % 6 = 5 ∧ r % 6 = 5 ∧ q + r = 2 * 599 :=
  have _ := hm; have _ := hk2; absurd hk (by norm_num)
private theorem exists_600 (hm : 600 % 6 = 5) (hk : ¬ Nat.Prime 600) (hk2 : ¬ (2 * 600 - 3).Prime) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q % 6 = 5 ∧ r % 6 = 5 ∧ q + r = 2 * 600 :=
  have _ := hk; have _ := hk2; absurd hm (by decide)
private theorem exists_601 (hm : 601 % 6 = 5) (hk : ¬ Nat.Prime 601) (hk2 : ¬ (2 * 601 - 3).Prime) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q % 6 = 5 ∧ r % 6 = 5 ∧ q + r = 2 * 601 :=
  have _ := hk; have _ := hk2; absurd hm (by decide)
private theorem exists_602 (hm : 602 % 6 = 5) (hk : ¬ Nat.Prime 602) (hk2 : ¬ (2 * 602 - 3).Prime) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q % 6 = 5 ∧ r % 6 = 5 ∧ q + r = 2 * 602 :=
  have _ := hk; have _ := hk2; absurd hm (by decide)

private theorem block_453_477 (k : ℕ) (hlo : 453 ≤ k) (hhi : k ≤ 477) (h0 : k % 6 = 5) (h1 : ¬ Nat.Prime k) (h2 : ¬ (2 * k - 3).Prime) :
    ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q % 6 = 5 ∧ r % 6 = 5 ∧ q + r = 2 * k := by
  interval_cases k
  · exact exists_453 h0 h1 h2
  · exact exists_454 h0 h1 h2
  · exact exists_455 h0 h1 h2
  · exact exists_456 h0 h1 h2
  · exact exists_457 h0 h1 h2
  · exact exists_458 h0 h1 h2
  · exact exists_459 h0 h1 h2
  · exact exists_460 h0 h1 h2
  · exact exists_461 h0 h1 h2
  · exact exists_462 h0 h1 h2
  · exact exists_463 h0 h1 h2
  · exact exists_464 h0 h1 h2
  · exact exists_465 h0 h1 h2
  · exact exists_466 h0 h1 h2
  · exact exists_467 h0 h1 h2
  · exact exists_468 h0 h1 h2
  · exact exists_469 h0 h1 h2
  · exact exists_470 h0 h1 h2
  · exact exists_471 h0 h1 h2
  · exact exists_472 h0 h1 h2
  · exact exists_473 h0 h1 h2
  · exact exists_474 h0 h1 h2
  · exact exists_475 h0 h1 h2
  · exact exists_476 h0 h1 h2
  · exact exists_477 h0 h1 h2
private theorem block_478_502 (k : ℕ) (hlo : 478 ≤ k) (hhi : k ≤ 502) (h0 : k % 6 = 5) (h1 : ¬ Nat.Prime k) (h2 : ¬ (2 * k - 3).Prime) :
    ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q % 6 = 5 ∧ r % 6 = 5 ∧ q + r = 2 * k := by
  interval_cases k
  · exact exists_478 h0 h1 h2
  · exact exists_479 h0 h1 h2
  · exact exists_480 h0 h1 h2
  · exact exists_481 h0 h1 h2
  · exact exists_482 h0 h1 h2
  · exact exists_483 h0 h1 h2
  · exact exists_484 h0 h1 h2
  · exact exists_485 h0 h1 h2
  · exact exists_486 h0 h1 h2
  · exact exists_487 h0 h1 h2
  · exact exists_488 h0 h1 h2
  · exact exists_489 h0 h1 h2
  · exact exists_490 h0 h1 h2
  · exact exists_491 h0 h1 h2
  · exact exists_492 h0 h1 h2
  · exact exists_493 h0 h1 h2
  · exact exists_494 h0 h1 h2
  · exact exists_495 h0 h1 h2
  · exact exists_496 h0 h1 h2
  · exact exists_497 h0 h1 h2
  · exact exists_498 h0 h1 h2
  · exact exists_499 h0 h1 h2
  · exact exists_500 h0 h1 h2
  · exact exists_501 h0 h1 h2
  · exact exists_502 h0 h1 h2
private theorem block_503_527 (k : ℕ) (hlo : 503 ≤ k) (hhi : k ≤ 527) (h0 : k % 6 = 5) (h1 : ¬ Nat.Prime k) (h2 : ¬ (2 * k - 3).Prime) :
    ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q % 6 = 5 ∧ r % 6 = 5 ∧ q + r = 2 * k := by
  interval_cases k
  · exact exists_503 h0 h1 h2
  · exact exists_504 h0 h1 h2
  · exact exists_505 h0 h1 h2
  · exact exists_506 h0 h1 h2
  · exact exists_507 h0 h1 h2
  · exact exists_508 h0 h1 h2
  · exact exists_509 h0 h1 h2
  · exact exists_510 h0 h1 h2
  · exact exists_511 h0 h1 h2
  · exact exists_512 h0 h1 h2
  · exact exists_513 h0 h1 h2
  · exact exists_514 h0 h1 h2
  · exact exists_515 h0 h1 h2
  · exact exists_516 h0 h1 h2
  · exact exists_517 h0 h1 h2
  · exact exists_518 h0 h1 h2
  · exact exists_519 h0 h1 h2
  · exact exists_520 h0 h1 h2
  · exact exists_521 h0 h1 h2
  · exact exists_522 h0 h1 h2
  · exact exists_523 h0 h1 h2
  · exact exists_524 h0 h1 h2
  · exact exists_525 h0 h1 h2
  · exact exists_526 h0 h1 h2
  · exact exists_527 h0 h1 h2
private theorem block_528_552 (k : ℕ) (hlo : 528 ≤ k) (hhi : k ≤ 552) (h0 : k % 6 = 5) (h1 : ¬ Nat.Prime k) (h2 : ¬ (2 * k - 3).Prime) :
    ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q % 6 = 5 ∧ r % 6 = 5 ∧ q + r = 2 * k := by
  interval_cases k
  · exact exists_528 h0 h1 h2
  · exact exists_529 h0 h1 h2
  · exact exists_530 h0 h1 h2
  · exact exists_531 h0 h1 h2
  · exact exists_532 h0 h1 h2
  · exact exists_533 h0 h1 h2
  · exact exists_534 h0 h1 h2
  · exact exists_535 h0 h1 h2
  · exact exists_536 h0 h1 h2
  · exact exists_537 h0 h1 h2
  · exact exists_538 h0 h1 h2
  · exact exists_539 h0 h1 h2
  · exact exists_540 h0 h1 h2
  · exact exists_541 h0 h1 h2
  · exact exists_542 h0 h1 h2
  · exact exists_543 h0 h1 h2
  · exact exists_544 h0 h1 h2
  · exact exists_545 h0 h1 h2
  · exact exists_546 h0 h1 h2
  · exact exists_547 h0 h1 h2
  · exact exists_548 h0 h1 h2
  · exact exists_549 h0 h1 h2
  · exact exists_550 h0 h1 h2
  · exact exists_551 h0 h1 h2
  · exact exists_552 h0 h1 h2
private theorem block_553_577 (k : ℕ) (hlo : 553 ≤ k) (hhi : k ≤ 577) (h0 : k % 6 = 5) (h1 : ¬ Nat.Prime k) (h2 : ¬ (2 * k - 3).Prime) :
    ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q % 6 = 5 ∧ r % 6 = 5 ∧ q + r = 2 * k := by
  interval_cases k
  · exact exists_553 h0 h1 h2
  · exact exists_554 h0 h1 h2
  · exact exists_555 h0 h1 h2
  · exact exists_556 h0 h1 h2
  · exact exists_557 h0 h1 h2
  · exact exists_558 h0 h1 h2
  · exact exists_559 h0 h1 h2
  · exact exists_560 h0 h1 h2
  · exact exists_561 h0 h1 h2
  · exact exists_562 h0 h1 h2
  · exact exists_563 h0 h1 h2
  · exact exists_564 h0 h1 h2
  · exact exists_565 h0 h1 h2
  · exact exists_566 h0 h1 h2
  · exact exists_567 h0 h1 h2
  · exact exists_568 h0 h1 h2
  · exact exists_569 h0 h1 h2
  · exact exists_570 h0 h1 h2
  · exact exists_571 h0 h1 h2
  · exact exists_572 h0 h1 h2
  · exact exists_573 h0 h1 h2
  · exact exists_574 h0 h1 h2
  · exact exists_575 h0 h1 h2
  · exact exists_576 h0 h1 h2
  · exact exists_577 h0 h1 h2
private theorem block_578_602 (k : ℕ) (hlo : 578 ≤ k) (hhi : k ≤ 602) (h0 : k % 6 = 5) (h1 : ¬ Nat.Prime k) (h2 : ¬ (2 * k - 3).Prime) :
    ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q % 6 = 5 ∧ r % 6 = 5 ∧ q + r = 2 * k := by
  interval_cases k
  · exact exists_578 h0 h1 h2
  · exact exists_579 h0 h1 h2
  · exact exists_580 h0 h1 h2
  · exact exists_581 h0 h1 h2
  · exact exists_582 h0 h1 h2
  · exact exists_583 h0 h1 h2
  · exact exists_584 h0 h1 h2
  · exact exists_585 h0 h1 h2
  · exact exists_586 h0 h1 h2
  · exact exists_587 h0 h1 h2
  · exact exists_588 h0 h1 h2
  · exact exists_589 h0 h1 h2
  · exact exists_590 h0 h1 h2
  · exact exists_591 h0 h1 h2
  · exact exists_592 h0 h1 h2
  · exact exists_593 h0 h1 h2
  · exact exists_594 h0 h1 h2
  · exact exists_595 h0 h1 h2
  · exact exists_596 h0 h1 h2
  · exact exists_597 h0 h1 h2
  · exact exists_598 h0 h1 h2
  · exact exists_599 h0 h1 h2
  · exact exists_600 h0 h1 h2
  · exact exists_601 h0 h1 h2
  · exact exists_602 h0 h1 h2

private theorem of_range (k : ℕ) (hlo : 453 ≤ k) (hN : k ≤ 602) (h0 : k % 6 = 5) (h1 : ¬ Nat.Prime k) (h2 : ¬ (2 * k - 3).Prime) :
    ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q % 6 = 5 ∧ r % 6 = 5 ∧ q + r = 2 * k := by
  rcases Nat.lt_or_ge k 478 with h478 | h478
  · exact block_453_477 k hlo (Nat.lt_succ_iff.mp h478) h0 h1 h2
  rcases Nat.lt_or_ge k 503 with h503 | h503
  · exact block_478_502 k h478 (Nat.lt_succ_iff.mp h503) h0 h1 h2
  rcases Nat.lt_or_ge k 528 with h528 | h528
  · exact block_503_527 k h503 (Nat.lt_succ_iff.mp h528) h0 h1 h2
  rcases Nat.lt_or_ge k 553 with h553 | h553
  · exact block_528_552 k h528 (Nat.lt_succ_iff.mp h553) h0 h1 h2
  rcases Nat.lt_or_ge k 578 with h578 | h578
  · exact block_553_577 k h553 (Nat.lt_succ_iff.mp h578) h0 h1 h2
  exact block_578_602 k h578 hN h0 h1 h2

def H1 : Prop := ∀ k : ℕ, 452 < k → k ≤ 602 → k % 6 = 5 → ¬ Nat.Prime k → ¬ (2 * k - 3).Prime → ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q % 6 = 5 ∧ r % 6 = 5 ∧ q + r = 2 * k

def H2 : Prop := ∀ k : ℕ, 602 < k → k % 6 = 5 → ¬ Nat.Prime k → ¬ (2 * k - 3).Prime → ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q % 6 = 5 ∧ r % 6 = 5 ∧ q + r = 2 * k

theorem H1_holds : H1 := by
  intro k hlo hhi h0 h1 h2
  have hl : 453 ≤ k := by omega
  exact of_range k hl hhi h0 h1 h2

theorem main : H1 → H2 → OMA.R_oeis_a083339_R1_H2_R1_H3_R1_H2_R1.H2 := by
  intro h1 h2 k hlo a0 a1 a2
  by_cases hle : k ≤ 602
  · exact h1 k hlo hle a0 a1 a2
  · exact h2 k (by omega) a0 a1 a2

end OMA.R_oeis_a083339_R1_H2_R1_H3_R1_H2_R1_H2_R1

import OMAReductions.R_oeis_a100593_R3_H1_R1_H2_R1
import Mathlib

/-! Threshold split for H2 of oeis-a100593.R3.H1.R1.H2.R1 at n = 617 (cases in [468, 617]). -/

namespace OMA.R_oeis_a100593_R3_H1_R1_H2_R1_H2_R1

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

private theorem exists_468 (he : Even 468) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ p + q = 468 :=
  ⟨5, 463, (by norm_num), (by norm_num), by norm_num, by norm_num⟩
private theorem exists_469 (he : Even 469) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ p + q = 469 :=
  absurd he (by decide)
private theorem exists_470 (he : Even 470) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ p + q = 470 :=
  ⟨3, 467, (by norm_num), (by norm_num), by norm_num, by norm_num⟩
private theorem exists_471 (he : Even 471) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ p + q = 471 :=
  absurd he (by decide)
private theorem exists_472 (he : Even 472) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ p + q = 472 :=
  ⟨5, 467, (by norm_num), (by norm_num), by norm_num, by norm_num⟩
private theorem exists_473 (he : Even 473) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ p + q = 473 :=
  absurd he (by decide)
private theorem exists_474 (he : Even 474) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ p + q = 474 :=
  ⟨7, 467, (by norm_num), (by norm_num), by norm_num, by norm_num⟩
private theorem exists_475 (he : Even 475) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ p + q = 475 :=
  absurd he (by decide)
private theorem exists_476 (he : Even 476) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ p + q = 476 :=
  ⟨13, 463, (by norm_num), (by norm_num), by norm_num, by norm_num⟩
private theorem exists_477 (he : Even 477) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ p + q = 477 :=
  absurd he (by decide)
private theorem exists_478 (he : Even 478) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ p + q = 478 :=
  ⟨11, 467, (by norm_num), (by norm_num), by norm_num, by norm_num⟩
private theorem exists_479 (he : Even 479) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ p + q = 479 :=
  absurd he (by decide)
private theorem exists_480 (he : Even 480) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ p + q = 480 :=
  ⟨13, 467, (by norm_num), (by norm_num), by norm_num, by norm_num⟩
private theorem exists_481 (he : Even 481) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ p + q = 481 :=
  absurd he (by decide)
private theorem exists_482 (he : Even 482) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ p + q = 482 :=
  ⟨3, 479, (by norm_num), (by norm_num), by norm_num, by norm_num⟩
private theorem exists_483 (he : Even 483) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ p + q = 483 :=
  absurd he (by decide)
private theorem exists_484 (he : Even 484) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ p + q = 484 :=
  ⟨5, 479, (by norm_num), (by norm_num), by norm_num, by norm_num⟩
private theorem exists_485 (he : Even 485) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ p + q = 485 :=
  absurd he (by decide)
private theorem exists_486 (he : Even 486) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ p + q = 486 :=
  ⟨7, 479, (by norm_num), (by norm_num), by norm_num, by norm_num⟩
private theorem exists_487 (he : Even 487) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ p + q = 487 :=
  absurd he (by decide)
private theorem exists_488 (he : Even 488) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ p + q = 488 :=
  ⟨31, 457, (by norm_num), (by norm_num), by norm_num, by norm_num⟩
private theorem exists_489 (he : Even 489) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ p + q = 489 :=
  absurd he (by decide)
private theorem exists_490 (he : Even 490) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ p + q = 490 :=
  ⟨3, 487, (by norm_num), (by norm_num), by norm_num, by norm_num⟩
private theorem exists_491 (he : Even 491) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ p + q = 491 :=
  absurd he (by decide)
private theorem exists_492 (he : Even 492) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ p + q = 492 :=
  ⟨5, 487, (by norm_num), (by norm_num), by norm_num, by norm_num⟩
private theorem exists_493 (he : Even 493) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ p + q = 493 :=
  absurd he (by decide)
private theorem exists_494 (he : Even 494) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ p + q = 494 :=
  ⟨3, 491, (by norm_num), (by norm_num), by norm_num, by norm_num⟩
private theorem exists_495 (he : Even 495) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ p + q = 495 :=
  absurd he (by decide)
private theorem exists_496 (he : Even 496) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ p + q = 496 :=
  ⟨5, 491, (by norm_num), (by norm_num), by norm_num, by norm_num⟩
private theorem exists_497 (he : Even 497) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ p + q = 497 :=
  absurd he (by decide)
private theorem exists_498 (he : Even 498) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ p + q = 498 :=
  ⟨7, 491, (by norm_num), (by norm_num), by norm_num, by norm_num⟩
private theorem exists_499 (he : Even 499) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ p + q = 499 :=
  absurd he (by decide)
private theorem exists_500 (he : Even 500) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ p + q = 500 :=
  ⟨13, 487, (by norm_num), (by norm_num), by norm_num, by norm_num⟩
private theorem exists_501 (he : Even 501) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ p + q = 501 :=
  absurd he (by decide)
private theorem exists_502 (he : Even 502) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ p + q = 502 :=
  ⟨3, 499, (by norm_num), (by norm_num), by norm_num, by norm_num⟩
private theorem exists_503 (he : Even 503) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ p + q = 503 :=
  absurd he (by decide)
private theorem exists_504 (he : Even 504) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ p + q = 504 :=
  ⟨5, 499, (by norm_num), (by norm_num), by norm_num, by norm_num⟩
private theorem exists_505 (he : Even 505) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ p + q = 505 :=
  absurd he (by decide)
private theorem exists_506 (he : Even 506) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ p + q = 506 :=
  ⟨3, 503, (by norm_num), (by norm_num), by norm_num, by norm_num⟩
private theorem exists_507 (he : Even 507) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ p + q = 507 :=
  absurd he (by decide)
private theorem exists_508 (he : Even 508) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ p + q = 508 :=
  ⟨5, 503, (by norm_num), (by norm_num), by norm_num, by norm_num⟩
private theorem exists_509 (he : Even 509) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ p + q = 509 :=
  absurd he (by decide)
private theorem exists_510 (he : Even 510) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ p + q = 510 :=
  ⟨7, 503, (by norm_num), (by norm_num), by norm_num, by norm_num⟩
private theorem exists_511 (he : Even 511) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ p + q = 511 :=
  absurd he (by decide)
private theorem exists_512 (he : Even 512) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ p + q = 512 :=
  ⟨3, 509, (by norm_num), (by norm_num), by norm_num, by norm_num⟩
private theorem exists_513 (he : Even 513) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ p + q = 513 :=
  absurd he (by decide)
private theorem exists_514 (he : Even 514) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ p + q = 514 :=
  ⟨5, 509, (by norm_num), (by norm_num), by norm_num, by norm_num⟩
private theorem exists_515 (he : Even 515) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ p + q = 515 :=
  absurd he (by decide)
private theorem exists_516 (he : Even 516) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ p + q = 516 :=
  ⟨7, 509, (by norm_num), (by norm_num), by norm_num, by norm_num⟩
private theorem exists_517 (he : Even 517) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ p + q = 517 :=
  absurd he (by decide)
private theorem exists_518 (he : Even 518) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ p + q = 518 :=
  ⟨19, 499, (by norm_num), (by norm_num), by norm_num, by norm_num⟩
private theorem exists_519 (he : Even 519) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ p + q = 519 :=
  absurd he (by decide)
private theorem exists_520 (he : Even 520) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ p + q = 520 :=
  ⟨11, 509, (by norm_num), (by norm_num), by norm_num, by norm_num⟩
private theorem exists_521 (he : Even 521) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ p + q = 521 :=
  absurd he (by decide)
private theorem exists_522 (he : Even 522) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ p + q = 522 :=
  ⟨13, 509, (by norm_num), (by norm_num), by norm_num, by norm_num⟩
private theorem exists_523 (he : Even 523) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ p + q = 523 :=
  absurd he (by decide)
private theorem exists_524 (he : Even 524) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ p + q = 524 :=
  ⟨3, 521, (by norm_num), (by norm_num), by norm_num, by norm_num⟩
private theorem exists_525 (he : Even 525) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ p + q = 525 :=
  absurd he (by decide)
private theorem exists_526 (he : Even 526) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ p + q = 526 :=
  ⟨3, 523, (by norm_num), (by norm_num), by norm_num, by norm_num⟩
private theorem exists_527 (he : Even 527) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ p + q = 527 :=
  absurd he (by decide)
private theorem exists_528 (he : Even 528) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ p + q = 528 :=
  ⟨5, 523, (by norm_num), (by norm_num), by norm_num, by norm_num⟩
private theorem exists_529 (he : Even 529) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ p + q = 529 :=
  absurd he (by decide)
private theorem exists_530 (he : Even 530) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ p + q = 530 :=
  ⟨7, 523, (by norm_num), (by norm_num), by norm_num, by norm_num⟩
private theorem exists_531 (he : Even 531) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ p + q = 531 :=
  absurd he (by decide)
private theorem exists_532 (he : Even 532) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ p + q = 532 :=
  ⟨11, 521, (by norm_num), (by norm_num), by norm_num, by norm_num⟩
private theorem exists_533 (he : Even 533) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ p + q = 533 :=
  absurd he (by decide)
private theorem exists_534 (he : Even 534) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ p + q = 534 :=
  ⟨11, 523, (by norm_num), (by norm_num), by norm_num, by norm_num⟩
private theorem exists_535 (he : Even 535) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ p + q = 535 :=
  absurd he (by decide)
private theorem exists_536 (he : Even 536) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ p + q = 536 :=
  ⟨13, 523, (by norm_num), (by norm_num), by norm_num, by norm_num⟩
private theorem exists_537 (he : Even 537) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ p + q = 537 :=
  absurd he (by decide)
private theorem exists_538 (he : Even 538) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ p + q = 538 :=
  ⟨17, 521, (by norm_num), (by norm_num), by norm_num, by norm_num⟩
private theorem exists_539 (he : Even 539) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ p + q = 539 :=
  absurd he (by decide)
private theorem exists_540 (he : Even 540) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ p + q = 540 :=
  ⟨17, 523, (by norm_num), (by norm_num), by norm_num, by norm_num⟩
private theorem exists_541 (he : Even 541) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ p + q = 541 :=
  absurd he (by decide)
private theorem exists_542 (he : Even 542) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ p + q = 542 :=
  ⟨19, 523, (by norm_num), (by norm_num), by norm_num, by norm_num⟩
private theorem exists_543 (he : Even 543) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ p + q = 543 :=
  absurd he (by decide)
private theorem exists_544 (he : Even 544) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ p + q = 544 :=
  ⟨3, 541, (by norm_num), (by norm_num), by norm_num, by norm_num⟩
private theorem exists_545 (he : Even 545) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ p + q = 545 :=
  absurd he (by decide)
private theorem exists_546 (he : Even 546) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ p + q = 546 :=
  ⟨5, 541, (by norm_num), (by norm_num), by norm_num, by norm_num⟩
private theorem exists_547 (he : Even 547) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ p + q = 547 :=
  absurd he (by decide)
private theorem exists_548 (he : Even 548) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ p + q = 548 :=
  ⟨7, 541, (by norm_num), (by norm_num), by norm_num, by norm_num⟩
private theorem exists_549 (he : Even 549) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ p + q = 549 :=
  absurd he (by decide)
private theorem exists_550 (he : Even 550) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ p + q = 550 :=
  ⟨3, 547, (by norm_num), (by norm_num), by norm_num, by norm_num⟩
private theorem exists_551 (he : Even 551) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ p + q = 551 :=
  absurd he (by decide)
private theorem exists_552 (he : Even 552) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ p + q = 552 :=
  ⟨5, 547, (by norm_num), (by norm_num), by norm_num, by norm_num⟩
private theorem exists_553 (he : Even 553) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ p + q = 553 :=
  absurd he (by decide)
private theorem exists_554 (he : Even 554) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ p + q = 554 :=
  ⟨7, 547, (by norm_num), (by norm_num), by norm_num, by norm_num⟩
private theorem exists_555 (he : Even 555) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ p + q = 555 :=
  absurd he (by decide)
private theorem exists_556 (he : Even 556) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ p + q = 556 :=
  ⟨47, 509, (by norm_num), (by norm_num), by norm_num, by norm_num⟩
private theorem exists_557 (he : Even 557) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ p + q = 557 :=
  absurd he (by decide)
private theorem exists_558 (he : Even 558) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ p + q = 558 :=
  ⟨11, 547, (by norm_num), (by norm_num), by norm_num, by norm_num⟩
private theorem exists_559 (he : Even 559) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ p + q = 559 :=
  absurd he (by decide)
private theorem exists_560 (he : Even 560) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ p + q = 560 :=
  ⟨3, 557, (by norm_num), (by norm_num), by norm_num, by norm_num⟩
private theorem exists_561 (he : Even 561) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ p + q = 561 :=
  absurd he (by decide)
private theorem exists_562 (he : Even 562) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ p + q = 562 :=
  ⟨5, 557, (by norm_num), (by norm_num), by norm_num, by norm_num⟩
private theorem exists_563 (he : Even 563) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ p + q = 563 :=
  absurd he (by decide)
private theorem exists_564 (he : Even 564) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ p + q = 564 :=
  ⟨7, 557, (by norm_num), (by norm_num), by norm_num, by norm_num⟩
private theorem exists_565 (he : Even 565) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ p + q = 565 :=
  absurd he (by decide)
private theorem exists_566 (he : Even 566) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ p + q = 566 :=
  ⟨3, 563, (by norm_num), (by norm_num), by norm_num, by norm_num⟩
private theorem exists_567 (he : Even 567) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ p + q = 567 :=
  absurd he (by decide)
private theorem exists_568 (he : Even 568) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ p + q = 568 :=
  ⟨5, 563, (by norm_num), (by norm_num), by norm_num, by norm_num⟩
private theorem exists_569 (he : Even 569) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ p + q = 569 :=
  absurd he (by decide)
private theorem exists_570 (he : Even 570) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ p + q = 570 :=
  ⟨7, 563, (by norm_num), (by norm_num), by norm_num, by norm_num⟩
private theorem exists_571 (he : Even 571) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ p + q = 571 :=
  absurd he (by decide)
private theorem exists_572 (he : Even 572) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ p + q = 572 :=
  ⟨3, 569, (by norm_num), (by norm_num), by norm_num, by norm_num⟩
private theorem exists_573 (he : Even 573) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ p + q = 573 :=
  absurd he (by decide)
private theorem exists_574 (he : Even 574) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ p + q = 574 :=
  ⟨3, 571, (by norm_num), (by norm_num), by norm_num, by norm_num⟩
private theorem exists_575 (he : Even 575) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ p + q = 575 :=
  absurd he (by decide)
private theorem exists_576 (he : Even 576) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ p + q = 576 :=
  ⟨5, 571, (by norm_num), (by norm_num), by norm_num, by norm_num⟩
private theorem exists_577 (he : Even 577) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ p + q = 577 :=
  absurd he (by decide)
private theorem exists_578 (he : Even 578) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ p + q = 578 :=
  ⟨7, 571, (by norm_num), (by norm_num), by norm_num, by norm_num⟩
private theorem exists_579 (he : Even 579) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ p + q = 579 :=
  absurd he (by decide)
private theorem exists_580 (he : Even 580) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ p + q = 580 :=
  ⟨3, 577, (by norm_num), (by norm_num), by norm_num, by norm_num⟩
private theorem exists_581 (he : Even 581) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ p + q = 581 :=
  absurd he (by decide)
private theorem exists_582 (he : Even 582) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ p + q = 582 :=
  ⟨5, 577, (by norm_num), (by norm_num), by norm_num, by norm_num⟩
private theorem exists_583 (he : Even 583) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ p + q = 583 :=
  absurd he (by decide)
private theorem exists_584 (he : Even 584) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ p + q = 584 :=
  ⟨7, 577, (by norm_num), (by norm_num), by norm_num, by norm_num⟩
private theorem exists_585 (he : Even 585) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ p + q = 585 :=
  absurd he (by decide)
private theorem exists_586 (he : Even 586) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ p + q = 586 :=
  ⟨17, 569, (by norm_num), (by norm_num), by norm_num, by norm_num⟩
private theorem exists_587 (he : Even 587) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ p + q = 587 :=
  absurd he (by decide)
private theorem exists_588 (he : Even 588) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ p + q = 588 :=
  ⟨11, 577, (by norm_num), (by norm_num), by norm_num, by norm_num⟩
private theorem exists_589 (he : Even 589) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ p + q = 589 :=
  absurd he (by decide)
private theorem exists_590 (he : Even 590) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ p + q = 590 :=
  ⟨3, 587, (by norm_num), (by norm_num), by norm_num, by norm_num⟩
private theorem exists_591 (he : Even 591) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ p + q = 591 :=
  absurd he (by decide)
private theorem exists_592 (he : Even 592) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ p + q = 592 :=
  ⟨5, 587, (by norm_num), (by norm_num), by norm_num, by norm_num⟩
private theorem exists_593 (he : Even 593) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ p + q = 593 :=
  absurd he (by decide)
private theorem exists_594 (he : Even 594) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ p + q = 594 :=
  ⟨7, 587, (by norm_num), (by norm_num), by norm_num, by norm_num⟩
private theorem exists_595 (he : Even 595) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ p + q = 595 :=
  absurd he (by decide)
private theorem exists_596 (he : Even 596) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ p + q = 596 :=
  ⟨3, 593, (by norm_num), (by norm_num), by norm_num, by norm_num⟩
private theorem exists_597 (he : Even 597) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ p + q = 597 :=
  absurd he (by decide)
private theorem exists_598 (he : Even 598) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ p + q = 598 :=
  ⟨5, 593, (by norm_num), (by norm_num), by norm_num, by norm_num⟩
private theorem exists_599 (he : Even 599) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ p + q = 599 :=
  absurd he (by decide)
private theorem exists_600 (he : Even 600) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ p + q = 600 :=
  ⟨7, 593, (by norm_num), (by norm_num), by norm_num, by norm_num⟩
private theorem exists_601 (he : Even 601) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ p + q = 601 :=
  absurd he (by decide)
private theorem exists_602 (he : Even 602) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ p + q = 602 :=
  ⟨3, 599, (by norm_num), (by norm_num), by norm_num, by norm_num⟩
private theorem exists_603 (he : Even 603) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ p + q = 603 :=
  absurd he (by decide)
private theorem exists_604 (he : Even 604) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ p + q = 604 :=
  ⟨3, 601, (by norm_num), (by norm_num), by norm_num, by norm_num⟩
private theorem exists_605 (he : Even 605) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ p + q = 605 :=
  absurd he (by decide)
private theorem exists_606 (he : Even 606) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ p + q = 606 :=
  ⟨5, 601, (by norm_num), (by norm_num), by norm_num, by norm_num⟩
private theorem exists_607 (he : Even 607) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ p + q = 607 :=
  absurd he (by decide)
private theorem exists_608 (he : Even 608) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ p + q = 608 :=
  ⟨7, 601, (by norm_num), (by norm_num), by norm_num, by norm_num⟩
private theorem exists_609 (he : Even 609) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ p + q = 609 :=
  absurd he (by decide)
private theorem exists_610 (he : Even 610) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ p + q = 610 :=
  ⟨3, 607, (by norm_num), (by norm_num), by norm_num, by norm_num⟩
private theorem exists_611 (he : Even 611) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ p + q = 611 :=
  absurd he (by decide)
private theorem exists_612 (he : Even 612) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ p + q = 612 :=
  ⟨5, 607, (by norm_num), (by norm_num), by norm_num, by norm_num⟩
private theorem exists_613 (he : Even 613) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ p + q = 613 :=
  absurd he (by decide)
private theorem exists_614 (he : Even 614) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ p + q = 614 :=
  ⟨7, 607, (by norm_num), (by norm_num), by norm_num, by norm_num⟩
private theorem exists_615 (he : Even 615) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ p + q = 615 :=
  absurd he (by decide)
private theorem exists_616 (he : Even 616) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ p + q = 616 :=
  ⟨3, 613, (by norm_num), (by norm_num), by norm_num, by norm_num⟩
private theorem exists_617 (he : Even 617) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ p + q = 617 :=
  absurd he (by decide)

private theorem block_468_492 (n : ℕ) (hlo : 468 ≤ n) (hhi : n ≤ 492) (h0 : Even n) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ p + q = n := by
  interval_cases n
  · exact exists_468 h0
  · exact exists_469 h0
  · exact exists_470 h0
  · exact exists_471 h0
  · exact exists_472 h0
  · exact exists_473 h0
  · exact exists_474 h0
  · exact exists_475 h0
  · exact exists_476 h0
  · exact exists_477 h0
  · exact exists_478 h0
  · exact exists_479 h0
  · exact exists_480 h0
  · exact exists_481 h0
  · exact exists_482 h0
  · exact exists_483 h0
  · exact exists_484 h0
  · exact exists_485 h0
  · exact exists_486 h0
  · exact exists_487 h0
  · exact exists_488 h0
  · exact exists_489 h0
  · exact exists_490 h0
  · exact exists_491 h0
  · exact exists_492 h0
private theorem block_493_517 (n : ℕ) (hlo : 493 ≤ n) (hhi : n ≤ 517) (h0 : Even n) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ p + q = n := by
  interval_cases n
  · exact exists_493 h0
  · exact exists_494 h0
  · exact exists_495 h0
  · exact exists_496 h0
  · exact exists_497 h0
  · exact exists_498 h0
  · exact exists_499 h0
  · exact exists_500 h0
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
private theorem block_518_542 (n : ℕ) (hlo : 518 ≤ n) (hhi : n ≤ 542) (h0 : Even n) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ p + q = n := by
  interval_cases n
  · exact exists_518 h0
  · exact exists_519 h0
  · exact exists_520 h0
  · exact exists_521 h0
  · exact exists_522 h0
  · exact exists_523 h0
  · exact exists_524 h0
  · exact exists_525 h0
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
private theorem block_543_567 (n : ℕ) (hlo : 543 ≤ n) (hhi : n ≤ 567) (h0 : Even n) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ p + q = n := by
  interval_cases n
  · exact exists_543 h0
  · exact exists_544 h0
  · exact exists_545 h0
  · exact exists_546 h0
  · exact exists_547 h0
  · exact exists_548 h0
  · exact exists_549 h0
  · exact exists_550 h0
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
private theorem block_568_592 (n : ℕ) (hlo : 568 ≤ n) (hhi : n ≤ 592) (h0 : Even n) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ p + q = n := by
  interval_cases n
  · exact exists_568 h0
  · exact exists_569 h0
  · exact exists_570 h0
  · exact exists_571 h0
  · exact exists_572 h0
  · exact exists_573 h0
  · exact exists_574 h0
  · exact exists_575 h0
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
private theorem block_593_617 (n : ℕ) (hlo : 593 ≤ n) (hhi : n ≤ 617) (h0 : Even n) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ p + q = n := by
  interval_cases n
  · exact exists_593 h0
  · exact exists_594 h0
  · exact exists_595 h0
  · exact exists_596 h0
  · exact exists_597 h0
  · exact exists_598 h0
  · exact exists_599 h0
  · exact exists_600 h0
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

private theorem of_range (n : ℕ) (hlo : 468 ≤ n) (hN : n ≤ 617) (h0 : Even n) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ p + q = n := by
  rcases Nat.lt_or_ge n 493 with h493 | h493
  · exact block_468_492 n hlo (Nat.lt_succ_iff.mp h493) h0
  rcases Nat.lt_or_ge n 518 with h518 | h518
  · exact block_493_517 n h493 (Nat.lt_succ_iff.mp h518) h0
  rcases Nat.lt_or_ge n 543 with h543 | h543
  · exact block_518_542 n h518 (Nat.lt_succ_iff.mp h543) h0
  rcases Nat.lt_or_ge n 568 with h568 | h568
  · exact block_543_567 n h543 (Nat.lt_succ_iff.mp h568) h0
  rcases Nat.lt_or_ge n 593 with h593 | h593
  · exact block_568_592 n h568 (Nat.lt_succ_iff.mp h593) h0
  exact block_593_617 n h593 hN h0

def H1 : Prop := ∀ n : ℕ, 467 < n → n ≤ 617 → Even n → ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ p + q = n

def H2 : Prop := ∀ n : ℕ, 617 < n → Even n → ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ p + q = n

theorem H1_holds : H1 := by
  intro n hlo hhi h0
  have hl : 468 ≤ n := by omega
  exact of_range n hl hhi h0

theorem main : H1 → H2 → OMA.R_oeis_a100593_R3_H1_R1_H2_R1.H2 := by
  intro h1 h2 n hlo a0
  by_cases hle : n ≤ 617
  · exact h1 n hlo hle a0
  · exact h2 n (by omega) a0

end OMA.R_oeis_a100593_R3_H1_R1_H2_R1_H2_R1

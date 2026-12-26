import OMAReductions.R_oeis_a083339_R1_H2_R1_H1_R1_H2_R1
import Mathlib

/-! Threshold split for H2 of oeis-a083339.R1.H2.R1.H1.R1.H2.R1 at k = 608 (cases in [459, 608]). -/

namespace OMA.R_oeis_a083339_R1_H2_R1_H1_R1_H2_R1_H2_R1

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

private theorem exists_459 (hm : 459 % 6 = 3) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q % 6 = 1 ∧ r % 6 = 5 ∧ q + r = 2 * 459 :=
  ⟨7, 911, (by norm_num), (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_460 (hm : 460 % 6 = 3) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q % 6 = 1 ∧ r % 6 = 5 ∧ q + r = 2 * 460 :=
  absurd hm (by decide)
private theorem exists_461 (hm : 461 % 6 = 3) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q % 6 = 1 ∧ r % 6 = 5 ∧ q + r = 2 * 461 :=
  absurd hm (by decide)
private theorem exists_462 (hm : 462 % 6 = 3) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q % 6 = 1 ∧ r % 6 = 5 ∧ q + r = 2 * 462 :=
  absurd hm (by decide)
private theorem exists_463 (hm : 463 % 6 = 3) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q % 6 = 1 ∧ r % 6 = 5 ∧ q + r = 2 * 463 :=
  absurd hm (by decide)
private theorem exists_464 (hm : 464 % 6 = 3) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q % 6 = 1 ∧ r % 6 = 5 ∧ q + r = 2 * 464 :=
  absurd hm (by decide)
private theorem exists_465 (hm : 465 % 6 = 3) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q % 6 = 1 ∧ r % 6 = 5 ∧ q + r = 2 * 465 :=
  ⟨19, 911, (by norm_num), (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_466 (hm : 466 % 6 = 3) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q % 6 = 1 ∧ r % 6 = 5 ∧ q + r = 2 * 466 :=
  absurd hm (by decide)
private theorem exists_467 (hm : 467 % 6 = 3) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q % 6 = 1 ∧ r % 6 = 5 ∧ q + r = 2 * 467 :=
  absurd hm (by decide)
private theorem exists_468 (hm : 468 % 6 = 3) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q % 6 = 1 ∧ r % 6 = 5 ∧ q + r = 2 * 468 :=
  absurd hm (by decide)
private theorem exists_469 (hm : 469 % 6 = 3) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q % 6 = 1 ∧ r % 6 = 5 ∧ q + r = 2 * 469 :=
  absurd hm (by decide)
private theorem exists_470 (hm : 470 % 6 = 3) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q % 6 = 1 ∧ r % 6 = 5 ∧ q + r = 2 * 470 :=
  absurd hm (by decide)
private theorem exists_471 (hm : 471 % 6 = 3) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q % 6 = 1 ∧ r % 6 = 5 ∧ q + r = 2 * 471 :=
  ⟨13, 929, (by norm_num), (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_472 (hm : 472 % 6 = 3) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q % 6 = 1 ∧ r % 6 = 5 ∧ q + r = 2 * 472 :=
  absurd hm (by decide)
private theorem exists_473 (hm : 473 % 6 = 3) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q % 6 = 1 ∧ r % 6 = 5 ∧ q + r = 2 * 473 :=
  absurd hm (by decide)
private theorem exists_474 (hm : 474 % 6 = 3) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q % 6 = 1 ∧ r % 6 = 5 ∧ q + r = 2 * 474 :=
  absurd hm (by decide)
private theorem exists_475 (hm : 475 % 6 = 3) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q % 6 = 1 ∧ r % 6 = 5 ∧ q + r = 2 * 475 :=
  absurd hm (by decide)
private theorem exists_476 (hm : 476 % 6 = 3) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q % 6 = 1 ∧ r % 6 = 5 ∧ q + r = 2 * 476 :=
  absurd hm (by decide)
private theorem exists_477 (hm : 477 % 6 = 3) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q % 6 = 1 ∧ r % 6 = 5 ∧ q + r = 2 * 477 :=
  ⟨7, 947, (by norm_num), (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_478 (hm : 478 % 6 = 3) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q % 6 = 1 ∧ r % 6 = 5 ∧ q + r = 2 * 478 :=
  absurd hm (by decide)
private theorem exists_479 (hm : 479 % 6 = 3) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q % 6 = 1 ∧ r % 6 = 5 ∧ q + r = 2 * 479 :=
  absurd hm (by decide)
private theorem exists_480 (hm : 480 % 6 = 3) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q % 6 = 1 ∧ r % 6 = 5 ∧ q + r = 2 * 480 :=
  absurd hm (by decide)
private theorem exists_481 (hm : 481 % 6 = 3) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q % 6 = 1 ∧ r % 6 = 5 ∧ q + r = 2 * 481 :=
  absurd hm (by decide)
private theorem exists_482 (hm : 482 % 6 = 3) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q % 6 = 1 ∧ r % 6 = 5 ∧ q + r = 2 * 482 :=
  absurd hm (by decide)
private theorem exists_483 (hm : 483 % 6 = 3) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q % 6 = 1 ∧ r % 6 = 5 ∧ q + r = 2 * 483 :=
  ⟨13, 953, (by norm_num), (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_484 (hm : 484 % 6 = 3) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q % 6 = 1 ∧ r % 6 = 5 ∧ q + r = 2 * 484 :=
  absurd hm (by decide)
private theorem exists_485 (hm : 485 % 6 = 3) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q % 6 = 1 ∧ r % 6 = 5 ∧ q + r = 2 * 485 :=
  absurd hm (by decide)
private theorem exists_486 (hm : 486 % 6 = 3) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q % 6 = 1 ∧ r % 6 = 5 ∧ q + r = 2 * 486 :=
  absurd hm (by decide)
private theorem exists_487 (hm : 487 % 6 = 3) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q % 6 = 1 ∧ r % 6 = 5 ∧ q + r = 2 * 487 :=
  absurd hm (by decide)
private theorem exists_488 (hm : 488 % 6 = 3) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q % 6 = 1 ∧ r % 6 = 5 ∧ q + r = 2 * 488 :=
  absurd hm (by decide)
private theorem exists_489 (hm : 489 % 6 = 3) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q % 6 = 1 ∧ r % 6 = 5 ∧ q + r = 2 * 489 :=
  ⟨7, 971, (by norm_num), (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_490 (hm : 490 % 6 = 3) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q % 6 = 1 ∧ r % 6 = 5 ∧ q + r = 2 * 490 :=
  absurd hm (by decide)
private theorem exists_491 (hm : 491 % 6 = 3) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q % 6 = 1 ∧ r % 6 = 5 ∧ q + r = 2 * 491 :=
  absurd hm (by decide)
private theorem exists_492 (hm : 492 % 6 = 3) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q % 6 = 1 ∧ r % 6 = 5 ∧ q + r = 2 * 492 :=
  absurd hm (by decide)
private theorem exists_493 (hm : 493 % 6 = 3) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q % 6 = 1 ∧ r % 6 = 5 ∧ q + r = 2 * 493 :=
  absurd hm (by decide)
private theorem exists_494 (hm : 494 % 6 = 3) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q % 6 = 1 ∧ r % 6 = 5 ∧ q + r = 2 * 494 :=
  absurd hm (by decide)
private theorem exists_495 (hm : 495 % 6 = 3) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q % 6 = 1 ∧ r % 6 = 5 ∧ q + r = 2 * 495 :=
  ⟨7, 983, (by norm_num), (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_496 (hm : 496 % 6 = 3) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q % 6 = 1 ∧ r % 6 = 5 ∧ q + r = 2 * 496 :=
  absurd hm (by decide)
private theorem exists_497 (hm : 497 % 6 = 3) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q % 6 = 1 ∧ r % 6 = 5 ∧ q + r = 2 * 497 :=
  absurd hm (by decide)
private theorem exists_498 (hm : 498 % 6 = 3) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q % 6 = 1 ∧ r % 6 = 5 ∧ q + r = 2 * 498 :=
  absurd hm (by decide)
private theorem exists_499 (hm : 499 % 6 = 3) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q % 6 = 1 ∧ r % 6 = 5 ∧ q + r = 2 * 499 :=
  absurd hm (by decide)
private theorem exists_500 (hm : 500 % 6 = 3) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q % 6 = 1 ∧ r % 6 = 5 ∧ q + r = 2 * 500 :=
  absurd hm (by decide)
private theorem exists_501 (hm : 501 % 6 = 3) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q % 6 = 1 ∧ r % 6 = 5 ∧ q + r = 2 * 501 :=
  ⟨19, 983, (by norm_num), (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_502 (hm : 502 % 6 = 3) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q % 6 = 1 ∧ r % 6 = 5 ∧ q + r = 2 * 502 :=
  absurd hm (by decide)
private theorem exists_503 (hm : 503 % 6 = 3) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q % 6 = 1 ∧ r % 6 = 5 ∧ q + r = 2 * 503 :=
  absurd hm (by decide)
private theorem exists_504 (hm : 504 % 6 = 3) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q % 6 = 1 ∧ r % 6 = 5 ∧ q + r = 2 * 504 :=
  absurd hm (by decide)
private theorem exists_505 (hm : 505 % 6 = 3) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q % 6 = 1 ∧ r % 6 = 5 ∧ q + r = 2 * 505 :=
  absurd hm (by decide)
private theorem exists_506 (hm : 506 % 6 = 3) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q % 6 = 1 ∧ r % 6 = 5 ∧ q + r = 2 * 506 :=
  absurd hm (by decide)
private theorem exists_507 (hm : 507 % 6 = 3) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q % 6 = 1 ∧ r % 6 = 5 ∧ q + r = 2 * 507 :=
  ⟨31, 983, (by norm_num), (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_508 (hm : 508 % 6 = 3) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q % 6 = 1 ∧ r % 6 = 5 ∧ q + r = 2 * 508 :=
  absurd hm (by decide)
private theorem exists_509 (hm : 509 % 6 = 3) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q % 6 = 1 ∧ r % 6 = 5 ∧ q + r = 2 * 509 :=
  absurd hm (by decide)
private theorem exists_510 (hm : 510 % 6 = 3) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q % 6 = 1 ∧ r % 6 = 5 ∧ q + r = 2 * 510 :=
  absurd hm (by decide)
private theorem exists_511 (hm : 511 % 6 = 3) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q % 6 = 1 ∧ r % 6 = 5 ∧ q + r = 2 * 511 :=
  absurd hm (by decide)
private theorem exists_512 (hm : 512 % 6 = 3) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q % 6 = 1 ∧ r % 6 = 5 ∧ q + r = 2 * 512 :=
  absurd hm (by decide)
private theorem exists_513 (hm : 513 % 6 = 3) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q % 6 = 1 ∧ r % 6 = 5 ∧ q + r = 2 * 513 :=
  ⟨7, 1019, (by norm_num), (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_514 (hm : 514 % 6 = 3) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q % 6 = 1 ∧ r % 6 = 5 ∧ q + r = 2 * 514 :=
  absurd hm (by decide)
private theorem exists_515 (hm : 515 % 6 = 3) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q % 6 = 1 ∧ r % 6 = 5 ∧ q + r = 2 * 515 :=
  absurd hm (by decide)
private theorem exists_516 (hm : 516 % 6 = 3) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q % 6 = 1 ∧ r % 6 = 5 ∧ q + r = 2 * 516 :=
  absurd hm (by decide)
private theorem exists_517 (hm : 517 % 6 = 3) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q % 6 = 1 ∧ r % 6 = 5 ∧ q + r = 2 * 517 :=
  absurd hm (by decide)
private theorem exists_518 (hm : 518 % 6 = 3) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q % 6 = 1 ∧ r % 6 = 5 ∧ q + r = 2 * 518 :=
  absurd hm (by decide)
private theorem exists_519 (hm : 519 % 6 = 3) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q % 6 = 1 ∧ r % 6 = 5 ∧ q + r = 2 * 519 :=
  ⟨7, 1031, (by norm_num), (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_520 (hm : 520 % 6 = 3) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q % 6 = 1 ∧ r % 6 = 5 ∧ q + r = 2 * 520 :=
  absurd hm (by decide)
private theorem exists_521 (hm : 521 % 6 = 3) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q % 6 = 1 ∧ r % 6 = 5 ∧ q + r = 2 * 521 :=
  absurd hm (by decide)
private theorem exists_522 (hm : 522 % 6 = 3) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q % 6 = 1 ∧ r % 6 = 5 ∧ q + r = 2 * 522 :=
  absurd hm (by decide)
private theorem exists_523 (hm : 523 % 6 = 3) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q % 6 = 1 ∧ r % 6 = 5 ∧ q + r = 2 * 523 :=
  absurd hm (by decide)
private theorem exists_524 (hm : 524 % 6 = 3) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q % 6 = 1 ∧ r % 6 = 5 ∧ q + r = 2 * 524 :=
  absurd hm (by decide)
private theorem exists_525 (hm : 525 % 6 = 3) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q % 6 = 1 ∧ r % 6 = 5 ∧ q + r = 2 * 525 :=
  ⟨19, 1031, (by norm_num), (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_526 (hm : 526 % 6 = 3) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q % 6 = 1 ∧ r % 6 = 5 ∧ q + r = 2 * 526 :=
  absurd hm (by decide)
private theorem exists_527 (hm : 527 % 6 = 3) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q % 6 = 1 ∧ r % 6 = 5 ∧ q + r = 2 * 527 :=
  absurd hm (by decide)
private theorem exists_528 (hm : 528 % 6 = 3) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q % 6 = 1 ∧ r % 6 = 5 ∧ q + r = 2 * 528 :=
  absurd hm (by decide)
private theorem exists_529 (hm : 529 % 6 = 3) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q % 6 = 1 ∧ r % 6 = 5 ∧ q + r = 2 * 529 :=
  absurd hm (by decide)
private theorem exists_530 (hm : 530 % 6 = 3) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q % 6 = 1 ∧ r % 6 = 5 ∧ q + r = 2 * 530 :=
  absurd hm (by decide)
private theorem exists_531 (hm : 531 % 6 = 3) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q % 6 = 1 ∧ r % 6 = 5 ∧ q + r = 2 * 531 :=
  ⟨13, 1049, (by norm_num), (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_532 (hm : 532 % 6 = 3) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q % 6 = 1 ∧ r % 6 = 5 ∧ q + r = 2 * 532 :=
  absurd hm (by decide)
private theorem exists_533 (hm : 533 % 6 = 3) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q % 6 = 1 ∧ r % 6 = 5 ∧ q + r = 2 * 533 :=
  absurd hm (by decide)
private theorem exists_534 (hm : 534 % 6 = 3) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q % 6 = 1 ∧ r % 6 = 5 ∧ q + r = 2 * 534 :=
  absurd hm (by decide)
private theorem exists_535 (hm : 535 % 6 = 3) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q % 6 = 1 ∧ r % 6 = 5 ∧ q + r = 2 * 535 :=
  absurd hm (by decide)
private theorem exists_536 (hm : 536 % 6 = 3) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q % 6 = 1 ∧ r % 6 = 5 ∧ q + r = 2 * 536 :=
  absurd hm (by decide)
private theorem exists_537 (hm : 537 % 6 = 3) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q % 6 = 1 ∧ r % 6 = 5 ∧ q + r = 2 * 537 :=
  ⟨13, 1061, (by norm_num), (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_538 (hm : 538 % 6 = 3) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q % 6 = 1 ∧ r % 6 = 5 ∧ q + r = 2 * 538 :=
  absurd hm (by decide)
private theorem exists_539 (hm : 539 % 6 = 3) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q % 6 = 1 ∧ r % 6 = 5 ∧ q + r = 2 * 539 :=
  absurd hm (by decide)
private theorem exists_540 (hm : 540 % 6 = 3) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q % 6 = 1 ∧ r % 6 = 5 ∧ q + r = 2 * 540 :=
  absurd hm (by decide)
private theorem exists_541 (hm : 541 % 6 = 3) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q % 6 = 1 ∧ r % 6 = 5 ∧ q + r = 2 * 541 :=
  absurd hm (by decide)
private theorem exists_542 (hm : 542 % 6 = 3) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q % 6 = 1 ∧ r % 6 = 5 ∧ q + r = 2 * 542 :=
  absurd hm (by decide)
private theorem exists_543 (hm : 543 % 6 = 3) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q % 6 = 1 ∧ r % 6 = 5 ∧ q + r = 2 * 543 :=
  ⟨37, 1049, (by norm_num), (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_544 (hm : 544 % 6 = 3) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q % 6 = 1 ∧ r % 6 = 5 ∧ q + r = 2 * 544 :=
  absurd hm (by decide)
private theorem exists_545 (hm : 545 % 6 = 3) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q % 6 = 1 ∧ r % 6 = 5 ∧ q + r = 2 * 545 :=
  absurd hm (by decide)
private theorem exists_546 (hm : 546 % 6 = 3) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q % 6 = 1 ∧ r % 6 = 5 ∧ q + r = 2 * 546 :=
  absurd hm (by decide)
private theorem exists_547 (hm : 547 % 6 = 3) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q % 6 = 1 ∧ r % 6 = 5 ∧ q + r = 2 * 547 :=
  absurd hm (by decide)
private theorem exists_548 (hm : 548 % 6 = 3) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q % 6 = 1 ∧ r % 6 = 5 ∧ q + r = 2 * 548 :=
  absurd hm (by decide)
private theorem exists_549 (hm : 549 % 6 = 3) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q % 6 = 1 ∧ r % 6 = 5 ∧ q + r = 2 * 549 :=
  ⟨7, 1091, (by norm_num), (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_550 (hm : 550 % 6 = 3) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q % 6 = 1 ∧ r % 6 = 5 ∧ q + r = 2 * 550 :=
  absurd hm (by decide)
private theorem exists_551 (hm : 551 % 6 = 3) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q % 6 = 1 ∧ r % 6 = 5 ∧ q + r = 2 * 551 :=
  absurd hm (by decide)
private theorem exists_552 (hm : 552 % 6 = 3) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q % 6 = 1 ∧ r % 6 = 5 ∧ q + r = 2 * 552 :=
  absurd hm (by decide)
private theorem exists_553 (hm : 553 % 6 = 3) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q % 6 = 1 ∧ r % 6 = 5 ∧ q + r = 2 * 553 :=
  absurd hm (by decide)
private theorem exists_554 (hm : 554 % 6 = 3) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q % 6 = 1 ∧ r % 6 = 5 ∧ q + r = 2 * 554 :=
  absurd hm (by decide)
private theorem exists_555 (hm : 555 % 6 = 3) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q % 6 = 1 ∧ r % 6 = 5 ∧ q + r = 2 * 555 :=
  ⟨7, 1103, (by norm_num), (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_556 (hm : 556 % 6 = 3) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q % 6 = 1 ∧ r % 6 = 5 ∧ q + r = 2 * 556 :=
  absurd hm (by decide)
private theorem exists_557 (hm : 557 % 6 = 3) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q % 6 = 1 ∧ r % 6 = 5 ∧ q + r = 2 * 557 :=
  absurd hm (by decide)
private theorem exists_558 (hm : 558 % 6 = 3) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q % 6 = 1 ∧ r % 6 = 5 ∧ q + r = 2 * 558 :=
  absurd hm (by decide)
private theorem exists_559 (hm : 559 % 6 = 3) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q % 6 = 1 ∧ r % 6 = 5 ∧ q + r = 2 * 559 :=
  absurd hm (by decide)
private theorem exists_560 (hm : 560 % 6 = 3) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q % 6 = 1 ∧ r % 6 = 5 ∧ q + r = 2 * 560 :=
  absurd hm (by decide)
private theorem exists_561 (hm : 561 % 6 = 3) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q % 6 = 1 ∧ r % 6 = 5 ∧ q + r = 2 * 561 :=
  ⟨13, 1109, (by norm_num), (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_562 (hm : 562 % 6 = 3) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q % 6 = 1 ∧ r % 6 = 5 ∧ q + r = 2 * 562 :=
  absurd hm (by decide)
private theorem exists_563 (hm : 563 % 6 = 3) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q % 6 = 1 ∧ r % 6 = 5 ∧ q + r = 2 * 563 :=
  absurd hm (by decide)
private theorem exists_564 (hm : 564 % 6 = 3) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q % 6 = 1 ∧ r % 6 = 5 ∧ q + r = 2 * 564 :=
  absurd hm (by decide)
private theorem exists_565 (hm : 565 % 6 = 3) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q % 6 = 1 ∧ r % 6 = 5 ∧ q + r = 2 * 565 :=
  absurd hm (by decide)
private theorem exists_566 (hm : 566 % 6 = 3) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q % 6 = 1 ∧ r % 6 = 5 ∧ q + r = 2 * 566 :=
  absurd hm (by decide)
private theorem exists_567 (hm : 567 % 6 = 3) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q % 6 = 1 ∧ r % 6 = 5 ∧ q + r = 2 * 567 :=
  ⟨31, 1103, (by norm_num), (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_568 (hm : 568 % 6 = 3) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q % 6 = 1 ∧ r % 6 = 5 ∧ q + r = 2 * 568 :=
  absurd hm (by decide)
private theorem exists_569 (hm : 569 % 6 = 3) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q % 6 = 1 ∧ r % 6 = 5 ∧ q + r = 2 * 569 :=
  absurd hm (by decide)
private theorem exists_570 (hm : 570 % 6 = 3) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q % 6 = 1 ∧ r % 6 = 5 ∧ q + r = 2 * 570 :=
  absurd hm (by decide)
private theorem exists_571 (hm : 571 % 6 = 3) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q % 6 = 1 ∧ r % 6 = 5 ∧ q + r = 2 * 571 :=
  absurd hm (by decide)
private theorem exists_572 (hm : 572 % 6 = 3) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q % 6 = 1 ∧ r % 6 = 5 ∧ q + r = 2 * 572 :=
  absurd hm (by decide)
private theorem exists_573 (hm : 573 % 6 = 3) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q % 6 = 1 ∧ r % 6 = 5 ∧ q + r = 2 * 573 :=
  ⟨37, 1109, (by norm_num), (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_574 (hm : 574 % 6 = 3) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q % 6 = 1 ∧ r % 6 = 5 ∧ q + r = 2 * 574 :=
  absurd hm (by decide)
private theorem exists_575 (hm : 575 % 6 = 3) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q % 6 = 1 ∧ r % 6 = 5 ∧ q + r = 2 * 575 :=
  absurd hm (by decide)
private theorem exists_576 (hm : 576 % 6 = 3) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q % 6 = 1 ∧ r % 6 = 5 ∧ q + r = 2 * 576 :=
  absurd hm (by decide)
private theorem exists_577 (hm : 577 % 6 = 3) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q % 6 = 1 ∧ r % 6 = 5 ∧ q + r = 2 * 577 :=
  absurd hm (by decide)
private theorem exists_578 (hm : 578 % 6 = 3) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q % 6 = 1 ∧ r % 6 = 5 ∧ q + r = 2 * 578 :=
  absurd hm (by decide)
private theorem exists_579 (hm : 579 % 6 = 3) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q % 6 = 1 ∧ r % 6 = 5 ∧ q + r = 2 * 579 :=
  ⟨7, 1151, (by norm_num), (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_580 (hm : 580 % 6 = 3) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q % 6 = 1 ∧ r % 6 = 5 ∧ q + r = 2 * 580 :=
  absurd hm (by decide)
private theorem exists_581 (hm : 581 % 6 = 3) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q % 6 = 1 ∧ r % 6 = 5 ∧ q + r = 2 * 581 :=
  absurd hm (by decide)
private theorem exists_582 (hm : 582 % 6 = 3) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q % 6 = 1 ∧ r % 6 = 5 ∧ q + r = 2 * 582 :=
  absurd hm (by decide)
private theorem exists_583 (hm : 583 % 6 = 3) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q % 6 = 1 ∧ r % 6 = 5 ∧ q + r = 2 * 583 :=
  absurd hm (by decide)
private theorem exists_584 (hm : 584 % 6 = 3) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q % 6 = 1 ∧ r % 6 = 5 ∧ q + r = 2 * 584 :=
  absurd hm (by decide)
private theorem exists_585 (hm : 585 % 6 = 3) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q % 6 = 1 ∧ r % 6 = 5 ∧ q + r = 2 * 585 :=
  ⟨7, 1163, (by norm_num), (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_586 (hm : 586 % 6 = 3) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q % 6 = 1 ∧ r % 6 = 5 ∧ q + r = 2 * 586 :=
  absurd hm (by decide)
private theorem exists_587 (hm : 587 % 6 = 3) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q % 6 = 1 ∧ r % 6 = 5 ∧ q + r = 2 * 587 :=
  absurd hm (by decide)
private theorem exists_588 (hm : 588 % 6 = 3) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q % 6 = 1 ∧ r % 6 = 5 ∧ q + r = 2 * 588 :=
  absurd hm (by decide)
private theorem exists_589 (hm : 589 % 6 = 3) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q % 6 = 1 ∧ r % 6 = 5 ∧ q + r = 2 * 589 :=
  absurd hm (by decide)
private theorem exists_590 (hm : 590 % 6 = 3) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q % 6 = 1 ∧ r % 6 = 5 ∧ q + r = 2 * 590 :=
  absurd hm (by decide)
private theorem exists_591 (hm : 591 % 6 = 3) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q % 6 = 1 ∧ r % 6 = 5 ∧ q + r = 2 * 591 :=
  ⟨19, 1163, (by norm_num), (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_592 (hm : 592 % 6 = 3) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q % 6 = 1 ∧ r % 6 = 5 ∧ q + r = 2 * 592 :=
  absurd hm (by decide)
private theorem exists_593 (hm : 593 % 6 = 3) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q % 6 = 1 ∧ r % 6 = 5 ∧ q + r = 2 * 593 :=
  absurd hm (by decide)
private theorem exists_594 (hm : 594 % 6 = 3) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q % 6 = 1 ∧ r % 6 = 5 ∧ q + r = 2 * 594 :=
  absurd hm (by decide)
private theorem exists_595 (hm : 595 % 6 = 3) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q % 6 = 1 ∧ r % 6 = 5 ∧ q + r = 2 * 595 :=
  absurd hm (by decide)
private theorem exists_596 (hm : 596 % 6 = 3) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q % 6 = 1 ∧ r % 6 = 5 ∧ q + r = 2 * 596 :=
  absurd hm (by decide)
private theorem exists_597 (hm : 597 % 6 = 3) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q % 6 = 1 ∧ r % 6 = 5 ∧ q + r = 2 * 597 :=
  ⟨7, 1187, (by norm_num), (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_598 (hm : 598 % 6 = 3) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q % 6 = 1 ∧ r % 6 = 5 ∧ q + r = 2 * 598 :=
  absurd hm (by decide)
private theorem exists_599 (hm : 599 % 6 = 3) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q % 6 = 1 ∧ r % 6 = 5 ∧ q + r = 2 * 599 :=
  absurd hm (by decide)
private theorem exists_600 (hm : 600 % 6 = 3) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q % 6 = 1 ∧ r % 6 = 5 ∧ q + r = 2 * 600 :=
  absurd hm (by decide)
private theorem exists_601 (hm : 601 % 6 = 3) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q % 6 = 1 ∧ r % 6 = 5 ∧ q + r = 2 * 601 :=
  absurd hm (by decide)
private theorem exists_602 (hm : 602 % 6 = 3) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q % 6 = 1 ∧ r % 6 = 5 ∧ q + r = 2 * 602 :=
  absurd hm (by decide)
private theorem exists_603 (hm : 603 % 6 = 3) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q % 6 = 1 ∧ r % 6 = 5 ∧ q + r = 2 * 603 :=
  ⟨13, 1193, (by norm_num), (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_604 (hm : 604 % 6 = 3) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q % 6 = 1 ∧ r % 6 = 5 ∧ q + r = 2 * 604 :=
  absurd hm (by decide)
private theorem exists_605 (hm : 605 % 6 = 3) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q % 6 = 1 ∧ r % 6 = 5 ∧ q + r = 2 * 605 :=
  absurd hm (by decide)
private theorem exists_606 (hm : 606 % 6 = 3) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q % 6 = 1 ∧ r % 6 = 5 ∧ q + r = 2 * 606 :=
  absurd hm (by decide)
private theorem exists_607 (hm : 607 % 6 = 3) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q % 6 = 1 ∧ r % 6 = 5 ∧ q + r = 2 * 607 :=
  absurd hm (by decide)
private theorem exists_608 (hm : 608 % 6 = 3) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q % 6 = 1 ∧ r % 6 = 5 ∧ q + r = 2 * 608 :=
  absurd hm (by decide)

private theorem block_459_483 (k : ℕ) (hlo : 459 ≤ k) (hhi : k ≤ 483) (h0 : k % 6 = 3) :
    ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q % 6 = 1 ∧ r % 6 = 5 ∧ q + r = 2 * k := by
  interval_cases k
  · exact exists_459 h0
  · exact exists_460 h0
  · exact exists_461 h0
  · exact exists_462 h0
  · exact exists_463 h0
  · exact exists_464 h0
  · exact exists_465 h0
  · exact exists_466 h0
  · exact exists_467 h0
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
private theorem block_484_508 (k : ℕ) (hlo : 484 ≤ k) (hhi : k ≤ 508) (h0 : k % 6 = 3) :
    ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q % 6 = 1 ∧ r % 6 = 5 ∧ q + r = 2 * k := by
  interval_cases k
  · exact exists_484 h0
  · exact exists_485 h0
  · exact exists_486 h0
  · exact exists_487 h0
  · exact exists_488 h0
  · exact exists_489 h0
  · exact exists_490 h0
  · exact exists_491 h0
  · exact exists_492 h0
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
private theorem block_509_533 (k : ℕ) (hlo : 509 ≤ k) (hhi : k ≤ 533) (h0 : k % 6 = 3) :
    ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q % 6 = 1 ∧ r % 6 = 5 ∧ q + r = 2 * k := by
  interval_cases k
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
  · exact exists_526 h0
  · exact exists_527 h0
  · exact exists_528 h0
  · exact exists_529 h0
  · exact exists_530 h0
  · exact exists_531 h0
  · exact exists_532 h0
  · exact exists_533 h0
private theorem block_534_558 (k : ℕ) (hlo : 534 ≤ k) (hhi : k ≤ 558) (h0 : k % 6 = 3) :
    ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q % 6 = 1 ∧ r % 6 = 5 ∧ q + r = 2 * k := by
  interval_cases k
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
  · exact exists_551 h0
  · exact exists_552 h0
  · exact exists_553 h0
  · exact exists_554 h0
  · exact exists_555 h0
  · exact exists_556 h0
  · exact exists_557 h0
  · exact exists_558 h0
private theorem block_559_583 (k : ℕ) (hlo : 559 ≤ k) (hhi : k ≤ 583) (h0 : k % 6 = 3) :
    ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q % 6 = 1 ∧ r % 6 = 5 ∧ q + r = 2 * k := by
  interval_cases k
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
  · exact exists_576 h0
  · exact exists_577 h0
  · exact exists_578 h0
  · exact exists_579 h0
  · exact exists_580 h0
  · exact exists_581 h0
  · exact exists_582 h0
  · exact exists_583 h0
private theorem block_584_608 (k : ℕ) (hlo : 584 ≤ k) (hhi : k ≤ 608) (h0 : k % 6 = 3) :
    ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q % 6 = 1 ∧ r % 6 = 5 ∧ q + r = 2 * k := by
  interval_cases k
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
  · exact exists_601 h0
  · exact exists_602 h0
  · exact exists_603 h0
  · exact exists_604 h0
  · exact exists_605 h0
  · exact exists_606 h0
  · exact exists_607 h0
  · exact exists_608 h0

private theorem of_range (k : ℕ) (hlo : 459 ≤ k) (hN : k ≤ 608) (h0 : k % 6 = 3) :
    ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q % 6 = 1 ∧ r % 6 = 5 ∧ q + r = 2 * k := by
  rcases Nat.lt_or_ge k 484 with h484 | h484
  · exact block_459_483 k hlo (Nat.lt_succ_iff.mp h484) h0
  rcases Nat.lt_or_ge k 509 with h509 | h509
  · exact block_484_508 k h484 (Nat.lt_succ_iff.mp h509) h0
  rcases Nat.lt_or_ge k 534 with h534 | h534
  · exact block_509_533 k h509 (Nat.lt_succ_iff.mp h534) h0
  rcases Nat.lt_or_ge k 559 with h559 | h559
  · exact block_534_558 k h534 (Nat.lt_succ_iff.mp h559) h0
  rcases Nat.lt_or_ge k 584 with h584 | h584
  · exact block_559_583 k h559 (Nat.lt_succ_iff.mp h584) h0
  exact block_584_608 k h584 hN h0

def H1 : Prop := ∀ k : ℕ, 458 < k → k ≤ 608 → k % 6 = 3 → ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q % 6 = 1 ∧ r % 6 = 5 ∧ q + r = 2 * k

def H2 : Prop := ∀ k : ℕ, 608 < k → k % 6 = 3 → ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q % 6 = 1 ∧ r % 6 = 5 ∧ q + r = 2 * k

theorem H1_holds : H1 := by
  intro k hlo hhi h0
  have hl : 459 ≤ k := by omega
  exact of_range k hl hhi h0

theorem main : H1 → H2 → OMA.R_oeis_a083339_R1_H2_R1_H1_R1_H2_R1.H2 := by
  intro h1 h2 k hlo a0
  by_cases hle : k ≤ 608
  · exact h1 k hlo hle a0
  · exact h2 k (by omega) a0

end OMA.R_oeis_a083339_R1_H2_R1_H1_R1_H2_R1_H2_R1

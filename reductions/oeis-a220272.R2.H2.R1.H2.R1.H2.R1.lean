import OMAReductions.R_oeis_a220272_R2_H2_R1_H2_R1
import Mathlib

/-! Threshold split for H2 of oeis-a220272.R2.H2.R1.H2.R1 at n = 602 (cases in [453, 602]). -/

namespace OMA.R_oeis_a220272_R2_H2_R1_H2_R1_H2_R1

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

private theorem exists_453 (hm : 453 % 3 ≠ 0) (hq : ¬ (2 * 453 - 3).Prime) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 453 = x ^ 2 + y ∧ (2 * x * y - 1).Prime :=
  absurd hm (by decide)
private theorem exists_454 (hm : 454 % 3 ≠ 0) (hq : ¬ (2 * 454 - 3).Prime) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 454 = x ^ 2 + y ∧ (2 * x * y - 1).Prime :=
  ⟨5, 429, by norm_num, by norm_num, by norm_num, (by norm_num)⟩
private theorem exists_455 (hm : 455 % 3 ≠ 0) (hq : ¬ (2 * 455 - 3).Prime) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 455 = x ^ 2 + y ∧ (2 * x * y - 1).Prime :=
  absurd hq (by norm_num)
private theorem exists_456 (hm : 456 % 3 ≠ 0) (hq : ¬ (2 * 456 - 3).Prime) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 456 = x ^ 2 + y ∧ (2 * x * y - 1).Prime :=
  absurd hm (by decide)
private theorem exists_457 (hm : 457 % 3 ≠ 0) (hq : ¬ (2 * 457 - 3).Prime) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 457 = x ^ 2 + y ∧ (2 * x * y - 1).Prime :=
  absurd hq (by norm_num)
private theorem exists_458 (hm : 458 % 3 ≠ 0) (hq : ¬ (2 * 458 - 3).Prime) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 458 = x ^ 2 + y ∧ (2 * x * y - 1).Prime :=
  ⟨3, 449, by norm_num, by norm_num, by norm_num, (by norm_num)⟩
private theorem exists_459 (hm : 459 % 3 ≠ 0) (hq : ¬ (2 * 459 - 3).Prime) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 459 = x ^ 2 + y ∧ (2 * x * y - 1).Prime :=
  absurd hm (by decide)
private theorem exists_460 (hm : 460 % 3 ≠ 0) (hq : ¬ (2 * 460 - 3).Prime) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 460 = x ^ 2 + y ∧ (2 * x * y - 1).Prime :=
  ⟨2, 456, by norm_num, by norm_num, by norm_num, (by norm_num)⟩
private theorem exists_461 (hm : 461 % 3 ≠ 0) (hq : ¬ (2 * 461 - 3).Prime) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 461 = x ^ 2 + y ∧ (2 * x * y - 1).Prime :=
  absurd hq (by norm_num)
private theorem exists_462 (hm : 462 % 3 ≠ 0) (hq : ¬ (2 * 462 - 3).Prime) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 462 = x ^ 2 + y ∧ (2 * x * y - 1).Prime :=
  absurd hm (by decide)
private theorem exists_463 (hm : 463 % 3 ≠ 0) (hq : ¬ (2 * 463 - 3).Prime) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 463 = x ^ 2 + y ∧ (2 * x * y - 1).Prime :=
  ⟨11, 342, by norm_num, by norm_num, by norm_num, (by norm_num)⟩
private theorem exists_464 (hm : 464 % 3 ≠ 0) (hq : ¬ (2 * 464 - 3).Prime) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 464 = x ^ 2 + y ∧ (2 * x * y - 1).Prime :=
  ⟨3, 455, by norm_num, by norm_num, by norm_num, (by norm_num)⟩
private theorem exists_465 (hm : 465 % 3 ≠ 0) (hq : ¬ (2 * 465 - 3).Prime) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 465 = x ^ 2 + y ∧ (2 * x * y - 1).Prime :=
  absurd hm (by decide)
private theorem exists_466 (hm : 466 % 3 ≠ 0) (hq : ¬ (2 * 466 - 3).Prime) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 466 = x ^ 2 + y ∧ (2 * x * y - 1).Prime :=
  absurd hq (by norm_num)
private theorem exists_467 (hm : 467 % 3 ≠ 0) (hq : ¬ (2 * 467 - 3).Prime) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 467 = x ^ 2 + y ∧ (2 * x * y - 1).Prime :=
  ⟨4, 451, by norm_num, by norm_num, by norm_num, (by norm_num)⟩
private theorem exists_468 (hm : 468 % 3 ≠ 0) (hq : ¬ (2 * 468 - 3).Prime) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 468 = x ^ 2 + y ∧ (2 * x * y - 1).Prime :=
  absurd hm (by decide)
private theorem exists_469 (hm : 469 % 3 ≠ 0) (hq : ¬ (2 * 469 - 3).Prime) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 469 = x ^ 2 + y ∧ (2 * x * y - 1).Prime :=
  ⟨4, 453, by norm_num, by norm_num, by norm_num, (by norm_num)⟩
private theorem exists_470 (hm : 470 % 3 ≠ 0) (hq : ¬ (2 * 470 - 3).Prime) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 470 = x ^ 2 + y ∧ (2 * x * y - 1).Prime :=
  absurd hq (by norm_num)
private theorem exists_471 (hm : 471 % 3 ≠ 0) (hq : ¬ (2 * 471 - 3).Prime) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 471 = x ^ 2 + y ∧ (2 * x * y - 1).Prime :=
  absurd hm (by decide)
private theorem exists_472 (hm : 472 % 3 ≠ 0) (hq : ¬ (2 * 472 - 3).Prime) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 472 = x ^ 2 + y ∧ (2 * x * y - 1).Prime :=
  absurd hq (by norm_num)
private theorem exists_473 (hm : 473 % 3 ≠ 0) (hq : ¬ (2 * 473 - 3).Prime) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 473 = x ^ 2 + y ∧ (2 * x * y - 1).Prime :=
  ⟨10, 373, by norm_num, by norm_num, by norm_num, (by norm_num)⟩
private theorem exists_474 (hm : 474 % 3 ≠ 0) (hq : ¬ (2 * 474 - 3).Prime) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 474 = x ^ 2 + y ∧ (2 * x * y - 1).Prime :=
  absurd hm (by decide)
private theorem exists_475 (hm : 475 % 3 ≠ 0) (hq : ¬ (2 * 475 - 3).Prime) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 475 = x ^ 2 + y ∧ (2 * x * y - 1).Prime :=
  absurd hq (by norm_num)
private theorem exists_476 (hm : 476 % 3 ≠ 0) (hq : ¬ (2 * 476 - 3).Prime) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 476 = x ^ 2 + y ∧ (2 * x * y - 1).Prime :=
  ⟨3, 467, by norm_num, by norm_num, by norm_num, (by norm_num)⟩
private theorem exists_477 (hm : 477 % 3 ≠ 0) (hq : ¬ (2 * 477 - 3).Prime) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 477 = x ^ 2 + y ∧ (2 * x * y - 1).Prime :=
  absurd hm (by decide)
private theorem exists_478 (hm : 478 % 3 ≠ 0) (hq : ¬ (2 * 478 - 3).Prime) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 478 = x ^ 2 + y ∧ (2 * x * y - 1).Prime :=
  absurd hq (by norm_num)
private theorem exists_479 (hm : 479 % 3 ≠ 0) (hq : ¬ (2 * 479 - 3).Prime) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 479 = x ^ 2 + y ∧ (2 * x * y - 1).Prime :=
  ⟨3, 470, by norm_num, by norm_num, by norm_num, (by norm_num)⟩
private theorem exists_480 (hm : 480 % 3 ≠ 0) (hq : ¬ (2 * 480 - 3).Prime) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 480 = x ^ 2 + y ∧ (2 * x * y - 1).Prime :=
  absurd hm (by decide)
private theorem exists_481 (hm : 481 % 3 ≠ 0) (hq : ¬ (2 * 481 - 3).Prime) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 481 = x ^ 2 + y ∧ (2 * x * y - 1).Prime :=
  ⟨2, 477, by norm_num, by norm_num, by norm_num, (by norm_num)⟩
private theorem exists_482 (hm : 482 % 3 ≠ 0) (hq : ¬ (2 * 482 - 3).Prime) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 482 = x ^ 2 + y ∧ (2 * x * y - 1).Prime :=
  ⟨3, 473, by norm_num, by norm_num, by norm_num, (by norm_num)⟩
private theorem exists_483 (hm : 483 % 3 ≠ 0) (hq : ¬ (2 * 483 - 3).Prime) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 483 = x ^ 2 + y ∧ (2 * x * y - 1).Prime :=
  absurd hm (by decide)
private theorem exists_484 (hm : 484 % 3 ≠ 0) (hq : ¬ (2 * 484 - 3).Prime) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 484 = x ^ 2 + y ∧ (2 * x * y - 1).Prime :=
  ⟨7, 435, by norm_num, by norm_num, by norm_num, (by norm_num)⟩
private theorem exists_485 (hm : 485 % 3 ≠ 0) (hq : ¬ (2 * 485 - 3).Prime) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 485 = x ^ 2 + y ∧ (2 * x * y - 1).Prime :=
  absurd hq (by norm_num)
private theorem exists_486 (hm : 486 % 3 ≠ 0) (hq : ¬ (2 * 486 - 3).Prime) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 486 = x ^ 2 + y ∧ (2 * x * y - 1).Prime :=
  absurd hm (by decide)
private theorem exists_487 (hm : 487 % 3 ≠ 0) (hq : ¬ (2 * 487 - 3).Prime) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 487 = x ^ 2 + y ∧ (2 * x * y - 1).Prime :=
  absurd hq (by norm_num)
private theorem exists_488 (hm : 488 % 3 ≠ 0) (hq : ¬ (2 * 488 - 3).Prime) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 488 = x ^ 2 + y ∧ (2 * x * y - 1).Prime :=
  ⟨10, 388, by norm_num, by norm_num, by norm_num, (by norm_num)⟩
private theorem exists_489 (hm : 489 % 3 ≠ 0) (hq : ¬ (2 * 489 - 3).Prime) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 489 = x ^ 2 + y ∧ (2 * x * y - 1).Prime :=
  absurd hm (by decide)
private theorem exists_490 (hm : 490 % 3 ≠ 0) (hq : ¬ (2 * 490 - 3).Prime) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 490 = x ^ 2 + y ∧ (2 * x * y - 1).Prime :=
  absurd hq (by norm_num)
private theorem exists_491 (hm : 491 % 3 ≠ 0) (hq : ¬ (2 * 491 - 3).Prime) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 491 = x ^ 2 + y ∧ (2 * x * y - 1).Prime :=
  ⟨18, 167, by norm_num, by norm_num, by norm_num, (by norm_num)⟩
private theorem exists_492 (hm : 492 % 3 ≠ 0) (hq : ¬ (2 * 492 - 3).Prime) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 492 = x ^ 2 + y ∧ (2 * x * y - 1).Prime :=
  absurd hm (by decide)
private theorem exists_493 (hm : 493 % 3 ≠ 0) (hq : ¬ (2 * 493 - 3).Prime) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 493 = x ^ 2 + y ∧ (2 * x * y - 1).Prime :=
  absurd hq (by norm_num)
private theorem exists_494 (hm : 494 % 3 ≠ 0) (hq : ¬ (2 * 494 - 3).Prime) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 494 = x ^ 2 + y ∧ (2 * x * y - 1).Prime :=
  ⟨3, 485, by norm_num, by norm_num, by norm_num, (by norm_num)⟩
private theorem exists_495 (hm : 495 % 3 ≠ 0) (hq : ¬ (2 * 495 - 3).Prime) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 495 = x ^ 2 + y ∧ (2 * x * y - 1).Prime :=
  absurd hm (by decide)
private theorem exists_496 (hm : 496 % 3 ≠ 0) (hq : ¬ (2 * 496 - 3).Prime) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 496 = x ^ 2 + y ∧ (2 * x * y - 1).Prime :=
  ⟨6, 460, by norm_num, by norm_num, by norm_num, (by norm_num)⟩
private theorem exists_497 (hm : 497 % 3 ≠ 0) (hq : ¬ (2 * 497 - 3).Prime) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 497 = x ^ 2 + y ∧ (2 * x * y - 1).Prime :=
  absurd hq (by norm_num)
private theorem exists_498 (hm : 498 % 3 ≠ 0) (hq : ¬ (2 * 498 - 3).Prime) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 498 = x ^ 2 + y ∧ (2 * x * y - 1).Prime :=
  absurd hm (by decide)
private theorem exists_499 (hm : 499 % 3 ≠ 0) (hq : ¬ (2 * 499 - 3).Prime) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 499 = x ^ 2 + y ∧ (2 * x * y - 1).Prime :=
  ⟨2, 495, by norm_num, by norm_num, by norm_num, (by norm_num)⟩
private theorem exists_500 (hm : 500 % 3 ≠ 0) (hq : ¬ (2 * 500 - 3).Prime) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 500 = x ^ 2 + y ∧ (2 * x * y - 1).Prime :=
  absurd hq (by norm_num)
private theorem exists_501 (hm : 501 % 3 ≠ 0) (hq : ¬ (2 * 501 - 3).Prime) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 501 = x ^ 2 + y ∧ (2 * x * y - 1).Prime :=
  absurd hm (by decide)
private theorem exists_502 (hm : 502 % 3 ≠ 0) (hq : ¬ (2 * 502 - 3).Prime) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 502 = x ^ 2 + y ∧ (2 * x * y - 1).Prime :=
  ⟨3, 493, by norm_num, by norm_num, by norm_num, (by norm_num)⟩
private theorem exists_503 (hm : 503 % 3 ≠ 0) (hq : ¬ (2 * 503 - 3).Prime) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 503 = x ^ 2 + y ∧ (2 * x * y - 1).Prime :=
  ⟨3, 494, by norm_num, by norm_num, by norm_num, (by norm_num)⟩
private theorem exists_504 (hm : 504 % 3 ≠ 0) (hq : ¬ (2 * 504 - 3).Prime) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 504 = x ^ 2 + y ∧ (2 * x * y - 1).Prime :=
  absurd hm (by decide)
private theorem exists_505 (hm : 505 % 3 ≠ 0) (hq : ¬ (2 * 505 - 3).Prime) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 505 = x ^ 2 + y ∧ (2 * x * y - 1).Prime :=
  ⟨2, 501, by norm_num, by norm_num, by norm_num, (by norm_num)⟩
private theorem exists_506 (hm : 506 % 3 ≠ 0) (hq : ¬ (2 * 506 - 3).Prime) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 506 = x ^ 2 + y ∧ (2 * x * y - 1).Prime :=
  absurd hq (by norm_num)
private theorem exists_507 (hm : 507 % 3 ≠ 0) (hq : ¬ (2 * 507 - 3).Prime) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 507 = x ^ 2 + y ∧ (2 * x * y - 1).Prime :=
  absurd hm (by decide)
private theorem exists_508 (hm : 508 % 3 ≠ 0) (hq : ¬ (2 * 508 - 3).Prime) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 508 = x ^ 2 + y ∧ (2 * x * y - 1).Prime :=
  absurd hq (by norm_num)
private theorem exists_509 (hm : 509 % 3 ≠ 0) (hq : ¬ (2 * 509 - 3).Prime) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 509 = x ^ 2 + y ∧ (2 * x * y - 1).Prime :=
  ⟨3, 500, by norm_num, by norm_num, by norm_num, (by norm_num)⟩
private theorem exists_510 (hm : 510 % 3 ≠ 0) (hq : ¬ (2 * 510 - 3).Prime) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 510 = x ^ 2 + y ∧ (2 * x * y - 1).Prime :=
  absurd hm (by decide)
private theorem exists_511 (hm : 511 % 3 ≠ 0) (hq : ¬ (2 * 511 - 3).Prime) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 511 = x ^ 2 + y ∧ (2 * x * y - 1).Prime :=
  absurd hq (by norm_num)
private theorem exists_512 (hm : 512 % 3 ≠ 0) (hq : ¬ (2 * 512 - 3).Prime) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 512 = x ^ 2 + y ∧ (2 * x * y - 1).Prime :=
  absurd hq (by norm_num)
private theorem exists_513 (hm : 513 % 3 ≠ 0) (hq : ¬ (2 * 513 - 3).Prime) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 513 = x ^ 2 + y ∧ (2 * x * y - 1).Prime :=
  absurd hm (by decide)
private theorem exists_514 (hm : 514 % 3 ≠ 0) (hq : ¬ (2 * 514 - 3).Prime) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 514 = x ^ 2 + y ∧ (2 * x * y - 1).Prime :=
  ⟨2, 510, by norm_num, by norm_num, by norm_num, (by norm_num)⟩
private theorem exists_515 (hm : 515 % 3 ≠ 0) (hq : ¬ (2 * 515 - 3).Prime) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 515 = x ^ 2 + y ∧ (2 * x * y - 1).Prime :=
  ⟨15, 290, by norm_num, by norm_num, by norm_num, (by norm_num)⟩
private theorem exists_516 (hm : 516 % 3 ≠ 0) (hq : ¬ (2 * 516 - 3).Prime) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 516 = x ^ 2 + y ∧ (2 * x * y - 1).Prime :=
  absurd hm (by decide)
private theorem exists_517 (hm : 517 % 3 ≠ 0) (hq : ¬ (2 * 517 - 3).Prime) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 517 = x ^ 2 + y ∧ (2 * x * y - 1).Prime :=
  absurd hq (by norm_num)
private theorem exists_518 (hm : 518 % 3 ≠ 0) (hq : ¬ (2 * 518 - 3).Prime) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 518 = x ^ 2 + y ∧ (2 * x * y - 1).Prime :=
  absurd hq (by norm_num)
private theorem exists_519 (hm : 519 % 3 ≠ 0) (hq : ¬ (2 * 519 - 3).Prime) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 519 = x ^ 2 + y ∧ (2 * x * y - 1).Prime :=
  absurd hm (by decide)
private theorem exists_520 (hm : 520 % 3 ≠ 0) (hq : ¬ (2 * 520 - 3).Prime) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 520 = x ^ 2 + y ∧ (2 * x * y - 1).Prime :=
  ⟨2, 516, by norm_num, by norm_num, by norm_num, (by norm_num)⟩
private theorem exists_521 (hm : 521 % 3 ≠ 0) (hq : ¬ (2 * 521 - 3).Prime) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 521 = x ^ 2 + y ∧ (2 * x * y - 1).Prime :=
  absurd hq (by norm_num)
private theorem exists_522 (hm : 522 % 3 ≠ 0) (hq : ¬ (2 * 522 - 3).Prime) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 522 = x ^ 2 + y ∧ (2 * x * y - 1).Prime :=
  absurd hm (by decide)
private theorem exists_523 (hm : 523 % 3 ≠ 0) (hq : ¬ (2 * 523 - 3).Prime) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 523 = x ^ 2 + y ∧ (2 * x * y - 1).Prime :=
  ⟨3, 514, by norm_num, by norm_num, by norm_num, (by norm_num)⟩
private theorem exists_524 (hm : 524 % 3 ≠ 0) (hq : ¬ (2 * 524 - 3).Prime) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 524 = x ^ 2 + y ∧ (2 * x * y - 1).Prime :=
  ⟨3, 515, by norm_num, by norm_num, by norm_num, (by norm_num)⟩
private theorem exists_525 (hm : 525 % 3 ≠ 0) (hq : ¬ (2 * 525 - 3).Prime) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 525 = x ^ 2 + y ∧ (2 * x * y - 1).Prime :=
  absurd hm (by decide)
private theorem exists_526 (hm : 526 % 3 ≠ 0) (hq : ¬ (2 * 526 - 3).Prime) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 526 = x ^ 2 + y ∧ (2 * x * y - 1).Prime :=
  absurd hq (by norm_num)
private theorem exists_527 (hm : 527 % 3 ≠ 0) (hq : ¬ (2 * 527 - 3).Prime) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 527 = x ^ 2 + y ∧ (2 * x * y - 1).Prime :=
  absurd hq (by norm_num)
private theorem exists_528 (hm : 528 % 3 ≠ 0) (hq : ¬ (2 * 528 - 3).Prime) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 528 = x ^ 2 + y ∧ (2 * x * y - 1).Prime :=
  absurd hm (by decide)
private theorem exists_529 (hm : 529 % 3 ≠ 0) (hq : ¬ (2 * 529 - 3).Prime) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 529 = x ^ 2 + y ∧ (2 * x * y - 1).Prime :=
  ⟨2, 525, by norm_num, by norm_num, by norm_num, (by norm_num)⟩
private theorem exists_530 (hm : 530 % 3 ≠ 0) (hq : ¬ (2 * 530 - 3).Prime) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 530 = x ^ 2 + y ∧ (2 * x * y - 1).Prime :=
  ⟨4, 514, by norm_num, by norm_num, by norm_num, (by norm_num)⟩
private theorem exists_531 (hm : 531 % 3 ≠ 0) (hq : ¬ (2 * 531 - 3).Prime) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 531 = x ^ 2 + y ∧ (2 * x * y - 1).Prime :=
  absurd hm (by decide)
private theorem exists_532 (hm : 532 % 3 ≠ 0) (hq : ¬ (2 * 532 - 3).Prime) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 532 = x ^ 2 + y ∧ (2 * x * y - 1).Prime :=
  absurd hq (by norm_num)
private theorem exists_533 (hm : 533 % 3 ≠ 0) (hq : ¬ (2 * 533 - 3).Prime) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 533 = x ^ 2 + y ∧ (2 * x * y - 1).Prime :=
  absurd hq (by norm_num)
private theorem exists_534 (hm : 534 % 3 ≠ 0) (hq : ¬ (2 * 534 - 3).Prime) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 534 = x ^ 2 + y ∧ (2 * x * y - 1).Prime :=
  absurd hm (by decide)
private theorem exists_535 (hm : 535 % 3 ≠ 0) (hq : ¬ (2 * 535 - 3).Prime) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 535 = x ^ 2 + y ∧ (2 * x * y - 1).Prime :=
  ⟨5, 510, by norm_num, by norm_num, by norm_num, (by norm_num)⟩
private theorem exists_536 (hm : 536 % 3 ≠ 0) (hq : ¬ (2 * 536 - 3).Prime) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 536 = x ^ 2 + y ∧ (2 * x * y - 1).Prime :=
  absurd hq (by norm_num)
private theorem exists_537 (hm : 537 % 3 ≠ 0) (hq : ¬ (2 * 537 - 3).Prime) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 537 = x ^ 2 + y ∧ (2 * x * y - 1).Prime :=
  absurd hm (by decide)
private theorem exists_538 (hm : 538 % 3 ≠ 0) (hq : ¬ (2 * 538 - 3).Prime) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 538 = x ^ 2 + y ∧ (2 * x * y - 1).Prime :=
  ⟨8, 474, by norm_num, by norm_num, by norm_num, (by norm_num)⟩
private theorem exists_539 (hm : 539 % 3 ≠ 0) (hq : ¬ (2 * 539 - 3).Prime) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 539 = x ^ 2 + y ∧ (2 * x * y - 1).Prime :=
  ⟨9, 458, by norm_num, by norm_num, by norm_num, (by norm_num)⟩
private theorem exists_540 (hm : 540 % 3 ≠ 0) (hq : ¬ (2 * 540 - 3).Prime) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 540 = x ^ 2 + y ∧ (2 * x * y - 1).Prime :=
  absurd hm (by decide)
private theorem exists_541 (hm : 541 % 3 ≠ 0) (hq : ¬ (2 * 541 - 3).Prime) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 541 = x ^ 2 + y ∧ (2 * x * y - 1).Prime :=
  ⟨3, 532, by norm_num, by norm_num, by norm_num, (by norm_num)⟩
private theorem exists_542 (hm : 542 % 3 ≠ 0) (hq : ¬ (2 * 542 - 3).Prime) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 542 = x ^ 2 + y ∧ (2 * x * y - 1).Prime :=
  ⟨9, 461, by norm_num, by norm_num, by norm_num, (by norm_num)⟩
private theorem exists_543 (hm : 543 % 3 ≠ 0) (hq : ¬ (2 * 543 - 3).Prime) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 543 = x ^ 2 + y ∧ (2 * x * y - 1).Prime :=
  absurd hm (by decide)
private theorem exists_544 (hm : 544 % 3 ≠ 0) (hq : ¬ (2 * 544 - 3).Prime) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 544 = x ^ 2 + y ∧ (2 * x * y - 1).Prime :=
  ⟨3, 535, by norm_num, by norm_num, by norm_num, (by norm_num)⟩
private theorem exists_545 (hm : 545 % 3 ≠ 0) (hq : ¬ (2 * 545 - 3).Prime) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 545 = x ^ 2 + y ∧ (2 * x * y - 1).Prime :=
  absurd hq (by norm_num)
private theorem exists_546 (hm : 546 % 3 ≠ 0) (hq : ¬ (2 * 546 - 3).Prime) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 546 = x ^ 2 + y ∧ (2 * x * y - 1).Prime :=
  absurd hm (by decide)
private theorem exists_547 (hm : 547 % 3 ≠ 0) (hq : ¬ (2 * 547 - 3).Prime) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 547 = x ^ 2 + y ∧ (2 * x * y - 1).Prime :=
  absurd hq (by norm_num)
private theorem exists_548 (hm : 548 % 3 ≠ 0) (hq : ¬ (2 * 548 - 3).Prime) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 548 = x ^ 2 + y ∧ (2 * x * y - 1).Prime :=
  absurd hq (by norm_num)
private theorem exists_549 (hm : 549 % 3 ≠ 0) (hq : ¬ (2 * 549 - 3).Prime) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 549 = x ^ 2 + y ∧ (2 * x * y - 1).Prime :=
  absurd hm (by decide)
private theorem exists_550 (hm : 550 % 3 ≠ 0) (hq : ¬ (2 * 550 - 3).Prime) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 550 = x ^ 2 + y ∧ (2 * x * y - 1).Prime :=
  absurd hq (by norm_num)
private theorem exists_551 (hm : 551 % 3 ≠ 0) (hq : ¬ (2 * 551 - 3).Prime) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 551 = x ^ 2 + y ∧ (2 * x * y - 1).Prime :=
  ⟨3, 542, by norm_num, by norm_num, by norm_num, (by norm_num)⟩
private theorem exists_552 (hm : 552 % 3 ≠ 0) (hq : ¬ (2 * 552 - 3).Prime) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 552 = x ^ 2 + y ∧ (2 * x * y - 1).Prime :=
  absurd hm (by decide)
private theorem exists_553 (hm : 553 % 3 ≠ 0) (hq : ¬ (2 * 553 - 3).Prime) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 553 = x ^ 2 + y ∧ (2 * x * y - 1).Prime :=
  absurd hq (by norm_num)
private theorem exists_554 (hm : 554 % 3 ≠ 0) (hq : ¬ (2 * 554 - 3).Prime) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 554 = x ^ 2 + y ∧ (2 * x * y - 1).Prime :=
  ⟨7, 505, by norm_num, by norm_num, by norm_num, (by norm_num)⟩
private theorem exists_555 (hm : 555 % 3 ≠ 0) (hq : ¬ (2 * 555 - 3).Prime) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 555 = x ^ 2 + y ∧ (2 * x * y - 1).Prime :=
  absurd hm (by decide)
private theorem exists_556 (hm : 556 % 3 ≠ 0) (hq : ¬ (2 * 556 - 3).Prime) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 556 = x ^ 2 + y ∧ (2 * x * y - 1).Prime :=
  absurd hq (by norm_num)
private theorem exists_557 (hm : 557 % 3 ≠ 0) (hq : ¬ (2 * 557 - 3).Prime) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 557 = x ^ 2 + y ∧ (2 * x * y - 1).Prime :=
  ⟨4, 541, by norm_num, by norm_num, by norm_num, (by norm_num)⟩
private theorem exists_558 (hm : 558 % 3 ≠ 0) (hq : ¬ (2 * 558 - 3).Prime) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 558 = x ^ 2 + y ∧ (2 * x * y - 1).Prime :=
  absurd hm (by decide)
private theorem exists_559 (hm : 559 % 3 ≠ 0) (hq : ¬ (2 * 559 - 3).Prime) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 559 = x ^ 2 + y ∧ (2 * x * y - 1).Prime :=
  ⟨3, 550, by norm_num, by norm_num, by norm_num, (by norm_num)⟩
private theorem exists_560 (hm : 560 % 3 ≠ 0) (hq : ¬ (2 * 560 - 3).Prime) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 560 = x ^ 2 + y ∧ (2 * x * y - 1).Prime :=
  absurd hq (by norm_num)
private theorem exists_561 (hm : 561 % 3 ≠ 0) (hq : ¬ (2 * 561 - 3).Prime) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 561 = x ^ 2 + y ∧ (2 * x * y - 1).Prime :=
  absurd hm (by decide)
private theorem exists_562 (hm : 562 % 3 ≠ 0) (hq : ¬ (2 * 562 - 3).Prime) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 562 = x ^ 2 + y ∧ (2 * x * y - 1).Prime :=
  ⟨6, 526, by norm_num, by norm_num, by norm_num, (by norm_num)⟩
private theorem exists_563 (hm : 563 % 3 ≠ 0) (hq : ¬ (2 * 563 - 3).Prime) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 563 = x ^ 2 + y ∧ (2 * x * y - 1).Prime :=
  absurd hq (by norm_num)
private theorem exists_564 (hm : 564 % 3 ≠ 0) (hq : ¬ (2 * 564 - 3).Prime) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 564 = x ^ 2 + y ∧ (2 * x * y - 1).Prime :=
  absurd hm (by decide)
private theorem exists_565 (hm : 565 % 3 ≠ 0) (hq : ¬ (2 * 565 - 3).Prime) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 565 = x ^ 2 + y ∧ (2 * x * y - 1).Prime :=
  ⟨2, 561, by norm_num, by norm_num, by norm_num, (by norm_num)⟩
private theorem exists_566 (hm : 566 % 3 ≠ 0) (hq : ¬ (2 * 566 - 3).Prime) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 566 = x ^ 2 + y ∧ (2 * x * y - 1).Prime :=
  absurd hq (by norm_num)
private theorem exists_567 (hm : 567 % 3 ≠ 0) (hq : ¬ (2 * 567 - 3).Prime) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 567 = x ^ 2 + y ∧ (2 * x * y - 1).Prime :=
  absurd hm (by decide)
private theorem exists_568 (hm : 568 % 3 ≠ 0) (hq : ¬ (2 * 568 - 3).Prime) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 568 = x ^ 2 + y ∧ (2 * x * y - 1).Prime :=
  ⟨11, 447, by norm_num, by norm_num, by norm_num, (by norm_num)⟩
private theorem exists_569 (hm : 569 % 3 ≠ 0) (hq : ¬ (2 * 569 - 3).Prime) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 569 = x ^ 2 + y ∧ (2 * x * y - 1).Prime :=
  ⟨3, 560, by norm_num, by norm_num, by norm_num, (by norm_num)⟩
private theorem exists_570 (hm : 570 % 3 ≠ 0) (hq : ¬ (2 * 570 - 3).Prime) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 570 = x ^ 2 + y ∧ (2 * x * y - 1).Prime :=
  absurd hm (by decide)
private theorem exists_571 (hm : 571 % 3 ≠ 0) (hq : ¬ (2 * 571 - 3).Prime) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 571 = x ^ 2 + y ∧ (2 * x * y - 1).Prime :=
  ⟨2, 567, by norm_num, by norm_num, by norm_num, (by norm_num)⟩
private theorem exists_572 (hm : 572 % 3 ≠ 0) (hq : ¬ (2 * 572 - 3).Prime) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 572 = x ^ 2 + y ∧ (2 * x * y - 1).Prime :=
  ⟨4, 556, by norm_num, by norm_num, by norm_num, (by norm_num)⟩
private theorem exists_573 (hm : 573 % 3 ≠ 0) (hq : ¬ (2 * 573 - 3).Prime) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 573 = x ^ 2 + y ∧ (2 * x * y - 1).Prime :=
  absurd hm (by decide)
private theorem exists_574 (hm : 574 % 3 ≠ 0) (hq : ¬ (2 * 574 - 3).Prime) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 574 = x ^ 2 + y ∧ (2 * x * y - 1).Prime :=
  ⟨3, 565, by norm_num, by norm_num, by norm_num, (by norm_num)⟩
private theorem exists_575 (hm : 575 % 3 ≠ 0) (hq : ¬ (2 * 575 - 3).Prime) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 575 = x ^ 2 + y ∧ (2 * x * y - 1).Prime :=
  ⟨12, 431, by norm_num, by norm_num, by norm_num, (by norm_num)⟩
private theorem exists_576 (hm : 576 % 3 ≠ 0) (hq : ¬ (2 * 576 - 3).Prime) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 576 = x ^ 2 + y ∧ (2 * x * y - 1).Prime :=
  absurd hm (by decide)
private theorem exists_577 (hm : 577 % 3 ≠ 0) (hq : ¬ (2 * 577 - 3).Prime) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 577 = x ^ 2 + y ∧ (2 * x * y - 1).Prime :=
  absurd hq (by norm_num)
private theorem exists_578 (hm : 578 % 3 ≠ 0) (hq : ¬ (2 * 578 - 3).Prime) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 578 = x ^ 2 + y ∧ (2 * x * y - 1).Prime :=
  absurd hq (by norm_num)
private theorem exists_579 (hm : 579 % 3 ≠ 0) (hq : ¬ (2 * 579 - 3).Prime) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 579 = x ^ 2 + y ∧ (2 * x * y - 1).Prime :=
  absurd hm (by decide)
private theorem exists_580 (hm : 580 % 3 ≠ 0) (hq : ¬ (2 * 580 - 3).Prime) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 580 = x ^ 2 + y ∧ (2 * x * y - 1).Prime :=
  ⟨7, 531, by norm_num, by norm_num, by norm_num, (by norm_num)⟩
private theorem exists_581 (hm : 581 % 3 ≠ 0) (hq : ¬ (2 * 581 - 3).Prime) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 581 = x ^ 2 + y ∧ (2 * x * y - 1).Prime :=
  ⟨4, 565, by norm_num, by norm_num, by norm_num, (by norm_num)⟩
private theorem exists_582 (hm : 582 % 3 ≠ 0) (hq : ¬ (2 * 582 - 3).Prime) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 582 = x ^ 2 + y ∧ (2 * x * y - 1).Prime :=
  absurd hm (by decide)
private theorem exists_583 (hm : 583 % 3 ≠ 0) (hq : ¬ (2 * 583 - 3).Prime) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 583 = x ^ 2 + y ∧ (2 * x * y - 1).Prime :=
  absurd hq (by norm_num)
private theorem exists_584 (hm : 584 % 3 ≠ 0) (hq : ¬ (2 * 584 - 3).Prime) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 584 = x ^ 2 + y ∧ (2 * x * y - 1).Prime :=
  ⟨3, 575, by norm_num, by norm_num, by norm_num, (by norm_num)⟩
private theorem exists_585 (hm : 585 % 3 ≠ 0) (hq : ¬ (2 * 585 - 3).Prime) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 585 = x ^ 2 + y ∧ (2 * x * y - 1).Prime :=
  absurd hm (by decide)
private theorem exists_586 (hm : 586 % 3 ≠ 0) (hq : ¬ (2 * 586 - 3).Prime) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 586 = x ^ 2 + y ∧ (2 * x * y - 1).Prime :=
  ⟨3, 577, by norm_num, by norm_num, by norm_num, (by norm_num)⟩
private theorem exists_587 (hm : 587 % 3 ≠ 0) (hq : ¬ (2 * 587 - 3).Prime) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 587 = x ^ 2 + y ∧ (2 * x * y - 1).Prime :=
  absurd hq (by norm_num)
private theorem exists_588 (hm : 588 % 3 ≠ 0) (hq : ¬ (2 * 588 - 3).Prime) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 588 = x ^ 2 + y ∧ (2 * x * y - 1).Prime :=
  absurd hm (by decide)
private theorem exists_589 (hm : 589 % 3 ≠ 0) (hq : ¬ (2 * 589 - 3).Prime) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 589 = x ^ 2 + y ∧ (2 * x * y - 1).Prime :=
  ⟨2, 585, by norm_num, by norm_num, by norm_num, (by norm_num)⟩
private theorem exists_590 (hm : 590 % 3 ≠ 0) (hq : ¬ (2 * 590 - 3).Prime) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 590 = x ^ 2 + y ∧ (2 * x * y - 1).Prime :=
  ⟨4, 574, by norm_num, by norm_num, by norm_num, (by norm_num)⟩
private theorem exists_591 (hm : 591 % 3 ≠ 0) (hq : ¬ (2 * 591 - 3).Prime) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 591 = x ^ 2 + y ∧ (2 * x * y - 1).Prime :=
  absurd hm (by decide)
private theorem exists_592 (hm : 592 % 3 ≠ 0) (hq : ¬ (2 * 592 - 3).Prime) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 592 = x ^ 2 + y ∧ (2 * x * y - 1).Prime :=
  absurd hq (by norm_num)
private theorem exists_593 (hm : 593 % 3 ≠ 0) (hq : ¬ (2 * 593 - 3).Prime) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 593 = x ^ 2 + y ∧ (2 * x * y - 1).Prime :=
  ⟨10, 493, by norm_num, by norm_num, by norm_num, (by norm_num)⟩
private theorem exists_594 (hm : 594 % 3 ≠ 0) (hq : ¬ (2 * 594 - 3).Prime) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 594 = x ^ 2 + y ∧ (2 * x * y - 1).Prime :=
  absurd hm (by decide)
private theorem exists_595 (hm : 595 % 3 ≠ 0) (hq : ¬ (2 * 595 - 3).Prime) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 595 = x ^ 2 + y ∧ (2 * x * y - 1).Prime :=
  absurd hq (by norm_num)
private theorem exists_596 (hm : 596 % 3 ≠ 0) (hq : ¬ (2 * 596 - 3).Prime) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 596 = x ^ 2 + y ∧ (2 * x * y - 1).Prime :=
  ⟨4, 580, by norm_num, by norm_num, by norm_num, (by norm_num)⟩
private theorem exists_597 (hm : 597 % 3 ≠ 0) (hq : ¬ (2 * 597 - 3).Prime) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 597 = x ^ 2 + y ∧ (2 * x * y - 1).Prime :=
  absurd hm (by decide)
private theorem exists_598 (hm : 598 % 3 ≠ 0) (hq : ¬ (2 * 598 - 3).Prime) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 598 = x ^ 2 + y ∧ (2 * x * y - 1).Prime :=
  absurd hq (by norm_num)
private theorem exists_599 (hm : 599 % 3 ≠ 0) (hq : ¬ (2 * 599 - 3).Prime) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 599 = x ^ 2 + y ∧ (2 * x * y - 1).Prime :=
  ⟨3, 590, by norm_num, by norm_num, by norm_num, (by norm_num)⟩
private theorem exists_600 (hm : 600 % 3 ≠ 0) (hq : ¬ (2 * 600 - 3).Prime) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 600 = x ^ 2 + y ∧ (2 * x * y - 1).Prime :=
  absurd hm (by decide)
private theorem exists_601 (hm : 601 % 3 ≠ 0) (hq : ¬ (2 * 601 - 3).Prime) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 601 = x ^ 2 + y ∧ (2 * x * y - 1).Prime :=
  ⟨4, 585, by norm_num, by norm_num, by norm_num, (by norm_num)⟩
private theorem exists_602 (hm : 602 % 3 ≠ 0) (hq : ¬ (2 * 602 - 3).Prime) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 602 = x ^ 2 + y ∧ (2 * x * y - 1).Prime :=
  absurd hq (by norm_num)

private theorem block_453_477 (n : ℕ) (hlo : 453 ≤ n) (hhi : n ≤ 477) (h0 : n % 3 ≠ 0) (h1 : ¬ (2 * n - 3).Prime) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ n = x ^ 2 + y ∧ (2 * x * y - 1).Prime := by
  interval_cases n
  · exact exists_453 h0 h1
  · exact exists_454 h0 h1
  · exact exists_455 h0 h1
  · exact exists_456 h0 h1
  · exact exists_457 h0 h1
  · exact exists_458 h0 h1
  · exact exists_459 h0 h1
  · exact exists_460 h0 h1
  · exact exists_461 h0 h1
  · exact exists_462 h0 h1
  · exact exists_463 h0 h1
  · exact exists_464 h0 h1
  · exact exists_465 h0 h1
  · exact exists_466 h0 h1
  · exact exists_467 h0 h1
  · exact exists_468 h0 h1
  · exact exists_469 h0 h1
  · exact exists_470 h0 h1
  · exact exists_471 h0 h1
  · exact exists_472 h0 h1
  · exact exists_473 h0 h1
  · exact exists_474 h0 h1
  · exact exists_475 h0 h1
  · exact exists_476 h0 h1
  · exact exists_477 h0 h1
private theorem block_478_502 (n : ℕ) (hlo : 478 ≤ n) (hhi : n ≤ 502) (h0 : n % 3 ≠ 0) (h1 : ¬ (2 * n - 3).Prime) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ n = x ^ 2 + y ∧ (2 * x * y - 1).Prime := by
  interval_cases n
  · exact exists_478 h0 h1
  · exact exists_479 h0 h1
  · exact exists_480 h0 h1
  · exact exists_481 h0 h1
  · exact exists_482 h0 h1
  · exact exists_483 h0 h1
  · exact exists_484 h0 h1
  · exact exists_485 h0 h1
  · exact exists_486 h0 h1
  · exact exists_487 h0 h1
  · exact exists_488 h0 h1
  · exact exists_489 h0 h1
  · exact exists_490 h0 h1
  · exact exists_491 h0 h1
  · exact exists_492 h0 h1
  · exact exists_493 h0 h1
  · exact exists_494 h0 h1
  · exact exists_495 h0 h1
  · exact exists_496 h0 h1
  · exact exists_497 h0 h1
  · exact exists_498 h0 h1
  · exact exists_499 h0 h1
  · exact exists_500 h0 h1
  · exact exists_501 h0 h1
  · exact exists_502 h0 h1
private theorem block_503_527 (n : ℕ) (hlo : 503 ≤ n) (hhi : n ≤ 527) (h0 : n % 3 ≠ 0) (h1 : ¬ (2 * n - 3).Prime) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ n = x ^ 2 + y ∧ (2 * x * y - 1).Prime := by
  interval_cases n
  · exact exists_503 h0 h1
  · exact exists_504 h0 h1
  · exact exists_505 h0 h1
  · exact exists_506 h0 h1
  · exact exists_507 h0 h1
  · exact exists_508 h0 h1
  · exact exists_509 h0 h1
  · exact exists_510 h0 h1
  · exact exists_511 h0 h1
  · exact exists_512 h0 h1
  · exact exists_513 h0 h1
  · exact exists_514 h0 h1
  · exact exists_515 h0 h1
  · exact exists_516 h0 h1
  · exact exists_517 h0 h1
  · exact exists_518 h0 h1
  · exact exists_519 h0 h1
  · exact exists_520 h0 h1
  · exact exists_521 h0 h1
  · exact exists_522 h0 h1
  · exact exists_523 h0 h1
  · exact exists_524 h0 h1
  · exact exists_525 h0 h1
  · exact exists_526 h0 h1
  · exact exists_527 h0 h1
private theorem block_528_552 (n : ℕ) (hlo : 528 ≤ n) (hhi : n ≤ 552) (h0 : n % 3 ≠ 0) (h1 : ¬ (2 * n - 3).Prime) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ n = x ^ 2 + y ∧ (2 * x * y - 1).Prime := by
  interval_cases n
  · exact exists_528 h0 h1
  · exact exists_529 h0 h1
  · exact exists_530 h0 h1
  · exact exists_531 h0 h1
  · exact exists_532 h0 h1
  · exact exists_533 h0 h1
  · exact exists_534 h0 h1
  · exact exists_535 h0 h1
  · exact exists_536 h0 h1
  · exact exists_537 h0 h1
  · exact exists_538 h0 h1
  · exact exists_539 h0 h1
  · exact exists_540 h0 h1
  · exact exists_541 h0 h1
  · exact exists_542 h0 h1
  · exact exists_543 h0 h1
  · exact exists_544 h0 h1
  · exact exists_545 h0 h1
  · exact exists_546 h0 h1
  · exact exists_547 h0 h1
  · exact exists_548 h0 h1
  · exact exists_549 h0 h1
  · exact exists_550 h0 h1
  · exact exists_551 h0 h1
  · exact exists_552 h0 h1
private theorem block_553_577 (n : ℕ) (hlo : 553 ≤ n) (hhi : n ≤ 577) (h0 : n % 3 ≠ 0) (h1 : ¬ (2 * n - 3).Prime) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ n = x ^ 2 + y ∧ (2 * x * y - 1).Prime := by
  interval_cases n
  · exact exists_553 h0 h1
  · exact exists_554 h0 h1
  · exact exists_555 h0 h1
  · exact exists_556 h0 h1
  · exact exists_557 h0 h1
  · exact exists_558 h0 h1
  · exact exists_559 h0 h1
  · exact exists_560 h0 h1
  · exact exists_561 h0 h1
  · exact exists_562 h0 h1
  · exact exists_563 h0 h1
  · exact exists_564 h0 h1
  · exact exists_565 h0 h1
  · exact exists_566 h0 h1
  · exact exists_567 h0 h1
  · exact exists_568 h0 h1
  · exact exists_569 h0 h1
  · exact exists_570 h0 h1
  · exact exists_571 h0 h1
  · exact exists_572 h0 h1
  · exact exists_573 h0 h1
  · exact exists_574 h0 h1
  · exact exists_575 h0 h1
  · exact exists_576 h0 h1
  · exact exists_577 h0 h1
private theorem block_578_602 (n : ℕ) (hlo : 578 ≤ n) (hhi : n ≤ 602) (h0 : n % 3 ≠ 0) (h1 : ¬ (2 * n - 3).Prime) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ n = x ^ 2 + y ∧ (2 * x * y - 1).Prime := by
  interval_cases n
  · exact exists_578 h0 h1
  · exact exists_579 h0 h1
  · exact exists_580 h0 h1
  · exact exists_581 h0 h1
  · exact exists_582 h0 h1
  · exact exists_583 h0 h1
  · exact exists_584 h0 h1
  · exact exists_585 h0 h1
  · exact exists_586 h0 h1
  · exact exists_587 h0 h1
  · exact exists_588 h0 h1
  · exact exists_589 h0 h1
  · exact exists_590 h0 h1
  · exact exists_591 h0 h1
  · exact exists_592 h0 h1
  · exact exists_593 h0 h1
  · exact exists_594 h0 h1
  · exact exists_595 h0 h1
  · exact exists_596 h0 h1
  · exact exists_597 h0 h1
  · exact exists_598 h0 h1
  · exact exists_599 h0 h1
  · exact exists_600 h0 h1
  · exact exists_601 h0 h1
  · exact exists_602 h0 h1

private theorem of_range (n : ℕ) (hlo : 453 ≤ n) (hN : n ≤ 602) (h0 : n % 3 ≠ 0) (h1 : ¬ (2 * n - 3).Prime) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ n = x ^ 2 + y ∧ (2 * x * y - 1).Prime := by
  rcases Nat.lt_or_ge n 478 with h478 | h478
  · exact block_453_477 n hlo (Nat.lt_succ_iff.mp h478) h0 h1
  rcases Nat.lt_or_ge n 503 with h503 | h503
  · exact block_478_502 n h478 (Nat.lt_succ_iff.mp h503) h0 h1
  rcases Nat.lt_or_ge n 528 with h528 | h528
  · exact block_503_527 n h503 (Nat.lt_succ_iff.mp h528) h0 h1
  rcases Nat.lt_or_ge n 553 with h553 | h553
  · exact block_528_552 n h528 (Nat.lt_succ_iff.mp h553) h0 h1
  rcases Nat.lt_or_ge n 578 with h578 | h578
  · exact block_553_577 n h553 (Nat.lt_succ_iff.mp h578) h0 h1
  exact block_578_602 n h578 hN h0 h1

def H1 : Prop := ∀ n : ℕ, 452 < n → n ≤ 602 → n % 3 ≠ 0 → ¬ (2 * n - 3).Prime → ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ n = x ^ 2 + y ∧ (2 * x * y - 1).Prime

def H2 : Prop := ∀ n : ℕ, 602 < n → n % 3 ≠ 0 → ¬ (2 * n - 3).Prime → ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ n = x ^ 2 + y ∧ (2 * x * y - 1).Prime

theorem H1_holds : H1 := by
  intro n hlo hhi h0 h1
  have hl : 453 ≤ n := by omega
  exact of_range n hl hhi h0 h1

theorem main : H1 → H2 → OMA.R_oeis_a220272_R2_H2_R1_H2_R1.H2 := by
  intro h1 h2 n hlo a0 a1
  by_cases hle : n ≤ 602
  · exact h1 n hlo hle a0 a1
  · exact h2 n (by omega) a0 a1

end OMA.R_oeis_a220272_R2_H2_R1_H2_R1_H2_R1

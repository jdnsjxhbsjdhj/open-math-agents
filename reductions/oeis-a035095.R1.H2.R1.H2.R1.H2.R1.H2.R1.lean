import OMAReductions.R_oeis_a035095_R1_H2_R1_H2_R1_H2_R1
import Mathlib

/-! Threshold split for H2 of oeis-a035095.R1.H2.R1.H2.R1.H2.R1 at q = 604 (cases in [455, 604]). -/

namespace OMA.R_oeis_a035095_R1_H2_R1_H2_R1_H2_R1_H2_R1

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

private theorem exists_455 (hp : Nat.Prime 455) (hm : 455 % 3 = 2) (hx : ¬ (2*455+1).Prime) : ∃ k : ℕ, 6 ≤ k ∧ k ≤ 455 ∧ (k*455+1).Prime :=
  absurd hp (by norm_num)
private theorem exists_456 (hp : Nat.Prime 456) (hm : 456 % 3 = 2) (hx : ¬ (2*456+1).Prime) : ∃ k : ℕ, 6 ≤ k ∧ k ≤ 456 ∧ (k*456+1).Prime :=
  absurd hp (by norm_num)
private theorem exists_457 (hp : Nat.Prime 457) (hm : 457 % 3 = 2) (hx : ¬ (2*457+1).Prime) : ∃ k : ℕ, 6 ≤ k ∧ k ≤ 457 ∧ (k*457+1).Prime :=
  absurd hm (by decide)
private theorem exists_458 (hp : Nat.Prime 458) (hm : 458 % 3 = 2) (hx : ¬ (2*458+1).Prime) : ∃ k : ℕ, 6 ≤ k ∧ k ≤ 458 ∧ (k*458+1).Prime :=
  absurd hp (by norm_num)
private theorem exists_459 (hp : Nat.Prime 459) (hm : 459 % 3 = 2) (hx : ¬ (2*459+1).Prime) : ∃ k : ℕ, 6 ≤ k ∧ k ≤ 459 ∧ (k*459+1).Prime :=
  absurd hp (by norm_num)
private theorem exists_460 (hp : Nat.Prime 460) (hm : 460 % 3 = 2) (hx : ¬ (2*460+1).Prime) : ∃ k : ℕ, 6 ≤ k ∧ k ≤ 460 ∧ (k*460+1).Prime :=
  absurd hp (by norm_num)
private theorem exists_461 (hp : Nat.Prime 461) (hm : 461 % 3 = 2) (hx : ¬ (2*461+1).Prime) : ∃ k : ℕ, 6 ≤ k ∧ k ≤ 461 ∧ (k*461+1).Prime :=
  ⟨6, by norm_num, by norm_num, (by norm_num)⟩
private theorem exists_462 (hp : Nat.Prime 462) (hm : 462 % 3 = 2) (hx : ¬ (2*462+1).Prime) : ∃ k : ℕ, 6 ≤ k ∧ k ≤ 462 ∧ (k*462+1).Prime :=
  absurd hp (by norm_num)
private theorem exists_463 (hp : Nat.Prime 463) (hm : 463 % 3 = 2) (hx : ¬ (2*463+1).Prime) : ∃ k : ℕ, 6 ≤ k ∧ k ≤ 463 ∧ (k*463+1).Prime :=
  absurd hm (by decide)
private theorem exists_464 (hp : Nat.Prime 464) (hm : 464 % 3 = 2) (hx : ¬ (2*464+1).Prime) : ∃ k : ℕ, 6 ≤ k ∧ k ≤ 464 ∧ (k*464+1).Prime :=
  absurd hp (by norm_num)
private theorem exists_465 (hp : Nat.Prime 465) (hm : 465 % 3 = 2) (hx : ¬ (2*465+1).Prime) : ∃ k : ℕ, 6 ≤ k ∧ k ≤ 465 ∧ (k*465+1).Prime :=
  absurd hp (by norm_num)
private theorem exists_466 (hp : Nat.Prime 466) (hm : 466 % 3 = 2) (hx : ¬ (2*466+1).Prime) : ∃ k : ℕ, 6 ≤ k ∧ k ≤ 466 ∧ (k*466+1).Prime :=
  absurd hp (by norm_num)
private theorem exists_467 (hp : Nat.Prime 467) (hm : 467 % 3 = 2) (hx : ¬ (2*467+1).Prime) : ∃ k : ℕ, 6 ≤ k ∧ k ≤ 467 ∧ (k*467+1).Prime :=
  ⟨6, by norm_num, by norm_num, (by norm_num)⟩
private theorem exists_468 (hp : Nat.Prime 468) (hm : 468 % 3 = 2) (hx : ¬ (2*468+1).Prime) : ∃ k : ℕ, 6 ≤ k ∧ k ≤ 468 ∧ (k*468+1).Prime :=
  absurd hp (by norm_num)
private theorem exists_469 (hp : Nat.Prime 469) (hm : 469 % 3 = 2) (hx : ¬ (2*469+1).Prime) : ∃ k : ℕ, 6 ≤ k ∧ k ≤ 469 ∧ (k*469+1).Prime :=
  absurd hp (by norm_num)
private theorem exists_470 (hp : Nat.Prime 470) (hm : 470 % 3 = 2) (hx : ¬ (2*470+1).Prime) : ∃ k : ℕ, 6 ≤ k ∧ k ≤ 470 ∧ (k*470+1).Prime :=
  absurd hp (by norm_num)
private theorem exists_471 (hp : Nat.Prime 471) (hm : 471 % 3 = 2) (hx : ¬ (2*471+1).Prime) : ∃ k : ℕ, 6 ≤ k ∧ k ≤ 471 ∧ (k*471+1).Prime :=
  absurd hp (by norm_num)
private theorem exists_472 (hp : Nat.Prime 472) (hm : 472 % 3 = 2) (hx : ¬ (2*472+1).Prime) : ∃ k : ℕ, 6 ≤ k ∧ k ≤ 472 ∧ (k*472+1).Prime :=
  absurd hp (by norm_num)
private theorem exists_473 (hp : Nat.Prime 473) (hm : 473 % 3 = 2) (hx : ¬ (2*473+1).Prime) : ∃ k : ℕ, 6 ≤ k ∧ k ≤ 473 ∧ (k*473+1).Prime :=
  absurd hp (by norm_num)
private theorem exists_474 (hp : Nat.Prime 474) (hm : 474 % 3 = 2) (hx : ¬ (2*474+1).Prime) : ∃ k : ℕ, 6 ≤ k ∧ k ≤ 474 ∧ (k*474+1).Prime :=
  absurd hp (by norm_num)
private theorem exists_475 (hp : Nat.Prime 475) (hm : 475 % 3 = 2) (hx : ¬ (2*475+1).Prime) : ∃ k : ℕ, 6 ≤ k ∧ k ≤ 475 ∧ (k*475+1).Prime :=
  absurd hp (by norm_num)
private theorem exists_476 (hp : Nat.Prime 476) (hm : 476 % 3 = 2) (hx : ¬ (2*476+1).Prime) : ∃ k : ℕ, 6 ≤ k ∧ k ≤ 476 ∧ (k*476+1).Prime :=
  absurd hp (by norm_num)
private theorem exists_477 (hp : Nat.Prime 477) (hm : 477 % 3 = 2) (hx : ¬ (2*477+1).Prime) : ∃ k : ℕ, 6 ≤ k ∧ k ≤ 477 ∧ (k*477+1).Prime :=
  absurd hp (by norm_num)
private theorem exists_478 (hp : Nat.Prime 478) (hm : 478 % 3 = 2) (hx : ¬ (2*478+1).Prime) : ∃ k : ℕ, 6 ≤ k ∧ k ≤ 478 ∧ (k*478+1).Prime :=
  absurd hp (by norm_num)
private theorem exists_479 (hp : Nat.Prime 479) (hm : 479 % 3 = 2) (hx : ¬ (2*479+1).Prime) : ∃ k : ℕ, 6 ≤ k ∧ k ≤ 479 ∧ (k*479+1).Prime :=
  ⟨8, by norm_num, by norm_num, (by norm_num)⟩
private theorem exists_480 (hp : Nat.Prime 480) (hm : 480 % 3 = 2) (hx : ¬ (2*480+1).Prime) : ∃ k : ℕ, 6 ≤ k ∧ k ≤ 480 ∧ (k*480+1).Prime :=
  absurd hp (by norm_num)
private theorem exists_481 (hp : Nat.Prime 481) (hm : 481 % 3 = 2) (hx : ¬ (2*481+1).Prime) : ∃ k : ℕ, 6 ≤ k ∧ k ≤ 481 ∧ (k*481+1).Prime :=
  absurd hp (by norm_num)
private theorem exists_482 (hp : Nat.Prime 482) (hm : 482 % 3 = 2) (hx : ¬ (2*482+1).Prime) : ∃ k : ℕ, 6 ≤ k ∧ k ≤ 482 ∧ (k*482+1).Prime :=
  absurd hp (by norm_num)
private theorem exists_483 (hp : Nat.Prime 483) (hm : 483 % 3 = 2) (hx : ¬ (2*483+1).Prime) : ∃ k : ℕ, 6 ≤ k ∧ k ≤ 483 ∧ (k*483+1).Prime :=
  absurd hp (by norm_num)
private theorem exists_484 (hp : Nat.Prime 484) (hm : 484 % 3 = 2) (hx : ¬ (2*484+1).Prime) : ∃ k : ℕ, 6 ≤ k ∧ k ≤ 484 ∧ (k*484+1).Prime :=
  absurd hp (by norm_num)
private theorem exists_485 (hp : Nat.Prime 485) (hm : 485 % 3 = 2) (hx : ¬ (2*485+1).Prime) : ∃ k : ℕ, 6 ≤ k ∧ k ≤ 485 ∧ (k*485+1).Prime :=
  absurd hp (by norm_num)
private theorem exists_486 (hp : Nat.Prime 486) (hm : 486 % 3 = 2) (hx : ¬ (2*486+1).Prime) : ∃ k : ℕ, 6 ≤ k ∧ k ≤ 486 ∧ (k*486+1).Prime :=
  absurd hp (by norm_num)
private theorem exists_487 (hp : Nat.Prime 487) (hm : 487 % 3 = 2) (hx : ¬ (2*487+1).Prime) : ∃ k : ℕ, 6 ≤ k ∧ k ≤ 487 ∧ (k*487+1).Prime :=
  absurd hm (by decide)
private theorem exists_488 (hp : Nat.Prime 488) (hm : 488 % 3 = 2) (hx : ¬ (2*488+1).Prime) : ∃ k : ℕ, 6 ≤ k ∧ k ≤ 488 ∧ (k*488+1).Prime :=
  absurd hp (by norm_num)
private theorem exists_489 (hp : Nat.Prime 489) (hm : 489 % 3 = 2) (hx : ¬ (2*489+1).Prime) : ∃ k : ℕ, 6 ≤ k ∧ k ≤ 489 ∧ (k*489+1).Prime :=
  absurd hp (by norm_num)
private theorem exists_490 (hp : Nat.Prime 490) (hm : 490 % 3 = 2) (hx : ¬ (2*490+1).Prime) : ∃ k : ℕ, 6 ≤ k ∧ k ≤ 490 ∧ (k*490+1).Prime :=
  absurd hp (by norm_num)
private theorem exists_491 (hp : Nat.Prime 491) (hm : 491 % 3 = 2) (hx : ¬ (2*491+1).Prime) : ∃ k : ℕ, 6 ≤ k ∧ k ≤ 491 ∧ (k*491+1).Prime :=
  absurd hx (by norm_num)
private theorem exists_492 (hp : Nat.Prime 492) (hm : 492 % 3 = 2) (hx : ¬ (2*492+1).Prime) : ∃ k : ℕ, 6 ≤ k ∧ k ≤ 492 ∧ (k*492+1).Prime :=
  absurd hp (by norm_num)
private theorem exists_493 (hp : Nat.Prime 493) (hm : 493 % 3 = 2) (hx : ¬ (2*493+1).Prime) : ∃ k : ℕ, 6 ≤ k ∧ k ≤ 493 ∧ (k*493+1).Prime :=
  absurd hp (by norm_num)
private theorem exists_494 (hp : Nat.Prime 494) (hm : 494 % 3 = 2) (hx : ¬ (2*494+1).Prime) : ∃ k : ℕ, 6 ≤ k ∧ k ≤ 494 ∧ (k*494+1).Prime :=
  absurd hp (by norm_num)
private theorem exists_495 (hp : Nat.Prime 495) (hm : 495 % 3 = 2) (hx : ¬ (2*495+1).Prime) : ∃ k : ℕ, 6 ≤ k ∧ k ≤ 495 ∧ (k*495+1).Prime :=
  absurd hp (by norm_num)
private theorem exists_496 (hp : Nat.Prime 496) (hm : 496 % 3 = 2) (hx : ¬ (2*496+1).Prime) : ∃ k : ℕ, 6 ≤ k ∧ k ≤ 496 ∧ (k*496+1).Prime :=
  absurd hp (by norm_num)
private theorem exists_497 (hp : Nat.Prime 497) (hm : 497 % 3 = 2) (hx : ¬ (2*497+1).Prime) : ∃ k : ℕ, 6 ≤ k ∧ k ≤ 497 ∧ (k*497+1).Prime :=
  absurd hp (by norm_num)
private theorem exists_498 (hp : Nat.Prime 498) (hm : 498 % 3 = 2) (hx : ¬ (2*498+1).Prime) : ∃ k : ℕ, 6 ≤ k ∧ k ≤ 498 ∧ (k*498+1).Prime :=
  absurd hp (by norm_num)
private theorem exists_499 (hp : Nat.Prime 499) (hm : 499 % 3 = 2) (hx : ¬ (2*499+1).Prime) : ∃ k : ℕ, 6 ≤ k ∧ k ≤ 499 ∧ (k*499+1).Prime :=
  absurd hm (by decide)
private theorem exists_500 (hp : Nat.Prime 500) (hm : 500 % 3 = 2) (hx : ¬ (2*500+1).Prime) : ∃ k : ℕ, 6 ≤ k ∧ k ≤ 500 ∧ (k*500+1).Prime :=
  absurd hp (by norm_num)
private theorem exists_501 (hp : Nat.Prime 501) (hm : 501 % 3 = 2) (hx : ¬ (2*501+1).Prime) : ∃ k : ℕ, 6 ≤ k ∧ k ≤ 501 ∧ (k*501+1).Prime :=
  absurd hp (by norm_num)
private theorem exists_502 (hp : Nat.Prime 502) (hm : 502 % 3 = 2) (hx : ¬ (2*502+1).Prime) : ∃ k : ℕ, 6 ≤ k ∧ k ≤ 502 ∧ (k*502+1).Prime :=
  absurd hp (by norm_num)
private theorem exists_503 (hp : Nat.Prime 503) (hm : 503 % 3 = 2) (hx : ¬ (2*503+1).Prime) : ∃ k : ℕ, 6 ≤ k ∧ k ≤ 503 ∧ (k*503+1).Prime :=
  ⟨6, by norm_num, by norm_num, (by norm_num)⟩
private theorem exists_504 (hp : Nat.Prime 504) (hm : 504 % 3 = 2) (hx : ¬ (2*504+1).Prime) : ∃ k : ℕ, 6 ≤ k ∧ k ≤ 504 ∧ (k*504+1).Prime :=
  absurd hp (by norm_num)
private theorem exists_505 (hp : Nat.Prime 505) (hm : 505 % 3 = 2) (hx : ¬ (2*505+1).Prime) : ∃ k : ℕ, 6 ≤ k ∧ k ≤ 505 ∧ (k*505+1).Prime :=
  absurd hp (by norm_num)
private theorem exists_506 (hp : Nat.Prime 506) (hm : 506 % 3 = 2) (hx : ¬ (2*506+1).Prime) : ∃ k : ℕ, 6 ≤ k ∧ k ≤ 506 ∧ (k*506+1).Prime :=
  absurd hp (by norm_num)
private theorem exists_507 (hp : Nat.Prime 507) (hm : 507 % 3 = 2) (hx : ¬ (2*507+1).Prime) : ∃ k : ℕ, 6 ≤ k ∧ k ≤ 507 ∧ (k*507+1).Prime :=
  absurd hp (by norm_num)
private theorem exists_508 (hp : Nat.Prime 508) (hm : 508 % 3 = 2) (hx : ¬ (2*508+1).Prime) : ∃ k : ℕ, 6 ≤ k ∧ k ≤ 508 ∧ (k*508+1).Prime :=
  absurd hp (by norm_num)
private theorem exists_509 (hp : Nat.Prime 509) (hm : 509 % 3 = 2) (hx : ¬ (2*509+1).Prime) : ∃ k : ℕ, 6 ≤ k ∧ k ≤ 509 ∧ (k*509+1).Prime :=
  absurd hx (by norm_num)
private theorem exists_510 (hp : Nat.Prime 510) (hm : 510 % 3 = 2) (hx : ¬ (2*510+1).Prime) : ∃ k : ℕ, 6 ≤ k ∧ k ≤ 510 ∧ (k*510+1).Prime :=
  absurd hp (by norm_num)
private theorem exists_511 (hp : Nat.Prime 511) (hm : 511 % 3 = 2) (hx : ¬ (2*511+1).Prime) : ∃ k : ℕ, 6 ≤ k ∧ k ≤ 511 ∧ (k*511+1).Prime :=
  absurd hp (by norm_num)
private theorem exists_512 (hp : Nat.Prime 512) (hm : 512 % 3 = 2) (hx : ¬ (2*512+1).Prime) : ∃ k : ℕ, 6 ≤ k ∧ k ≤ 512 ∧ (k*512+1).Prime :=
  absurd hp (by norm_num)
private theorem exists_513 (hp : Nat.Prime 513) (hm : 513 % 3 = 2) (hx : ¬ (2*513+1).Prime) : ∃ k : ℕ, 6 ≤ k ∧ k ≤ 513 ∧ (k*513+1).Prime :=
  absurd hp (by norm_num)
private theorem exists_514 (hp : Nat.Prime 514) (hm : 514 % 3 = 2) (hx : ¬ (2*514+1).Prime) : ∃ k : ℕ, 6 ≤ k ∧ k ≤ 514 ∧ (k*514+1).Prime :=
  absurd hp (by norm_num)
private theorem exists_515 (hp : Nat.Prime 515) (hm : 515 % 3 = 2) (hx : ¬ (2*515+1).Prime) : ∃ k : ℕ, 6 ≤ k ∧ k ≤ 515 ∧ (k*515+1).Prime :=
  absurd hp (by norm_num)
private theorem exists_516 (hp : Nat.Prime 516) (hm : 516 % 3 = 2) (hx : ¬ (2*516+1).Prime) : ∃ k : ℕ, 6 ≤ k ∧ k ≤ 516 ∧ (k*516+1).Prime :=
  absurd hp (by norm_num)
private theorem exists_517 (hp : Nat.Prime 517) (hm : 517 % 3 = 2) (hx : ¬ (2*517+1).Prime) : ∃ k : ℕ, 6 ≤ k ∧ k ≤ 517 ∧ (k*517+1).Prime :=
  absurd hp (by norm_num)
private theorem exists_518 (hp : Nat.Prime 518) (hm : 518 % 3 = 2) (hx : ¬ (2*518+1).Prime) : ∃ k : ℕ, 6 ≤ k ∧ k ≤ 518 ∧ (k*518+1).Prime :=
  absurd hp (by norm_num)
private theorem exists_519 (hp : Nat.Prime 519) (hm : 519 % 3 = 2) (hx : ¬ (2*519+1).Prime) : ∃ k : ℕ, 6 ≤ k ∧ k ≤ 519 ∧ (k*519+1).Prime :=
  absurd hp (by norm_num)
private theorem exists_520 (hp : Nat.Prime 520) (hm : 520 % 3 = 2) (hx : ¬ (2*520+1).Prime) : ∃ k : ℕ, 6 ≤ k ∧ k ≤ 520 ∧ (k*520+1).Prime :=
  absurd hp (by norm_num)
private theorem exists_521 (hp : Nat.Prime 521) (hm : 521 % 3 = 2) (hx : ¬ (2*521+1).Prime) : ∃ k : ℕ, 6 ≤ k ∧ k ≤ 521 ∧ (k*521+1).Prime :=
  ⟨32, by norm_num, by norm_num, (by norm_num)⟩
private theorem exists_522 (hp : Nat.Prime 522) (hm : 522 % 3 = 2) (hx : ¬ (2*522+1).Prime) : ∃ k : ℕ, 6 ≤ k ∧ k ≤ 522 ∧ (k*522+1).Prime :=
  absurd hp (by norm_num)
private theorem exists_523 (hp : Nat.Prime 523) (hm : 523 % 3 = 2) (hx : ¬ (2*523+1).Prime) : ∃ k : ℕ, 6 ≤ k ∧ k ≤ 523 ∧ (k*523+1).Prime :=
  absurd hm (by decide)
private theorem exists_524 (hp : Nat.Prime 524) (hm : 524 % 3 = 2) (hx : ¬ (2*524+1).Prime) : ∃ k : ℕ, 6 ≤ k ∧ k ≤ 524 ∧ (k*524+1).Prime :=
  absurd hp (by norm_num)
private theorem exists_525 (hp : Nat.Prime 525) (hm : 525 % 3 = 2) (hx : ¬ (2*525+1).Prime) : ∃ k : ℕ, 6 ≤ k ∧ k ≤ 525 ∧ (k*525+1).Prime :=
  absurd hp (by norm_num)
private theorem exists_526 (hp : Nat.Prime 526) (hm : 526 % 3 = 2) (hx : ¬ (2*526+1).Prime) : ∃ k : ℕ, 6 ≤ k ∧ k ≤ 526 ∧ (k*526+1).Prime :=
  absurd hp (by norm_num)
private theorem exists_527 (hp : Nat.Prime 527) (hm : 527 % 3 = 2) (hx : ¬ (2*527+1).Prime) : ∃ k : ℕ, 6 ≤ k ∧ k ≤ 527 ∧ (k*527+1).Prime :=
  absurd hp (by norm_num)
private theorem exists_528 (hp : Nat.Prime 528) (hm : 528 % 3 = 2) (hx : ¬ (2*528+1).Prime) : ∃ k : ℕ, 6 ≤ k ∧ k ≤ 528 ∧ (k*528+1).Prime :=
  absurd hp (by norm_num)
private theorem exists_529 (hp : Nat.Prime 529) (hm : 529 % 3 = 2) (hx : ¬ (2*529+1).Prime) : ∃ k : ℕ, 6 ≤ k ∧ k ≤ 529 ∧ (k*529+1).Prime :=
  absurd hp (by norm_num)
private theorem exists_530 (hp : Nat.Prime 530) (hm : 530 % 3 = 2) (hx : ¬ (2*530+1).Prime) : ∃ k : ℕ, 6 ≤ k ∧ k ≤ 530 ∧ (k*530+1).Prime :=
  absurd hp (by norm_num)
private theorem exists_531 (hp : Nat.Prime 531) (hm : 531 % 3 = 2) (hx : ¬ (2*531+1).Prime) : ∃ k : ℕ, 6 ≤ k ∧ k ≤ 531 ∧ (k*531+1).Prime :=
  absurd hp (by norm_num)
private theorem exists_532 (hp : Nat.Prime 532) (hm : 532 % 3 = 2) (hx : ¬ (2*532+1).Prime) : ∃ k : ℕ, 6 ≤ k ∧ k ≤ 532 ∧ (k*532+1).Prime :=
  absurd hp (by norm_num)
private theorem exists_533 (hp : Nat.Prime 533) (hm : 533 % 3 = 2) (hx : ¬ (2*533+1).Prime) : ∃ k : ℕ, 6 ≤ k ∧ k ≤ 533 ∧ (k*533+1).Prime :=
  absurd hp (by norm_num)
private theorem exists_534 (hp : Nat.Prime 534) (hm : 534 % 3 = 2) (hx : ¬ (2*534+1).Prime) : ∃ k : ℕ, 6 ≤ k ∧ k ≤ 534 ∧ (k*534+1).Prime :=
  absurd hp (by norm_num)
private theorem exists_535 (hp : Nat.Prime 535) (hm : 535 % 3 = 2) (hx : ¬ (2*535+1).Prime) : ∃ k : ℕ, 6 ≤ k ∧ k ≤ 535 ∧ (k*535+1).Prime :=
  absurd hp (by norm_num)
private theorem exists_536 (hp : Nat.Prime 536) (hm : 536 % 3 = 2) (hx : ¬ (2*536+1).Prime) : ∃ k : ℕ, 6 ≤ k ∧ k ≤ 536 ∧ (k*536+1).Prime :=
  absurd hp (by norm_num)
private theorem exists_537 (hp : Nat.Prime 537) (hm : 537 % 3 = 2) (hx : ¬ (2*537+1).Prime) : ∃ k : ℕ, 6 ≤ k ∧ k ≤ 537 ∧ (k*537+1).Prime :=
  absurd hp (by norm_num)
private theorem exists_538 (hp : Nat.Prime 538) (hm : 538 % 3 = 2) (hx : ¬ (2*538+1).Prime) : ∃ k : ℕ, 6 ≤ k ∧ k ≤ 538 ∧ (k*538+1).Prime :=
  absurd hp (by norm_num)
private theorem exists_539 (hp : Nat.Prime 539) (hm : 539 % 3 = 2) (hx : ¬ (2*539+1).Prime) : ∃ k : ℕ, 6 ≤ k ∧ k ≤ 539 ∧ (k*539+1).Prime :=
  absurd hp (by norm_num)
private theorem exists_540 (hp : Nat.Prime 540) (hm : 540 % 3 = 2) (hx : ¬ (2*540+1).Prime) : ∃ k : ℕ, 6 ≤ k ∧ k ≤ 540 ∧ (k*540+1).Prime :=
  absurd hp (by norm_num)
private theorem exists_541 (hp : Nat.Prime 541) (hm : 541 % 3 = 2) (hx : ¬ (2*541+1).Prime) : ∃ k : ℕ, 6 ≤ k ∧ k ≤ 541 ∧ (k*541+1).Prime :=
  absurd hm (by decide)
private theorem exists_542 (hp : Nat.Prime 542) (hm : 542 % 3 = 2) (hx : ¬ (2*542+1).Prime) : ∃ k : ℕ, 6 ≤ k ∧ k ≤ 542 ∧ (k*542+1).Prime :=
  absurd hp (by norm_num)
private theorem exists_543 (hp : Nat.Prime 543) (hm : 543 % 3 = 2) (hx : ¬ (2*543+1).Prime) : ∃ k : ℕ, 6 ≤ k ∧ k ≤ 543 ∧ (k*543+1).Prime :=
  absurd hp (by norm_num)
private theorem exists_544 (hp : Nat.Prime 544) (hm : 544 % 3 = 2) (hx : ¬ (2*544+1).Prime) : ∃ k : ℕ, 6 ≤ k ∧ k ≤ 544 ∧ (k*544+1).Prime :=
  absurd hp (by norm_num)
private theorem exists_545 (hp : Nat.Prime 545) (hm : 545 % 3 = 2) (hx : ¬ (2*545+1).Prime) : ∃ k : ℕ, 6 ≤ k ∧ k ≤ 545 ∧ (k*545+1).Prime :=
  absurd hp (by norm_num)
private theorem exists_546 (hp : Nat.Prime 546) (hm : 546 % 3 = 2) (hx : ¬ (2*546+1).Prime) : ∃ k : ℕ, 6 ≤ k ∧ k ≤ 546 ∧ (k*546+1).Prime :=
  absurd hp (by norm_num)
private theorem exists_547 (hp : Nat.Prime 547) (hm : 547 % 3 = 2) (hx : ¬ (2*547+1).Prime) : ∃ k : ℕ, 6 ≤ k ∧ k ≤ 547 ∧ (k*547+1).Prime :=
  absurd hm (by decide)
private theorem exists_548 (hp : Nat.Prime 548) (hm : 548 % 3 = 2) (hx : ¬ (2*548+1).Prime) : ∃ k : ℕ, 6 ≤ k ∧ k ≤ 548 ∧ (k*548+1).Prime :=
  absurd hp (by norm_num)
private theorem exists_549 (hp : Nat.Prime 549) (hm : 549 % 3 = 2) (hx : ¬ (2*549+1).Prime) : ∃ k : ℕ, 6 ≤ k ∧ k ≤ 549 ∧ (k*549+1).Prime :=
  absurd hp (by norm_num)
private theorem exists_550 (hp : Nat.Prime 550) (hm : 550 % 3 = 2) (hx : ¬ (2*550+1).Prime) : ∃ k : ℕ, 6 ≤ k ∧ k ≤ 550 ∧ (k*550+1).Prime :=
  absurd hp (by norm_num)
private theorem exists_551 (hp : Nat.Prime 551) (hm : 551 % 3 = 2) (hx : ¬ (2*551+1).Prime) : ∃ k : ℕ, 6 ≤ k ∧ k ≤ 551 ∧ (k*551+1).Prime :=
  absurd hp (by norm_num)
private theorem exists_552 (hp : Nat.Prime 552) (hm : 552 % 3 = 2) (hx : ¬ (2*552+1).Prime) : ∃ k : ℕ, 6 ≤ k ∧ k ≤ 552 ∧ (k*552+1).Prime :=
  absurd hp (by norm_num)
private theorem exists_553 (hp : Nat.Prime 553) (hm : 553 % 3 = 2) (hx : ¬ (2*553+1).Prime) : ∃ k : ℕ, 6 ≤ k ∧ k ≤ 553 ∧ (k*553+1).Prime :=
  absurd hp (by norm_num)
private theorem exists_554 (hp : Nat.Prime 554) (hm : 554 % 3 = 2) (hx : ¬ (2*554+1).Prime) : ∃ k : ℕ, 6 ≤ k ∧ k ≤ 554 ∧ (k*554+1).Prime :=
  absurd hp (by norm_num)
private theorem exists_555 (hp : Nat.Prime 555) (hm : 555 % 3 = 2) (hx : ¬ (2*555+1).Prime) : ∃ k : ℕ, 6 ≤ k ∧ k ≤ 555 ∧ (k*555+1).Prime :=
  absurd hp (by norm_num)
private theorem exists_556 (hp : Nat.Prime 556) (hm : 556 % 3 = 2) (hx : ¬ (2*556+1).Prime) : ∃ k : ℕ, 6 ≤ k ∧ k ≤ 556 ∧ (k*556+1).Prime :=
  absurd hp (by norm_num)
private theorem exists_557 (hp : Nat.Prime 557) (hm : 557 % 3 = 2) (hx : ¬ (2*557+1).Prime) : ∃ k : ℕ, 6 ≤ k ∧ k ≤ 557 ∧ (k*557+1).Prime :=
  ⟨6, by norm_num, by norm_num, (by norm_num)⟩
private theorem exists_558 (hp : Nat.Prime 558) (hm : 558 % 3 = 2) (hx : ¬ (2*558+1).Prime) : ∃ k : ℕ, 6 ≤ k ∧ k ≤ 558 ∧ (k*558+1).Prime :=
  absurd hp (by norm_num)
private theorem exists_559 (hp : Nat.Prime 559) (hm : 559 % 3 = 2) (hx : ¬ (2*559+1).Prime) : ∃ k : ℕ, 6 ≤ k ∧ k ≤ 559 ∧ (k*559+1).Prime :=
  absurd hp (by norm_num)
private theorem exists_560 (hp : Nat.Prime 560) (hm : 560 % 3 = 2) (hx : ¬ (2*560+1).Prime) : ∃ k : ℕ, 6 ≤ k ∧ k ≤ 560 ∧ (k*560+1).Prime :=
  absurd hp (by norm_num)
private theorem exists_561 (hp : Nat.Prime 561) (hm : 561 % 3 = 2) (hx : ¬ (2*561+1).Prime) : ∃ k : ℕ, 6 ≤ k ∧ k ≤ 561 ∧ (k*561+1).Prime :=
  absurd hp (by norm_num)
private theorem exists_562 (hp : Nat.Prime 562) (hm : 562 % 3 = 2) (hx : ¬ (2*562+1).Prime) : ∃ k : ℕ, 6 ≤ k ∧ k ≤ 562 ∧ (k*562+1).Prime :=
  absurd hp (by norm_num)
private theorem exists_563 (hp : Nat.Prime 563) (hm : 563 % 3 = 2) (hx : ¬ (2*563+1).Prime) : ∃ k : ℕ, 6 ≤ k ∧ k ≤ 563 ∧ (k*563+1).Prime :=
  ⟨14, by norm_num, by norm_num, (by norm_num)⟩
private theorem exists_564 (hp : Nat.Prime 564) (hm : 564 % 3 = 2) (hx : ¬ (2*564+1).Prime) : ∃ k : ℕ, 6 ≤ k ∧ k ≤ 564 ∧ (k*564+1).Prime :=
  absurd hp (by norm_num)
private theorem exists_565 (hp : Nat.Prime 565) (hm : 565 % 3 = 2) (hx : ¬ (2*565+1).Prime) : ∃ k : ℕ, 6 ≤ k ∧ k ≤ 565 ∧ (k*565+1).Prime :=
  absurd hp (by norm_num)
private theorem exists_566 (hp : Nat.Prime 566) (hm : 566 % 3 = 2) (hx : ¬ (2*566+1).Prime) : ∃ k : ℕ, 6 ≤ k ∧ k ≤ 566 ∧ (k*566+1).Prime :=
  absurd hp (by norm_num)
private theorem exists_567 (hp : Nat.Prime 567) (hm : 567 % 3 = 2) (hx : ¬ (2*567+1).Prime) : ∃ k : ℕ, 6 ≤ k ∧ k ≤ 567 ∧ (k*567+1).Prime :=
  absurd hp (by norm_num)
private theorem exists_568 (hp : Nat.Prime 568) (hm : 568 % 3 = 2) (hx : ¬ (2*568+1).Prime) : ∃ k : ℕ, 6 ≤ k ∧ k ≤ 568 ∧ (k*568+1).Prime :=
  absurd hp (by norm_num)
private theorem exists_569 (hp : Nat.Prime 569) (hm : 569 % 3 = 2) (hx : ¬ (2*569+1).Prime) : ∃ k : ℕ, 6 ≤ k ∧ k ≤ 569 ∧ (k*569+1).Prime :=
  ⟨12, by norm_num, by norm_num, (by norm_num)⟩
private theorem exists_570 (hp : Nat.Prime 570) (hm : 570 % 3 = 2) (hx : ¬ (2*570+1).Prime) : ∃ k : ℕ, 6 ≤ k ∧ k ≤ 570 ∧ (k*570+1).Prime :=
  absurd hp (by norm_num)
private theorem exists_571 (hp : Nat.Prime 571) (hm : 571 % 3 = 2) (hx : ¬ (2*571+1).Prime) : ∃ k : ℕ, 6 ≤ k ∧ k ≤ 571 ∧ (k*571+1).Prime :=
  absurd hm (by decide)
private theorem exists_572 (hp : Nat.Prime 572) (hm : 572 % 3 = 2) (hx : ¬ (2*572+1).Prime) : ∃ k : ℕ, 6 ≤ k ∧ k ≤ 572 ∧ (k*572+1).Prime :=
  absurd hp (by norm_num)
private theorem exists_573 (hp : Nat.Prime 573) (hm : 573 % 3 = 2) (hx : ¬ (2*573+1).Prime) : ∃ k : ℕ, 6 ≤ k ∧ k ≤ 573 ∧ (k*573+1).Prime :=
  absurd hp (by norm_num)
private theorem exists_574 (hp : Nat.Prime 574) (hm : 574 % 3 = 2) (hx : ¬ (2*574+1).Prime) : ∃ k : ℕ, 6 ≤ k ∧ k ≤ 574 ∧ (k*574+1).Prime :=
  absurd hp (by norm_num)
private theorem exists_575 (hp : Nat.Prime 575) (hm : 575 % 3 = 2) (hx : ¬ (2*575+1).Prime) : ∃ k : ℕ, 6 ≤ k ∧ k ≤ 575 ∧ (k*575+1).Prime :=
  absurd hp (by norm_num)
private theorem exists_576 (hp : Nat.Prime 576) (hm : 576 % 3 = 2) (hx : ¬ (2*576+1).Prime) : ∃ k : ℕ, 6 ≤ k ∧ k ≤ 576 ∧ (k*576+1).Prime :=
  absurd hp (by norm_num)
private theorem exists_577 (hp : Nat.Prime 577) (hm : 577 % 3 = 2) (hx : ¬ (2*577+1).Prime) : ∃ k : ℕ, 6 ≤ k ∧ k ≤ 577 ∧ (k*577+1).Prime :=
  absurd hm (by decide)
private theorem exists_578 (hp : Nat.Prime 578) (hm : 578 % 3 = 2) (hx : ¬ (2*578+1).Prime) : ∃ k : ℕ, 6 ≤ k ∧ k ≤ 578 ∧ (k*578+1).Prime :=
  absurd hp (by norm_num)
private theorem exists_579 (hp : Nat.Prime 579) (hm : 579 % 3 = 2) (hx : ¬ (2*579+1).Prime) : ∃ k : ℕ, 6 ≤ k ∧ k ≤ 579 ∧ (k*579+1).Prime :=
  absurd hp (by norm_num)
private theorem exists_580 (hp : Nat.Prime 580) (hm : 580 % 3 = 2) (hx : ¬ (2*580+1).Prime) : ∃ k : ℕ, 6 ≤ k ∧ k ≤ 580 ∧ (k*580+1).Prime :=
  absurd hp (by norm_num)
private theorem exists_581 (hp : Nat.Prime 581) (hm : 581 % 3 = 2) (hx : ¬ (2*581+1).Prime) : ∃ k : ℕ, 6 ≤ k ∧ k ≤ 581 ∧ (k*581+1).Prime :=
  absurd hp (by norm_num)
private theorem exists_582 (hp : Nat.Prime 582) (hm : 582 % 3 = 2) (hx : ¬ (2*582+1).Prime) : ∃ k : ℕ, 6 ≤ k ∧ k ≤ 582 ∧ (k*582+1).Prime :=
  absurd hp (by norm_num)
private theorem exists_583 (hp : Nat.Prime 583) (hm : 583 % 3 = 2) (hx : ¬ (2*583+1).Prime) : ∃ k : ℕ, 6 ≤ k ∧ k ≤ 583 ∧ (k*583+1).Prime :=
  absurd hp (by norm_num)
private theorem exists_584 (hp : Nat.Prime 584) (hm : 584 % 3 = 2) (hx : ¬ (2*584+1).Prime) : ∃ k : ℕ, 6 ≤ k ∧ k ≤ 584 ∧ (k*584+1).Prime :=
  absurd hp (by norm_num)
private theorem exists_585 (hp : Nat.Prime 585) (hm : 585 % 3 = 2) (hx : ¬ (2*585+1).Prime) : ∃ k : ℕ, 6 ≤ k ∧ k ≤ 585 ∧ (k*585+1).Prime :=
  absurd hp (by norm_num)
private theorem exists_586 (hp : Nat.Prime 586) (hm : 586 % 3 = 2) (hx : ¬ (2*586+1).Prime) : ∃ k : ℕ, 6 ≤ k ∧ k ≤ 586 ∧ (k*586+1).Prime :=
  absurd hp (by norm_num)
private theorem exists_587 (hp : Nat.Prime 587) (hm : 587 % 3 = 2) (hx : ¬ (2*587+1).Prime) : ∃ k : ℕ, 6 ≤ k ∧ k ≤ 587 ∧ (k*587+1).Prime :=
  ⟨14, by norm_num, by norm_num, (by norm_num)⟩
private theorem exists_588 (hp : Nat.Prime 588) (hm : 588 % 3 = 2) (hx : ¬ (2*588+1).Prime) : ∃ k : ℕ, 6 ≤ k ∧ k ≤ 588 ∧ (k*588+1).Prime :=
  absurd hp (by norm_num)
private theorem exists_589 (hp : Nat.Prime 589) (hm : 589 % 3 = 2) (hx : ¬ (2*589+1).Prime) : ∃ k : ℕ, 6 ≤ k ∧ k ≤ 589 ∧ (k*589+1).Prime :=
  absurd hp (by norm_num)
private theorem exists_590 (hp : Nat.Prime 590) (hm : 590 % 3 = 2) (hx : ¬ (2*590+1).Prime) : ∃ k : ℕ, 6 ≤ k ∧ k ≤ 590 ∧ (k*590+1).Prime :=
  absurd hp (by norm_num)
private theorem exists_591 (hp : Nat.Prime 591) (hm : 591 % 3 = 2) (hx : ¬ (2*591+1).Prime) : ∃ k : ℕ, 6 ≤ k ∧ k ≤ 591 ∧ (k*591+1).Prime :=
  absurd hp (by norm_num)
private theorem exists_592 (hp : Nat.Prime 592) (hm : 592 % 3 = 2) (hx : ¬ (2*592+1).Prime) : ∃ k : ℕ, 6 ≤ k ∧ k ≤ 592 ∧ (k*592+1).Prime :=
  absurd hp (by norm_num)
private theorem exists_593 (hp : Nat.Prime 593) (hm : 593 % 3 = 2) (hx : ¬ (2*593+1).Prime) : ∃ k : ℕ, 6 ≤ k ∧ k ≤ 593 ∧ (k*593+1).Prime :=
  absurd hx (by norm_num)
private theorem exists_594 (hp : Nat.Prime 594) (hm : 594 % 3 = 2) (hx : ¬ (2*594+1).Prime) : ∃ k : ℕ, 6 ≤ k ∧ k ≤ 594 ∧ (k*594+1).Prime :=
  absurd hp (by norm_num)
private theorem exists_595 (hp : Nat.Prime 595) (hm : 595 % 3 = 2) (hx : ¬ (2*595+1).Prime) : ∃ k : ℕ, 6 ≤ k ∧ k ≤ 595 ∧ (k*595+1).Prime :=
  absurd hp (by norm_num)
private theorem exists_596 (hp : Nat.Prime 596) (hm : 596 % 3 = 2) (hx : ¬ (2*596+1).Prime) : ∃ k : ℕ, 6 ≤ k ∧ k ≤ 596 ∧ (k*596+1).Prime :=
  absurd hp (by norm_num)
private theorem exists_597 (hp : Nat.Prime 597) (hm : 597 % 3 = 2) (hx : ¬ (2*597+1).Prime) : ∃ k : ℕ, 6 ≤ k ∧ k ≤ 597 ∧ (k*597+1).Prime :=
  absurd hp (by norm_num)
private theorem exists_598 (hp : Nat.Prime 598) (hm : 598 % 3 = 2) (hx : ¬ (2*598+1).Prime) : ∃ k : ℕ, 6 ≤ k ∧ k ≤ 598 ∧ (k*598+1).Prime :=
  absurd hp (by norm_num)
private theorem exists_599 (hp : Nat.Prime 599) (hm : 599 % 3 = 2) (hx : ¬ (2*599+1).Prime) : ∃ k : ℕ, 6 ≤ k ∧ k ≤ 599 ∧ (k*599+1).Prime :=
  ⟨8, by norm_num, by norm_num, (by norm_num)⟩
private theorem exists_600 (hp : Nat.Prime 600) (hm : 600 % 3 = 2) (hx : ¬ (2*600+1).Prime) : ∃ k : ℕ, 6 ≤ k ∧ k ≤ 600 ∧ (k*600+1).Prime :=
  absurd hp (by norm_num)
private theorem exists_601 (hp : Nat.Prime 601) (hm : 601 % 3 = 2) (hx : ¬ (2*601+1).Prime) : ∃ k : ℕ, 6 ≤ k ∧ k ≤ 601 ∧ (k*601+1).Prime :=
  absurd hm (by decide)
private theorem exists_602 (hp : Nat.Prime 602) (hm : 602 % 3 = 2) (hx : ¬ (2*602+1).Prime) : ∃ k : ℕ, 6 ≤ k ∧ k ≤ 602 ∧ (k*602+1).Prime :=
  absurd hp (by norm_num)
private theorem exists_603 (hp : Nat.Prime 603) (hm : 603 % 3 = 2) (hx : ¬ (2*603+1).Prime) : ∃ k : ℕ, 6 ≤ k ∧ k ≤ 603 ∧ (k*603+1).Prime :=
  absurd hp (by norm_num)
private theorem exists_604 (hp : Nat.Prime 604) (hm : 604 % 3 = 2) (hx : ¬ (2*604+1).Prime) : ∃ k : ℕ, 6 ≤ k ∧ k ≤ 604 ∧ (k*604+1).Prime :=
  absurd hp (by norm_num)

private theorem block_455_479 (q : ℕ) (hlo : 455 ≤ q) (hhi : q ≤ 479) (h0 : q.Prime) (h1 : q % 3 = 2) (h2 : ¬ (2*q+1).Prime) :
    ∃ k : ℕ, 6 ≤ k ∧ k ≤ q ∧ (k*q+1).Prime := by
  interval_cases q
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
  · exact exists_478 h0 h1 h2
  · exact exists_479 h0 h1 h2
private theorem block_480_504 (q : ℕ) (hlo : 480 ≤ q) (hhi : q ≤ 504) (h0 : q.Prime) (h1 : q % 3 = 2) (h2 : ¬ (2*q+1).Prime) :
    ∃ k : ℕ, 6 ≤ k ∧ k ≤ q ∧ (k*q+1).Prime := by
  interval_cases q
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
  · exact exists_503 h0 h1 h2
  · exact exists_504 h0 h1 h2
private theorem block_505_529 (q : ℕ) (hlo : 505 ≤ q) (hhi : q ≤ 529) (h0 : q.Prime) (h1 : q % 3 = 2) (h2 : ¬ (2*q+1).Prime) :
    ∃ k : ℕ, 6 ≤ k ∧ k ≤ q ∧ (k*q+1).Prime := by
  interval_cases q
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
  · exact exists_528 h0 h1 h2
  · exact exists_529 h0 h1 h2
private theorem block_530_554 (q : ℕ) (hlo : 530 ≤ q) (hhi : q ≤ 554) (h0 : q.Prime) (h1 : q % 3 = 2) (h2 : ¬ (2*q+1).Prime) :
    ∃ k : ℕ, 6 ≤ k ∧ k ≤ q ∧ (k*q+1).Prime := by
  interval_cases q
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
  · exact exists_553 h0 h1 h2
  · exact exists_554 h0 h1 h2
private theorem block_555_579 (q : ℕ) (hlo : 555 ≤ q) (hhi : q ≤ 579) (h0 : q.Prime) (h1 : q % 3 = 2) (h2 : ¬ (2*q+1).Prime) :
    ∃ k : ℕ, 6 ≤ k ∧ k ≤ q ∧ (k*q+1).Prime := by
  interval_cases q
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
  · exact exists_578 h0 h1 h2
  · exact exists_579 h0 h1 h2
private theorem block_580_604 (q : ℕ) (hlo : 580 ≤ q) (hhi : q ≤ 604) (h0 : q.Prime) (h1 : q % 3 = 2) (h2 : ¬ (2*q+1).Prime) :
    ∃ k : ℕ, 6 ≤ k ∧ k ≤ q ∧ (k*q+1).Prime := by
  interval_cases q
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
  · exact exists_603 h0 h1 h2
  · exact exists_604 h0 h1 h2

private theorem of_range (q : ℕ) (hlo : 455 ≤ q) (hN : q ≤ 604) (h0 : q.Prime) (h1 : q % 3 = 2) (h2 : ¬ (2*q+1).Prime) :
    ∃ k : ℕ, 6 ≤ k ∧ k ≤ q ∧ (k*q+1).Prime := by
  rcases Nat.lt_or_ge q 480 with h480 | h480
  · exact block_455_479 q hlo (Nat.lt_succ_iff.mp h480) h0 h1 h2
  rcases Nat.lt_or_ge q 505 with h505 | h505
  · exact block_480_504 q h480 (Nat.lt_succ_iff.mp h505) h0 h1 h2
  rcases Nat.lt_or_ge q 530 with h530 | h530
  · exact block_505_529 q h505 (Nat.lt_succ_iff.mp h530) h0 h1 h2
  rcases Nat.lt_or_ge q 555 with h555 | h555
  · exact block_530_554 q h530 (Nat.lt_succ_iff.mp h555) h0 h1 h2
  rcases Nat.lt_or_ge q 580 with h580 | h580
  · exact block_555_579 q h555 (Nat.lt_succ_iff.mp h580) h0 h1 h2
  exact block_580_604 q h580 hN h0 h1 h2

def H1 : Prop := ∀ q : ℕ, 454 < q → q ≤ 604 → q.Prime → q % 3 = 2 → ¬ (2*q+1).Prime → ∃ k : ℕ, 6 ≤ k ∧ k ≤ q ∧ (k*q+1).Prime

def H2 : Prop := ∀ q : ℕ, 604 < q → q.Prime → q % 3 = 2 → ¬ (2*q+1).Prime → ∃ k : ℕ, 6 ≤ k ∧ k ≤ q ∧ (k*q+1).Prime

theorem H1_holds : H1 := by
  intro q hlo hhi h0 h1 h2
  have hl : 455 ≤ q := by omega
  exact of_range q hl hhi h0 h1 h2

theorem main : H1 → H2 → OMA.R_oeis_a035095_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 q hlo a0 a1 a2
  by_cases hle : q ≤ 604
  · exact h1 q hlo hle a0 a1 a2
  · exact h2 q (by omega) a0 a1 a2

end OMA.R_oeis_a035095_R1_H2_R1_H2_R1_H2_R1_H2_R1

import OMAReductions.R_oeis_a098700_R1_H2_R1_H2_R1_H2_R1
import Mathlib

/-! Threshold split for H2 of oeis-a098700.R1.H2.R1.H2.R1.H2.R1 at k = 612 (cases in [463, 612]). -/

namespace OMA.R_oeis_a098700_R1_H2_R1_H2_R1_H2_R1_H2_R1

open OMA.S_oeis_a098700
private lemma ad_semiprime {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hne : p ≠ q) : arithDeriv (p*q) = p + q := by
  have hpq : p * q ≠ 0 := Nat.mul_ne_zero hp.ne_zero hq.ne_zero
  unfold arithDeriv
  rw [if_neg hpq, Nat.primeFactors_mul hp.ne_zero hq.ne_zero, hp.primeFactors, hq.primeFactors]
  rw [Finset.sum_union (by simpa [Finset.disjoint_singleton] using hne), Finset.sum_singleton, Finset.sum_singleton, Nat.factorization_mul hp.ne_zero hq.ne_zero]
  simp [hp.factorization, hq.factorization, hne, hne.symm, Nat.mul_div_cancel_left _ hp.pos, Nat.mul_div_cancel _ hq.pos]
  omega

private lemma ad_sq {p : ℕ} (hp : p.Prime) : arithDeriv (p*p) = 2*p := by
  have hpq : p * p ≠ 0 := Nat.mul_ne_zero hp.ne_zero hp.ne_zero
  unfold arithDeriv
  rw [if_neg hpq, Nat.primeFactors_mul hp.ne_zero hp.ne_zero, hp.primeFactors]
  simp [Nat.factorization_mul hp.ne_zero hp.ne_zero, hp.factorization, Nat.mul_div_cancel _ hp.pos]

private theorem exists_463 (he : Even 463) :
    ∃ x : ℕ, arithDeriv x = 463 :=
  absurd he (by decide)
private theorem exists_464 (he : Even 464) :
    ∃ x : ℕ, arithDeriv x = 464 :=
  ⟨1383, by rw [show (1383:ℕ) = 3*461 by norm_num, ad_semiprime (p := 3) (q := 461) (by norm_num) (by norm_num) (by norm_num)]⟩
private theorem exists_465 (he : Even 465) :
    ∃ x : ℕ, arithDeriv x = 465 :=
  absurd he (by decide)
private theorem exists_466 (he : Even 466) :
    ∃ x : ℕ, arithDeriv x = 466 :=
  ⟨1389, by rw [show (1389:ℕ) = 3*463 by norm_num, ad_semiprime (p := 3) (q := 463) (by norm_num) (by norm_num) (by norm_num)]⟩
private theorem exists_467 (he : Even 467) :
    ∃ x : ℕ, arithDeriv x = 467 :=
  absurd he (by decide)
private theorem exists_468 (he : Even 468) :
    ∃ x : ℕ, arithDeriv x = 468 :=
  ⟨2315, by rw [show (2315:ℕ) = 5*463 by norm_num, ad_semiprime (p := 5) (q := 463) (by norm_num) (by norm_num) (by norm_num)]⟩
private theorem exists_469 (he : Even 469) :
    ∃ x : ℕ, arithDeriv x = 469 :=
  absurd he (by decide)
private theorem exists_470 (he : Even 470) :
    ∃ x : ℕ, arithDeriv x = 470 :=
  ⟨1401, by rw [show (1401:ℕ) = 3*467 by norm_num, ad_semiprime (p := 3) (q := 467) (by norm_num) (by norm_num) (by norm_num)]⟩
private theorem exists_471 (he : Even 471) :
    ∃ x : ℕ, arithDeriv x = 471 :=
  absurd he (by decide)
private theorem exists_472 (he : Even 472) :
    ∃ x : ℕ, arithDeriv x = 472 :=
  ⟨2335, by rw [show (2335:ℕ) = 5*467 by norm_num, ad_semiprime (p := 5) (q := 467) (by norm_num) (by norm_num) (by norm_num)]⟩
private theorem exists_473 (he : Even 473) :
    ∃ x : ℕ, arithDeriv x = 473 :=
  absurd he (by decide)
private theorem exists_474 (he : Even 474) :
    ∃ x : ℕ, arithDeriv x = 474 :=
  ⟨3269, by rw [show (3269:ℕ) = 7*467 by norm_num, ad_semiprime (p := 7) (q := 467) (by norm_num) (by norm_num) (by norm_num)]⟩
private theorem exists_475 (he : Even 475) :
    ∃ x : ℕ, arithDeriv x = 475 :=
  absurd he (by decide)
private theorem exists_476 (he : Even 476) :
    ∃ x : ℕ, arithDeriv x = 476 :=
  ⟨6019, by rw [show (6019:ℕ) = 13*463 by norm_num, ad_semiprime (p := 13) (q := 463) (by norm_num) (by norm_num) (by norm_num)]⟩
private theorem exists_477 (he : Even 477) :
    ∃ x : ℕ, arithDeriv x = 477 :=
  absurd he (by decide)
private theorem exists_478 (he : Even 478) :
    ∃ x : ℕ, arithDeriv x = 478 :=
  ⟨5137, by rw [show (5137:ℕ) = 11*467 by norm_num, ad_semiprime (p := 11) (q := 467) (by norm_num) (by norm_num) (by norm_num)]⟩
private theorem exists_479 (he : Even 479) :
    ∃ x : ℕ, arithDeriv x = 479 :=
  absurd he (by decide)
private theorem exists_480 (he : Even 480) :
    ∃ x : ℕ, arithDeriv x = 480 :=
  ⟨6071, by rw [show (6071:ℕ) = 13*467 by norm_num, ad_semiprime (p := 13) (q := 467) (by norm_num) (by norm_num) (by norm_num)]⟩
private theorem exists_481 (he : Even 481) :
    ∃ x : ℕ, arithDeriv x = 481 :=
  absurd he (by decide)
private theorem exists_482 (he : Even 482) :
    ∃ x : ℕ, arithDeriv x = 482 :=
  ⟨1437, by rw [show (1437:ℕ) = 3*479 by norm_num, ad_semiprime (p := 3) (q := 479) (by norm_num) (by norm_num) (by norm_num)]⟩
private theorem exists_483 (he : Even 483) :
    ∃ x : ℕ, arithDeriv x = 483 :=
  absurd he (by decide)
private theorem exists_484 (he : Even 484) :
    ∃ x : ℕ, arithDeriv x = 484 :=
  ⟨2395, by rw [show (2395:ℕ) = 5*479 by norm_num, ad_semiprime (p := 5) (q := 479) (by norm_num) (by norm_num) (by norm_num)]⟩
private theorem exists_485 (he : Even 485) :
    ∃ x : ℕ, arithDeriv x = 485 :=
  absurd he (by decide)
private theorem exists_486 (he : Even 486) :
    ∃ x : ℕ, arithDeriv x = 486 :=
  ⟨3353, by rw [show (3353:ℕ) = 7*479 by norm_num, ad_semiprime (p := 7) (q := 479) (by norm_num) (by norm_num) (by norm_num)]⟩
private theorem exists_487 (he : Even 487) :
    ∃ x : ℕ, arithDeriv x = 487 :=
  absurd he (by decide)
private theorem exists_488 (he : Even 488) :
    ∃ x : ℕ, arithDeriv x = 488 :=
  ⟨14167, by rw [show (14167:ℕ) = 31*457 by norm_num, ad_semiprime (p := 31) (q := 457) (by norm_num) (by norm_num) (by norm_num)]⟩
private theorem exists_489 (he : Even 489) :
    ∃ x : ℕ, arithDeriv x = 489 :=
  absurd he (by decide)
private theorem exists_490 (he : Even 490) :
    ∃ x : ℕ, arithDeriv x = 490 :=
  ⟨1461, by rw [show (1461:ℕ) = 3*487 by norm_num, ad_semiprime (p := 3) (q := 487) (by norm_num) (by norm_num) (by norm_num)]⟩
private theorem exists_491 (he : Even 491) :
    ∃ x : ℕ, arithDeriv x = 491 :=
  absurd he (by decide)
private theorem exists_492 (he : Even 492) :
    ∃ x : ℕ, arithDeriv x = 492 :=
  ⟨2435, by rw [show (2435:ℕ) = 5*487 by norm_num, ad_semiprime (p := 5) (q := 487) (by norm_num) (by norm_num) (by norm_num)]⟩
private theorem exists_493 (he : Even 493) :
    ∃ x : ℕ, arithDeriv x = 493 :=
  absurd he (by decide)
private theorem exists_494 (he : Even 494) :
    ∃ x : ℕ, arithDeriv x = 494 :=
  ⟨1473, by rw [show (1473:ℕ) = 3*491 by norm_num, ad_semiprime (p := 3) (q := 491) (by norm_num) (by norm_num) (by norm_num)]⟩
private theorem exists_495 (he : Even 495) :
    ∃ x : ℕ, arithDeriv x = 495 :=
  absurd he (by decide)
private theorem exists_496 (he : Even 496) :
    ∃ x : ℕ, arithDeriv x = 496 :=
  ⟨2455, by rw [show (2455:ℕ) = 5*491 by norm_num, ad_semiprime (p := 5) (q := 491) (by norm_num) (by norm_num) (by norm_num)]⟩
private theorem exists_497 (he : Even 497) :
    ∃ x : ℕ, arithDeriv x = 497 :=
  absurd he (by decide)
private theorem exists_498 (he : Even 498) :
    ∃ x : ℕ, arithDeriv x = 498 :=
  ⟨3437, by rw [show (3437:ℕ) = 7*491 by norm_num, ad_semiprime (p := 7) (q := 491) (by norm_num) (by norm_num) (by norm_num)]⟩
private theorem exists_499 (he : Even 499) :
    ∃ x : ℕ, arithDeriv x = 499 :=
  absurd he (by decide)
private theorem exists_500 (he : Even 500) :
    ∃ x : ℕ, arithDeriv x = 500 :=
  ⟨6331, by rw [show (6331:ℕ) = 13*487 by norm_num, ad_semiprime (p := 13) (q := 487) (by norm_num) (by norm_num) (by norm_num)]⟩
private theorem exists_501 (he : Even 501) :
    ∃ x : ℕ, arithDeriv x = 501 :=
  absurd he (by decide)
private theorem exists_502 (he : Even 502) :
    ∃ x : ℕ, arithDeriv x = 502 :=
  ⟨1497, by rw [show (1497:ℕ) = 3*499 by norm_num, ad_semiprime (p := 3) (q := 499) (by norm_num) (by norm_num) (by norm_num)]⟩
private theorem exists_503 (he : Even 503) :
    ∃ x : ℕ, arithDeriv x = 503 :=
  absurd he (by decide)
private theorem exists_504 (he : Even 504) :
    ∃ x : ℕ, arithDeriv x = 504 :=
  ⟨2495, by rw [show (2495:ℕ) = 5*499 by norm_num, ad_semiprime (p := 5) (q := 499) (by norm_num) (by norm_num) (by norm_num)]⟩
private theorem exists_505 (he : Even 505) :
    ∃ x : ℕ, arithDeriv x = 505 :=
  absurd he (by decide)
private theorem exists_506 (he : Even 506) :
    ∃ x : ℕ, arithDeriv x = 506 :=
  ⟨1509, by rw [show (1509:ℕ) = 3*503 by norm_num, ad_semiprime (p := 3) (q := 503) (by norm_num) (by norm_num) (by norm_num)]⟩
private theorem exists_507 (he : Even 507) :
    ∃ x : ℕ, arithDeriv x = 507 :=
  absurd he (by decide)
private theorem exists_508 (he : Even 508) :
    ∃ x : ℕ, arithDeriv x = 508 :=
  ⟨2515, by rw [show (2515:ℕ) = 5*503 by norm_num, ad_semiprime (p := 5) (q := 503) (by norm_num) (by norm_num) (by norm_num)]⟩
private theorem exists_509 (he : Even 509) :
    ∃ x : ℕ, arithDeriv x = 509 :=
  absurd he (by decide)
private theorem exists_510 (he : Even 510) :
    ∃ x : ℕ, arithDeriv x = 510 :=
  ⟨3521, by rw [show (3521:ℕ) = 7*503 by norm_num, ad_semiprime (p := 7) (q := 503) (by norm_num) (by norm_num) (by norm_num)]⟩
private theorem exists_511 (he : Even 511) :
    ∃ x : ℕ, arithDeriv x = 511 :=
  absurd he (by decide)
private theorem exists_512 (he : Even 512) :
    ∃ x : ℕ, arithDeriv x = 512 :=
  ⟨1527, by rw [show (1527:ℕ) = 3*509 by norm_num, ad_semiprime (p := 3) (q := 509) (by norm_num) (by norm_num) (by norm_num)]⟩
private theorem exists_513 (he : Even 513) :
    ∃ x : ℕ, arithDeriv x = 513 :=
  absurd he (by decide)
private theorem exists_514 (he : Even 514) :
    ∃ x : ℕ, arithDeriv x = 514 :=
  ⟨2545, by rw [show (2545:ℕ) = 5*509 by norm_num, ad_semiprime (p := 5) (q := 509) (by norm_num) (by norm_num) (by norm_num)]⟩
private theorem exists_515 (he : Even 515) :
    ∃ x : ℕ, arithDeriv x = 515 :=
  absurd he (by decide)
private theorem exists_516 (he : Even 516) :
    ∃ x : ℕ, arithDeriv x = 516 :=
  ⟨3563, by rw [show (3563:ℕ) = 7*509 by norm_num, ad_semiprime (p := 7) (q := 509) (by norm_num) (by norm_num) (by norm_num)]⟩
private theorem exists_517 (he : Even 517) :
    ∃ x : ℕ, arithDeriv x = 517 :=
  absurd he (by decide)
private theorem exists_518 (he : Even 518) :
    ∃ x : ℕ, arithDeriv x = 518 :=
  ⟨9481, by rw [show (9481:ℕ) = 19*499 by norm_num, ad_semiprime (p := 19) (q := 499) (by norm_num) (by norm_num) (by norm_num)]⟩
private theorem exists_519 (he : Even 519) :
    ∃ x : ℕ, arithDeriv x = 519 :=
  absurd he (by decide)
private theorem exists_520 (he : Even 520) :
    ∃ x : ℕ, arithDeriv x = 520 :=
  ⟨5599, by rw [show (5599:ℕ) = 11*509 by norm_num, ad_semiprime (p := 11) (q := 509) (by norm_num) (by norm_num) (by norm_num)]⟩
private theorem exists_521 (he : Even 521) :
    ∃ x : ℕ, arithDeriv x = 521 :=
  absurd he (by decide)
private theorem exists_522 (he : Even 522) :
    ∃ x : ℕ, arithDeriv x = 522 :=
  ⟨6617, by rw [show (6617:ℕ) = 13*509 by norm_num, ad_semiprime (p := 13) (q := 509) (by norm_num) (by norm_num) (by norm_num)]⟩
private theorem exists_523 (he : Even 523) :
    ∃ x : ℕ, arithDeriv x = 523 :=
  absurd he (by decide)
private theorem exists_524 (he : Even 524) :
    ∃ x : ℕ, arithDeriv x = 524 :=
  ⟨1563, by rw [show (1563:ℕ) = 3*521 by norm_num, ad_semiprime (p := 3) (q := 521) (by norm_num) (by norm_num) (by norm_num)]⟩
private theorem exists_525 (he : Even 525) :
    ∃ x : ℕ, arithDeriv x = 525 :=
  absurd he (by decide)
private theorem exists_526 (he : Even 526) :
    ∃ x : ℕ, arithDeriv x = 526 :=
  ⟨1569, by rw [show (1569:ℕ) = 3*523 by norm_num, ad_semiprime (p := 3) (q := 523) (by norm_num) (by norm_num) (by norm_num)]⟩
private theorem exists_527 (he : Even 527) :
    ∃ x : ℕ, arithDeriv x = 527 :=
  absurd he (by decide)
private theorem exists_528 (he : Even 528) :
    ∃ x : ℕ, arithDeriv x = 528 :=
  ⟨2615, by rw [show (2615:ℕ) = 5*523 by norm_num, ad_semiprime (p := 5) (q := 523) (by norm_num) (by norm_num) (by norm_num)]⟩
private theorem exists_529 (he : Even 529) :
    ∃ x : ℕ, arithDeriv x = 529 :=
  absurd he (by decide)
private theorem exists_530 (he : Even 530) :
    ∃ x : ℕ, arithDeriv x = 530 :=
  ⟨3661, by rw [show (3661:ℕ) = 7*523 by norm_num, ad_semiprime (p := 7) (q := 523) (by norm_num) (by norm_num) (by norm_num)]⟩
private theorem exists_531 (he : Even 531) :
    ∃ x : ℕ, arithDeriv x = 531 :=
  absurd he (by decide)
private theorem exists_532 (he : Even 532) :
    ∃ x : ℕ, arithDeriv x = 532 :=
  ⟨5731, by rw [show (5731:ℕ) = 11*521 by norm_num, ad_semiprime (p := 11) (q := 521) (by norm_num) (by norm_num) (by norm_num)]⟩
private theorem exists_533 (he : Even 533) :
    ∃ x : ℕ, arithDeriv x = 533 :=
  absurd he (by decide)
private theorem exists_534 (he : Even 534) :
    ∃ x : ℕ, arithDeriv x = 534 :=
  ⟨5753, by rw [show (5753:ℕ) = 11*523 by norm_num, ad_semiprime (p := 11) (q := 523) (by norm_num) (by norm_num) (by norm_num)]⟩
private theorem exists_535 (he : Even 535) :
    ∃ x : ℕ, arithDeriv x = 535 :=
  absurd he (by decide)
private theorem exists_536 (he : Even 536) :
    ∃ x : ℕ, arithDeriv x = 536 :=
  ⟨6799, by rw [show (6799:ℕ) = 13*523 by norm_num, ad_semiprime (p := 13) (q := 523) (by norm_num) (by norm_num) (by norm_num)]⟩
private theorem exists_537 (he : Even 537) :
    ∃ x : ℕ, arithDeriv x = 537 :=
  absurd he (by decide)
private theorem exists_538 (he : Even 538) :
    ∃ x : ℕ, arithDeriv x = 538 :=
  ⟨8857, by rw [show (8857:ℕ) = 17*521 by norm_num, ad_semiprime (p := 17) (q := 521) (by norm_num) (by norm_num) (by norm_num)]⟩
private theorem exists_539 (he : Even 539) :
    ∃ x : ℕ, arithDeriv x = 539 :=
  absurd he (by decide)
private theorem exists_540 (he : Even 540) :
    ∃ x : ℕ, arithDeriv x = 540 :=
  ⟨8891, by rw [show (8891:ℕ) = 17*523 by norm_num, ad_semiprime (p := 17) (q := 523) (by norm_num) (by norm_num) (by norm_num)]⟩
private theorem exists_541 (he : Even 541) :
    ∃ x : ℕ, arithDeriv x = 541 :=
  absurd he (by decide)
private theorem exists_542 (he : Even 542) :
    ∃ x : ℕ, arithDeriv x = 542 :=
  ⟨9937, by rw [show (9937:ℕ) = 19*523 by norm_num, ad_semiprime (p := 19) (q := 523) (by norm_num) (by norm_num) (by norm_num)]⟩
private theorem exists_543 (he : Even 543) :
    ∃ x : ℕ, arithDeriv x = 543 :=
  absurd he (by decide)
private theorem exists_544 (he : Even 544) :
    ∃ x : ℕ, arithDeriv x = 544 :=
  ⟨1623, by rw [show (1623:ℕ) = 3*541 by norm_num, ad_semiprime (p := 3) (q := 541) (by norm_num) (by norm_num) (by norm_num)]⟩
private theorem exists_545 (he : Even 545) :
    ∃ x : ℕ, arithDeriv x = 545 :=
  absurd he (by decide)
private theorem exists_546 (he : Even 546) :
    ∃ x : ℕ, arithDeriv x = 546 :=
  ⟨2705, by rw [show (2705:ℕ) = 5*541 by norm_num, ad_semiprime (p := 5) (q := 541) (by norm_num) (by norm_num) (by norm_num)]⟩
private theorem exists_547 (he : Even 547) :
    ∃ x : ℕ, arithDeriv x = 547 :=
  absurd he (by decide)
private theorem exists_548 (he : Even 548) :
    ∃ x : ℕ, arithDeriv x = 548 :=
  ⟨3787, by rw [show (3787:ℕ) = 7*541 by norm_num, ad_semiprime (p := 7) (q := 541) (by norm_num) (by norm_num) (by norm_num)]⟩
private theorem exists_549 (he : Even 549) :
    ∃ x : ℕ, arithDeriv x = 549 :=
  absurd he (by decide)
private theorem exists_550 (he : Even 550) :
    ∃ x : ℕ, arithDeriv x = 550 :=
  ⟨1641, by rw [show (1641:ℕ) = 3*547 by norm_num, ad_semiprime (p := 3) (q := 547) (by norm_num) (by norm_num) (by norm_num)]⟩
private theorem exists_551 (he : Even 551) :
    ∃ x : ℕ, arithDeriv x = 551 :=
  absurd he (by decide)
private theorem exists_552 (he : Even 552) :
    ∃ x : ℕ, arithDeriv x = 552 :=
  ⟨2735, by rw [show (2735:ℕ) = 5*547 by norm_num, ad_semiprime (p := 5) (q := 547) (by norm_num) (by norm_num) (by norm_num)]⟩
private theorem exists_553 (he : Even 553) :
    ∃ x : ℕ, arithDeriv x = 553 :=
  absurd he (by decide)
private theorem exists_554 (he : Even 554) :
    ∃ x : ℕ, arithDeriv x = 554 :=
  ⟨3829, by rw [show (3829:ℕ) = 7*547 by norm_num, ad_semiprime (p := 7) (q := 547) (by norm_num) (by norm_num) (by norm_num)]⟩
private theorem exists_555 (he : Even 555) :
    ∃ x : ℕ, arithDeriv x = 555 :=
  absurd he (by decide)
private theorem exists_556 (he : Even 556) :
    ∃ x : ℕ, arithDeriv x = 556 :=
  ⟨23923, by rw [show (23923:ℕ) = 47*509 by norm_num, ad_semiprime (p := 47) (q := 509) (by norm_num) (by norm_num) (by norm_num)]⟩
private theorem exists_557 (he : Even 557) :
    ∃ x : ℕ, arithDeriv x = 557 :=
  absurd he (by decide)
private theorem exists_558 (he : Even 558) :
    ∃ x : ℕ, arithDeriv x = 558 :=
  ⟨6017, by rw [show (6017:ℕ) = 11*547 by norm_num, ad_semiprime (p := 11) (q := 547) (by norm_num) (by norm_num) (by norm_num)]⟩
private theorem exists_559 (he : Even 559) :
    ∃ x : ℕ, arithDeriv x = 559 :=
  absurd he (by decide)
private theorem exists_560 (he : Even 560) :
    ∃ x : ℕ, arithDeriv x = 560 :=
  ⟨1671, by rw [show (1671:ℕ) = 3*557 by norm_num, ad_semiprime (p := 3) (q := 557) (by norm_num) (by norm_num) (by norm_num)]⟩
private theorem exists_561 (he : Even 561) :
    ∃ x : ℕ, arithDeriv x = 561 :=
  absurd he (by decide)
private theorem exists_562 (he : Even 562) :
    ∃ x : ℕ, arithDeriv x = 562 :=
  ⟨2785, by rw [show (2785:ℕ) = 5*557 by norm_num, ad_semiprime (p := 5) (q := 557) (by norm_num) (by norm_num) (by norm_num)]⟩
private theorem exists_563 (he : Even 563) :
    ∃ x : ℕ, arithDeriv x = 563 :=
  absurd he (by decide)
private theorem exists_564 (he : Even 564) :
    ∃ x : ℕ, arithDeriv x = 564 :=
  ⟨3899, by rw [show (3899:ℕ) = 7*557 by norm_num, ad_semiprime (p := 7) (q := 557) (by norm_num) (by norm_num) (by norm_num)]⟩
private theorem exists_565 (he : Even 565) :
    ∃ x : ℕ, arithDeriv x = 565 :=
  absurd he (by decide)
private theorem exists_566 (he : Even 566) :
    ∃ x : ℕ, arithDeriv x = 566 :=
  ⟨1689, by rw [show (1689:ℕ) = 3*563 by norm_num, ad_semiprime (p := 3) (q := 563) (by norm_num) (by norm_num) (by norm_num)]⟩
private theorem exists_567 (he : Even 567) :
    ∃ x : ℕ, arithDeriv x = 567 :=
  absurd he (by decide)
private theorem exists_568 (he : Even 568) :
    ∃ x : ℕ, arithDeriv x = 568 :=
  ⟨2815, by rw [show (2815:ℕ) = 5*563 by norm_num, ad_semiprime (p := 5) (q := 563) (by norm_num) (by norm_num) (by norm_num)]⟩
private theorem exists_569 (he : Even 569) :
    ∃ x : ℕ, arithDeriv x = 569 :=
  absurd he (by decide)
private theorem exists_570 (he : Even 570) :
    ∃ x : ℕ, arithDeriv x = 570 :=
  ⟨3941, by rw [show (3941:ℕ) = 7*563 by norm_num, ad_semiprime (p := 7) (q := 563) (by norm_num) (by norm_num) (by norm_num)]⟩
private theorem exists_571 (he : Even 571) :
    ∃ x : ℕ, arithDeriv x = 571 :=
  absurd he (by decide)
private theorem exists_572 (he : Even 572) :
    ∃ x : ℕ, arithDeriv x = 572 :=
  ⟨1707, by rw [show (1707:ℕ) = 3*569 by norm_num, ad_semiprime (p := 3) (q := 569) (by norm_num) (by norm_num) (by norm_num)]⟩
private theorem exists_573 (he : Even 573) :
    ∃ x : ℕ, arithDeriv x = 573 :=
  absurd he (by decide)
private theorem exists_574 (he : Even 574) :
    ∃ x : ℕ, arithDeriv x = 574 :=
  ⟨1713, by rw [show (1713:ℕ) = 3*571 by norm_num, ad_semiprime (p := 3) (q := 571) (by norm_num) (by norm_num) (by norm_num)]⟩
private theorem exists_575 (he : Even 575) :
    ∃ x : ℕ, arithDeriv x = 575 :=
  absurd he (by decide)
private theorem exists_576 (he : Even 576) :
    ∃ x : ℕ, arithDeriv x = 576 :=
  ⟨2855, by rw [show (2855:ℕ) = 5*571 by norm_num, ad_semiprime (p := 5) (q := 571) (by norm_num) (by norm_num) (by norm_num)]⟩
private theorem exists_577 (he : Even 577) :
    ∃ x : ℕ, arithDeriv x = 577 :=
  absurd he (by decide)
private theorem exists_578 (he : Even 578) :
    ∃ x : ℕ, arithDeriv x = 578 :=
  ⟨3997, by rw [show (3997:ℕ) = 7*571 by norm_num, ad_semiprime (p := 7) (q := 571) (by norm_num) (by norm_num) (by norm_num)]⟩
private theorem exists_579 (he : Even 579) :
    ∃ x : ℕ, arithDeriv x = 579 :=
  absurd he (by decide)
private theorem exists_580 (he : Even 580) :
    ∃ x : ℕ, arithDeriv x = 580 :=
  ⟨1731, by rw [show (1731:ℕ) = 3*577 by norm_num, ad_semiprime (p := 3) (q := 577) (by norm_num) (by norm_num) (by norm_num)]⟩
private theorem exists_581 (he : Even 581) :
    ∃ x : ℕ, arithDeriv x = 581 :=
  absurd he (by decide)
private theorem exists_582 (he : Even 582) :
    ∃ x : ℕ, arithDeriv x = 582 :=
  ⟨2885, by rw [show (2885:ℕ) = 5*577 by norm_num, ad_semiprime (p := 5) (q := 577) (by norm_num) (by norm_num) (by norm_num)]⟩
private theorem exists_583 (he : Even 583) :
    ∃ x : ℕ, arithDeriv x = 583 :=
  absurd he (by decide)
private theorem exists_584 (he : Even 584) :
    ∃ x : ℕ, arithDeriv x = 584 :=
  ⟨4039, by rw [show (4039:ℕ) = 7*577 by norm_num, ad_semiprime (p := 7) (q := 577) (by norm_num) (by norm_num) (by norm_num)]⟩
private theorem exists_585 (he : Even 585) :
    ∃ x : ℕ, arithDeriv x = 585 :=
  absurd he (by decide)
private theorem exists_586 (he : Even 586) :
    ∃ x : ℕ, arithDeriv x = 586 :=
  ⟨9673, by rw [show (9673:ℕ) = 17*569 by norm_num, ad_semiprime (p := 17) (q := 569) (by norm_num) (by norm_num) (by norm_num)]⟩
private theorem exists_587 (he : Even 587) :
    ∃ x : ℕ, arithDeriv x = 587 :=
  absurd he (by decide)
private theorem exists_588 (he : Even 588) :
    ∃ x : ℕ, arithDeriv x = 588 :=
  ⟨6347, by rw [show (6347:ℕ) = 11*577 by norm_num, ad_semiprime (p := 11) (q := 577) (by norm_num) (by norm_num) (by norm_num)]⟩
private theorem exists_589 (he : Even 589) :
    ∃ x : ℕ, arithDeriv x = 589 :=
  absurd he (by decide)
private theorem exists_590 (he : Even 590) :
    ∃ x : ℕ, arithDeriv x = 590 :=
  ⟨1761, by rw [show (1761:ℕ) = 3*587 by norm_num, ad_semiprime (p := 3) (q := 587) (by norm_num) (by norm_num) (by norm_num)]⟩
private theorem exists_591 (he : Even 591) :
    ∃ x : ℕ, arithDeriv x = 591 :=
  absurd he (by decide)
private theorem exists_592 (he : Even 592) :
    ∃ x : ℕ, arithDeriv x = 592 :=
  ⟨2935, by rw [show (2935:ℕ) = 5*587 by norm_num, ad_semiprime (p := 5) (q := 587) (by norm_num) (by norm_num) (by norm_num)]⟩
private theorem exists_593 (he : Even 593) :
    ∃ x : ℕ, arithDeriv x = 593 :=
  absurd he (by decide)
private theorem exists_594 (he : Even 594) :
    ∃ x : ℕ, arithDeriv x = 594 :=
  ⟨4109, by rw [show (4109:ℕ) = 7*587 by norm_num, ad_semiprime (p := 7) (q := 587) (by norm_num) (by norm_num) (by norm_num)]⟩
private theorem exists_595 (he : Even 595) :
    ∃ x : ℕ, arithDeriv x = 595 :=
  absurd he (by decide)
private theorem exists_596 (he : Even 596) :
    ∃ x : ℕ, arithDeriv x = 596 :=
  ⟨1779, by rw [show (1779:ℕ) = 3*593 by norm_num, ad_semiprime (p := 3) (q := 593) (by norm_num) (by norm_num) (by norm_num)]⟩
private theorem exists_597 (he : Even 597) :
    ∃ x : ℕ, arithDeriv x = 597 :=
  absurd he (by decide)
private theorem exists_598 (he : Even 598) :
    ∃ x : ℕ, arithDeriv x = 598 :=
  ⟨2965, by rw [show (2965:ℕ) = 5*593 by norm_num, ad_semiprime (p := 5) (q := 593) (by norm_num) (by norm_num) (by norm_num)]⟩
private theorem exists_599 (he : Even 599) :
    ∃ x : ℕ, arithDeriv x = 599 :=
  absurd he (by decide)
private theorem exists_600 (he : Even 600) :
    ∃ x : ℕ, arithDeriv x = 600 :=
  ⟨4151, by rw [show (4151:ℕ) = 7*593 by norm_num, ad_semiprime (p := 7) (q := 593) (by norm_num) (by norm_num) (by norm_num)]⟩
private theorem exists_601 (he : Even 601) :
    ∃ x : ℕ, arithDeriv x = 601 :=
  absurd he (by decide)
private theorem exists_602 (he : Even 602) :
    ∃ x : ℕ, arithDeriv x = 602 :=
  ⟨1797, by rw [show (1797:ℕ) = 3*599 by norm_num, ad_semiprime (p := 3) (q := 599) (by norm_num) (by norm_num) (by norm_num)]⟩
private theorem exists_603 (he : Even 603) :
    ∃ x : ℕ, arithDeriv x = 603 :=
  absurd he (by decide)
private theorem exists_604 (he : Even 604) :
    ∃ x : ℕ, arithDeriv x = 604 :=
  ⟨1803, by rw [show (1803:ℕ) = 3*601 by norm_num, ad_semiprime (p := 3) (q := 601) (by norm_num) (by norm_num) (by norm_num)]⟩
private theorem exists_605 (he : Even 605) :
    ∃ x : ℕ, arithDeriv x = 605 :=
  absurd he (by decide)
private theorem exists_606 (he : Even 606) :
    ∃ x : ℕ, arithDeriv x = 606 :=
  ⟨3005, by rw [show (3005:ℕ) = 5*601 by norm_num, ad_semiprime (p := 5) (q := 601) (by norm_num) (by norm_num) (by norm_num)]⟩
private theorem exists_607 (he : Even 607) :
    ∃ x : ℕ, arithDeriv x = 607 :=
  absurd he (by decide)
private theorem exists_608 (he : Even 608) :
    ∃ x : ℕ, arithDeriv x = 608 :=
  ⟨4207, by rw [show (4207:ℕ) = 7*601 by norm_num, ad_semiprime (p := 7) (q := 601) (by norm_num) (by norm_num) (by norm_num)]⟩
private theorem exists_609 (he : Even 609) :
    ∃ x : ℕ, arithDeriv x = 609 :=
  absurd he (by decide)
private theorem exists_610 (he : Even 610) :
    ∃ x : ℕ, arithDeriv x = 610 :=
  ⟨1821, by rw [show (1821:ℕ) = 3*607 by norm_num, ad_semiprime (p := 3) (q := 607) (by norm_num) (by norm_num) (by norm_num)]⟩
private theorem exists_611 (he : Even 611) :
    ∃ x : ℕ, arithDeriv x = 611 :=
  absurd he (by decide)
private theorem exists_612 (he : Even 612) :
    ∃ x : ℕ, arithDeriv x = 612 :=
  ⟨3035, by rw [show (3035:ℕ) = 5*607 by norm_num, ad_semiprime (p := 5) (q := 607) (by norm_num) (by norm_num) (by norm_num)]⟩

private theorem block_463_487 (k : ℕ) (hlo : 463 ≤ k) (hhi : k ≤ 487) (h0 : Even k) :
    ∃ x : ℕ, arithDeriv x = k := by
  interval_cases k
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
  · exact exists_484 h0
  · exact exists_485 h0
  · exact exists_486 h0
  · exact exists_487 h0
private theorem block_488_512 (k : ℕ) (hlo : 488 ≤ k) (hhi : k ≤ 512) (h0 : Even k) :
    ∃ x : ℕ, arithDeriv x = k := by
  interval_cases k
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
  · exact exists_509 h0
  · exact exists_510 h0
  · exact exists_511 h0
  · exact exists_512 h0
private theorem block_513_537 (k : ℕ) (hlo : 513 ≤ k) (hhi : k ≤ 537) (h0 : Even k) :
    ∃ x : ℕ, arithDeriv x = k := by
  interval_cases k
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
  · exact exists_534 h0
  · exact exists_535 h0
  · exact exists_536 h0
  · exact exists_537 h0
private theorem block_538_562 (k : ℕ) (hlo : 538 ≤ k) (hhi : k ≤ 562) (h0 : Even k) :
    ∃ x : ℕ, arithDeriv x = k := by
  interval_cases k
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
  · exact exists_559 h0
  · exact exists_560 h0
  · exact exists_561 h0
  · exact exists_562 h0
private theorem block_563_587 (k : ℕ) (hlo : 563 ≤ k) (hhi : k ≤ 587) (h0 : Even k) :
    ∃ x : ℕ, arithDeriv x = k := by
  interval_cases k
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
  · exact exists_584 h0
  · exact exists_585 h0
  · exact exists_586 h0
  · exact exists_587 h0
private theorem block_588_612 (k : ℕ) (hlo : 588 ≤ k) (hhi : k ≤ 612) (h0 : Even k) :
    ∃ x : ℕ, arithDeriv x = k := by
  interval_cases k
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
  · exact exists_609 h0
  · exact exists_610 h0
  · exact exists_611 h0
  · exact exists_612 h0

private theorem of_range (k : ℕ) (hlo : 463 ≤ k) (hN : k ≤ 612) (h0 : Even k) :
    ∃ x : ℕ, arithDeriv x = k := by
  rcases Nat.lt_or_ge k 488 with h488 | h488
  · exact block_463_487 k hlo (Nat.lt_succ_iff.mp h488) h0
  rcases Nat.lt_or_ge k 513 with h513 | h513
  · exact block_488_512 k h488 (Nat.lt_succ_iff.mp h513) h0
  rcases Nat.lt_or_ge k 538 with h538 | h538
  · exact block_513_537 k h513 (Nat.lt_succ_iff.mp h538) h0
  rcases Nat.lt_or_ge k 563 with h563 | h563
  · exact block_538_562 k h538 (Nat.lt_succ_iff.mp h563) h0
  rcases Nat.lt_or_ge k 588 with h588 | h588
  · exact block_563_587 k h563 (Nat.lt_succ_iff.mp h588) h0
  exact block_588_612 k h588 hN h0

def H1 : Prop := ∀ k : ℕ, 462 < k → k ≤ 612 → Even k → ∃ x : ℕ, arithDeriv x = k

def H2 : Prop := ∀ k : ℕ, 612 < k → Even k → ∃ x : ℕ, arithDeriv x = k

theorem H1_holds : H1 := by
  intro k hlo hhi h0
  have hl : 463 ≤ k := by omega
  exact of_range k hl hhi h0

theorem main : H1 → H2 → OMA.R_oeis_a098700_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 k hlo a0
  by_cases hle : k ≤ 612
  · exact h1 k hlo hle a0
  · exact h2 k (by omega) a0

end OMA.R_oeis_a098700_R1_H2_R1_H2_R1_H2_R1_H2_R1

import OMAReductions.R_oeis_a391563_R2_H1_R1_H2_R1_H2_R1
import Mathlib

/-! Threshold split for H2 of oeis-a391563.R2.H1.R1.H2.R1.H2.R1 at n = 620 (cases in [471, 620]). -/

namespace OMA.R_oeis_a391563_R2_H1_R1_H2_R1_H2_R1_H2_R1

private theorem exists_471 (hc1 : Even 471) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 471 :=
  by exact absurd hc1 (by decide)
private theorem exists_472 (hc1 : Even 472) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 472 :=
  by exact ⟨467, 5, by norm_num, by norm_num, by decide⟩
private theorem exists_473 (hc1 : Even 473) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 473 :=
  by exact absurd hc1 (by decide)
private theorem exists_474 (hc1 : Even 474) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 474 :=
  by exact ⟨467, 7, by norm_num, by norm_num, by decide⟩
private theorem exists_475 (hc1 : Even 475) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 475 :=
  by exact absurd hc1 (by decide)
private theorem exists_476 (hc1 : Even 476) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 476 :=
  by exact ⟨463, 31, by norm_num, by norm_num, by decide⟩
private theorem exists_477 (hc1 : Even 477) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 477 :=
  by exact absurd hc1 (by decide)
private theorem exists_478 (hc1 : Even 478) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 478 :=
  by exact ⟨467, 11, by norm_num, by norm_num, by decide⟩
private theorem exists_479 (hc1 : Even 479) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 479 :=
  by exact absurd hc1 (by decide)
private theorem exists_480 (hc1 : Even 480) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 480 :=
  by exact ⟨449, 13, by norm_num, by norm_num, by decide⟩
private theorem exists_481 (hc1 : Even 481) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 481 :=
  by exact absurd hc1 (by decide)
private theorem exists_482 (hc1 : Even 482) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 482 :=
  by exact ⟨479, 3, by norm_num, by norm_num, by decide⟩
private theorem exists_483 (hc1 : Even 483) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 483 :=
  by exact absurd hc1 (by decide)
private theorem exists_484 (hc1 : Even 484) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 484 :=
  by exact ⟨479, 5, by norm_num, by norm_num, by decide⟩
private theorem exists_485 (hc1 : Even 485) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 485 :=
  by exact absurd hc1 (by decide)
private theorem exists_486 (hc1 : Even 486) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 486 :=
  by exact ⟨479, 7, by norm_num, by norm_num, by decide⟩
private theorem exists_487 (hc1 : Even 487) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 487 :=
  by exact absurd hc1 (by decide)
private theorem exists_488 (hc1 : Even 488) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 488 :=
  by exact ⟨457, 13, by norm_num, by norm_num, by decide⟩
private theorem exists_489 (hc1 : Even 489) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 489 :=
  by exact absurd hc1 (by decide)
private theorem exists_490 (hc1 : Even 490) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 490 :=
  by exact ⟨487, 3, by norm_num, by norm_num, by decide⟩
private theorem exists_491 (hc1 : Even 491) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 491 :=
  by exact absurd hc1 (by decide)
private theorem exists_492 (hc1 : Even 492) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 492 :=
  by exact ⟨487, 5, by norm_num, by norm_num, by decide⟩
private theorem exists_493 (hc1 : Even 493) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 493 :=
  by exact absurd hc1 (by decide)
private theorem exists_494 (hc1 : Even 494) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 494 :=
  by exact ⟨491, 3, by norm_num, by norm_num, by decide⟩
private theorem exists_495 (hc1 : Even 495) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 495 :=
  by exact absurd hc1 (by decide)
private theorem exists_496 (hc1 : Even 496) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 496 :=
  by exact ⟨491, 5, by norm_num, by norm_num, by decide⟩
private theorem exists_497 (hc1 : Even 497) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 497 :=
  by exact absurd hc1 (by decide)
private theorem exists_498 (hc1 : Even 498) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 498 :=
  by exact ⟨491, 7, by norm_num, by norm_num, by decide⟩
private theorem exists_499 (hc1 : Even 499) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 499 :=
  by exact absurd hc1 (by decide)
private theorem exists_500 (hc1 : Even 500) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 500 :=
  by exact ⟨409, 19, by norm_num, by norm_num, by decide⟩
private theorem exists_501 (hc1 : Even 501) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 501 :=
  by exact absurd hc1 (by decide)
private theorem exists_502 (hc1 : Even 502) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 502 :=
  by exact ⟨499, 3, by norm_num, by norm_num, by decide⟩
private theorem exists_503 (hc1 : Even 503) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 503 :=
  by exact absurd hc1 (by decide)
private theorem exists_504 (hc1 : Even 504) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 504 :=
  by exact ⟨499, 5, by norm_num, by norm_num, by decide⟩
private theorem exists_505 (hc1 : Even 505) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 505 :=
  by exact absurd hc1 (by decide)
private theorem exists_506 (hc1 : Even 506) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 506 :=
  by exact ⟨503, 3, by norm_num, by norm_num, by decide⟩
private theorem exists_507 (hc1 : Even 507) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 507 :=
  by exact absurd hc1 (by decide)
private theorem exists_508 (hc1 : Even 508) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 508 :=
  by exact ⟨503, 5, by norm_num, by norm_num, by decide⟩
private theorem exists_509 (hc1 : Even 509) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 509 :=
  by exact absurd hc1 (by decide)
private theorem exists_510 (hc1 : Even 510) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 510 :=
  by exact ⟨503, 7, by norm_num, by norm_num, by decide⟩
private theorem exists_511 (hc1 : Even 511) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 511 :=
  by exact absurd hc1 (by decide)
private theorem exists_512 (hc1 : Even 512) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 512 :=
  by exact ⟨509, 3, by norm_num, by norm_num, by decide⟩
private theorem exists_513 (hc1 : Even 513) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 513 :=
  by exact absurd hc1 (by decide)
private theorem exists_514 (hc1 : Even 514) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 514 :=
  by exact ⟨509, 5, by norm_num, by norm_num, by decide⟩
private theorem exists_515 (hc1 : Even 515) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 515 :=
  by exact absurd hc1 (by decide)
private theorem exists_516 (hc1 : Even 516) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 516 :=
  by exact ⟨509, 7, by norm_num, by norm_num, by decide⟩
private theorem exists_517 (hc1 : Even 517) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 517 :=
  by exact absurd hc1 (by decide)
private theorem exists_518 (hc1 : Even 518) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 518 :=
  by exact ⟨487, 13, by norm_num, by norm_num, by decide⟩
private theorem exists_519 (hc1 : Even 519) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 519 :=
  by exact absurd hc1 (by decide)
private theorem exists_520 (hc1 : Even 520) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 520 :=
  by exact ⟨509, 11, by norm_num, by norm_num, by decide⟩
private theorem exists_521 (hc1 : Even 521) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 521 :=
  by exact absurd hc1 (by decide)
private theorem exists_522 (hc1 : Even 522) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 522 :=
  by exact ⟨491, 13, by norm_num, by norm_num, by decide⟩
private theorem exists_523 (hc1 : Even 523) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 523 :=
  by exact absurd hc1 (by decide)
private theorem exists_524 (hc1 : Even 524) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 524 :=
  by exact ⟨521, 3, by norm_num, by norm_num, by decide⟩
private theorem exists_525 (hc1 : Even 525) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 525 :=
  by exact absurd hc1 (by decide)
private theorem exists_526 (hc1 : Even 526) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 526 :=
  by exact ⟨523, 3, by norm_num, by norm_num, by decide⟩
private theorem exists_527 (hc1 : Even 527) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 527 :=
  by exact absurd hc1 (by decide)
private theorem exists_528 (hc1 : Even 528) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 528 :=
  by exact ⟨523, 5, by norm_num, by norm_num, by decide⟩
private theorem exists_529 (hc1 : Even 529) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 529 :=
  by exact absurd hc1 (by decide)
private theorem exists_530 (hc1 : Even 530) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 530 :=
  by exact ⟨523, 7, by norm_num, by norm_num, by decide⟩
private theorem exists_531 (hc1 : Even 531) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 531 :=
  by exact absurd hc1 (by decide)
private theorem exists_532 (hc1 : Even 532) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 532 :=
  by exact ⟨521, 11, by norm_num, by norm_num, by decide⟩
private theorem exists_533 (hc1 : Even 533) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 533 :=
  by exact absurd hc1 (by decide)
private theorem exists_534 (hc1 : Even 534) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 534 :=
  by exact ⟨523, 11, by norm_num, by norm_num, by decide⟩
private theorem exists_535 (hc1 : Even 535) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 535 :=
  by exact absurd hc1 (by decide)
private theorem exists_536 (hc1 : Even 536) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 536 :=
  by exact ⟨523, 31, by norm_num, by norm_num, by decide⟩
private theorem exists_537 (hc1 : Even 537) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 537 :=
  by exact absurd hc1 (by decide)
private theorem exists_538 (hc1 : Even 538) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 538 :=
  by exact ⟨467, 17, by norm_num, by norm_num, by decide⟩
private theorem exists_539 (hc1 : Even 539) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 539 :=
  by exact absurd hc1 (by decide)
private theorem exists_540 (hc1 : Even 540) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 540 :=
  by exact ⟨509, 13, by norm_num, by norm_num, by decide⟩
private theorem exists_541 (hc1 : Even 541) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 541 :=
  by exact absurd hc1 (by decide)
private theorem exists_542 (hc1 : Even 542) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 542 :=
  by exact ⟨463, 97, by norm_num, by norm_num, by decide⟩
private theorem exists_543 (hc1 : Even 543) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 543 :=
  by exact absurd hc1 (by decide)
private theorem exists_544 (hc1 : Even 544) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 544 :=
  by exact ⟨541, 3, by norm_num, by norm_num, by decide⟩
private theorem exists_545 (hc1 : Even 545) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 545 :=
  by exact absurd hc1 (by decide)
private theorem exists_546 (hc1 : Even 546) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 546 :=
  by exact ⟨541, 5, by norm_num, by norm_num, by decide⟩
private theorem exists_547 (hc1 : Even 547) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 547 :=
  by exact absurd hc1 (by decide)
private theorem exists_548 (hc1 : Even 548) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 548 :=
  by exact ⟨541, 7, by norm_num, by norm_num, by decide⟩
private theorem exists_549 (hc1 : Even 549) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 549 :=
  by exact absurd hc1 (by decide)
private theorem exists_550 (hc1 : Even 550) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 550 :=
  by exact ⟨547, 3, by norm_num, by norm_num, by decide⟩
private theorem exists_551 (hc1 : Even 551) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 551 :=
  by exact absurd hc1 (by decide)
private theorem exists_552 (hc1 : Even 552) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 552 :=
  by exact ⟨547, 5, by norm_num, by norm_num, by decide⟩
private theorem exists_553 (hc1 : Even 553) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 553 :=
  by exact absurd hc1 (by decide)
private theorem exists_554 (hc1 : Even 554) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 554 :=
  by exact ⟨547, 7, by norm_num, by norm_num, by decide⟩
private theorem exists_555 (hc1 : Even 555) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 555 :=
  by exact absurd hc1 (by decide)
private theorem exists_556 (hc1 : Even 556) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 556 :=
  by exact ⟨521, 53, by norm_num, by norm_num, by decide⟩
private theorem exists_557 (hc1 : Even 557) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 557 :=
  by exact absurd hc1 (by decide)
private theorem exists_558 (hc1 : Even 558) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 558 :=
  by exact ⟨547, 11, by norm_num, by norm_num, by decide⟩
private theorem exists_559 (hc1 : Even 559) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 559 :=
  by exact absurd hc1 (by decide)
private theorem exists_560 (hc1 : Even 560) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 560 :=
  by exact ⟨557, 3, by norm_num, by norm_num, by decide⟩
private theorem exists_561 (hc1 : Even 561) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 561 :=
  by exact absurd hc1 (by decide)
private theorem exists_562 (hc1 : Even 562) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 562 :=
  by exact ⟨557, 5, by norm_num, by norm_num, by decide⟩
private theorem exists_563 (hc1 : Even 563) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 563 :=
  by exact absurd hc1 (by decide)
private theorem exists_564 (hc1 : Even 564) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 564 :=
  by exact ⟨557, 7, by norm_num, by norm_num, by decide⟩
private theorem exists_565 (hc1 : Even 565) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 565 :=
  by exact absurd hc1 (by decide)
private theorem exists_566 (hc1 : Even 566) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 566 :=
  by exact ⟨563, 3, by norm_num, by norm_num, by decide⟩
private theorem exists_567 (hc1 : Even 567) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 567 :=
  by exact absurd hc1 (by decide)
private theorem exists_568 (hc1 : Even 568) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 568 :=
  by exact ⟨563, 5, by norm_num, by norm_num, by decide⟩
private theorem exists_569 (hc1 : Even 569) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 569 :=
  by exact absurd hc1 (by decide)
private theorem exists_570 (hc1 : Even 570) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 570 :=
  by exact ⟨563, 7, by norm_num, by norm_num, by decide⟩
private theorem exists_571 (hc1 : Even 571) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 571 :=
  by exact absurd hc1 (by decide)
private theorem exists_572 (hc1 : Even 572) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 572 :=
  by exact ⟨569, 3, by norm_num, by norm_num, by decide⟩
private theorem exists_573 (hc1 : Even 573) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 573 :=
  by exact absurd hc1 (by decide)
private theorem exists_574 (hc1 : Even 574) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 574 :=
  by exact ⟨571, 3, by norm_num, by norm_num, by decide⟩
private theorem exists_575 (hc1 : Even 575) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 575 :=
  by exact absurd hc1 (by decide)
private theorem exists_576 (hc1 : Even 576) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 576 :=
  by exact ⟨571, 5, by norm_num, by norm_num, by decide⟩
private theorem exists_577 (hc1 : Even 577) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 577 :=
  by exact absurd hc1 (by decide)
private theorem exists_578 (hc1 : Even 578) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 578 :=
  by exact ⟨571, 7, by norm_num, by norm_num, by decide⟩
private theorem exists_579 (hc1 : Even 579) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 579 :=
  by exact absurd hc1 (by decide)
private theorem exists_580 (hc1 : Even 580) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 580 :=
  by exact ⟨577, 3, by norm_num, by norm_num, by decide⟩
private theorem exists_581 (hc1 : Even 581) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 581 :=
  by exact absurd hc1 (by decide)
private theorem exists_582 (hc1 : Even 582) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 582 :=
  by exact ⟨577, 5, by norm_num, by norm_num, by decide⟩
private theorem exists_583 (hc1 : Even 583) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 583 :=
  by exact absurd hc1 (by decide)
private theorem exists_584 (hc1 : Even 584) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 584 :=
  by exact ⟨577, 7, by norm_num, by norm_num, by decide⟩
private theorem exists_585 (hc1 : Even 585) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 585 :=
  by exact absurd hc1 (by decide)
private theorem exists_586 (hc1 : Even 586) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 586 :=
  by exact ⟨491, 59, by norm_num, by norm_num, by decide⟩
private theorem exists_587 (hc1 : Even 587) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 587 :=
  by exact absurd hc1 (by decide)
private theorem exists_588 (hc1 : Even 588) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 588 :=
  by exact ⟨577, 11, by norm_num, by norm_num, by decide⟩
private theorem exists_589 (hc1 : Even 589) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 589 :=
  by exact absurd hc1 (by decide)
private theorem exists_590 (hc1 : Even 590) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 590 :=
  by exact ⟨587, 3, by norm_num, by norm_num, by decide⟩
private theorem exists_591 (hc1 : Even 591) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 591 :=
  by exact absurd hc1 (by decide)
private theorem exists_592 (hc1 : Even 592) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 592 :=
  by exact ⟨587, 5, by norm_num, by norm_num, by decide⟩
private theorem exists_593 (hc1 : Even 593) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 593 :=
  by exact absurd hc1 (by decide)
private theorem exists_594 (hc1 : Even 594) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 594 :=
  by exact ⟨587, 7, by norm_num, by norm_num, by decide⟩
private theorem exists_595 (hc1 : Even 595) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 595 :=
  by exact absurd hc1 (by decide)
private theorem exists_596 (hc1 : Even 596) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 596 :=
  by exact ⟨593, 3, by norm_num, by norm_num, by decide⟩
private theorem exists_597 (hc1 : Even 597) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 597 :=
  by exact absurd hc1 (by decide)
private theorem exists_598 (hc1 : Even 598) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 598 :=
  by exact ⟨593, 5, by norm_num, by norm_num, by decide⟩
private theorem exists_599 (hc1 : Even 599) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 599 :=
  by exact absurd hc1 (by decide)
private theorem exists_600 (hc1 : Even 600) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 600 :=
  by exact ⟨593, 7, by norm_num, by norm_num, by decide⟩
private theorem exists_601 (hc1 : Even 601) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 601 :=
  by exact absurd hc1 (by decide)
private theorem exists_602 (hc1 : Even 602) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 602 :=
  by exact ⟨599, 3, by norm_num, by norm_num, by decide⟩
private theorem exists_603 (hc1 : Even 603) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 603 :=
  by exact absurd hc1 (by decide)
private theorem exists_604 (hc1 : Even 604) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 604 :=
  by exact ⟨601, 3, by norm_num, by norm_num, by decide⟩
private theorem exists_605 (hc1 : Even 605) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 605 :=
  by exact absurd hc1 (by decide)
private theorem exists_606 (hc1 : Even 606) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 606 :=
  by exact ⟨601, 5, by norm_num, by norm_num, by decide⟩
private theorem exists_607 (hc1 : Even 607) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 607 :=
  by exact absurd hc1 (by decide)
private theorem exists_608 (hc1 : Even 608) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 608 :=
  by exact ⟨601, 7, by norm_num, by norm_num, by decide⟩
private theorem exists_609 (hc1 : Even 609) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 609 :=
  by exact absurd hc1 (by decide)
private theorem exists_610 (hc1 : Even 610) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 610 :=
  by exact ⟨607, 3, by norm_num, by norm_num, by decide⟩
private theorem exists_611 (hc1 : Even 611) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 611 :=
  by exact absurd hc1 (by decide)
private theorem exists_612 (hc1 : Even 612) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 612 :=
  by exact ⟨607, 5, by norm_num, by norm_num, by decide⟩
private theorem exists_613 (hc1 : Even 613) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 613 :=
  by exact absurd hc1 (by decide)
private theorem exists_614 (hc1 : Even 614) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 614 :=
  by exact ⟨607, 7, by norm_num, by norm_num, by decide⟩
private theorem exists_615 (hc1 : Even 615) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 615 :=
  by exact absurd hc1 (by decide)
private theorem exists_616 (hc1 : Even 616) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 616 :=
  by exact ⟨613, 3, by norm_num, by norm_num, by decide⟩
private theorem exists_617 (hc1 : Even 617) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 617 :=
  by exact absurd hc1 (by decide)
private theorem exists_618 (hc1 : Even 618) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 618 :=
  by exact ⟨613, 5, by norm_num, by norm_num, by decide⟩
private theorem exists_619 (hc1 : Even 619) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 619 :=
  by exact absurd hc1 (by decide)
private theorem exists_620 (hc1 : Even 620) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 620 :=
  by exact ⟨617, 3, by norm_num, by norm_num, by decide⟩

private theorem block_471_495 (n : ℕ) (hlo : 471 ≤ n) (hhi : n ≤ 495) (h0 : Even n) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = n := by
  interval_cases n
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
  · exact exists_493 h0
  · exact exists_494 h0
  · exact exists_495 h0
private theorem block_496_520 (n : ℕ) (hlo : 496 ≤ n) (hhi : n ≤ 520) (h0 : Even n) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = n := by
  interval_cases n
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
  · exact exists_518 h0
  · exact exists_519 h0
  · exact exists_520 h0
private theorem block_521_545 (n : ℕ) (hlo : 521 ≤ n) (hhi : n ≤ 545) (h0 : Even n) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = n := by
  interval_cases n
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
  · exact exists_543 h0
  · exact exists_544 h0
  · exact exists_545 h0
private theorem block_546_570 (n : ℕ) (hlo : 546 ≤ n) (hhi : n ≤ 570) (h0 : Even n) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = n := by
  interval_cases n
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
  · exact exists_568 h0
  · exact exists_569 h0
  · exact exists_570 h0
private theorem block_571_595 (n : ℕ) (hlo : 571 ≤ n) (hhi : n ≤ 595) (h0 : Even n) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = n := by
  interval_cases n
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
  · exact exists_593 h0
  · exact exists_594 h0
  · exact exists_595 h0
private theorem block_596_620 (n : ℕ) (hlo : 596 ≤ n) (hhi : n ≤ 620) (h0 : Even n) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = n := by
  interval_cases n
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
  · exact exists_618 h0
  · exact exists_619 h0
  · exact exists_620 h0

private theorem of_range (n : ℕ) (hlo : 471 ≤ n) (hN : n ≤ 620) (h0 : Even n) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = n := by
  rcases Nat.lt_or_ge n 496 with h496 | h496
  · exact block_471_495 n hlo (Nat.lt_succ_iff.mp h496) h0
  rcases Nat.lt_or_ge n 521 with h521 | h521
  · exact block_496_520 n h496 (Nat.lt_succ_iff.mp h521) h0
  rcases Nat.lt_or_ge n 546 with h546 | h546
  · exact block_521_545 n h521 (Nat.lt_succ_iff.mp h546) h0
  rcases Nat.lt_or_ge n 571 with h571 | h571
  · exact block_546_570 n h546 (Nat.lt_succ_iff.mp h571) h0
  rcases Nat.lt_or_ge n 596 with h596 | h596
  · exact block_571_595 n h571 (Nat.lt_succ_iff.mp h596) h0
  exact block_596_620 n h596 hN h0

def H1 : Prop := ∀ n : ℕ, 470 < n → n ≤ 620 → Even n → ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = n

def H2 : Prop := ∀ n : ℕ, 620 < n → Even n → ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = n

theorem H1_holds : H1 := by
  intro n hlo hhi h0
  have hl : 471 ≤ n := by omega
  exact of_range n hl hhi h0

theorem main : H1 → H2 → OMA.R_oeis_a391563_R2_H1_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 n hlo a0
  by_cases hle : n ≤ 620
  · exact h1 n hlo hle a0
  · exact h2 n (by omega) a0

end OMA.R_oeis_a391563_R2_H1_R1_H2_R1_H2_R1_H2_R1

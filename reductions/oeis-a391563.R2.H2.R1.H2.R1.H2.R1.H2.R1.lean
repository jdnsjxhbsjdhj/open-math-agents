import OMAReductions.R_oeis_a391563_R2_H2_R1_H2_R1_H2_R1
import Mathlib

/-! Threshold split for H2 of oeis-a391563.R2.H2.R1.H2.R1.H2.R1 at n = 620 (cases in [471, 620]). -/

namespace OMA.R_oeis_a391563_R2_H2_R1_H2_R1_H2_R1_H2_R1

private theorem exists_471 (hc1 : Odd 471) (hc2 : ¬ (471 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 471 :=
  by exact ⟨439, 23, by norm_num, by norm_num, by decide⟩
private theorem exists_472 (hc1 : Odd 472) (hc2 : ¬ (472 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 472 :=
  by exact absurd hc1 (by decide)
private theorem exists_473 (hc1 : Odd 473) (hc2 : ¬ (473 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 473 :=
  by exact ⟨439, 43, by norm_num, by norm_num, by decide⟩
private theorem exists_474 (hc1 : Odd 474) (hc2 : ¬ (474 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 474 :=
  by exact absurd hc1 (by decide)
private theorem exists_475 (hc1 : Odd 475) (hc2 : ¬ (475 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 475 :=
  by exact ⟨443, 23, by norm_num, by norm_num, by decide⟩
private theorem exists_476 (hc1 : Odd 476) (hc2 : ¬ (476 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 476 :=
  by exact absurd hc1 (by decide)
private theorem exists_477 (hc1 : Odd 477) (hc2 : ¬ (477 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 477 :=
  by exact ⟨463, 41, by norm_num, by norm_num, by decide⟩
private theorem exists_478 (hc1 : Odd 478) (hc2 : ¬ (478 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 478 :=
  by exact absurd hc1 (by decide)
private theorem exists_479 (hc1 : Odd 479) (hc2 : ¬ (479 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 479 :=
  by exact ⟨463, 61, by norm_num, by norm_num, by decide⟩
private theorem exists_480 (hc1 : Odd 480) (hc2 : ¬ (480 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 480 :=
  by exact absurd hc1 (by decide)
private theorem exists_481 (hc1 : Odd 481) (hc2 : ¬ (481 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 481 :=
  by exact absurd (by norm_num) hc2
private theorem exists_482 (hc1 : Odd 482) (hc2 : ¬ (482 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 482 :=
  by exact absurd hc1 (by decide)
private theorem exists_483 (hc1 : Odd 483) (hc2 : ¬ (483 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 483 :=
  by exact ⟨449, 43, by norm_num, by norm_num, by decide⟩
private theorem exists_484 (hc1 : Odd 484) (hc2 : ¬ (484 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 484 :=
  by exact absurd hc1 (by decide)
private theorem exists_485 (hc1 : Odd 485) (hc2 : ¬ (485 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 485 :=
  by exact ⟨409, 67, by norm_num, by norm_num, by decide⟩
private theorem exists_486 (hc1 : Odd 486) (hc2 : ¬ (486 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 486 :=
  by exact absurd hc1 (by decide)
private theorem exists_487 (hc1 : Odd 487) (hc2 : ¬ (487 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 487 :=
  by exact ⟨449, 83, by norm_num, by norm_num, by decide⟩
private theorem exists_488 (hc1 : Odd 488) (hc2 : ¬ (488 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 488 :=
  by exact absurd hc1 (by decide)
private theorem exists_489 (hc1 : Odd 489) (hc2 : ¬ (489 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 489 :=
  by exact absurd (by norm_num) hc2
private theorem exists_490 (hc1 : Odd 490) (hc2 : ¬ (490 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 490 :=
  by exact absurd hc1 (by decide)
private theorem exists_491 (hc1 : Odd 491) (hc2 : ¬ (491 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 491 :=
  by exact ⟨457, 43, by norm_num, by norm_num, by decide⟩
private theorem exists_492 (hc1 : Odd 492) (hc2 : ¬ (492 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 492 :=
  by exact absurd hc1 (by decide)
private theorem exists_493 (hc1 : Odd 493) (hc2 : ¬ (493 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 493 :=
  by exact absurd (by norm_num) hc2
private theorem exists_494 (hc1 : Odd 494) (hc2 : ¬ (494 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 494 :=
  by exact absurd hc1 (by decide)
private theorem exists_495 (hc1 : Odd 495) (hc2 : ¬ (495 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 495 :=
  by exact ⟨463, 23, by norm_num, by norm_num, by decide⟩
private theorem exists_496 (hc1 : Odd 496) (hc2 : ¬ (496 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 496 :=
  by exact absurd hc1 (by decide)
private theorem exists_497 (hc1 : Odd 497) (hc2 : ¬ (497 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 497 :=
  by exact ⟨463, 43, by norm_num, by norm_num, by decide⟩
private theorem exists_498 (hc1 : Odd 498) (hc2 : ¬ (498 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 498 :=
  by exact absurd hc1 (by decide)
private theorem exists_499 (hc1 : Odd 499) (hc2 : ¬ (499 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 499 :=
  by exact ⟨467, 23, by norm_num, by norm_num, by decide⟩
private theorem exists_500 (hc1 : Odd 500) (hc2 : ¬ (500 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 500 :=
  by exact absurd hc1 (by decide)
private theorem exists_501 (hc1 : Odd 501) (hc2 : ¬ (501 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 501 :=
  by exact absurd (by norm_num) hc2
private theorem exists_502 (hc1 : Odd 502) (hc2 : ¬ (502 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 502 :=
  by exact absurd hc1 (by decide)
private theorem exists_503 (hc1 : Odd 503) (hc2 : ¬ (503 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 503 :=
  by exact ⟨487, 61, by norm_num, by norm_num, by decide⟩
private theorem exists_504 (hc1 : Odd 504) (hc2 : ¬ (504 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 504 :=
  by exact absurd hc1 (by decide)
private theorem exists_505 (hc1 : Odd 505) (hc2 : ¬ (505 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 505 :=
  by exact absurd (by norm_num) hc2
private theorem exists_506 (hc1 : Odd 506) (hc2 : ¬ (506 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 506 :=
  by exact absurd hc1 (by decide)
private theorem exists_507 (hc1 : Odd 507) (hc2 : ¬ (507 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 507 :=
  by exact ⟨433, 47, by norm_num, by norm_num, by decide⟩
private theorem exists_508 (hc1 : Odd 508) (hc2 : ¬ (508 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 508 :=
  by exact absurd hc1 (by decide)
private theorem exists_509 (hc1 : Odd 509) (hc2 : ¬ (509 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 509 :=
  by exact ⟨433, 67, by norm_num, by norm_num, by decide⟩
private theorem exists_510 (hc1 : Odd 510) (hc2 : ¬ (510 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 510 :=
  by exact absurd hc1 (by decide)
private theorem exists_511 (hc1 : Odd 511) (hc2 : ¬ (511 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 511 :=
  by exact absurd (by norm_num) hc2
private theorem exists_512 (hc1 : Odd 512) (hc2 : ¬ (512 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 512 :=
  by exact absurd hc1 (by decide)
private theorem exists_513 (hc1 : Odd 513) (hc2 : ¬ (513 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 513 :=
  by exact ⟨421, 29, by norm_num, by norm_num, by decide⟩
private theorem exists_514 (hc1 : Odd 514) (hc2 : ¬ (514 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 514 :=
  by exact absurd hc1 (by decide)
private theorem exists_515 (hc1 : Odd 515) (hc2 : ¬ (515 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 515 :=
  by exact ⟨499, 61, by norm_num, by norm_num, by decide⟩
private theorem exists_516 (hc1 : Odd 516) (hc2 : ¬ (516 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 516 :=
  by exact absurd hc1 (by decide)
private theorem exists_517 (hc1 : Odd 517) (hc2 : ¬ (517 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 517 :=
  by exact ⟨503, 41, by norm_num, by norm_num, by decide⟩
private theorem exists_518 (hc1 : Odd 518) (hc2 : ¬ (518 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 518 :=
  by exact absurd hc1 (by decide)
private theorem exists_519 (hc1 : Odd 519) (hc2 : ¬ (519 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 519 :=
  by exact ⟨487, 23, by norm_num, by norm_num, by decide⟩
private theorem exists_520 (hc1 : Odd 520) (hc2 : ¬ (520 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 520 :=
  by exact absurd hc1 (by decide)
private theorem exists_521 (hc1 : Odd 521) (hc2 : ¬ (521 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 521 :=
  by exact ⟨487, 43, by norm_num, by norm_num, by decide⟩
private theorem exists_522 (hc1 : Odd 522) (hc2 : ¬ (522 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 522 :=
  by exact absurd hc1 (by decide)
private theorem exists_523 (hc1 : Odd 523) (hc2 : ¬ (523 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 523 :=
  by exact absurd (by norm_num) hc2
private theorem exists_524 (hc1 : Odd 524) (hc2 : ¬ (524 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 524 :=
  by exact absurd hc1 (by decide)
private theorem exists_525 (hc1 : Odd 525) (hc2 : ¬ (525 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 525 :=
  by exact absurd (by norm_num) hc2
private theorem exists_526 (hc1 : Odd 526) (hc2 : ¬ (526 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 526 :=
  by exact absurd hc1 (by decide)
private theorem exists_527 (hc1 : Odd 527) (hc2 : ¬ (527 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 527 :=
  by exact ⟨193, 433, by norm_num, by norm_num, by decide⟩
private theorem exists_528 (hc1 : Odd 528) (hc2 : ¬ (528 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 528 :=
  by exact absurd hc1 (by decide)
private theorem exists_529 (hc1 : Odd 529) (hc2 : ¬ (529 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 529 :=
  by exact ⟨491, 83, by norm_num, by norm_num, by decide⟩
private theorem exists_530 (hc1 : Odd 530) (hc2 : ¬ (530 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 530 :=
  by exact absurd hc1 (by decide)
private theorem exists_531 (hc1 : Odd 531) (hc2 : ¬ (531 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 531 :=
  by exact ⟨499, 23, by norm_num, by norm_num, by decide⟩
private theorem exists_532 (hc1 : Odd 532) (hc2 : ¬ (532 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 532 :=
  by exact absurd hc1 (by decide)
private theorem exists_533 (hc1 : Odd 533) (hc2 : ¬ (533 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 533 :=
  by exact ⟨499, 43, by norm_num, by norm_num, by decide⟩
private theorem exists_534 (hc1 : Odd 534) (hc2 : ¬ (534 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 534 :=
  by exact absurd hc1 (by decide)
private theorem exists_535 (hc1 : Odd 535) (hc2 : ¬ (535 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 535 :=
  by exact ⟨503, 23, by norm_num, by norm_num, by decide⟩
private theorem exists_536 (hc1 : Odd 536) (hc2 : ¬ (536 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 536 :=
  by exact absurd hc1 (by decide)
private theorem exists_537 (hc1 : Odd 537) (hc2 : ¬ (537 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 537 :=
  by exact ⟨523, 41, by norm_num, by norm_num, by decide⟩
private theorem exists_538 (hc1 : Odd 538) (hc2 : ¬ (538 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 538 :=
  by exact absurd hc1 (by decide)
private theorem exists_539 (hc1 : Odd 539) (hc2 : ¬ (539 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 539 :=
  by exact ⟨523, 61, by norm_num, by norm_num, by decide⟩
private theorem exists_540 (hc1 : Odd 540) (hc2 : ¬ (540 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 540 :=
  by exact absurd hc1 (by decide)
private theorem exists_541 (hc1 : Odd 541) (hc2 : ¬ (541 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 541 :=
  by exact ⟨509, 23, by norm_num, by norm_num, by decide⟩
private theorem exists_542 (hc1 : Odd 542) (hc2 : ¬ (542 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 542 :=
  by exact absurd hc1 (by decide)
private theorem exists_543 (hc1 : Odd 543) (hc2 : ¬ (543 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 543 :=
  by exact absurd (by norm_num) hc2
private theorem exists_544 (hc1 : Odd 544) (hc2 : ¬ (544 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 544 :=
  by exact absurd hc1 (by decide)
private theorem exists_545 (hc1 : Odd 545) (hc2 : ¬ (545 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 545 :=
  by exact ⟨433, 211, by norm_num, by norm_num, by decide⟩
private theorem exists_546 (hc1 : Odd 546) (hc2 : ¬ (546 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 546 :=
  by exact absurd hc1 (by decide)
private theorem exists_547 (hc1 : Odd 547) (hc2 : ¬ (547 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 547 :=
  by exact ⟨509, 83, by norm_num, by norm_num, by decide⟩
private theorem exists_548 (hc1 : Odd 548) (hc2 : ¬ (548 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 548 :=
  by exact absurd hc1 (by decide)
private theorem exists_549 (hc1 : Odd 549) (hc2 : ¬ (549 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 549 :=
  by exact absurd (by norm_num) hc2
private theorem exists_550 (hc1 : Odd 550) (hc2 : ¬ (550 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 550 :=
  by exact absurd hc1 (by decide)
private theorem exists_551 (hc1 : Odd 551) (hc2 : ¬ (551 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 551 :=
  by exact ⟨439, 211, by norm_num, by norm_num, by decide⟩
private theorem exists_552 (hc1 : Odd 552) (hc2 : ¬ (552 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 552 :=
  by exact absurd hc1 (by decide)
private theorem exists_553 (hc1 : Odd 553) (hc2 : ¬ (553 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 553 :=
  by exact ⟨521, 23, by norm_num, by norm_num, by decide⟩
private theorem exists_554 (hc1 : Odd 554) (hc2 : ¬ (554 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 554 :=
  by exact absurd hc1 (by decide)
private theorem exists_555 (hc1 : Odd 555) (hc2 : ¬ (555 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 555 :=
  by exact ⟨523, 23, by norm_num, by norm_num, by decide⟩
private theorem exists_556 (hc1 : Odd 556) (hc2 : ¬ (556 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 556 :=
  by exact absurd hc1 (by decide)
private theorem exists_557 (hc1 : Odd 557) (hc2 : ¬ (557 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 557 :=
  by exact ⟨523, 43, by norm_num, by norm_num, by decide⟩
private theorem exists_558 (hc1 : Odd 558) (hc2 : ¬ (558 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 558 :=
  by exact absurd hc1 (by decide)
private theorem exists_559 (hc1 : Odd 559) (hc2 : ¬ (559 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 559 :=
  by exact absurd (by norm_num) hc2
private theorem exists_560 (hc1 : Odd 560) (hc2 : ¬ (560 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 560 :=
  by exact absurd hc1 (by decide)
private theorem exists_561 (hc1 : Odd 561) (hc2 : ¬ (561 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 561 :=
  by exact ⟨547, 41, by norm_num, by norm_num, by decide⟩
private theorem exists_562 (hc1 : Odd 562) (hc2 : ¬ (562 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 562 :=
  by exact absurd hc1 (by decide)
private theorem exists_563 (hc1 : Odd 563) (hc2 : ¬ (563 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 563 :=
  by exact ⟨547, 61, by norm_num, by norm_num, by decide⟩
private theorem exists_564 (hc1 : Odd 564) (hc2 : ¬ (564 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 564 :=
  by exact absurd hc1 (by decide)
private theorem exists_565 (hc1 : Odd 565) (hc2 : ¬ (565 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 565 :=
  by exact absurd (by norm_num) hc2
private theorem exists_566 (hc1 : Odd 566) (hc2 : ¬ (566 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 566 :=
  by exact absurd hc1 (by decide)
private theorem exists_567 (hc1 : Odd 567) (hc2 : ¬ (567 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 567 :=
  by exact ⟨491, 67, by norm_num, by norm_num, by decide⟩
private theorem exists_568 (hc1 : Odd 568) (hc2 : ¬ (568 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 568 :=
  by exact absurd hc1 (by decide)
private theorem exists_569 (hc1 : Odd 569) (hc2 : ¬ (569 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 569 :=
  by exact ⟨457, 211, by norm_num, by norm_num, by decide⟩
private theorem exists_570 (hc1 : Odd 570) (hc2 : ¬ (570 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 570 :=
  by exact absurd hc1 (by decide)
private theorem exists_571 (hc1 : Odd 571) (hc2 : ¬ (571 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 571 :=
  by exact absurd (by norm_num) hc2
private theorem exists_572 (hc1 : Odd 572) (hc2 : ¬ (572 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 572 :=
  by exact absurd hc1 (by decide)
private theorem exists_573 (hc1 : Odd 573) (hc2 : ¬ (573 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 573 :=
  by exact absurd (by norm_num) hc2
private theorem exists_574 (hc1 : Odd 574) (hc2 : ¬ (574 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 574 :=
  by exact absurd hc1 (by decide)
private theorem exists_575 (hc1 : Odd 575) (hc2 : ¬ (575 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 575 :=
  by exact ⟨541, 43, by norm_num, by norm_num, by decide⟩
private theorem exists_576 (hc1 : Odd 576) (hc2 : ¬ (576 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 576 :=
  by exact absurd hc1 (by decide)
private theorem exists_577 (hc1 : Odd 577) (hc2 : ¬ (577 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 577 :=
  by exact ⟨563, 41, by norm_num, by norm_num, by decide⟩
private theorem exists_578 (hc1 : Odd 578) (hc2 : ¬ (578 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 578 :=
  by exact absurd hc1 (by decide)
private theorem exists_579 (hc1 : Odd 579) (hc2 : ¬ (579 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 579 :=
  by exact absurd (by norm_num) hc2
private theorem exists_580 (hc1 : Odd 580) (hc2 : ¬ (580 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 580 :=
  by exact absurd hc1 (by decide)
private theorem exists_581 (hc1 : Odd 581) (hc2 : ¬ (581 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 581 :=
  by exact ⟨547, 43, by norm_num, by norm_num, by decide⟩
private theorem exists_582 (hc1 : Odd 582) (hc2 : ¬ (582 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 582 :=
  by exact absurd hc1 (by decide)
private theorem exists_583 (hc1 : Odd 583) (hc2 : ¬ (583 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 583 :=
  by exact ⟨491, 29, by norm_num, by norm_num, by decide⟩
private theorem exists_584 (hc1 : Odd 584) (hc2 : ¬ (584 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 584 :=
  by exact absurd hc1 (by decide)
private theorem exists_585 (hc1 : Odd 585) (hc2 : ¬ (585 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 585 :=
  by exact ⟨571, 41, by norm_num, by norm_num, by decide⟩
private theorem exists_586 (hc1 : Odd 586) (hc2 : ¬ (586 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 586 :=
  by exact absurd hc1 (by decide)
private theorem exists_587 (hc1 : Odd 587) (hc2 : ¬ (587 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 587 :=
  by exact ⟨571, 61, by norm_num, by norm_num, by decide⟩
private theorem exists_588 (hc1 : Odd 588) (hc2 : ¬ (588 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 588 :=
  by exact absurd hc1 (by decide)
private theorem exists_589 (hc1 : Odd 589) (hc2 : ¬ (589 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 589 :=
  by exact absurd (by norm_num) hc2
private theorem exists_590 (hc1 : Odd 590) (hc2 : ¬ (590 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 590 :=
  by exact absurd hc1 (by decide)
private theorem exists_591 (hc1 : Odd 591) (hc2 : ¬ (591 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 591 :=
  by exact ⟨499, 29, by norm_num, by norm_num, by decide⟩
private theorem exists_592 (hc1 : Odd 592) (hc2 : ¬ (592 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 592 :=
  by exact absurd hc1 (by decide)
private theorem exists_593 (hc1 : Odd 593) (hc2 : ¬ (593 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 593 :=
  by exact ⟨577, 61, by norm_num, by norm_num, by decide⟩
private theorem exists_594 (hc1 : Odd 594) (hc2 : ¬ (594 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 594 :=
  by exact absurd hc1 (by decide)
private theorem exists_595 (hc1 : Odd 595) (hc2 : ¬ (595 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 595 :=
  by exact absurd (by norm_num) hc2
private theorem exists_596 (hc1 : Odd 596) (hc2 : ¬ (596 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 596 :=
  by exact absurd hc1 (by decide)
private theorem exists_597 (hc1 : Odd 597) (hc2 : ¬ (597 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 597 :=
  by exact ⟨563, 43, by norm_num, by norm_num, by decide⟩
private theorem exists_598 (hc1 : Odd 598) (hc2 : ¬ (598 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 598 :=
  by exact absurd hc1 (by decide)
private theorem exists_599 (hc1 : Odd 599) (hc2 : ¬ (599 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 599 :=
  by exact ⟨523, 67, by norm_num, by norm_num, by decide⟩
private theorem exists_600 (hc1 : Odd 600) (hc2 : ¬ (600 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 600 :=
  by exact absurd hc1 (by decide)
private theorem exists_601 (hc1 : Odd 601) (hc2 : ¬ (601 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 601 :=
  by exact absurd (by norm_num) hc2
private theorem exists_602 (hc1 : Odd 602) (hc2 : ¬ (602 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 602 :=
  by exact absurd hc1 (by decide)
private theorem exists_603 (hc1 : Odd 603) (hc2 : ¬ (603 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 603 :=
  by exact absurd (by norm_num) hc2
private theorem exists_604 (hc1 : Odd 604) (hc2 : ¬ (604 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 604 :=
  by exact absurd hc1 (by decide)
private theorem exists_605 (hc1 : Odd 605) (hc2 : ¬ (605 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 605 :=
  by exact ⟨571, 43, by norm_num, by norm_num, by decide⟩
private theorem exists_606 (hc1 : Odd 606) (hc2 : ¬ (606 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 606 :=
  by exact absurd hc1 (by decide)
private theorem exists_607 (hc1 : Odd 607) (hc2 : ¬ (607 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 607 :=
  by exact ⟨593, 41, by norm_num, by norm_num, by decide⟩
private theorem exists_608 (hc1 : Odd 608) (hc2 : ¬ (608 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 608 :=
  by exact absurd hc1 (by decide)
private theorem exists_609 (hc1 : Odd 609) (hc2 : ¬ (609 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 609 :=
  by exact absurd (by norm_num) hc2
private theorem exists_610 (hc1 : Odd 610) (hc2 : ¬ (610 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 610 :=
  by exact absurd hc1 (by decide)
private theorem exists_611 (hc1 : Odd 611) (hc2 : ¬ (611 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 611 :=
  by exact ⟨577, 43, by norm_num, by norm_num, by decide⟩
private theorem exists_612 (hc1 : Odd 612) (hc2 : ¬ (612 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 612 :=
  by exact absurd hc1 (by decide)
private theorem exists_613 (hc1 : Odd 613) (hc2 : ¬ (613 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 613 :=
  by exact ⟨521, 29, by norm_num, by norm_num, by decide⟩
private theorem exists_614 (hc1 : Odd 614) (hc2 : ¬ (614 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 614 :=
  by exact absurd hc1 (by decide)
private theorem exists_615 (hc1 : Odd 615) (hc2 : ¬ (615 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 615 :=
  by exact absurd (by norm_num) hc2
private theorem exists_616 (hc1 : Odd 616) (hc2 : ¬ (616 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 616 :=
  by exact absurd hc1 (by decide)
private theorem exists_617 (hc1 : Odd 617) (hc2 : ¬ (617 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 617 :=
  by exact ⟨601, 61, by norm_num, by norm_num, by decide⟩
private theorem exists_618 (hc1 : Odd 618) (hc2 : ¬ (618 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 618 :=
  by exact absurd hc1 (by decide)
private theorem exists_619 (hc1 : Odd 619) (hc2 : ¬ (619 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 619 :=
  by exact absurd (by norm_num) hc2
private theorem exists_620 (hc1 : Odd 620) (hc2 : ¬ (620 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 620 :=
  by exact absurd hc1 (by decide)

private theorem block_471_495 (n : ℕ) (hlo : 471 ≤ n) (hhi : n ≤ 495) (h0 : Odd n) (h1 : ¬ (n - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = n := by
  interval_cases n
  · exact exists_471 h0 h1
  · exact exists_472 h0 h1
  · exact exists_473 h0 h1
  · exact exists_474 h0 h1
  · exact exists_475 h0 h1
  · exact exists_476 h0 h1
  · exact exists_477 h0 h1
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
private theorem block_496_520 (n : ℕ) (hlo : 496 ≤ n) (hhi : n ≤ 520) (h0 : Odd n) (h1 : ¬ (n - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = n := by
  interval_cases n
  · exact exists_496 h0 h1
  · exact exists_497 h0 h1
  · exact exists_498 h0 h1
  · exact exists_499 h0 h1
  · exact exists_500 h0 h1
  · exact exists_501 h0 h1
  · exact exists_502 h0 h1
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
private theorem block_521_545 (n : ℕ) (hlo : 521 ≤ n) (hhi : n ≤ 545) (h0 : Odd n) (h1 : ¬ (n - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = n := by
  interval_cases n
  · exact exists_521 h0 h1
  · exact exists_522 h0 h1
  · exact exists_523 h0 h1
  · exact exists_524 h0 h1
  · exact exists_525 h0 h1
  · exact exists_526 h0 h1
  · exact exists_527 h0 h1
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
private theorem block_546_570 (n : ℕ) (hlo : 546 ≤ n) (hhi : n ≤ 570) (h0 : Odd n) (h1 : ¬ (n - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = n := by
  interval_cases n
  · exact exists_546 h0 h1
  · exact exists_547 h0 h1
  · exact exists_548 h0 h1
  · exact exists_549 h0 h1
  · exact exists_550 h0 h1
  · exact exists_551 h0 h1
  · exact exists_552 h0 h1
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
private theorem block_571_595 (n : ℕ) (hlo : 571 ≤ n) (hhi : n ≤ 595) (h0 : Odd n) (h1 : ¬ (n - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = n := by
  interval_cases n
  · exact exists_571 h0 h1
  · exact exists_572 h0 h1
  · exact exists_573 h0 h1
  · exact exists_574 h0 h1
  · exact exists_575 h0 h1
  · exact exists_576 h0 h1
  · exact exists_577 h0 h1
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
private theorem block_596_620 (n : ℕ) (hlo : 596 ≤ n) (hhi : n ≤ 620) (h0 : Odd n) (h1 : ¬ (n - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = n := by
  interval_cases n
  · exact exists_596 h0 h1
  · exact exists_597 h0 h1
  · exact exists_598 h0 h1
  · exact exists_599 h0 h1
  · exact exists_600 h0 h1
  · exact exists_601 h0 h1
  · exact exists_602 h0 h1
  · exact exists_603 h0 h1
  · exact exists_604 h0 h1
  · exact exists_605 h0 h1
  · exact exists_606 h0 h1
  · exact exists_607 h0 h1
  · exact exists_608 h0 h1
  · exact exists_609 h0 h1
  · exact exists_610 h0 h1
  · exact exists_611 h0 h1
  · exact exists_612 h0 h1
  · exact exists_613 h0 h1
  · exact exists_614 h0 h1
  · exact exists_615 h0 h1
  · exact exists_616 h0 h1
  · exact exists_617 h0 h1
  · exact exists_618 h0 h1
  · exact exists_619 h0 h1
  · exact exists_620 h0 h1

private theorem of_range (n : ℕ) (hlo : 471 ≤ n) (hN : n ≤ 620) (h0 : Odd n) (h1 : ¬ (n - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = n := by
  rcases Nat.lt_or_ge n 496 with h496 | h496
  · exact block_471_495 n hlo (Nat.lt_succ_iff.mp h496) h0 h1
  rcases Nat.lt_or_ge n 521 with h521 | h521
  · exact block_496_520 n h496 (Nat.lt_succ_iff.mp h521) h0 h1
  rcases Nat.lt_or_ge n 546 with h546 | h546
  · exact block_521_545 n h521 (Nat.lt_succ_iff.mp h546) h0 h1
  rcases Nat.lt_or_ge n 571 with h571 | h571
  · exact block_546_570 n h546 (Nat.lt_succ_iff.mp h571) h0 h1
  rcases Nat.lt_or_ge n 596 with h596 | h596
  · exact block_571_595 n h571 (Nat.lt_succ_iff.mp h596) h0 h1
  exact block_596_620 n h596 hN h0 h1

def H1 : Prop := ∀ n : ℕ, 470 < n → n ≤ 620 → Odd n → ¬ (n - 2).Prime → ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = n

def H2 : Prop := ∀ n : ℕ, 620 < n → Odd n → ¬ (n - 2).Prime → ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = n

theorem H1_holds : H1 := by
  intro n hlo hhi h0 h1
  have hl : 471 ≤ n := by omega
  exact of_range n hl hhi h0 h1

theorem main : H1 → H2 → OMA.R_oeis_a391563_R2_H2_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 n hlo a0 a1
  by_cases hle : n ≤ 620
  · exact h1 n hlo hle a0 a1
  · exact h2 n (by omega) a0 a1

end OMA.R_oeis_a391563_R2_H2_R1_H2_R1_H2_R1_H2_R1

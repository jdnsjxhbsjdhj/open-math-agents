import OMAReductions.R_oeis_a346643_R1_H2_R1_H2_R1_H2_R1
import Mathlib

/-! Threshold split for H2 of oeis-a346643.R1.H2.R1.H2.R1.H2.R1 at n = 600 (cases in [451, 600]). -/

namespace OMA.R_oeis_a346643_R1_H2_R1_H2_R1_H2_R1_H2_R1

open OMA.S_oeis_a346643

private theorem exists_451 (he : Even 451) (h16 : ¬ (16 ∣ 451)) (hne : 451 ≠ 158) : ∃ w x y z : ℕ, P 451 w x y z :=
  absurd he (by decide)
private theorem exists_452 (he : Even 452) (h16 : ¬ (16 ∣ 452)) (hne : 452 ≠ 158) : ∃ w x y z : ℕ, P 452 w x y z :=
  ⟨18, 8, 0, 0, by unfold P; norm_num⟩
private theorem exists_453 (he : Even 453) (h16 : ¬ (16 ∣ 453)) (hne : 453 ≠ 158) : ∃ w x y z : ℕ, P 453 w x y z :=
  absurd he (by decide)
private theorem exists_454 (he : Even 454) (h16 : ¬ (16 ∣ 454)) (hne : 454 ≠ 158) : ∃ w x y z : ℕ, P 454 w x y z :=
  ⟨2, 15, 0, 0, by unfold P; norm_num⟩
private theorem exists_455 (he : Even 455) (h16 : ¬ (16 ∣ 455)) (hne : 455 ≠ 158) : ∃ w x y z : ℕ, P 455 w x y z :=
  absurd he (by decide)
private theorem exists_456 (he : Even 456) (h16 : ¬ (16 ∣ 456)) (hne : 456 ≠ 158) : ∃ w x y z : ℕ, P 456 w x y z :=
  ⟨16, 10, 0, 0, by unfold P; norm_num⟩
private theorem exists_457 (he : Even 457) (h16 : ¬ (16 ∣ 457)) (hne : 457 ≠ 158) : ∃ w x y z : ℕ, P 457 w x y z :=
  absurd he (by decide)
private theorem exists_458 (he : Even 458) (h16 : ¬ (16 ∣ 458)) (hne : 458 ≠ 158) : ∃ w x y z : ℕ, P 458 w x y z :=
  ⟨2, 15, 0, 1, by unfold P; norm_num⟩
private theorem exists_459 (he : Even 459) (h16 : ¬ (16 ∣ 459)) (hne : 459 ≠ 158) : ∃ w x y z : ℕ, P 459 w x y z :=
  absurd he (by decide)
private theorem exists_460 (he : Even 460) (h16 : ¬ (16 ∣ 460)) (hne : 460 ≠ 158) : ∃ w x y z : ℕ, P 460 w x y z :=
  ⟨13, 12, 1, 0, by unfold P; norm_num⟩
private theorem exists_461 (he : Even 461) (h16 : ¬ (16 ∣ 461)) (hne : 461 ≠ 158) : ∃ w x y z : ℕ, P 461 w x y z :=
  absurd he (by decide)
private theorem exists_462 (he : Even 462) (h16 : ¬ (16 ∣ 462)) (hne : 462 ≠ 158) : ∃ w x y z : ℕ, P 462 w x y z :=
  ⟨21, 3, 1, 0, by unfold P; norm_num⟩
private theorem exists_463 (he : Even 463) (h16 : ¬ (16 ∣ 463)) (hne : 463 ≠ 158) : ∃ w x y z : ℕ, P 463 w x y z :=
  absurd he (by decide)
private theorem exists_464 (he : Even 464) (h16 : ¬ (16 ∣ 464)) (hne : 464 ≠ 158) : ∃ w x y z : ℕ, P 464 w x y z :=
  absurd (by decide) h16
private theorem exists_465 (he : Even 465) (h16 : ¬ (16 ∣ 465)) (hne : 465 ≠ 158) : ∃ w x y z : ℕ, P 465 w x y z :=
  absurd he (by decide)
private theorem exists_466 (he : Even 466) (h16 : ¬ (16 ∣ 466)) (hne : 466 ≠ 158) : ∃ w x y z : ℕ, P 466 w x y z :=
  ⟨4, 15, 0, 0, by unfold P; norm_num⟩
private theorem exists_467 (he : Even 467) (h16 : ¬ (16 ∣ 467)) (hne : 467 ≠ 158) : ∃ w x y z : ℕ, P 467 w x y z :=
  absurd he (by decide)
private theorem exists_468 (he : Even 468) (h16 : ¬ (16 ∣ 468)) (hne : 468 ≠ 158) : ∃ w x y z : ℕ, P 468 w x y z :=
  ⟨15, 0, 3, 0, by unfold P; norm_num⟩
private theorem exists_469 (he : Even 469) (h16 : ¬ (16 ∣ 469)) (hne : 469 ≠ 158) : ∃ w x y z : ℕ, P 469 w x y z :=
  absurd he (by decide)
private theorem exists_470 (he : Even 470) (h16 : ¬ (16 ∣ 470)) (hne : 470 ≠ 158) : ∃ w x y z : ℕ, P 470 w x y z :=
  ⟨15, 11, 1, 0, by unfold P; norm_num⟩
private theorem exists_471 (he : Even 471) (h16 : ¬ (16 ∣ 471)) (hne : 471 ≠ 158) : ∃ w x y z : ℕ, P 471 w x y z :=
  absurd he (by decide)
private theorem exists_472 (he : Even 472) (h16 : ¬ (16 ∣ 472)) (hne : 472 ≠ 158) : ∃ w x y z : ℕ, P 472 w x y z :=
  ⟨20, 6, 0, 0, by unfold P; norm_num⟩
private theorem exists_473 (he : Even 473) (h16 : ¬ (16 ∣ 473)) (hne : 473 ≠ 158) : ∃ w x y z : ℕ, P 473 w x y z :=
  absurd he (by decide)
private theorem exists_474 (he : Even 474) (h16 : ¬ (16 ∣ 474)) (hne : 474 ≠ 158) : ∃ w x y z : ℕ, P 474 w x y z :=
  ⟨15, 11, 1, 1, by unfold P; norm_num⟩
private theorem exists_475 (he : Even 475) (h16 : ¬ (16 ∣ 475)) (hne : 475 ≠ 158) : ∃ w x y z : ℕ, P 475 w x y z :=
  absurd he (by decide)
private theorem exists_476 (he : Even 476) (h16 : ¬ (16 ∣ 476)) (hne : 476 ≠ 158) : ∃ w x y z : ℕ, P 476 w x y z :=
  ⟨21, 4, 1, 0, by unfold P; norm_num⟩
private theorem exists_477 (he : Even 477) (h16 : ¬ (16 ∣ 477)) (hne : 477 ≠ 158) : ∃ w x y z : ℕ, P 477 w x y z :=
  absurd he (by decide)
private theorem exists_478 (he : Even 478) (h16 : ¬ (16 ∣ 478)) (hne : 478 ≠ 158) : ∃ w x y z : ℕ, P 478 w x y z :=
  ⟨5, 15, 1, 0, by unfold P; norm_num⟩
private theorem exists_479 (he : Even 479) (h16 : ¬ (16 ∣ 479)) (hne : 479 ≠ 158) : ∃ w x y z : ℕ, P 479 w x y z :=
  absurd he (by decide)
private theorem exists_480 (he : Even 480) (h16 : ¬ (16 ∣ 480)) (hne : 480 ≠ 158) : ∃ w x y z : ℕ, P 480 w x y z :=
  absurd (by decide) h16
private theorem exists_481 (he : Even 481) (h16 : ¬ (16 ∣ 481)) (hne : 481 ≠ 158) : ∃ w x y z : ℕ, P 481 w x y z :=
  absurd he (by decide)
private theorem exists_482 (he : Even 482) (h16 : ¬ (16 ∣ 482)) (hne : 482 ≠ 158) : ∃ w x y z : ℕ, P 482 w x y z :=
  ⟨12, 13, 0, 0, by unfold P; norm_num⟩
private theorem exists_483 (he : Even 483) (h16 : ¬ (16 ∣ 483)) (hne : 483 ≠ 158) : ∃ w x y z : ℕ, P 483 w x y z :=
  absurd he (by decide)
private theorem exists_484 (he : Even 484) (h16 : ¬ (16 ∣ 484)) (hne : 484 ≠ 158) : ∃ w x y z : ℕ, P 484 w x y z :=
  ⟨22, 0, 0, 0, by unfold P; norm_num⟩
private theorem exists_485 (he : Even 485) (h16 : ¬ (16 ∣ 485)) (hne : 485 ≠ 158) : ∃ w x y z : ℕ, P 485 w x y z :=
  absurd he (by decide)
private theorem exists_486 (he : Even 486) (h16 : ¬ (16 ∣ 486)) (hne : 486 ≠ 158) : ∃ w x y z : ℕ, P 486 w x y z :=
  ⟨22, 1, 0, 0, by unfold P; norm_num⟩
private theorem exists_487 (he : Even 487) (h16 : ¬ (16 ∣ 487)) (hne : 487 ≠ 158) : ∃ w x y z : ℕ, P 487 w x y z :=
  absurd he (by decide)
private theorem exists_488 (he : Even 488) (h16 : ¬ (16 ∣ 488)) (hne : 488 ≠ 158) : ∃ w x y z : ℕ, P 488 w x y z :=
  ⟨22, 0, 0, 1, by unfold P; norm_num⟩
private theorem exists_489 (he : Even 489) (h16 : ¬ (16 ∣ 489)) (hne : 489 ≠ 158) : ∃ w x y z : ℕ, P 489 w x y z :=
  absurd he (by decide)
private theorem exists_490 (he : Even 490) (h16 : ¬ (16 ∣ 490)) (hne : 490 ≠ 158) : ∃ w x y z : ℕ, P 490 w x y z :=
  ⟨22, 1, 0, 1, by unfold P; norm_num⟩
private theorem exists_491 (he : Even 491) (h16 : ¬ (16 ∣ 491)) (hne : 491 ≠ 158) : ∃ w x y z : ℕ, P 491 w x y z :=
  absurd he (by decide)
private theorem exists_492 (he : Even 492) (h16 : ¬ (16 ∣ 492)) (hne : 492 ≠ 158) : ∃ w x y z : ℕ, P 492 w x y z :=
  ⟨22, 2, 0, 0, by unfold P; norm_num⟩
private theorem exists_493 (he : Even 493) (h16 : ¬ (16 ∣ 493)) (hne : 493 ≠ 158) : ∃ w x y z : ℕ, P 493 w x y z :=
  absurd he (by decide)
private theorem exists_494 (he : Even 494) (h16 : ¬ (16 ∣ 494)) (hne : 494 ≠ 158) : ∃ w x y z : ℕ, P 494 w x y z :=
  ⟨21, 5, 1, 0, by unfold P; norm_num⟩
private theorem exists_495 (he : Even 495) (h16 : ¬ (16 ∣ 495)) (hne : 495 ≠ 158) : ∃ w x y z : ℕ, P 495 w x y z :=
  absurd he (by decide)
private theorem exists_496 (he : Even 496) (h16 : ¬ (16 ∣ 496)) (hne : 496 ≠ 158) : ∃ w x y z : ℕ, P 496 w x y z :=
  absurd (by decide) h16
private theorem exists_497 (he : Even 497) (h16 : ¬ (16 ∣ 497)) (hne : 497 ≠ 158) : ∃ w x y z : ℕ, P 497 w x y z :=
  absurd he (by decide)
private theorem exists_498 (he : Even 498) (h16 : ¬ (16 ∣ 498)) (hne : 498 ≠ 158) : ∃ w x y z : ℕ, P 498 w x y z :=
  ⟨20, 7, 0, 0, by unfold P; norm_num⟩
private theorem exists_499 (he : Even 499) (h16 : ¬ (16 ∣ 499)) (hne : 499 ≠ 158) : ∃ w x y z : ℕ, P 499 w x y z :=
  absurd he (by decide)
private theorem exists_500 (he : Even 500) (h16 : ¬ (16 ∣ 500)) (hne : 500 ≠ 158) : ∃ w x y z : ℕ, P 500 w x y z :=
  ⟨18, 8, 2, 0, by unfold P; norm_num⟩
private theorem exists_501 (he : Even 501) (h16 : ¬ (16 ∣ 501)) (hne : 501 ≠ 158) : ∃ w x y z : ℕ, P 501 w x y z :=
  absurd he (by decide)
private theorem exists_502 (he : Even 502) (h16 : ¬ (16 ∣ 502)) (hne : 502 ≠ 158) : ∃ w x y z : ℕ, P 502 w x y z :=
  ⟨22, 3, 0, 0, by unfold P; norm_num⟩
private theorem exists_503 (he : Even 503) (h16 : ¬ (16 ∣ 503)) (hne : 503 ≠ 158) : ∃ w x y z : ℕ, P 503 w x y z :=
  absurd he (by decide)
private theorem exists_504 (he : Even 504) (h16 : ¬ (16 ∣ 504)) (hne : 504 ≠ 158) : ∃ w x y z : ℕ, P 504 w x y z :=
  ⟨16, 10, 2, 0, by unfold P; norm_num⟩
private theorem exists_505 (he : Even 505) (h16 : ¬ (16 ∣ 505)) (hne : 505 ≠ 158) : ∃ w x y z : ℕ, P 505 w x y z :=
  absurd he (by decide)
private theorem exists_506 (he : Even 506) (h16 : ¬ (16 ∣ 506)) (hne : 506 ≠ 158) : ∃ w x y z : ℕ, P 506 w x y z :=
  ⟨22, 3, 0, 1, by unfold P; norm_num⟩
private theorem exists_507 (he : Even 507) (h16 : ¬ (16 ∣ 507)) (hne : 507 ≠ 158) : ∃ w x y z : ℕ, P 507 w x y z :=
  absurd he (by decide)
private theorem exists_508 (he : Even 508) (h16 : ¬ (16 ∣ 508)) (hne : 508 ≠ 158) : ∃ w x y z : ℕ, P 508 w x y z :=
  ⟨16, 10, 2, 1, by unfold P; norm_num⟩
private theorem exists_509 (he : Even 509) (h16 : ¬ (16 ∣ 509)) (hne : 509 ≠ 158) : ∃ w x y z : ℕ, P 509 w x y z :=
  absurd he (by decide)
private theorem exists_510 (he : Even 510) (h16 : ¬ (16 ∣ 510)) (hne : 510 ≠ 158) : ∃ w x y z : ℕ, P 510 w x y z :=
  ⟨13, 13, 1, 0, by unfold P; norm_num⟩
private theorem exists_511 (he : Even 511) (h16 : ¬ (16 ∣ 511)) (hne : 511 ≠ 158) : ∃ w x y z : ℕ, P 511 w x y z :=
  absurd he (by decide)
private theorem exists_512 (he : Even 512) (h16 : ¬ (16 ∣ 512)) (hne : 512 ≠ 158) : ∃ w x y z : ℕ, P 512 w x y z :=
  absurd (by decide) h16
private theorem exists_513 (he : Even 513) (h16 : ¬ (16 ∣ 513)) (hne : 513 ≠ 158) : ∃ w x y z : ℕ, P 513 w x y z :=
  absurd he (by decide)
private theorem exists_514 (he : Even 514) (h16 : ¬ (16 ∣ 514)) (hne : 514 ≠ 158) : ∃ w x y z : ℕ, P 514 w x y z :=
  ⟨8, 15, 0, 0, by unfold P; norm_num⟩
private theorem exists_515 (he : Even 515) (h16 : ¬ (16 ∣ 515)) (hne : 515 ≠ 158) : ∃ w x y z : ℕ, P 515 w x y z :=
  absurd he (by decide)
private theorem exists_516 (he : Even 516) (h16 : ¬ (16 ∣ 516)) (hne : 516 ≠ 158) : ∃ w x y z : ℕ, P 516 w x y z :=
  ⟨22, 4, 0, 0, by unfold P; norm_num⟩
private theorem exists_517 (he : Even 517) (h16 : ¬ (16 ∣ 517)) (hne : 517 ≠ 158) : ∃ w x y z : ℕ, P 517 w x y z :=
  absurd he (by decide)
private theorem exists_518 (he : Even 518) (h16 : ¬ (16 ∣ 518)) (hne : 518 ≠ 158) : ∃ w x y z : ℕ, P 518 w x y z :=
  ⟨15, 5, 3, 0, by unfold P; norm_num⟩
private theorem exists_519 (he : Even 519) (h16 : ¬ (16 ∣ 519)) (hne : 519 ≠ 158) : ∃ w x y z : ℕ, P 519 w x y z :=
  absurd he (by decide)
private theorem exists_520 (he : Even 520) (h16 : ¬ (16 ∣ 520)) (hne : 520 ≠ 158) : ∃ w x y z : ℕ, P 520 w x y z :=
  ⟨20, 6, 2, 0, by unfold P; norm_num⟩
private theorem exists_521 (he : Even 521) (h16 : ¬ (16 ∣ 521)) (hne : 521 ≠ 158) : ∃ w x y z : ℕ, P 521 w x y z :=
  absurd he (by decide)
private theorem exists_522 (he : Even 522) (h16 : ¬ (16 ∣ 522)) (hne : 522 ≠ 158) : ∃ w x y z : ℕ, P 522 w x y z :=
  ⟨15, 5, 3, 1, by unfold P; norm_num⟩
private theorem exists_523 (he : Even 523) (h16 : ¬ (16 ∣ 523)) (hne : 523 ≠ 158) : ∃ w x y z : ℕ, P 523 w x y z :=
  absurd he (by decide)
private theorem exists_524 (he : Even 524) (h16 : ¬ (16 ∣ 524)) (hne : 524 ≠ 158) : ∃ w x y z : ℕ, P 524 w x y z :=
  ⟨18, 10, 0, 0, by unfold P; norm_num⟩
private theorem exists_525 (he : Even 525) (h16 : ¬ (16 ∣ 525)) (hne : 525 ≠ 158) : ∃ w x y z : ℕ, P 525 w x y z :=
  absurd he (by decide)
private theorem exists_526 (he : Even 526) (h16 : ¬ (16 ∣ 526)) (hne : 526 ≠ 158) : ∃ w x y z : ℕ, P 526 w x y z :=
  ⟨19, 9, 1, 0, by unfold P; norm_num⟩
private theorem exists_527 (he : Even 527) (h16 : ¬ (16 ∣ 527)) (hne : 527 ≠ 158) : ∃ w x y z : ℕ, P 527 w x y z :=
  absurd he (by decide)
private theorem exists_528 (he : Even 528) (h16 : ¬ (16 ∣ 528)) (hne : 528 ≠ 158) : ∃ w x y z : ℕ, P 528 w x y z :=
  absurd (by decide) h16
private theorem exists_529 (he : Even 529) (h16 : ¬ (16 ∣ 529)) (hne : 529 ≠ 158) : ∃ w x y z : ℕ, P 529 w x y z :=
  absurd he (by decide)
private theorem exists_530 (he : Even 530) (h16 : ¬ (16 ∣ 530)) (hne : 530 ≠ 158) : ∃ w x y z : ℕ, P 530 w x y z :=
  ⟨12, 13, 2, 0, by unfold P; norm_num⟩
private theorem exists_531 (he : Even 531) (h16 : ¬ (16 ∣ 531)) (hne : 531 ≠ 158) : ∃ w x y z : ℕ, P 531 w x y z :=
  absurd he (by decide)
private theorem exists_532 (he : Even 532) (h16 : ¬ (16 ∣ 532)) (hne : 532 ≠ 158) : ∃ w x y z : ℕ, P 532 w x y z :=
  ⟨23, 0, 1, 0, by unfold P; norm_num⟩
private theorem exists_533 (he : Even 533) (h16 : ¬ (16 ∣ 533)) (hne : 533 ≠ 158) : ∃ w x y z : ℕ, P 533 w x y z :=
  absurd he (by decide)
private theorem exists_534 (he : Even 534) (h16 : ¬ (16 ∣ 534)) (hne : 534 ≠ 158) : ∃ w x y z : ℕ, P 534 w x y z :=
  ⟨22, 5, 0, 0, by unfold P; norm_num⟩
private theorem exists_535 (he : Even 535) (h16 : ¬ (16 ∣ 535)) (hne : 535 ≠ 158) : ∃ w x y z : ℕ, P 535 w x y z :=
  absurd he (by decide)
private theorem exists_536 (he : Even 536) (h16 : ¬ (16 ∣ 536)) (hne : 536 ≠ 158) : ∃ w x y z : ℕ, P 536 w x y z :=
  ⟨12, 14, 0, 0, by unfold P; norm_num⟩
private theorem exists_537 (he : Even 537) (h16 : ¬ (16 ∣ 537)) (hne : 537 ≠ 158) : ∃ w x y z : ℕ, P 537 w x y z :=
  absurd he (by decide)
private theorem exists_538 (he : Even 538) (h16 : ¬ (16 ∣ 538)) (hne : 538 ≠ 158) : ∃ w x y z : ℕ, P 538 w x y z :=
  ⟨22, 5, 0, 1, by unfold P; norm_num⟩
private theorem exists_539 (he : Even 539) (h16 : ¬ (16 ∣ 539)) (hne : 539 ≠ 158) : ∃ w x y z : ℕ, P 539 w x y z :=
  absurd he (by decide)
private theorem exists_540 (he : Even 540) (h16 : ¬ (16 ∣ 540)) (hne : 540 ≠ 158) : ∃ w x y z : ℕ, P 540 w x y z :=
  ⟨23, 2, 1, 0, by unfold P; norm_num⟩
private theorem exists_541 (he : Even 541) (h16 : ¬ (16 ∣ 541)) (hne : 541 ≠ 158) : ∃ w x y z : ℕ, P 541 w x y z :=
  absurd he (by decide)
private theorem exists_542 (he : Even 542) (h16 : ¬ (16 ∣ 542)) (hne : 542 ≠ 158) : ∃ w x y z : ℕ, P 542 w x y z :=
  ⟨21, 7, 1, 0, by unfold P; norm_num⟩
private theorem exists_543 (he : Even 543) (h16 : ¬ (16 ∣ 543)) (hne : 543 ≠ 158) : ∃ w x y z : ℕ, P 543 w x y z :=
  absurd he (by decide)
private theorem exists_544 (he : Even 544) (h16 : ¬ (16 ∣ 544)) (hne : 544 ≠ 158) : ∃ w x y z : ℕ, P 544 w x y z :=
  absurd (by decide) h16
private theorem exists_545 (he : Even 545) (h16 : ¬ (16 ∣ 545)) (hne : 545 ≠ 158) : ∃ w x y z : ℕ, P 545 w x y z :=
  absurd he (by decide)
private theorem exists_546 (he : Even 546) (h16 : ¬ (16 ∣ 546)) (hne : 546 ≠ 158) : ∃ w x y z : ℕ, P 546 w x y z :=
  ⟨20, 7, 2, 0, by unfold P; norm_num⟩
private theorem exists_547 (he : Even 547) (h16 : ¬ (16 ∣ 547)) (hne : 547 ≠ 158) : ∃ w x y z : ℕ, P 547 w x y z :=
  absurd he (by decide)
private theorem exists_548 (he : Even 548) (h16 : ¬ (16 ∣ 548)) (hne : 548 ≠ 158) : ∃ w x y z : ℕ, P 548 w x y z :=
  ⟨6, 16, 0, 0, by unfold P; norm_num⟩
private theorem exists_549 (he : Even 549) (h16 : ¬ (16 ∣ 549)) (hne : 549 ≠ 158) : ∃ w x y z : ℕ, P 549 w x y z :=
  absurd he (by decide)
private theorem exists_550 (he : Even 550) (h16 : ¬ (16 ∣ 550)) (hne : 550 ≠ 158) : ∃ w x y z : ℕ, P 550 w x y z :=
  ⟨10, 15, 0, 0, by unfold P; norm_num⟩
private theorem exists_551 (he : Even 551) (h16 : ¬ (16 ∣ 551)) (hne : 551 ≠ 158) : ∃ w x y z : ℕ, P 551 w x y z :=
  absurd he (by decide)
private theorem exists_552 (he : Even 552) (h16 : ¬ (16 ∣ 552)) (hne : 552 ≠ 158) : ∃ w x y z : ℕ, P 552 w x y z :=
  ⟨6, 16, 0, 1, by unfold P; norm_num⟩
private theorem exists_553 (he : Even 553) (h16 : ¬ (16 ∣ 553)) (hne : 553 ≠ 158) : ∃ w x y z : ℕ, P 553 w x y z :=
  absurd he (by decide)
private theorem exists_554 (he : Even 554) (h16 : ¬ (16 ∣ 554)) (hne : 554 ≠ 158) : ∃ w x y z : ℕ, P 554 w x y z :=
  ⟨10, 15, 0, 1, by unfold P; norm_num⟩
private theorem exists_555 (he : Even 555) (h16 : ¬ (16 ∣ 555)) (hne : 555 ≠ 158) : ∃ w x y z : ℕ, P 555 w x y z :=
  absurd he (by decide)
private theorem exists_556 (he : Even 556) (h16 : ¬ (16 ∣ 556)) (hne : 556 ≠ 158) : ∃ w x y z : ℕ, P 556 w x y z :=
  ⟨22, 6, 0, 0, by unfold P; norm_num⟩
private theorem exists_557 (he : Even 557) (h16 : ¬ (16 ∣ 557)) (hne : 557 ≠ 158) : ∃ w x y z : ℕ, P 557 w x y z :=
  absurd he (by decide)
private theorem exists_558 (he : Even 558) (h16 : ¬ (16 ∣ 558)) (hne : 558 ≠ 158) : ∃ w x y z : ℕ, P 558 w x y z :=
  ⟨21, 5, 1, 2, by unfold P; norm_num⟩
private theorem exists_559 (he : Even 559) (h16 : ¬ (16 ∣ 559)) (hne : 559 ≠ 158) : ∃ w x y z : ℕ, P 559 w x y z :=
  absurd he (by decide)
private theorem exists_560 (he : Even 560) (h16 : ¬ (16 ∣ 560)) (hne : 560 ≠ 158) : ∃ w x y z : ℕ, P 560 w x y z :=
  absurd (by decide) h16
private theorem exists_561 (he : Even 561) (h16 : ¬ (16 ∣ 561)) (hne : 561 ≠ 158) : ∃ w x y z : ℕ, P 561 w x y z :=
  absurd he (by decide)
private theorem exists_562 (he : Even 562) (h16 : ¬ (16 ∣ 562)) (hne : 562 ≠ 158) : ∃ w x y z : ℕ, P 562 w x y z :=
  ⟨20, 9, 0, 0, by unfold P; norm_num⟩
private theorem exists_563 (he : Even 563) (h16 : ¬ (16 ∣ 563)) (hne : 563 ≠ 158) : ∃ w x y z : ℕ, P 563 w x y z :=
  absurd he (by decide)
private theorem exists_564 (he : Even 564) (h16 : ¬ (16 ∣ 564)) (hne : 564 ≠ 158) : ∃ w x y z : ℕ, P 564 w x y z :=
  ⟨23, 4, 1, 0, by unfold P; norm_num⟩
private theorem exists_565 (he : Even 565) (h16 : ¬ (16 ∣ 565)) (hne : 565 ≠ 158) : ∃ w x y z : ℕ, P 565 w x y z :=
  absurd he (by decide)
private theorem exists_566 (he : Even 566) (h16 : ¬ (16 ∣ 566)) (hne : 566 ≠ 158) : ∃ w x y z : ℕ, P 566 w x y z :=
  ⟨18, 11, 0, 0, by unfold P; norm_num⟩
private theorem exists_567 (he : Even 567) (h16 : ¬ (16 ∣ 567)) (hne : 567 ≠ 158) : ∃ w x y z : ℕ, P 567 w x y z :=
  absurd he (by decide)
private theorem exists_568 (he : Even 568) (h16 : ¬ (16 ∣ 568)) (hne : 568 ≠ 158) : ∃ w x y z : ℕ, P 568 w x y z :=
  ⟨23, 4, 1, 1, by unfold P; norm_num⟩
private theorem exists_569 (he : Even 569) (h16 : ¬ (16 ∣ 569)) (hne : 569 ≠ 158) : ∃ w x y z : ℕ, P 569 w x y z :=
  absurd he (by decide)
private theorem exists_570 (he : Even 570) (h16 : ¬ (16 ∣ 570)) (hne : 570 ≠ 158) : ∃ w x y z : ℕ, P 570 w x y z :=
  ⟨18, 11, 0, 1, by unfold P; norm_num⟩
private theorem exists_571 (he : Even 571) (h16 : ¬ (16 ∣ 571)) (hne : 571 ≠ 158) : ∃ w x y z : ℕ, P 571 w x y z :=
  absurd he (by decide)
private theorem exists_572 (he : Even 572) (h16 : ¬ (16 ∣ 572)) (hne : 572 ≠ 158) : ∃ w x y z : ℕ, P 572 w x y z :=
  ⟨21, 8, 1, 0, by unfold P; norm_num⟩
private theorem exists_573 (he : Even 573) (h16 : ¬ (16 ∣ 573)) (hne : 573 ≠ 158) : ∃ w x y z : ℕ, P 573 w x y z :=
  absurd he (by decide)
private theorem exists_574 (he : Even 574) (h16 : ¬ (16 ∣ 574)) (hne : 574 ≠ 158) : ∃ w x y z : ℕ, P 574 w x y z :=
  ⟨11, 15, 1, 0, by unfold P; norm_num⟩
private theorem exists_575 (he : Even 575) (h16 : ¬ (16 ∣ 575)) (hne : 575 ≠ 158) : ∃ w x y z : ℕ, P 575 w x y z :=
  absurd he (by decide)
private theorem exists_576 (he : Even 576) (h16 : ¬ (16 ∣ 576)) (hne : 576 ≠ 158) : ∃ w x y z : ℕ, P 576 w x y z :=
  absurd (by decide) h16
private theorem exists_577 (he : Even 577) (h16 : ¬ (16 ∣ 577)) (hne : 577 ≠ 158) : ∃ w x y z : ℕ, P 577 w x y z :=
  absurd he (by decide)
private theorem exists_578 (he : Even 578) (h16 : ¬ (16 ∣ 578)) (hne : 578 ≠ 158) : ∃ w x y z : ℕ, P 578 w x y z :=
  ⟨24, 1, 0, 0, by unfold P; norm_num⟩
private theorem exists_579 (he : Even 579) (h16 : ¬ (16 ∣ 579)) (hne : 579 ≠ 158) : ∃ w x y z : ℕ, P 579 w x y z :=
  absurd he (by decide)
private theorem exists_580 (he : Even 580) (h16 : ¬ (16 ∣ 580)) (hne : 580 ≠ 158) : ∃ w x y z : ℕ, P 580 w x y z :=
  ⟨17, 12, 1, 0, by unfold P; norm_num⟩
private theorem exists_581 (he : Even 581) (h16 : ¬ (16 ∣ 581)) (hne : 581 ≠ 158) : ∃ w x y z : ℕ, P 581 w x y z :=
  absurd he (by decide)
private theorem exists_582 (he : Even 582) (h16 : ¬ (16 ∣ 582)) (hne : 582 ≠ 158) : ∃ w x y z : ℕ, P 582 w x y z :=
  ⟨22, 7, 0, 0, by unfold P; norm_num⟩
private theorem exists_583 (he : Even 583) (h16 : ¬ (16 ∣ 583)) (hne : 583 ≠ 158) : ∃ w x y z : ℕ, P 583 w x y z :=
  absurd he (by decide)
private theorem exists_584 (he : Even 584) (h16 : ¬ (16 ∣ 584)) (hne : 584 ≠ 158) : ∃ w x y z : ℕ, P 584 w x y z :=
  ⟨24, 2, 0, 0, by unfold P; norm_num⟩
private theorem exists_585 (he : Even 585) (h16 : ¬ (16 ∣ 585)) (hne : 585 ≠ 158) : ∃ w x y z : ℕ, P 585 w x y z :=
  absurd he (by decide)
private theorem exists_586 (he : Even 586) (h16 : ¬ (16 ∣ 586)) (hne : 586 ≠ 158) : ∃ w x y z : ℕ, P 586 w x y z :=
  ⟨22, 7, 0, 1, by unfold P; norm_num⟩
private theorem exists_587 (he : Even 587) (h16 : ¬ (16 ∣ 587)) (hne : 587 ≠ 158) : ∃ w x y z : ℕ, P 587 w x y z :=
  absurd he (by decide)
private theorem exists_588 (he : Even 588) (h16 : ¬ (16 ∣ 588)) (hne : 588 ≠ 158) : ∃ w x y z : ℕ, P 588 w x y z :=
  ⟨14, 14, 0, 0, by unfold P; norm_num⟩
private theorem exists_589 (he : Even 589) (h16 : ¬ (16 ∣ 589)) (hne : 589 ≠ 158) : ∃ w x y z : ℕ, P 589 w x y z :=
  absurd he (by decide)
private theorem exists_590 (he : Even 590) (h16 : ¬ (16 ∣ 590)) (hne : 590 ≠ 158) : ∃ w x y z : ℕ, P 590 w x y z :=
  ⟨3, 17, 1, 0, by unfold P; norm_num⟩
private theorem exists_591 (he : Even 591) (h16 : ¬ (16 ∣ 591)) (hne : 591 ≠ 158) : ∃ w x y z : ℕ, P 591 w x y z :=
  absurd he (by decide)
private theorem exists_592 (he : Even 592) (h16 : ¬ (16 ∣ 592)) (hne : 592 ≠ 158) : ∃ w x y z : ℕ, P 592 w x y z :=
  absurd (by decide) h16
private theorem exists_593 (he : Even 593) (h16 : ¬ (16 ∣ 593)) (hne : 593 ≠ 158) : ∃ w x y z : ℕ, P 593 w x y z :=
  absurd he (by decide)
private theorem exists_594 (he : Even 594) (h16 : ¬ (16 ∣ 594)) (hne : 594 ≠ 158) : ∃ w x y z : ℕ, P 594 w x y z :=
  ⟨24, 3, 0, 0, by unfold P; norm_num⟩
private theorem exists_595 (he : Even 595) (h16 : ¬ (16 ∣ 595)) (hne : 595 ≠ 158) : ∃ w x y z : ℕ, P 595 w x y z :=
  absurd he (by decide)
private theorem exists_596 (he : Even 596) (h16 : ¬ (16 ∣ 596)) (hne : 596 ≠ 158) : ∃ w x y z : ℕ, P 596 w x y z :=
  ⟨9, 16, 1, 0, by unfold P; norm_num⟩
private theorem exists_597 (he : Even 597) (h16 : ¬ (16 ∣ 597)) (hne : 597 ≠ 158) : ∃ w x y z : ℕ, P 597 w x y z :=
  absurd he (by decide)
private theorem exists_598 (he : Even 598) (h16 : ¬ (16 ∣ 598)) (hne : 598 ≠ 158) : ∃ w x y z : ℕ, P 598 w x y z :=
  ⟨10, 15, 2, 0, by unfold P; norm_num⟩
private theorem exists_599 (he : Even 599) (h16 : ¬ (16 ∣ 599)) (hne : 599 ≠ 158) : ∃ w x y z : ℕ, P 599 w x y z :=
  absurd he (by decide)
private theorem exists_600 (he : Even 600) (h16 : ¬ (16 ∣ 600)) (hne : 600 ≠ 158) : ∃ w x y z : ℕ, P 600 w x y z :=
  ⟨20, 10, 0, 0, by unfold P; norm_num⟩

private theorem block_451_475 (n : ℕ) (hlo : 451 ≤ n) (hhi : n ≤ 475) (h0 : Even n) (h1 : ¬ (16 ∣ n)) (h2 : n ≠ 158) :
    ∃ w x y z : ℕ, P n w x y z := by
  interval_cases n
  · exact exists_451 h0 h1 h2
  · exact exists_452 h0 h1 h2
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
private theorem block_476_500 (n : ℕ) (hlo : 476 ≤ n) (hhi : n ≤ 500) (h0 : Even n) (h1 : ¬ (16 ∣ n)) (h2 : n ≠ 158) :
    ∃ w x y z : ℕ, P n w x y z := by
  interval_cases n
  · exact exists_476 h0 h1 h2
  · exact exists_477 h0 h1 h2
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
private theorem block_501_525 (n : ℕ) (hlo : 501 ≤ n) (hhi : n ≤ 525) (h0 : Even n) (h1 : ¬ (16 ∣ n)) (h2 : n ≠ 158) :
    ∃ w x y z : ℕ, P n w x y z := by
  interval_cases n
  · exact exists_501 h0 h1 h2
  · exact exists_502 h0 h1 h2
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
private theorem block_526_550 (n : ℕ) (hlo : 526 ≤ n) (hhi : n ≤ 550) (h0 : Even n) (h1 : ¬ (16 ∣ n)) (h2 : n ≠ 158) :
    ∃ w x y z : ℕ, P n w x y z := by
  interval_cases n
  · exact exists_526 h0 h1 h2
  · exact exists_527 h0 h1 h2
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
private theorem block_551_575 (n : ℕ) (hlo : 551 ≤ n) (hhi : n ≤ 575) (h0 : Even n) (h1 : ¬ (16 ∣ n)) (h2 : n ≠ 158) :
    ∃ w x y z : ℕ, P n w x y z := by
  interval_cases n
  · exact exists_551 h0 h1 h2
  · exact exists_552 h0 h1 h2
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
private theorem block_576_600 (n : ℕ) (hlo : 576 ≤ n) (hhi : n ≤ 600) (h0 : Even n) (h1 : ¬ (16 ∣ n)) (h2 : n ≠ 158) :
    ∃ w x y z : ℕ, P n w x y z := by
  interval_cases n
  · exact exists_576 h0 h1 h2
  · exact exists_577 h0 h1 h2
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

private theorem of_range (n : ℕ) (hlo : 451 ≤ n) (hN : n ≤ 600) (h0 : Even n) (h1 : ¬ (16 ∣ n)) (h2 : n ≠ 158) :
    ∃ w x y z : ℕ, P n w x y z := by
  rcases Nat.lt_or_ge n 476 with h476 | h476
  · exact block_451_475 n hlo (Nat.lt_succ_iff.mp h476) h0 h1 h2
  rcases Nat.lt_or_ge n 501 with h501 | h501
  · exact block_476_500 n h476 (Nat.lt_succ_iff.mp h501) h0 h1 h2
  rcases Nat.lt_or_ge n 526 with h526 | h526
  · exact block_501_525 n h501 (Nat.lt_succ_iff.mp h526) h0 h1 h2
  rcases Nat.lt_or_ge n 551 with h551 | h551
  · exact block_526_550 n h526 (Nat.lt_succ_iff.mp h551) h0 h1 h2
  rcases Nat.lt_or_ge n 576 with h576 | h576
  · exact block_551_575 n h551 (Nat.lt_succ_iff.mp h576) h0 h1 h2
  exact block_576_600 n h576 hN h0 h1 h2

def H1 : Prop := ∀ n : ℕ, 450 < n → n ≤ 600 → Even n → ¬ (16 ∣ n) → n ≠ 158 → ∃ w x y z : ℕ, P n w x y z

def H2 : Prop := ∀ n : ℕ, 600 < n → Even n → ¬ (16 ∣ n) → n ≠ 158 → ∃ w x y z : ℕ, P n w x y z

theorem H1_holds : H1 := by
  intro n hlo hhi h0 h1 h2
  have hl : 451 ≤ n := by omega
  exact of_range n hl hhi h0 h1 h2

theorem main : H1 → H2 → OMA.R_oeis_a346643_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 n hlo a0 a1 a2
  by_cases hle : n ≤ 600
  · exact h1 n hlo hle a0 a1 a2
  · exact h2 n (by omega) a0 a1 a2

end OMA.R_oeis_a346643_R1_H2_R1_H2_R1_H2_R1_H2_R1

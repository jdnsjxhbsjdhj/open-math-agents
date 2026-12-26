import OMAReductions.R_oeis_a189025_R1_H1_R1_H2_R1_H2_R1
import Mathlib

/-! Threshold split for H2 of oeis-a189025.R1.H1.R1.H2.R1.H2.R1 at n = 603 (cases in [454, 603]). -/

namespace OMA.R_oeis_a189025_R1_H1_R1_H2_R1_H2_R1_H2_R1

private theorem exists_454 (he : Even 454) : ∃ p : ℕ, p.Prime ∧ p ≤ 454 ∧ (454 - p) ^ 2 < 4 * 454 :=
  ⟨449, by norm_num, by norm_num, by norm_num⟩
private theorem exists_455 (he : Even 455) : ∃ p : ℕ, p.Prime ∧ p ≤ 455 ∧ (455 - p) ^ 2 < 4 * 455 :=
  absurd he (by decide)
private theorem exists_456 (he : Even 456) : ∃ p : ℕ, p.Prime ∧ p ≤ 456 ∧ (456 - p) ^ 2 < 4 * 456 :=
  ⟨449, by norm_num, by norm_num, by norm_num⟩
private theorem exists_457 (he : Even 457) : ∃ p : ℕ, p.Prime ∧ p ≤ 457 ∧ (457 - p) ^ 2 < 4 * 457 :=
  absurd he (by decide)
private theorem exists_458 (he : Even 458) : ∃ p : ℕ, p.Prime ∧ p ≤ 458 ∧ (458 - p) ^ 2 < 4 * 458 :=
  ⟨457, by norm_num, by norm_num, by norm_num⟩
private theorem exists_459 (he : Even 459) : ∃ p : ℕ, p.Prime ∧ p ≤ 459 ∧ (459 - p) ^ 2 < 4 * 459 :=
  absurd he (by decide)
private theorem exists_460 (he : Even 460) : ∃ p : ℕ, p.Prime ∧ p ≤ 460 ∧ (460 - p) ^ 2 < 4 * 460 :=
  ⟨457, by norm_num, by norm_num, by norm_num⟩
private theorem exists_461 (he : Even 461) : ∃ p : ℕ, p.Prime ∧ p ≤ 461 ∧ (461 - p) ^ 2 < 4 * 461 :=
  absurd he (by decide)
private theorem exists_462 (he : Even 462) : ∃ p : ℕ, p.Prime ∧ p ≤ 462 ∧ (462 - p) ^ 2 < 4 * 462 :=
  ⟨461, by norm_num, by norm_num, by norm_num⟩
private theorem exists_463 (he : Even 463) : ∃ p : ℕ, p.Prime ∧ p ≤ 463 ∧ (463 - p) ^ 2 < 4 * 463 :=
  absurd he (by decide)
private theorem exists_464 (he : Even 464) : ∃ p : ℕ, p.Prime ∧ p ≤ 464 ∧ (464 - p) ^ 2 < 4 * 464 :=
  ⟨463, by norm_num, by norm_num, by norm_num⟩
private theorem exists_465 (he : Even 465) : ∃ p : ℕ, p.Prime ∧ p ≤ 465 ∧ (465 - p) ^ 2 < 4 * 465 :=
  absurd he (by decide)
private theorem exists_466 (he : Even 466) : ∃ p : ℕ, p.Prime ∧ p ≤ 466 ∧ (466 - p) ^ 2 < 4 * 466 :=
  ⟨463, by norm_num, by norm_num, by norm_num⟩
private theorem exists_467 (he : Even 467) : ∃ p : ℕ, p.Prime ∧ p ≤ 467 ∧ (467 - p) ^ 2 < 4 * 467 :=
  absurd he (by decide)
private theorem exists_468 (he : Even 468) : ∃ p : ℕ, p.Prime ∧ p ≤ 468 ∧ (468 - p) ^ 2 < 4 * 468 :=
  ⟨467, by norm_num, by norm_num, by norm_num⟩
private theorem exists_469 (he : Even 469) : ∃ p : ℕ, p.Prime ∧ p ≤ 469 ∧ (469 - p) ^ 2 < 4 * 469 :=
  absurd he (by decide)
private theorem exists_470 (he : Even 470) : ∃ p : ℕ, p.Prime ∧ p ≤ 470 ∧ (470 - p) ^ 2 < 4 * 470 :=
  ⟨467, by norm_num, by norm_num, by norm_num⟩
private theorem exists_471 (he : Even 471) : ∃ p : ℕ, p.Prime ∧ p ≤ 471 ∧ (471 - p) ^ 2 < 4 * 471 :=
  absurd he (by decide)
private theorem exists_472 (he : Even 472) : ∃ p : ℕ, p.Prime ∧ p ≤ 472 ∧ (472 - p) ^ 2 < 4 * 472 :=
  ⟨467, by norm_num, by norm_num, by norm_num⟩
private theorem exists_473 (he : Even 473) : ∃ p : ℕ, p.Prime ∧ p ≤ 473 ∧ (473 - p) ^ 2 < 4 * 473 :=
  absurd he (by decide)
private theorem exists_474 (he : Even 474) : ∃ p : ℕ, p.Prime ∧ p ≤ 474 ∧ (474 - p) ^ 2 < 4 * 474 :=
  ⟨467, by norm_num, by norm_num, by norm_num⟩
private theorem exists_475 (he : Even 475) : ∃ p : ℕ, p.Prime ∧ p ≤ 475 ∧ (475 - p) ^ 2 < 4 * 475 :=
  absurd he (by decide)
private theorem exists_476 (he : Even 476) : ∃ p : ℕ, p.Prime ∧ p ≤ 476 ∧ (476 - p) ^ 2 < 4 * 476 :=
  ⟨467, by norm_num, by norm_num, by norm_num⟩
private theorem exists_477 (he : Even 477) : ∃ p : ℕ, p.Prime ∧ p ≤ 477 ∧ (477 - p) ^ 2 < 4 * 477 :=
  absurd he (by decide)
private theorem exists_478 (he : Even 478) : ∃ p : ℕ, p.Prime ∧ p ≤ 478 ∧ (478 - p) ^ 2 < 4 * 478 :=
  ⟨467, by norm_num, by norm_num, by norm_num⟩
private theorem exists_479 (he : Even 479) : ∃ p : ℕ, p.Prime ∧ p ≤ 479 ∧ (479 - p) ^ 2 < 4 * 479 :=
  absurd he (by decide)
private theorem exists_480 (he : Even 480) : ∃ p : ℕ, p.Prime ∧ p ≤ 480 ∧ (480 - p) ^ 2 < 4 * 480 :=
  ⟨479, by norm_num, by norm_num, by norm_num⟩
private theorem exists_481 (he : Even 481) : ∃ p : ℕ, p.Prime ∧ p ≤ 481 ∧ (481 - p) ^ 2 < 4 * 481 :=
  absurd he (by decide)
private theorem exists_482 (he : Even 482) : ∃ p : ℕ, p.Prime ∧ p ≤ 482 ∧ (482 - p) ^ 2 < 4 * 482 :=
  ⟨479, by norm_num, by norm_num, by norm_num⟩
private theorem exists_483 (he : Even 483) : ∃ p : ℕ, p.Prime ∧ p ≤ 483 ∧ (483 - p) ^ 2 < 4 * 483 :=
  absurd he (by decide)
private theorem exists_484 (he : Even 484) : ∃ p : ℕ, p.Prime ∧ p ≤ 484 ∧ (484 - p) ^ 2 < 4 * 484 :=
  ⟨479, by norm_num, by norm_num, by norm_num⟩
private theorem exists_485 (he : Even 485) : ∃ p : ℕ, p.Prime ∧ p ≤ 485 ∧ (485 - p) ^ 2 < 4 * 485 :=
  absurd he (by decide)
private theorem exists_486 (he : Even 486) : ∃ p : ℕ, p.Prime ∧ p ≤ 486 ∧ (486 - p) ^ 2 < 4 * 486 :=
  ⟨479, by norm_num, by norm_num, by norm_num⟩
private theorem exists_487 (he : Even 487) : ∃ p : ℕ, p.Prime ∧ p ≤ 487 ∧ (487 - p) ^ 2 < 4 * 487 :=
  absurd he (by decide)
private theorem exists_488 (he : Even 488) : ∃ p : ℕ, p.Prime ∧ p ≤ 488 ∧ (488 - p) ^ 2 < 4 * 488 :=
  ⟨487, by norm_num, by norm_num, by norm_num⟩
private theorem exists_489 (he : Even 489) : ∃ p : ℕ, p.Prime ∧ p ≤ 489 ∧ (489 - p) ^ 2 < 4 * 489 :=
  absurd he (by decide)
private theorem exists_490 (he : Even 490) : ∃ p : ℕ, p.Prime ∧ p ≤ 490 ∧ (490 - p) ^ 2 < 4 * 490 :=
  ⟨487, by norm_num, by norm_num, by norm_num⟩
private theorem exists_491 (he : Even 491) : ∃ p : ℕ, p.Prime ∧ p ≤ 491 ∧ (491 - p) ^ 2 < 4 * 491 :=
  absurd he (by decide)
private theorem exists_492 (he : Even 492) : ∃ p : ℕ, p.Prime ∧ p ≤ 492 ∧ (492 - p) ^ 2 < 4 * 492 :=
  ⟨491, by norm_num, by norm_num, by norm_num⟩
private theorem exists_493 (he : Even 493) : ∃ p : ℕ, p.Prime ∧ p ≤ 493 ∧ (493 - p) ^ 2 < 4 * 493 :=
  absurd he (by decide)
private theorem exists_494 (he : Even 494) : ∃ p : ℕ, p.Prime ∧ p ≤ 494 ∧ (494 - p) ^ 2 < 4 * 494 :=
  ⟨491, by norm_num, by norm_num, by norm_num⟩
private theorem exists_495 (he : Even 495) : ∃ p : ℕ, p.Prime ∧ p ≤ 495 ∧ (495 - p) ^ 2 < 4 * 495 :=
  absurd he (by decide)
private theorem exists_496 (he : Even 496) : ∃ p : ℕ, p.Prime ∧ p ≤ 496 ∧ (496 - p) ^ 2 < 4 * 496 :=
  ⟨491, by norm_num, by norm_num, by norm_num⟩
private theorem exists_497 (he : Even 497) : ∃ p : ℕ, p.Prime ∧ p ≤ 497 ∧ (497 - p) ^ 2 < 4 * 497 :=
  absurd he (by decide)
private theorem exists_498 (he : Even 498) : ∃ p : ℕ, p.Prime ∧ p ≤ 498 ∧ (498 - p) ^ 2 < 4 * 498 :=
  ⟨491, by norm_num, by norm_num, by norm_num⟩
private theorem exists_499 (he : Even 499) : ∃ p : ℕ, p.Prime ∧ p ≤ 499 ∧ (499 - p) ^ 2 < 4 * 499 :=
  absurd he (by decide)
private theorem exists_500 (he : Even 500) : ∃ p : ℕ, p.Prime ∧ p ≤ 500 ∧ (500 - p) ^ 2 < 4 * 500 :=
  ⟨499, by norm_num, by norm_num, by norm_num⟩
private theorem exists_501 (he : Even 501) : ∃ p : ℕ, p.Prime ∧ p ≤ 501 ∧ (501 - p) ^ 2 < 4 * 501 :=
  absurd he (by decide)
private theorem exists_502 (he : Even 502) : ∃ p : ℕ, p.Prime ∧ p ≤ 502 ∧ (502 - p) ^ 2 < 4 * 502 :=
  ⟨499, by norm_num, by norm_num, by norm_num⟩
private theorem exists_503 (he : Even 503) : ∃ p : ℕ, p.Prime ∧ p ≤ 503 ∧ (503 - p) ^ 2 < 4 * 503 :=
  absurd he (by decide)
private theorem exists_504 (he : Even 504) : ∃ p : ℕ, p.Prime ∧ p ≤ 504 ∧ (504 - p) ^ 2 < 4 * 504 :=
  ⟨503, by norm_num, by norm_num, by norm_num⟩
private theorem exists_505 (he : Even 505) : ∃ p : ℕ, p.Prime ∧ p ≤ 505 ∧ (505 - p) ^ 2 < 4 * 505 :=
  absurd he (by decide)
private theorem exists_506 (he : Even 506) : ∃ p : ℕ, p.Prime ∧ p ≤ 506 ∧ (506 - p) ^ 2 < 4 * 506 :=
  ⟨503, by norm_num, by norm_num, by norm_num⟩
private theorem exists_507 (he : Even 507) : ∃ p : ℕ, p.Prime ∧ p ≤ 507 ∧ (507 - p) ^ 2 < 4 * 507 :=
  absurd he (by decide)
private theorem exists_508 (he : Even 508) : ∃ p : ℕ, p.Prime ∧ p ≤ 508 ∧ (508 - p) ^ 2 < 4 * 508 :=
  ⟨503, by norm_num, by norm_num, by norm_num⟩
private theorem exists_509 (he : Even 509) : ∃ p : ℕ, p.Prime ∧ p ≤ 509 ∧ (509 - p) ^ 2 < 4 * 509 :=
  absurd he (by decide)
private theorem exists_510 (he : Even 510) : ∃ p : ℕ, p.Prime ∧ p ≤ 510 ∧ (510 - p) ^ 2 < 4 * 510 :=
  ⟨509, by norm_num, by norm_num, by norm_num⟩
private theorem exists_511 (he : Even 511) : ∃ p : ℕ, p.Prime ∧ p ≤ 511 ∧ (511 - p) ^ 2 < 4 * 511 :=
  absurd he (by decide)
private theorem exists_512 (he : Even 512) : ∃ p : ℕ, p.Prime ∧ p ≤ 512 ∧ (512 - p) ^ 2 < 4 * 512 :=
  ⟨509, by norm_num, by norm_num, by norm_num⟩
private theorem exists_513 (he : Even 513) : ∃ p : ℕ, p.Prime ∧ p ≤ 513 ∧ (513 - p) ^ 2 < 4 * 513 :=
  absurd he (by decide)
private theorem exists_514 (he : Even 514) : ∃ p : ℕ, p.Prime ∧ p ≤ 514 ∧ (514 - p) ^ 2 < 4 * 514 :=
  ⟨509, by norm_num, by norm_num, by norm_num⟩
private theorem exists_515 (he : Even 515) : ∃ p : ℕ, p.Prime ∧ p ≤ 515 ∧ (515 - p) ^ 2 < 4 * 515 :=
  absurd he (by decide)
private theorem exists_516 (he : Even 516) : ∃ p : ℕ, p.Prime ∧ p ≤ 516 ∧ (516 - p) ^ 2 < 4 * 516 :=
  ⟨509, by norm_num, by norm_num, by norm_num⟩
private theorem exists_517 (he : Even 517) : ∃ p : ℕ, p.Prime ∧ p ≤ 517 ∧ (517 - p) ^ 2 < 4 * 517 :=
  absurd he (by decide)
private theorem exists_518 (he : Even 518) : ∃ p : ℕ, p.Prime ∧ p ≤ 518 ∧ (518 - p) ^ 2 < 4 * 518 :=
  ⟨509, by norm_num, by norm_num, by norm_num⟩
private theorem exists_519 (he : Even 519) : ∃ p : ℕ, p.Prime ∧ p ≤ 519 ∧ (519 - p) ^ 2 < 4 * 519 :=
  absurd he (by decide)
private theorem exists_520 (he : Even 520) : ∃ p : ℕ, p.Prime ∧ p ≤ 520 ∧ (520 - p) ^ 2 < 4 * 520 :=
  ⟨509, by norm_num, by norm_num, by norm_num⟩
private theorem exists_521 (he : Even 521) : ∃ p : ℕ, p.Prime ∧ p ≤ 521 ∧ (521 - p) ^ 2 < 4 * 521 :=
  absurd he (by decide)
private theorem exists_522 (he : Even 522) : ∃ p : ℕ, p.Prime ∧ p ≤ 522 ∧ (522 - p) ^ 2 < 4 * 522 :=
  ⟨521, by norm_num, by norm_num, by norm_num⟩
private theorem exists_523 (he : Even 523) : ∃ p : ℕ, p.Prime ∧ p ≤ 523 ∧ (523 - p) ^ 2 < 4 * 523 :=
  absurd he (by decide)
private theorem exists_524 (he : Even 524) : ∃ p : ℕ, p.Prime ∧ p ≤ 524 ∧ (524 - p) ^ 2 < 4 * 524 :=
  ⟨523, by norm_num, by norm_num, by norm_num⟩
private theorem exists_525 (he : Even 525) : ∃ p : ℕ, p.Prime ∧ p ≤ 525 ∧ (525 - p) ^ 2 < 4 * 525 :=
  absurd he (by decide)
private theorem exists_526 (he : Even 526) : ∃ p : ℕ, p.Prime ∧ p ≤ 526 ∧ (526 - p) ^ 2 < 4 * 526 :=
  ⟨523, by norm_num, by norm_num, by norm_num⟩
private theorem exists_527 (he : Even 527) : ∃ p : ℕ, p.Prime ∧ p ≤ 527 ∧ (527 - p) ^ 2 < 4 * 527 :=
  absurd he (by decide)
private theorem exists_528 (he : Even 528) : ∃ p : ℕ, p.Prime ∧ p ≤ 528 ∧ (528 - p) ^ 2 < 4 * 528 :=
  ⟨523, by norm_num, by norm_num, by norm_num⟩
private theorem exists_529 (he : Even 529) : ∃ p : ℕ, p.Prime ∧ p ≤ 529 ∧ (529 - p) ^ 2 < 4 * 529 :=
  absurd he (by decide)
private theorem exists_530 (he : Even 530) : ∃ p : ℕ, p.Prime ∧ p ≤ 530 ∧ (530 - p) ^ 2 < 4 * 530 :=
  ⟨523, by norm_num, by norm_num, by norm_num⟩
private theorem exists_531 (he : Even 531) : ∃ p : ℕ, p.Prime ∧ p ≤ 531 ∧ (531 - p) ^ 2 < 4 * 531 :=
  absurd he (by decide)
private theorem exists_532 (he : Even 532) : ∃ p : ℕ, p.Prime ∧ p ≤ 532 ∧ (532 - p) ^ 2 < 4 * 532 :=
  ⟨523, by norm_num, by norm_num, by norm_num⟩
private theorem exists_533 (he : Even 533) : ∃ p : ℕ, p.Prime ∧ p ≤ 533 ∧ (533 - p) ^ 2 < 4 * 533 :=
  absurd he (by decide)
private theorem exists_534 (he : Even 534) : ∃ p : ℕ, p.Prime ∧ p ≤ 534 ∧ (534 - p) ^ 2 < 4 * 534 :=
  ⟨523, by norm_num, by norm_num, by norm_num⟩
private theorem exists_535 (he : Even 535) : ∃ p : ℕ, p.Prime ∧ p ≤ 535 ∧ (535 - p) ^ 2 < 4 * 535 :=
  absurd he (by decide)
private theorem exists_536 (he : Even 536) : ∃ p : ℕ, p.Prime ∧ p ≤ 536 ∧ (536 - p) ^ 2 < 4 * 536 :=
  ⟨523, by norm_num, by norm_num, by norm_num⟩
private theorem exists_537 (he : Even 537) : ∃ p : ℕ, p.Prime ∧ p ≤ 537 ∧ (537 - p) ^ 2 < 4 * 537 :=
  absurd he (by decide)
private theorem exists_538 (he : Even 538) : ∃ p : ℕ, p.Prime ∧ p ≤ 538 ∧ (538 - p) ^ 2 < 4 * 538 :=
  ⟨523, by norm_num, by norm_num, by norm_num⟩
private theorem exists_539 (he : Even 539) : ∃ p : ℕ, p.Prime ∧ p ≤ 539 ∧ (539 - p) ^ 2 < 4 * 539 :=
  absurd he (by decide)
private theorem exists_540 (he : Even 540) : ∃ p : ℕ, p.Prime ∧ p ≤ 540 ∧ (540 - p) ^ 2 < 4 * 540 :=
  ⟨523, by norm_num, by norm_num, by norm_num⟩
private theorem exists_541 (he : Even 541) : ∃ p : ℕ, p.Prime ∧ p ≤ 541 ∧ (541 - p) ^ 2 < 4 * 541 :=
  absurd he (by decide)
private theorem exists_542 (he : Even 542) : ∃ p : ℕ, p.Prime ∧ p ≤ 542 ∧ (542 - p) ^ 2 < 4 * 542 :=
  ⟨541, by norm_num, by norm_num, by norm_num⟩
private theorem exists_543 (he : Even 543) : ∃ p : ℕ, p.Prime ∧ p ≤ 543 ∧ (543 - p) ^ 2 < 4 * 543 :=
  absurd he (by decide)
private theorem exists_544 (he : Even 544) : ∃ p : ℕ, p.Prime ∧ p ≤ 544 ∧ (544 - p) ^ 2 < 4 * 544 :=
  ⟨541, by norm_num, by norm_num, by norm_num⟩
private theorem exists_545 (he : Even 545) : ∃ p : ℕ, p.Prime ∧ p ≤ 545 ∧ (545 - p) ^ 2 < 4 * 545 :=
  absurd he (by decide)
private theorem exists_546 (he : Even 546) : ∃ p : ℕ, p.Prime ∧ p ≤ 546 ∧ (546 - p) ^ 2 < 4 * 546 :=
  ⟨541, by norm_num, by norm_num, by norm_num⟩
private theorem exists_547 (he : Even 547) : ∃ p : ℕ, p.Prime ∧ p ≤ 547 ∧ (547 - p) ^ 2 < 4 * 547 :=
  absurd he (by decide)
private theorem exists_548 (he : Even 548) : ∃ p : ℕ, p.Prime ∧ p ≤ 548 ∧ (548 - p) ^ 2 < 4 * 548 :=
  ⟨547, by norm_num, by norm_num, by norm_num⟩
private theorem exists_549 (he : Even 549) : ∃ p : ℕ, p.Prime ∧ p ≤ 549 ∧ (549 - p) ^ 2 < 4 * 549 :=
  absurd he (by decide)
private theorem exists_550 (he : Even 550) : ∃ p : ℕ, p.Prime ∧ p ≤ 550 ∧ (550 - p) ^ 2 < 4 * 550 :=
  ⟨547, by norm_num, by norm_num, by norm_num⟩
private theorem exists_551 (he : Even 551) : ∃ p : ℕ, p.Prime ∧ p ≤ 551 ∧ (551 - p) ^ 2 < 4 * 551 :=
  absurd he (by decide)
private theorem exists_552 (he : Even 552) : ∃ p : ℕ, p.Prime ∧ p ≤ 552 ∧ (552 - p) ^ 2 < 4 * 552 :=
  ⟨547, by norm_num, by norm_num, by norm_num⟩
private theorem exists_553 (he : Even 553) : ∃ p : ℕ, p.Prime ∧ p ≤ 553 ∧ (553 - p) ^ 2 < 4 * 553 :=
  absurd he (by decide)
private theorem exists_554 (he : Even 554) : ∃ p : ℕ, p.Prime ∧ p ≤ 554 ∧ (554 - p) ^ 2 < 4 * 554 :=
  ⟨547, by norm_num, by norm_num, by norm_num⟩
private theorem exists_555 (he : Even 555) : ∃ p : ℕ, p.Prime ∧ p ≤ 555 ∧ (555 - p) ^ 2 < 4 * 555 :=
  absurd he (by decide)
private theorem exists_556 (he : Even 556) : ∃ p : ℕ, p.Prime ∧ p ≤ 556 ∧ (556 - p) ^ 2 < 4 * 556 :=
  ⟨547, by norm_num, by norm_num, by norm_num⟩
private theorem exists_557 (he : Even 557) : ∃ p : ℕ, p.Prime ∧ p ≤ 557 ∧ (557 - p) ^ 2 < 4 * 557 :=
  absurd he (by decide)
private theorem exists_558 (he : Even 558) : ∃ p : ℕ, p.Prime ∧ p ≤ 558 ∧ (558 - p) ^ 2 < 4 * 558 :=
  ⟨557, by norm_num, by norm_num, by norm_num⟩
private theorem exists_559 (he : Even 559) : ∃ p : ℕ, p.Prime ∧ p ≤ 559 ∧ (559 - p) ^ 2 < 4 * 559 :=
  absurd he (by decide)
private theorem exists_560 (he : Even 560) : ∃ p : ℕ, p.Prime ∧ p ≤ 560 ∧ (560 - p) ^ 2 < 4 * 560 :=
  ⟨557, by norm_num, by norm_num, by norm_num⟩
private theorem exists_561 (he : Even 561) : ∃ p : ℕ, p.Prime ∧ p ≤ 561 ∧ (561 - p) ^ 2 < 4 * 561 :=
  absurd he (by decide)
private theorem exists_562 (he : Even 562) : ∃ p : ℕ, p.Prime ∧ p ≤ 562 ∧ (562 - p) ^ 2 < 4 * 562 :=
  ⟨557, by norm_num, by norm_num, by norm_num⟩
private theorem exists_563 (he : Even 563) : ∃ p : ℕ, p.Prime ∧ p ≤ 563 ∧ (563 - p) ^ 2 < 4 * 563 :=
  absurd he (by decide)
private theorem exists_564 (he : Even 564) : ∃ p : ℕ, p.Prime ∧ p ≤ 564 ∧ (564 - p) ^ 2 < 4 * 564 :=
  ⟨563, by norm_num, by norm_num, by norm_num⟩
private theorem exists_565 (he : Even 565) : ∃ p : ℕ, p.Prime ∧ p ≤ 565 ∧ (565 - p) ^ 2 < 4 * 565 :=
  absurd he (by decide)
private theorem exists_566 (he : Even 566) : ∃ p : ℕ, p.Prime ∧ p ≤ 566 ∧ (566 - p) ^ 2 < 4 * 566 :=
  ⟨563, by norm_num, by norm_num, by norm_num⟩
private theorem exists_567 (he : Even 567) : ∃ p : ℕ, p.Prime ∧ p ≤ 567 ∧ (567 - p) ^ 2 < 4 * 567 :=
  absurd he (by decide)
private theorem exists_568 (he : Even 568) : ∃ p : ℕ, p.Prime ∧ p ≤ 568 ∧ (568 - p) ^ 2 < 4 * 568 :=
  ⟨563, by norm_num, by norm_num, by norm_num⟩
private theorem exists_569 (he : Even 569) : ∃ p : ℕ, p.Prime ∧ p ≤ 569 ∧ (569 - p) ^ 2 < 4 * 569 :=
  absurd he (by decide)
private theorem exists_570 (he : Even 570) : ∃ p : ℕ, p.Prime ∧ p ≤ 570 ∧ (570 - p) ^ 2 < 4 * 570 :=
  ⟨569, by norm_num, by norm_num, by norm_num⟩
private theorem exists_571 (he : Even 571) : ∃ p : ℕ, p.Prime ∧ p ≤ 571 ∧ (571 - p) ^ 2 < 4 * 571 :=
  absurd he (by decide)
private theorem exists_572 (he : Even 572) : ∃ p : ℕ, p.Prime ∧ p ≤ 572 ∧ (572 - p) ^ 2 < 4 * 572 :=
  ⟨571, by norm_num, by norm_num, by norm_num⟩
private theorem exists_573 (he : Even 573) : ∃ p : ℕ, p.Prime ∧ p ≤ 573 ∧ (573 - p) ^ 2 < 4 * 573 :=
  absurd he (by decide)
private theorem exists_574 (he : Even 574) : ∃ p : ℕ, p.Prime ∧ p ≤ 574 ∧ (574 - p) ^ 2 < 4 * 574 :=
  ⟨571, by norm_num, by norm_num, by norm_num⟩
private theorem exists_575 (he : Even 575) : ∃ p : ℕ, p.Prime ∧ p ≤ 575 ∧ (575 - p) ^ 2 < 4 * 575 :=
  absurd he (by decide)
private theorem exists_576 (he : Even 576) : ∃ p : ℕ, p.Prime ∧ p ≤ 576 ∧ (576 - p) ^ 2 < 4 * 576 :=
  ⟨571, by norm_num, by norm_num, by norm_num⟩
private theorem exists_577 (he : Even 577) : ∃ p : ℕ, p.Prime ∧ p ≤ 577 ∧ (577 - p) ^ 2 < 4 * 577 :=
  absurd he (by decide)
private theorem exists_578 (he : Even 578) : ∃ p : ℕ, p.Prime ∧ p ≤ 578 ∧ (578 - p) ^ 2 < 4 * 578 :=
  ⟨577, by norm_num, by norm_num, by norm_num⟩
private theorem exists_579 (he : Even 579) : ∃ p : ℕ, p.Prime ∧ p ≤ 579 ∧ (579 - p) ^ 2 < 4 * 579 :=
  absurd he (by decide)
private theorem exists_580 (he : Even 580) : ∃ p : ℕ, p.Prime ∧ p ≤ 580 ∧ (580 - p) ^ 2 < 4 * 580 :=
  ⟨577, by norm_num, by norm_num, by norm_num⟩
private theorem exists_581 (he : Even 581) : ∃ p : ℕ, p.Prime ∧ p ≤ 581 ∧ (581 - p) ^ 2 < 4 * 581 :=
  absurd he (by decide)
private theorem exists_582 (he : Even 582) : ∃ p : ℕ, p.Prime ∧ p ≤ 582 ∧ (582 - p) ^ 2 < 4 * 582 :=
  ⟨577, by norm_num, by norm_num, by norm_num⟩
private theorem exists_583 (he : Even 583) : ∃ p : ℕ, p.Prime ∧ p ≤ 583 ∧ (583 - p) ^ 2 < 4 * 583 :=
  absurd he (by decide)
private theorem exists_584 (he : Even 584) : ∃ p : ℕ, p.Prime ∧ p ≤ 584 ∧ (584 - p) ^ 2 < 4 * 584 :=
  ⟨577, by norm_num, by norm_num, by norm_num⟩
private theorem exists_585 (he : Even 585) : ∃ p : ℕ, p.Prime ∧ p ≤ 585 ∧ (585 - p) ^ 2 < 4 * 585 :=
  absurd he (by decide)
private theorem exists_586 (he : Even 586) : ∃ p : ℕ, p.Prime ∧ p ≤ 586 ∧ (586 - p) ^ 2 < 4 * 586 :=
  ⟨577, by norm_num, by norm_num, by norm_num⟩
private theorem exists_587 (he : Even 587) : ∃ p : ℕ, p.Prime ∧ p ≤ 587 ∧ (587 - p) ^ 2 < 4 * 587 :=
  absurd he (by decide)
private theorem exists_588 (he : Even 588) : ∃ p : ℕ, p.Prime ∧ p ≤ 588 ∧ (588 - p) ^ 2 < 4 * 588 :=
  ⟨587, by norm_num, by norm_num, by norm_num⟩
private theorem exists_589 (he : Even 589) : ∃ p : ℕ, p.Prime ∧ p ≤ 589 ∧ (589 - p) ^ 2 < 4 * 589 :=
  absurd he (by decide)
private theorem exists_590 (he : Even 590) : ∃ p : ℕ, p.Prime ∧ p ≤ 590 ∧ (590 - p) ^ 2 < 4 * 590 :=
  ⟨587, by norm_num, by norm_num, by norm_num⟩
private theorem exists_591 (he : Even 591) : ∃ p : ℕ, p.Prime ∧ p ≤ 591 ∧ (591 - p) ^ 2 < 4 * 591 :=
  absurd he (by decide)
private theorem exists_592 (he : Even 592) : ∃ p : ℕ, p.Prime ∧ p ≤ 592 ∧ (592 - p) ^ 2 < 4 * 592 :=
  ⟨587, by norm_num, by norm_num, by norm_num⟩
private theorem exists_593 (he : Even 593) : ∃ p : ℕ, p.Prime ∧ p ≤ 593 ∧ (593 - p) ^ 2 < 4 * 593 :=
  absurd he (by decide)
private theorem exists_594 (he : Even 594) : ∃ p : ℕ, p.Prime ∧ p ≤ 594 ∧ (594 - p) ^ 2 < 4 * 594 :=
  ⟨593, by norm_num, by norm_num, by norm_num⟩
private theorem exists_595 (he : Even 595) : ∃ p : ℕ, p.Prime ∧ p ≤ 595 ∧ (595 - p) ^ 2 < 4 * 595 :=
  absurd he (by decide)
private theorem exists_596 (he : Even 596) : ∃ p : ℕ, p.Prime ∧ p ≤ 596 ∧ (596 - p) ^ 2 < 4 * 596 :=
  ⟨593, by norm_num, by norm_num, by norm_num⟩
private theorem exists_597 (he : Even 597) : ∃ p : ℕ, p.Prime ∧ p ≤ 597 ∧ (597 - p) ^ 2 < 4 * 597 :=
  absurd he (by decide)
private theorem exists_598 (he : Even 598) : ∃ p : ℕ, p.Prime ∧ p ≤ 598 ∧ (598 - p) ^ 2 < 4 * 598 :=
  ⟨593, by norm_num, by norm_num, by norm_num⟩
private theorem exists_599 (he : Even 599) : ∃ p : ℕ, p.Prime ∧ p ≤ 599 ∧ (599 - p) ^ 2 < 4 * 599 :=
  absurd he (by decide)
private theorem exists_600 (he : Even 600) : ∃ p : ℕ, p.Prime ∧ p ≤ 600 ∧ (600 - p) ^ 2 < 4 * 600 :=
  ⟨599, by norm_num, by norm_num, by norm_num⟩
private theorem exists_601 (he : Even 601) : ∃ p : ℕ, p.Prime ∧ p ≤ 601 ∧ (601 - p) ^ 2 < 4 * 601 :=
  absurd he (by decide)
private theorem exists_602 (he : Even 602) : ∃ p : ℕ, p.Prime ∧ p ≤ 602 ∧ (602 - p) ^ 2 < 4 * 602 :=
  ⟨601, by norm_num, by norm_num, by norm_num⟩
private theorem exists_603 (he : Even 603) : ∃ p : ℕ, p.Prime ∧ p ≤ 603 ∧ (603 - p) ^ 2 < 4 * 603 :=
  absurd he (by decide)

private theorem block_454_478 (n : ℕ) (hlo : 454 ≤ n) (hhi : n ≤ 478) (h0 : Even n) :
    ∃ p : ℕ, p.Prime ∧ p ≤ n ∧ (n - p) ^ 2 < 4 * n := by
  interval_cases n
  · exact exists_454 h0
  · exact exists_455 h0
  · exact exists_456 h0
  · exact exists_457 h0
  · exact exists_458 h0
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
private theorem block_479_503 (n : ℕ) (hlo : 479 ≤ n) (hhi : n ≤ 503) (h0 : Even n) :
    ∃ p : ℕ, p.Prime ∧ p ≤ n ∧ (n - p) ^ 2 < 4 * n := by
  interval_cases n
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
  · exact exists_496 h0
  · exact exists_497 h0
  · exact exists_498 h0
  · exact exists_499 h0
  · exact exists_500 h0
  · exact exists_501 h0
  · exact exists_502 h0
  · exact exists_503 h0
private theorem block_504_528 (n : ℕ) (hlo : 504 ≤ n) (hhi : n ≤ 528) (h0 : Even n) :
    ∃ p : ℕ, p.Prime ∧ p ≤ n ∧ (n - p) ^ 2 < 4 * n := by
  interval_cases n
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
  · exact exists_521 h0
  · exact exists_522 h0
  · exact exists_523 h0
  · exact exists_524 h0
  · exact exists_525 h0
  · exact exists_526 h0
  · exact exists_527 h0
  · exact exists_528 h0
private theorem block_529_553 (n : ℕ) (hlo : 529 ≤ n) (hhi : n ≤ 553) (h0 : Even n) :
    ∃ p : ℕ, p.Prime ∧ p ≤ n ∧ (n - p) ^ 2 < 4 * n := by
  interval_cases n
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
  · exact exists_546 h0
  · exact exists_547 h0
  · exact exists_548 h0
  · exact exists_549 h0
  · exact exists_550 h0
  · exact exists_551 h0
  · exact exists_552 h0
  · exact exists_553 h0
private theorem block_554_578 (n : ℕ) (hlo : 554 ≤ n) (hhi : n ≤ 578) (h0 : Even n) :
    ∃ p : ℕ, p.Prime ∧ p ≤ n ∧ (n - p) ^ 2 < 4 * n := by
  interval_cases n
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
  · exact exists_571 h0
  · exact exists_572 h0
  · exact exists_573 h0
  · exact exists_574 h0
  · exact exists_575 h0
  · exact exists_576 h0
  · exact exists_577 h0
  · exact exists_578 h0
private theorem block_579_603 (n : ℕ) (hlo : 579 ≤ n) (hhi : n ≤ 603) (h0 : Even n) :
    ∃ p : ℕ, p.Prime ∧ p ≤ n ∧ (n - p) ^ 2 < 4 * n := by
  interval_cases n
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
  · exact exists_596 h0
  · exact exists_597 h0
  · exact exists_598 h0
  · exact exists_599 h0
  · exact exists_600 h0
  · exact exists_601 h0
  · exact exists_602 h0
  · exact exists_603 h0

private theorem of_range (n : ℕ) (hlo : 454 ≤ n) (hN : n ≤ 603) (h0 : Even n) :
    ∃ p : ℕ, p.Prime ∧ p ≤ n ∧ (n - p) ^ 2 < 4 * n := by
  rcases Nat.lt_or_ge n 479 with h479 | h479
  · exact block_454_478 n hlo (Nat.lt_succ_iff.mp h479) h0
  rcases Nat.lt_or_ge n 504 with h504 | h504
  · exact block_479_503 n h479 (Nat.lt_succ_iff.mp h504) h0
  rcases Nat.lt_or_ge n 529 with h529 | h529
  · exact block_504_528 n h504 (Nat.lt_succ_iff.mp h529) h0
  rcases Nat.lt_or_ge n 554 with h554 | h554
  · exact block_529_553 n h529 (Nat.lt_succ_iff.mp h554) h0
  rcases Nat.lt_or_ge n 579 with h579 | h579
  · exact block_554_578 n h554 (Nat.lt_succ_iff.mp h579) h0
  exact block_579_603 n h579 hN h0

def H1 : Prop := ∀ n : ℕ, 453 < n → n ≤ 603 → Even n → ∃ p : ℕ, p.Prime ∧ p ≤ n ∧ (n - p) ^ 2 < 4 * n

def H2 : Prop := ∀ n : ℕ, 603 < n → Even n → ∃ p : ℕ, p.Prime ∧ p ≤ n ∧ (n - p) ^ 2 < 4 * n

theorem H1_holds : H1 := by
  intro n hlo hhi h0
  have hl : 454 ≤ n := by omega
  exact of_range n hl hhi h0

theorem main : H1 → H2 → OMA.R_oeis_a189025_R1_H1_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 n hlo a0
  by_cases hle : n ≤ 603
  · exact h1 n hlo hle a0
  · exact h2 n (by omega) a0

end OMA.R_oeis_a189025_R1_H1_R1_H2_R1_H2_R1_H2_R1

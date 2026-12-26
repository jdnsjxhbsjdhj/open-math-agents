import OMAReductions.R_oeis_a387959_R1_H2_R1_H1_R1_H2_R1
import Mathlib

/-! Threshold split for H2 of oeis-a387959.R1.H2.R1.H1.R1.H2.R1 at r = 602 (cases in [453, 602]). -/

namespace OMA.R_oeis_a387959_R1_H2_R1_H1_R1_H2_R1_H2_R1

private theorem exists_453 (hp : Nat.Prime 453) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < q ∧ q < 2 * 453 ∧ p + q = 2 * 453 + 2 :=
  absurd hp (by norm_num)
private theorem exists_454 (hp : Nat.Prime 454) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < q ∧ q < 2 * 454 ∧ p + q = 2 * 454 + 2 :=
  absurd hp (by norm_num)
private theorem exists_455 (hp : Nat.Prime 455) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < q ∧ q < 2 * 455 ∧ p + q = 2 * 455 + 2 :=
  absurd hp (by norm_num)
private theorem exists_456 (hp : Nat.Prime 456) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < q ∧ q < 2 * 456 ∧ p + q = 2 * 456 + 2 :=
  absurd hp (by norm_num)
private theorem exists_457 (hp : Nat.Prime 457) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < q ∧ q < 2 * 457 ∧ p + q = 2 * 457 + 2 :=
  ⟨5, 911, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_458 (hp : Nat.Prime 458) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < q ∧ q < 2 * 458 ∧ p + q = 2 * 458 + 2 :=
  absurd hp (by norm_num)
private theorem exists_459 (hp : Nat.Prime 459) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < q ∧ q < 2 * 459 ∧ p + q = 2 * 459 + 2 :=
  absurd hp (by norm_num)
private theorem exists_460 (hp : Nat.Prime 460) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < q ∧ q < 2 * 460 ∧ p + q = 2 * 460 + 2 :=
  absurd hp (by norm_num)
private theorem exists_461 (hp : Nat.Prime 461) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < q ∧ q < 2 * 461 ∧ p + q = 2 * 461 + 2 :=
  ⟨5, 919, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_462 (hp : Nat.Prime 462) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < q ∧ q < 2 * 462 ∧ p + q = 2 * 462 + 2 :=
  absurd hp (by norm_num)
private theorem exists_463 (hp : Nat.Prime 463) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < q ∧ q < 2 * 463 ∧ p + q = 2 * 463 + 2 :=
  ⟨17, 911, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_464 (hp : Nat.Prime 464) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < q ∧ q < 2 * 464 ∧ p + q = 2 * 464 + 2 :=
  absurd hp (by norm_num)
private theorem exists_465 (hp : Nat.Prime 465) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < q ∧ q < 2 * 465 ∧ p + q = 2 * 465 + 2 :=
  absurd hp (by norm_num)
private theorem exists_466 (hp : Nat.Prime 466) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < q ∧ q < 2 * 466 ∧ p + q = 2 * 466 + 2 :=
  absurd hp (by norm_num)
private theorem exists_467 (hp : Nat.Prime 467) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < q ∧ q < 2 * 467 ∧ p + q = 2 * 467 + 2 :=
  ⟨7, 929, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_468 (hp : Nat.Prime 468) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < q ∧ q < 2 * 468 ∧ p + q = 2 * 468 + 2 :=
  absurd hp (by norm_num)
private theorem exists_469 (hp : Nat.Prime 469) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < q ∧ q < 2 * 469 ∧ p + q = 2 * 469 + 2 :=
  absurd hp (by norm_num)
private theorem exists_470 (hp : Nat.Prime 470) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < q ∧ q < 2 * 470 ∧ p + q = 2 * 470 + 2 :=
  absurd hp (by norm_num)
private theorem exists_471 (hp : Nat.Prime 471) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < q ∧ q < 2 * 471 ∧ p + q = 2 * 471 + 2 :=
  absurd hp (by norm_num)
private theorem exists_472 (hp : Nat.Prime 472) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < q ∧ q < 2 * 472 ∧ p + q = 2 * 472 + 2 :=
  absurd hp (by norm_num)
private theorem exists_473 (hp : Nat.Prime 473) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < q ∧ q < 2 * 473 ∧ p + q = 2 * 473 + 2 :=
  absurd hp (by norm_num)
private theorem exists_474 (hp : Nat.Prime 474) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < q ∧ q < 2 * 474 ∧ p + q = 2 * 474 + 2 :=
  absurd hp (by norm_num)
private theorem exists_475 (hp : Nat.Prime 475) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < q ∧ q < 2 * 475 ∧ p + q = 2 * 475 + 2 :=
  absurd hp (by norm_num)
private theorem exists_476 (hp : Nat.Prime 476) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < q ∧ q < 2 * 476 ∧ p + q = 2 * 476 + 2 :=
  absurd hp (by norm_num)
private theorem exists_477 (hp : Nat.Prime 477) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < q ∧ q < 2 * 477 ∧ p + q = 2 * 477 + 2 :=
  absurd hp (by norm_num)
private theorem exists_478 (hp : Nat.Prime 478) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < q ∧ q < 2 * 478 ∧ p + q = 2 * 478 + 2 :=
  absurd hp (by norm_num)
private theorem exists_479 (hp : Nat.Prime 479) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < q ∧ q < 2 * 479 ∧ p + q = 2 * 479 + 2 :=
  ⟨7, 953, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_480 (hp : Nat.Prime 480) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < q ∧ q < 2 * 480 ∧ p + q = 2 * 480 + 2 :=
  absurd hp (by norm_num)
private theorem exists_481 (hp : Nat.Prime 481) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < q ∧ q < 2 * 481 ∧ p + q = 2 * 481 + 2 :=
  absurd hp (by norm_num)
private theorem exists_482 (hp : Nat.Prime 482) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < q ∧ q < 2 * 482 ∧ p + q = 2 * 482 + 2 :=
  absurd hp (by norm_num)
private theorem exists_483 (hp : Nat.Prime 483) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < q ∧ q < 2 * 483 ∧ p + q = 2 * 483 + 2 :=
  absurd hp (by norm_num)
private theorem exists_484 (hp : Nat.Prime 484) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < q ∧ q < 2 * 484 ∧ p + q = 2 * 484 + 2 :=
  absurd hp (by norm_num)
private theorem exists_485 (hp : Nat.Prime 485) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < q ∧ q < 2 * 485 ∧ p + q = 2 * 485 + 2 :=
  absurd hp (by norm_num)
private theorem exists_486 (hp : Nat.Prime 486) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < q ∧ q < 2 * 486 ∧ p + q = 2 * 486 + 2 :=
  absurd hp (by norm_num)
private theorem exists_487 (hp : Nat.Prime 487) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < q ∧ q < 2 * 487 ∧ p + q = 2 * 487 + 2 :=
  ⟨5, 971, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_488 (hp : Nat.Prime 488) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < q ∧ q < 2 * 488 ∧ p + q = 2 * 488 + 2 :=
  absurd hp (by norm_num)
private theorem exists_489 (hp : Nat.Prime 489) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < q ∧ q < 2 * 489 ∧ p + q = 2 * 489 + 2 :=
  absurd hp (by norm_num)
private theorem exists_490 (hp : Nat.Prime 490) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < q ∧ q < 2 * 490 ∧ p + q = 2 * 490 + 2 :=
  absurd hp (by norm_num)
private theorem exists_491 (hp : Nat.Prime 491) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < q ∧ q < 2 * 491 ∧ p + q = 2 * 491 + 2 :=
  ⟨7, 977, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_492 (hp : Nat.Prime 492) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < q ∧ q < 2 * 492 ∧ p + q = 2 * 492 + 2 :=
  absurd hp (by norm_num)
private theorem exists_493 (hp : Nat.Prime 493) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < q ∧ q < 2 * 493 ∧ p + q = 2 * 493 + 2 :=
  absurd hp (by norm_num)
private theorem exists_494 (hp : Nat.Prime 494) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < q ∧ q < 2 * 494 ∧ p + q = 2 * 494 + 2 :=
  absurd hp (by norm_num)
private theorem exists_495 (hp : Nat.Prime 495) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < q ∧ q < 2 * 495 ∧ p + q = 2 * 495 + 2 :=
  absurd hp (by norm_num)
private theorem exists_496 (hp : Nat.Prime 496) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < q ∧ q < 2 * 496 ∧ p + q = 2 * 496 + 2 :=
  absurd hp (by norm_num)
private theorem exists_497 (hp : Nat.Prime 497) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < q ∧ q < 2 * 497 ∧ p + q = 2 * 497 + 2 :=
  absurd hp (by norm_num)
private theorem exists_498 (hp : Nat.Prime 498) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < q ∧ q < 2 * 498 ∧ p + q = 2 * 498 + 2 :=
  absurd hp (by norm_num)
private theorem exists_499 (hp : Nat.Prime 499) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < q ∧ q < 2 * 499 ∧ p + q = 2 * 499 + 2 :=
  ⟨3, 997, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_500 (hp : Nat.Prime 500) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < q ∧ q < 2 * 500 ∧ p + q = 2 * 500 + 2 :=
  absurd hp (by norm_num)
private theorem exists_501 (hp : Nat.Prime 501) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < q ∧ q < 2 * 501 ∧ p + q = 2 * 501 + 2 :=
  absurd hp (by norm_num)
private theorem exists_502 (hp : Nat.Prime 502) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < q ∧ q < 2 * 502 ∧ p + q = 2 * 502 + 2 :=
  absurd hp (by norm_num)
private theorem exists_503 (hp : Nat.Prime 503) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < q ∧ q < 2 * 503 ∧ p + q = 2 * 503 + 2 :=
  ⟨11, 997, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_504 (hp : Nat.Prime 504) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < q ∧ q < 2 * 504 ∧ p + q = 2 * 504 + 2 :=
  absurd hp (by norm_num)
private theorem exists_505 (hp : Nat.Prime 505) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < q ∧ q < 2 * 505 ∧ p + q = 2 * 505 + 2 :=
  absurd hp (by norm_num)
private theorem exists_506 (hp : Nat.Prime 506) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < q ∧ q < 2 * 506 ∧ p + q = 2 * 506 + 2 :=
  absurd hp (by norm_num)
private theorem exists_507 (hp : Nat.Prime 507) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < q ∧ q < 2 * 507 ∧ p + q = 2 * 507 + 2 :=
  absurd hp (by norm_num)
private theorem exists_508 (hp : Nat.Prime 508) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < q ∧ q < 2 * 508 ∧ p + q = 2 * 508 + 2 :=
  absurd hp (by norm_num)
private theorem exists_509 (hp : Nat.Prime 509) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < q ∧ q < 2 * 509 ∧ p + q = 2 * 509 + 2 :=
  ⟨7, 1013, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_510 (hp : Nat.Prime 510) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < q ∧ q < 2 * 510 ∧ p + q = 2 * 510 + 2 :=
  absurd hp (by norm_num)
private theorem exists_511 (hp : Nat.Prime 511) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < q ∧ q < 2 * 511 ∧ p + q = 2 * 511 + 2 :=
  absurd hp (by norm_num)
private theorem exists_512 (hp : Nat.Prime 512) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < q ∧ q < 2 * 512 ∧ p + q = 2 * 512 + 2 :=
  absurd hp (by norm_num)
private theorem exists_513 (hp : Nat.Prime 513) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < q ∧ q < 2 * 513 ∧ p + q = 2 * 513 + 2 :=
  absurd hp (by norm_num)
private theorem exists_514 (hp : Nat.Prime 514) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < q ∧ q < 2 * 514 ∧ p + q = 2 * 514 + 2 :=
  absurd hp (by norm_num)
private theorem exists_515 (hp : Nat.Prime 515) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < q ∧ q < 2 * 515 ∧ p + q = 2 * 515 + 2 :=
  absurd hp (by norm_num)
private theorem exists_516 (hp : Nat.Prime 516) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < q ∧ q < 2 * 516 ∧ p + q = 2 * 516 + 2 :=
  absurd hp (by norm_num)
private theorem exists_517 (hp : Nat.Prime 517) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < q ∧ q < 2 * 517 ∧ p + q = 2 * 517 + 2 :=
  absurd hp (by norm_num)
private theorem exists_518 (hp : Nat.Prime 518) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < q ∧ q < 2 * 518 ∧ p + q = 2 * 518 + 2 :=
  absurd hp (by norm_num)
private theorem exists_519 (hp : Nat.Prime 519) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < q ∧ q < 2 * 519 ∧ p + q = 2 * 519 + 2 :=
  absurd hp (by norm_num)
private theorem exists_520 (hp : Nat.Prime 520) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < q ∧ q < 2 * 520 ∧ p + q = 2 * 520 + 2 :=
  absurd hp (by norm_num)
private theorem exists_521 (hp : Nat.Prime 521) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < q ∧ q < 2 * 521 ∧ p + q = 2 * 521 + 2 :=
  ⟨5, 1039, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_522 (hp : Nat.Prime 522) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < q ∧ q < 2 * 522 ∧ p + q = 2 * 522 + 2 :=
  absurd hp (by norm_num)
private theorem exists_523 (hp : Nat.Prime 523) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < q ∧ q < 2 * 523 ∧ p + q = 2 * 523 + 2 :=
  ⟨17, 1031, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_524 (hp : Nat.Prime 524) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < q ∧ q < 2 * 524 ∧ p + q = 2 * 524 + 2 :=
  absurd hp (by norm_num)
private theorem exists_525 (hp : Nat.Prime 525) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < q ∧ q < 2 * 525 ∧ p + q = 2 * 525 + 2 :=
  absurd hp (by norm_num)
private theorem exists_526 (hp : Nat.Prime 526) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < q ∧ q < 2 * 526 ∧ p + q = 2 * 526 + 2 :=
  absurd hp (by norm_num)
private theorem exists_527 (hp : Nat.Prime 527) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < q ∧ q < 2 * 527 ∧ p + q = 2 * 527 + 2 :=
  absurd hp (by norm_num)
private theorem exists_528 (hp : Nat.Prime 528) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < q ∧ q < 2 * 528 ∧ p + q = 2 * 528 + 2 :=
  absurd hp (by norm_num)
private theorem exists_529 (hp : Nat.Prime 529) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < q ∧ q < 2 * 529 ∧ p + q = 2 * 529 + 2 :=
  absurd hp (by norm_num)
private theorem exists_530 (hp : Nat.Prime 530) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < q ∧ q < 2 * 530 ∧ p + q = 2 * 530 + 2 :=
  absurd hp (by norm_num)
private theorem exists_531 (hp : Nat.Prime 531) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < q ∧ q < 2 * 531 ∧ p + q = 2 * 531 + 2 :=
  absurd hp (by norm_num)
private theorem exists_532 (hp : Nat.Prime 532) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < q ∧ q < 2 * 532 ∧ p + q = 2 * 532 + 2 :=
  absurd hp (by norm_num)
private theorem exists_533 (hp : Nat.Prime 533) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < q ∧ q < 2 * 533 ∧ p + q = 2 * 533 + 2 :=
  absurd hp (by norm_num)
private theorem exists_534 (hp : Nat.Prime 534) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < q ∧ q < 2 * 534 ∧ p + q = 2 * 534 + 2 :=
  absurd hp (by norm_num)
private theorem exists_535 (hp : Nat.Prime 535) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < q ∧ q < 2 * 535 ∧ p + q = 2 * 535 + 2 :=
  absurd hp (by norm_num)
private theorem exists_536 (hp : Nat.Prime 536) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < q ∧ q < 2 * 536 ∧ p + q = 2 * 536 + 2 :=
  absurd hp (by norm_num)
private theorem exists_537 (hp : Nat.Prime 537) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < q ∧ q < 2 * 537 ∧ p + q = 2 * 537 + 2 :=
  absurd hp (by norm_num)
private theorem exists_538 (hp : Nat.Prime 538) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < q ∧ q < 2 * 538 ∧ p + q = 2 * 538 + 2 :=
  absurd hp (by norm_num)
private theorem exists_539 (hp : Nat.Prime 539) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < q ∧ q < 2 * 539 ∧ p + q = 2 * 539 + 2 :=
  absurd hp (by norm_num)
private theorem exists_540 (hp : Nat.Prime 540) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < q ∧ q < 2 * 540 ∧ p + q = 2 * 540 + 2 :=
  absurd hp (by norm_num)
private theorem exists_541 (hp : Nat.Prime 541) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < q ∧ q < 2 * 541 ∧ p + q = 2 * 541 + 2 :=
  ⟨23, 1061, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_542 (hp : Nat.Prime 542) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < q ∧ q < 2 * 542 ∧ p + q = 2 * 542 + 2 :=
  absurd hp (by norm_num)
private theorem exists_543 (hp : Nat.Prime 543) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < q ∧ q < 2 * 543 ∧ p + q = 2 * 543 + 2 :=
  absurd hp (by norm_num)
private theorem exists_544 (hp : Nat.Prime 544) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < q ∧ q < 2 * 544 ∧ p + q = 2 * 544 + 2 :=
  absurd hp (by norm_num)
private theorem exists_545 (hp : Nat.Prime 545) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < q ∧ q < 2 * 545 ∧ p + q = 2 * 545 + 2 :=
  absurd hp (by norm_num)
private theorem exists_546 (hp : Nat.Prime 546) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < q ∧ q < 2 * 546 ∧ p + q = 2 * 546 + 2 :=
  absurd hp (by norm_num)
private theorem exists_547 (hp : Nat.Prime 547) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < q ∧ q < 2 * 547 ∧ p + q = 2 * 547 + 2 :=
  ⟨3, 1093, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_548 (hp : Nat.Prime 548) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < q ∧ q < 2 * 548 ∧ p + q = 2 * 548 + 2 :=
  absurd hp (by norm_num)
private theorem exists_549 (hp : Nat.Prime 549) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < q ∧ q < 2 * 549 ∧ p + q = 2 * 549 + 2 :=
  absurd hp (by norm_num)
private theorem exists_550 (hp : Nat.Prime 550) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < q ∧ q < 2 * 550 ∧ p + q = 2 * 550 + 2 :=
  absurd hp (by norm_num)
private theorem exists_551 (hp : Nat.Prime 551) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < q ∧ q < 2 * 551 ∧ p + q = 2 * 551 + 2 :=
  absurd hp (by norm_num)
private theorem exists_552 (hp : Nat.Prime 552) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < q ∧ q < 2 * 552 ∧ p + q = 2 * 552 + 2 :=
  absurd hp (by norm_num)
private theorem exists_553 (hp : Nat.Prime 553) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < q ∧ q < 2 * 553 ∧ p + q = 2 * 553 + 2 :=
  absurd hp (by norm_num)
private theorem exists_554 (hp : Nat.Prime 554) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < q ∧ q < 2 * 554 ∧ p + q = 2 * 554 + 2 :=
  absurd hp (by norm_num)
private theorem exists_555 (hp : Nat.Prime 555) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < q ∧ q < 2 * 555 ∧ p + q = 2 * 555 + 2 :=
  absurd hp (by norm_num)
private theorem exists_556 (hp : Nat.Prime 556) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < q ∧ q < 2 * 556 ∧ p + q = 2 * 556 + 2 :=
  absurd hp (by norm_num)
private theorem exists_557 (hp : Nat.Prime 557) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < q ∧ q < 2 * 557 ∧ p + q = 2 * 557 + 2 :=
  ⟨7, 1109, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_558 (hp : Nat.Prime 558) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < q ∧ q < 2 * 558 ∧ p + q = 2 * 558 + 2 :=
  absurd hp (by norm_num)
private theorem exists_559 (hp : Nat.Prime 559) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < q ∧ q < 2 * 559 ∧ p + q = 2 * 559 + 2 :=
  absurd hp (by norm_num)
private theorem exists_560 (hp : Nat.Prime 560) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < q ∧ q < 2 * 560 ∧ p + q = 2 * 560 + 2 :=
  absurd hp (by norm_num)
private theorem exists_561 (hp : Nat.Prime 561) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < q ∧ q < 2 * 561 ∧ p + q = 2 * 561 + 2 :=
  absurd hp (by norm_num)
private theorem exists_562 (hp : Nat.Prime 562) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < q ∧ q < 2 * 562 ∧ p + q = 2 * 562 + 2 :=
  absurd hp (by norm_num)
private theorem exists_563 (hp : Nat.Prime 563) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < q ∧ q < 2 * 563 ∧ p + q = 2 * 563 + 2 :=
  ⟨5, 1123, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_564 (hp : Nat.Prime 564) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < q ∧ q < 2 * 564 ∧ p + q = 2 * 564 + 2 :=
  absurd hp (by norm_num)
private theorem exists_565 (hp : Nat.Prime 565) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < q ∧ q < 2 * 565 ∧ p + q = 2 * 565 + 2 :=
  absurd hp (by norm_num)
private theorem exists_566 (hp : Nat.Prime 566) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < q ∧ q < 2 * 566 ∧ p + q = 2 * 566 + 2 :=
  absurd hp (by norm_num)
private theorem exists_567 (hp : Nat.Prime 567) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < q ∧ q < 2 * 567 ∧ p + q = 2 * 567 + 2 :=
  absurd hp (by norm_num)
private theorem exists_568 (hp : Nat.Prime 568) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < q ∧ q < 2 * 568 ∧ p + q = 2 * 568 + 2 :=
  absurd hp (by norm_num)
private theorem exists_569 (hp : Nat.Prime 569) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < q ∧ q < 2 * 569 ∧ p + q = 2 * 569 + 2 :=
  ⟨11, 1129, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_570 (hp : Nat.Prime 570) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < q ∧ q < 2 * 570 ∧ p + q = 2 * 570 + 2 :=
  absurd hp (by norm_num)
private theorem exists_571 (hp : Nat.Prime 571) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < q ∧ q < 2 * 571 ∧ p + q = 2 * 571 + 2 :=
  ⟨41, 1103, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_572 (hp : Nat.Prime 572) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < q ∧ q < 2 * 572 ∧ p + q = 2 * 572 + 2 :=
  absurd hp (by norm_num)
private theorem exists_573 (hp : Nat.Prime 573) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < q ∧ q < 2 * 573 ∧ p + q = 2 * 573 + 2 :=
  absurd hp (by norm_num)
private theorem exists_574 (hp : Nat.Prime 574) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < q ∧ q < 2 * 574 ∧ p + q = 2 * 574 + 2 :=
  absurd hp (by norm_num)
private theorem exists_575 (hp : Nat.Prime 575) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < q ∧ q < 2 * 575 ∧ p + q = 2 * 575 + 2 :=
  absurd hp (by norm_num)
private theorem exists_576 (hp : Nat.Prime 576) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < q ∧ q < 2 * 576 ∧ p + q = 2 * 576 + 2 :=
  absurd hp (by norm_num)
private theorem exists_577 (hp : Nat.Prime 577) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < q ∧ q < 2 * 577 ∧ p + q = 2 * 577 + 2 :=
  ⟨3, 1153, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_578 (hp : Nat.Prime 578) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < q ∧ q < 2 * 578 ∧ p + q = 2 * 578 + 2 :=
  absurd hp (by norm_num)
private theorem exists_579 (hp : Nat.Prime 579) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < q ∧ q < 2 * 579 ∧ p + q = 2 * 579 + 2 :=
  absurd hp (by norm_num)
private theorem exists_580 (hp : Nat.Prime 580) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < q ∧ q < 2 * 580 ∧ p + q = 2 * 580 + 2 :=
  absurd hp (by norm_num)
private theorem exists_581 (hp : Nat.Prime 581) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < q ∧ q < 2 * 581 ∧ p + q = 2 * 581 + 2 :=
  absurd hp (by norm_num)
private theorem exists_582 (hp : Nat.Prime 582) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < q ∧ q < 2 * 582 ∧ p + q = 2 * 582 + 2 :=
  absurd hp (by norm_num)
private theorem exists_583 (hp : Nat.Prime 583) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < q ∧ q < 2 * 583 ∧ p + q = 2 * 583 + 2 :=
  absurd hp (by norm_num)
private theorem exists_584 (hp : Nat.Prime 584) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < q ∧ q < 2 * 584 ∧ p + q = 2 * 584 + 2 :=
  absurd hp (by norm_num)
private theorem exists_585 (hp : Nat.Prime 585) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < q ∧ q < 2 * 585 ∧ p + q = 2 * 585 + 2 :=
  absurd hp (by norm_num)
private theorem exists_586 (hp : Nat.Prime 586) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < q ∧ q < 2 * 586 ∧ p + q = 2 * 586 + 2 :=
  absurd hp (by norm_num)
private theorem exists_587 (hp : Nat.Prime 587) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < q ∧ q < 2 * 587 ∧ p + q = 2 * 587 + 2 :=
  ⟨5, 1171, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_588 (hp : Nat.Prime 588) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < q ∧ q < 2 * 588 ∧ p + q = 2 * 588 + 2 :=
  absurd hp (by norm_num)
private theorem exists_589 (hp : Nat.Prime 589) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < q ∧ q < 2 * 589 ∧ p + q = 2 * 589 + 2 :=
  absurd hp (by norm_num)
private theorem exists_590 (hp : Nat.Prime 590) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < q ∧ q < 2 * 590 ∧ p + q = 2 * 590 + 2 :=
  absurd hp (by norm_num)
private theorem exists_591 (hp : Nat.Prime 591) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < q ∧ q < 2 * 591 ∧ p + q = 2 * 591 + 2 :=
  absurd hp (by norm_num)
private theorem exists_592 (hp : Nat.Prime 592) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < q ∧ q < 2 * 592 ∧ p + q = 2 * 592 + 2 :=
  absurd hp (by norm_num)
private theorem exists_593 (hp : Nat.Prime 593) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < q ∧ q < 2 * 593 ∧ p + q = 2 * 593 + 2 :=
  ⟨7, 1181, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_594 (hp : Nat.Prime 594) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < q ∧ q < 2 * 594 ∧ p + q = 2 * 594 + 2 :=
  absurd hp (by norm_num)
private theorem exists_595 (hp : Nat.Prime 595) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < q ∧ q < 2 * 595 ∧ p + q = 2 * 595 + 2 :=
  absurd hp (by norm_num)
private theorem exists_596 (hp : Nat.Prime 596) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < q ∧ q < 2 * 596 ∧ p + q = 2 * 596 + 2 :=
  absurd hp (by norm_num)
private theorem exists_597 (hp : Nat.Prime 597) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < q ∧ q < 2 * 597 ∧ p + q = 2 * 597 + 2 :=
  absurd hp (by norm_num)
private theorem exists_598 (hp : Nat.Prime 598) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < q ∧ q < 2 * 598 ∧ p + q = 2 * 598 + 2 :=
  absurd hp (by norm_num)
private theorem exists_599 (hp : Nat.Prime 599) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < q ∧ q < 2 * 599 ∧ p + q = 2 * 599 + 2 :=
  ⟨7, 1193, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_600 (hp : Nat.Prime 600) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < q ∧ q < 2 * 600 ∧ p + q = 2 * 600 + 2 :=
  absurd hp (by norm_num)
private theorem exists_601 (hp : Nat.Prime 601) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < q ∧ q < 2 * 601 ∧ p + q = 2 * 601 + 2 :=
  ⟨3, 1201, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_602 (hp : Nat.Prime 602) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < q ∧ q < 2 * 602 ∧ p + q = 2 * 602 + 2 :=
  absurd hp (by norm_num)

private theorem block_453_477 (r : ℕ) (hlo : 453 ≤ r) (hhi : r ≤ 477) (h0 : Nat.Prime r) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < q ∧ q < 2 * r ∧ p + q = 2 * r + 2 := by
  interval_cases r
  · exact exists_453 h0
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
private theorem block_478_502 (r : ℕ) (hlo : 478 ≤ r) (hhi : r ≤ 502) (h0 : Nat.Prime r) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < q ∧ q < 2 * r ∧ p + q = 2 * r + 2 := by
  interval_cases r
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
  · exact exists_496 h0
  · exact exists_497 h0
  · exact exists_498 h0
  · exact exists_499 h0
  · exact exists_500 h0
  · exact exists_501 h0
  · exact exists_502 h0
private theorem block_503_527 (r : ℕ) (hlo : 503 ≤ r) (hhi : r ≤ 527) (h0 : Nat.Prime r) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < q ∧ q < 2 * r ∧ p + q = 2 * r + 2 := by
  interval_cases r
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
  · exact exists_521 h0
  · exact exists_522 h0
  · exact exists_523 h0
  · exact exists_524 h0
  · exact exists_525 h0
  · exact exists_526 h0
  · exact exists_527 h0
private theorem block_528_552 (r : ℕ) (hlo : 528 ≤ r) (hhi : r ≤ 552) (h0 : Nat.Prime r) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < q ∧ q < 2 * r ∧ p + q = 2 * r + 2 := by
  interval_cases r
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
  · exact exists_546 h0
  · exact exists_547 h0
  · exact exists_548 h0
  · exact exists_549 h0
  · exact exists_550 h0
  · exact exists_551 h0
  · exact exists_552 h0
private theorem block_553_577 (r : ℕ) (hlo : 553 ≤ r) (hhi : r ≤ 577) (h0 : Nat.Prime r) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < q ∧ q < 2 * r ∧ p + q = 2 * r + 2 := by
  interval_cases r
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
  · exact exists_571 h0
  · exact exists_572 h0
  · exact exists_573 h0
  · exact exists_574 h0
  · exact exists_575 h0
  · exact exists_576 h0
  · exact exists_577 h0
private theorem block_578_602 (r : ℕ) (hlo : 578 ≤ r) (hhi : r ≤ 602) (h0 : Nat.Prime r) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < q ∧ q < 2 * r ∧ p + q = 2 * r + 2 := by
  interval_cases r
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
  · exact exists_596 h0
  · exact exists_597 h0
  · exact exists_598 h0
  · exact exists_599 h0
  · exact exists_600 h0
  · exact exists_601 h0
  · exact exists_602 h0

private theorem of_range (r : ℕ) (hlo : 453 ≤ r) (hN : r ≤ 602) (h0 : Nat.Prime r) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < q ∧ q < 2 * r ∧ p + q = 2 * r + 2 := by
  rcases Nat.lt_or_ge r 478 with h478 | h478
  · exact block_453_477 r hlo (Nat.lt_succ_iff.mp h478) h0
  rcases Nat.lt_or_ge r 503 with h503 | h503
  · exact block_478_502 r h478 (Nat.lt_succ_iff.mp h503) h0
  rcases Nat.lt_or_ge r 528 with h528 | h528
  · exact block_503_527 r h503 (Nat.lt_succ_iff.mp h528) h0
  rcases Nat.lt_or_ge r 553 with h553 | h553
  · exact block_528_552 r h528 (Nat.lt_succ_iff.mp h553) h0
  rcases Nat.lt_or_ge r 578 with h578 | h578
  · exact block_553_577 r h553 (Nat.lt_succ_iff.mp h578) h0
  exact block_578_602 r h578 hN h0

def H1 : Prop := ∀ r : ℕ, 452 < r → r ≤ 602 → Nat.Prime r → ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < q ∧ q < 2 * r ∧ p + q = 2 * r + 2

def H2 : Prop := ∀ r : ℕ, 602 < r → Nat.Prime r → ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < q ∧ q < 2 * r ∧ p + q = 2 * r + 2

theorem H1_holds : H1 := by
  intro r hlo hhi h0
  have hl : 453 ≤ r := by omega
  exact of_range r hl hhi h0

theorem main : H1 → H2 → OMA.R_oeis_a387959_R1_H2_R1_H1_R1_H2_R1.H2 := by
  intro h1 h2 r hlo a0
  by_cases hle : r ≤ 602
  · exact h1 r hlo hle a0
  · exact h2 r (by omega) a0

end OMA.R_oeis_a387959_R1_H2_R1_H1_R1_H2_R1_H2_R1

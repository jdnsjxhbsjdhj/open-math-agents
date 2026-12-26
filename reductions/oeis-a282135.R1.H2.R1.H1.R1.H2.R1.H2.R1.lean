import OMAReductions.R_oeis_a282135_R1_H2_R1_H1_R1_H2_R1
import Mathlib

/-! Threshold split for H2 of oeis-a282135.R1.H2.R1.H1.R1.H2.R1 at k = 601 (cases in [452, 601]). -/

namespace OMA.R_oeis_a282135_R1_H2_R1_H1_R1_H2_R1_H2_R1

private theorem exists_452 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 452 :=
  ⟨2, 449, by norm_num, by norm_num, by norm_num⟩
private theorem exists_453 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 453 :=
  ⟨1, 451, by norm_num, by norm_num, by norm_num⟩
private theorem exists_454 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 454 :=
  ⟨2, 451, by norm_num, by norm_num, by norm_num⟩
private theorem exists_455 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 455 :=
  ⟨3, 451, by norm_num, by norm_num, by norm_num⟩
private theorem exists_456 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 456 :=
  ⟨1, 454, by norm_num, by norm_num, by norm_num⟩
private theorem exists_457 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 457 :=
  ⟨2, 454, by norm_num, by norm_num, by norm_num⟩
private theorem exists_458 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 458 :=
  ⟨1, 456, by norm_num, by norm_num, by norm_num⟩
private theorem exists_459 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 459 :=
  ⟨2, 456, by norm_num, by norm_num, by norm_num⟩
private theorem exists_460 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 460 :=
  ⟨1, 458, by norm_num, by norm_num, by norm_num⟩
private theorem exists_461 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 461 :=
  ⟨2, 458, by norm_num, by norm_num, by norm_num⟩
private theorem exists_462 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 462 :=
  ⟨3, 458, by norm_num, by norm_num, by norm_num⟩
private theorem exists_463 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 463 :=
  ⟨6, 456, by norm_num, by norm_num, by norm_num⟩
private theorem exists_464 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 464 :=
  ⟨1, 462, by norm_num, by norm_num, by norm_num⟩
private theorem exists_465 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 465 :=
  ⟨2, 462, by norm_num, by norm_num, by norm_num⟩
private theorem exists_466 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 466 :=
  ⟨1, 464, by norm_num, by norm_num, by norm_num⟩
private theorem exists_467 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 467 :=
  ⟨2, 464, by norm_num, by norm_num, by norm_num⟩
private theorem exists_468 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 468 :=
  ⟨1, 466, by norm_num, by norm_num, by norm_num⟩
private theorem exists_469 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 469 :=
  ⟨2, 466, by norm_num, by norm_num, by norm_num⟩
private theorem exists_470 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 470 :=
  ⟨3, 466, by norm_num, by norm_num, by norm_num⟩
private theorem exists_471 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 471 :=
  ⟨1, 469, by norm_num, by norm_num, by norm_num⟩
private theorem exists_472 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 472 :=
  ⟨2, 469, by norm_num, by norm_num, by norm_num⟩
private theorem exists_473 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 473 :=
  ⟨3, 469, by norm_num, by norm_num, by norm_num⟩
private theorem exists_474 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 474 :=
  ⟨1, 472, by norm_num, by norm_num, by norm_num⟩
private theorem exists_475 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 475 :=
  ⟨1, 473, by norm_num, by norm_num, by norm_num⟩
private theorem exists_476 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 476 :=
  ⟨2, 473, by norm_num, by norm_num, by norm_num⟩
private theorem exists_477 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 477 :=
  ⟨3, 473, by norm_num, by norm_num, by norm_num⟩
private theorem exists_478 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 478 :=
  ⟨1, 476, by norm_num, by norm_num, by norm_num⟩
private theorem exists_479 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 479 :=
  ⟨2, 476, by norm_num, by norm_num, by norm_num⟩
private theorem exists_480 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 480 :=
  ⟨3, 476, by norm_num, by norm_num, by norm_num⟩
private theorem exists_481 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 481 :=
  ⟨1, 479, by norm_num, by norm_num, by norm_num⟩
private theorem exists_482 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 482 :=
  ⟨2, 479, by norm_num, by norm_num, by norm_num⟩
private theorem exists_483 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 483 :=
  ⟨3, 479, by norm_num, by norm_num, by norm_num⟩
private theorem exists_484 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 484 :=
  ⟨1, 482, by norm_num, by norm_num, by norm_num⟩
private theorem exists_485 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 485 :=
  ⟨1, 483, by norm_num, by norm_num, by norm_num⟩
private theorem exists_486 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 486 :=
  ⟨1, 484, by norm_num, by norm_num, by norm_num⟩
private theorem exists_487 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 487 :=
  ⟨2, 484, by norm_num, by norm_num, by norm_num⟩
private theorem exists_488 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 488 :=
  ⟨3, 484, by norm_num, by norm_num, by norm_num⟩
private theorem exists_489 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 489 :=
  ⟨1, 487, by norm_num, by norm_num, by norm_num⟩
private theorem exists_490 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 490 :=
  ⟨2, 487, by norm_num, by norm_num, by norm_num⟩
private theorem exists_491 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 491 :=
  ⟨1, 489, by norm_num, by norm_num, by norm_num⟩
private theorem exists_492 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 492 :=
  ⟨2, 489, by norm_num, by norm_num, by norm_num⟩
private theorem exists_493 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 493 :=
  ⟨3, 489, by norm_num, by norm_num, by norm_num⟩
private theorem exists_494 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 494 :=
  ⟨1, 492, by norm_num, by norm_num, by norm_num⟩
private theorem exists_495 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 495 :=
  ⟨1, 493, by norm_num, by norm_num, by norm_num⟩
private theorem exists_496 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 496 :=
  ⟨1, 494, by norm_num, by norm_num, by norm_num⟩
private theorem exists_497 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 497 :=
  ⟨2, 494, by norm_num, by norm_num, by norm_num⟩
private theorem exists_498 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 498 :=
  ⟨3, 494, by norm_num, by norm_num, by norm_num⟩
private theorem exists_499 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 499 :=
  ⟨5, 493, by norm_num, by norm_num, by norm_num⟩
private theorem exists_500 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 500 :=
  ⟨5, 494, by norm_num, by norm_num, by norm_num⟩
private theorem exists_501 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 501 :=
  ⟨1, 499, by norm_num, by norm_num, by norm_num⟩
private theorem exists_502 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 502 :=
  ⟨2, 499, by norm_num, by norm_num, by norm_num⟩
private theorem exists_503 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 503 :=
  ⟨1, 501, by norm_num, by norm_num, by norm_num⟩
private theorem exists_504 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 504 :=
  ⟨2, 501, by norm_num, by norm_num, by norm_num⟩
private theorem exists_505 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 505 :=
  ⟨1, 503, by norm_num, by norm_num, by norm_num⟩
private theorem exists_506 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 506 :=
  ⟨2, 503, by norm_num, by norm_num, by norm_num⟩
private theorem exists_507 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 507 :=
  ⟨3, 503, by norm_num, by norm_num, by norm_num⟩
private theorem exists_508 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 508 :=
  ⟨1, 506, by norm_num, by norm_num, by norm_num⟩
private theorem exists_509 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 509 :=
  ⟨2, 506, by norm_num, by norm_num, by norm_num⟩
private theorem exists_510 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 510 :=
  ⟨3, 506, by norm_num, by norm_num, by norm_num⟩
private theorem exists_511 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 511 :=
  ⟨7, 503, by norm_num, by norm_num, by norm_num⟩
private theorem exists_512 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 512 :=
  ⟨5, 506, by norm_num, by norm_num, by norm_num⟩
private theorem exists_513 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 513 :=
  ⟨6, 506, by norm_num, by norm_num, by norm_num⟩
private theorem exists_514 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 514 :=
  ⟨7, 506, by norm_num, by norm_num, by norm_num⟩
private theorem exists_515 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 515 :=
  ⟨1, 513, by norm_num, by norm_num, by norm_num⟩
private theorem exists_516 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 516 :=
  ⟨1, 514, by norm_num, by norm_num, by norm_num⟩
private theorem exists_517 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 517 :=
  ⟨2, 514, by norm_num, by norm_num, by norm_num⟩
private theorem exists_518 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 518 :=
  ⟨3, 514, by norm_num, by norm_num, by norm_num⟩
private theorem exists_519 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 519 :=
  ⟨5, 513, by norm_num, by norm_num, by norm_num⟩
private theorem exists_520 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 520 :=
  ⟨5, 514, by norm_num, by norm_num, by norm_num⟩
private theorem exists_521 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 521 :=
  ⟨1, 519, by norm_num, by norm_num, by norm_num⟩
private theorem exists_522 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 522 :=
  ⟨2, 519, by norm_num, by norm_num, by norm_num⟩
private theorem exists_523 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 523 :=
  ⟨3, 519, by norm_num, by norm_num, by norm_num⟩
private theorem exists_524 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 524 :=
  ⟨1, 522, by norm_num, by norm_num, by norm_num⟩
private theorem exists_525 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 525 :=
  ⟨2, 522, by norm_num, by norm_num, by norm_num⟩
private theorem exists_526 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 526 :=
  ⟨3, 522, by norm_num, by norm_num, by norm_num⟩
private theorem exists_527 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 527 :=
  ⟨7, 519, by norm_num, by norm_num, by norm_num⟩
private theorem exists_528 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 528 :=
  ⟨5, 522, by norm_num, by norm_num, by norm_num⟩
private theorem exists_529 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 529 :=
  ⟨1, 527, by norm_num, by norm_num, by norm_num⟩
private theorem exists_530 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 530 :=
  ⟨2, 527, by norm_num, by norm_num, by norm_num⟩
private theorem exists_531 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 531 :=
  ⟨3, 527, by norm_num, by norm_num, by norm_num⟩
private theorem exists_532 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 532 :=
  ⟨12, 519, by norm_num, by norm_num, by norm_num⟩
private theorem exists_533 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 533 :=
  ⟨1, 531, by norm_num, by norm_num, by norm_num⟩
private theorem exists_534 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 534 :=
  ⟨2, 531, by norm_num, by norm_num, by norm_num⟩
private theorem exists_535 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 535 :=
  ⟨1, 533, by norm_num, by norm_num, by norm_num⟩
private theorem exists_536 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 536 :=
  ⟨1, 534, by norm_num, by norm_num, by norm_num⟩
private theorem exists_537 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 537 :=
  ⟨2, 534, by norm_num, by norm_num, by norm_num⟩
private theorem exists_538 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 538 :=
  ⟨1, 536, by norm_num, by norm_num, by norm_num⟩
private theorem exists_539 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 539 :=
  ⟨2, 536, by norm_num, by norm_num, by norm_num⟩
private theorem exists_540 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 540 :=
  ⟨3, 536, by norm_num, by norm_num, by norm_num⟩
private theorem exists_541 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 541 :=
  ⟨6, 534, by norm_num, by norm_num, by norm_num⟩
private theorem exists_542 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 542 :=
  ⟨5, 536, by norm_num, by norm_num, by norm_num⟩
private theorem exists_543 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 543 :=
  ⟨1, 541, by norm_num, by norm_num, by norm_num⟩
private theorem exists_544 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 544 :=
  ⟨1, 542, by norm_num, by norm_num, by norm_num⟩
private theorem exists_545 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 545 :=
  ⟨2, 542, by norm_num, by norm_num, by norm_num⟩
private theorem exists_546 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 546 :=
  ⟨3, 542, by norm_num, by norm_num, by norm_num⟩
private theorem exists_547 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 547 :=
  ⟨5, 541, by norm_num, by norm_num, by norm_num⟩
private theorem exists_548 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 548 :=
  ⟨5, 542, by norm_num, by norm_num, by norm_num⟩
private theorem exists_549 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 549 :=
  ⟨6, 542, by norm_num, by norm_num, by norm_num⟩
private theorem exists_550 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 550 :=
  ⟨7, 542, by norm_num, by norm_num, by norm_num⟩
private theorem exists_551 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 551 :=
  ⟨1, 549, by norm_num, by norm_num, by norm_num⟩
private theorem exists_552 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 552 :=
  ⟨2, 549, by norm_num, by norm_num, by norm_num⟩
private theorem exists_553 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 553 :=
  ⟨3, 549, by norm_num, by norm_num, by norm_num⟩
private theorem exists_554 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 554 :=
  ⟨11, 542, by norm_num, by norm_num, by norm_num⟩
private theorem exists_555 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 555 :=
  ⟨1, 553, by norm_num, by norm_num, by norm_num⟩
private theorem exists_556 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 556 :=
  ⟨1, 554, by norm_num, by norm_num, by norm_num⟩
private theorem exists_557 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 557 :=
  ⟨2, 554, by norm_num, by norm_num, by norm_num⟩
private theorem exists_558 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 558 :=
  ⟨3, 554, by norm_num, by norm_num, by norm_num⟩
private theorem exists_559 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 559 :=
  ⟨1, 557, by norm_num, by norm_num, by norm_num⟩
private theorem exists_560 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 560 :=
  ⟨2, 557, by norm_num, by norm_num, by norm_num⟩
private theorem exists_561 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 561 :=
  ⟨1, 559, by norm_num, by norm_num, by norm_num⟩
private theorem exists_562 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 562 :=
  ⟨2, 559, by norm_num, by norm_num, by norm_num⟩
private theorem exists_563 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 563 :=
  ⟨1, 561, by norm_num, by norm_num, by norm_num⟩
private theorem exists_564 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 564 :=
  ⟨2, 561, by norm_num, by norm_num, by norm_num⟩
private theorem exists_565 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 565 :=
  ⟨3, 561, by norm_num, by norm_num, by norm_num⟩
private theorem exists_566 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 566 :=
  ⟨1, 564, by norm_num, by norm_num, by norm_num⟩
private theorem exists_567 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 567 :=
  ⟨2, 564, by norm_num, by norm_num, by norm_num⟩
private theorem exists_568 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 568 :=
  ⟨3, 564, by norm_num, by norm_num, by norm_num⟩
private theorem exists_569 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 569 :=
  ⟨1, 567, by norm_num, by norm_num, by norm_num⟩
private theorem exists_570 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 570 :=
  ⟨1, 568, by norm_num, by norm_num, by norm_num⟩
private theorem exists_571 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 571 :=
  ⟨2, 568, by norm_num, by norm_num, by norm_num⟩
private theorem exists_572 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 572 :=
  ⟨3, 568, by norm_num, by norm_num, by norm_num⟩
private theorem exists_573 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 573 :=
  ⟨5, 567, by norm_num, by norm_num, by norm_num⟩
private theorem exists_574 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 574 :=
  ⟨5, 568, by norm_num, by norm_num, by norm_num⟩
private theorem exists_575 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 575 :=
  ⟨6, 568, by norm_num, by norm_num, by norm_num⟩
private theorem exists_576 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 576 :=
  ⟨1, 574, by norm_num, by norm_num, by norm_num⟩
private theorem exists_577 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 577 :=
  ⟨2, 574, by norm_num, by norm_num, by norm_num⟩
private theorem exists_578 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 578 :=
  ⟨1, 576, by norm_num, by norm_num, by norm_num⟩
private theorem exists_579 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 579 :=
  ⟨1, 577, by norm_num, by norm_num, by norm_num⟩
private theorem exists_580 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 580 :=
  ⟨2, 577, by norm_num, by norm_num, by norm_num⟩
private theorem exists_581 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 581 :=
  ⟨3, 577, by norm_num, by norm_num, by norm_num⟩
private theorem exists_582 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 582 :=
  ⟨5, 576, by norm_num, by norm_num, by norm_num⟩
private theorem exists_583 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 583 :=
  ⟨1, 581, by norm_num, by norm_num, by norm_num⟩
private theorem exists_584 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 584 :=
  ⟨2, 581, by norm_num, by norm_num, by norm_num⟩
private theorem exists_585 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 585 :=
  ⟨3, 581, by norm_num, by norm_num, by norm_num⟩
private theorem exists_586 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 586 :=
  ⟨11, 574, by norm_num, by norm_num, by norm_num⟩
private theorem exists_587 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 587 :=
  ⟨5, 581, by norm_num, by norm_num, by norm_num⟩
private theorem exists_588 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 588 :=
  ⟨6, 581, by norm_num, by norm_num, by norm_num⟩
private theorem exists_589 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 589 :=
  ⟨1, 587, by norm_num, by norm_num, by norm_num⟩
private theorem exists_590 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 590 :=
  ⟨1, 588, by norm_num, by norm_num, by norm_num⟩
private theorem exists_591 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 591 :=
  ⟨1, 589, by norm_num, by norm_num, by norm_num⟩
private theorem exists_592 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 592 :=
  ⟨2, 589, by norm_num, by norm_num, by norm_num⟩
private theorem exists_593 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 593 :=
  ⟨3, 589, by norm_num, by norm_num, by norm_num⟩
private theorem exists_594 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 594 :=
  ⟨1, 592, by norm_num, by norm_num, by norm_num⟩
private theorem exists_595 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 595 :=
  ⟨2, 592, by norm_num, by norm_num, by norm_num⟩
private theorem exists_596 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 596 :=
  ⟨3, 592, by norm_num, by norm_num, by norm_num⟩
private theorem exists_597 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 597 :=
  ⟨7, 589, by norm_num, by norm_num, by norm_num⟩
private theorem exists_598 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 598 :=
  ⟨1, 596, by norm_num, by norm_num, by norm_num⟩
private theorem exists_599 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 599 :=
  ⟨2, 596, by norm_num, by norm_num, by norm_num⟩
private theorem exists_600 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 600 :=
  ⟨1, 598, by norm_num, by norm_num, by norm_num⟩
private theorem exists_601 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 601 :=
  ⟨2, 598, by norm_num, by norm_num, by norm_num⟩

private theorem block_452_476 (k : ℕ) (hlo : 452 ≤ k) (hhi : k ≤ 476) :
    ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = k := by
  interval_cases k
  · exact exists_452
  · exact exists_453
  · exact exists_454
  · exact exists_455
  · exact exists_456
  · exact exists_457
  · exact exists_458
  · exact exists_459
  · exact exists_460
  · exact exists_461
  · exact exists_462
  · exact exists_463
  · exact exists_464
  · exact exists_465
  · exact exists_466
  · exact exists_467
  · exact exists_468
  · exact exists_469
  · exact exists_470
  · exact exists_471
  · exact exists_472
  · exact exists_473
  · exact exists_474
  · exact exists_475
  · exact exists_476
private theorem block_477_501 (k : ℕ) (hlo : 477 ≤ k) (hhi : k ≤ 501) :
    ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = k := by
  interval_cases k
  · exact exists_477
  · exact exists_478
  · exact exists_479
  · exact exists_480
  · exact exists_481
  · exact exists_482
  · exact exists_483
  · exact exists_484
  · exact exists_485
  · exact exists_486
  · exact exists_487
  · exact exists_488
  · exact exists_489
  · exact exists_490
  · exact exists_491
  · exact exists_492
  · exact exists_493
  · exact exists_494
  · exact exists_495
  · exact exists_496
  · exact exists_497
  · exact exists_498
  · exact exists_499
  · exact exists_500
  · exact exists_501
private theorem block_502_526 (k : ℕ) (hlo : 502 ≤ k) (hhi : k ≤ 526) :
    ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = k := by
  interval_cases k
  · exact exists_502
  · exact exists_503
  · exact exists_504
  · exact exists_505
  · exact exists_506
  · exact exists_507
  · exact exists_508
  · exact exists_509
  · exact exists_510
  · exact exists_511
  · exact exists_512
  · exact exists_513
  · exact exists_514
  · exact exists_515
  · exact exists_516
  · exact exists_517
  · exact exists_518
  · exact exists_519
  · exact exists_520
  · exact exists_521
  · exact exists_522
  · exact exists_523
  · exact exists_524
  · exact exists_525
  · exact exists_526
private theorem block_527_551 (k : ℕ) (hlo : 527 ≤ k) (hhi : k ≤ 551) :
    ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = k := by
  interval_cases k
  · exact exists_527
  · exact exists_528
  · exact exists_529
  · exact exists_530
  · exact exists_531
  · exact exists_532
  · exact exists_533
  · exact exists_534
  · exact exists_535
  · exact exists_536
  · exact exists_537
  · exact exists_538
  · exact exists_539
  · exact exists_540
  · exact exists_541
  · exact exists_542
  · exact exists_543
  · exact exists_544
  · exact exists_545
  · exact exists_546
  · exact exists_547
  · exact exists_548
  · exact exists_549
  · exact exists_550
  · exact exists_551
private theorem block_552_576 (k : ℕ) (hlo : 552 ≤ k) (hhi : k ≤ 576) :
    ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = k := by
  interval_cases k
  · exact exists_552
  · exact exists_553
  · exact exists_554
  · exact exists_555
  · exact exists_556
  · exact exists_557
  · exact exists_558
  · exact exists_559
  · exact exists_560
  · exact exists_561
  · exact exists_562
  · exact exists_563
  · exact exists_564
  · exact exists_565
  · exact exists_566
  · exact exists_567
  · exact exists_568
  · exact exists_569
  · exact exists_570
  · exact exists_571
  · exact exists_572
  · exact exists_573
  · exact exists_574
  · exact exists_575
  · exact exists_576
private theorem block_577_601 (k : ℕ) (hlo : 577 ≤ k) (hhi : k ≤ 601) :
    ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = k := by
  interval_cases k
  · exact exists_577
  · exact exists_578
  · exact exists_579
  · exact exists_580
  · exact exists_581
  · exact exists_582
  · exact exists_583
  · exact exists_584
  · exact exists_585
  · exact exists_586
  · exact exists_587
  · exact exists_588
  · exact exists_589
  · exact exists_590
  · exact exists_591
  · exact exists_592
  · exact exists_593
  · exact exists_594
  · exact exists_595
  · exact exists_596
  · exact exists_597
  · exact exists_598
  · exact exists_599
  · exact exists_600
  · exact exists_601

private theorem of_range (k : ℕ) (hlo : 452 ≤ k) (hN : k ≤ 601) :
    ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = k := by
  rcases Nat.lt_or_ge k 477 with h477 | h477
  · exact block_452_476 k hlo (Nat.lt_succ_iff.mp h477)
  rcases Nat.lt_or_ge k 502 with h502 | h502
  · exact block_477_501 k h477 (Nat.lt_succ_iff.mp h502)
  rcases Nat.lt_or_ge k 527 with h527 | h527
  · exact block_502_526 k h502 (Nat.lt_succ_iff.mp h527)
  rcases Nat.lt_or_ge k 552 with h552 | h552
  · exact block_527_551 k h527 (Nat.lt_succ_iff.mp h552)
  rcases Nat.lt_or_ge k 577 with h577 | h577
  · exact block_552_576 k h552 (Nat.lt_succ_iff.mp h577)
  exact block_577_601 k h577 hN

def H1 : Prop := ∀ k : ℕ, 451 < k → k ≤ 601 → ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = k

def H2 : Prop := ∀ k : ℕ, 601 < k → ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = k

theorem H1_holds : H1 := by
  intro k hlo hhi
  have hl : 452 ≤ k := by omega
  exact of_range k hl hhi

theorem main : H1 → H2 → OMA.R_oeis_a282135_R1_H2_R1_H1_R1_H2_R1.H2 := by
  intro h1 h2 k hlo
  by_cases hle : k ≤ 601
  · exact h1 k hlo hle
  · exact h2 k (by omega)

end OMA.R_oeis_a282135_R1_H2_R1_H1_R1_H2_R1_H2_R1

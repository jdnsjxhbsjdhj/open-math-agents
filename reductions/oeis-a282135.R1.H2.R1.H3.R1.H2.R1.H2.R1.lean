import OMAReductions.R_oeis_a282135_R1_H2_R1_H3_R1_H2_R1
import Mathlib

/-! Threshold split for H2 of oeis-a282135.R1.H2.R1.H3.R1.H2.R1 at k = 650 (cases in [501, 650]). -/

namespace OMA.R_oeis_a282135_R1_H2_R1_H3_R1_H2_R1_H2_R1

private theorem exists_501 (h1 : ¬ (3 * 501 + 2).Prime) (h2 : ¬ (6 * 501 + 1).Prime) : ∃ a b : ℕ, (6 * a + 5).Prime ∧ (6 * b + 5).Prime ∧ a < b ∧ a + b + 1 = 501 :=
  ⟨1, 499, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_502 (h1 : ¬ (3 * 502 + 2).Prime) (h2 : ¬ (6 * 502 + 1).Prime) : ∃ a b : ℕ, (6 * a + 5).Prime ∧ (6 * b + 5).Prime ∧ a < b ∧ a + b + 1 = 502 :=
  ⟨0, 501, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_503 (h1 : ¬ (3 * 503 + 2).Prime) (h2 : ¬ (6 * 503 + 1).Prime) : ∃ a b : ℕ, (6 * a + 5).Prime ∧ (6 * b + 5).Prime ∧ a < b ∧ a + b + 1 = 503 :=
  absurd (by norm_num) h1
private theorem exists_504 (h1 : ¬ (3 * 504 + 2).Prime) (h2 : ¬ (6 * 504 + 1).Prime) : ∃ a b : ℕ, (6 * a + 5).Prime ∧ (6 * b + 5).Prime ∧ a < b ∧ a + b + 1 = 504 :=
  ⟨0, 503, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_505 (h1 : ¬ (3 * 505 + 2).Prime) (h2 : ¬ (6 * 505 + 1).Prime) : ∃ a b : ℕ, (6 * a + 5).Prime ∧ (6 * b + 5).Prime ∧ a < b ∧ a + b + 1 = 505 :=
  ⟨1, 503, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_506 (h1 : ¬ (3 * 506 + 2).Prime) (h2 : ¬ (6 * 506 + 1).Prime) : ∃ a b : ℕ, (6 * a + 5).Prime ∧ (6 * b + 5).Prime ∧ a < b ∧ a + b + 1 = 506 :=
  absurd (by norm_num) h2
private theorem exists_507 (h1 : ¬ (3 * 507 + 2).Prime) (h2 : ¬ (6 * 507 + 1).Prime) : ∃ a b : ℕ, (6 * a + 5).Prime ∧ (6 * b + 5).Prime ∧ a < b ∧ a + b + 1 = 507 :=
  absurd (by norm_num) h1
private theorem exists_508 (h1 : ¬ (3 * 508 + 2).Prime) (h2 : ¬ (6 * 508 + 1).Prime) : ∃ a b : ℕ, (6 * a + 5).Prime ∧ (6 * b + 5).Prime ∧ a < b ∧ a + b + 1 = 508 :=
  absurd (by norm_num) h2
private theorem exists_509 (h1 : ¬ (3 * 509 + 2).Prime) (h2 : ¬ (6 * 509 + 1).Prime) : ∃ a b : ℕ, (6 * a + 5).Prime ∧ (6 * b + 5).Prime ∧ a < b ∧ a + b + 1 = 509 :=
  ⟨2, 506, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_510 (h1 : ¬ (3 * 510 + 2).Prime) (h2 : ¬ (6 * 510 + 1).Prime) : ∃ a b : ℕ, (6 * a + 5).Prime ∧ (6 * b + 5).Prime ∧ a < b ∧ a + b + 1 = 510 :=
  absurd (by norm_num) h2
private theorem exists_511 (h1 : ¬ (3 * 511 + 2).Prime) (h2 : ¬ (6 * 511 + 1).Prime) : ∃ a b : ℕ, (6 * a + 5).Prime ∧ (6 * b + 5).Prime ∧ a < b ∧ a + b + 1 = 511 :=
  absurd (by norm_num) h2
private theorem exists_512 (h1 : ¬ (3 * 512 + 2).Prime) (h2 : ¬ (6 * 512 + 1).Prime) : ∃ a b : ℕ, (6 * a + 5).Prime ∧ (6 * b + 5).Prime ∧ a < b ∧ a + b + 1 = 512 :=
  ⟨8, 503, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_513 (h1 : ¬ (3 * 513 + 2).Prime) (h2 : ¬ (6 * 513 + 1).Prime) : ∃ a b : ℕ, (6 * a + 5).Prime ∧ (6 * b + 5).Prime ∧ a < b ∧ a + b + 1 = 513 :=
  absurd (by norm_num) h2
private theorem exists_514 (h1 : ¬ (3 * 514 + 2).Prime) (h2 : ¬ (6 * 514 + 1).Prime) : ∃ a b : ℕ, (6 * a + 5).Prime ∧ (6 * b + 5).Prime ∧ a < b ∧ a + b + 1 = 514 :=
  ⟨0, 513, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_515 (h1 : ¬ (3 * 515 + 2).Prime) (h2 : ¬ (6 * 515 + 1).Prime) : ∃ a b : ℕ, (6 * a + 5).Prime ∧ (6 * b + 5).Prime ∧ a < b ∧ a + b + 1 = 515 :=
  ⟨0, 514, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_516 (h1 : ¬ (3 * 516 + 2).Prime) (h2 : ¬ (6 * 516 + 1).Prime) : ∃ a b : ℕ, (6 * a + 5).Prime ∧ (6 * b + 5).Prime ∧ a < b ∧ a + b + 1 = 516 :=
  ⟨1, 514, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_517 (h1 : ¬ (3 * 517 + 2).Prime) (h2 : ¬ (6 * 517 + 1).Prime) : ∃ a b : ℕ, (6 * a + 5).Prime ∧ (6 * b + 5).Prime ∧ a < b ∧ a + b + 1 = 517 :=
  absurd (by norm_num) h1
private theorem exists_518 (h1 : ¬ (3 * 518 + 2).Prime) (h2 : ¬ (6 * 518 + 1).Prime) : ∃ a b : ℕ, (6 * a + 5).Prime ∧ (6 * b + 5).Prime ∧ a < b ∧ a + b + 1 = 518 :=
  absurd (by norm_num) h2
private theorem exists_519 (h1 : ¬ (3 * 519 + 2).Prime) (h2 : ¬ (6 * 519 + 1).Prime) : ∃ a b : ℕ, (6 * a + 5).Prime ∧ (6 * b + 5).Prime ∧ a < b ∧ a + b + 1 = 519 :=
  absurd (by norm_num) h1
private theorem exists_520 (h1 : ¬ (3 * 520 + 2).Prime) (h2 : ¬ (6 * 520 + 1).Prime) : ∃ a b : ℕ, (6 * a + 5).Prime ∧ (6 * b + 5).Prime ∧ a < b ∧ a + b + 1 = 520 :=
  absurd (by norm_num) h2
private theorem exists_521 (h1 : ¬ (3 * 521 + 2).Prime) (h2 : ¬ (6 * 521 + 1).Prime) : ∃ a b : ℕ, (6 * a + 5).Prime ∧ (6 * b + 5).Prime ∧ a < b ∧ a + b + 1 = 521 :=
  ⟨1, 519, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_522 (h1 : ¬ (3 * 522 + 2).Prime) (h2 : ¬ (6 * 522 + 1).Prime) : ∃ a b : ℕ, (6 * a + 5).Prime ∧ (6 * b + 5).Prime ∧ a < b ∧ a + b + 1 = 522 :=
  ⟨2, 519, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_523 (h1 : ¬ (3 * 523 + 2).Prime) (h2 : ¬ (6 * 523 + 1).Prime) : ∃ a b : ℕ, (6 * a + 5).Prime ∧ (6 * b + 5).Prime ∧ a < b ∧ a + b + 1 = 523 :=
  absurd (by norm_num) h1
private theorem exists_524 (h1 : ¬ (3 * 524 + 2).Prime) (h2 : ¬ (6 * 524 + 1).Prime) : ∃ a b : ℕ, (6 * a + 5).Prime ∧ (6 * b + 5).Prime ∧ a < b ∧ a + b + 1 = 524 :=
  ⟨1, 522, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_525 (h1 : ¬ (3 * 525 + 2).Prime) (h2 : ¬ (6 * 525 + 1).Prime) : ∃ a b : ℕ, (6 * a + 5).Prime ∧ (6 * b + 5).Prime ∧ a < b ∧ a + b + 1 = 525 :=
  ⟨2, 522, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_526 (h1 : ¬ (3 * 526 + 2).Prime) (h2 : ¬ (6 * 526 + 1).Prime) : ∃ a b : ℕ, (6 * a + 5).Prime ∧ (6 * b + 5).Prime ∧ a < b ∧ a + b + 1 = 526 :=
  ⟨3, 522, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_527 (h1 : ¬ (3 * 527 + 2).Prime) (h2 : ¬ (6 * 527 + 1).Prime) : ∃ a b : ℕ, (6 * a + 5).Prime ∧ (6 * b + 5).Prime ∧ a < b ∧ a + b + 1 = 527 :=
  absurd (by norm_num) h1
private theorem exists_528 (h1 : ¬ (3 * 528 + 2).Prime) (h2 : ¬ (6 * 528 + 1).Prime) : ∃ a b : ℕ, (6 * a + 5).Prime ∧ (6 * b + 5).Prime ∧ a < b ∧ a + b + 1 = 528 :=
  absurd (by norm_num) h2
private theorem exists_529 (h1 : ¬ (3 * 529 + 2).Prime) (h2 : ¬ (6 * 529 + 1).Prime) : ∃ a b : ℕ, (6 * a + 5).Prime ∧ (6 * b + 5).Prime ∧ a < b ∧ a + b + 1 = 529 :=
  ⟨1, 527, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_530 (h1 : ¬ (3 * 530 + 2).Prime) (h2 : ¬ (6 * 530 + 1).Prime) : ∃ a b : ℕ, (6 * a + 5).Prime ∧ (6 * b + 5).Prime ∧ a < b ∧ a + b + 1 = 530 :=
  absurd (by norm_num) h2
private theorem exists_531 (h1 : ¬ (3 * 531 + 2).Prime) (h2 : ¬ (6 * 531 + 1).Prime) : ∃ a b : ℕ, (6 * a + 5).Prime ∧ (6 * b + 5).Prime ∧ a < b ∧ a + b + 1 = 531 :=
  absurd (by norm_num) h2
private theorem exists_532 (h1 : ¬ (3 * 532 + 2).Prime) (h2 : ¬ (6 * 532 + 1).Prime) : ∃ a b : ℕ, (6 * a + 5).Prime ∧ (6 * b + 5).Prime ∧ a < b ∧ a + b + 1 = 532 :=
  ⟨0, 531, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_533 (h1 : ¬ (3 * 533 + 2).Prime) (h2 : ¬ (6 * 533 + 1).Prime) : ∃ a b : ℕ, (6 * a + 5).Prime ∧ (6 * b + 5).Prime ∧ a < b ∧ a + b + 1 = 533 :=
  absurd (by norm_num) h1
private theorem exists_534 (h1 : ¬ (3 * 534 + 2).Prime) (h2 : ¬ (6 * 534 + 1).Prime) : ∃ a b : ℕ, (6 * a + 5).Prime ∧ (6 * b + 5).Prime ∧ a < b ∧ a + b + 1 = 534 :=
  ⟨0, 533, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_535 (h1 : ¬ (3 * 535 + 2).Prime) (h2 : ¬ (6 * 535 + 1).Prime) : ∃ a b : ℕ, (6 * a + 5).Prime ∧ (6 * b + 5).Prime ∧ a < b ∧ a + b + 1 = 535 :=
  absurd (by norm_num) h1
private theorem exists_536 (h1 : ¬ (3 * 536 + 2).Prime) (h2 : ¬ (6 * 536 + 1).Prime) : ∃ a b : ℕ, (6 * a + 5).Prime ∧ (6 * b + 5).Prime ∧ a < b ∧ a + b + 1 = 536 :=
  absurd (by norm_num) h2
private theorem exists_537 (h1 : ¬ (3 * 537 + 2).Prime) (h2 : ¬ (6 * 537 + 1).Prime) : ∃ a b : ℕ, (6 * a + 5).Prime ∧ (6 * b + 5).Prime ∧ a < b ∧ a + b + 1 = 537 :=
  absurd (by norm_num) h1
private theorem exists_538 (h1 : ¬ (3 * 538 + 2).Prime) (h2 : ¬ (6 * 538 + 1).Prime) : ∃ a b : ℕ, (6 * a + 5).Prime ∧ (6 * b + 5).Prime ∧ a < b ∧ a + b + 1 = 538 :=
  absurd (by norm_num) h2
private theorem exists_539 (h1 : ¬ (3 * 539 + 2).Prime) (h2 : ¬ (6 * 539 + 1).Prime) : ∃ a b : ℕ, (6 * a + 5).Prime ∧ (6 * b + 5).Prime ∧ a < b ∧ a + b + 1 = 539 :=
  absurd (by norm_num) h1
private theorem exists_540 (h1 : ¬ (3 * 540 + 2).Prime) (h2 : ¬ (6 * 540 + 1).Prime) : ∃ a b : ℕ, (6 * a + 5).Prime ∧ (6 * b + 5).Prime ∧ a < b ∧ a + b + 1 = 540 :=
  ⟨3, 536, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_541 (h1 : ¬ (3 * 541 + 2).Prime) (h2 : ¬ (6 * 541 + 1).Prime) : ∃ a b : ℕ, (6 * a + 5).Prime ∧ (6 * b + 5).Prime ∧ a < b ∧ a + b + 1 = 541 :=
  ⟨4, 536, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_542 (h1 : ¬ (3 * 542 + 2).Prime) (h2 : ¬ (6 * 542 + 1).Prime) : ∃ a b : ℕ, (6 * a + 5).Prime ∧ (6 * b + 5).Prime ∧ a < b ∧ a + b + 1 = 542 :=
  absurd (by norm_num) h2
private theorem exists_543 (h1 : ¬ (3 * 543 + 2).Prime) (h2 : ¬ (6 * 543 + 1).Prime) : ∃ a b : ℕ, (6 * a + 5).Prime ∧ (6 * b + 5).Prime ∧ a < b ∧ a + b + 1 = 543 :=
  absurd (by norm_num) h2
private theorem exists_544 (h1 : ¬ (3 * 544 + 2).Prime) (h2 : ¬ (6 * 544 + 1).Prime) : ∃ a b : ℕ, (6 * a + 5).Prime ∧ (6 * b + 5).Prime ∧ a < b ∧ a + b + 1 = 544 :=
  ⟨1, 542, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_545 (h1 : ¬ (3 * 545 + 2).Prime) (h2 : ¬ (6 * 545 + 1).Prime) : ∃ a b : ℕ, (6 * a + 5).Prime ∧ (6 * b + 5).Prime ∧ a < b ∧ a + b + 1 = 545 :=
  absurd (by norm_num) h1
private theorem exists_546 (h1 : ¬ (3 * 546 + 2).Prime) (h2 : ¬ (6 * 546 + 1).Prime) : ∃ a b : ℕ, (6 * a + 5).Prime ∧ (6 * b + 5).Prime ∧ a < b ∧ a + b + 1 = 546 :=
  ⟨3, 542, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_547 (h1 : ¬ (3 * 547 + 2).Prime) (h2 : ¬ (6 * 547 + 1).Prime) : ∃ a b : ℕ, (6 * a + 5).Prime ∧ (6 * b + 5).Prime ∧ a < b ∧ a + b + 1 = 547 :=
  ⟨4, 542, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_548 (h1 : ¬ (3 * 548 + 2).Prime) (h2 : ¬ (6 * 548 + 1).Prime) : ∃ a b : ℕ, (6 * a + 5).Prime ∧ (6 * b + 5).Prime ∧ a < b ∧ a + b + 1 = 548 :=
  ⟨6, 541, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_549 (h1 : ¬ (3 * 549 + 2).Prime) (h2 : ¬ (6 * 549 + 1).Prime) : ∃ a b : ℕ, (6 * a + 5).Prime ∧ (6 * b + 5).Prime ∧ a < b ∧ a + b + 1 = 549 :=
  ⟨6, 542, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_550 (h1 : ¬ (3 * 550 + 2).Prime) (h2 : ¬ (6 * 550 + 1).Prime) : ∃ a b : ℕ, (6 * a + 5).Prime ∧ (6 * b + 5).Prime ∧ a < b ∧ a + b + 1 = 550 :=
  absurd (by norm_num) h2
private theorem exists_551 (h1 : ¬ (3 * 551 + 2).Prime) (h2 : ¬ (6 * 551 + 1).Prime) : ∃ a b : ℕ, (6 * a + 5).Prime ∧ (6 * b + 5).Prime ∧ a < b ∧ a + b + 1 = 551 :=
  absurd (by norm_num) h2
private theorem exists_552 (h1 : ¬ (3 * 552 + 2).Prime) (h2 : ¬ (6 * 552 + 1).Prime) : ∃ a b : ℕ, (6 * a + 5).Prime ∧ (6 * b + 5).Prime ∧ a < b ∧ a + b + 1 = 552 :=
  absurd (by norm_num) h2
private theorem exists_553 (h1 : ¬ (3 * 553 + 2).Prime) (h2 : ¬ (6 * 553 + 1).Prime) : ∃ a b : ℕ, (6 * a + 5).Prime ∧ (6 * b + 5).Prime ∧ a < b ∧ a + b + 1 = 553 :=
  absurd (by norm_num) h2
private theorem exists_554 (h1 : ¬ (3 * 554 + 2).Prime) (h2 : ¬ (6 * 554 + 1).Prime) : ∃ a b : ℕ, (6 * a + 5).Prime ∧ (6 * b + 5).Prime ∧ a < b ∧ a + b + 1 = 554 :=
  ⟨0, 553, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_555 (h1 : ¬ (3 * 555 + 2).Prime) (h2 : ¬ (6 * 555 + 1).Prime) : ∃ a b : ℕ, (6 * a + 5).Prime ∧ (6 * b + 5).Prime ∧ a < b ∧ a + b + 1 = 555 :=
  absurd (by norm_num) h1
private theorem exists_556 (h1 : ¬ (3 * 556 + 2).Prime) (h2 : ¬ (6 * 556 + 1).Prime) : ∃ a b : ℕ, (6 * a + 5).Prime ∧ (6 * b + 5).Prime ∧ a < b ∧ a + b + 1 = 556 :=
  ⟨1, 554, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_557 (h1 : ¬ (3 * 557 + 2).Prime) (h2 : ¬ (6 * 557 + 1).Prime) : ∃ a b : ℕ, (6 * a + 5).Prime ∧ (6 * b + 5).Prime ∧ a < b ∧ a + b + 1 = 557 :=
  absurd (by norm_num) h2
private theorem exists_558 (h1 : ¬ (3 * 558 + 2).Prime) (h2 : ¬ (6 * 558 + 1).Prime) : ∃ a b : ℕ, (6 * a + 5).Prime ∧ (6 * b + 5).Prime ∧ a < b ∧ a + b + 1 = 558 :=
  ⟨0, 557, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_559 (h1 : ¬ (3 * 559 + 2).Prime) (h2 : ¬ (6 * 559 + 1).Prime) : ∃ a b : ℕ, (6 * a + 5).Prime ∧ (6 * b + 5).Prime ∧ a < b ∧ a + b + 1 = 559 :=
  ⟨1, 557, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_560 (h1 : ¬ (3 * 560 + 2).Prime) (h2 : ¬ (6 * 560 + 1).Prime) : ∃ a b : ℕ, (6 * a + 5).Prime ∧ (6 * b + 5).Prime ∧ a < b ∧ a + b + 1 = 560 :=
  absurd (by norm_num) h2
private theorem exists_561 (h1 : ¬ (3 * 561 + 2).Prime) (h2 : ¬ (6 * 561 + 1).Prime) : ∃ a b : ℕ, (6 * a + 5).Prime ∧ (6 * b + 5).Prime ∧ a < b ∧ a + b + 1 = 561 :=
  ⟨1, 559, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_562 (h1 : ¬ (3 * 562 + 2).Prime) (h2 : ¬ (6 * 562 + 1).Prime) : ∃ a b : ℕ, (6 * a + 5).Prime ∧ (6 * b + 5).Prime ∧ a < b ∧ a + b + 1 = 562 :=
  absurd (by norm_num) h2
private theorem exists_563 (h1 : ¬ (3 * 563 + 2).Prime) (h2 : ¬ (6 * 563 + 1).Prime) : ∃ a b : ℕ, (6 * a + 5).Prime ∧ (6 * b + 5).Prime ∧ a < b ∧ a + b + 1 = 563 :=
  ⟨1, 561, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_564 (h1 : ¬ (3 * 564 + 2).Prime) (h2 : ¬ (6 * 564 + 1).Prime) : ∃ a b : ℕ, (6 * a + 5).Prime ∧ (6 * b + 5).Prime ∧ a < b ∧ a + b + 1 = 564 :=
  ⟨2, 561, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_565 (h1 : ¬ (3 * 565 + 2).Prime) (h2 : ¬ (6 * 565 + 1).Prime) : ∃ a b : ℕ, (6 * a + 5).Prime ∧ (6 * b + 5).Prime ∧ a < b ∧ a + b + 1 = 565 :=
  absurd (by norm_num) h1
private theorem exists_566 (h1 : ¬ (3 * 566 + 2).Prime) (h2 : ¬ (6 * 566 + 1).Prime) : ∃ a b : ℕ, (6 * a + 5).Prime ∧ (6 * b + 5).Prime ∧ a < b ∧ a + b + 1 = 566 :=
  ⟨1, 564, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_567 (h1 : ¬ (3 * 567 + 2).Prime) (h2 : ¬ (6 * 567 + 1).Prime) : ∃ a b : ℕ, (6 * a + 5).Prime ∧ (6 * b + 5).Prime ∧ a < b ∧ a + b + 1 = 567 :=
  ⟨2, 564, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_568 (h1 : ¬ (3 * 568 + 2).Prime) (h2 : ¬ (6 * 568 + 1).Prime) : ∃ a b : ℕ, (6 * a + 5).Prime ∧ (6 * b + 5).Prime ∧ a < b ∧ a + b + 1 = 568 :=
  ⟨0, 567, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_569 (h1 : ¬ (3 * 569 + 2).Prime) (h2 : ¬ (6 * 569 + 1).Prime) : ∃ a b : ℕ, (6 * a + 5).Prime ∧ (6 * b + 5).Prime ∧ a < b ∧ a + b + 1 = 569 :=
  absurd (by norm_num) h1
private theorem exists_570 (h1 : ¬ (3 * 570 + 2).Prime) (h2 : ¬ (6 * 570 + 1).Prime) : ∃ a b : ℕ, (6 * a + 5).Prime ∧ (6 * b + 5).Prime ∧ a < b ∧ a + b + 1 = 570 :=
  ⟨1, 568, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_571 (h1 : ¬ (3 * 571 + 2).Prime) (h2 : ¬ (6 * 571 + 1).Prime) : ∃ a b : ℕ, (6 * a + 5).Prime ∧ (6 * b + 5).Prime ∧ a < b ∧ a + b + 1 = 571 :=
  ⟨2, 568, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_572 (h1 : ¬ (3 * 572 + 2).Prime) (h2 : ¬ (6 * 572 + 1).Prime) : ∃ a b : ℕ, (6 * a + 5).Prime ∧ (6 * b + 5).Prime ∧ a < b ∧ a + b + 1 = 572 :=
  absurd (by norm_num) h2
private theorem exists_573 (h1 : ¬ (3 * 573 + 2).Prime) (h2 : ¬ (6 * 573 + 1).Prime) : ∃ a b : ℕ, (6 * a + 5).Prime ∧ (6 * b + 5).Prime ∧ a < b ∧ a + b + 1 = 573 :=
  absurd (by norm_num) h1
private theorem exists_574 (h1 : ¬ (3 * 574 + 2).Prime) (h2 : ¬ (6 * 574 + 1).Prime) : ∃ a b : ℕ, (6 * a + 5).Prime ∧ (6 * b + 5).Prime ∧ a < b ∧ a + b + 1 = 574 :=
  ⟨6, 567, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_575 (h1 : ¬ (3 * 575 + 2).Prime) (h2 : ¬ (6 * 575 + 1).Prime) : ∃ a b : ℕ, (6 * a + 5).Prime ∧ (6 * b + 5).Prime ∧ a < b ∧ a + b + 1 = 575 :=
  ⟨0, 574, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_576 (h1 : ¬ (3 * 576 + 2).Prime) (h2 : ¬ (6 * 576 + 1).Prime) : ∃ a b : ℕ, (6 * a + 5).Prime ∧ (6 * b + 5).Prime ∧ a < b ∧ a + b + 1 = 576 :=
  absurd (by norm_num) h2
private theorem exists_577 (h1 : ¬ (3 * 577 + 2).Prime) (h2 : ¬ (6 * 577 + 1).Prime) : ∃ a b : ℕ, (6 * a + 5).Prime ∧ (6 * b + 5).Prime ∧ a < b ∧ a + b + 1 = 577 :=
  absurd (by norm_num) h1
private theorem exists_578 (h1 : ¬ (3 * 578 + 2).Prime) (h2 : ¬ (6 * 578 + 1).Prime) : ∃ a b : ℕ, (6 * a + 5).Prime ∧ (6 * b + 5).Prime ∧ a < b ∧ a + b + 1 = 578 :=
  absurd (by norm_num) h2
private theorem exists_579 (h1 : ¬ (3 * 579 + 2).Prime) (h2 : ¬ (6 * 579 + 1).Prime) : ∃ a b : ℕ, (6 * a + 5).Prime ∧ (6 * b + 5).Prime ∧ a < b ∧ a + b + 1 = 579 :=
  ⟨1, 577, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_580 (h1 : ¬ (3 * 580 + 2).Prime) (h2 : ¬ (6 * 580 + 1).Prime) : ∃ a b : ℕ, (6 * a + 5).Prime ∧ (6 * b + 5).Prime ∧ a < b ∧ a + b + 1 = 580 :=
  ⟨2, 577, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_581 (h1 : ¬ (3 * 581 + 2).Prime) (h2 : ¬ (6 * 581 + 1).Prime) : ∃ a b : ℕ, (6 * a + 5).Prime ∧ (6 * b + 5).Prime ∧ a < b ∧ a + b + 1 = 581 :=
  ⟨3, 577, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_582 (h1 : ¬ (3 * 582 + 2).Prime) (h2 : ¬ (6 * 582 + 1).Prime) : ∃ a b : ℕ, (6 * a + 5).Prime ∧ (6 * b + 5).Prime ∧ a < b ∧ a + b + 1 = 582 :=
  ⟨0, 581, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_583 (h1 : ¬ (3 * 583 + 2).Prime) (h2 : ¬ (6 * 583 + 1).Prime) : ∃ a b : ℕ, (6 * a + 5).Prime ∧ (6 * b + 5).Prime ∧ a < b ∧ a + b + 1 = 583 :=
  absurd (by norm_num) h2
private theorem exists_584 (h1 : ¬ (3 * 584 + 2).Prime) (h2 : ¬ (6 * 584 + 1).Prime) : ∃ a b : ℕ, (6 * a + 5).Prime ∧ (6 * b + 5).Prime ∧ a < b ∧ a + b + 1 = 584 :=
  ⟨2, 581, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_585 (h1 : ¬ (3 * 585 + 2).Prime) (h2 : ¬ (6 * 585 + 1).Prime) : ∃ a b : ℕ, (6 * a + 5).Prime ∧ (6 * b + 5).Prime ∧ a < b ∧ a + b + 1 = 585 :=
  absurd (by norm_num) h2
private theorem exists_586 (h1 : ¬ (3 * 586 + 2).Prime) (h2 : ¬ (6 * 586 + 1).Prime) : ∃ a b : ℕ, (6 * a + 5).Prime ∧ (6 * b + 5).Prime ∧ a < b ∧ a + b + 1 = 586 :=
  absurd (by norm_num) h2
private theorem exists_587 (h1 : ¬ (3 * 587 + 2).Prime) (h2 : ¬ (6 * 587 + 1).Prime) : ∃ a b : ℕ, (6 * a + 5).Prime ∧ (6 * b + 5).Prime ∧ a < b ∧ a + b + 1 = 587 :=
  ⟨9, 577, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_588 (h1 : ¬ (3 * 588 + 2).Prime) (h2 : ¬ (6 * 588 + 1).Prime) : ∃ a b : ℕ, (6 * a + 5).Prime ∧ (6 * b + 5).Prime ∧ a < b ∧ a + b + 1 = 588 :=
  absurd (by norm_num) h2
private theorem exists_589 (h1 : ¬ (3 * 589 + 2).Prime) (h2 : ¬ (6 * 589 + 1).Prime) : ∃ a b : ℕ, (6 * a + 5).Prime ∧ (6 * b + 5).Prime ∧ a < b ∧ a + b + 1 = 589 :=
  ⟨0, 588, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_590 (h1 : ¬ (3 * 590 + 2).Prime) (h2 : ¬ (6 * 590 + 1).Prime) : ∃ a b : ℕ, (6 * a + 5).Prime ∧ (6 * b + 5).Prime ∧ a < b ∧ a + b + 1 = 590 :=
  absurd (by norm_num) h2
private theorem exists_591 (h1 : ¬ (3 * 591 + 2).Prime) (h2 : ¬ (6 * 591 + 1).Prime) : ∃ a b : ℕ, (6 * a + 5).Prime ∧ (6 * b + 5).Prime ∧ a < b ∧ a + b + 1 = 591 :=
  absurd (by norm_num) h2
private theorem exists_592 (h1 : ¬ (3 * 592 + 2).Prime) (h2 : ¬ (6 * 592 + 1).Prime) : ∃ a b : ℕ, (6 * a + 5).Prime ∧ (6 * b + 5).Prime ∧ a < b ∧ a + b + 1 = 592 :=
  ⟨2, 589, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_593 (h1 : ¬ (3 * 593 + 2).Prime) (h2 : ¬ (6 * 593 + 1).Prime) : ∃ a b : ℕ, (6 * a + 5).Prime ∧ (6 * b + 5).Prime ∧ a < b ∧ a + b + 1 = 593 :=
  absurd (by norm_num) h2
private theorem exists_594 (h1 : ¬ (3 * 594 + 2).Prime) (h2 : ¬ (6 * 594 + 1).Prime) : ∃ a b : ℕ, (6 * a + 5).Prime ∧ (6 * b + 5).Prime ∧ a < b ∧ a + b + 1 = 594 :=
  ⟨1, 592, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_595 (h1 : ¬ (3 * 595 + 2).Prime) (h2 : ¬ (6 * 595 + 1).Prime) : ∃ a b : ℕ, (6 * a + 5).Prime ∧ (6 * b + 5).Prime ∧ a < b ∧ a + b + 1 = 595 :=
  absurd (by norm_num) h1
private theorem exists_596 (h1 : ¬ (3 * 596 + 2).Prime) (h2 : ¬ (6 * 596 + 1).Prime) : ∃ a b : ℕ, (6 * a + 5).Prime ∧ (6 * b + 5).Prime ∧ a < b ∧ a + b + 1 = 596 :=
  ⟨3, 592, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_597 (h1 : ¬ (3 * 597 + 2).Prime) (h2 : ¬ (6 * 597 + 1).Prime) : ∃ a b : ℕ, (6 * a + 5).Prime ∧ (6 * b + 5).Prime ∧ a < b ∧ a + b + 1 = 597 :=
  absurd (by norm_num) h2
private theorem exists_598 (h1 : ¬ (3 * 598 + 2).Prime) (h2 : ¬ (6 * 598 + 1).Prime) : ∃ a b : ℕ, (6 * a + 5).Prime ∧ (6 * b + 5).Prime ∧ a < b ∧ a + b + 1 = 598 :=
  ⟨1, 596, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_599 (h1 : ¬ (3 * 599 + 2).Prime) (h2 : ¬ (6 * 599 + 1).Prime) : ∃ a b : ℕ, (6 * a + 5).Prime ∧ (6 * b + 5).Prime ∧ a < b ∧ a + b + 1 = 599 :=
  ⟨0, 598, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_600 (h1 : ¬ (3 * 600 + 2).Prime) (h2 : ¬ (6 * 600 + 1).Prime) : ∃ a b : ℕ, (6 * a + 5).Prime ∧ (6 * b + 5).Prime ∧ a < b ∧ a + b + 1 = 600 :=
  ⟨1, 598, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_601 (h1 : ¬ (3 * 601 + 2).Prime) (h2 : ¬ (6 * 601 + 1).Prime) : ∃ a b : ℕ, (6 * a + 5).Prime ∧ (6 * b + 5).Prime ∧ a < b ∧ a + b + 1 = 601 :=
  absurd (by norm_num) h2
private theorem exists_602 (h1 : ¬ (3 * 602 + 2).Prime) (h2 : ¬ (6 * 602 + 1).Prime) : ∃ a b : ℕ, (6 * a + 5).Prime ∧ (6 * b + 5).Prime ∧ a < b ∧ a + b + 1 = 602 :=
  absurd (by norm_num) h2
private theorem exists_603 (h1 : ¬ (3 * 603 + 2).Prime) (h2 : ¬ (6 * 603 + 1).Prime) : ∃ a b : ℕ, (6 * a + 5).Prime ∧ (6 * b + 5).Prime ∧ a < b ∧ a + b + 1 = 603 :=
  absurd (by norm_num) h1
private theorem exists_604 (h1 : ¬ (3 * 604 + 2).Prime) (h2 : ¬ (6 * 604 + 1).Prime) : ∃ a b : ℕ, (6 * a + 5).Prime ∧ (6 * b + 5).Prime ∧ a < b ∧ a + b + 1 = 604 :=
  ⟨0, 603, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_605 (h1 : ¬ (3 * 605 + 2).Prime) (h2 : ¬ (6 * 605 + 1).Prime) : ∃ a b : ℕ, (6 * a + 5).Prime ∧ (6 * b + 5).Prime ∧ a < b ∧ a + b + 1 = 605 :=
  absurd (by norm_num) h2
private theorem exists_606 (h1 : ¬ (3 * 606 + 2).Prime) (h2 : ¬ (6 * 606 + 1).Prime) : ∃ a b : ℕ, (6 * a + 5).Prime ∧ (6 * b + 5).Prime ∧ a < b ∧ a + b + 1 = 606 :=
  absurd (by norm_num) h2
private theorem exists_607 (h1 : ¬ (3 * 607 + 2).Prime) (h2 : ¬ (6 * 607 + 1).Prime) : ∃ a b : ℕ, (6 * a + 5).Prime ∧ (6 * b + 5).Prime ∧ a < b ∧ a + b + 1 = 607 :=
  absurd (by norm_num) h1
private theorem exists_608 (h1 : ¬ (3 * 608 + 2).Prime) (h2 : ¬ (6 * 608 + 1).Prime) : ∃ a b : ℕ, (6 * a + 5).Prime ∧ (6 * b + 5).Prime ∧ a < b ∧ a + b + 1 = 608 :=
  ⟨4, 603, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_609 (h1 : ¬ (3 * 609 + 2).Prime) (h2 : ¬ (6 * 609 + 1).Prime) : ∃ a b : ℕ, (6 * a + 5).Prime ∧ (6 * b + 5).Prime ∧ a < b ∧ a + b + 1 = 609 :=
  ⟨6, 602, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_610 (h1 : ¬ (3 * 610 + 2).Prime) (h2 : ¬ (6 * 610 + 1).Prime) : ∃ a b : ℕ, (6 * a + 5).Prime ∧ (6 * b + 5).Prime ∧ a < b ∧ a + b + 1 = 610 :=
  ⟨0, 609, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_611 (h1 : ¬ (3 * 611 + 2).Prime) (h2 : ¬ (6 * 611 + 1).Prime) : ∃ a b : ℕ, (6 * a + 5).Prime ∧ (6 * b + 5).Prime ∧ a < b ∧ a + b + 1 = 611 :=
  ⟨1, 609, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_612 (h1 : ¬ (3 * 612 + 2).Prime) (h2 : ¬ (6 * 612 + 1).Prime) : ∃ a b : ℕ, (6 * a + 5).Prime ∧ (6 * b + 5).Prime ∧ a < b ∧ a + b + 1 = 612 :=
  absurd (by norm_num) h2
private theorem exists_613 (h1 : ¬ (3 * 613 + 2).Prime) (h2 : ¬ (6 * 613 + 1).Prime) : ∃ a b : ℕ, (6 * a + 5).Prime ∧ (6 * b + 5).Prime ∧ a < b ∧ a + b + 1 = 613 :=
  ⟨0, 612, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_614 (h1 : ¬ (3 * 614 + 2).Prime) (h2 : ¬ (6 * 614 + 1).Prime) : ∃ a b : ℕ, (6 * a + 5).Prime ∧ (6 * b + 5).Prime ∧ a < b ∧ a + b + 1 = 614 :=
  ⟨1, 612, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_615 (h1 : ¬ (3 * 615 + 2).Prime) (h2 : ¬ (6 * 615 + 1).Prime) : ∃ a b : ℕ, (6 * a + 5).Prime ∧ (6 * b + 5).Prime ∧ a < b ∧ a + b + 1 = 615 :=
  absurd (by norm_num) h1
private theorem exists_616 (h1 : ¬ (3 * 616 + 2).Prime) (h2 : ¬ (6 * 616 + 1).Prime) : ∃ a b : ℕ, (6 * a + 5).Prime ∧ (6 * b + 5).Prime ∧ a < b ∧ a + b + 1 = 616 :=
  absurd (by norm_num) h2
private theorem exists_617 (h1 : ¬ (3 * 617 + 2).Prime) (h2 : ¬ (6 * 617 + 1).Prime) : ∃ a b : ℕ, (6 * a + 5).Prime ∧ (6 * b + 5).Prime ∧ a < b ∧ a + b + 1 = 617 :=
  ⟨0, 616, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_618 (h1 : ¬ (3 * 618 + 2).Prime) (h2 : ¬ (6 * 618 + 1).Prime) : ∃ a b : ℕ, (6 * a + 5).Prime ∧ (6 * b + 5).Prime ∧ a < b ∧ a + b + 1 = 618 :=
  absurd (by norm_num) h2
private theorem exists_619 (h1 : ¬ (3 * 619 + 2).Prime) (h2 : ¬ (6 * 619 + 1).Prime) : ∃ a b : ℕ, (6 * a + 5).Prime ∧ (6 * b + 5).Prime ∧ a < b ∧ a + b + 1 = 619 :=
  ⟨2, 616, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_620 (h1 : ¬ (3 * 620 + 2).Prime) (h2 : ¬ (6 * 620 + 1).Prime) : ∃ a b : ℕ, (6 * a + 5).Prime ∧ (6 * b + 5).Prime ∧ a < b ∧ a + b + 1 = 620 :=
  ⟨0, 619, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_621 (h1 : ¬ (3 * 621 + 2).Prime) (h2 : ¬ (6 * 621 + 1).Prime) : ∃ a b : ℕ, (6 * a + 5).Prime ∧ (6 * b + 5).Prime ∧ a < b ∧ a + b + 1 = 621 :=
  absurd (by norm_num) h2
private theorem exists_622 (h1 : ¬ (3 * 622 + 2).Prime) (h2 : ¬ (6 * 622 + 1).Prime) : ∃ a b : ℕ, (6 * a + 5).Prime ∧ (6 * b + 5).Prime ∧ a < b ∧ a + b + 1 = 622 :=
  absurd (by norm_num) h2
private theorem exists_623 (h1 : ¬ (3 * 623 + 2).Prime) (h2 : ¬ (6 * 623 + 1).Prime) : ∃ a b : ℕ, (6 * a + 5).Prime ∧ (6 * b + 5).Prime ∧ a < b ∧ a + b + 1 = 623 :=
  absurd (by norm_num) h1
private theorem exists_624 (h1 : ¬ (3 * 624 + 2).Prime) (h2 : ¬ (6 * 624 + 1).Prime) : ∃ a b : ℕ, (6 * a + 5).Prime ∧ (6 * b + 5).Prime ∧ a < b ∧ a + b + 1 = 624 :=
  ⟨4, 619, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_625 (h1 : ¬ (3 * 625 + 2).Prime) (h2 : ¬ (6 * 625 + 1).Prime) : ∃ a b : ℕ, (6 * a + 5).Prime ∧ (6 * b + 5).Prime ∧ a < b ∧ a + b + 1 = 625 :=
  absurd (by norm_num) h1
private theorem exists_626 (h1 : ¬ (3 * 626 + 2).Prime) (h2 : ¬ (6 * 626 + 1).Prime) : ∃ a b : ℕ, (6 * a + 5).Prime ∧ (6 * b + 5).Prime ∧ a < b ∧ a + b + 1 = 626 :=
  ⟨6, 619, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_627 (h1 : ¬ (3 * 627 + 2).Prime) (h2 : ¬ (6 * 627 + 1).Prime) : ∃ a b : ℕ, (6 * a + 5).Prime ∧ (6 * b + 5).Prime ∧ a < b ∧ a + b + 1 = 627 :=
  ⟨0, 626, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_628 (h1 : ¬ (3 * 628 + 2).Prime) (h2 : ¬ (6 * 628 + 1).Prime) : ∃ a b : ℕ, (6 * a + 5).Prime ∧ (6 * b + 5).Prime ∧ a < b ∧ a + b + 1 = 628 :=
  absurd (by norm_num) h2
private theorem exists_629 (h1 : ¬ (3 * 629 + 2).Prime) (h2 : ¬ (6 * 629 + 1).Prime) : ∃ a b : ℕ, (6 * a + 5).Prime ∧ (6 * b + 5).Prime ∧ a < b ∧ a + b + 1 = 629 :=
  absurd (by norm_num) h1
private theorem exists_630 (h1 : ¬ (3 * 630 + 2).Prime) (h2 : ¬ (6 * 630 + 1).Prime) : ∃ a b : ℕ, (6 * a + 5).Prime ∧ (6 * b + 5).Prime ∧ a < b ∧ a + b + 1 = 630 :=
  ⟨0, 629, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_631 (h1 : ¬ (3 * 631 + 2).Prime) (h2 : ¬ (6 * 631 + 1).Prime) : ∃ a b : ℕ, (6 * a + 5).Prime ∧ (6 * b + 5).Prime ∧ a < b ∧ a + b + 1 = 631 :=
  ⟨1, 629, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_632 (h1 : ¬ (3 * 632 + 2).Prime) (h2 : ¬ (6 * 632 + 1).Prime) : ∃ a b : ℕ, (6 * a + 5).Prime ∧ (6 * b + 5).Prime ∧ a < b ∧ a + b + 1 = 632 :=
  absurd (by norm_num) h2
private theorem exists_633 (h1 : ¬ (3 * 633 + 2).Prime) (h2 : ¬ (6 * 633 + 1).Prime) : ∃ a b : ℕ, (6 * a + 5).Prime ∧ (6 * b + 5).Prime ∧ a < b ∧ a + b + 1 = 633 :=
  absurd (by norm_num) h1
private theorem exists_634 (h1 : ¬ (3 * 634 + 2).Prime) (h2 : ¬ (6 * 634 + 1).Prime) : ∃ a b : ℕ, (6 * a + 5).Prime ∧ (6 * b + 5).Prime ∧ a < b ∧ a + b + 1 = 634 :=
  ⟨0, 633, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_635 (h1 : ¬ (3 * 635 + 2).Prime) (h2 : ¬ (6 * 635 + 1).Prime) : ∃ a b : ℕ, (6 * a + 5).Prime ∧ (6 * b + 5).Prime ∧ a < b ∧ a + b + 1 = 635 :=
  absurd (by norm_num) h1
private theorem exists_636 (h1 : ¬ (3 * 636 + 2).Prime) (h2 : ¬ (6 * 636 + 1).Prime) : ∃ a b : ℕ, (6 * a + 5).Prime ∧ (6 * b + 5).Prime ∧ a < b ∧ a + b + 1 = 636 :=
  ⟨2, 633, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_637 (h1 : ¬ (3 * 637 + 2).Prime) (h2 : ¬ (6 * 637 + 1).Prime) : ∃ a b : ℕ, (6 * a + 5).Prime ∧ (6 * b + 5).Prime ∧ a < b ∧ a + b + 1 = 637 :=
  absurd (by norm_num) h1
private theorem exists_638 (h1 : ¬ (3 * 638 + 2).Prime) (h2 : ¬ (6 * 638 + 1).Prime) : ∃ a b : ℕ, (6 * a + 5).Prime ∧ (6 * b + 5).Prime ∧ a < b ∧ a + b + 1 = 638 :=
  ⟨1, 636, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_639 (h1 : ¬ (3 * 639 + 2).Prime) (h2 : ¬ (6 * 639 + 1).Prime) : ∃ a b : ℕ, (6 * a + 5).Prime ∧ (6 * b + 5).Prime ∧ a < b ∧ a + b + 1 = 639 :=
  ⟨0, 638, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_640 (h1 : ¬ (3 * 640 + 2).Prime) (h2 : ¬ (6 * 640 + 1).Prime) : ∃ a b : ℕ, (6 * a + 5).Prime ∧ (6 * b + 5).Prime ∧ a < b ∧ a + b + 1 = 640 :=
  ⟨1, 638, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_641 (h1 : ¬ (3 * 641 + 2).Prime) (h2 : ¬ (6 * 641 + 1).Prime) : ∃ a b : ℕ, (6 * a + 5).Prime ∧ (6 * b + 5).Prime ∧ a < b ∧ a + b + 1 = 641 :=
  absurd (by norm_num) h2
private theorem exists_642 (h1 : ¬ (3 * 642 + 2).Prime) (h2 : ¬ (6 * 642 + 1).Prime) : ∃ a b : ℕ, (6 * a + 5).Prime ∧ (6 * b + 5).Prime ∧ a < b ∧ a + b + 1 = 642 :=
  absurd (by norm_num) h2
private theorem exists_643 (h1 : ¬ (3 * 643 + 2).Prime) (h2 : ¬ (6 * 643 + 1).Prime) : ∃ a b : ℕ, (6 * a + 5).Prime ∧ (6 * b + 5).Prime ∧ a < b ∧ a + b + 1 = 643 :=
  absurd (by norm_num) h1
private theorem exists_644 (h1 : ¬ (3 * 644 + 2).Prime) (h2 : ¬ (6 * 644 + 1).Prime) : ∃ a b : ℕ, (6 * a + 5).Prime ∧ (6 * b + 5).Prime ∧ a < b ∧ a + b + 1 = 644 :=
  ⟨0, 643, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_645 (h1 : ¬ (3 * 645 + 2).Prime) (h2 : ¬ (6 * 645 + 1).Prime) : ∃ a b : ℕ, (6 * a + 5).Prime ∧ (6 * b + 5).Prime ∧ a < b ∧ a + b + 1 = 645 :=
  ⟨1, 643, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_646 (h1 : ¬ (3 * 646 + 2).Prime) (h2 : ¬ (6 * 646 + 1).Prime) : ∃ a b : ℕ, (6 * a + 5).Prime ∧ (6 * b + 5).Prime ∧ a < b ∧ a + b + 1 = 646 :=
  absurd (by norm_num) h2
private theorem exists_647 (h1 : ¬ (3 * 647 + 2).Prime) (h2 : ¬ (6 * 647 + 1).Prime) : ∃ a b : ℕ, (6 * a + 5).Prime ∧ (6 * b + 5).Prime ∧ a < b ∧ a + b + 1 = 647 :=
  ⟨0, 646, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_648 (h1 : ¬ (3 * 648 + 2).Prime) (h2 : ¬ (6 * 648 + 1).Prime) : ∃ a b : ℕ, (6 * a + 5).Prime ∧ (6 * b + 5).Prime ∧ a < b ∧ a + b + 1 = 648 :=
  absurd (by norm_num) h2
private theorem exists_649 (h1 : ¬ (3 * 649 + 2).Prime) (h2 : ¬ (6 * 649 + 1).Prime) : ∃ a b : ℕ, (6 * a + 5).Prime ∧ (6 * b + 5).Prime ∧ a < b ∧ a + b + 1 = 649 :=
  absurd (by norm_num) h1
private theorem exists_650 (h1 : ¬ (3 * 650 + 2).Prime) (h2 : ¬ (6 * 650 + 1).Prime) : ∃ a b : ℕ, (6 * a + 5).Prime ∧ (6 * b + 5).Prime ∧ a < b ∧ a + b + 1 = 650 :=
  ⟨3, 646, by norm_num, by norm_num, by norm_num, by norm_num⟩

private theorem block_501_525 (k : ℕ) (hlo : 501 ≤ k) (hhi : k ≤ 525) (h0 : ¬ (3 * k + 2).Prime) (h1 : ¬ (6 * k + 1).Prime) :
    ∃ a b : ℕ, (6 * a + 5).Prime ∧ (6 * b + 5).Prime ∧ a < b ∧ a + b + 1 = k := by
  interval_cases k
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
  · exact exists_521 h0 h1
  · exact exists_522 h0 h1
  · exact exists_523 h0 h1
  · exact exists_524 h0 h1
  · exact exists_525 h0 h1
private theorem block_526_550 (k : ℕ) (hlo : 526 ≤ k) (hhi : k ≤ 550) (h0 : ¬ (3 * k + 2).Prime) (h1 : ¬ (6 * k + 1).Prime) :
    ∃ a b : ℕ, (6 * a + 5).Prime ∧ (6 * b + 5).Prime ∧ a < b ∧ a + b + 1 = k := by
  interval_cases k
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
  · exact exists_546 h0 h1
  · exact exists_547 h0 h1
  · exact exists_548 h0 h1
  · exact exists_549 h0 h1
  · exact exists_550 h0 h1
private theorem block_551_575 (k : ℕ) (hlo : 551 ≤ k) (hhi : k ≤ 575) (h0 : ¬ (3 * k + 2).Prime) (h1 : ¬ (6 * k + 1).Prime) :
    ∃ a b : ℕ, (6 * a + 5).Prime ∧ (6 * b + 5).Prime ∧ a < b ∧ a + b + 1 = k := by
  interval_cases k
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
  · exact exists_571 h0 h1
  · exact exists_572 h0 h1
  · exact exists_573 h0 h1
  · exact exists_574 h0 h1
  · exact exists_575 h0 h1
private theorem block_576_600 (k : ℕ) (hlo : 576 ≤ k) (hhi : k ≤ 600) (h0 : ¬ (3 * k + 2).Prime) (h1 : ¬ (6 * k + 1).Prime) :
    ∃ a b : ℕ, (6 * a + 5).Prime ∧ (6 * b + 5).Prime ∧ a < b ∧ a + b + 1 = k := by
  interval_cases k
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
  · exact exists_596 h0 h1
  · exact exists_597 h0 h1
  · exact exists_598 h0 h1
  · exact exists_599 h0 h1
  · exact exists_600 h0 h1
private theorem block_601_625 (k : ℕ) (hlo : 601 ≤ k) (hhi : k ≤ 625) (h0 : ¬ (3 * k + 2).Prime) (h1 : ¬ (6 * k + 1).Prime) :
    ∃ a b : ℕ, (6 * a + 5).Prime ∧ (6 * b + 5).Prime ∧ a < b ∧ a + b + 1 = k := by
  interval_cases k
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
  · exact exists_621 h0 h1
  · exact exists_622 h0 h1
  · exact exists_623 h0 h1
  · exact exists_624 h0 h1
  · exact exists_625 h0 h1
private theorem block_626_650 (k : ℕ) (hlo : 626 ≤ k) (hhi : k ≤ 650) (h0 : ¬ (3 * k + 2).Prime) (h1 : ¬ (6 * k + 1).Prime) :
    ∃ a b : ℕ, (6 * a + 5).Prime ∧ (6 * b + 5).Prime ∧ a < b ∧ a + b + 1 = k := by
  interval_cases k
  · exact exists_626 h0 h1
  · exact exists_627 h0 h1
  · exact exists_628 h0 h1
  · exact exists_629 h0 h1
  · exact exists_630 h0 h1
  · exact exists_631 h0 h1
  · exact exists_632 h0 h1
  · exact exists_633 h0 h1
  · exact exists_634 h0 h1
  · exact exists_635 h0 h1
  · exact exists_636 h0 h1
  · exact exists_637 h0 h1
  · exact exists_638 h0 h1
  · exact exists_639 h0 h1
  · exact exists_640 h0 h1
  · exact exists_641 h0 h1
  · exact exists_642 h0 h1
  · exact exists_643 h0 h1
  · exact exists_644 h0 h1
  · exact exists_645 h0 h1
  · exact exists_646 h0 h1
  · exact exists_647 h0 h1
  · exact exists_648 h0 h1
  · exact exists_649 h0 h1
  · exact exists_650 h0 h1

private theorem of_range (k : ℕ) (hlo : 501 ≤ k) (hN : k ≤ 650) (h0 : ¬ (3 * k + 2).Prime) (h1 : ¬ (6 * k + 1).Prime) :
    ∃ a b : ℕ, (6 * a + 5).Prime ∧ (6 * b + 5).Prime ∧ a < b ∧ a + b + 1 = k := by
  rcases Nat.lt_or_ge k 526 with h526 | h526
  · exact block_501_525 k hlo (Nat.lt_succ_iff.mp h526) h0 h1
  rcases Nat.lt_or_ge k 551 with h551 | h551
  · exact block_526_550 k h526 (Nat.lt_succ_iff.mp h551) h0 h1
  rcases Nat.lt_or_ge k 576 with h576 | h576
  · exact block_551_575 k h551 (Nat.lt_succ_iff.mp h576) h0 h1
  rcases Nat.lt_or_ge k 601 with h601 | h601
  · exact block_576_600 k h576 (Nat.lt_succ_iff.mp h601) h0 h1
  rcases Nat.lt_or_ge k 626 with h626 | h626
  · exact block_601_625 k h601 (Nat.lt_succ_iff.mp h626) h0 h1
  exact block_626_650 k h626 hN h0 h1

def H1 : Prop := ∀ k : ℕ, 500 < k → k ≤ 650 → ¬ (3 * k + 2).Prime → ¬ (6 * k + 1).Prime → ∃ a b : ℕ, (6 * a + 5).Prime ∧ (6 * b + 5).Prime ∧ a < b ∧ a + b + 1 = k

def H2 : Prop := ∀ k : ℕ, 650 < k → ¬ (3 * k + 2).Prime → ¬ (6 * k + 1).Prime → ∃ a b : ℕ, (6 * a + 5).Prime ∧ (6 * b + 5).Prime ∧ a < b ∧ a + b + 1 = k

theorem H1_holds : H1 := by
  intro k hlo hhi h0 h1
  have hl : 501 ≤ k := by omega
  exact of_range k hl hhi h0 h1

theorem main : H1 → H2 → OMA.R_oeis_a282135_R1_H2_R1_H3_R1_H2_R1.H2 := by
  intro h1 h2 k hlo a0 a1
  by_cases hle : k ≤ 650
  · exact h1 k hlo hle a0 a1
  · exact h2 k (by omega) a0 a1

end OMA.R_oeis_a282135_R1_H2_R1_H3_R1_H2_R1_H2_R1

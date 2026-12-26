import OMAReductions.R_oeis_a343974_R1_H2_R1_H2_R1_H2_R1_H2_R1
import Mathlib

/-! Threshold split for H2 of oeis-a343974.R1.H2.R1.H2.R1.H2.R1.H2.R1 at n = 650 (cases in [501, 650]). -/

namespace OMA.R_oeis_a343974_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

private theorem exists_501 (hnp : ¬ (6 * 501 + 7).Prime) :
    ∃ a b : ℕ, a + b = 501 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  ⟨0, 501, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_502 (hnp : ¬ (6 * 502 + 7).Prime) :
    ∃ a b : ℕ, a + b = 502 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  absurd (by norm_num) hnp
private theorem exists_503 (hnp : ¬ (6 * 503 + 7).Prime) :
    ∃ a b : ℕ, a + b = 503 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  ⟨0, 503, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_504 (hnp : ¬ (6 * 504 + 7).Prime) :
    ∃ a b : ℕ, a + b = 504 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  ⟨1, 503, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_505 (hnp : ¬ (6 * 505 + 7).Prime) :
    ∃ a b : ℕ, a + b = 505 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  absurd (by norm_num) hnp
private theorem exists_506 (hnp : ¬ (6 * 506 + 7).Prime) :
    ∃ a b : ℕ, a + b = 506 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  ⟨0, 506, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_507 (hnp : ¬ (6 * 507 + 7).Prime) :
    ∃ a b : ℕ, a + b = 507 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  absurd (by norm_num) hnp
private theorem exists_508 (hnp : ¬ (6 * 508 + 7).Prime) :
    ∃ a b : ℕ, a + b = 508 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  ⟨2, 506, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_509 (hnp : ¬ (6 * 509 + 7).Prime) :
    ∃ a b : ℕ, a + b = 509 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  absurd (by norm_num) hnp
private theorem exists_510 (hnp : ¬ (6 * 510 + 7).Prime) :
    ∃ a b : ℕ, a + b = 510 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  absurd (by norm_num) hnp
private theorem exists_511 (hnp : ¬ (6 * 511 + 7).Prime) :
    ∃ a b : ℕ, a + b = 511 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  ⟨17, 494, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_512 (hnp : ¬ (6 * 512 + 7).Prime) :
    ∃ a b : ℕ, a + b = 512 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  absurd (by norm_num) hnp
private theorem exists_513 (hnp : ¬ (6 * 513 + 7).Prime) :
    ∃ a b : ℕ, a + b = 513 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  ⟨0, 513, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_514 (hnp : ¬ (6 * 514 + 7).Prime) :
    ∃ a b : ℕ, a + b = 514 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  ⟨0, 514, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_515 (hnp : ¬ (6 * 515 + 7).Prime) :
    ∃ a b : ℕ, a + b = 515 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  ⟨1, 514, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_516 (hnp : ¬ (6 * 516 + 7).Prime) :
    ∃ a b : ℕ, a + b = 516 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  ⟨2, 514, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_517 (hnp : ¬ (6 * 517 + 7).Prime) :
    ∃ a b : ℕ, a + b = 517 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  absurd (by norm_num) hnp
private theorem exists_518 (hnp : ¬ (6 * 518 + 7).Prime) :
    ∃ a b : ℕ, a + b = 518 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  ⟨4, 514, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_519 (hnp : ¬ (6 * 519 + 7).Prime) :
    ∃ a b : ℕ, a + b = 519 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  absurd (by norm_num) hnp
private theorem exists_520 (hnp : ¬ (6 * 520 + 7).Prime) :
    ∃ a b : ℕ, a + b = 520 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  ⟨1, 519, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_521 (hnp : ¬ (6 * 521 + 7).Prime) :
    ∃ a b : ℕ, a + b = 521 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  ⟨2, 519, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_522 (hnp : ¬ (6 * 522 + 7).Prime) :
    ∃ a b : ℕ, a + b = 522 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  ⟨0, 522, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_523 (hnp : ¬ (6 * 523 + 7).Prime) :
    ∃ a b : ℕ, a + b = 523 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  ⟨1, 522, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_524 (hnp : ¬ (6 * 524 + 7).Prime) :
    ∃ a b : ℕ, a + b = 524 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  ⟨2, 522, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_525 (hnp : ¬ (6 * 525 + 7).Prime) :
    ∃ a b : ℕ, a + b = 525 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  ⟨6, 519, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_526 (hnp : ¬ (6 * 526 + 7).Prime) :
    ∃ a b : ℕ, a + b = 526 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  absurd (by norm_num) hnp
private theorem exists_527 (hnp : ¬ (6 * 527 + 7).Prime) :
    ∃ a b : ℕ, a + b = 527 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  absurd (by norm_num) hnp
private theorem exists_528 (hnp : ¬ (6 * 528 + 7).Prime) :
    ∃ a b : ℕ, a + b = 528 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  ⟨1, 527, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_529 (hnp : ¬ (6 * 529 + 7).Prime) :
    ∃ a b : ℕ, a + b = 529 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  absurd (by norm_num) hnp
private theorem exists_530 (hnp : ¬ (6 * 530 + 7).Prime) :
    ∃ a b : ℕ, a + b = 530 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  absurd (by norm_num) hnp
private theorem exists_531 (hnp : ¬ (6 * 531 + 7).Prime) :
    ∃ a b : ℕ, a + b = 531 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  ⟨0, 531, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_532 (hnp : ¬ (6 * 532 + 7).Prime) :
    ∃ a b : ℕ, a + b = 532 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  ⟨1, 531, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_533 (hnp : ¬ (6 * 533 + 7).Prime) :
    ∃ a b : ℕ, a + b = 533 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  ⟨0, 533, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_534 (hnp : ¬ (6 * 534 + 7).Prime) :
    ∃ a b : ℕ, a + b = 534 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  ⟨0, 534, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_535 (hnp : ¬ (6 * 535 + 7).Prime) :
    ∃ a b : ℕ, a + b = 535 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  absurd (by norm_num) hnp
private theorem exists_536 (hnp : ¬ (6 * 536 + 7).Prime) :
    ∃ a b : ℕ, a + b = 536 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  ⟨0, 536, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_537 (hnp : ¬ (6 * 537 + 7).Prime) :
    ∃ a b : ℕ, a + b = 537 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  absurd (by norm_num) hnp
private theorem exists_538 (hnp : ¬ (6 * 538 + 7).Prime) :
    ∃ a b : ℕ, a + b = 538 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  ⟨2, 536, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_539 (hnp : ¬ (6 * 539 + 7).Prime) :
    ∃ a b : ℕ, a + b = 539 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  ⟨6, 533, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_540 (hnp : ¬ (6 * 540 + 7).Prime) :
    ∃ a b : ℕ, a + b = 540 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  ⟨4, 536, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_541 (hnp : ¬ (6 * 541 + 7).Prime) :
    ∃ a b : ℕ, a + b = 541 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  absurd (by norm_num) hnp
private theorem exists_542 (hnp : ¬ (6 * 542 + 7).Prime) :
    ∃ a b : ℕ, a + b = 542 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  absurd (by norm_num) hnp
private theorem exists_543 (hnp : ¬ (6 * 543 + 7).Prime) :
    ∃ a b : ℕ, a + b = 543 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  ⟨1, 542, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_544 (hnp : ¬ (6 * 544 + 7).Prime) :
    ∃ a b : ℕ, a + b = 544 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  absurd (by norm_num) hnp
private theorem exists_545 (hnp : ¬ (6 * 545 + 7).Prime) :
    ∃ a b : ℕ, a + b = 545 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  ⟨4, 541, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_546 (hnp : ¬ (6 * 546 + 7).Prime) :
    ∃ a b : ℕ, a + b = 546 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  ⟨4, 542, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_547 (hnp : ¬ (6 * 547 + 7).Prime) :
    ∃ a b : ℕ, a + b = 547 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  ⟨6, 541, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_548 (hnp : ¬ (6 * 548 + 7).Prime) :
    ∃ a b : ℕ, a + b = 548 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  ⟨6, 542, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_549 (hnp : ¬ (6 * 549 + 7).Prime) :
    ∃ a b : ℕ, a + b = 549 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  absurd (by norm_num) hnp
private theorem exists_550 (hnp : ¬ (6 * 550 + 7).Prime) :
    ∃ a b : ℕ, a + b = 550 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  absurd (by norm_num) hnp
private theorem exists_551 (hnp : ¬ (6 * 551 + 7).Prime) :
    ∃ a b : ℕ, a + b = 551 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  absurd (by norm_num) hnp
private theorem exists_552 (hnp : ¬ (6 * 552 + 7).Prime) :
    ∃ a b : ℕ, a + b = 552 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  absurd (by norm_num) hnp
private theorem exists_553 (hnp : ¬ (6 * 553 + 7).Prime) :
    ∃ a b : ℕ, a + b = 553 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  ⟨0, 553, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_554 (hnp : ¬ (6 * 554 + 7).Prime) :
    ∃ a b : ℕ, a + b = 554 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  absurd (by norm_num) hnp
private theorem exists_555 (hnp : ¬ (6 * 555 + 7).Prime) :
    ∃ a b : ℕ, a + b = 555 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  ⟨1, 554, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_556 (hnp : ¬ (6 * 556 + 7).Prime) :
    ∃ a b : ℕ, a + b = 556 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  absurd (by norm_num) hnp
private theorem exists_557 (hnp : ¬ (6 * 557 + 7).Prime) :
    ∃ a b : ℕ, a + b = 557 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  ⟨0, 557, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_558 (hnp : ¬ (6 * 558 + 7).Prime) :
    ∃ a b : ℕ, a + b = 558 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  ⟨1, 557, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_559 (hnp : ¬ (6 * 559 + 7).Prime) :
    ∃ a b : ℕ, a + b = 559 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  absurd (by norm_num) hnp
private theorem exists_560 (hnp : ¬ (6 * 560 + 7).Prime) :
    ∃ a b : ℕ, a + b = 560 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  ⟨1, 559, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_561 (hnp : ¬ (6 * 561 + 7).Prime) :
    ∃ a b : ℕ, a + b = 561 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  absurd (by norm_num) hnp
private theorem exists_562 (hnp : ¬ (6 * 562 + 7).Prime) :
    ∃ a b : ℕ, a + b = 562 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  ⟨1, 561, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_563 (hnp : ¬ (6 * 563 + 7).Prime) :
    ∃ a b : ℕ, a + b = 563 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  ⟨2, 561, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_564 (hnp : ¬ (6 * 564 + 7).Prime) :
    ∃ a b : ℕ, a + b = 564 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  absurd (by norm_num) hnp
private theorem exists_565 (hnp : ¬ (6 * 565 + 7).Prime) :
    ∃ a b : ℕ, a + b = 565 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  ⟨1, 564, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_566 (hnp : ¬ (6 * 566 + 7).Prime) :
    ∃ a b : ℕ, a + b = 566 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  ⟨2, 564, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_567 (hnp : ¬ (6 * 567 + 7).Prime) :
    ∃ a b : ℕ, a + b = 567 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  ⟨0, 567, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_568 (hnp : ¬ (6 * 568 + 7).Prime) :
    ∃ a b : ℕ, a + b = 568 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  ⟨0, 568, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_569 (hnp : ¬ (6 * 569 + 7).Prime) :
    ∃ a b : ℕ, a + b = 569 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  ⟨1, 568, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_570 (hnp : ¬ (6 * 570 + 7).Prime) :
    ∃ a b : ℕ, a + b = 570 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  ⟨2, 568, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_571 (hnp : ¬ (6 * 571 + 7).Prime) :
    ∃ a b : ℕ, a + b = 571 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  absurd (by norm_num) hnp
private theorem exists_572 (hnp : ¬ (6 * 572 + 7).Prime) :
    ∃ a b : ℕ, a + b = 572 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  ⟨4, 568, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_573 (hnp : ¬ (6 * 573 + 7).Prime) :
    ∃ a b : ℕ, a + b = 573 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  ⟨6, 567, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_574 (hnp : ¬ (6 * 574 + 7).Prime) :
    ∃ a b : ℕ, a + b = 574 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  ⟨0, 574, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_575 (hnp : ¬ (6 * 575 + 7).Prime) :
    ∃ a b : ℕ, a + b = 575 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  absurd (by norm_num) hnp
private theorem exists_576 (hnp : ¬ (6 * 576 + 7).Prime) :
    ∃ a b : ℕ, a + b = 576 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  absurd (by norm_num) hnp
private theorem exists_577 (hnp : ¬ (6 * 577 + 7).Prime) :
    ∃ a b : ℕ, a + b = 577 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  absurd (by norm_num) hnp
private theorem exists_578 (hnp : ¬ (6 * 578 + 7).Prime) :
    ∃ a b : ℕ, a + b = 578 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  ⟨1, 577, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_579 (hnp : ¬ (6 * 579 + 7).Prime) :
    ∃ a b : ℕ, a + b = 579 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  ⟨2, 577, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_580 (hnp : ¬ (6 * 580 + 7).Prime) :
    ∃ a b : ℕ, a + b = 580 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  ⟨4, 576, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_581 (hnp : ¬ (6 * 581 + 7).Prime) :
    ∃ a b : ℕ, a + b = 581 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  ⟨0, 581, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_582 (hnp : ¬ (6 * 582 + 7).Prime) :
    ∃ a b : ℕ, a + b = 582 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  absurd (by norm_num) hnp
private theorem exists_583 (hnp : ¬ (6 * 583 + 7).Prime) :
    ∃ a b : ℕ, a + b = 583 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  ⟨2, 581, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_584 (hnp : ¬ (6 * 584 + 7).Prime) :
    ∃ a b : ℕ, a + b = 584 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  absurd (by norm_num) hnp
private theorem exists_585 (hnp : ¬ (6 * 585 + 7).Prime) :
    ∃ a b : ℕ, a + b = 585 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  absurd (by norm_num) hnp
private theorem exists_586 (hnp : ¬ (6 * 586 + 7).Prime) :
    ∃ a b : ℕ, a + b = 586 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  ⟨9, 577, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_587 (hnp : ¬ (6 * 587 + 7).Prime) :
    ∃ a b : ℕ, a + b = 587 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  absurd (by norm_num) hnp
private theorem exists_588 (hnp : ¬ (6 * 588 + 7).Prime) :
    ∃ a b : ℕ, a + b = 588 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  ⟨0, 588, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_589 (hnp : ¬ (6 * 589 + 7).Prime) :
    ∃ a b : ℕ, a + b = 589 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  absurd (by norm_num) hnp
private theorem exists_590 (hnp : ¬ (6 * 590 + 7).Prime) :
    ∃ a b : ℕ, a + b = 590 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  absurd (by norm_num) hnp
private theorem exists_591 (hnp : ¬ (6 * 591 + 7).Prime) :
    ∃ a b : ℕ, a + b = 591 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  ⟨2, 589, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_592 (hnp : ¬ (6 * 592 + 7).Prime) :
    ∃ a b : ℕ, a + b = 592 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  absurd (by norm_num) hnp
private theorem exists_593 (hnp : ¬ (6 * 593 + 7).Prime) :
    ∃ a b : ℕ, a + b = 593 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  ⟨1, 592, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_594 (hnp : ¬ (6 * 594 + 7).Prime) :
    ∃ a b : ℕ, a + b = 594 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  absurd (by norm_num) hnp
private theorem exists_595 (hnp : ¬ (6 * 595 + 7).Prime) :
    ∃ a b : ℕ, a + b = 595 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  ⟨6, 589, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_596 (hnp : ¬ (6 * 596 + 7).Prime) :
    ∃ a b : ℕ, a + b = 596 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  absurd (by norm_num) hnp
private theorem exists_597 (hnp : ¬ (6 * 597 + 7).Prime) :
    ∃ a b : ℕ, a + b = 597 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  ⟨1, 596, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_598 (hnp : ¬ (6 * 598 + 7).Prime) :
    ∃ a b : ℕ, a + b = 598 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  ⟨0, 598, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_599 (hnp : ¬ (6 * 599 + 7).Prime) :
    ∃ a b : ℕ, a + b = 599 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  ⟨1, 598, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_600 (hnp : ¬ (6 * 600 + 7).Prime) :
    ∃ a b : ℕ, a + b = 600 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  absurd (by norm_num) hnp
private theorem exists_601 (hnp : ¬ (6 * 601 + 7).Prime) :
    ∃ a b : ℕ, a + b = 601 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  absurd (by norm_num) hnp
private theorem exists_602 (hnp : ¬ (6 * 602 + 7).Prime) :
    ∃ a b : ℕ, a + b = 602 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  ⟨0, 602, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_603 (hnp : ¬ (6 * 603 + 7).Prime) :
    ∃ a b : ℕ, a + b = 603 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  ⟨0, 603, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_604 (hnp : ¬ (6 * 604 + 7).Prime) :
    ∃ a b : ℕ, a + b = 604 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  absurd (by norm_num) hnp
private theorem exists_605 (hnp : ¬ (6 * 605 + 7).Prime) :
    ∃ a b : ℕ, a + b = 605 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  absurd (by norm_num) hnp
private theorem exists_606 (hnp : ¬ (6 * 606 + 7).Prime) :
    ∃ a b : ℕ, a + b = 606 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  absurd (by norm_num) hnp
private theorem exists_607 (hnp : ¬ (6 * 607 + 7).Prime) :
    ∃ a b : ℕ, a + b = 607 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  ⟨4, 603, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_608 (hnp : ¬ (6 * 608 + 7).Prime) :
    ∃ a b : ℕ, a + b = 608 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  ⟨6, 602, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_609 (hnp : ¬ (6 * 609 + 7).Prime) :
    ∃ a b : ℕ, a + b = 609 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  ⟨0, 609, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_610 (hnp : ¬ (6 * 610 + 7).Prime) :
    ∃ a b : ℕ, a + b = 610 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  ⟨1, 609, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_611 (hnp : ¬ (6 * 611 + 7).Prime) :
    ∃ a b : ℕ, a + b = 611 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  absurd (by norm_num) hnp
private theorem exists_612 (hnp : ¬ (6 * 612 + 7).Prime) :
    ∃ a b : ℕ, a + b = 612 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  ⟨0, 612, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_613 (hnp : ¬ (6 * 613 + 7).Prime) :
    ∃ a b : ℕ, a + b = 613 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  ⟨1, 612, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_614 (hnp : ¬ (6 * 614 + 7).Prime) :
    ∃ a b : ℕ, a + b = 614 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  absurd (by norm_num) hnp
private theorem exists_615 (hnp : ¬ (6 * 615 + 7).Prime) :
    ∃ a b : ℕ, a + b = 615 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  absurd (by norm_num) hnp
private theorem exists_616 (hnp : ¬ (6 * 616 + 7).Prime) :
    ∃ a b : ℕ, a + b = 616 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  ⟨0, 616, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_617 (hnp : ¬ (6 * 617 + 7).Prime) :
    ∃ a b : ℕ, a + b = 617 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  absurd (by norm_num) hnp
private theorem exists_618 (hnp : ¬ (6 * 618 + 7).Prime) :
    ∃ a b : ℕ, a + b = 618 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  ⟨2, 616, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_619 (hnp : ¬ (6 * 619 + 7).Prime) :
    ∃ a b : ℕ, a + b = 619 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  ⟨0, 619, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_620 (hnp : ¬ (6 * 620 + 7).Prime) :
    ∃ a b : ℕ, a + b = 620 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  absurd (by norm_num) hnp
private theorem exists_621 (hnp : ¬ (6 * 621 + 7).Prime) :
    ∃ a b : ℕ, a + b = 621 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  absurd (by norm_num) hnp
private theorem exists_622 (hnp : ¬ (6 * 622 + 7).Prime) :
    ∃ a b : ℕ, a + b = 622 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  absurd (by norm_num) hnp
private theorem exists_623 (hnp : ¬ (6 * 623 + 7).Prime) :
    ∃ a b : ℕ, a + b = 623 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  ⟨4, 619, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_624 (hnp : ¬ (6 * 624 + 7).Prime) :
    ∃ a b : ℕ, a + b = 624 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  ⟨22, 602, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_625 (hnp : ¬ (6 * 625 + 7).Prime) :
    ∃ a b : ℕ, a + b = 625 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  ⟨6, 619, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_626 (hnp : ¬ (6 * 626 + 7).Prime) :
    ∃ a b : ℕ, a + b = 626 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  ⟨0, 626, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_627 (hnp : ¬ (6 * 627 + 7).Prime) :
    ∃ a b : ℕ, a + b = 627 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  absurd (by norm_num) hnp
private theorem exists_628 (hnp : ¬ (6 * 628 + 7).Prime) :
    ∃ a b : ℕ, a + b = 628 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  ⟨1, 627, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_629 (hnp : ¬ (6 * 629 + 7).Prime) :
    ∃ a b : ℕ, a + b = 629 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  ⟨0, 629, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_630 (hnp : ¬ (6 * 630 + 7).Prime) :
    ∃ a b : ℕ, a + b = 630 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  ⟨1, 629, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_631 (hnp : ¬ (6 * 631 + 7).Prime) :
    ∃ a b : ℕ, a + b = 631 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  absurd (by norm_num) hnp
private theorem exists_632 (hnp : ¬ (6 * 632 + 7).Prime) :
    ∃ a b : ℕ, a + b = 632 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  ⟨0, 632, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_633 (hnp : ¬ (6 * 633 + 7).Prime) :
    ∃ a b : ℕ, a + b = 633 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  ⟨0, 633, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_634 (hnp : ¬ (6 * 634 + 7).Prime) :
    ∃ a b : ℕ, a + b = 634 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  ⟨1, 633, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_635 (hnp : ¬ (6 * 635 + 7).Prime) :
    ∃ a b : ℕ, a + b = 635 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  ⟨2, 633, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_636 (hnp : ¬ (6 * 636 + 7).Prime) :
    ∃ a b : ℕ, a + b = 636 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  absurd (by norm_num) hnp
private theorem exists_637 (hnp : ¬ (6 * 637 + 7).Prime) :
    ∃ a b : ℕ, a + b = 637 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  ⟨1, 636, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_638 (hnp : ¬ (6 * 638 + 7).Prime) :
    ∃ a b : ℕ, a + b = 638 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  ⟨0, 638, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_639 (hnp : ¬ (6 * 639 + 7).Prime) :
    ∃ a b : ℕ, a + b = 639 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  ⟨1, 638, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_640 (hnp : ¬ (6 * 640 + 7).Prime) :
    ∃ a b : ℕ, a + b = 640 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  absurd (by norm_num) hnp
private theorem exists_641 (hnp : ¬ (6 * 641 + 7).Prime) :
    ∃ a b : ℕ, a + b = 641 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  absurd (by norm_num) hnp
private theorem exists_642 (hnp : ¬ (6 * 642 + 7).Prime) :
    ∃ a b : ℕ, a + b = 642 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  ⟨1, 641, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_643 (hnp : ¬ (6 * 643 + 7).Prime) :
    ∃ a b : ℕ, a + b = 643 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  ⟨0, 643, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_644 (hnp : ¬ (6 * 644 + 7).Prime) :
    ∃ a b : ℕ, a + b = 644 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  ⟨1, 643, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_645 (hnp : ¬ (6 * 645 + 7).Prime) :
    ∃ a b : ℕ, a + b = 645 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  absurd (by norm_num) hnp
private theorem exists_646 (hnp : ¬ (6 * 646 + 7).Prime) :
    ∃ a b : ℕ, a + b = 646 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  ⟨0, 646, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_647 (hnp : ¬ (6 * 647 + 7).Prime) :
    ∃ a b : ℕ, a + b = 647 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  absurd (by norm_num) hnp
private theorem exists_648 (hnp : ¬ (6 * 648 + 7).Prime) :
    ∃ a b : ℕ, a + b = 648 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  ⟨2, 646, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_649 (hnp : ¬ (6 * 649 + 7).Prime) :
    ∃ a b : ℕ, a + b = 649 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  ⟨6, 643, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_650 (hnp : ¬ (6 * 650 + 7).Prime) :
    ∃ a b : ℕ, a + b = 650 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  absurd (by norm_num) hnp

private theorem block_501_525 (n : ℕ) (hlo : 501 ≤ n) (hhi : n ≤ 525) (h0 : ¬ (6 * n + 7).Prime) :
    ∃ a b : ℕ, a + b = n ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime := by
  interval_cases n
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
  · exact exists_521 h0
  · exact exists_522 h0
  · exact exists_523 h0
  · exact exists_524 h0
  · exact exists_525 h0
private theorem block_526_550 (n : ℕ) (hlo : 526 ≤ n) (hhi : n ≤ 550) (h0 : ¬ (6 * n + 7).Prime) :
    ∃ a b : ℕ, a + b = n ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime := by
  interval_cases n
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
  · exact exists_546 h0
  · exact exists_547 h0
  · exact exists_548 h0
  · exact exists_549 h0
  · exact exists_550 h0
private theorem block_551_575 (n : ℕ) (hlo : 551 ≤ n) (hhi : n ≤ 575) (h0 : ¬ (6 * n + 7).Prime) :
    ∃ a b : ℕ, a + b = n ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime := by
  interval_cases n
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
  · exact exists_571 h0
  · exact exists_572 h0
  · exact exists_573 h0
  · exact exists_574 h0
  · exact exists_575 h0
private theorem block_576_600 (n : ℕ) (hlo : 576 ≤ n) (hhi : n ≤ 600) (h0 : ¬ (6 * n + 7).Prime) :
    ∃ a b : ℕ, a + b = n ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime := by
  interval_cases n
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
  · exact exists_596 h0
  · exact exists_597 h0
  · exact exists_598 h0
  · exact exists_599 h0
  · exact exists_600 h0
private theorem block_601_625 (n : ℕ) (hlo : 601 ≤ n) (hhi : n ≤ 625) (h0 : ¬ (6 * n + 7).Prime) :
    ∃ a b : ℕ, a + b = n ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime := by
  interval_cases n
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
  · exact exists_621 h0
  · exact exists_622 h0
  · exact exists_623 h0
  · exact exists_624 h0
  · exact exists_625 h0
private theorem block_626_650 (n : ℕ) (hlo : 626 ≤ n) (hhi : n ≤ 650) (h0 : ¬ (6 * n + 7).Prime) :
    ∃ a b : ℕ, a + b = n ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime := by
  interval_cases n
  · exact exists_626 h0
  · exact exists_627 h0
  · exact exists_628 h0
  · exact exists_629 h0
  · exact exists_630 h0
  · exact exists_631 h0
  · exact exists_632 h0
  · exact exists_633 h0
  · exact exists_634 h0
  · exact exists_635 h0
  · exact exists_636 h0
  · exact exists_637 h0
  · exact exists_638 h0
  · exact exists_639 h0
  · exact exists_640 h0
  · exact exists_641 h0
  · exact exists_642 h0
  · exact exists_643 h0
  · exact exists_644 h0
  · exact exists_645 h0
  · exact exists_646 h0
  · exact exists_647 h0
  · exact exists_648 h0
  · exact exists_649 h0
  · exact exists_650 h0

private theorem of_range (n : ℕ) (hlo : 501 ≤ n) (hN : n ≤ 650) (h0 : ¬ (6 * n + 7).Prime) :
    ∃ a b : ℕ, a + b = n ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime := by
  rcases Nat.lt_or_ge n 526 with h526 | h526
  · exact block_501_525 n hlo (Nat.lt_succ_iff.mp h526) h0
  rcases Nat.lt_or_ge n 551 with h551 | h551
  · exact block_526_550 n h526 (Nat.lt_succ_iff.mp h551) h0
  rcases Nat.lt_or_ge n 576 with h576 | h576
  · exact block_551_575 n h551 (Nat.lt_succ_iff.mp h576) h0
  rcases Nat.lt_or_ge n 601 with h601 | h601
  · exact block_576_600 n h576 (Nat.lt_succ_iff.mp h601) h0
  rcases Nat.lt_or_ge n 626 with h626 | h626
  · exact block_601_625 n h601 (Nat.lt_succ_iff.mp h626) h0
  exact block_626_650 n h626 hN h0

def H1 : Prop := ∀ n : ℕ, 500 < n → n ≤ 650 → ¬ (6 * n + 7).Prime → ∃ a b : ℕ, a + b = n ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime

def H2 : Prop := ∀ n : ℕ, 650 < n → ¬ (6 * n + 7).Prime → ∃ a b : ℕ, a + b = n ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime

theorem H1_holds : H1 := by
  intro n hlo hhi h0
  have hl : 501 ≤ n := by omega
  exact of_range n hl hhi h0

theorem main : H1 → H2 → OMA.R_oeis_a343974_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 n hlo a0
  by_cases hle : n ≤ 650
  · exact h1 n hlo hle a0
  · exact h2 n (by omega) a0

end OMA.R_oeis_a343974_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

import OMAReductions.R_oeis_a111252_R1_H2_R1_H2_R1_H2_R1
import Mathlib

/-! Threshold split for H2 of oeis-a111252.R1.H2.R1.H2.R1.H2.R1 at k = 650 (cases in [501, 650]). -/

namespace OMA.R_oeis_a111252_R1_H2_R1_H2_R1_H2_R1_H2_R1

private theorem exists_501 (hm : 501 % 3 = 2) (hp : (2 * 501 + 1).Prime) : ∃ p : ℕ, p.Prime ∧ 501 ^ 2 < p ∧ p < (501 + 1) ^ 2 :=
  by exact absurd hm (by decide)
private theorem exists_502 (hm : 502 % 3 = 2) (hp : (2 * 502 + 1).Prime) : ∃ p : ℕ, p.Prime ∧ 502 ^ 2 < p ∧ p < (502 + 1) ^ 2 :=
  by exact absurd hm (by decide)
private theorem exists_503 (hm : 503 % 3 = 2) (hp : (2 * 503 + 1).Prime) : ∃ p : ℕ, p.Prime ∧ 503 ^ 2 < p ∧ p < (503 + 1) ^ 2 :=
  by exact absurd hp (by norm_num)
private theorem exists_504 (hm : 504 % 3 = 2) (hp : (2 * 504 + 1).Prime) : ∃ p : ℕ, p.Prime ∧ 504 ^ 2 < p ∧ p < (504 + 1) ^ 2 :=
  by exact absurd hm (by decide)
private theorem exists_505 (hm : 505 % 3 = 2) (hp : (2 * 505 + 1).Prime) : ∃ p : ℕ, p.Prime ∧ 505 ^ 2 < p ∧ p < (505 + 1) ^ 2 :=
  by exact absurd hm (by decide)
private theorem exists_506 (hm : 506 % 3 = 2) (hp : (2 * 506 + 1).Prime) : ∃ p : ℕ, p.Prime ∧ 506 ^ 2 < p ∧ p < (506 + 1) ^ 2 :=
  ⟨256049, by norm_num, by norm_num, by norm_num⟩
private theorem exists_507 (hm : 507 % 3 = 2) (hp : (2 * 507 + 1).Prime) : ∃ p : ℕ, p.Prime ∧ 507 ^ 2 < p ∧ p < (507 + 1) ^ 2 :=
  by exact absurd hm (by decide)
private theorem exists_508 (hm : 508 % 3 = 2) (hp : (2 * 508 + 1).Prime) : ∃ p : ℕ, p.Prime ∧ 508 ^ 2 < p ∧ p < (508 + 1) ^ 2 :=
  by exact absurd hm (by decide)
private theorem exists_509 (hm : 509 % 3 = 2) (hp : (2 * 509 + 1).Prime) : ∃ p : ℕ, p.Prime ∧ 509 ^ 2 < p ∧ p < (509 + 1) ^ 2 :=
  ⟨259099, by norm_num, by norm_num, by norm_num⟩
private theorem exists_510 (hm : 510 % 3 = 2) (hp : (2 * 510 + 1).Prime) : ∃ p : ℕ, p.Prime ∧ 510 ^ 2 < p ∧ p < (510 + 1) ^ 2 :=
  by exact absurd hm (by decide)
private theorem exists_511 (hm : 511 % 3 = 2) (hp : (2 * 511 + 1).Prime) : ∃ p : ℕ, p.Prime ∧ 511 ^ 2 < p ∧ p < (511 + 1) ^ 2 :=
  by exact absurd hm (by decide)
private theorem exists_512 (hm : 512 % 3 = 2) (hp : (2 * 512 + 1).Prime) : ∃ p : ℕ, p.Prime ∧ 512 ^ 2 < p ∧ p < (512 + 1) ^ 2 :=
  by exact absurd hp (by norm_num)
private theorem exists_513 (hm : 513 % 3 = 2) (hp : (2 * 513 + 1).Prime) : ∃ p : ℕ, p.Prime ∧ 513 ^ 2 < p ∧ p < (513 + 1) ^ 2 :=
  by exact absurd hm (by decide)
private theorem exists_514 (hm : 514 % 3 = 2) (hp : (2 * 514 + 1).Prime) : ∃ p : ℕ, p.Prime ∧ 514 ^ 2 < p ∧ p < (514 + 1) ^ 2 :=
  by exact absurd hm (by decide)
private theorem exists_515 (hm : 515 % 3 = 2) (hp : (2 * 515 + 1).Prime) : ∃ p : ℕ, p.Prime ∧ 515 ^ 2 < p ∧ p < (515 + 1) ^ 2 :=
  ⟨265231, by norm_num, by norm_num, by norm_num⟩
private theorem exists_516 (hm : 516 % 3 = 2) (hp : (2 * 516 + 1).Prime) : ∃ p : ℕ, p.Prime ∧ 516 ^ 2 < p ∧ p < (516 + 1) ^ 2 :=
  by exact absurd hm (by decide)
private theorem exists_517 (hm : 517 % 3 = 2) (hp : (2 * 517 + 1).Prime) : ∃ p : ℕ, p.Prime ∧ 517 ^ 2 < p ∧ p < (517 + 1) ^ 2 :=
  by exact absurd hm (by decide)
private theorem exists_518 (hm : 518 % 3 = 2) (hp : (2 * 518 + 1).Prime) : ∃ p : ℕ, p.Prime ∧ 518 ^ 2 < p ∧ p < (518 + 1) ^ 2 :=
  by exact absurd hp (by norm_num)
private theorem exists_519 (hm : 519 % 3 = 2) (hp : (2 * 519 + 1).Prime) : ∃ p : ℕ, p.Prime ∧ 519 ^ 2 < p ∧ p < (519 + 1) ^ 2 :=
  by exact absurd hm (by decide)
private theorem exists_520 (hm : 520 % 3 = 2) (hp : (2 * 520 + 1).Prime) : ∃ p : ℕ, p.Prime ∧ 520 ^ 2 < p ∧ p < (520 + 1) ^ 2 :=
  by exact absurd hm (by decide)
private theorem exists_521 (hm : 521 % 3 = 2) (hp : (2 * 521 + 1).Prime) : ∃ p : ℕ, p.Prime ∧ 521 ^ 2 < p ∧ p < (521 + 1) ^ 2 :=
  by exact absurd hp (by norm_num)
private theorem exists_522 (hm : 522 % 3 = 2) (hp : (2 * 522 + 1).Prime) : ∃ p : ℕ, p.Prime ∧ 522 ^ 2 < p ∧ p < (522 + 1) ^ 2 :=
  by exact absurd hm (by decide)
private theorem exists_523 (hm : 523 % 3 = 2) (hp : (2 * 523 + 1).Prime) : ∃ p : ℕ, p.Prime ∧ 523 ^ 2 < p ∧ p < (523 + 1) ^ 2 :=
  by exact absurd hm (by decide)
private theorem exists_524 (hm : 524 % 3 = 2) (hp : (2 * 524 + 1).Prime) : ∃ p : ℕ, p.Prime ∧ 524 ^ 2 < p ∧ p < (524 + 1) ^ 2 :=
  ⟨274579, by norm_num, by norm_num, by norm_num⟩
private theorem exists_525 (hm : 525 % 3 = 2) (hp : (2 * 525 + 1).Prime) : ∃ p : ℕ, p.Prime ∧ 525 ^ 2 < p ∧ p < (525 + 1) ^ 2 :=
  by exact absurd hm (by decide)
private theorem exists_526 (hm : 526 % 3 = 2) (hp : (2 * 526 + 1).Prime) : ∃ p : ℕ, p.Prime ∧ 526 ^ 2 < p ∧ p < (526 + 1) ^ 2 :=
  by exact absurd hm (by decide)
private theorem exists_527 (hm : 527 % 3 = 2) (hp : (2 * 527 + 1).Prime) : ∃ p : ℕ, p.Prime ∧ 527 ^ 2 < p ∧ p < (527 + 1) ^ 2 :=
  by exact absurd hp (by norm_num)
private theorem exists_528 (hm : 528 % 3 = 2) (hp : (2 * 528 + 1).Prime) : ∃ p : ℕ, p.Prime ∧ 528 ^ 2 < p ∧ p < (528 + 1) ^ 2 :=
  by exact absurd hm (by decide)
private theorem exists_529 (hm : 529 % 3 = 2) (hp : (2 * 529 + 1).Prime) : ∃ p : ℕ, p.Prime ∧ 529 ^ 2 < p ∧ p < (529 + 1) ^ 2 :=
  by exact absurd hm (by decide)
private theorem exists_530 (hm : 530 % 3 = 2) (hp : (2 * 530 + 1).Prime) : ∃ p : ℕ, p.Prime ∧ 530 ^ 2 < p ∧ p < (530 + 1) ^ 2 :=
  ⟨280909, by norm_num, by norm_num, by norm_num⟩
private theorem exists_531 (hm : 531 % 3 = 2) (hp : (2 * 531 + 1).Prime) : ∃ p : ℕ, p.Prime ∧ 531 ^ 2 < p ∧ p < (531 + 1) ^ 2 :=
  by exact absurd hm (by decide)
private theorem exists_532 (hm : 532 % 3 = 2) (hp : (2 * 532 + 1).Prime) : ∃ p : ℕ, p.Prime ∧ 532 ^ 2 < p ∧ p < (532 + 1) ^ 2 :=
  by exact absurd hm (by decide)
private theorem exists_533 (hm : 533 % 3 = 2) (hp : (2 * 533 + 1).Prime) : ∃ p : ℕ, p.Prime ∧ 533 ^ 2 < p ∧ p < (533 + 1) ^ 2 :=
  by exact absurd hp (by norm_num)
private theorem exists_534 (hm : 534 % 3 = 2) (hp : (2 * 534 + 1).Prime) : ∃ p : ℕ, p.Prime ∧ 534 ^ 2 < p ∧ p < (534 + 1) ^ 2 :=
  by exact absurd hm (by decide)
private theorem exists_535 (hm : 535 % 3 = 2) (hp : (2 * 535 + 1).Prime) : ∃ p : ℕ, p.Prime ∧ 535 ^ 2 < p ∧ p < (535 + 1) ^ 2 :=
  by exact absurd hm (by decide)
private theorem exists_536 (hm : 536 % 3 = 2) (hp : (2 * 536 + 1).Prime) : ∃ p : ℕ, p.Prime ∧ 536 ^ 2 < p ∧ p < (536 + 1) ^ 2 :=
  by exact absurd hp (by norm_num)
private theorem exists_537 (hm : 537 % 3 = 2) (hp : (2 * 537 + 1).Prime) : ∃ p : ℕ, p.Prime ∧ 537 ^ 2 < p ∧ p < (537 + 1) ^ 2 :=
  by exact absurd hm (by decide)
private theorem exists_538 (hm : 538 % 3 = 2) (hp : (2 * 538 + 1).Prime) : ∃ p : ℕ, p.Prime ∧ 538 ^ 2 < p ∧ p < (538 + 1) ^ 2 :=
  by exact absurd hm (by decide)
private theorem exists_539 (hm : 539 % 3 = 2) (hp : (2 * 539 + 1).Prime) : ∃ p : ℕ, p.Prime ∧ 539 ^ 2 < p ∧ p < (539 + 1) ^ 2 :=
  by exact absurd hp (by norm_num)
private theorem exists_540 (hm : 540 % 3 = 2) (hp : (2 * 540 + 1).Prime) : ∃ p : ℕ, p.Prime ∧ 540 ^ 2 < p ∧ p < (540 + 1) ^ 2 :=
  by exact absurd hm (by decide)
private theorem exists_541 (hm : 541 % 3 = 2) (hp : (2 * 541 + 1).Prime) : ∃ p : ℕ, p.Prime ∧ 541 ^ 2 < p ∧ p < (541 + 1) ^ 2 :=
  by exact absurd hm (by decide)
private theorem exists_542 (hm : 542 % 3 = 2) (hp : (2 * 542 + 1).Prime) : ∃ p : ℕ, p.Prime ∧ 542 ^ 2 < p ∧ p < (542 + 1) ^ 2 :=
  by exact absurd hp (by norm_num)
private theorem exists_543 (hm : 543 % 3 = 2) (hp : (2 * 543 + 1).Prime) : ∃ p : ℕ, p.Prime ∧ 543 ^ 2 < p ∧ p < (543 + 1) ^ 2 :=
  by exact absurd hm (by decide)
private theorem exists_544 (hm : 544 % 3 = 2) (hp : (2 * 544 + 1).Prime) : ∃ p : ℕ, p.Prime ∧ 544 ^ 2 < p ∧ p < (544 + 1) ^ 2 :=
  by exact absurd hm (by decide)
private theorem exists_545 (hm : 545 % 3 = 2) (hp : (2 * 545 + 1).Prime) : ∃ p : ℕ, p.Prime ∧ 545 ^ 2 < p ∧ p < (545 + 1) ^ 2 :=
  ⟨297049, by norm_num, by norm_num, by norm_num⟩
private theorem exists_546 (hm : 546 % 3 = 2) (hp : (2 * 546 + 1).Prime) : ∃ p : ℕ, p.Prime ∧ 546 ^ 2 < p ∧ p < (546 + 1) ^ 2 :=
  by exact absurd hm (by decide)
private theorem exists_547 (hm : 547 % 3 = 2) (hp : (2 * 547 + 1).Prime) : ∃ p : ℕ, p.Prime ∧ 547 ^ 2 < p ∧ p < (547 + 1) ^ 2 :=
  by exact absurd hm (by decide)
private theorem exists_548 (hm : 548 % 3 = 2) (hp : (2 * 548 + 1).Prime) : ∃ p : ℕ, p.Prime ∧ 548 ^ 2 < p ∧ p < (548 + 1) ^ 2 :=
  ⟨300317, by norm_num, by norm_num, by norm_num⟩
private theorem exists_549 (hm : 549 % 3 = 2) (hp : (2 * 549 + 1).Prime) : ∃ p : ℕ, p.Prime ∧ 549 ^ 2 < p ∧ p < (549 + 1) ^ 2 :=
  by exact absurd hm (by decide)
private theorem exists_550 (hm : 550 % 3 = 2) (hp : (2 * 550 + 1).Prime) : ∃ p : ℕ, p.Prime ∧ 550 ^ 2 < p ∧ p < (550 + 1) ^ 2 :=
  by exact absurd hm (by decide)
private theorem exists_551 (hm : 551 % 3 = 2) (hp : (2 * 551 + 1).Prime) : ∃ p : ℕ, p.Prime ∧ 551 ^ 2 < p ∧ p < (551 + 1) ^ 2 :=
  ⟨303613, by norm_num, by norm_num, by norm_num⟩
private theorem exists_552 (hm : 552 % 3 = 2) (hp : (2 * 552 + 1).Prime) : ∃ p : ℕ, p.Prime ∧ 552 ^ 2 < p ∧ p < (552 + 1) ^ 2 :=
  by exact absurd hm (by decide)
private theorem exists_553 (hm : 553 % 3 = 2) (hp : (2 * 553 + 1).Prime) : ∃ p : ℕ, p.Prime ∧ 553 ^ 2 < p ∧ p < (553 + 1) ^ 2 :=
  by exact absurd hm (by decide)
private theorem exists_554 (hm : 554 % 3 = 2) (hp : (2 * 554 + 1).Prime) : ∃ p : ℕ, p.Prime ∧ 554 ^ 2 < p ∧ p < (554 + 1) ^ 2 :=
  ⟨306919, by norm_num, by norm_num, by norm_num⟩
private theorem exists_555 (hm : 555 % 3 = 2) (hp : (2 * 555 + 1).Prime) : ∃ p : ℕ, p.Prime ∧ 555 ^ 2 < p ∧ p < (555 + 1) ^ 2 :=
  by exact absurd hm (by decide)
private theorem exists_556 (hm : 556 % 3 = 2) (hp : (2 * 556 + 1).Prime) : ∃ p : ℕ, p.Prime ∧ 556 ^ 2 < p ∧ p < (556 + 1) ^ 2 :=
  by exact absurd hm (by decide)
private theorem exists_557 (hm : 557 % 3 = 2) (hp : (2 * 557 + 1).Prime) : ∃ p : ℕ, p.Prime ∧ 557 ^ 2 < p ∧ p < (557 + 1) ^ 2 :=
  by exact absurd hp (by norm_num)
private theorem exists_558 (hm : 558 % 3 = 2) (hp : (2 * 558 + 1).Prime) : ∃ p : ℕ, p.Prime ∧ 558 ^ 2 < p ∧ p < (558 + 1) ^ 2 :=
  by exact absurd hm (by decide)
private theorem exists_559 (hm : 559 % 3 = 2) (hp : (2 * 559 + 1).Prime) : ∃ p : ℕ, p.Prime ∧ 559 ^ 2 < p ∧ p < (559 + 1) ^ 2 :=
  by exact absurd hm (by decide)
private theorem exists_560 (hm : 560 % 3 = 2) (hp : (2 * 560 + 1).Prime) : ∃ p : ℕ, p.Prime ∧ 560 ^ 2 < p ∧ p < (560 + 1) ^ 2 :=
  by exact absurd hp (by norm_num)
private theorem exists_561 (hm : 561 % 3 = 2) (hp : (2 * 561 + 1).Prime) : ∃ p : ℕ, p.Prime ∧ 561 ^ 2 < p ∧ p < (561 + 1) ^ 2 :=
  by exact absurd hm (by decide)
private theorem exists_562 (hm : 562 % 3 = 2) (hp : (2 * 562 + 1).Prime) : ∃ p : ℕ, p.Prime ∧ 562 ^ 2 < p ∧ p < (562 + 1) ^ 2 :=
  by exact absurd hm (by decide)
private theorem exists_563 (hm : 563 % 3 = 2) (hp : (2 * 563 + 1).Prime) : ∃ p : ℕ, p.Prime ∧ 563 ^ 2 < p ∧ p < (563 + 1) ^ 2 :=
  by exact absurd hp (by norm_num)
private theorem exists_564 (hm : 564 % 3 = 2) (hp : (2 * 564 + 1).Prime) : ∃ p : ℕ, p.Prime ∧ 564 ^ 2 < p ∧ p < (564 + 1) ^ 2 :=
  by exact absurd hm (by decide)
private theorem exists_565 (hm : 565 % 3 = 2) (hp : (2 * 565 + 1).Prime) : ∃ p : ℕ, p.Prime ∧ 565 ^ 2 < p ∧ p < (565 + 1) ^ 2 :=
  by exact absurd hm (by decide)
private theorem exists_566 (hm : 566 % 3 = 2) (hp : (2 * 566 + 1).Prime) : ∃ p : ℕ, p.Prime ∧ 566 ^ 2 < p ∧ p < (566 + 1) ^ 2 :=
  by exact absurd hp (by norm_num)
private theorem exists_567 (hm : 567 % 3 = 2) (hp : (2 * 567 + 1).Prime) : ∃ p : ℕ, p.Prime ∧ 567 ^ 2 < p ∧ p < (567 + 1) ^ 2 :=
  by exact absurd hm (by decide)
private theorem exists_568 (hm : 568 % 3 = 2) (hp : (2 * 568 + 1).Prime) : ∃ p : ℕ, p.Prime ∧ 568 ^ 2 < p ∧ p < (568 + 1) ^ 2 :=
  by exact absurd hm (by decide)
private theorem exists_569 (hm : 569 % 3 = 2) (hp : (2 * 569 + 1).Prime) : ∃ p : ℕ, p.Prime ∧ 569 ^ 2 < p ∧ p < (569 + 1) ^ 2 :=
  by exact absurd hp (by norm_num)
private theorem exists_570 (hm : 570 % 3 = 2) (hp : (2 * 570 + 1).Prime) : ∃ p : ℕ, p.Prime ∧ 570 ^ 2 < p ∧ p < (570 + 1) ^ 2 :=
  by exact absurd hm (by decide)
private theorem exists_571 (hm : 571 % 3 = 2) (hp : (2 * 571 + 1).Prime) : ∃ p : ℕ, p.Prime ∧ 571 ^ 2 < p ∧ p < (571 + 1) ^ 2 :=
  by exact absurd hm (by decide)
private theorem exists_572 (hm : 572 % 3 = 2) (hp : (2 * 572 + 1).Prime) : ∃ p : ℕ, p.Prime ∧ 572 ^ 2 < p ∧ p < (572 + 1) ^ 2 :=
  by exact absurd hp (by norm_num)
private theorem exists_573 (hm : 573 % 3 = 2) (hp : (2 * 573 + 1).Prime) : ∃ p : ℕ, p.Prime ∧ 573 ^ 2 < p ∧ p < (573 + 1) ^ 2 :=
  by exact absurd hm (by decide)
private theorem exists_574 (hm : 574 % 3 = 2) (hp : (2 * 574 + 1).Prime) : ∃ p : ℕ, p.Prime ∧ 574 ^ 2 < p ∧ p < (574 + 1) ^ 2 :=
  by exact absurd hm (by decide)
private theorem exists_575 (hm : 575 % 3 = 2) (hp : (2 * 575 + 1).Prime) : ∃ p : ℕ, p.Prime ∧ 575 ^ 2 < p ∧ p < (575 + 1) ^ 2 :=
  ⟨330641, by norm_num, by norm_num, by norm_num⟩
private theorem exists_576 (hm : 576 % 3 = 2) (hp : (2 * 576 + 1).Prime) : ∃ p : ℕ, p.Prime ∧ 576 ^ 2 < p ∧ p < (576 + 1) ^ 2 :=
  by exact absurd hm (by decide)
private theorem exists_577 (hm : 577 % 3 = 2) (hp : (2 * 577 + 1).Prime) : ∃ p : ℕ, p.Prime ∧ 577 ^ 2 < p ∧ p < (577 + 1) ^ 2 :=
  by exact absurd hm (by decide)
private theorem exists_578 (hm : 578 % 3 = 2) (hp : (2 * 578 + 1).Prime) : ∃ p : ℕ, p.Prime ∧ 578 ^ 2 < p ∧ p < (578 + 1) ^ 2 :=
  by exact absurd hp (by norm_num)
private theorem exists_579 (hm : 579 % 3 = 2) (hp : (2 * 579 + 1).Prime) : ∃ p : ℕ, p.Prime ∧ 579 ^ 2 < p ∧ p < (579 + 1) ^ 2 :=
  by exact absurd hm (by decide)
private theorem exists_580 (hm : 580 % 3 = 2) (hp : (2 * 580 + 1).Prime) : ∃ p : ℕ, p.Prime ∧ 580 ^ 2 < p ∧ p < (580 + 1) ^ 2 :=
  by exact absurd hm (by decide)
private theorem exists_581 (hm : 581 % 3 = 2) (hp : (2 * 581 + 1).Prime) : ∃ p : ℕ, p.Prime ∧ 581 ^ 2 < p ∧ p < (581 + 1) ^ 2 :=
  ⟨337583, by norm_num, by norm_num, by norm_num⟩
private theorem exists_582 (hm : 582 % 3 = 2) (hp : (2 * 582 + 1).Prime) : ∃ p : ℕ, p.Prime ∧ 582 ^ 2 < p ∧ p < (582 + 1) ^ 2 :=
  by exact absurd hm (by decide)
private theorem exists_583 (hm : 583 % 3 = 2) (hp : (2 * 583 + 1).Prime) : ∃ p : ℕ, p.Prime ∧ 583 ^ 2 < p ∧ p < (583 + 1) ^ 2 :=
  by exact absurd hm (by decide)
private theorem exists_584 (hm : 584 % 3 = 2) (hp : (2 * 584 + 1).Prime) : ∃ p : ℕ, p.Prime ∧ 584 ^ 2 < p ∧ p < (584 + 1) ^ 2 :=
  by exact absurd hp (by norm_num)
private theorem exists_585 (hm : 585 % 3 = 2) (hp : (2 * 585 + 1).Prime) : ∃ p : ℕ, p.Prime ∧ 585 ^ 2 < p ∧ p < (585 + 1) ^ 2 :=
  by exact absurd hm (by decide)
private theorem exists_586 (hm : 586 % 3 = 2) (hp : (2 * 586 + 1).Prime) : ∃ p : ℕ, p.Prime ∧ 586 ^ 2 < p ∧ p < (586 + 1) ^ 2 :=
  by exact absurd hm (by decide)
private theorem exists_587 (hm : 587 % 3 = 2) (hp : (2 * 587 + 1).Prime) : ∃ p : ℕ, p.Prime ∧ 587 ^ 2 < p ∧ p < (587 + 1) ^ 2 :=
  by exact absurd hp (by norm_num)
private theorem exists_588 (hm : 588 % 3 = 2) (hp : (2 * 588 + 1).Prime) : ∃ p : ℕ, p.Prime ∧ 588 ^ 2 < p ∧ p < (588 + 1) ^ 2 :=
  by exact absurd hm (by decide)
private theorem exists_589 (hm : 589 % 3 = 2) (hp : (2 * 589 + 1).Prime) : ∃ p : ℕ, p.Prime ∧ 589 ^ 2 < p ∧ p < (589 + 1) ^ 2 :=
  by exact absurd hm (by decide)
private theorem exists_590 (hm : 590 % 3 = 2) (hp : (2 * 590 + 1).Prime) : ∃ p : ℕ, p.Prime ∧ 590 ^ 2 < p ∧ p < (590 + 1) ^ 2 :=
  ⟨348149, by norm_num, by norm_num, by norm_num⟩
private theorem exists_591 (hm : 591 % 3 = 2) (hp : (2 * 591 + 1).Prime) : ∃ p : ℕ, p.Prime ∧ 591 ^ 2 < p ∧ p < (591 + 1) ^ 2 :=
  by exact absurd hm (by decide)
private theorem exists_592 (hm : 592 % 3 = 2) (hp : (2 * 592 + 1).Prime) : ∃ p : ℕ, p.Prime ∧ 592 ^ 2 < p ∧ p < (592 + 1) ^ 2 :=
  by exact absurd hm (by decide)
private theorem exists_593 (hm : 593 % 3 = 2) (hp : (2 * 593 + 1).Prime) : ∃ p : ℕ, p.Prime ∧ 593 ^ 2 < p ∧ p < (593 + 1) ^ 2 :=
  ⟨351653, by norm_num, by norm_num, by norm_num⟩
private theorem exists_594 (hm : 594 % 3 = 2) (hp : (2 * 594 + 1).Prime) : ∃ p : ℕ, p.Prime ∧ 594 ^ 2 < p ∧ p < (594 + 1) ^ 2 :=
  by exact absurd hm (by decide)
private theorem exists_595 (hm : 595 % 3 = 2) (hp : (2 * 595 + 1).Prime) : ∃ p : ℕ, p.Prime ∧ 595 ^ 2 < p ∧ p < (595 + 1) ^ 2 :=
  by exact absurd hm (by decide)
private theorem exists_596 (hm : 596 % 3 = 2) (hp : (2 * 596 + 1).Prime) : ∃ p : ℕ, p.Prime ∧ 596 ^ 2 < p ∧ p < (596 + 1) ^ 2 :=
  ⟨355261, by norm_num, by norm_num, by norm_num⟩
private theorem exists_597 (hm : 597 % 3 = 2) (hp : (2 * 597 + 1).Prime) : ∃ p : ℕ, p.Prime ∧ 597 ^ 2 < p ∧ p < (597 + 1) ^ 2 :=
  by exact absurd hm (by decide)
private theorem exists_598 (hm : 598 % 3 = 2) (hp : (2 * 598 + 1).Prime) : ∃ p : ℕ, p.Prime ∧ 598 ^ 2 < p ∧ p < (598 + 1) ^ 2 :=
  by exact absurd hm (by decide)
private theorem exists_599 (hm : 599 % 3 = 2) (hp : (2 * 599 + 1).Prime) : ∃ p : ℕ, p.Prime ∧ 599 ^ 2 < p ∧ p < (599 + 1) ^ 2 :=
  by exact absurd hp (by norm_num)
private theorem exists_600 (hm : 600 % 3 = 2) (hp : (2 * 600 + 1).Prime) : ∃ p : ℕ, p.Prime ∧ 600 ^ 2 < p ∧ p < (600 + 1) ^ 2 :=
  by exact absurd hm (by decide)
private theorem exists_601 (hm : 601 % 3 = 2) (hp : (2 * 601 + 1).Prime) : ∃ p : ℕ, p.Prime ∧ 601 ^ 2 < p ∧ p < (601 + 1) ^ 2 :=
  by exact absurd hm (by decide)
private theorem exists_602 (hm : 602 % 3 = 2) (hp : (2 * 602 + 1).Prime) : ∃ p : ℕ, p.Prime ∧ 602 ^ 2 < p ∧ p < (602 + 1) ^ 2 :=
  by exact absurd hp (by norm_num)
private theorem exists_603 (hm : 603 % 3 = 2) (hp : (2 * 603 + 1).Prime) : ∃ p : ℕ, p.Prime ∧ 603 ^ 2 < p ∧ p < (603 + 1) ^ 2 :=
  by exact absurd hm (by decide)
private theorem exists_604 (hm : 604 % 3 = 2) (hp : (2 * 604 + 1).Prime) : ∃ p : ℕ, p.Prime ∧ 604 ^ 2 < p ∧ p < (604 + 1) ^ 2 :=
  by exact absurd hm (by decide)
private theorem exists_605 (hm : 605 % 3 = 2) (hp : (2 * 605 + 1).Prime) : ∃ p : ℕ, p.Prime ∧ 605 ^ 2 < p ∧ p < (605 + 1) ^ 2 :=
  by exact absurd hp (by norm_num)
private theorem exists_606 (hm : 606 % 3 = 2) (hp : (2 * 606 + 1).Prime) : ∃ p : ℕ, p.Prime ∧ 606 ^ 2 < p ∧ p < (606 + 1) ^ 2 :=
  by exact absurd hm (by decide)
private theorem exists_607 (hm : 607 % 3 = 2) (hp : (2 * 607 + 1).Prime) : ∃ p : ℕ, p.Prime ∧ 607 ^ 2 < p ∧ p < (607 + 1) ^ 2 :=
  by exact absurd hm (by decide)
private theorem exists_608 (hm : 608 % 3 = 2) (hp : (2 * 608 + 1).Prime) : ∃ p : ℕ, p.Prime ∧ 608 ^ 2 < p ∧ p < (608 + 1) ^ 2 :=
  ⟨369673, by norm_num, by norm_num, by norm_num⟩
private theorem exists_609 (hm : 609 % 3 = 2) (hp : (2 * 609 + 1).Prime) : ∃ p : ℕ, p.Prime ∧ 609 ^ 2 < p ∧ p < (609 + 1) ^ 2 :=
  by exact absurd hm (by decide)
private theorem exists_610 (hm : 610 % 3 = 2) (hp : (2 * 610 + 1).Prime) : ∃ p : ℕ, p.Prime ∧ 610 ^ 2 < p ∧ p < (610 + 1) ^ 2 :=
  by exact absurd hm (by decide)
private theorem exists_611 (hm : 611 % 3 = 2) (hp : (2 * 611 + 1).Prime) : ∃ p : ℕ, p.Prime ∧ 611 ^ 2 < p ∧ p < (611 + 1) ^ 2 :=
  ⟨373327, by norm_num, by norm_num, by norm_num⟩
private theorem exists_612 (hm : 612 % 3 = 2) (hp : (2 * 612 + 1).Prime) : ∃ p : ℕ, p.Prime ∧ 612 ^ 2 < p ∧ p < (612 + 1) ^ 2 :=
  by exact absurd hm (by decide)
private theorem exists_613 (hm : 613 % 3 = 2) (hp : (2 * 613 + 1).Prime) : ∃ p : ℕ, p.Prime ∧ 613 ^ 2 < p ∧ p < (613 + 1) ^ 2 :=
  by exact absurd hm (by decide)
private theorem exists_614 (hm : 614 % 3 = 2) (hp : (2 * 614 + 1).Prime) : ∃ p : ℕ, p.Prime ∧ 614 ^ 2 < p ∧ p < (614 + 1) ^ 2 :=
  ⟨377011, by norm_num, by norm_num, by norm_num⟩
private theorem exists_615 (hm : 615 % 3 = 2) (hp : (2 * 615 + 1).Prime) : ∃ p : ℕ, p.Prime ∧ 615 ^ 2 < p ∧ p < (615 + 1) ^ 2 :=
  by exact absurd hm (by decide)
private theorem exists_616 (hm : 616 % 3 = 2) (hp : (2 * 616 + 1).Prime) : ∃ p : ℕ, p.Prime ∧ 616 ^ 2 < p ∧ p < (616 + 1) ^ 2 :=
  by exact absurd hm (by decide)
private theorem exists_617 (hm : 617 % 3 = 2) (hp : (2 * 617 + 1).Prime) : ∃ p : ℕ, p.Prime ∧ 617 ^ 2 < p ∧ p < (617 + 1) ^ 2 :=
  by exact absurd hp (by norm_num)
private theorem exists_618 (hm : 618 % 3 = 2) (hp : (2 * 618 + 1).Prime) : ∃ p : ℕ, p.Prime ∧ 618 ^ 2 < p ∧ p < (618 + 1) ^ 2 :=
  by exact absurd hm (by decide)
private theorem exists_619 (hm : 619 % 3 = 2) (hp : (2 * 619 + 1).Prime) : ∃ p : ℕ, p.Prime ∧ 619 ^ 2 < p ∧ p < (619 + 1) ^ 2 :=
  by exact absurd hm (by decide)
private theorem exists_620 (hm : 620 % 3 = 2) (hp : (2 * 620 + 1).Prime) : ∃ p : ℕ, p.Prime ∧ 620 ^ 2 < p ∧ p < (620 + 1) ^ 2 :=
  by exact absurd hp (by norm_num)
private theorem exists_621 (hm : 621 % 3 = 2) (hp : (2 * 621 + 1).Prime) : ∃ p : ℕ, p.Prime ∧ 621 ^ 2 < p ∧ p < (621 + 1) ^ 2 :=
  by exact absurd hm (by decide)
private theorem exists_622 (hm : 622 % 3 = 2) (hp : (2 * 622 + 1).Prime) : ∃ p : ℕ, p.Prime ∧ 622 ^ 2 < p ∧ p < (622 + 1) ^ 2 :=
  by exact absurd hm (by decide)
private theorem exists_623 (hm : 623 % 3 = 2) (hp : (2 * 623 + 1).Prime) : ∃ p : ℕ, p.Prime ∧ 623 ^ 2 < p ∧ p < (623 + 1) ^ 2 :=
  by exact absurd hp (by norm_num)
private theorem exists_624 (hm : 624 % 3 = 2) (hp : (2 * 624 + 1).Prime) : ∃ p : ℕ, p.Prime ∧ 624 ^ 2 < p ∧ p < (624 + 1) ^ 2 :=
  by exact absurd hm (by decide)
private theorem exists_625 (hm : 625 % 3 = 2) (hp : (2 * 625 + 1).Prime) : ∃ p : ℕ, p.Prime ∧ 625 ^ 2 < p ∧ p < (625 + 1) ^ 2 :=
  by exact absurd hm (by decide)
private theorem exists_626 (hm : 626 % 3 = 2) (hp : (2 * 626 + 1).Prime) : ∃ p : ℕ, p.Prime ∧ 626 ^ 2 < p ∧ p < (626 + 1) ^ 2 :=
  by exact absurd hp (by norm_num)
private theorem exists_627 (hm : 627 % 3 = 2) (hp : (2 * 627 + 1).Prime) : ∃ p : ℕ, p.Prime ∧ 627 ^ 2 < p ∧ p < (627 + 1) ^ 2 :=
  by exact absurd hm (by decide)
private theorem exists_628 (hm : 628 % 3 = 2) (hp : (2 * 628 + 1).Prime) : ∃ p : ℕ, p.Prime ∧ 628 ^ 2 < p ∧ p < (628 + 1) ^ 2 :=
  by exact absurd hm (by decide)
private theorem exists_629 (hm : 629 % 3 = 2) (hp : (2 * 629 + 1).Prime) : ∃ p : ℕ, p.Prime ∧ 629 ^ 2 < p ∧ p < (629 + 1) ^ 2 :=
  ⟨395657, by norm_num, by norm_num, by norm_num⟩
private theorem exists_630 (hm : 630 % 3 = 2) (hp : (2 * 630 + 1).Prime) : ∃ p : ℕ, p.Prime ∧ 630 ^ 2 < p ∧ p < (630 + 1) ^ 2 :=
  by exact absurd hm (by decide)
private theorem exists_631 (hm : 631 % 3 = 2) (hp : (2 * 631 + 1).Prime) : ∃ p : ℕ, p.Prime ∧ 631 ^ 2 < p ∧ p < (631 + 1) ^ 2 :=
  by exact absurd hm (by decide)
private theorem exists_632 (hm : 632 % 3 = 2) (hp : (2 * 632 + 1).Prime) : ∃ p : ℕ, p.Prime ∧ 632 ^ 2 < p ∧ p < (632 + 1) ^ 2 :=
  by exact absurd hp (by norm_num)
private theorem exists_633 (hm : 633 % 3 = 2) (hp : (2 * 633 + 1).Prime) : ∃ p : ℕ, p.Prime ∧ 633 ^ 2 < p ∧ p < (633 + 1) ^ 2 :=
  by exact absurd hm (by decide)
private theorem exists_634 (hm : 634 % 3 = 2) (hp : (2 * 634 + 1).Prime) : ∃ p : ℕ, p.Prime ∧ 634 ^ 2 < p ∧ p < (634 + 1) ^ 2 :=
  by exact absurd hm (by decide)
private theorem exists_635 (hm : 635 % 3 = 2) (hp : (2 * 635 + 1).Prime) : ∃ p : ℕ, p.Prime ∧ 635 ^ 2 < p ∧ p < (635 + 1) ^ 2 :=
  by exact absurd hp (by norm_num)
private theorem exists_636 (hm : 636 % 3 = 2) (hp : (2 * 636 + 1).Prime) : ∃ p : ℕ, p.Prime ∧ 636 ^ 2 < p ∧ p < (636 + 1) ^ 2 :=
  by exact absurd hm (by decide)
private theorem exists_637 (hm : 637 % 3 = 2) (hp : (2 * 637 + 1).Prime) : ∃ p : ℕ, p.Prime ∧ 637 ^ 2 < p ∧ p < (637 + 1) ^ 2 :=
  by exact absurd hm (by decide)
private theorem exists_638 (hm : 638 % 3 = 2) (hp : (2 * 638 + 1).Prime) : ∃ p : ℕ, p.Prime ∧ 638 ^ 2 < p ∧ p < (638 + 1) ^ 2 :=
  ⟨407047, by norm_num, by norm_num, by norm_num⟩
private theorem exists_639 (hm : 639 % 3 = 2) (hp : (2 * 639 + 1).Prime) : ∃ p : ℕ, p.Prime ∧ 639 ^ 2 < p ∧ p < (639 + 1) ^ 2 :=
  by exact absurd hm (by decide)
private theorem exists_640 (hm : 640 % 3 = 2) (hp : (2 * 640 + 1).Prime) : ∃ p : ℕ, p.Prime ∧ 640 ^ 2 < p ∧ p < (640 + 1) ^ 2 :=
  by exact absurd hm (by decide)
private theorem exists_641 (hm : 641 % 3 = 2) (hp : (2 * 641 + 1).Prime) : ∃ p : ℕ, p.Prime ∧ 641 ^ 2 < p ∧ p < (641 + 1) ^ 2 :=
  ⟨410899, by norm_num, by norm_num, by norm_num⟩
private theorem exists_642 (hm : 642 % 3 = 2) (hp : (2 * 642 + 1).Prime) : ∃ p : ℕ, p.Prime ∧ 642 ^ 2 < p ∧ p < (642 + 1) ^ 2 :=
  by exact absurd hm (by decide)
private theorem exists_643 (hm : 643 % 3 = 2) (hp : (2 * 643 + 1).Prime) : ∃ p : ℕ, p.Prime ∧ 643 ^ 2 < p ∧ p < (643 + 1) ^ 2 :=
  by exact absurd hm (by decide)
private theorem exists_644 (hm : 644 % 3 = 2) (hp : (2 * 644 + 1).Prime) : ∃ p : ℕ, p.Prime ∧ 644 ^ 2 < p ∧ p < (644 + 1) ^ 2 :=
  ⟨414737, by norm_num, by norm_num, by norm_num⟩
private theorem exists_645 (hm : 645 % 3 = 2) (hp : (2 * 645 + 1).Prime) : ∃ p : ℕ, p.Prime ∧ 645 ^ 2 < p ∧ p < (645 + 1) ^ 2 :=
  by exact absurd hm (by decide)
private theorem exists_646 (hm : 646 % 3 = 2) (hp : (2 * 646 + 1).Prime) : ∃ p : ℕ, p.Prime ∧ 646 ^ 2 < p ∧ p < (646 + 1) ^ 2 :=
  by exact absurd hm (by decide)
private theorem exists_647 (hm : 647 % 3 = 2) (hp : (2 * 647 + 1).Prime) : ∃ p : ℕ, p.Prime ∧ 647 ^ 2 < p ∧ p < (647 + 1) ^ 2 :=
  by exact absurd hp (by norm_num)
private theorem exists_648 (hm : 648 % 3 = 2) (hp : (2 * 648 + 1).Prime) : ∃ p : ℕ, p.Prime ∧ 648 ^ 2 < p ∧ p < (648 + 1) ^ 2 :=
  by exact absurd hm (by decide)
private theorem exists_649 (hm : 649 % 3 = 2) (hp : (2 * 649 + 1).Prime) : ∃ p : ℕ, p.Prime ∧ 649 ^ 2 < p ∧ p < (649 + 1) ^ 2 :=
  by exact absurd hm (by decide)
private theorem exists_650 (hm : 650 % 3 = 2) (hp : (2 * 650 + 1).Prime) : ∃ p : ℕ, p.Prime ∧ 650 ^ 2 < p ∧ p < (650 + 1) ^ 2 :=
  ⟨422537, by norm_num, by norm_num, by norm_num⟩

private theorem block_501_525 (k : ℕ) (hlo : 501 ≤ k) (hhi : k ≤ 525) (h0 : k % 3 = 2) (h1 : (2 * k + 1).Prime) :
    ∃ p : ℕ, p.Prime ∧ k ^ 2 < p ∧ p < (k + 1) ^ 2 := by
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
private theorem block_526_550 (k : ℕ) (hlo : 526 ≤ k) (hhi : k ≤ 550) (h0 : k % 3 = 2) (h1 : (2 * k + 1).Prime) :
    ∃ p : ℕ, p.Prime ∧ k ^ 2 < p ∧ p < (k + 1) ^ 2 := by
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
private theorem block_551_575 (k : ℕ) (hlo : 551 ≤ k) (hhi : k ≤ 575) (h0 : k % 3 = 2) (h1 : (2 * k + 1).Prime) :
    ∃ p : ℕ, p.Prime ∧ k ^ 2 < p ∧ p < (k + 1) ^ 2 := by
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
private theorem block_576_600 (k : ℕ) (hlo : 576 ≤ k) (hhi : k ≤ 600) (h0 : k % 3 = 2) (h1 : (2 * k + 1).Prime) :
    ∃ p : ℕ, p.Prime ∧ k ^ 2 < p ∧ p < (k + 1) ^ 2 := by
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
private theorem block_601_625 (k : ℕ) (hlo : 601 ≤ k) (hhi : k ≤ 625) (h0 : k % 3 = 2) (h1 : (2 * k + 1).Prime) :
    ∃ p : ℕ, p.Prime ∧ k ^ 2 < p ∧ p < (k + 1) ^ 2 := by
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
private theorem block_626_650 (k : ℕ) (hlo : 626 ≤ k) (hhi : k ≤ 650) (h0 : k % 3 = 2) (h1 : (2 * k + 1).Prime) :
    ∃ p : ℕ, p.Prime ∧ k ^ 2 < p ∧ p < (k + 1) ^ 2 := by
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

private theorem of_range (k : ℕ) (hlo : 501 ≤ k) (hN : k ≤ 650) (h0 : k % 3 = 2) (h1 : (2 * k + 1).Prime) :
    ∃ p : ℕ, p.Prime ∧ k ^ 2 < p ∧ p < (k + 1) ^ 2 := by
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

def H1 : Prop := ∀ k : ℕ, 500 < k → k ≤ 650 → k % 3 = 2 → (2 * k + 1).Prime → ∃ p : ℕ, p.Prime ∧ k ^ 2 < p ∧ p < (k + 1) ^ 2

def H2 : Prop := ∀ k : ℕ, 650 < k → k % 3 = 2 → (2 * k + 1).Prime → ∃ p : ℕ, p.Prime ∧ k ^ 2 < p ∧ p < (k + 1) ^ 2

theorem H1_holds : H1 := by
  intro k hlo hhi h0 h1
  have hl : 501 ≤ k := by omega
  exact of_range k hl hhi h0 h1

theorem main : H1 → H2 → OMA.R_oeis_a111252_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 k hlo a0 a1
  by_cases hle : k ≤ 650
  · exact h1 k hlo hle a0 a1
  · exact h2 k (by omega) a0 a1

end OMA.R_oeis_a111252_R1_H2_R1_H2_R1_H2_R1_H2_R1

import OMAReductions.R_oeis_a053001_R3_H1_R1_H2_R1_H2_R1_H2_R1
import Mathlib

/-! Threshold split for H2 of oeis-a053001.R3.H1.R1.H2.R1.H2.R1.H2.R1 at N = 700. -/

namespace OMA.R_oeis_a053001_R3_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1

private theorem exists_521 : ∃ p : ℕ, p.Prime ∧ 521 ^ 2 < p ∧ p < (521 + 1) ^ 2 := ⟨271451, by norm_num, by norm_num, by norm_num⟩
private theorem exists_522 : ∃ p : ℕ, p.Prime ∧ 522 ^ 2 < p ∧ p < (522 + 1) ^ 2 := ⟨272507, by norm_num, by norm_num, by norm_num⟩
private theorem exists_523 : ∃ p : ℕ, p.Prime ∧ 523 ^ 2 < p ∧ p < (523 + 1) ^ 2 := ⟨273551, by norm_num, by norm_num, by norm_num⟩
private theorem exists_524 : ∃ p : ℕ, p.Prime ∧ 524 ^ 2 < p ∧ p < (524 + 1) ^ 2 := ⟨274579, by norm_num, by norm_num, by norm_num⟩
private theorem exists_525 : ∃ p : ℕ, p.Prime ∧ 525 ^ 2 < p ∧ p < (525 + 1) ^ 2 := ⟨275641, by norm_num, by norm_num, by norm_num⟩
private theorem exists_526 : ∃ p : ℕ, p.Prime ∧ 526 ^ 2 < p ∧ p < (526 + 1) ^ 2 := ⟨276707, by norm_num, by norm_num, by norm_num⟩
private theorem exists_527 : ∃ p : ℕ, p.Prime ∧ 527 ^ 2 < p ∧ p < (527 + 1) ^ 2 := ⟨277741, by norm_num, by norm_num, by norm_num⟩
private theorem exists_528 : ∃ p : ℕ, p.Prime ∧ 528 ^ 2 < p ∧ p < (528 + 1) ^ 2 := ⟨278801, by norm_num, by norm_num, by norm_num⟩
private theorem exists_529 : ∃ p : ℕ, p.Prime ∧ 529 ^ 2 < p ∧ p < (529 + 1) ^ 2 := ⟨279847, by norm_num, by norm_num, by norm_num⟩
private theorem exists_530 : ∃ p : ℕ, p.Prime ∧ 530 ^ 2 < p ∧ p < (530 + 1) ^ 2 := ⟨280909, by norm_num, by norm_num, by norm_num⟩
private theorem exists_531 : ∃ p : ℕ, p.Prime ∧ 531 ^ 2 < p ∧ p < (531 + 1) ^ 2 := ⟨281971, by norm_num, by norm_num, by norm_num⟩
private theorem exists_532 : ∃ p : ℕ, p.Prime ∧ 532 ^ 2 < p ∧ p < (532 + 1) ^ 2 := ⟨283027, by norm_num, by norm_num, by norm_num⟩
private theorem exists_533 : ∃ p : ℕ, p.Prime ∧ 533 ^ 2 < p ∧ p < (533 + 1) ^ 2 := ⟨284093, by norm_num, by norm_num, by norm_num⟩
private theorem exists_534 : ∃ p : ℕ, p.Prime ∧ 534 ^ 2 < p ∧ p < (534 + 1) ^ 2 := ⟨285161, by norm_num, by norm_num, by norm_num⟩
private theorem exists_535 : ∃ p : ℕ, p.Prime ∧ 535 ^ 2 < p ∧ p < (535 + 1) ^ 2 := ⟨286243, by norm_num, by norm_num, by norm_num⟩
private theorem exists_536 : ∃ p : ℕ, p.Prime ∧ 536 ^ 2 < p ∧ p < (536 + 1) ^ 2 := ⟨287297, by norm_num, by norm_num, by norm_num⟩
private theorem exists_537 : ∃ p : ℕ, p.Prime ∧ 537 ^ 2 < p ∧ p < (537 + 1) ^ 2 := ⟨288383, by norm_num, by norm_num, by norm_num⟩
private theorem exists_538 : ∃ p : ℕ, p.Prime ∧ 538 ^ 2 < p ∧ p < (538 + 1) ^ 2 := ⟨289453, by norm_num, by norm_num, by norm_num⟩
private theorem exists_539 : ∃ p : ℕ, p.Prime ∧ 539 ^ 2 < p ∧ p < (539 + 1) ^ 2 := ⟨290527, by norm_num, by norm_num, by norm_num⟩
private theorem exists_540 : ∃ p : ℕ, p.Prime ∧ 540 ^ 2 < p ∧ p < (540 + 1) ^ 2 := ⟨291619, by norm_num, by norm_num, by norm_num⟩
private theorem exists_541 : ∃ p : ℕ, p.Prime ∧ 541 ^ 2 < p ∧ p < (541 + 1) ^ 2 := ⟨292693, by norm_num, by norm_num, by norm_num⟩
private theorem exists_542 : ∃ p : ℕ, p.Prime ∧ 542 ^ 2 < p ∧ p < (542 + 1) ^ 2 := ⟨293767, by norm_num, by norm_num, by norm_num⟩
private theorem exists_543 : ∃ p : ℕ, p.Prime ∧ 543 ^ 2 < p ∧ p < (543 + 1) ^ 2 := ⟨294859, by norm_num, by norm_num, by norm_num⟩
private theorem exists_544 : ∃ p : ℕ, p.Prime ∧ 544 ^ 2 < p ∧ p < (544 + 1) ^ 2 := ⟨295937, by norm_num, by norm_num, by norm_num⟩
private theorem exists_545 : ∃ p : ℕ, p.Prime ∧ 545 ^ 2 < p ∧ p < (545 + 1) ^ 2 := ⟨297049, by norm_num, by norm_num, by norm_num⟩
private theorem exists_546 : ∃ p : ℕ, p.Prime ∧ 546 ^ 2 < p ∧ p < (546 + 1) ^ 2 := ⟨298153, by norm_num, by norm_num, by norm_num⟩
private theorem exists_547 : ∃ p : ℕ, p.Prime ∧ 547 ^ 2 < p ∧ p < (547 + 1) ^ 2 := ⟨299213, by norm_num, by norm_num, by norm_num⟩
private theorem exists_548 : ∃ p : ℕ, p.Prime ∧ 548 ^ 2 < p ∧ p < (548 + 1) ^ 2 := ⟨300317, by norm_num, by norm_num, by norm_num⟩
private theorem exists_549 : ∃ p : ℕ, p.Prime ∧ 549 ^ 2 < p ∧ p < (549 + 1) ^ 2 := ⟨301403, by norm_num, by norm_num, by norm_num⟩
private theorem exists_550 : ∃ p : ℕ, p.Prime ∧ 550 ^ 2 < p ∧ p < (550 + 1) ^ 2 := ⟨302507, by norm_num, by norm_num, by norm_num⟩
private theorem exists_551 : ∃ p : ℕ, p.Prime ∧ 551 ^ 2 < p ∧ p < (551 + 1) ^ 2 := ⟨303613, by norm_num, by norm_num, by norm_num⟩
private theorem exists_552 : ∃ p : ℕ, p.Prime ∧ 552 ^ 2 < p ∧ p < (552 + 1) ^ 2 := ⟨304709, by norm_num, by norm_num, by norm_num⟩
private theorem exists_553 : ∃ p : ℕ, p.Prime ∧ 553 ^ 2 < p ∧ p < (553 + 1) ^ 2 := ⟨305821, by norm_num, by norm_num, by norm_num⟩
private theorem exists_554 : ∃ p : ℕ, p.Prime ∧ 554 ^ 2 < p ∧ p < (554 + 1) ^ 2 := ⟨306919, by norm_num, by norm_num, by norm_num⟩
private theorem exists_555 : ∃ p : ℕ, p.Prime ∧ 555 ^ 2 < p ∧ p < (555 + 1) ^ 2 := ⟨308027, by norm_num, by norm_num, by norm_num⟩
private theorem exists_556 : ∃ p : ℕ, p.Prime ∧ 556 ^ 2 < p ∧ p < (556 + 1) ^ 2 := ⟨309137, by norm_num, by norm_num, by norm_num⟩
private theorem exists_557 : ∃ p : ℕ, p.Prime ∧ 557 ^ 2 < p ∧ p < (557 + 1) ^ 2 := ⟨310273, by norm_num, by norm_num, by norm_num⟩
private theorem exists_558 : ∃ p : ℕ, p.Prime ∧ 558 ^ 2 < p ∧ p < (558 + 1) ^ 2 := ⟨311371, by norm_num, by norm_num, by norm_num⟩
private theorem exists_559 : ∃ p : ℕ, p.Prime ∧ 559 ^ 2 < p ∧ p < (559 + 1) ^ 2 := ⟨312509, by norm_num, by norm_num, by norm_num⟩
private theorem exists_560 : ∃ p : ℕ, p.Prime ∧ 560 ^ 2 < p ∧ p < (560 + 1) ^ 2 := ⟨313603, by norm_num, by norm_num, by norm_num⟩
private theorem exists_561 : ∃ p : ℕ, p.Prime ∧ 561 ^ 2 < p ∧ p < (561 + 1) ^ 2 := ⟨314723, by norm_num, by norm_num, by norm_num⟩
private theorem exists_562 : ∃ p : ℕ, p.Prime ∧ 562 ^ 2 < p ∧ p < (562 + 1) ^ 2 := ⟨315851, by norm_num, by norm_num, by norm_num⟩
private theorem exists_563 : ∃ p : ℕ, p.Prime ∧ 563 ^ 2 < p ∧ p < (563 + 1) ^ 2 := ⟨316991, by norm_num, by norm_num, by norm_num⟩
private theorem exists_564 : ∃ p : ℕ, p.Prime ∧ 564 ^ 2 < p ∧ p < (564 + 1) ^ 2 := ⟨318103, by norm_num, by norm_num, by norm_num⟩
private theorem exists_565 : ∃ p : ℕ, p.Prime ∧ 565 ^ 2 < p ∧ p < (565 + 1) ^ 2 := ⟨319237, by norm_num, by norm_num, by norm_num⟩
private theorem exists_566 : ∃ p : ℕ, p.Prime ∧ 566 ^ 2 < p ∧ p < (566 + 1) ^ 2 := ⟨320377, by norm_num, by norm_num, by norm_num⟩
private theorem exists_567 : ∃ p : ℕ, p.Prime ∧ 567 ^ 2 < p ∧ p < (567 + 1) ^ 2 := ⟨321509, by norm_num, by norm_num, by norm_num⟩
private theorem exists_568 : ∃ p : ℕ, p.Prime ∧ 568 ^ 2 < p ∧ p < (568 + 1) ^ 2 := ⟨322627, by norm_num, by norm_num, by norm_num⟩
private theorem exists_569 : ∃ p : ℕ, p.Prime ∧ 569 ^ 2 < p ∧ p < (569 + 1) ^ 2 := ⟨323767, by norm_num, by norm_num, by norm_num⟩
private theorem exists_570 : ∃ p : ℕ, p.Prime ∧ 570 ^ 2 < p ∧ p < (570 + 1) ^ 2 := ⟨324901, by norm_num, by norm_num, by norm_num⟩
private theorem exists_571 : ∃ p : ℕ, p.Prime ∧ 571 ^ 2 < p ∧ p < (571 + 1) ^ 2 := ⟨326057, by norm_num, by norm_num, by norm_num⟩
private theorem exists_572 : ∃ p : ℕ, p.Prime ∧ 572 ^ 2 < p ∧ p < (572 + 1) ^ 2 := ⟨327193, by norm_num, by norm_num, by norm_num⟩
private theorem exists_573 : ∃ p : ℕ, p.Prime ∧ 573 ^ 2 < p ∧ p < (573 + 1) ^ 2 := ⟨328331, by norm_num, by norm_num, by norm_num⟩
private theorem exists_574 : ∃ p : ℕ, p.Prime ∧ 574 ^ 2 < p ∧ p < (574 + 1) ^ 2 := ⟨329489, by norm_num, by norm_num, by norm_num⟩
private theorem exists_575 : ∃ p : ℕ, p.Prime ∧ 575 ^ 2 < p ∧ p < (575 + 1) ^ 2 := ⟨330641, by norm_num, by norm_num, by norm_num⟩
private theorem exists_576 : ∃ p : ℕ, p.Prime ∧ 576 ^ 2 < p ∧ p < (576 + 1) ^ 2 := ⟨331777, by norm_num, by norm_num, by norm_num⟩
private theorem exists_577 : ∃ p : ℕ, p.Prime ∧ 577 ^ 2 < p ∧ p < (577 + 1) ^ 2 := ⟨332933, by norm_num, by norm_num, by norm_num⟩
private theorem exists_578 : ∃ p : ℕ, p.Prime ∧ 578 ^ 2 < p ∧ p < (578 + 1) ^ 2 := ⟨334093, by norm_num, by norm_num, by norm_num⟩
private theorem exists_579 : ∃ p : ℕ, p.Prime ∧ 579 ^ 2 < p ∧ p < (579 + 1) ^ 2 := ⟨335249, by norm_num, by norm_num, by norm_num⟩
private theorem exists_580 : ∃ p : ℕ, p.Prime ∧ 580 ^ 2 < p ∧ p < (580 + 1) ^ 2 := ⟨336403, by norm_num, by norm_num, by norm_num⟩
private theorem exists_581 : ∃ p : ℕ, p.Prime ∧ 581 ^ 2 < p ∧ p < (581 + 1) ^ 2 := ⟨337583, by norm_num, by norm_num, by norm_num⟩
private theorem exists_582 : ∃ p : ℕ, p.Prime ∧ 582 ^ 2 < p ∧ p < (582 + 1) ^ 2 := ⟨338731, by norm_num, by norm_num, by norm_num⟩
private theorem exists_583 : ∃ p : ℕ, p.Prime ∧ 583 ^ 2 < p ∧ p < (583 + 1) ^ 2 := ⟨339907, by norm_num, by norm_num, by norm_num⟩
private theorem exists_584 : ∃ p : ℕ, p.Prime ∧ 584 ^ 2 < p ∧ p < (584 + 1) ^ 2 := ⟨341057, by norm_num, by norm_num, by norm_num⟩
private theorem exists_585 : ∃ p : ℕ, p.Prime ∧ 585 ^ 2 < p ∧ p < (585 + 1) ^ 2 := ⟨342233, by norm_num, by norm_num, by norm_num⟩
private theorem exists_586 : ∃ p : ℕ, p.Prime ∧ 586 ^ 2 < p ∧ p < (586 + 1) ^ 2 := ⟨343411, by norm_num, by norm_num, by norm_num⟩
private theorem exists_587 : ∃ p : ℕ, p.Prime ∧ 587 ^ 2 < p ∧ p < (587 + 1) ^ 2 := ⟨344587, by norm_num, by norm_num, by norm_num⟩
private theorem exists_588 : ∃ p : ℕ, p.Prime ∧ 588 ^ 2 < p ∧ p < (588 + 1) ^ 2 := ⟨345749, by norm_num, by norm_num, by norm_num⟩
private theorem exists_589 : ∃ p : ℕ, p.Prime ∧ 589 ^ 2 < p ∧ p < (589 + 1) ^ 2 := ⟨346933, by norm_num, by norm_num, by norm_num⟩
private theorem exists_590 : ∃ p : ℕ, p.Prime ∧ 590 ^ 2 < p ∧ p < (590 + 1) ^ 2 := ⟨348149, by norm_num, by norm_num, by norm_num⟩
private theorem exists_591 : ∃ p : ℕ, p.Prime ∧ 591 ^ 2 < p ∧ p < (591 + 1) ^ 2 := ⟨349291, by norm_num, by norm_num, by norm_num⟩
private theorem exists_592 : ∃ p : ℕ, p.Prime ∧ 592 ^ 2 < p ∧ p < (592 + 1) ^ 2 := ⟨350503, by norm_num, by norm_num, by norm_num⟩
private theorem exists_593 : ∃ p : ℕ, p.Prime ∧ 593 ^ 2 < p ∧ p < (593 + 1) ^ 2 := ⟨351653, by norm_num, by norm_num, by norm_num⟩
private theorem exists_594 : ∃ p : ℕ, p.Prime ∧ 594 ^ 2 < p ∧ p < (594 + 1) ^ 2 := ⟨352837, by norm_num, by norm_num, by norm_num⟩
private theorem exists_595 : ∃ p : ℕ, p.Prime ∧ 595 ^ 2 < p ∧ p < (595 + 1) ^ 2 := ⟨354031, by norm_num, by norm_num, by norm_num⟩
private theorem exists_596 : ∃ p : ℕ, p.Prime ∧ 596 ^ 2 < p ∧ p < (596 + 1) ^ 2 := ⟨355261, by norm_num, by norm_num, by norm_num⟩
private theorem exists_597 : ∃ p : ℕ, p.Prime ∧ 597 ^ 2 < p ∧ p < (597 + 1) ^ 2 := ⟨356441, by norm_num, by norm_num, by norm_num⟩
private theorem exists_598 : ∃ p : ℕ, p.Prime ∧ 598 ^ 2 < p ∧ p < (598 + 1) ^ 2 := ⟨357611, by norm_num, by norm_num, by norm_num⟩
private theorem exists_599 : ∃ p : ℕ, p.Prime ∧ 599 ^ 2 < p ∧ p < (599 + 1) ^ 2 := ⟨358811, by norm_num, by norm_num, by norm_num⟩
private theorem exists_600 : ∃ p : ℕ, p.Prime ∧ 600 ^ 2 < p ∧ p < (600 + 1) ^ 2 := ⟨360007, by norm_num, by norm_num, by norm_num⟩
private theorem exists_601 : ∃ p : ℕ, p.Prime ∧ 601 ^ 2 < p ∧ p < (601 + 1) ^ 2 := ⟨361211, by norm_num, by norm_num, by norm_num⟩
private theorem exists_602 : ∃ p : ℕ, p.Prime ∧ 602 ^ 2 < p ∧ p < (602 + 1) ^ 2 := ⟨362407, by norm_num, by norm_num, by norm_num⟩
private theorem exists_603 : ∃ p : ℕ, p.Prime ∧ 603 ^ 2 < p ∧ p < (603 + 1) ^ 2 := ⟨363611, by norm_num, by norm_num, by norm_num⟩
private theorem exists_604 : ∃ p : ℕ, p.Prime ∧ 604 ^ 2 < p ∧ p < (604 + 1) ^ 2 := ⟨364829, by norm_num, by norm_num, by norm_num⟩
private theorem exists_605 : ∃ p : ℕ, p.Prime ∧ 605 ^ 2 < p ∧ p < (605 + 1) ^ 2 := ⟨366029, by norm_num, by norm_num, by norm_num⟩
private theorem exists_606 : ∃ p : ℕ, p.Prime ∧ 606 ^ 2 < p ∧ p < (606 + 1) ^ 2 := ⟨367243, by norm_num, by norm_num, by norm_num⟩
private theorem exists_607 : ∃ p : ℕ, p.Prime ∧ 607 ^ 2 < p ∧ p < (607 + 1) ^ 2 := ⟨368453, by norm_num, by norm_num, by norm_num⟩
private theorem exists_608 : ∃ p : ℕ, p.Prime ∧ 608 ^ 2 < p ∧ p < (608 + 1) ^ 2 := ⟨369673, by norm_num, by norm_num, by norm_num⟩
private theorem exists_609 : ∃ p : ℕ, p.Prime ∧ 609 ^ 2 < p ∧ p < (609 + 1) ^ 2 := ⟨370883, by norm_num, by norm_num, by norm_num⟩
private theorem exists_610 : ∃ p : ℕ, p.Prime ∧ 610 ^ 2 < p ∧ p < (610 + 1) ^ 2 := ⟨372107, by norm_num, by norm_num, by norm_num⟩
private theorem exists_611 : ∃ p : ℕ, p.Prime ∧ 611 ^ 2 < p ∧ p < (611 + 1) ^ 2 := ⟨373327, by norm_num, by norm_num, by norm_num⟩
private theorem exists_612 : ∃ p : ℕ, p.Prime ∧ 612 ^ 2 < p ∧ p < (612 + 1) ^ 2 := ⟨374557, by norm_num, by norm_num, by norm_num⟩
private theorem exists_613 : ∃ p : ℕ, p.Prime ∧ 613 ^ 2 < p ∧ p < (613 + 1) ^ 2 := ⟨375773, by norm_num, by norm_num, by norm_num⟩
private theorem exists_614 : ∃ p : ℕ, p.Prime ∧ 614 ^ 2 < p ∧ p < (614 + 1) ^ 2 := ⟨377011, by norm_num, by norm_num, by norm_num⟩
private theorem exists_615 : ∃ p : ℕ, p.Prime ∧ 615 ^ 2 < p ∧ p < (615 + 1) ^ 2 := ⟨378229, by norm_num, by norm_num, by norm_num⟩
private theorem exists_616 : ∃ p : ℕ, p.Prime ∧ 616 ^ 2 < p ∧ p < (616 + 1) ^ 2 := ⟨379459, by norm_num, by norm_num, by norm_num⟩
private theorem exists_617 : ∃ p : ℕ, p.Prime ∧ 617 ^ 2 < p ∧ p < (617 + 1) ^ 2 := ⟨380707, by norm_num, by norm_num, by norm_num⟩
private theorem exists_618 : ∃ p : ℕ, p.Prime ∧ 618 ^ 2 < p ∧ p < (618 + 1) ^ 2 := ⟨381937, by norm_num, by norm_num, by norm_num⟩
private theorem exists_619 : ∃ p : ℕ, p.Prime ∧ 619 ^ 2 < p ∧ p < (619 + 1) ^ 2 := ⟨383171, by norm_num, by norm_num, by norm_num⟩
private theorem exists_620 : ∃ p : ℕ, p.Prime ∧ 620 ^ 2 < p ∧ p < (620 + 1) ^ 2 := ⟨384403, by norm_num, by norm_num, by norm_num⟩
private theorem exists_621 : ∃ p : ℕ, p.Prime ∧ 621 ^ 2 < p ∧ p < (621 + 1) ^ 2 := ⟨385657, by norm_num, by norm_num, by norm_num⟩
private theorem exists_622 : ∃ p : ℕ, p.Prime ∧ 622 ^ 2 < p ∧ p < (622 + 1) ^ 2 := ⟨386887, by norm_num, by norm_num, by norm_num⟩
private theorem exists_623 : ∃ p : ℕ, p.Prime ∧ 623 ^ 2 < p ∧ p < (623 + 1) ^ 2 := ⟨388133, by norm_num, by norm_num, by norm_num⟩
private theorem exists_624 : ∃ p : ℕ, p.Prime ∧ 624 ^ 2 < p ∧ p < (624 + 1) ^ 2 := ⟨389381, by norm_num, by norm_num, by norm_num⟩
private theorem exists_625 : ∃ p : ℕ, p.Prime ∧ 625 ^ 2 < p ∧ p < (625 + 1) ^ 2 := ⟨390647, by norm_num, by norm_num, by norm_num⟩
private theorem exists_626 : ∃ p : ℕ, p.Prime ∧ 626 ^ 2 < p ∧ p < (626 + 1) ^ 2 := ⟨391879, by norm_num, by norm_num, by norm_num⟩
private theorem exists_627 : ∃ p : ℕ, p.Prime ∧ 627 ^ 2 < p ∧ p < (627 + 1) ^ 2 := ⟨393137, by norm_num, by norm_num, by norm_num⟩
private theorem exists_628 : ∃ p : ℕ, p.Prime ∧ 628 ^ 2 < p ∧ p < (628 + 1) ^ 2 := ⟨394393, by norm_num, by norm_num, by norm_num⟩
private theorem exists_629 : ∃ p : ℕ, p.Prime ∧ 629 ^ 2 < p ∧ p < (629 + 1) ^ 2 := ⟨395657, by norm_num, by norm_num, by norm_num⟩
private theorem exists_630 : ∃ p : ℕ, p.Prime ∧ 630 ^ 2 < p ∧ p < (630 + 1) ^ 2 := ⟨396919, by norm_num, by norm_num, by norm_num⟩
private theorem exists_631 : ∃ p : ℕ, p.Prime ∧ 631 ^ 2 < p ∧ p < (631 + 1) ^ 2 := ⟨398171, by norm_num, by norm_num, by norm_num⟩
private theorem exists_632 : ∃ p : ℕ, p.Prime ∧ 632 ^ 2 < p ∧ p < (632 + 1) ^ 2 := ⟨399433, by norm_num, by norm_num, by norm_num⟩
private theorem exists_633 : ∃ p : ℕ, p.Prime ∧ 633 ^ 2 < p ∧ p < (633 + 1) ^ 2 := ⟨400703, by norm_num, by norm_num, by norm_num⟩
private theorem exists_634 : ∃ p : ℕ, p.Prime ∧ 634 ^ 2 < p ∧ p < (634 + 1) ^ 2 := ⟨401957, by norm_num, by norm_num, by norm_num⟩
private theorem exists_635 : ∃ p : ℕ, p.Prime ∧ 635 ^ 2 < p ∧ p < (635 + 1) ^ 2 := ⟨403241, by norm_num, by norm_num, by norm_num⟩
private theorem exists_636 : ∃ p : ℕ, p.Prime ∧ 636 ^ 2 < p ∧ p < (636 + 1) ^ 2 := ⟨404497, by norm_num, by norm_num, by norm_num⟩
private theorem exists_637 : ∃ p : ℕ, p.Prime ∧ 637 ^ 2 < p ∧ p < (637 + 1) ^ 2 := ⟨405781, by norm_num, by norm_num, by norm_num⟩
private theorem exists_638 : ∃ p : ℕ, p.Prime ∧ 638 ^ 2 < p ∧ p < (638 + 1) ^ 2 := ⟨407047, by norm_num, by norm_num, by norm_num⟩
private theorem exists_639 : ∃ p : ℕ, p.Prime ∧ 639 ^ 2 < p ∧ p < (639 + 1) ^ 2 := ⟨408337, by norm_num, by norm_num, by norm_num⟩
private theorem exists_640 : ∃ p : ℕ, p.Prime ∧ 640 ^ 2 < p ∧ p < (640 + 1) ^ 2 := ⟨409609, by norm_num, by norm_num, by norm_num⟩
private theorem exists_641 : ∃ p : ℕ, p.Prime ∧ 641 ^ 2 < p ∧ p < (641 + 1) ^ 2 := ⟨410899, by norm_num, by norm_num, by norm_num⟩
private theorem exists_642 : ∃ p : ℕ, p.Prime ∧ 642 ^ 2 < p ∧ p < (642 + 1) ^ 2 := ⟨412171, by norm_num, by norm_num, by norm_num⟩
private theorem exists_643 : ∃ p : ℕ, p.Prime ∧ 643 ^ 2 < p ∧ p < (643 + 1) ^ 2 := ⟨413461, by norm_num, by norm_num, by norm_num⟩
private theorem exists_644 : ∃ p : ℕ, p.Prime ∧ 644 ^ 2 < p ∧ p < (644 + 1) ^ 2 := ⟨414737, by norm_num, by norm_num, by norm_num⟩
private theorem exists_645 : ∃ p : ℕ, p.Prime ∧ 645 ^ 2 < p ∧ p < (645 + 1) ^ 2 := ⟨416071, by norm_num, by norm_num, by norm_num⟩
private theorem exists_646 : ∃ p : ℕ, p.Prime ∧ 646 ^ 2 < p ∧ p < (646 + 1) ^ 2 := ⟨417317, by norm_num, by norm_num, by norm_num⟩
private theorem exists_647 : ∃ p : ℕ, p.Prime ∧ 647 ^ 2 < p ∧ p < (647 + 1) ^ 2 := ⟨418631, by norm_num, by norm_num, by norm_num⟩
private theorem exists_648 : ∃ p : ℕ, p.Prime ∧ 648 ^ 2 < p ∧ p < (648 + 1) ^ 2 := ⟨419921, by norm_num, by norm_num, by norm_num⟩
private theorem exists_649 : ∃ p : ℕ, p.Prime ∧ 649 ^ 2 < p ∧ p < (649 + 1) ^ 2 := ⟨421207, by norm_num, by norm_num, by norm_num⟩
private theorem exists_650 : ∃ p : ℕ, p.Prime ∧ 650 ^ 2 < p ∧ p < (650 + 1) ^ 2 := ⟨422537, by norm_num, by norm_num, by norm_num⟩
private theorem exists_651 : ∃ p : ℕ, p.Prime ∧ 651 ^ 2 < p ∧ p < (651 + 1) ^ 2 := ⟨423803, by norm_num, by norm_num, by norm_num⟩
private theorem exists_652 : ∃ p : ℕ, p.Prime ∧ 652 ^ 2 < p ∧ p < (652 + 1) ^ 2 := ⟨425107, by norm_num, by norm_num, by norm_num⟩
private theorem exists_653 : ∃ p : ℕ, p.Prime ∧ 653 ^ 2 < p ∧ p < (653 + 1) ^ 2 := ⟨426421, by norm_num, by norm_num, by norm_num⟩
private theorem exists_654 : ∃ p : ℕ, p.Prime ∧ 654 ^ 2 < p ∧ p < (654 + 1) ^ 2 := ⟨427717, by norm_num, by norm_num, by norm_num⟩
private theorem exists_655 : ∃ p : ℕ, p.Prime ∧ 655 ^ 2 < p ∧ p < (655 + 1) ^ 2 := ⟨429043, by norm_num, by norm_num, by norm_num⟩
private theorem exists_656 : ∃ p : ℕ, p.Prime ∧ 656 ^ 2 < p ∧ p < (656 + 1) ^ 2 := ⟨430343, by norm_num, by norm_num, by norm_num⟩
private theorem exists_657 : ∃ p : ℕ, p.Prime ∧ 657 ^ 2 < p ∧ p < (657 + 1) ^ 2 := ⟨431657, by norm_num, by norm_num, by norm_num⟩
private theorem exists_658 : ∃ p : ℕ, p.Prime ∧ 658 ^ 2 < p ∧ p < (658 + 1) ^ 2 := ⟨432979, by norm_num, by norm_num, by norm_num⟩
private theorem exists_659 : ∃ p : ℕ, p.Prime ∧ 659 ^ 2 < p ∧ p < (659 + 1) ^ 2 := ⟨434293, by norm_num, by norm_num, by norm_num⟩
private theorem exists_660 : ∃ p : ℕ, p.Prime ∧ 660 ^ 2 < p ∧ p < (660 + 1) ^ 2 := ⟨435619, by norm_num, by norm_num, by norm_num⟩
private theorem exists_661 : ∃ p : ℕ, p.Prime ∧ 661 ^ 2 < p ∧ p < (661 + 1) ^ 2 := ⟨436957, by norm_num, by norm_num, by norm_num⟩
private theorem exists_662 : ∃ p : ℕ, p.Prime ∧ 662 ^ 2 < p ∧ p < (662 + 1) ^ 2 := ⟨438253, by norm_num, by norm_num, by norm_num⟩
private theorem exists_663 : ∃ p : ℕ, p.Prime ∧ 663 ^ 2 < p ∧ p < (663 + 1) ^ 2 := ⟨439573, by norm_num, by norm_num, by norm_num⟩
private theorem exists_664 : ∃ p : ℕ, p.Prime ∧ 664 ^ 2 < p ∧ p < (664 + 1) ^ 2 := ⟨440903, by norm_num, by norm_num, by norm_num⟩
private theorem exists_665 : ∃ p : ℕ, p.Prime ∧ 665 ^ 2 < p ∧ p < (665 + 1) ^ 2 := ⟨442229, by norm_num, by norm_num, by norm_num⟩
private theorem exists_666 : ∃ p : ℕ, p.Prime ∧ 666 ^ 2 < p ∧ p < (666 + 1) ^ 2 := ⟨443561, by norm_num, by norm_num, by norm_num⟩
private theorem exists_667 : ∃ p : ℕ, p.Prime ∧ 667 ^ 2 < p ∧ p < (667 + 1) ^ 2 := ⟨444893, by norm_num, by norm_num, by norm_num⟩
private theorem exists_668 : ∃ p : ℕ, p.Prime ∧ 668 ^ 2 < p ∧ p < (668 + 1) ^ 2 := ⟨446227, by norm_num, by norm_num, by norm_num⟩
private theorem exists_669 : ∃ p : ℕ, p.Prime ∧ 669 ^ 2 < p ∧ p < (669 + 1) ^ 2 := ⟨447569, by norm_num, by norm_num, by norm_num⟩
private theorem exists_670 : ∃ p : ℕ, p.Prime ∧ 670 ^ 2 < p ∧ p < (670 + 1) ^ 2 := ⟨448907, by norm_num, by norm_num, by norm_num⟩
private theorem exists_671 : ∃ p : ℕ, p.Prime ∧ 671 ^ 2 < p ∧ p < (671 + 1) ^ 2 := ⟨450257, by norm_num, by norm_num, by norm_num⟩
private theorem exists_672 : ∃ p : ℕ, p.Prime ∧ 672 ^ 2 < p ∧ p < (672 + 1) ^ 2 := ⟨451601, by norm_num, by norm_num, by norm_num⟩
private theorem exists_673 : ∃ p : ℕ, p.Prime ∧ 673 ^ 2 < p ∧ p < (673 + 1) ^ 2 := ⟨452953, by norm_num, by norm_num, by norm_num⟩
private theorem exists_674 : ∃ p : ℕ, p.Prime ∧ 674 ^ 2 < p ∧ p < (674 + 1) ^ 2 := ⟨454277, by norm_num, by norm_num, by norm_num⟩
private theorem exists_675 : ∃ p : ℕ, p.Prime ∧ 675 ^ 2 < p ∧ p < (675 + 1) ^ 2 := ⟨455627, by norm_num, by norm_num, by norm_num⟩
private theorem exists_676 : ∃ p : ℕ, p.Prime ∧ 676 ^ 2 < p ∧ p < (676 + 1) ^ 2 := ⟨456979, by norm_num, by norm_num, by norm_num⟩
private theorem exists_677 : ∃ p : ℕ, p.Prime ∧ 677 ^ 2 < p ∧ p < (677 + 1) ^ 2 := ⟨458333, by norm_num, by norm_num, by norm_num⟩
private theorem exists_678 : ∃ p : ℕ, p.Prime ∧ 678 ^ 2 < p ∧ p < (678 + 1) ^ 2 := ⟨459691, by norm_num, by norm_num, by norm_num⟩
private theorem exists_679 : ∃ p : ℕ, p.Prime ∧ 679 ^ 2 < p ∧ p < (679 + 1) ^ 2 := ⟨461051, by norm_num, by norm_num, by norm_num⟩
private theorem exists_680 : ∃ p : ℕ, p.Prime ∧ 680 ^ 2 < p ∧ p < (680 + 1) ^ 2 := ⟨462401, by norm_num, by norm_num, by norm_num⟩
private theorem exists_681 : ∃ p : ℕ, p.Prime ∧ 681 ^ 2 < p ∧ p < (681 + 1) ^ 2 := ⟨463763, by norm_num, by norm_num, by norm_num⟩
private theorem exists_682 : ∃ p : ℕ, p.Prime ∧ 682 ^ 2 < p ∧ p < (682 + 1) ^ 2 := ⟨465133, by norm_num, by norm_num, by norm_num⟩
private theorem exists_683 : ∃ p : ℕ, p.Prime ∧ 683 ^ 2 < p ∧ p < (683 + 1) ^ 2 := ⟨466517, by norm_num, by norm_num, by norm_num⟩
private theorem exists_684 : ∃ p : ℕ, p.Prime ∧ 684 ^ 2 < p ∧ p < (684 + 1) ^ 2 := ⟨467867, by norm_num, by norm_num, by norm_num⟩
private theorem exists_685 : ∃ p : ℕ, p.Prime ∧ 685 ^ 2 < p ∧ p < (685 + 1) ^ 2 := ⟨469229, by norm_num, by norm_num, by norm_num⟩
private theorem exists_686 : ∃ p : ℕ, p.Prime ∧ 686 ^ 2 < p ∧ p < (686 + 1) ^ 2 := ⟨470597, by norm_num, by norm_num, by norm_num⟩
private theorem exists_687 : ∃ p : ℕ, p.Prime ∧ 687 ^ 2 < p ∧ p < (687 + 1) ^ 2 := ⟨471997, by norm_num, by norm_num, by norm_num⟩
private theorem exists_688 : ∃ p : ℕ, p.Prime ∧ 688 ^ 2 < p ∧ p < (688 + 1) ^ 2 := ⟨473351, by norm_num, by norm_num, by norm_num⟩
private theorem exists_689 : ∃ p : ℕ, p.Prime ∧ 689 ^ 2 < p ∧ p < (689 + 1) ^ 2 := ⟨474737, by norm_num, by norm_num, by norm_num⟩
private theorem exists_690 : ∃ p : ℕ, p.Prime ∧ 690 ^ 2 < p ∧ p < (690 + 1) ^ 2 := ⟨476101, by norm_num, by norm_num, by norm_num⟩
private theorem exists_691 : ∃ p : ℕ, p.Prime ∧ 691 ^ 2 < p ∧ p < (691 + 1) ^ 2 := ⟨477497, by norm_num, by norm_num, by norm_num⟩
private theorem exists_692 : ∃ p : ℕ, p.Prime ∧ 692 ^ 2 < p ∧ p < (692 + 1) ^ 2 := ⟨478871, by norm_num, by norm_num, by norm_num⟩
private theorem exists_693 : ∃ p : ℕ, p.Prime ∧ 693 ^ 2 < p ∧ p < (693 + 1) ^ 2 := ⟨480287, by norm_num, by norm_num, by norm_num⟩
private theorem exists_694 : ∃ p : ℕ, p.Prime ∧ 694 ^ 2 < p ∧ p < (694 + 1) ^ 2 := ⟨481639, by norm_num, by norm_num, by norm_num⟩
private theorem exists_695 : ∃ p : ℕ, p.Prime ∧ 695 ^ 2 < p ∧ p < (695 + 1) ^ 2 := ⟨483031, by norm_num, by norm_num, by norm_num⟩
private theorem exists_696 : ∃ p : ℕ, p.Prime ∧ 696 ^ 2 < p ∧ p < (696 + 1) ^ 2 := ⟨484417, by norm_num, by norm_num, by norm_num⟩
private theorem exists_697 : ∃ p : ℕ, p.Prime ∧ 697 ^ 2 < p ∧ p < (697 + 1) ^ 2 := ⟨485819, by norm_num, by norm_num, by norm_num⟩
private theorem exists_698 : ∃ p : ℕ, p.Prime ∧ 698 ^ 2 < p ∧ p < (698 + 1) ^ 2 := ⟨487211, by norm_num, by norm_num, by norm_num⟩
private theorem exists_699 : ∃ p : ℕ, p.Prime ∧ 699 ^ 2 < p ∧ p < (699 + 1) ^ 2 := ⟨488603, by norm_num, by norm_num, by norm_num⟩
private theorem exists_700 : ∃ p : ℕ, p.Prime ∧ 700 ^ 2 < p ∧ p < (700 + 1) ^ 2 := ⟨490001, by norm_num, by norm_num, by norm_num⟩

private theorem block_521_545 (N : ℕ) (hlo : 521 ≤ N) (hhi : N ≤ 545) :
    ∃ p : ℕ, p.Prime ∧ N ^ 2 < p ∧ p < (N + 1) ^ 2 := by
  interval_cases N
  · exact exists_521
  · exact exists_522
  · exact exists_523
  · exact exists_524
  · exact exists_525
  · exact exists_526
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

private theorem block_546_570 (N : ℕ) (hlo : 546 ≤ N) (hhi : N ≤ 570) :
    ∃ p : ℕ, p.Prime ∧ N ^ 2 < p ∧ p < (N + 1) ^ 2 := by
  interval_cases N
  · exact exists_546
  · exact exists_547
  · exact exists_548
  · exact exists_549
  · exact exists_550
  · exact exists_551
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

private theorem block_571_595 (N : ℕ) (hlo : 571 ≤ N) (hhi : N ≤ 595) :
    ∃ p : ℕ, p.Prime ∧ N ^ 2 < p ∧ p < (N + 1) ^ 2 := by
  interval_cases N
  · exact exists_571
  · exact exists_572
  · exact exists_573
  · exact exists_574
  · exact exists_575
  · exact exists_576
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

private theorem block_596_620 (N : ℕ) (hlo : 596 ≤ N) (hhi : N ≤ 620) :
    ∃ p : ℕ, p.Prime ∧ N ^ 2 < p ∧ p < (N + 1) ^ 2 := by
  interval_cases N
  · exact exists_596
  · exact exists_597
  · exact exists_598
  · exact exists_599
  · exact exists_600
  · exact exists_601
  · exact exists_602
  · exact exists_603
  · exact exists_604
  · exact exists_605
  · exact exists_606
  · exact exists_607
  · exact exists_608
  · exact exists_609
  · exact exists_610
  · exact exists_611
  · exact exists_612
  · exact exists_613
  · exact exists_614
  · exact exists_615
  · exact exists_616
  · exact exists_617
  · exact exists_618
  · exact exists_619
  · exact exists_620

private theorem block_621_645 (N : ℕ) (hlo : 621 ≤ N) (hhi : N ≤ 645) :
    ∃ p : ℕ, p.Prime ∧ N ^ 2 < p ∧ p < (N + 1) ^ 2 := by
  interval_cases N
  · exact exists_621
  · exact exists_622
  · exact exists_623
  · exact exists_624
  · exact exists_625
  · exact exists_626
  · exact exists_627
  · exact exists_628
  · exact exists_629
  · exact exists_630
  · exact exists_631
  · exact exists_632
  · exact exists_633
  · exact exists_634
  · exact exists_635
  · exact exists_636
  · exact exists_637
  · exact exists_638
  · exact exists_639
  · exact exists_640
  · exact exists_641
  · exact exists_642
  · exact exists_643
  · exact exists_644
  · exact exists_645

private theorem block_646_670 (N : ℕ) (hlo : 646 ≤ N) (hhi : N ≤ 670) :
    ∃ p : ℕ, p.Prime ∧ N ^ 2 < p ∧ p < (N + 1) ^ 2 := by
  interval_cases N
  · exact exists_646
  · exact exists_647
  · exact exists_648
  · exact exists_649
  · exact exists_650
  · exact exists_651
  · exact exists_652
  · exact exists_653
  · exact exists_654
  · exact exists_655
  · exact exists_656
  · exact exists_657
  · exact exists_658
  · exact exists_659
  · exact exists_660
  · exact exists_661
  · exact exists_662
  · exact exists_663
  · exact exists_664
  · exact exists_665
  · exact exists_666
  · exact exists_667
  · exact exists_668
  · exact exists_669
  · exact exists_670

private theorem block_671_695 (N : ℕ) (hlo : 671 ≤ N) (hhi : N ≤ 695) :
    ∃ p : ℕ, p.Prime ∧ N ^ 2 < p ∧ p < (N + 1) ^ 2 := by
  interval_cases N
  · exact exists_671
  · exact exists_672
  · exact exists_673
  · exact exists_674
  · exact exists_675
  · exact exists_676
  · exact exists_677
  · exact exists_678
  · exact exists_679
  · exact exists_680
  · exact exists_681
  · exact exists_682
  · exact exists_683
  · exact exists_684
  · exact exists_685
  · exact exists_686
  · exact exists_687
  · exact exists_688
  · exact exists_689
  · exact exists_690
  · exact exists_691
  · exact exists_692
  · exact exists_693
  · exact exists_694
  · exact exists_695

private theorem block_696_700 (N : ℕ) (hlo : 696 ≤ N) (hhi : N ≤ 700) :
    ∃ p : ℕ, p.Prime ∧ N ^ 2 < p ∧ p < (N + 1) ^ 2 := by
  interval_cases N
  · exact exists_696
  · exact exists_697
  · exact exists_698
  · exact exists_699
  · exact exists_700

private theorem of_range (N : ℕ) (hlo : 521 ≤ N) (hN : N ≤ 700) :
    ∃ p : ℕ, p.Prime ∧ N ^ 2 < p ∧ p < (N + 1) ^ 2 := by
  rcases Nat.lt_or_ge N 546 with h546 | h546
  · exact block_521_545 N hlo (Nat.lt_succ_iff.mp h546)
  have hlo := h546
  rcases Nat.lt_or_ge N 571 with h571 | h571
  · exact block_546_570 N hlo (Nat.lt_succ_iff.mp h571)
  have hlo := h571
  rcases Nat.lt_or_ge N 596 with h596 | h596
  · exact block_571_595 N hlo (Nat.lt_succ_iff.mp h596)
  have hlo := h596
  rcases Nat.lt_or_ge N 621 with h621 | h621
  · exact block_596_620 N hlo (Nat.lt_succ_iff.mp h621)
  have hlo := h621
  rcases Nat.lt_or_ge N 646 with h646 | h646
  · exact block_621_645 N hlo (Nat.lt_succ_iff.mp h646)
  have hlo := h646
  rcases Nat.lt_or_ge N 671 with h671 | h671
  · exact block_646_670 N hlo (Nat.lt_succ_iff.mp h671)
  have hlo := h671
  rcases Nat.lt_or_ge N 696 with h696 | h696
  · exact block_671_695 N hlo (Nat.lt_succ_iff.mp h696)
  have hlo := h696
  exact block_696_700 N hlo hN

def H1 : Prop := ∀ N : ℕ, 520 < N → N ≤ 700 → N < 10 ^ 12 → ∃ p : ℕ, p.Prime ∧ N ^ 2 < p ∧ p < (N + 1) ^ 2

def H2 : Prop := ∀ N : ℕ, 700 < N → N < 10 ^ 12 → ∃ p : ℕ, p.Prime ∧ N ^ 2 < p ∧ p < (N + 1) ^ 2

theorem H1_holds : H1 := by
  intro N hlo hhi h0
  have hl : 521 ≤ N := by omega
  exact of_range N hl hhi

theorem main : H1 → H2 → OMA.R_oeis_a053001_R3_H1_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 N hlo a0
  by_cases hle : N ≤ 700
  · exact h1 N hlo hle a0
  · exact h2 N (by omega) a0

end OMA.R_oeis_a053001_R3_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1

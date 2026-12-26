import OMAReductions.R_oeis_a072341_R1_H2_R1_H2_R1_H2_R1_H2_R1
import Mathlib

/-! Threshold split for H2 of oeis-a072341.R1.H2.R1.H2.R1.H2.R1.H2.R1 at n = 680 (cases in [531, 680]). -/

namespace OMA.R_oeis_a072341_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

open OMA.S_oeis_a072341

private theorem exists_531 (_h1 : 1 ≤ 531) :
    ∃ k : ℕ, k ≤ 531 ∧ Nat.Prime (k * sigma 531 + 1) := by
  refine ⟨3, by norm_num, ?_⟩
  have hs : sigma 531 = 780 := by set_option maxRecDepth 100000 in decide
  rw [hs]
  norm_num
private theorem exists_532 (_h1 : 1 ≤ 532) :
    ∃ k : ℕ, k ≤ 532 ∧ Nat.Prime (k * sigma 532 + 1) := by
  refine ⟨3, by norm_num, ?_⟩
  have hs : sigma 532 = 1120 := by set_option maxRecDepth 100000 in decide
  rw [hs]
  norm_num
private theorem exists_533 (_h1 : 1 ≤ 533) :
    ∃ k : ℕ, k ≤ 533 ∧ Nat.Prime (k * sigma 533 + 1) := by
  refine ⟨6, by norm_num, ?_⟩
  have hs : sigma 533 = 588 := by set_option maxRecDepth 100000 in decide
  rw [hs]
  norm_num
private theorem exists_534 (_h1 : 1 ≤ 534) :
    ∃ k : ℕ, k ≤ 534 ∧ Nat.Prime (k * sigma 534 + 1) := by
  refine ⟨2, by norm_num, ?_⟩
  have hs : sigma 534 = 1080 := by set_option maxRecDepth 100000 in decide
  rw [hs]
  norm_num
private theorem exists_535 (_h1 : 1 ≤ 535) :
    ∃ k : ℕ, k ≤ 535 ∧ Nat.Prime (k * sigma 535 + 1) := by
  refine ⟨2, by norm_num, ?_⟩
  have hs : sigma 535 = 648 := by set_option maxRecDepth 100000 in decide
  rw [hs]
  norm_num
private theorem exists_536 (_h1 : 1 ≤ 536) :
    ∃ k : ℕ, k ≤ 536 ∧ Nat.Prime (k * sigma 536 + 1) := by
  refine ⟨1, by norm_num, ?_⟩
  have hs : sigma 536 = 1020 := by set_option maxRecDepth 100000 in decide
  rw [hs]
  norm_num
private theorem exists_537 (_h1 : 1 ≤ 537) :
    ∃ k : ℕ, k ≤ 537 ∧ Nat.Prime (k * sigma 537 + 1) := by
  refine ⟨3, by norm_num, ?_⟩
  have hs : sigma 537 = 720 := by set_option maxRecDepth 100000 in decide
  rw [hs]
  norm_num
private theorem exists_538 (_h1 : 1 ≤ 538) :
    ∃ k : ℕ, k ≤ 538 ∧ Nat.Prime (k * sigma 538 + 1) := by
  refine ⟨1, by norm_num, ?_⟩
  have hs : sigma 538 = 810 := by set_option maxRecDepth 100000 in decide
  rw [hs]
  norm_num
private theorem exists_539 (_h1 : 1 ≤ 539) :
    ∃ k : ℕ, k ≤ 539 ∧ Nat.Prime (k * sigma 539 + 1) := by
  refine ⟨3, by norm_num, ?_⟩
  have hs : sigma 539 = 684 := by set_option maxRecDepth 100000 in decide
  rw [hs]
  norm_num
private theorem exists_540 (_h1 : 1 ≤ 540) :
    ∃ k : ℕ, k ≤ 540 ∧ Nat.Prime (k * sigma 540 + 1) := by
  refine ⟨2, by norm_num, ?_⟩
  have hs : sigma 540 = 1680 := by set_option maxRecDepth 100000 in decide
  rw [hs]
  norm_num
private theorem exists_541 (_h1 : 1 ≤ 541) :
    ∃ k : ℕ, k ≤ 541 ∧ Nat.Prime (k * sigma 541 + 1) := by
  refine ⟨3, by norm_num, ?_⟩
  have hs : sigma 541 = 542 := by set_option maxRecDepth 100000 in decide
  rw [hs]
  norm_num
private theorem exists_542 (_h1 : 1 ≤ 542) :
    ∃ k : ℕ, k ≤ 542 ∧ Nat.Prime (k * sigma 542 + 1) := by
  refine ⟨8, by norm_num, ?_⟩
  have hs : sigma 542 = 816 := by set_option maxRecDepth 100000 in decide
  rw [hs]
  norm_num
private theorem exists_543 (_h1 : 1 ≤ 543) :
    ∃ k : ℕ, k ≤ 543 ∧ Nat.Prime (k * sigma 543 + 1) := by
  refine ⟨9, by norm_num, ?_⟩
  have hs : sigma 543 = 728 := by set_option maxRecDepth 100000 in decide
  rw [hs]
  norm_num
private theorem exists_544 (_h1 : 1 ≤ 544) :
    ∃ k : ℕ, k ≤ 544 ∧ Nat.Prime (k * sigma 544 + 1) := by
  refine ⟨2, by norm_num, ?_⟩
  have hs : sigma 544 = 1134 := by set_option maxRecDepth 100000 in decide
  rw [hs]
  norm_num
private theorem exists_545 (_h1 : 1 ≤ 545) :
    ∃ k : ℕ, k ≤ 545 ∧ Nat.Prime (k * sigma 545 + 1) := by
  refine ⟨1, by norm_num, ?_⟩
  have hs : sigma 545 = 660 := by set_option maxRecDepth 100000 in decide
  rw [hs]
  norm_num
private theorem exists_546 (_h1 : 1 ≤ 546) :
    ∃ k : ℕ, k ≤ 546 ∧ Nat.Prime (k * sigma 546 + 1) := by
  refine ⟨2, by norm_num, ?_⟩
  have hs : sigma 546 = 1344 := by set_option maxRecDepth 100000 in decide
  rw [hs]
  norm_num
private theorem exists_547 (_h1 : 1 ≤ 547) :
    ∃ k : ℕ, k ≤ 547 ∧ Nat.Prime (k * sigma 547 + 1) := by
  refine ⟨2, by norm_num, ?_⟩
  have hs : sigma 547 = 548 := by set_option maxRecDepth 100000 in decide
  rw [hs]
  norm_num
private theorem exists_548 (_h1 : 1 ≤ 548) :
    ∃ k : ℕ, k ≤ 548 ∧ Nat.Prime (k * sigma 548 + 1) := by
  refine ⟨1, by norm_num, ?_⟩
  have hs : sigma 548 = 966 := by set_option maxRecDepth 100000 in decide
  rw [hs]
  norm_num
private theorem exists_549 (_h1 : 1 ≤ 549) :
    ∃ k : ℕ, k ≤ 549 ∧ Nat.Prime (k * sigma 549 + 1) := by
  refine ⟨2, by norm_num, ?_⟩
  have hs : sigma 549 = 806 := by set_option maxRecDepth 100000 in decide
  rw [hs]
  norm_num
private theorem exists_550 (_h1 : 1 ≤ 550) :
    ∃ k : ℕ, k ≤ 550 ∧ Nat.Prime (k * sigma 550 + 1) := by
  refine ⟨1, by norm_num, ?_⟩
  have hs : sigma 550 = 1116 := by set_option maxRecDepth 100000 in decide
  rw [hs]
  norm_num
private theorem exists_551 (_h1 : 1 ≤ 551) :
    ∃ k : ℕ, k ≤ 551 ∧ Nat.Prime (k * sigma 551 + 1) := by
  refine ⟨1, by norm_num, ?_⟩
  have hs : sigma 551 = 600 := by set_option maxRecDepth 100000 in decide
  rw [hs]
  norm_num
private theorem exists_552 (_h1 : 1 ≤ 552) :
    ∃ k : ℕ, k ≤ 552 ∧ Nat.Prime (k * sigma 552 + 1) := by
  refine ⟨6, by norm_num, ?_⟩
  have hs : sigma 552 = 1440 := by set_option maxRecDepth 100000 in decide
  rw [hs]
  norm_num
private theorem exists_553 (_h1 : 1 ≤ 553) :
    ∃ k : ℕ, k ≤ 553 ∧ Nat.Prime (k * sigma 553 + 1) := by
  refine ⟨1, by norm_num, ?_⟩
  have hs : sigma 553 = 640 := by set_option maxRecDepth 100000 in decide
  rw [hs]
  norm_num
private theorem exists_554 (_h1 : 1 ≤ 554) :
    ∃ k : ℕ, k ≤ 554 ∧ Nat.Prime (k * sigma 554 + 1) := by
  refine ⟨2, by norm_num, ?_⟩
  have hs : sigma 554 = 834 := by set_option maxRecDepth 100000 in decide
  rw [hs]
  norm_num
private theorem exists_555 (_h1 : 1 ≤ 555) :
    ∃ k : ℕ, k ≤ 555 ∧ Nat.Prime (k * sigma 555 + 1) := by
  refine ⟨5, by norm_num, ?_⟩
  have hs : sigma 555 = 912 := by set_option maxRecDepth 100000 in decide
  rw [hs]
  norm_num
private theorem exists_556 (_h1 : 1 ≤ 556) :
    ∃ k : ℕ, k ≤ 556 ∧ Nat.Prime (k * sigma 556 + 1) := by
  refine ⟨6, by norm_num, ?_⟩
  have hs : sigma 556 = 980 := by set_option maxRecDepth 100000 in decide
  rw [hs]
  norm_num
private theorem exists_557 (_h1 : 1 ≤ 557) :
    ∃ k : ℕ, k ≤ 557 ∧ Nat.Prime (k * sigma 557 + 1) := by
  refine ⟨2, by norm_num, ?_⟩
  have hs : sigma 557 = 558 := by set_option maxRecDepth 100000 in decide
  rw [hs]
  norm_num
private theorem exists_558 (_h1 : 1 ≤ 558) :
    ∃ k : ℕ, k ≤ 558 ∧ Nat.Prime (k * sigma 558 + 1) := by
  refine ⟨1, by norm_num, ?_⟩
  have hs : sigma 558 = 1248 := by set_option maxRecDepth 100000 in decide
  rw [hs]
  norm_num
private theorem exists_559 (_h1 : 1 ≤ 559) :
    ∃ k : ℕ, k ≤ 559 ∧ Nat.Prime (k * sigma 559 + 1) := by
  refine ⟨1, by norm_num, ?_⟩
  have hs : sigma 559 = 616 := by set_option maxRecDepth 100000 in decide
  rw [hs]
  norm_num
private theorem exists_560 (_h1 : 1 ≤ 560) :
    ∃ k : ℕ, k ≤ 560 ∧ Nat.Prime (k * sigma 560 + 1) := by
  refine ⟨1, by norm_num, ?_⟩
  have hs : sigma 560 = 1488 := by set_option maxRecDepth 100000 in decide
  rw [hs]
  norm_num
private theorem exists_561 (_h1 : 1 ≤ 561) :
    ∃ k : ℕ, k ≤ 561 ∧ Nat.Prime (k * sigma 561 + 1) := by
  refine ⟨3, by norm_num, ?_⟩
  have hs : sigma 561 = 864 := by set_option maxRecDepth 100000 in decide
  rw [hs]
  norm_num
private theorem exists_562 (_h1 : 1 ≤ 562) :
    ∃ k : ℕ, k ≤ 562 ∧ Nat.Prime (k * sigma 562 + 1) := by
  refine ⟨2, by norm_num, ?_⟩
  have hs : sigma 562 = 846 := by set_option maxRecDepth 100000 in decide
  rw [hs]
  norm_num
private theorem exists_563 (_h1 : 1 ≤ 563) :
    ∃ k : ℕ, k ≤ 563 ∧ Nat.Prime (k * sigma 563 + 1) := by
  refine ⟨2, by norm_num, ?_⟩
  have hs : sigma 563 = 564 := by set_option maxRecDepth 100000 in decide
  rw [hs]
  norm_num
private theorem exists_564 (_h1 : 1 ≤ 564) :
    ∃ k : ℕ, k ≤ 564 ∧ Nat.Prime (k * sigma 564 + 1) := by
  refine ⟨2, by norm_num, ?_⟩
  have hs : sigma 564 = 1344 := by set_option maxRecDepth 100000 in decide
  rw [hs]
  norm_num
private theorem exists_565 (_h1 : 1 ≤ 565) :
    ∃ k : ℕ, k ≤ 565 ∧ Nat.Prime (k * sigma 565 + 1) := by
  refine ⟨3, by norm_num, ?_⟩
  have hs : sigma 565 = 684 := by set_option maxRecDepth 100000 in decide
  rw [hs]
  norm_num
private theorem exists_566 (_h1 : 1 ≤ 566) :
    ∃ k : ℕ, k ≤ 566 ∧ Nat.Prime (k * sigma 566 + 1) := by
  refine ⟨1, by norm_num, ?_⟩
  have hs : sigma 566 = 852 := by set_option maxRecDepth 100000 in decide
  rw [hs]
  norm_num
private theorem exists_567 (_h1 : 1 ≤ 567) :
    ∃ k : ℕ, k ≤ 567 ∧ Nat.Prime (k * sigma 567 + 1) := by
  refine ⟨9, by norm_num, ?_⟩
  have hs : sigma 567 = 968 := by set_option maxRecDepth 100000 in decide
  rw [hs]
  norm_num
private theorem exists_568 (_h1 : 1 ≤ 568) :
    ∃ k : ℕ, k ≤ 568 ∧ Nat.Prime (k * sigma 568 + 1) := by
  refine ⟨2, by norm_num, ?_⟩
  have hs : sigma 568 = 1080 := by set_option maxRecDepth 100000 in decide
  rw [hs]
  norm_num
private theorem exists_569 (_h1 : 1 ≤ 569) :
    ∃ k : ℕ, k ≤ 569 ∧ Nat.Prime (k * sigma 569 + 1) := by
  refine ⟨1, by norm_num, ?_⟩
  have hs : sigma 569 = 570 := by set_option maxRecDepth 100000 in decide
  rw [hs]
  norm_num
private theorem exists_570 (_h1 : 1 ≤ 570) :
    ∃ k : ℕ, k ≤ 570 ∧ Nat.Prime (k * sigma 570 + 1) := by
  refine ⟨6, by norm_num, ?_⟩
  have hs : sigma 570 = 1440 := by set_option maxRecDepth 100000 in decide
  rw [hs]
  norm_num
private theorem exists_571 (_h1 : 1 ≤ 571) :
    ∃ k : ℕ, k ≤ 571 ∧ Nat.Prime (k * sigma 571 + 1) := by
  refine ⟨5, by norm_num, ?_⟩
  have hs : sigma 571 = 572 := by set_option maxRecDepth 100000 in decide
  rw [hs]
  norm_num
private theorem exists_572 (_h1 : 1 ≤ 572) :
    ∃ k : ℕ, k ≤ 572 ∧ Nat.Prime (k * sigma 572 + 1) := by
  refine ⟨3, by norm_num, ?_⟩
  have hs : sigma 572 = 1176 := by set_option maxRecDepth 100000 in decide
  rw [hs]
  norm_num
private theorem exists_573 (_h1 : 1 ≤ 573) :
    ∃ k : ℕ, k ≤ 573 ∧ Nat.Prime (k * sigma 573 + 1) := by
  refine ⟨1, by norm_num, ?_⟩
  have hs : sigma 573 = 768 := by set_option maxRecDepth 100000 in decide
  rw [hs]
  norm_num
private theorem exists_574 (_h1 : 1 ≤ 574) :
    ∃ k : ℕ, k ≤ 574 ∧ Nat.Prime (k * sigma 574 + 1) := by
  refine ⟨1, by norm_num, ?_⟩
  have hs : sigma 574 = 1008 := by set_option maxRecDepth 100000 in decide
  rw [hs]
  norm_num
private theorem exists_575 (_h1 : 1 ≤ 575) :
    ∃ k : ℕ, k ≤ 575 ∧ Nat.Prime (k * sigma 575 + 1) := by
  refine ⟨2, by norm_num, ?_⟩
  have hs : sigma 575 = 744 := by set_option maxRecDepth 100000 in decide
  rw [hs]
  norm_num
private theorem exists_576 (_h1 : 1 ≤ 576) :
    ∃ k : ℕ, k ≤ 576 ∧ Nat.Prime (k * sigma 576 + 1) := by
  refine ⟨6, by norm_num, ?_⟩
  have hs : sigma 576 = 1651 := by set_option maxRecDepth 100000 in decide
  rw [hs]
  norm_num
private theorem exists_577 (_h1 : 1 ≤ 577) :
    ∃ k : ℕ, k ≤ 577 ∧ Nat.Prime (k * sigma 577 + 1) := by
  refine ⟨6, by norm_num, ?_⟩
  have hs : sigma 577 = 578 := by set_option maxRecDepth 100000 in decide
  rw [hs]
  norm_num
private theorem exists_578 (_h1 : 1 ≤ 578) :
    ∃ k : ℕ, k ≤ 578 ∧ Nat.Prime (k * sigma 578 + 1) := by
  refine ⟨6, by norm_num, ?_⟩
  have hs : sigma 578 = 921 := by set_option maxRecDepth 100000 in decide
  rw [hs]
  norm_num
private theorem exists_579 (_h1 : 1 ≤ 579) :
    ∃ k : ℕ, k ≤ 579 ∧ Nat.Prime (k * sigma 579 + 1) := by
  refine ⟨2, by norm_num, ?_⟩
  have hs : sigma 579 = 776 := by set_option maxRecDepth 100000 in decide
  rw [hs]
  norm_num
private theorem exists_580 (_h1 : 1 ≤ 580) :
    ∃ k : ℕ, k ≤ 580 ∧ Nat.Prime (k * sigma 580 + 1) := by
  refine ⟨2, by norm_num, ?_⟩
  have hs : sigma 580 = 1260 := by set_option maxRecDepth 100000 in decide
  rw [hs]
  norm_num
private theorem exists_581 (_h1 : 1 ≤ 581) :
    ∃ k : ℕ, k ≤ 581 ∧ Nat.Prime (k * sigma 581 + 1) := by
  refine ⟨1, by norm_num, ?_⟩
  have hs : sigma 581 = 672 := by set_option maxRecDepth 100000 in decide
  rw [hs]
  norm_num
private theorem exists_582 (_h1 : 1 ≤ 582) :
    ∃ k : ℕ, k ≤ 582 ∧ Nat.Prime (k * sigma 582 + 1) := by
  refine ⟨3, by norm_num, ?_⟩
  have hs : sigma 582 = 1176 := by set_option maxRecDepth 100000 in decide
  rw [hs]
  norm_num
private theorem exists_583 (_h1 : 1 ≤ 583) :
    ∃ k : ℕ, k ≤ 583 ∧ Nat.Prime (k * sigma 583 + 1) := by
  refine ⟨2, by norm_num, ?_⟩
  have hs : sigma 583 = 648 := by set_option maxRecDepth 100000 in decide
  rw [hs]
  norm_num
private theorem exists_584 (_h1 : 1 ≤ 584) :
    ∃ k : ℕ, k ≤ 584 ∧ Nat.Prime (k * sigma 584 + 1) := by
  refine ⟨2, by norm_num, ?_⟩
  have hs : sigma 584 = 1110 := by set_option maxRecDepth 100000 in decide
  rw [hs]
  norm_num
private theorem exists_585 (_h1 : 1 ≤ 585) :
    ∃ k : ℕ, k ≤ 585 ∧ Nat.Prime (k * sigma 585 + 1) := by
  refine ⟨1, by norm_num, ?_⟩
  have hs : sigma 585 = 1092 := by set_option maxRecDepth 100000 in decide
  rw [hs]
  norm_num
private theorem exists_586 (_h1 : 1 ≤ 586) :
    ∃ k : ℕ, k ≤ 586 ∧ Nat.Prime (k * sigma 586 + 1) := by
  refine ⟨1, by norm_num, ?_⟩
  have hs : sigma 586 = 882 := by set_option maxRecDepth 100000 in decide
  rw [hs]
  norm_num
private theorem exists_587 (_h1 : 1 ≤ 587) :
    ∃ k : ℕ, k ≤ 587 ∧ Nat.Prime (k * sigma 587 + 1) := by
  refine ⟨6, by norm_num, ?_⟩
  have hs : sigma 587 = 588 := by set_option maxRecDepth 100000 in decide
  rw [hs]
  norm_num
private theorem exists_588 (_h1 : 1 ≤ 588) :
    ∃ k : ℕ, k ≤ 588 ∧ Nat.Prime (k * sigma 588 + 1) := by
  refine ⟨1, by norm_num, ?_⟩
  have hs : sigma 588 = 1596 := by set_option maxRecDepth 100000 in decide
  rw [hs]
  norm_num
private theorem exists_589 (_h1 : 1 ≤ 589) :
    ∃ k : ℕ, k ≤ 589 ∧ Nat.Prime (k * sigma 589 + 1) := by
  refine ⟨1, by norm_num, ?_⟩
  have hs : sigma 589 = 640 := by set_option maxRecDepth 100000 in decide
  rw [hs]
  norm_num
private theorem exists_590 (_h1 : 1 ≤ 590) :
    ∃ k : ℕ, k ≤ 590 ∧ Nat.Prime (k * sigma 590 + 1) := by
  refine ⟨2, by norm_num, ?_⟩
  have hs : sigma 590 = 1080 := by set_option maxRecDepth 100000 in decide
  rw [hs]
  norm_num
private theorem exists_591 (_h1 : 1 ≤ 591) :
    ∃ k : ℕ, k ≤ 591 ∧ Nat.Prime (k * sigma 591 + 1) := by
  refine ⟨3, by norm_num, ?_⟩
  have hs : sigma 591 = 792 := by set_option maxRecDepth 100000 in decide
  rw [hs]
  norm_num
private theorem exists_592 (_h1 : 1 ≤ 592) :
    ∃ k : ℕ, k ≤ 592 ∧ Nat.Prime (k * sigma 592 + 1) := by
  refine ⟨2, by norm_num, ?_⟩
  have hs : sigma 592 = 1178 := by set_option maxRecDepth 100000 in decide
  rw [hs]
  norm_num
private theorem exists_593 (_h1 : 1 ≤ 593) :
    ∃ k : ℕ, k ≤ 593 ∧ Nat.Prime (k * sigma 593 + 1) := by
  refine ⟨3, by norm_num, ?_⟩
  have hs : sigma 593 = 594 := by set_option maxRecDepth 100000 in decide
  rw [hs]
  norm_num
private theorem exists_594 (_h1 : 1 ≤ 594) :
    ∃ k : ℕ, k ≤ 594 ∧ Nat.Prime (k * sigma 594 + 1) := by
  refine ⟨6, by norm_num, ?_⟩
  have hs : sigma 594 = 1440 := by set_option maxRecDepth 100000 in decide
  rw [hs]
  norm_num
private theorem exists_595 (_h1 : 1 ≤ 595) :
    ∃ k : ℕ, k ≤ 595 ∧ Nat.Prime (k * sigma 595 + 1) := by
  refine ⟨3, by norm_num, ?_⟩
  have hs : sigma 595 = 864 := by set_option maxRecDepth 100000 in decide
  rw [hs]
  norm_num
private theorem exists_596 (_h1 : 1 ≤ 596) :
    ∃ k : ℕ, k ≤ 596 ∧ Nat.Prime (k * sigma 596 + 1) := by
  refine ⟨1, by norm_num, ?_⟩
  have hs : sigma 596 = 1050 := by set_option maxRecDepth 100000 in decide
  rw [hs]
  norm_num
private theorem exists_597 (_h1 : 1 ≤ 597) :
    ∃ k : ℕ, k ≤ 597 ∧ Nat.Prime (k * sigma 597 + 1) := by
  refine ⟨2, by norm_num, ?_⟩
  have hs : sigma 597 = 800 := by set_option maxRecDepth 100000 in decide
  rw [hs]
  norm_num
private theorem exists_598 (_h1 : 1 ≤ 598) :
    ∃ k : ℕ, k ≤ 598 ∧ Nat.Prime (k * sigma 598 + 1) := by
  refine ⟨1, by norm_num, ?_⟩
  have hs : sigma 598 = 1008 := by set_option maxRecDepth 100000 in decide
  rw [hs]
  norm_num
private theorem exists_599 (_h1 : 1 ≤ 599) :
    ∃ k : ℕ, k ≤ 599 ∧ Nat.Prime (k * sigma 599 + 1) := by
  refine ⟨1, by norm_num, ?_⟩
  have hs : sigma 599 = 600 := by set_option maxRecDepth 100000 in decide
  rw [hs]
  norm_num
private theorem exists_600 (_h1 : 1 ≤ 600) :
    ∃ k : ℕ, k ≤ 600 ∧ Nat.Prime (k * sigma 600 + 1) := by
  refine ⟨1, by norm_num, ?_⟩
  have hs : sigma 600 = 1860 := by set_option maxRecDepth 100000 in decide
  rw [hs]
  norm_num
private theorem exists_601 (_h1 : 1 ≤ 601) :
    ∃ k : ℕ, k ≤ 601 ∧ Nat.Prime (k * sigma 601 + 1) := by
  refine ⟨5, by norm_num, ?_⟩
  have hs : sigma 601 = 602 := by set_option maxRecDepth 100000 in decide
  rw [hs]
  norm_num
private theorem exists_602 (_h1 : 1 ≤ 602) :
    ∃ k : ℕ, k ≤ 602 ∧ Nat.Prime (k * sigma 602 + 1) := by
  refine ⟨2, by norm_num, ?_⟩
  have hs : sigma 602 = 1056 := by set_option maxRecDepth 100000 in decide
  rw [hs]
  norm_num
private theorem exists_603 (_h1 : 1 ≤ 603) :
    ∃ k : ℕ, k ≤ 603 ∧ Nat.Prime (k * sigma 603 + 1) := by
  refine ⟨5, by norm_num, ?_⟩
  have hs : sigma 603 = 884 := by set_option maxRecDepth 100000 in decide
  rw [hs]
  norm_num
private theorem exists_604 (_h1 : 1 ≤ 604) :
    ∃ k : ℕ, k ≤ 604 ∧ Nat.Prime (k * sigma 604 + 1) := by
  refine ⟨2, by norm_num, ?_⟩
  have hs : sigma 604 = 1064 := by set_option maxRecDepth 100000 in decide
  rw [hs]
  norm_num
private theorem exists_605 (_h1 : 1 ≤ 605) :
    ∃ k : ℕ, k ≤ 605 ∧ Nat.Prime (k * sigma 605 + 1) := by
  refine ⟨2, by norm_num, ?_⟩
  have hs : sigma 605 = 798 := by set_option maxRecDepth 100000 in decide
  rw [hs]
  norm_num
private theorem exists_606 (_h1 : 1 ≤ 606) :
    ∃ k : ℕ, k ≤ 606 ∧ Nat.Prime (k * sigma 606 + 1) := by
  refine ⟨3, by norm_num, ?_⟩
  have hs : sigma 606 = 1224 := by set_option maxRecDepth 100000 in decide
  rw [hs]
  norm_num
private theorem exists_607 (_h1 : 1 ≤ 607) :
    ∃ k : ℕ, k ≤ 607 ∧ Nat.Prime (k * sigma 607 + 1) := by
  refine ⟨2, by norm_num, ?_⟩
  have hs : sigma 607 = 608 := by set_option maxRecDepth 100000 in decide
  rw [hs]
  norm_num
private theorem exists_608 (_h1 : 1 ≤ 608) :
    ∃ k : ℕ, k ≤ 608 ∧ Nat.Prime (k * sigma 608 + 1) := by
  refine ⟨2, by norm_num, ?_⟩
  have hs : sigma 608 = 1260 := by set_option maxRecDepth 100000 in decide
  rw [hs]
  norm_num
private theorem exists_609 (_h1 : 1 ≤ 609) :
    ∃ k : ℕ, k ≤ 609 ∧ Nat.Prime (k * sigma 609 + 1) := by
  refine ⟨5, by norm_num, ?_⟩
  have hs : sigma 609 = 960 := by set_option maxRecDepth 100000 in decide
  rw [hs]
  norm_num
private theorem exists_610 (_h1 : 1 ≤ 610) :
    ∃ k : ℕ, k ≤ 610 ∧ Nat.Prime (k * sigma 610 + 1) := by
  refine ⟨1, by norm_num, ?_⟩
  have hs : sigma 610 = 1116 := by set_option maxRecDepth 100000 in decide
  rw [hs]
  norm_num
private theorem exists_611 (_h1 : 1 ≤ 611) :
    ∃ k : ℕ, k ≤ 611 ∧ Nat.Prime (k * sigma 611 + 1) := by
  refine ⟨1, by norm_num, ?_⟩
  have hs : sigma 611 = 672 := by set_option maxRecDepth 100000 in decide
  rw [hs]
  norm_num
private theorem exists_612 (_h1 : 1 ≤ 612) :
    ∃ k : ℕ, k ≤ 612 ∧ Nat.Prime (k * sigma 612 + 1) := by
  refine ⟨4, by norm_num, ?_⟩
  have hs : sigma 612 = 1638 := by set_option maxRecDepth 100000 in decide
  rw [hs]
  norm_num
private theorem exists_613 (_h1 : 1 ≤ 613) :
    ∃ k : ℕ, k ≤ 613 ∧ Nat.Prime (k * sigma 613 + 1) := by
  refine ⟨2, by norm_num, ?_⟩
  have hs : sigma 613 = 614 := by set_option maxRecDepth 100000 in decide
  rw [hs]
  norm_num
private theorem exists_614 (_h1 : 1 ≤ 614) :
    ∃ k : ℕ, k ≤ 614 ∧ Nat.Prime (k * sigma 614 + 1) := by
  refine ⟨4, by norm_num, ?_⟩
  have hs : sigma 614 = 924 := by set_option maxRecDepth 100000 in decide
  rw [hs]
  norm_num
private theorem exists_615 (_h1 : 1 ≤ 615) :
    ∃ k : ℕ, k ≤ 615 ∧ Nat.Prime (k * sigma 615 + 1) := by
  refine ⟨1, by norm_num, ?_⟩
  have hs : sigma 615 = 1008 := by set_option maxRecDepth 100000 in decide
  rw [hs]
  norm_num
private theorem exists_616 (_h1 : 1 ≤ 616) :
    ∃ k : ℕ, k ≤ 616 ∧ Nat.Prime (k * sigma 616 + 1) := by
  refine ⟨6, by norm_num, ?_⟩
  have hs : sigma 616 = 1440 := by set_option maxRecDepth 100000 in decide
  rw [hs]
  norm_num
private theorem exists_617 (_h1 : 1 ≤ 617) :
    ∃ k : ℕ, k ≤ 617 ∧ Nat.Prime (k * sigma 617 + 1) := by
  refine ⟨1, by norm_num, ?_⟩
  have hs : sigma 617 = 618 := by set_option maxRecDepth 100000 in decide
  rw [hs]
  norm_num
private theorem exists_618 (_h1 : 1 ≤ 618) :
    ∃ k : ℕ, k ≤ 618 ∧ Nat.Prime (k * sigma 618 + 1) := by
  refine ⟨1, by norm_num, ?_⟩
  have hs : sigma 618 = 1248 := by set_option maxRecDepth 100000 in decide
  rw [hs]
  norm_num
private theorem exists_619 (_h1 : 1 ≤ 619) :
    ∃ k : ℕ, k ≤ 619 ∧ Nat.Prime (k * sigma 619 + 1) := by
  refine ⟨3, by norm_num, ?_⟩
  have hs : sigma 619 = 620 := by set_option maxRecDepth 100000 in decide
  rw [hs]
  norm_num
private theorem exists_620 (_h1 : 1 ≤ 620) :
    ∃ k : ℕ, k ≤ 620 ∧ Nat.Prime (k * sigma 620 + 1) := by
  refine ⟨2, by norm_num, ?_⟩
  have hs : sigma 620 = 1344 := by set_option maxRecDepth 100000 in decide
  rw [hs]
  norm_num
private theorem exists_621 (_h1 : 1 ≤ 621) :
    ∃ k : ℕ, k ≤ 621 ∧ Nat.Prime (k * sigma 621 + 1) := by
  refine ⟨5, by norm_num, ?_⟩
  have hs : sigma 621 = 960 := by set_option maxRecDepth 100000 in decide
  rw [hs]
  norm_num
private theorem exists_622 (_h1 : 1 ≤ 622) :
    ∃ k : ℕ, k ≤ 622 ∧ Nat.Prime (k * sigma 622 + 1) := by
  refine ⟨1, by norm_num, ?_⟩
  have hs : sigma 622 = 936 := by set_option maxRecDepth 100000 in decide
  rw [hs]
  norm_num
private theorem exists_623 (_h1 : 1 ≤ 623) :
    ∃ k : ℕ, k ≤ 623 ∧ Nat.Prime (k * sigma 623 + 1) := by
  refine ⟨3, by norm_num, ?_⟩
  have hs : sigma 623 = 720 := by set_option maxRecDepth 100000 in decide
  rw [hs]
  norm_num
private theorem exists_624 (_h1 : 1 ≤ 624) :
    ∃ k : ℕ, k ≤ 624 ∧ Nat.Prime (k * sigma 624 + 1) := by
  refine ⟨3, by norm_num, ?_⟩
  have hs : sigma 624 = 1736 := by set_option maxRecDepth 100000 in decide
  rw [hs]
  norm_num
private theorem exists_625 (_h1 : 1 ≤ 625) :
    ∃ k : ℕ, k ≤ 625 ∧ Nat.Prime (k * sigma 625 + 1) := by
  refine ⟨16, by norm_num, ?_⟩
  have hs : sigma 625 = 781 := by set_option maxRecDepth 100000 in decide
  rw [hs]
  norm_num
private theorem exists_626 (_h1 : 1 ≤ 626) :
    ∃ k : ℕ, k ≤ 626 ∧ Nat.Prime (k * sigma 626 + 1) := by
  refine ⟨4, by norm_num, ?_⟩
  have hs : sigma 626 = 942 := by set_option maxRecDepth 100000 in decide
  rw [hs]
  norm_num
private theorem exists_627 (_h1 : 1 ≤ 627) :
    ∃ k : ℕ, k ≤ 627 ∧ Nat.Prime (k * sigma 627 + 1) := by
  refine ⟨5, by norm_num, ?_⟩
  have hs : sigma 627 = 960 := by set_option maxRecDepth 100000 in decide
  rw [hs]
  norm_num
private theorem exists_628 (_h1 : 1 ≤ 628) :
    ∃ k : ℕ, k ≤ 628 ∧ Nat.Prime (k * sigma 628 + 1) := by
  refine ⟨2, by norm_num, ?_⟩
  have hs : sigma 628 = 1106 := by set_option maxRecDepth 100000 in decide
  rw [hs]
  norm_num
private theorem exists_629 (_h1 : 1 ≤ 629) :
    ∃ k : ℕ, k ≤ 629 ∧ Nat.Prime (k * sigma 629 + 1) := by
  refine ⟨3, by norm_num, ?_⟩
  have hs : sigma 629 = 684 := by set_option maxRecDepth 100000 in decide
  rw [hs]
  norm_num
private theorem exists_630 (_h1 : 1 ≤ 630) :
    ∃ k : ℕ, k ≤ 630 ∧ Nat.Prime (k * sigma 630 + 1) := by
  refine ⟨1, by norm_num, ?_⟩
  have hs : sigma 630 = 1872 := by set_option maxRecDepth 100000 in decide
  rw [hs]
  norm_num
private theorem exists_631 (_h1 : 1 ≤ 631) :
    ∃ k : ℕ, k ≤ 631 ∧ Nat.Prime (k * sigma 631 + 1) := by
  refine ⟨6, by norm_num, ?_⟩
  have hs : sigma 631 = 632 := by set_option maxRecDepth 100000 in decide
  rw [hs]
  norm_num
private theorem exists_632 (_h1 : 1 ≤ 632) :
    ∃ k : ℕ, k ≤ 632 ∧ Nat.Prime (k * sigma 632 + 1) := by
  refine ⟨1, by norm_num, ?_⟩
  have hs : sigma 632 = 1200 := by set_option maxRecDepth 100000 in decide
  rw [hs]
  norm_num
private theorem exists_633 (_h1 : 1 ≤ 633) :
    ∃ k : ℕ, k ≤ 633 ∧ Nat.Prime (k * sigma 633 + 1) := by
  refine ⟨2, by norm_num, ?_⟩
  have hs : sigma 633 = 848 := by set_option maxRecDepth 100000 in decide
  rw [hs]
  norm_num
private theorem exists_634 (_h1 : 1 ≤ 634) :
    ∃ k : ℕ, k ≤ 634 ∧ Nat.Prime (k * sigma 634 + 1) := by
  refine ⟨7, by norm_num, ?_⟩
  have hs : sigma 634 = 954 := by set_option maxRecDepth 100000 in decide
  rw [hs]
  norm_num
private theorem exists_635 (_h1 : 1 ≤ 635) :
    ∃ k : ℕ, k ≤ 635 ∧ Nat.Prime (k * sigma 635 + 1) := by
  refine ⟨1, by norm_num, ?_⟩
  have hs : sigma 635 = 768 := by set_option maxRecDepth 100000 in decide
  rw [hs]
  norm_num
private theorem exists_636 (_h1 : 1 ≤ 636) :
    ∃ k : ℕ, k ≤ 636 ∧ Nat.Prime (k * sigma 636 + 1) := by
  refine ⟨5, by norm_num, ?_⟩
  have hs : sigma 636 = 1512 := by set_option maxRecDepth 100000 in decide
  rw [hs]
  norm_num
private theorem exists_637 (_h1 : 1 ≤ 637) :
    ∃ k : ℕ, k ≤ 637 ∧ Nat.Prime (k * sigma 637 + 1) := by
  refine ⟨2, by norm_num, ?_⟩
  have hs : sigma 637 = 798 := by set_option maxRecDepth 100000 in decide
  rw [hs]
  norm_num
private theorem exists_638 (_h1 : 1 ≤ 638) :
    ∃ k : ℕ, k ≤ 638 ∧ Nat.Prime (k * sigma 638 + 1) := by
  refine ⟨2, by norm_num, ?_⟩
  have hs : sigma 638 = 1080 := by set_option maxRecDepth 100000 in decide
  rw [hs]
  norm_num
private theorem exists_639 (_h1 : 1 ≤ 639) :
    ∃ k : ℕ, k ≤ 639 ∧ Nat.Prime (k * sigma 639 + 1) := by
  refine ⟨1, by norm_num, ?_⟩
  have hs : sigma 639 = 936 := by set_option maxRecDepth 100000 in decide
  rw [hs]
  norm_num
private theorem exists_640 (_h1 : 1 ≤ 640) :
    ∃ k : ℕ, k ≤ 640 ∧ Nat.Prime (k * sigma 640 + 1) := by
  refine ⟨1, by norm_num, ?_⟩
  have hs : sigma 640 = 1530 := by set_option maxRecDepth 100000 in decide
  rw [hs]
  norm_num
private theorem exists_641 (_h1 : 1 ≤ 641) :
    ∃ k : ℕ, k ≤ 641 ∧ Nat.Prime (k * sigma 641 + 1) := by
  refine ⟨1, by norm_num, ?_⟩
  have hs : sigma 641 = 642 := by set_option maxRecDepth 100000 in decide
  rw [hs]
  norm_num
private theorem exists_642 (_h1 : 1 ≤ 642) :
    ∃ k : ℕ, k ≤ 642 ∧ Nat.Prime (k * sigma 642 + 1) := by
  refine ⟨1, by norm_num, ?_⟩
  have hs : sigma 642 = 1296 := by set_option maxRecDepth 100000 in decide
  rw [hs]
  norm_num
private theorem exists_643 (_h1 : 1 ≤ 643) :
    ∃ k : ℕ, k ≤ 643 ∧ Nat.Prime (k * sigma 643 + 1) := by
  refine ⟨2, by norm_num, ?_⟩
  have hs : sigma 643 = 644 := by set_option maxRecDepth 100000 in decide
  rw [hs]
  norm_num
private theorem exists_644 (_h1 : 1 ≤ 644) :
    ∃ k : ℕ, k ≤ 644 ∧ Nat.Prime (k * sigma 644 + 1) := by
  refine ⟨2, by norm_num, ?_⟩
  have hs : sigma 644 = 1344 := by set_option maxRecDepth 100000 in decide
  rw [hs]
  norm_num
private theorem exists_645 (_h1 : 1 ≤ 645) :
    ∃ k : ℕ, k ≤ 645 ∧ Nat.Prime (k * sigma 645 + 1) := by
  refine ⟨2, by norm_num, ?_⟩
  have hs : sigma 645 = 1056 := by set_option maxRecDepth 100000 in decide
  rw [hs]
  norm_num
private theorem exists_646 (_h1 : 1 ≤ 646) :
    ∃ k : ℕ, k ≤ 646 ∧ Nat.Prime (k * sigma 646 + 1) := by
  refine ⟨2, by norm_num, ?_⟩
  have hs : sigma 646 = 1080 := by set_option maxRecDepth 100000 in decide
  rw [hs]
  norm_num
private theorem exists_647 (_h1 : 1 ≤ 647) :
    ∃ k : ℕ, k ≤ 647 ∧ Nat.Prime (k * sigma 647 + 1) := by
  refine ⟨2, by norm_num, ?_⟩
  have hs : sigma 647 = 648 := by set_option maxRecDepth 100000 in decide
  rw [hs]
  norm_num
private theorem exists_648 (_h1 : 1 ≤ 648) :
    ∃ k : ℕ, k ≤ 648 ∧ Nat.Prime (k * sigma 648 + 1) := by
  refine ⟨2, by norm_num, ?_⟩
  have hs : sigma 648 = 1815 := by set_option maxRecDepth 100000 in decide
  rw [hs]
  norm_num
private theorem exists_649 (_h1 : 1 ≤ 649) :
    ∃ k : ℕ, k ≤ 649 ∧ Nat.Prime (k * sigma 649 + 1) := by
  refine ⟨3, by norm_num, ?_⟩
  have hs : sigma 649 = 720 := by set_option maxRecDepth 100000 in decide
  rw [hs]
  norm_num
private theorem exists_650 (_h1 : 1 ≤ 650) :
    ∃ k : ℕ, k ≤ 650 ∧ Nat.Prime (k * sigma 650 + 1) := by
  refine ⟨1, by norm_num, ?_⟩
  have hs : sigma 650 = 1302 := by set_option maxRecDepth 100000 in decide
  rw [hs]
  norm_num
private theorem exists_651 (_h1 : 1 ≤ 651) :
    ∃ k : ℕ, k ≤ 651 ∧ Nat.Prime (k * sigma 651 + 1) := by
  refine ⟨12, by norm_num, ?_⟩
  have hs : sigma 651 = 1024 := by set_option maxRecDepth 100000 in decide
  rw [hs]
  norm_num
private theorem exists_652 (_h1 : 1 ≤ 652) :
    ∃ k : ℕ, k ≤ 652 ∧ Nat.Prime (k * sigma 652 + 1) := by
  refine ⟨2, by norm_num, ?_⟩
  have hs : sigma 652 = 1148 := by set_option maxRecDepth 100000 in decide
  rw [hs]
  norm_num
private theorem exists_653 (_h1 : 1 ≤ 653) :
    ∃ k : ℕ, k ≤ 653 ∧ Nat.Prime (k * sigma 653 + 1) := by
  refine ⟨4, by norm_num, ?_⟩
  have hs : sigma 653 = 654 := by set_option maxRecDepth 100000 in decide
  rw [hs]
  norm_num
private theorem exists_654 (_h1 : 1 ≤ 654) :
    ∃ k : ℕ, k ≤ 654 ∧ Nat.Prime (k * sigma 654 + 1) := by
  refine ⟨1, by norm_num, ?_⟩
  have hs : sigma 654 = 1320 := by set_option maxRecDepth 100000 in decide
  rw [hs]
  norm_num
private theorem exists_655 (_h1 : 1 ≤ 655) :
    ∃ k : ℕ, k ≤ 655 ∧ Nat.Prime (k * sigma 655 + 1) := by
  refine ⟨3, by norm_num, ?_⟩
  have hs : sigma 655 = 792 := by set_option maxRecDepth 100000 in decide
  rw [hs]
  norm_num
private theorem exists_656 (_h1 : 1 ≤ 656) :
    ∃ k : ℕ, k ≤ 656 ∧ Nat.Prime (k * sigma 656 + 1) := by
  refine ⟨1, by norm_num, ?_⟩
  have hs : sigma 656 = 1302 := by set_option maxRecDepth 100000 in decide
  rw [hs]
  norm_num
private theorem exists_657 (_h1 : 1 ≤ 657) :
    ∃ k : ℕ, k ≤ 657 ∧ Nat.Prime (k * sigma 657 + 1) := by
  refine ⟨3, by norm_num, ?_⟩
  have hs : sigma 657 = 962 := by set_option maxRecDepth 100000 in decide
  rw [hs]
  norm_num
private theorem exists_658 (_h1 : 1 ≤ 658) :
    ∃ k : ℕ, k ≤ 658 ∧ Nat.Prime (k * sigma 658 + 1) := by
  refine ⟨1, by norm_num, ?_⟩
  have hs : sigma 658 = 1152 := by set_option maxRecDepth 100000 in decide
  rw [hs]
  norm_num
private theorem exists_659 (_h1 : 1 ≤ 659) :
    ∃ k : ℕ, k ≤ 659 ∧ Nat.Prime (k * sigma 659 + 1) := by
  refine ⟨1, by norm_num, ?_⟩
  have hs : sigma 659 = 660 := by set_option maxRecDepth 100000 in decide
  rw [hs]
  norm_num
private theorem exists_660 (_h1 : 1 ≤ 660) :
    ∃ k : ℕ, k ≤ 660 ∧ Nat.Prime (k * sigma 660 + 1) := by
  refine ⟨1, by norm_num, ?_⟩
  have hs : sigma 660 = 2016 := by set_option maxRecDepth 100000 in decide
  rw [hs]
  norm_num
private theorem exists_661 (_h1 : 1 ≤ 661) :
    ∃ k : ℕ, k ≤ 661 ∧ Nat.Prime (k * sigma 661 + 1) := by
  refine ⟨3, by norm_num, ?_⟩
  have hs : sigma 661 = 662 := by set_option maxRecDepth 100000 in decide
  rw [hs]
  norm_num
private theorem exists_662 (_h1 : 1 ≤ 662) :
    ∃ k : ℕ, k ≤ 662 ∧ Nat.Prime (k * sigma 662 + 1) := by
  refine ⟨1, by norm_num, ?_⟩
  have hs : sigma 662 = 996 := by set_option maxRecDepth 100000 in decide
  rw [hs]
  norm_num
private theorem exists_663 (_h1 : 1 ≤ 663) :
    ∃ k : ℕ, k ≤ 663 ∧ Nat.Prime (k * sigma 663 + 1) := by
  refine ⟨1, by norm_num, ?_⟩
  have hs : sigma 663 = 1008 := by set_option maxRecDepth 100000 in decide
  rw [hs]
  norm_num
private theorem exists_664 (_h1 : 1 ≤ 664) :
    ∃ k : ℕ, k ≤ 664 ∧ Nat.Prime (k * sigma 664 + 1) := by
  refine ⟨2, by norm_num, ?_⟩
  have hs : sigma 664 = 1260 := by set_option maxRecDepth 100000 in decide
  rw [hs]
  norm_num
private theorem exists_665 (_h1 : 1 ≤ 665) :
    ∃ k : ℕ, k ≤ 665 ∧ Nat.Prime (k * sigma 665 + 1) := by
  refine ⟨5, by norm_num, ?_⟩
  have hs : sigma 665 = 960 := by set_option maxRecDepth 100000 in decide
  rw [hs]
  norm_num
private theorem exists_666 (_h1 : 1 ≤ 666) :
    ∃ k : ℕ, k ≤ 666 ∧ Nat.Prime (k * sigma 666 + 1) := by
  refine ⟨1, by norm_num, ?_⟩
  have hs : sigma 666 = 1482 := by set_option maxRecDepth 100000 in decide
  rw [hs]
  norm_num
private theorem exists_667 (_h1 : 1 ≤ 667) :
    ∃ k : ℕ, k ≤ 667 ∧ Nat.Prime (k * sigma 667 + 1) := by
  refine ⟨3, by norm_num, ?_⟩
  have hs : sigma 667 = 720 := by set_option maxRecDepth 100000 in decide
  rw [hs]
  norm_num
private theorem exists_668 (_h1 : 1 ≤ 668) :
    ∃ k : ℕ, k ≤ 668 ∧ Nat.Prime (k * sigma 668 + 1) := by
  refine ⟨3, by norm_num, ?_⟩
  have hs : sigma 668 = 1176 := by set_option maxRecDepth 100000 in decide
  rw [hs]
  norm_num
private theorem exists_669 (_h1 : 1 ≤ 669) :
    ∃ k : ℕ, k ≤ 669 ∧ Nat.Prime (k * sigma 669 + 1) := by
  refine ⟨3, by norm_num, ?_⟩
  have hs : sigma 669 = 896 := by set_option maxRecDepth 100000 in decide
  rw [hs]
  norm_num
private theorem exists_670 (_h1 : 1 ≤ 670) :
    ∃ k : ℕ, k ≤ 670 ∧ Nat.Prime (k * sigma 670 + 1) := by
  refine ⟨3, by norm_num, ?_⟩
  have hs : sigma 670 = 1224 := by set_option maxRecDepth 100000 in decide
  rw [hs]
  norm_num
private theorem exists_671 (_h1 : 1 ≤ 671) :
    ∃ k : ℕ, k ≤ 671 ∧ Nat.Prime (k * sigma 671 + 1) := by
  refine ⟨2, by norm_num, ?_⟩
  have hs : sigma 671 = 744 := by set_option maxRecDepth 100000 in decide
  rw [hs]
  norm_num
private theorem exists_672 (_h1 : 1 ≤ 672) :
    ∃ k : ℕ, k ≤ 672 ∧ Nat.Prime (k * sigma 672 + 1) := by
  refine ⟨1, by norm_num, ?_⟩
  have hs : sigma 672 = 2016 := by set_option maxRecDepth 100000 in decide
  rw [hs]
  norm_num
private theorem exists_673 (_h1 : 1 ≤ 673) :
    ∃ k : ℕ, k ≤ 673 ∧ Nat.Prime (k * sigma 673 + 1) := by
  refine ⟨5, by norm_num, ?_⟩
  have hs : sigma 673 = 674 := by set_option maxRecDepth 100000 in decide
  rw [hs]
  norm_num
private theorem exists_674 (_h1 : 1 ≤ 674) :
    ∃ k : ℕ, k ≤ 674 ∧ Nat.Prime (k * sigma 674 + 1) := by
  refine ⟨2, by norm_num, ?_⟩
  have hs : sigma 674 = 1014 := by set_option maxRecDepth 100000 in decide
  rw [hs]
  norm_num
private theorem exists_675 (_h1 : 1 ≤ 675) :
    ∃ k : ℕ, k ≤ 675 ∧ Nat.Prime (k * sigma 675 + 1) := by
  refine ⟨7, by norm_num, ?_⟩
  have hs : sigma 675 = 1240 := by set_option maxRecDepth 100000 in decide
  rw [hs]
  norm_num
private theorem exists_676 (_h1 : 1 ≤ 676) :
    ∃ k : ℕ, k ≤ 676 ∧ Nat.Prime (k * sigma 676 + 1) := by
  refine ⟨6, by norm_num, ?_⟩
  have hs : sigma 676 = 1281 := by set_option maxRecDepth 100000 in decide
  rw [hs]
  norm_num
private theorem exists_677 (_h1 : 1 ≤ 677) :
    ∃ k : ℕ, k ≤ 677 ∧ Nat.Prime (k * sigma 677 + 1) := by
  refine ⟨4, by norm_num, ?_⟩
  have hs : sigma 677 = 678 := by set_option maxRecDepth 100000 in decide
  rw [hs]
  norm_num
private theorem exists_678 (_h1 : 1 ≤ 678) :
    ∃ k : ℕ, k ≤ 678 ∧ Nat.Prime (k * sigma 678 + 1) := by
  refine ⟨5, by norm_num, ?_⟩
  have hs : sigma 678 = 1368 := by set_option maxRecDepth 100000 in decide
  rw [hs]
  norm_num
private theorem exists_679 (_h1 : 1 ≤ 679) :
    ∃ k : ℕ, k ≤ 679 ∧ Nat.Prime (k * sigma 679 + 1) := by
  refine ⟨4, by norm_num, ?_⟩
  have hs : sigma 679 = 784 := by set_option maxRecDepth 100000 in decide
  rw [hs]
  norm_num
private theorem exists_680 (_h1 : 1 ≤ 680) :
    ∃ k : ℕ, k ≤ 680 ∧ Nat.Prime (k * sigma 680 + 1) := by
  refine ⟨1, by norm_num, ?_⟩
  have hs : sigma 680 = 1620 := by set_option maxRecDepth 100000 in decide
  rw [hs]
  norm_num

private theorem block_531_555 (n : ℕ) (hlo : 531 ≤ n) (hhi : n ≤ 555) (h0 : 1 ≤ n) :
    ∃ k : ℕ, k ≤ n ∧ Nat.Prime (k * sigma n + 1) := by
  interval_cases n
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
  · exact exists_554 h0
  · exact exists_555 h0
private theorem block_556_580 (n : ℕ) (hlo : 556 ≤ n) (hhi : n ≤ 580) (h0 : 1 ≤ n) :
    ∃ k : ℕ, k ≤ n ∧ Nat.Prime (k * sigma n + 1) := by
  interval_cases n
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
  · exact exists_579 h0
  · exact exists_580 h0
private theorem block_581_605 (n : ℕ) (hlo : 581 ≤ n) (hhi : n ≤ 605) (h0 : 1 ≤ n) :
    ∃ k : ℕ, k ≤ n ∧ Nat.Prime (k * sigma n + 1) := by
  interval_cases n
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
  · exact exists_604 h0
  · exact exists_605 h0
private theorem block_606_630 (n : ℕ) (hlo : 606 ≤ n) (hhi : n ≤ 630) (h0 : 1 ≤ n) :
    ∃ k : ℕ, k ≤ n ∧ Nat.Prime (k * sigma n + 1) := by
  interval_cases n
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
  · exact exists_626 h0
  · exact exists_627 h0
  · exact exists_628 h0
  · exact exists_629 h0
  · exact exists_630 h0
private theorem block_631_655 (n : ℕ) (hlo : 631 ≤ n) (hhi : n ≤ 655) (h0 : 1 ≤ n) :
    ∃ k : ℕ, k ≤ n ∧ Nat.Prime (k * sigma n + 1) := by
  interval_cases n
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
  · exact exists_651 h0
  · exact exists_652 h0
  · exact exists_653 h0
  · exact exists_654 h0
  · exact exists_655 h0
private theorem block_656_680 (n : ℕ) (hlo : 656 ≤ n) (hhi : n ≤ 680) (h0 : 1 ≤ n) :
    ∃ k : ℕ, k ≤ n ∧ Nat.Prime (k * sigma n + 1) := by
  interval_cases n
  · exact exists_656 h0
  · exact exists_657 h0
  · exact exists_658 h0
  · exact exists_659 h0
  · exact exists_660 h0
  · exact exists_661 h0
  · exact exists_662 h0
  · exact exists_663 h0
  · exact exists_664 h0
  · exact exists_665 h0
  · exact exists_666 h0
  · exact exists_667 h0
  · exact exists_668 h0
  · exact exists_669 h0
  · exact exists_670 h0
  · exact exists_671 h0
  · exact exists_672 h0
  · exact exists_673 h0
  · exact exists_674 h0
  · exact exists_675 h0
  · exact exists_676 h0
  · exact exists_677 h0
  · exact exists_678 h0
  · exact exists_679 h0
  · exact exists_680 h0

private theorem of_range (n : ℕ) (hlo : 531 ≤ n) (hN : n ≤ 680) (h0 : 1 ≤ n) :
    ∃ k : ℕ, k ≤ n ∧ Nat.Prime (k * sigma n + 1) := by
  rcases Nat.lt_or_ge n 556 with h556 | h556
  · exact block_531_555 n hlo (Nat.lt_succ_iff.mp h556) h0
  rcases Nat.lt_or_ge n 581 with h581 | h581
  · exact block_556_580 n h556 (Nat.lt_succ_iff.mp h581) h0
  rcases Nat.lt_or_ge n 606 with h606 | h606
  · exact block_581_605 n h581 (Nat.lt_succ_iff.mp h606) h0
  rcases Nat.lt_or_ge n 631 with h631 | h631
  · exact block_606_630 n h606 (Nat.lt_succ_iff.mp h631) h0
  rcases Nat.lt_or_ge n 656 with h656 | h656
  · exact block_631_655 n h631 (Nat.lt_succ_iff.mp h656) h0
  exact block_656_680 n h656 hN h0

def H1 : Prop := ∀ n : ℕ, 530 < n → n ≤ 680 → 1 ≤ n → ∃ k : ℕ, k ≤ n ∧ Nat.Prime (k * sigma n + 1)

def H2 : Prop := ∀ n : ℕ, 680 < n → 1 ≤ n → ∃ k : ℕ, k ≤ n ∧ Nat.Prime (k * sigma n + 1)

theorem H1_holds : H1 := by
  intro n hlo hhi h0
  have hl : 531 ≤ n := by omega
  exact of_range n hl hhi h0

theorem main : H1 → H2 → OMA.R_oeis_a072341_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 n hlo a0
  by_cases hle : n ≤ 680
  · exact h1 n hlo hle a0
  · exact h2 n (by omega) a0

end OMA.R_oeis_a072341_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

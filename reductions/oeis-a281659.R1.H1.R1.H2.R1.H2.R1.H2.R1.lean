import OMAReductions.R_oeis_a281659_R1_H1_R1_H2_R1_H2_R1
import Mathlib

/-! Threshold split for H2 of oeis-a281659.R1.H1.R1.H2.R1.H2.R1 at core = 685 (cases in [536, 685]). -/

namespace OMA.R_oeis_a281659_R1_H1_R1_H2_R1_H2_R1_H2_R1

open OMA.S_oeis_a281659

private theorem exists_536 (hp1 : Odd 536) (hp2 : Squarefree 536) (hp3 : (∀ first second : ℕ, 536 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 536) x y z w :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_537 (hp1 : Odd 537) (hp2 : Squarefree 537) (hp3 : (∀ first second : ℕ, 537 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 537) x y z w :=
  by exact ⟨1, 23, 23, 33, ⟨271, by decide⟩, by decide⟩
private theorem exists_538 (hp1 : Odd 538) (hp2 : Squarefree 538) (hp3 : (∀ first second : ℕ, 538 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 538) x y z w :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_539 (hp1 : Odd 539) (hp2 : Squarefree 539) (hp3 : (∀ first second : ℕ, 539 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 539) x y z w :=
  by have _ := hp1; have _ := hp3; exact absurd (by decide) (Nat.squarefree_iff_prime_squarefree.mp hp2 7 (by decide))
private theorem exists_540 (hp1 : Odd 540) (hp2 : Squarefree 540) (hp3 : (∀ first second : ℕ, 540 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 540) x y z w :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_541 (hp1 : Odd 541) (hp2 : Squarefree 541) (hp3 : (∀ first second : ℕ, 541 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 541) x y z w :=
  by exact ⟨7, 19, 35, 23, ⟨247, by decide⟩, by decide⟩
private theorem exists_542 (hp1 : Odd 542) (hp2 : Squarefree 542) (hp3 : (∀ first second : ℕ, 542 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 542) x y z w :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_543 (hp1 : Odd 543) (hp2 : Squarefree 543) (hp3 : (∀ first second : ℕ, 543 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 543) x y z w :=
  by exact ⟨1, 39, 23, 11, ⟨207, by decide⟩, by decide⟩
private theorem exists_544 (hp1 : Odd 544) (hp2 : Squarefree 544) (hp3 : (∀ first second : ℕ, 544 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 544) x y z w :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_545 (hp1 : Odd 545) (hp2 : Squarefree 545) (hp3 : (∀ first second : ℕ, 545 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 545) x y z w :=
  by exact ⟨0, 30, 16, 32, ⟨264, by decide⟩, by decide⟩
private theorem exists_546 (hp1 : Odd 546) (hp2 : Squarefree 546) (hp3 : (∀ first second : ℕ, 546 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 546) x y z w :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_547 (hp1 : Odd 547) (hp2 : Squarefree 547) (hp3 : (∀ first second : ℕ, 547 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 547) x y z w :=
  by exact ⟨2, 38, 26, 8, ⟨206, by decide⟩, by decide⟩
private theorem exists_548 (hp1 : Odd 548) (hp2 : Squarefree 548) (hp3 : (∀ first second : ℕ, 548 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 548) x y z w :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_549 (hp1 : Odd 549) (hp2 : Squarefree 549) (hp3 : (∀ first second : ℕ, 549 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 549) x y z w :=
  by have _ := hp1; have _ := hp3; exact absurd (by decide) (Nat.squarefree_iff_prime_squarefree.mp hp2 3 (by decide))
private theorem exists_550 (hp1 : Odd 550) (hp2 : Squarefree 550) (hp3 : (∀ first second : ℕ, 550 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 550) x y z w :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_551 (hp1 : Odd 551) (hp2 : Squarefree 551) (hp3 : (∀ first second : ℕ, 551 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 551) x y z w :=
  by exact ⟨15, 27, 31, 17, ⟨225, by decide⟩, by decide⟩
private theorem exists_552 (hp1 : Odd 552) (hp2 : Squarefree 552) (hp3 : (∀ first second : ℕ, 552 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 552) x y z w :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_553 (hp1 : Odd 553) (hp2 : Squarefree 553) (hp3 : (∀ first second : ℕ, 553 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 553) x y z w :=
  by exact ⟨1, 41, 19, 13, ⟨209, by decide⟩, by decide⟩
private theorem exists_554 (hp1 : Odd 554) (hp2 : Squarefree 554) (hp3 : (∀ first second : ℕ, 554 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 554) x y z w :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_555 (hp1 : Odd 555) (hp2 : Squarefree 555) (hp3 : (∀ first second : ℕ, 555 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 555) x y z w :=
  by exact ⟨1, 5, 45, 13, ⟨239, by decide⟩, by decide⟩
private theorem exists_556 (hp1 : Odd 556) (hp2 : Squarefree 556) (hp3 : (∀ first second : ℕ, 556 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 556) x y z w :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_557 (hp1 : Odd 557) (hp2 : Squarefree 557) (hp3 : (∀ first second : ℕ, 557 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 557) x y z w :=
  by exact ⟨6, 4, 24, 40, ⟨302, by decide⟩, by decide⟩
private theorem exists_558 (hp1 : Odd 558) (hp2 : Squarefree 558) (hp3 : (∀ first second : ℕ, 558 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 558) x y z w :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_559 (hp1 : Odd 559) (hp2 : Squarefree 559) (hp3 : (∀ first second : ℕ, 559 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 559) x y z w :=
  by exact ⟨2, 36, 30, 6, ⟨210, by decide⟩, by decide⟩
private theorem exists_560 (hp1 : Odd 560) (hp2 : Squarefree 560) (hp3 : (∀ first second : ℕ, 560 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 560) x y z w :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_561 (hp1 : Odd 561) (hp2 : Squarefree 561) (hp3 : (∀ first second : ℕ, 561 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 561) x y z w :=
  by exact ⟨5, 37, 11, 27, ⟨245, by decide⟩, by decide⟩
private theorem exists_562 (hp1 : Odd 562) (hp2 : Squarefree 562) (hp3 : (∀ first second : ℕ, 562 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 562) x y z w :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_563 (hp1 : Odd 563) (hp2 : Squarefree 563) (hp3 : (∀ first second : ℕ, 563 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 563) x y z w :=
  by exact ⟨3, 15, 43, 13, ⟨237, by decide⟩, by decide⟩
private theorem exists_564 (hp1 : Odd 564) (hp2 : Squarefree 564) (hp3 : (∀ first second : ℕ, 564 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 564) x y z w :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_565 (hp1 : Odd 565) (hp2 : Squarefree 565) (hp3 : (∀ first second : ℕ, 565 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 565) x y z w :=
  by exact ⟨1, 27, 21, 33, ⟨273, by decide⟩, by decide⟩
private theorem exists_566 (hp1 : Odd 566) (hp2 : Squarefree 566) (hp3 : (∀ first second : ℕ, 566 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 566) x y z w :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_567 (hp1 : Odd 567) (hp2 : Squarefree 567) (hp3 : (∀ first second : ℕ, 567 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 567) x y z w :=
  by have _ := hp1; have _ := hp3; exact absurd (by decide) (Nat.squarefree_iff_prime_squarefree.mp hp2 3 (by decide))
private theorem exists_568 (hp1 : Odd 568) (hp2 : Squarefree 568) (hp3 : (∀ first second : ℕ, 568 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 568) x y z w :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_569 (hp1 : Odd 569) (hp2 : Squarefree 569) (hp3 : (∀ first second : ℕ, 569 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 569) x y z w :=
  by exact ⟨0, 26, 0, 40, ⟨296, by decide⟩, by decide⟩
private theorem exists_570 (hp1 : Odd 570) (hp2 : Squarefree 570) (hp3 : (∀ first second : ℕ, 570 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 570) x y z w :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_571 (hp1 : Odd 571) (hp2 : Squarefree 571) (hp3 : (∀ first second : ℕ, 571 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 571) x y z w :=
  by exact ⟨2, 8, 46, 10, ⟨238, by decide⟩, by decide⟩
private theorem exists_572 (hp1 : Odd 572) (hp2 : Squarefree 572) (hp3 : (∀ first second : ℕ, 572 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 572) x y z w :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_573 (hp1 : Odd 573) (hp2 : Squarefree 573) (hp3 : (∀ first second : ℕ, 573 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 573) x y z w :=
  by exact ⟨1, 9, 37, 29, ⟨273, by decide⟩, by decide⟩
private theorem exists_574 (hp1 : Odd 574) (hp2 : Squarefree 574) (hp3 : (∀ first second : ℕ, 574 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 574) x y z w :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_575 (hp1 : Odd 575) (hp2 : Squarefree 575) (hp3 : (∀ first second : ℕ, 575 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 575) x y z w :=
  by have _ := hp1; have _ := hp3; exact absurd (by decide) (Nat.squarefree_iff_prime_squarefree.mp hp2 5 (by decide))
private theorem exists_576 (hp1 : Odd 576) (hp2 : Squarefree 576) (hp3 : (∀ first second : ℕ, 576 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 576) x y z w :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_577 (hp1 : Odd 577) (hp2 : Squarefree 577) (hp3 : (∀ first second : ℕ, 577 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 577) x y z w :=
  by exact ⟨1, 17, 43, 13, ⟨239, by decide⟩, by decide⟩
private theorem exists_578 (hp1 : Odd 578) (hp2 : Squarefree 578) (hp3 : (∀ first second : ℕ, 578 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 578) x y z w :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_579 (hp1 : Odd 579) (hp2 : Squarefree 579) (hp3 : (∀ first second : ℕ, 579 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 579) x y z w :=
  by exact ⟨1, 13, 45, 11, ⟨239, by decide⟩, by decide⟩
private theorem exists_580 (hp1 : Odd 580) (hp2 : Squarefree 580) (hp3 : (∀ first second : ℕ, 580 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 580) x y z w :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_581 (hp1 : Odd 581) (hp2 : Squarefree 581) (hp3 : (∀ first second : ℕ, 581 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 581) x y z w :=
  by exact ⟨2, 32, 36, 0, ⟨218, by decide⟩, by decide⟩
private theorem exists_582 (hp1 : Odd 582) (hp2 : Squarefree 582) (hp3 : (∀ first second : ℕ, 582 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 582) x y z w :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_583 (hp1 : Odd 583) (hp2 : Squarefree 583) (hp3 : (∀ first second : ℕ, 583 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 583) x y z w :=
  by exact ⟨1, 9, 27, 39, ⟨303, by decide⟩, by decide⟩
private theorem exists_584 (hp1 : Odd 584) (hp2 : Squarefree 584) (hp3 : (∀ first second : ℕ, 584 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 584) x y z w :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_585 (hp1 : Odd 585) (hp2 : Squarefree 585) (hp3 : (∀ first second : ℕ, 585 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 585) x y z w :=
  by have _ := hp1; have _ := hp3; exact absurd (by decide) (Nat.squarefree_iff_prime_squarefree.mp hp2 3 (by decide))
private theorem exists_586 (hp1 : Odd 586) (hp2 : Squarefree 586) (hp3 : (∀ first second : ℕ, 586 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 586) x y z w :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_587 (hp1 : Odd 587) (hp2 : Squarefree 587) (hp3 : (∀ first second : ℕ, 587 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 587) x y z w :=
  by exact ⟨2, 2, 6, 48, ⟨334, by decide⟩, by decide⟩
private theorem exists_588 (hp1 : Odd 588) (hp2 : Squarefree 588) (hp3 : (∀ first second : ℕ, 588 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 588) x y z w :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_589 (hp1 : Odd 589) (hp2 : Squarefree 589) (hp3 : (∀ first second : ℕ, 589 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 589) x y z w :=
  by exact ⟨1, 41, 7, 25, ⟨241, by decide⟩, by decide⟩
private theorem exists_590 (hp1 : Odd 590) (hp2 : Squarefree 590) (hp3 : (∀ first second : ℕ, 590 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 590) x y z w :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_591 (hp1 : Odd 591) (hp2 : Squarefree 591) (hp3 : (∀ first second : ℕ, 591 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 591) x y z w :=
  by exact ⟨2, 4, 30, 38, ⟨302, by decide⟩, by decide⟩
private theorem exists_592 (hp1 : Odd 592) (hp2 : Squarefree 592) (hp3 : (∀ first second : ℕ, 592 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 592) x y z w :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_593 (hp1 : Odd 593) (hp2 : Squarefree 593) (hp3 : (∀ first second : ℕ, 593 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 593) x y z w :=
  by exact ⟨0, 46, 16, 0, ⟨200, by decide⟩, by decide⟩
private theorem exists_594 (hp1 : Odd 594) (hp2 : Squarefree 594) (hp3 : (∀ first second : ℕ, 594 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 594) x y z w :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_595 (hp1 : Odd 595) (hp2 : Squarefree 595) (hp3 : (∀ first second : ℕ, 595 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 595) x y z w :=
  by exact ⟨2, 14, 8, 46, ⟨326, by decide⟩, by decide⟩
private theorem exists_596 (hp1 : Odd 596) (hp2 : Squarefree 596) (hp3 : (∀ first second : ℕ, 596 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 596) x y z w :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_597 (hp1 : Odd 597) (hp2 : Squarefree 597) (hp3 : (∀ first second : ℕ, 597 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 597) x y z w :=
  by exact ⟨1, 47, 3, 13, ⟨209, by decide⟩, by decide⟩
private theorem exists_598 (hp1 : Odd 598) (hp2 : Squarefree 598) (hp3 : (∀ first second : ℕ, 598 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 598) x y z w :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_599 (hp1 : Odd 599) (hp2 : Squarefree 599) (hp3 : (∀ first second : ℕ, 599 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 599) x y z w :=
  by exact ⟨1, 17, 45, 9, ⟨239, by decide⟩, by decide⟩
private theorem exists_600 (hp1 : Odd 600) (hp2 : Squarefree 600) (hp3 : (∀ first second : ℕ, 600 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 600) x y z w :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_601 (hp1 : Odd 601) (hp2 : Squarefree 601) (hp3 : (∀ first second : ℕ, 601 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 601) x y z w :=
  by exact ⟨5, 43, 1, 23, ⟨235, by decide⟩, by decide⟩
private theorem exists_602 (hp1 : Odd 602) (hp2 : Squarefree 602) (hp3 : (∀ first second : ℕ, 602 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 602) x y z w :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_603 (hp1 : Odd 603) (hp2 : Squarefree 603) (hp3 : (∀ first second : ℕ, 603 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 603) x y z w :=
  by have _ := hp1; have _ := hp3; exact absurd (by decide) (Nat.squarefree_iff_prime_squarefree.mp hp2 3 (by decide))
private theorem exists_604 (hp1 : Odd 604) (hp2 : Squarefree 604) (hp3 : (∀ first second : ℕ, 604 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 604) x y z w :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_605 (hp1 : Odd 605) (hp2 : Squarefree 605) (hp3 : (∀ first second : ℕ, 605 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 605) x y z w :=
  by have _ := hp1; have _ := hp3; exact absurd (by decide) (Nat.squarefree_iff_prime_squarefree.mp hp2 11 (by decide))
private theorem exists_606 (hp1 : Odd 606) (hp2 : Squarefree 606) (hp3 : (∀ first second : ℕ, 606 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 606) x y z w :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_607 (hp1 : Odd 607) (hp2 : Squarefree 607) (hp3 : (∀ first second : ℕ, 607 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 607) x y z w :=
  by exact ⟨1, 5, 49, 1, ⟨241, by decide⟩, by decide⟩
private theorem exists_608 (hp1 : Odd 608) (hp2 : Squarefree 608) (hp3 : (∀ first second : ℕ, 608 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 608) x y z w :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_609 (hp1 : Odd 609) (hp2 : Squarefree 609) (hp3 : (∀ first second : ℕ, 609 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 609) x y z w :=
  by exact ⟨1, 29, 37, 15, ⟨239, by decide⟩, by decide⟩
private theorem exists_610 (hp1 : Odd 610) (hp2 : Squarefree 610) (hp3 : (∀ first second : ℕ, 610 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 610) x y z w :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_611 (hp1 : Odd 611) (hp2 : Squarefree 611) (hp3 : (∀ first second : ℕ, 611 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 611) x y z w :=
  by exact ⟨3, 3, 49, 5, ⟨243, by decide⟩, by decide⟩
private theorem exists_612 (hp1 : Odd 612) (hp2 : Squarefree 612) (hp3 : (∀ first second : ℕ, 612 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 612) x y z w :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_613 (hp1 : Odd 613) (hp2 : Squarefree 613) (hp3 : (∀ first second : ℕ, 613 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 613) x y z w :=
  by exact ⟨0, 16, 36, 30, ⟨280, by decide⟩, by decide⟩
private theorem exists_614 (hp1 : Odd 614) (hp2 : Squarefree 614) (hp3 : (∀ first second : ℕ, 614 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 614) x y z w :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_615 (hp1 : Odd 615) (hp2 : Squarefree 615) (hp3 : (∀ first second : ℕ, 615 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 615) x y z w :=
  by exact ⟨2, 4, 42, 26, ⟨274, by decide⟩, by decide⟩
private theorem exists_616 (hp1 : Odd 616) (hp2 : Squarefree 616) (hp3 : (∀ first second : ℕ, 616 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 616) x y z w :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_617 (hp1 : Odd 617) (hp2 : Squarefree 617) (hp3 : (∀ first second : ℕ, 617 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 617) x y z w :=
  by exact ⟨2, 4, 48, 12, ⟨250, by decide⟩, by decide⟩
private theorem exists_618 (hp1 : Odd 618) (hp2 : Squarefree 618) (hp3 : (∀ first second : ℕ, 618 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 618) x y z w :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_619 (hp1 : Odd 619) (hp2 : Squarefree 619) (hp3 : (∀ first second : ℕ, 619 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 619) x y z w :=
  by exact ⟨5, 7, 1, 49, ⟨341, by decide⟩, by decide⟩
private theorem exists_620 (hp1 : Odd 620) (hp2 : Squarefree 620) (hp3 : (∀ first second : ℕ, 620 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 620) x y z w :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_621 (hp1 : Odd 621) (hp2 : Squarefree 621) (hp3 : (∀ first second : ℕ, 621 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 621) x y z w :=
  by have _ := hp1; have _ := hp3; exact absurd (by decide) (Nat.squarefree_iff_prime_squarefree.mp hp2 3 (by decide))
private theorem exists_622 (hp1 : Odd 622) (hp2 : Squarefree 622) (hp3 : (∀ first second : ℕ, 622 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 622) x y z w :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_623 (hp1 : Odd 623) (hp2 : Squarefree 623) (hp3 : (∀ first second : ℕ, 623 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 623) x y z w :=
  by exact ⟨3, 9, 49, 1, ⟨243, by decide⟩, by decide⟩
private theorem exists_624 (hp1 : Odd 624) (hp2 : Squarefree 624) (hp3 : (∀ first second : ℕ, 624 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 624) x y z w :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_625 (hp1 : Odd 625) (hp2 : Squarefree 625) (hp3 : (∀ first second : ℕ, 625 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 625) x y z w :=
  by have _ := hp1; have _ := hp3; exact absurd (by decide) (Nat.squarefree_iff_prime_squarefree.mp hp2 5 (by decide))
private theorem exists_626 (hp1 : Odd 626) (hp2 : Squarefree 626) (hp3 : (∀ first second : ℕ, 626 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 626) x y z w :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_627 (hp1 : Odd 627) (hp2 : Squarefree 627) (hp3 : (∀ first second : ℕ, 627 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 627) x y z w :=
  by exact ⟨1, 17, 47, 3, ⟨241, by decide⟩, by decide⟩
private theorem exists_628 (hp1 : Odd 628) (hp2 : Squarefree 628) (hp3 : (∀ first second : ℕ, 628 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 628) x y z w :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_629 (hp1 : Odd 629) (hp2 : Squarefree 629) (hp3 : (∀ first second : ℕ, 629 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 629) x y z w :=
  by exact ⟨0, 8, 36, 34, ⟨296, by decide⟩, by decide⟩
private theorem exists_630 (hp1 : Odd 630) (hp2 : Squarefree 630) (hp3 : (∀ first second : ℕ, 630 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 630) x y z w :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_631 (hp1 : Odd 631) (hp2 : Squarefree 631) (hp3 : (∀ first second : ℕ, 631 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 631) x y z w :=
  by exact ⟨2, 18, 36, 30, ⟨282, by decide⟩, by decide⟩
private theorem exists_632 (hp1 : Odd 632) (hp2 : Squarefree 632) (hp3 : (∀ first second : ℕ, 632 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 632) x y z w :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_633 (hp1 : Odd 633) (hp2 : Squarefree 633) (hp3 : (∀ first second : ℕ, 633 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 633) x y z w :=
  by exact ⟨0, 26, 40, 16, ⟨248, by decide⟩, by decide⟩
private theorem exists_634 (hp1 : Odd 634) (hp2 : Squarefree 634) (hp3 : (∀ first second : ℕ, 634 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 634) x y z w :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_635 (hp1 : Odd 635) (hp2 : Squarefree 635) (hp3 : (∀ first second : ℕ, 635 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 635) x y z w :=
  by exact ⟨3, 29, 13, 39, ⟨301, by decide⟩, by decide⟩
private theorem exists_636 (hp1 : Odd 636) (hp2 : Squarefree 636) (hp3 : (∀ first second : ℕ, 636 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 636) x y z w :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_637 (hp1 : Odd 637) (hp2 : Squarefree 637) (hp3 : (∀ first second : ℕ, 637 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 637) x y z w :=
  by have _ := hp1; have _ := hp3; exact absurd (by decide) (Nat.squarefree_iff_prime_squarefree.mp hp2 7 (by decide))
private theorem exists_638 (hp1 : Odd 638) (hp2 : Squarefree 638) (hp3 : (∀ first second : ℕ, 638 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 638) x y z w :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_639 (hp1 : Odd 639) (hp2 : Squarefree 639) (hp3 : (∀ first second : ℕ, 639 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 639) x y z w :=
  by have _ := hp1; have _ := hp3; exact absurd (by decide) (Nat.squarefree_iff_prime_squarefree.mp hp2 3 (by decide))
private theorem exists_640 (hp1 : Odd 640) (hp2 : Squarefree 640) (hp3 : (∀ first second : ℕ, 640 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 640) x y z w :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_641 (hp1 : Odd 641) (hp2 : Squarefree 641) (hp3 : (∀ first second : ℕ, 641 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 641) x y z w :=
  by exact ⟨0, 14, 48, 8, ⟨248, by decide⟩, by decide⟩
private theorem exists_642 (hp1 : Odd 642) (hp2 : Squarefree 642) (hp3 : (∀ first second : ℕ, 642 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 642) x y z w :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_643 (hp1 : Odd 643) (hp2 : Squarefree 643) (hp3 : (∀ first second : ℕ, 643 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 643) x y z w :=
  by exact ⟨1, 49, 11, 7, ⟨209, by decide⟩, by decide⟩
private theorem exists_644 (hp1 : Odd 644) (hp2 : Squarefree 644) (hp3 : (∀ first second : ℕ, 644 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 644) x y z w :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_645 (hp1 : Odd 645) (hp2 : Squarefree 645) (hp3 : (∀ first second : ℕ, 645 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 645) x y z w :=
  by exact ⟨0, 40, 28, 14, ⟨232, by decide⟩, by decide⟩
private theorem exists_646 (hp1 : Odd 646) (hp2 : Squarefree 646) (hp3 : (∀ first second : ℕ, 646 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 646) x y z w :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_647 (hp1 : Odd 647) (hp2 : Squarefree 647) (hp3 : (∀ first second : ℕ, 647 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 647) x y z w :=
  by exact ⟨2, 28, 42, 6, ⟨238, by decide⟩, by decide⟩
private theorem exists_648 (hp1 : Odd 648) (hp2 : Squarefree 648) (hp3 : (∀ first second : ℕ, 648 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 648) x y z w :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_649 (hp1 : Odd 649) (hp2 : Squarefree 649) (hp3 : (∀ first second : ℕ, 649 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 649) x y z w :=
  by exact ⟨1, 49, 13, 5, ⟨209, by decide⟩, by decide⟩
private theorem exists_650 (hp1 : Odd 650) (hp2 : Squarefree 650) (hp3 : (∀ first second : ℕ, 650 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 650) x y z w :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_651 (hp1 : Odd 651) (hp2 : Squarefree 651) (hp3 : (∀ first second : ℕ, 651 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 651) x y z w :=
  by exact ⟨1, 3, 37, 35, ⟨303, by decide⟩, by decide⟩
private theorem exists_652 (hp1 : Odd 652) (hp2 : Squarefree 652) (hp3 : (∀ first second : ℕ, 652 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 652) x y z w :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_653 (hp1 : Odd 653) (hp2 : Squarefree 653) (hp3 : (∀ first second : ℕ, 653 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 653) x y z w :=
  by exact ⟨3, 45, 7, 23, ⟨243, by decide⟩, by decide⟩
private theorem exists_654 (hp1 : Odd 654) (hp2 : Squarefree 654) (hp3 : (∀ first second : ℕ, 654 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 654) x y z w :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_655 (hp1 : Odd 655) (hp2 : Squarefree 655) (hp3 : (∀ first second : ℕ, 655 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 655) x y z w :=
  by exact ⟨1, 17, 11, 47, ⟨337, by decide⟩, by decide⟩
private theorem exists_656 (hp1 : Odd 656) (hp2 : Squarefree 656) (hp3 : (∀ first second : ℕ, 656 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 656) x y z w :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_657 (hp1 : Odd 657) (hp2 : Squarefree 657) (hp3 : (∀ first second : ℕ, 657 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 657) x y z w :=
  by have _ := hp1; have _ := hp3; exact absurd (by decide) (Nat.squarefree_iff_prime_squarefree.mp hp2 3 (by decide))
private theorem exists_658 (hp1 : Odd 658) (hp2 : Squarefree 658) (hp3 : (∀ first second : ℕ, 658 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 658) x y z w :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_659 (hp1 : Odd 659) (hp2 : Squarefree 659) (hp3 : (∀ first second : ℕ, 659 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 659) x y z w :=
  by exact ⟨6, 32, 30, 26, ⟨266, by decide⟩, by decide⟩
private theorem exists_660 (hp1 : Odd 660) (hp2 : Squarefree 660) (hp3 : (∀ first second : ℕ, 660 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 660) x y z w :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_661 (hp1 : Odd 661) (hp2 : Squarefree 661) (hp3 : (∀ first second : ℕ, 661 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 661) x y z w :=
  by exact ⟨11, 7, 25, 43, ⟨325, by decide⟩, by decide⟩
private theorem exists_662 (hp1 : Odd 662) (hp2 : Squarefree 662) (hp3 : (∀ first second : ℕ, 662 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 662) x y z w :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_663 (hp1 : Odd 663) (hp2 : Squarefree 663) (hp3 : (∀ first second : ℕ, 663 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 663) x y z w :=
  by exact ⟨1, 1, 25, 45, ⟨335, by decide⟩, by decide⟩
private theorem exists_664 (hp1 : Odd 664) (hp2 : Squarefree 664) (hp3 : (∀ first second : ℕ, 664 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 664) x y z w :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_665 (hp1 : Odd 665) (hp2 : Squarefree 665) (hp3 : (∀ first second : ℕ, 665 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 665) x y z w :=
  by exact ⟨0, 10, 16, 48, ⟨344, by decide⟩, by decide⟩
private theorem exists_666 (hp1 : Odd 666) (hp2 : Squarefree 666) (hp3 : (∀ first second : ℕ, 666 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 666) x y z w :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_667 (hp1 : Odd 667) (hp2 : Squarefree 667) (hp3 : (∀ first second : ℕ, 667 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 667) x y z w :=
  by exact ⟨2, 8, 22, 46, ⟨338, by decide⟩, by decide⟩
private theorem exists_668 (hp1 : Odd 668) (hp2 : Squarefree 668) (hp3 : (∀ first second : ℕ, 668 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 668) x y z w :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_669 (hp1 : Odd 669) (hp2 : Squarefree 669) (hp3 : (∀ first second : ℕ, 669 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 669) x y z w :=
  by exact ⟨1, 15, 35, 35, ⟨303, by decide⟩, by decide⟩
private theorem exists_670 (hp1 : Odd 670) (hp2 : Squarefree 670) (hp3 : (∀ first second : ℕ, 670 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 670) x y z w :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_671 (hp1 : Odd 671) (hp2 : Squarefree 671) (hp3 : (∀ first second : ℕ, 671 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 671) x y z w :=
  by exact ⟨9, 17, 35, 33, ⟨295, by decide⟩, by decide⟩
private theorem exists_672 (hp1 : Odd 672) (hp2 : Squarefree 672) (hp3 : (∀ first second : ℕ, 672 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 672) x y z w :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_673 (hp1 : Odd 673) (hp2 : Squarefree 673) (hp3 : (∀ first second : ℕ, 673 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 673) x y z w :=
  by exact ⟨0, 46, 0, 24, ⟨248, by decide⟩, by decide⟩
private theorem exists_674 (hp1 : Odd 674) (hp2 : Squarefree 674) (hp3 : (∀ first second : ℕ, 674 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 674) x y z w :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_675 (hp1 : Odd 675) (hp2 : Squarefree 675) (hp3 : (∀ first second : ℕ, 675 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 675) x y z w :=
  by have _ := hp1; have _ := hp3; exact absurd (by decide) (Nat.squarefree_iff_prime_squarefree.mp hp2 3 (by decide))
private theorem exists_676 (hp1 : Odd 676) (hp2 : Squarefree 676) (hp3 : (∀ first second : ℕ, 676 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 676) x y z w :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_677 (hp1 : Odd 677) (hp2 : Squarefree 677) (hp3 : (∀ first second : ℕ, 677 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 677) x y z w :=
  by exact ⟨0, 32, 28, 30, ⟨280, by decide⟩, by decide⟩
private theorem exists_678 (hp1 : Odd 678) (hp2 : Squarefree 678) (hp3 : (∀ first second : ℕ, 678 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 678) x y z w :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_679 (hp1 : Odd 679) (hp2 : Squarefree 679) (hp3 : (∀ first second : ℕ, 679 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 679) x y z w :=
  by exact ⟨1, 37, 35, 11, ⟨239, by decide⟩, by decide⟩
private theorem exists_680 (hp1 : Odd 680) (hp2 : Squarefree 680) (hp3 : (∀ first second : ℕ, 680 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 680) x y z w :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_681 (hp1 : Odd 681) (hp2 : Squarefree 681) (hp3 : (∀ first second : ℕ, 681 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 681) x y z w :=
  by exact ⟨0, 38, 16, 32, ⟨280, by decide⟩, by decide⟩
private theorem exists_682 (hp1 : Odd 682) (hp2 : Squarefree 682) (hp3 : (∀ first second : ℕ, 682 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 682) x y z w :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_683 (hp1 : Odd 683) (hp2 : Squarefree 683) (hp3 : (∀ first second : ℕ, 683 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 683) x y z w :=
  by exact ⟨6, 16, 46, 18, ⟨266, by decide⟩, by decide⟩
private theorem exists_684 (hp1 : Odd 684) (hp2 : Squarefree 684) (hp3 : (∀ first second : ℕ, 684 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 684) x y z w :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_685 (hp1 : Odd 685) (hp2 : Squarefree 685) (hp3 : (∀ first second : ℕ, 685 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 685) x y z w :=
  by exact ⟨2, 36, 12, 36, ⟨294, by decide⟩, by decide⟩

private theorem block_536_560 (core : ℕ) (hlo : 536 ≤ core) (hhi : core ≤ 560) (h0 : Odd core) (h1 : Squarefree core) (h2 : (∀ first second : ℕ, core ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) :
    ∃ x y z w : ℕ, P (4 * core) x y z w := by
  interval_cases core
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
private theorem block_561_585 (core : ℕ) (hlo : 561 ≤ core) (hhi : core ≤ 585) (h0 : Odd core) (h1 : Squarefree core) (h2 : (∀ first second : ℕ, core ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) :
    ∃ x y z w : ℕ, P (4 * core) x y z w := by
  interval_cases core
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
private theorem block_586_610 (core : ℕ) (hlo : 586 ≤ core) (hhi : core ≤ 610) (h0 : Odd core) (h1 : Squarefree core) (h2 : (∀ first second : ℕ, core ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) :
    ∃ x y z w : ℕ, P (4 * core) x y z w := by
  interval_cases core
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
  · exact exists_601 h0 h1 h2
  · exact exists_602 h0 h1 h2
  · exact exists_603 h0 h1 h2
  · exact exists_604 h0 h1 h2
  · exact exists_605 h0 h1 h2
  · exact exists_606 h0 h1 h2
  · exact exists_607 h0 h1 h2
  · exact exists_608 h0 h1 h2
  · exact exists_609 h0 h1 h2
  · exact exists_610 h0 h1 h2
private theorem block_611_635 (core : ℕ) (hlo : 611 ≤ core) (hhi : core ≤ 635) (h0 : Odd core) (h1 : Squarefree core) (h2 : (∀ first second : ℕ, core ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) :
    ∃ x y z w : ℕ, P (4 * core) x y z w := by
  interval_cases core
  · exact exists_611 h0 h1 h2
  · exact exists_612 h0 h1 h2
  · exact exists_613 h0 h1 h2
  · exact exists_614 h0 h1 h2
  · exact exists_615 h0 h1 h2
  · exact exists_616 h0 h1 h2
  · exact exists_617 h0 h1 h2
  · exact exists_618 h0 h1 h2
  · exact exists_619 h0 h1 h2
  · exact exists_620 h0 h1 h2
  · exact exists_621 h0 h1 h2
  · exact exists_622 h0 h1 h2
  · exact exists_623 h0 h1 h2
  · exact exists_624 h0 h1 h2
  · exact exists_625 h0 h1 h2
  · exact exists_626 h0 h1 h2
  · exact exists_627 h0 h1 h2
  · exact exists_628 h0 h1 h2
  · exact exists_629 h0 h1 h2
  · exact exists_630 h0 h1 h2
  · exact exists_631 h0 h1 h2
  · exact exists_632 h0 h1 h2
  · exact exists_633 h0 h1 h2
  · exact exists_634 h0 h1 h2
  · exact exists_635 h0 h1 h2
private theorem block_636_660 (core : ℕ) (hlo : 636 ≤ core) (hhi : core ≤ 660) (h0 : Odd core) (h1 : Squarefree core) (h2 : (∀ first second : ℕ, core ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) :
    ∃ x y z w : ℕ, P (4 * core) x y z w := by
  interval_cases core
  · exact exists_636 h0 h1 h2
  · exact exists_637 h0 h1 h2
  · exact exists_638 h0 h1 h2
  · exact exists_639 h0 h1 h2
  · exact exists_640 h0 h1 h2
  · exact exists_641 h0 h1 h2
  · exact exists_642 h0 h1 h2
  · exact exists_643 h0 h1 h2
  · exact exists_644 h0 h1 h2
  · exact exists_645 h0 h1 h2
  · exact exists_646 h0 h1 h2
  · exact exists_647 h0 h1 h2
  · exact exists_648 h0 h1 h2
  · exact exists_649 h0 h1 h2
  · exact exists_650 h0 h1 h2
  · exact exists_651 h0 h1 h2
  · exact exists_652 h0 h1 h2
  · exact exists_653 h0 h1 h2
  · exact exists_654 h0 h1 h2
  · exact exists_655 h0 h1 h2
  · exact exists_656 h0 h1 h2
  · exact exists_657 h0 h1 h2
  · exact exists_658 h0 h1 h2
  · exact exists_659 h0 h1 h2
  · exact exists_660 h0 h1 h2
private theorem block_661_685 (core : ℕ) (hlo : 661 ≤ core) (hhi : core ≤ 685) (h0 : Odd core) (h1 : Squarefree core) (h2 : (∀ first second : ℕ, core ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) :
    ∃ x y z w : ℕ, P (4 * core) x y z w := by
  interval_cases core
  · exact exists_661 h0 h1 h2
  · exact exists_662 h0 h1 h2
  · exact exists_663 h0 h1 h2
  · exact exists_664 h0 h1 h2
  · exact exists_665 h0 h1 h2
  · exact exists_666 h0 h1 h2
  · exact exists_667 h0 h1 h2
  · exact exists_668 h0 h1 h2
  · exact exists_669 h0 h1 h2
  · exact exists_670 h0 h1 h2
  · exact exists_671 h0 h1 h2
  · exact exists_672 h0 h1 h2
  · exact exists_673 h0 h1 h2
  · exact exists_674 h0 h1 h2
  · exact exists_675 h0 h1 h2
  · exact exists_676 h0 h1 h2
  · exact exists_677 h0 h1 h2
  · exact exists_678 h0 h1 h2
  · exact exists_679 h0 h1 h2
  · exact exists_680 h0 h1 h2
  · exact exists_681 h0 h1 h2
  · exact exists_682 h0 h1 h2
  · exact exists_683 h0 h1 h2
  · exact exists_684 h0 h1 h2
  · exact exists_685 h0 h1 h2

private theorem of_range (core : ℕ) (hlo : 536 ≤ core) (hN : core ≤ 685) (h0 : Odd core) (h1 : Squarefree core) (h2 : (∀ first second : ℕ, core ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) :
    ∃ x y z w : ℕ, P (4 * core) x y z w := by
  rcases Nat.lt_or_ge core 561 with h561 | h561
  · exact block_536_560 core hlo (Nat.lt_succ_iff.mp h561) h0 h1 h2
  rcases Nat.lt_or_ge core 586 with h586 | h586
  · exact block_561_585 core h561 (Nat.lt_succ_iff.mp h586) h0 h1 h2
  rcases Nat.lt_or_ge core 611 with h611 | h611
  · exact block_586_610 core h586 (Nat.lt_succ_iff.mp h611) h0 h1 h2
  rcases Nat.lt_or_ge core 636 with h636 | h636
  · exact block_611_635 core h611 (Nat.lt_succ_iff.mp h636) h0 h1 h2
  rcases Nat.lt_or_ge core 661 with h661 | h661
  · exact block_636_660 core h636 (Nat.lt_succ_iff.mp h661) h0 h1 h2
  exact block_661_685 core h661 hN h0 h1 h2

def H1 : Prop := ∀ core : ℕ, 535 < core → core ≤ 685 → Odd core → Squarefree core → (∀ first second : ℕ, core ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4) → ∃ x y z w : ℕ, P (4 * core) x y z w

def H2 : Prop := ∀ core : ℕ, 685 < core → Odd core → Squarefree core → (∀ first second : ℕ, core ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4) → ∃ x y z w : ℕ, P (4 * core) x y z w

theorem H1_holds : H1 := by
  intro core hlo hhi h0 h1 h2
  have hl : 536 ≤ core := by omega
  exact of_range core hl hhi h0 h1 h2

theorem main : H1 → H2 → OMA.R_oeis_a281659_R1_H1_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 core hlo a0 a1 a2
  by_cases hle : core ≤ 685
  · exact h1 core hlo hle a0 a1 a2
  · exact h2 core (by omega) a0 a1 a2

end OMA.R_oeis_a281659_R1_H1_R1_H2_R1_H2_R1_H2_R1

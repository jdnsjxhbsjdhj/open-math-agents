import OMAReductions.R_oeis_a273432_R1_H4_R1_H1_R1_H2_R1
import Mathlib

/-! Threshold split for H2 of oeis-a273432.R1.H4.R1.H1.R1.H2.R1 at b = 705 (cases in [556, 705]). -/

namespace OMA.R_oeis_a273432_R1_H4_R1_H1_R1_H2_R1_H2_R1

private theorem ex_0_556 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * (8 * 556 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨4, 90, 20, by decide, by decide, by decide⟩
private theorem ex_0_557 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * (8 * 557 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨1, 27, 64, by decide, by decide, by decide⟩
private theorem ex_0_558 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * (8 * 558 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨1, 15, 66, by decide, by decide, by decide⟩
private theorem ex_0_559 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * (8 * 559 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨7, 15, 66, by decide, by decide, by decide⟩
private theorem ex_0_560 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * (8 * 560 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨1, 63, 50, by decide, by decide, by decide⟩
private theorem ex_0_561 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * (8 * 561 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨2, 36, 62, by decide, by decide, by decide⟩
private theorem ex_0_562 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * (8 * 562 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨1, 17, 66, by decide, by decide, by decide⟩
private theorem ex_0_563 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * (8 * 563 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨7, 17, 66, by decide, by decide, by decide⟩
private theorem ex_0_564 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * (8 * 564 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨1, 29, 64, by decide, by decide, by decide⟩
private theorem ex_0_565 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * (8 * 565 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨1, 43, 60, by decide, by decide, by decide⟩
private theorem ex_0_566 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * (8 * 566 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨7, 43, 60, by decide, by decide, by decide⟩
private theorem ex_0_567 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * (8 * 567 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨1, 53, 56, by decide, by decide, by decide⟩
private theorem ex_0_568 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * (8 * 568 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨1, 67, 48, by decide, by decide, by decide⟩
private theorem ex_0_569 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * (8 * 569 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨2, 20, 66, by decide, by decide, by decide⟩
private theorem ex_0_570 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * (8 * 570 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨1, 49, 58, by decide, by decide, by decide⟩
private theorem ex_0_571 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * (8 * 571 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨7, 49, 58, by decide, by decide, by decide⟩
private theorem ex_0_572 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * (8 * 572 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨1, 93, 16, by decide, by decide, by decide⟩
private theorem ex_0_573 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * (8 * 573 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨7, 93, 16, by decide, by decide, by decide⟩
private theorem ex_0_574 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * (8 * 574 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨4, 54, 56, by decide, by decide, by decide⟩
private theorem ex_0_575 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * (8 * 575 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨1, 39, 62, by decide, by decide, by decide⟩
private theorem ex_0_576 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * (8 * 576 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨1, 45, 60, by decide, by decide, by decide⟩
private theorem ex_0_577 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * (8 * 577 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨1, 23, 66, by decide, by decide, by decide⟩
private theorem ex_0_578 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * (8 * 578 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨1, 3, 68, by decide, by decide, by decide⟩
private theorem ex_0_579 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * (8 * 579 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨1, 5, 68, by decide, by decide, by decide⟩
private theorem ex_0_580 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * (8 * 580 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨2, 24, 66, by decide, by decide, by decide⟩
private theorem ex_0_581 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * (8 * 581 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨2, 76, 42, by decide, by decide, by decide⟩
private theorem ex_0_582 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * (8 * 582 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨4, 46, 60, by decide, by decide, by decide⟩
private theorem ex_0_583 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * (8 * 583 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨1, 25, 66, by decide, by decide, by decide⟩
private theorem ex_0_584 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * (8 * 584 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨4, 10, 68, by decide, by decide, by decide⟩
private theorem ex_0_585 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * (8 * 585 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨1, 11, 68, by decide, by decide, by decide⟩
private theorem ex_0_586 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * (8 * 586 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨7, 11, 68, by decide, by decide, by decide⟩
private theorem ex_0_587 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * (8 * 587 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨10, 84, 34, by decide, by decide, by decide⟩
private theorem ex_0_588 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * (8 * 588 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨1, 13, 68, by decide, by decide, by decide⟩
private theorem ex_0_589 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * (8 * 589 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨1, 91, 24, by decide, by decide, by decide⟩
private theorem ex_0_590 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * (8 * 590 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨1, 81, 38, by decide, by decide, by decide⟩
private theorem ex_0_591 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * (8 * 591 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨7, 81, 38, by decide, by decide, by decide⟩
private theorem ex_0_592 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * (8 * 592 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨1, 83, 36, by decide, by decide, by decide⟩
private theorem ex_0_593 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * (8 * 593 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨1, 75, 44, by decide, by decide, by decide⟩
private theorem ex_0_594 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * (8 * 594 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨4, 70, 48, by decide, by decide, by decide⟩
private theorem ex_0_595 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * (8 * 595 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨10, 28, 66, by decide, by decide, by decide⟩
private theorem ex_0_596 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * (8 * 596 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨2, 88, 30, by decide, by decide, by decide⟩
private theorem ex_0_597 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * (8 * 597 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨1, 37, 64, by decide, by decide, by decide⟩
private theorem ex_0_598 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * (8 * 598 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨4, 18, 68, by decide, by decide, by decide⟩
private theorem ex_0_599 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * (8 * 599 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨13, 17, 68, by decide, by decide, by decide⟩
private theorem ex_0_600 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * (8 * 600 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨1, 19, 68, by decide, by decide, by decide⟩
private theorem ex_0_601 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * (8 * 601 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨2, 44, 62, by decide, by decide, by decide⟩
private theorem ex_0_602 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * (8 * 602 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨4, 38, 64, by decide, by decide, by decide⟩
private theorem ex_0_603 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * (8 * 603 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨10, 44, 62, by decide, by decide, by decide⟩
private theorem ex_0_604 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * (8 * 604 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨1, 31, 66, by decide, by decide, by decide⟩
private theorem ex_0_605 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * (8 * 605 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨1, 21, 68, by decide, by decide, by decide⟩
private theorem ex_0_606 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * (8 * 606 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨4, 50, 60, by decide, by decide, by decide⟩
private theorem ex_0_607 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * (8 * 607 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨1, 89, 30, by decide, by decide, by decide⟩
private theorem ex_0_608 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * (8 * 608 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨2, 32, 66, by decide, by decide, by decide⟩
private theorem ex_0_609 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * (8 * 609 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨1, 55, 58, by decide, by decide, by decide⟩
private theorem ex_0_610 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * (8 * 610 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨1, 79, 42, by decide, by decide, by decide⟩
private theorem ex_0_611 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * (8 * 611 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨7, 79, 42, by decide, by decide, by decide⟩
private theorem ex_0_612 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * (8 * 612 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨1, 1, 70, by decide, by decide, by decide⟩
private theorem ex_0_613 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * (8 * 613 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨1, 85, 36, by decide, by decide, by decide⟩
private theorem ex_0_614 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * (8 * 614 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨1, 99, 4, by decide, by decide, by decide⟩
private theorem ex_0_615 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * (8 * 615 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨1, 7, 70, by decide, by decide, by decide⟩
private theorem ex_0_616 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * (8 * 616 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨2, 8, 70, by decide, by decide, by decide⟩
private theorem ex_0_617 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * (8 * 617 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨1, 9, 70, by decide, by decide, by decide⟩
private theorem ex_0_618 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * (8 * 618 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨1, 47, 62, by decide, by decide, by decide⟩
private theorem ex_0_619 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * (8 * 619 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨7, 47, 62, by decide, by decide, by decide⟩
private theorem ex_0_620 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * (8 * 620 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨1, 99, 8, by decide, by decide, by decide⟩
private theorem ex_0_621 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * (8 * 621 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨2, 12, 70, by decide, by decide, by decide⟩
private theorem ex_0_622 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * (8 * 622 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨4, 42, 64, by decide, by decide, by decide⟩
private theorem ex_0_623 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * (8 * 623 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨1, 27, 68, by decide, by decide, by decide⟩
private theorem ex_0_624 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * (8 * 624 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨1, 61, 56, by decide, by decide, by decide⟩
private theorem ex_0_625 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * (8 * 625 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨1, 53, 60, by decide, by decide, by decide⟩
private theorem ex_0_626 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * (8 * 626 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨1, 15, 70, by decide, by decide, by decide⟩
private theorem ex_0_627 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * (8 * 627 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨1, 43, 64, by decide, by decide, by decide⟩
private theorem ex_0_628 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * (8 * 628 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨1, 65, 54, by decide, by decide, by decide⟩
private theorem ex_0_629 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * (8 * 629 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨2, 100, 6, by decide, by decide, by decide⟩
private theorem ex_0_630 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * (8 * 630 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨1, 17, 70, by decide, by decide, by decide⟩
private theorem ex_0_631 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * (8 * 631 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨7, 17, 70, by decide, by decide, by decide⟩
private theorem ex_0_632 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * (8 * 632 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨4, 54, 60, by decide, by decide, by decide⟩
private theorem ex_0_633 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * (8 * 633 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨13, 37, 66, by decide, by decide, by decide⟩
private theorem ex_0_634 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * (8 * 634 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨4, 30, 68, by decide, by decide, by decide⟩
private theorem ex_0_635 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * (8 * 635 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨1, 69, 52, by decide, by decide, by decide⟩
private theorem ex_0_636 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * (8 * 636 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨2, 72, 50, by decide, by decide, by decide⟩
private theorem ex_0_637 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * (8 * 637 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨1, 101, 0, by decide, by decide, by decide⟩
private theorem ex_0_638 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * (8 * 638 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨1, 45, 64, by decide, by decide, by decide⟩
private theorem ex_0_639 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * (8 * 639 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨1, 39, 66, by decide, by decide, by decide⟩
private theorem ex_0_640 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * (8 * 640 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨7, 39, 66, by decide, by decide, by decide⟩
private theorem ex_0_641 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * (8 * 641 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨2, 92, 30, by decide, by decide, by decide⟩
private theorem ex_0_642 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * (8 * 642 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨13, 55, 60, by decide, by decide, by decide⟩
private theorem ex_0_643 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * (8 * 643 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨10, 92, 30, by decide, by decide, by decide⟩
private theorem ex_0_644 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * (8 * 644 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨1, 99, 16, by decide, by decide, by decide⟩
private theorem ex_0_645 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * (8 * 645 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨1, 23, 70, by decide, by decide, by decide⟩
private theorem ex_0_646 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * (8 * 646 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨7, 23, 70, by decide, by decide, by decide⟩
private theorem ex_0_647 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * (8 * 647 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨10, 60, 58, by decide, by decide, by decide⟩
private theorem ex_0_648 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * (8 * 648 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨1, 3, 72, by decide, by decide, by decide⟩
private theorem ex_0_649 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * (8 * 649 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨1, 5, 72, by decide, by decide, by decide⟩
private theorem ex_0_650 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * (8 * 650 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨4, 6, 72, by decide, by decide, by decide⟩
private theorem ex_0_651 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * (8 * 651 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨1, 25, 70, by decide, by decide, by decide⟩
private theorem ex_0_652 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * (8 * 652 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨4, 102, 4, by decide, by decide, by decide⟩
private theorem ex_0_653 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * (8 * 653 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨1, 87, 38, by decide, by decide, by decide⟩
private theorem ex_0_654 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * (8 * 654 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨1, 35, 68, by decide, by decide, by decide⟩
private theorem ex_0_655 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * (8 * 655 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨1, 11, 72, by decide, by decide, by decide⟩
private theorem ex_0_656 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * (8 * 656 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨7, 11, 72, by decide, by decide, by decide⟩
private theorem ex_0_657 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * (8 * 657 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨16, 102, 4, by decide, by decide, by decide⟩
private theorem ex_0_658 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * (8 * 658 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨1, 13, 72, by decide, by decide, by decide⟩
private theorem ex_0_659 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * (8 * 659 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨7, 13, 72, by decide, by decide, by decide⟩
private theorem ex_0_660 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * (8 * 660 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨2, 96, 26, by decide, by decide, by decide⟩
private theorem ex_0_661 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * (8 * 661 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨2, 28, 70, by decide, by decide, by decide⟩
private theorem ex_0_662 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * (8 * 662 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨1, 99, 20, by decide, by decide, by decide⟩
private theorem ex_0_663 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * (8 * 663 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨1, 37, 68, by decide, by decide, by decide⟩
private theorem ex_0_664 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * (8 * 664 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨2, 80, 46, by decide, by decide, by decide⟩
private theorem ex_0_665 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * (8 * 665 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨2, 44, 66, by decide, by decide, by decide⟩
private theorem ex_0_666 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * (8 * 666 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨10, 80, 46, by decide, by decide, by decide⟩
private theorem ex_0_667 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * (8 * 667 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨1, 59, 60, by decide, by decide, by decide⟩
private theorem ex_0_668 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * (8 * 668 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨1, 63, 58, by decide, by decide, by decide⟩
private theorem ex_0_669 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * (8 * 669 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨1, 55, 62, by decide, by decide, by decide⟩
private theorem ex_0_670 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * (8 * 670 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨1, 19, 72, by decide, by decide, by decide⟩
private theorem ex_0_671 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * (8 * 671 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨7, 19, 72, by decide, by decide, by decide⟩
private theorem ex_0_672 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * (8 * 672 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨1, 31, 70, by decide, by decide, by decide⟩
private theorem ex_0_673 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * (8 * 673 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨2, 76, 50, by decide, by decide, by decide⟩
private theorem ex_0_674 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * (8 * 674 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨1, 51, 64, by decide, by decide, by decide⟩
private theorem ex_0_675 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * (8 * 675 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨1, 21, 72, by decide, by decide, by decide⟩
private theorem ex_0_676 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * (8 * 676 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨1, 95, 30, by decide, by decide, by decide⟩
private theorem ex_0_677 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * (8 * 677 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨7, 95, 30, by decide, by decide, by decide⟩
private theorem ex_0_678 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * (8 * 678 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨4, 22, 72, by decide, by decide, by decide⟩
private theorem ex_0_679 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * (8 * 679 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨1, 71, 54, by decide, by decide, by decide⟩
private theorem ex_0_680 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * (8 * 680 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨1, 33, 70, by decide, by decide, by decide⟩
private theorem ex_0_681 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * (8 * 681 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨7, 33, 70, by decide, by decide, by decide⟩
private theorem ex_0_682 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * (8 * 682 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨1, 47, 66, by decide, by decide, by decide⟩
private theorem ex_0_683 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * (8 * 683 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨1, 57, 62, by decide, by decide, by decide⟩
private theorem ex_0_684 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * (8 * 684 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨1, 1, 74, by decide, by decide, by decide⟩
private theorem ex_0_685 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * (8 * 685 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨2, 4, 74, by decide, by decide, by decide⟩
private theorem ex_0_686 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * (8 * 686 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨13, 41, 68, by decide, by decide, by decide⟩
private theorem ex_0_687 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * (8 * 687 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨1, 7, 74, by decide, by decide, by decide⟩
private theorem ex_0_688 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * (8 * 688 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨2, 8, 74, by decide, by decide, by decide⟩
private theorem ex_0_689 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * (8 * 689 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨1, 9, 74, by decide, by decide, by decide⟩
private theorem ex_0_690 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * (8 * 690 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨4, 26, 72, by decide, by decide, by decide⟩
private theorem ex_0_691 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * (8 * 691 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨37, 103, 0, by decide, by decide, by decide⟩
private theorem ex_0_692 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * (8 * 692 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨13, 35, 70, by decide, by decide, by decide⟩
private theorem ex_0_693 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * (8 * 693 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨1, 27, 72, by decide, by decide, by decide⟩
private theorem ex_0_694 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * (8 * 694 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨1, 49, 66, by decide, by decide, by decide⟩
private theorem ex_0_695 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * (8 * 695 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨7, 49, 66, by decide, by decide, by decide⟩
private theorem ex_0_696 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * (8 * 696 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨19, 35, 70, by decide, by decide, by decide⟩
private theorem ex_0_697 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * (8 * 697 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨1, 73, 54, by decide, by decide, by decide⟩
private theorem ex_0_698 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * (8 * 698 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨1, 15, 74, by decide, by decide, by decide⟩
private theorem ex_0_699 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * (8 * 699 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨7, 15, 74, by decide, by decide, by decide⟩
private theorem ex_0_700 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * (8 * 700 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨1, 29, 72, by decide, by decide, by decide⟩
private theorem ex_0_701 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * (8 * 701 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨1, 105, 10, by decide, by decide, by decide⟩
private theorem ex_0_702 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * (8 * 702 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨1, 17, 74, by decide, by decide, by decide⟩
private theorem ex_0_703 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * (8 * 703 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨1, 103, 18, by decide, by decide, by decide⟩
private theorem ex_0_704 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * (8 * 704 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨1, 45, 68, by decide, by decide, by decide⟩
private theorem ex_0_705 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * (8 * 705 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨2, 60, 62, by decide, by decide, by decide⟩

private theorem blk_0_556_580 (b : ℕ) (hlo : 556 ≤ b) (hhi : b ≤ 580) : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * (8 * b + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := by
  interval_cases b
  · exact ex_0_556
  · exact ex_0_557
  · exact ex_0_558
  · exact ex_0_559
  · exact ex_0_560
  · exact ex_0_561
  · exact ex_0_562
  · exact ex_0_563
  · exact ex_0_564
  · exact ex_0_565
  · exact ex_0_566
  · exact ex_0_567
  · exact ex_0_568
  · exact ex_0_569
  · exact ex_0_570
  · exact ex_0_571
  · exact ex_0_572
  · exact ex_0_573
  · exact ex_0_574
  · exact ex_0_575
  · exact ex_0_576
  · exact ex_0_577
  · exact ex_0_578
  · exact ex_0_579
  · exact ex_0_580
private theorem blk_0_581_605 (b : ℕ) (hlo : 581 ≤ b) (hhi : b ≤ 605) : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * (8 * b + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := by
  interval_cases b
  · exact ex_0_581
  · exact ex_0_582
  · exact ex_0_583
  · exact ex_0_584
  · exact ex_0_585
  · exact ex_0_586
  · exact ex_0_587
  · exact ex_0_588
  · exact ex_0_589
  · exact ex_0_590
  · exact ex_0_591
  · exact ex_0_592
  · exact ex_0_593
  · exact ex_0_594
  · exact ex_0_595
  · exact ex_0_596
  · exact ex_0_597
  · exact ex_0_598
  · exact ex_0_599
  · exact ex_0_600
  · exact ex_0_601
  · exact ex_0_602
  · exact ex_0_603
  · exact ex_0_604
  · exact ex_0_605
private theorem blk_0_606_630 (b : ℕ) (hlo : 606 ≤ b) (hhi : b ≤ 630) : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * (8 * b + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := by
  interval_cases b
  · exact ex_0_606
  · exact ex_0_607
  · exact ex_0_608
  · exact ex_0_609
  · exact ex_0_610
  · exact ex_0_611
  · exact ex_0_612
  · exact ex_0_613
  · exact ex_0_614
  · exact ex_0_615
  · exact ex_0_616
  · exact ex_0_617
  · exact ex_0_618
  · exact ex_0_619
  · exact ex_0_620
  · exact ex_0_621
  · exact ex_0_622
  · exact ex_0_623
  · exact ex_0_624
  · exact ex_0_625
  · exact ex_0_626
  · exact ex_0_627
  · exact ex_0_628
  · exact ex_0_629
  · exact ex_0_630
private theorem blk_0_631_655 (b : ℕ) (hlo : 631 ≤ b) (hhi : b ≤ 655) : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * (8 * b + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := by
  interval_cases b
  · exact ex_0_631
  · exact ex_0_632
  · exact ex_0_633
  · exact ex_0_634
  · exact ex_0_635
  · exact ex_0_636
  · exact ex_0_637
  · exact ex_0_638
  · exact ex_0_639
  · exact ex_0_640
  · exact ex_0_641
  · exact ex_0_642
  · exact ex_0_643
  · exact ex_0_644
  · exact ex_0_645
  · exact ex_0_646
  · exact ex_0_647
  · exact ex_0_648
  · exact ex_0_649
  · exact ex_0_650
  · exact ex_0_651
  · exact ex_0_652
  · exact ex_0_653
  · exact ex_0_654
  · exact ex_0_655
private theorem blk_0_656_680 (b : ℕ) (hlo : 656 ≤ b) (hhi : b ≤ 680) : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * (8 * b + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := by
  interval_cases b
  · exact ex_0_656
  · exact ex_0_657
  · exact ex_0_658
  · exact ex_0_659
  · exact ex_0_660
  · exact ex_0_661
  · exact ex_0_662
  · exact ex_0_663
  · exact ex_0_664
  · exact ex_0_665
  · exact ex_0_666
  · exact ex_0_667
  · exact ex_0_668
  · exact ex_0_669
  · exact ex_0_670
  · exact ex_0_671
  · exact ex_0_672
  · exact ex_0_673
  · exact ex_0_674
  · exact ex_0_675
  · exact ex_0_676
  · exact ex_0_677
  · exact ex_0_678
  · exact ex_0_679
  · exact ex_0_680
private theorem blk_0_681_705 (b : ℕ) (hlo : 681 ≤ b) (hhi : b ≤ 705) : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * (8 * b + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := by
  interval_cases b
  · exact ex_0_681
  · exact ex_0_682
  · exact ex_0_683
  · exact ex_0_684
  · exact ex_0_685
  · exact ex_0_686
  · exact ex_0_687
  · exact ex_0_688
  · exact ex_0_689
  · exact ex_0_690
  · exact ex_0_691
  · exact ex_0_692
  · exact ex_0_693
  · exact ex_0_694
  · exact ex_0_695
  · exact ex_0_696
  · exact ex_0_697
  · exact ex_0_698
  · exact ex_0_699
  · exact ex_0_700
  · exact ex_0_701
  · exact ex_0_702
  · exact ex_0_703
  · exact ex_0_704
  · exact ex_0_705

private theorem rng_0 (b : ℕ) (hlo : 556 ≤ b) (hN : b ≤ 705) : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * (8 * b + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := by
  rcases Nat.lt_or_ge b 581 with h581 | h581
  · exact blk_0_556_580 b hlo (Nat.lt_succ_iff.mp h581)
  rcases Nat.lt_or_ge b 606 with h606 | h606
  · exact blk_0_581_605 b h581 (Nat.lt_succ_iff.mp h606)
  rcases Nat.lt_or_ge b 631 with h631 | h631
  · exact blk_0_606_630 b h606 (Nat.lt_succ_iff.mp h631)
  rcases Nat.lt_or_ge b 656 with h656 | h656
  · exact blk_0_631_655 b h631 (Nat.lt_succ_iff.mp h656)
  rcases Nat.lt_or_ge b 681 with h681 | h681
  · exact blk_0_656_680 b h656 (Nat.lt_succ_iff.mp h681)
  exact blk_0_681_705 b h681 hN

private theorem ex_1_556 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * 4 * (8 * 556 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨2, 58, 127, by decide, by decide, by decide⟩
private theorem ex_1_557 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * 4 * (8 * 557 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨4, 80, 121, by decide, by decide, by decide⟩
private theorem ex_1_558 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * 4 * (8 * 558 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨10, 86, 119, by decide, by decide, by decide⟩
private theorem ex_1_559 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * 4 * (8 * 559 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨10, 50, 129, by decide, by decide, by decide⟩
private theorem ex_1_560 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * 4 * (8 * 560 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨2, 106, 111, by decide, by decide, by decide⟩
private theorem ex_1_561 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * 4 * (8 * 561 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨2, 102, 113, by decide, by decide, by decide⟩
private theorem ex_1_562 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * 4 * (8 * 562 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨2, 82, 121, by decide, by decide, by decide⟩
private theorem ex_1_563 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * 4 * (8 * 563 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨4, 88, 119, by decide, by decide, by decide⟩
private theorem ex_1_564 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * 4 * (8 * 564 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨10, 62, 127, by decide, by decide, by decide⟩
private theorem ex_1_565 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * 4 * (8 * 565 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨2, 54, 129, by decide, by decide, by decide⟩
private theorem ex_1_566 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * 4 * (8 * 566 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨2, 190, 9, by decide, by decide, by decide⟩
private theorem ex_1_567 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * 4 * (8 * 567 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨2, 162, 71, by decide, by decide, by decide⟩
private theorem ex_1_568 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * 4 * (8 * 568 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨16, 108, 111, by decide, by decide, by decide⟩
private theorem ex_1_569 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * 4 * (8 * 569 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨2, 2, 135, by decide, by decide, by decide⟩
private theorem ex_1_570 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * 4 * (8 * 570 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨2, 186, 31, by decide, by decide, by decide⟩
private theorem ex_1_571 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * 4 * (8 * 571 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨4, 144, 89, by decide, by decide, by decide⟩
private theorem ex_1_572 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * 4 * (8 * 572 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨2, 14, 135, by decide, by decide, by decide⟩
private theorem ex_1_573 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * 4 * (8 * 573 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨4, 16, 135, by decide, by decide, by decide⟩
private theorem ex_1_574 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * 4 * (8 * 574 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨2, 18, 135, by decide, by decide, by decide⟩
private theorem ex_1_575 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * 4 * (8 * 575 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨2, 154, 81, by decide, by decide, by decide⟩
private theorem ex_1_576 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * 4 * (8 * 576 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨2, 162, 73, by decide, by decide, by decide⟩
private theorem ex_1_577 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * 4 * (8 * 577 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨4, 192, 7, by decide, by decide, by decide⟩
private theorem ex_1_578 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * 4 * (8 * 578 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨4, 24, 135, by decide, by decide, by decide⟩
private theorem ex_1_579 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * 4 * (8 * 579 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨2, 126, 103, by decide, by decide, by decide⟩
private theorem ex_1_580 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * 4 * (8 * 580 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨2, 70, 127, by decide, by decide, by decide⟩
private theorem ex_1_581 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * 4 * (8 * 581 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨4, 116, 109, by decide, by decide, by decide⟩
private theorem ex_1_582 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * 4 * (8 * 582 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨16, 108, 113, by decide, by decide, by decide⟩
private theorem ex_1_583 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * 4 * (8 * 583 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨2, 30, 135, by decide, by decide, by decide⟩
private theorem ex_1_584 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * 4 * (8 * 584 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨10, 90, 121, by decide, by decide, by decide⟩
private theorem ex_1_585 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * 4 * (8 * 585 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨4, 32, 135, by decide, by decide, by decide⟩
private theorem ex_1_586 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * 4 * (8 * 586 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨2, 2, 137, by decide, by decide, by decide⟩
private theorem ex_1_587 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * 4 * (8 * 587 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨2, 34, 135, by decide, by decide, by decide⟩
private theorem ex_1_588 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * 4 * (8 * 588 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨10, 10, 137, by decide, by decide, by decide⟩
private theorem ex_1_589 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * 4 * (8 * 589 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨2, 14, 137, by decide, by decide, by decide⟩
private theorem ex_1_590 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * 4 * (8 * 590 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨2, 194, 9, by decide, by decide, by decide⟩
private theorem ex_1_591 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * 4 * (8 * 591 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨2, 18, 137, by decide, by decide, by decide⟩
private theorem ex_1_592 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * 4 * (8 * 592 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨2, 98, 119, by decide, by decide, by decide⟩
private theorem ex_1_593 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * 4 * (8 * 593 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨10, 186, 41, by decide, by decide, by decide⟩
private theorem ex_1_594 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * 4 * (8 * 594 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨4, 40, 135, by decide, by decide, by decide⟩
private theorem ex_1_595 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * 4 * (8 * 595 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨2, 94, 121, by decide, by decide, by decide⟩
private theorem ex_1_596 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * 4 * (8 * 596 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨2, 70, 129, by decide, by decide, by decide⟩
private theorem ex_1_597 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * 4 * (8 * 597 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨4, 152, 87, by decide, by decide, by decide⟩
private theorem ex_1_598 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * 4 * (8 * 598 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨4, 84, 125, by decide, by decide, by decide⟩
private theorem ex_1_599 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * 4 * (8 * 599 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨10, 78, 127, by decide, by decide, by decide⟩
private theorem ex_1_600 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * 4 * (8 * 600 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨2, 30, 137, by decide, by decide, by decide⟩
private theorem ex_1_601 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * 4 * (8 * 601 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨4, 96, 121, by decide, by decide, by decide⟩
private theorem ex_1_602 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * 4 * (8 * 602 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨2, 46, 135, by decide, by decide, by decide⟩
private theorem ex_1_603 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * 4 * (8 * 603 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨16, 192, 29, by decide, by decide, by decide⟩
private theorem ex_1_604 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * 4 * (8 * 604 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨2, 34, 137, by decide, by decide, by decide⟩
private theorem ex_1_605 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * 4 * (8 * 605 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨2, 74, 129, by decide, by decide, by decide⟩
private theorem ex_1_606 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * 4 * (8 * 606 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨28, 32, 137, by decide, by decide, by decide⟩
private theorem ex_1_607 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * 4 * (8 * 607 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨2, 98, 121, by decide, by decide, by decide⟩
private theorem ex_1_608 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * 4 * (8 * 608 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨2, 50, 135, by decide, by decide, by decide⟩
private theorem ex_1_609 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * 4 * (8 * 609 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨2, 186, 47, by decide, by decide, by decide⟩
private theorem ex_1_610 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * 4 * (8 * 610 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨16, 88, 125, by decide, by decide, by decide⟩
private theorem ex_1_611 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * 4 * (8 * 611 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨2, 190, 39, by decide, by decide, by decide⟩
private theorem ex_1_612 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * 4 * (8 * 612 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨2, 198, 1, by decide, by decide, by decide⟩
private theorem ex_1_613 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * 4 * (8 * 613 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨34, 98, 121, by decide, by decide, by decide⟩
private theorem ex_1_614 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * 4 * (8 * 614 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨10, 42, 137, by decide, by decide, by decide⟩
private theorem ex_1_615 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * 4 * (8 * 615 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨2, 186, 49, by decide, by decide, by decide⟩
private theorem ex_1_616 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * 4 * (8 * 616 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨2, 118, 113, by decide, by decide, by decide⟩
private theorem ex_1_617 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * 4 * (8 * 617 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨2, 122, 111, by decide, by decide, by decide⟩
private theorem ex_1_618 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * 4 * (8 * 618 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨4, 56, 135, by decide, by decide, by decide⟩
private theorem ex_1_619 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * 4 * (8 * 619 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨2, 46, 137, by decide, by decide, by decide⟩
private theorem ex_1_620 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * 4 * (8 * 620 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨4, 92, 125, by decide, by decide, by decide⟩
private theorem ex_1_621 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * 4 * (8 * 621 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨2, 198, 17, by decide, by decide, by decide⟩
private theorem ex_1_622 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * 4 * (8 * 622 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨4, 48, 137, by decide, by decide, by decide⟩
private theorem ex_1_623 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * 4 * (8 * 623 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨4, 12, 141, by decide, by decide, by decide⟩
private theorem ex_1_624 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * 4 * (8 * 624 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨22, 58, 135, by decide, by decide, by decide⟩
private theorem ex_1_625 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * 4 * (8 * 625 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨2, 50, 137, by decide, by decide, by decide⟩
private theorem ex_1_626 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * 4 * (8 * 626 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨2, 158, 87, by decide, by decide, by decide⟩
private theorem ex_1_627 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * 4 * (8 * 627 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨4, 20, 141, by decide, by decide, by decide⟩
private theorem ex_1_628 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * 4 * (8 * 628 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨4, 192, 41, by decide, by decide, by decide⟩
private theorem ex_1_629 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * 4 * (8 * 629 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨2, 62, 135, by decide, by decide, by decide⟩
private theorem ex_1_630 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * 4 * (8 * 630 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨2, 90, 127, by decide, by decide, by decide⟩
private theorem ex_1_631 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * 4 * (8 * 631 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨2, 110, 119, by decide, by decide, by decide⟩
private theorem ex_1_632 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * 4 * (8 * 632 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨10, 54, 137, by decide, by decide, by decide⟩
private theorem ex_1_633 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * 4 * (8 * 633 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨2, 150, 95, by decide, by decide, by decide⟩
private theorem ex_1_634 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * 4 * (8 * 634 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨22, 54, 137, by decide, by decide, by decide⟩
private theorem ex_1_635 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * 4 * (8 * 635 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨2, 86, 129, by decide, by decide, by decide⟩
private theorem ex_1_636 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * 4 * (8 * 636 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨4, 160, 87, by decide, by decide, by decide⟩
private theorem ex_1_637 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * 4 * (8 * 637 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨2, 66, 135, by decide, by decide, by decide⟩
private theorem ex_1_638 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * 4 * (8 * 638 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨4, 112, 119, by decide, by decide, by decide⟩
private theorem ex_1_639 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * 4 * (8 * 639 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨2, 6, 143, by decide, by decide, by decide⟩
private theorem ex_1_640 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * 4 * (8 * 640 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨2, 10, 143, by decide, by decide, by decide⟩
private theorem ex_1_641 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * 4 * (8 * 641 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨2, 182, 63, by decide, by decide, by decide⟩
private theorem ex_1_642 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * 4 * (8 * 642 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨2, 198, 31, by decide, by decide, by decide⟩
private theorem ex_1_643 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * 4 * (8 * 643 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨4, 132, 109, by decide, by decide, by decide⟩
private theorem ex_1_644 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * 4 * (8 * 644 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨2, 202, 15, by decide, by decide, by decide⟩
private theorem ex_1_645 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * 4 * (8 * 645 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨2, 114, 119, by decide, by decide, by decide⟩
private theorem ex_1_646 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * 4 * (8 * 646 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨2, 22, 143, by decide, by decide, by decide⟩
private theorem ex_1_647 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * 4 * (8 * 647 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨4, 160, 89, by decide, by decide, by decide⟩
private theorem ex_1_648 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * 4 * (8 * 648 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨4, 148, 99, by decide, by decide, by decide⟩
private theorem ex_1_649 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * 4 * (8 * 649 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨2, 26, 143, by decide, by decide, by decide⟩
private theorem ex_1_650 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * 4 * (8 * 650 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨4, 64, 137, by decide, by decide, by decide⟩
private theorem ex_1_651 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * 4 * (8 * 651 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨4, 44, 141, by decide, by decide, by decide⟩
private theorem ex_1_652 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * 4 * (8 * 652 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨2, 154, 95, by decide, by decide, by decide⟩
private theorem ex_1_653 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * 4 * (8 * 653 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨4, 112, 121, by decide, by decide, by decide⟩
private theorem ex_1_654 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * 4 * (8 * 654 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨2, 66, 137, by decide, by decide, by decide⟩
private theorem ex_1_655 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * 4 * (8 * 655 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨4, 144, 103, by decide, by decide, by decide⟩
private theorem ex_1_656 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * 4 * (8 * 656 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨2, 170, 81, by decide, by decide, by decide⟩
private theorem ex_1_657 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * 4 * (8 * 657 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨2, 6, 145, by decide, by decide, by decide⟩
private theorem ex_1_658 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * 4 * (8 * 658 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨2, 10, 145, by decide, by decide, by decide⟩
private theorem ex_1_659 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * 4 * (8 * 659 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨2, 142, 105, by decide, by decide, by decide⟩
private theorem ex_1_660 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * 4 * (8 * 660 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨2, 114, 121, by decide, by decide, by decide⟩
private theorem ex_1_661 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * 4 * (8 * 661 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨2, 38, 143, by decide, by decide, by decide⟩
private theorem ex_1_662 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * 4 * (8 * 662 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨10, 18, 145, by decide, by decide, by decide⟩
private theorem ex_1_663 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * 4 * (8 * 663 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨4, 52, 141, by decide, by decide, by decide⟩
private theorem ex_1_664 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * 4 * (8 * 664 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨2, 22, 145, by decide, by decide, by decide⟩
private theorem ex_1_665 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * 4 * (8 * 665 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨2, 134, 111, by decide, by decide, by decide⟩
private theorem ex_1_666 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * 4 * (8 * 666 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨2, 42, 143, by decide, by decide, by decide⟩
private theorem ex_1_667 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * 4 * (8 * 667 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨2, 26, 145, by decide, by decide, by decide⟩
private theorem ex_1_668 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * 4 * (8 * 668 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨4, 92, 131, by decide, by decide, by decide⟩
private theorem ex_1_669 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * 4 * (8 * 669 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨4, 80, 135, by decide, by decide, by decide⟩
private theorem ex_1_670 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * 4 * (8 * 670 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨4, 108, 125, by decide, by decide, by decide⟩
private theorem ex_1_671 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * 4 * (8 * 671 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨2, 202, 33, by decide, by decide, by decide⟩
private theorem ex_1_672 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * 4 * (8 * 672 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨2, 186, 65, by decide, by decide, by decide⟩
private theorem ex_1_673 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * 4 * (8 * 673 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨22, 30, 145, by decide, by decide, by decide⟩
private theorem ex_1_674 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * 4 * (8 * 674 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨2, 82, 135, by decide, by decide, by decide⟩
private theorem ex_1_675 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * 4 * (8 * 675 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨4, 4, 147, by decide, by decide, by decide⟩
private theorem ex_1_676 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * 4 * (8 * 676 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨4, 204, 29, by decide, by decide, by decide⟩
private theorem ex_1_677 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * 4 * (8 * 677 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨2, 146, 105, by decide, by decide, by decide⟩
private theorem ex_1_678 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * 4 * (8 * 678 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨4, 208, 9, by decide, by decide, by decide⟩
private theorem ex_1_679 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * 4 * (8 * 679 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨2, 38, 145, by decide, by decide, by decide⟩
private theorem ex_1_680 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * 4 * (8 * 680 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨16, 16, 147, by decide, by decide, by decide⟩
private theorem ex_1_681 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * 4 * (8 * 681 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨2, 78, 137, by decide, by decide, by decide⟩
private theorem ex_1_682 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * 4 * (8 * 682 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨2, 102, 129, by decide, by decide, by decide⟩
private theorem ex_1_683 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * 4 * (8 * 683 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨10, 150, 103, by decide, by decide, by decide⟩
private theorem ex_1_684 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * 4 * (8 * 684 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨2, 42, 145, by decide, by decide, by decide⟩
private theorem ex_1_685 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * 4 * (8 * 685 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨4, 132, 115, by decide, by decide, by decide⟩
private theorem ex_1_686 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * 4 * (8 * 686 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨4, 80, 137, by decide, by decide, by decide⟩
private theorem ex_1_687 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * 4 * (8 * 687 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨2, 198, 49, by decide, by decide, by decide⟩
private theorem ex_1_688 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * 4 * (8 * 688 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨4, 168, 89, by decide, by decide, by decide⟩
private theorem ex_1_689 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * 4 * (8 * 689 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨2, 194, 57, by decide, by decide, by decide⟩
private theorem ex_1_690 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * 4 * (8 * 690 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨2, 126, 119, by decide, by decide, by decide⟩
private theorem ex_1_691 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * 4 * (8 * 691 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨2, 58, 143, by decide, by decide, by decide⟩
private theorem ex_1_692 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * 4 * (8 * 692 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨4, 100, 131, by decide, by decide, by decide⟩
private theorem ex_1_693 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * 4 * (8 * 693 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨4, 68, 141, by decide, by decide, by decide⟩
private theorem ex_1_694 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * 4 * (8 * 694 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨22, 162, 95, by decide, by decide, by decide⟩
private theorem ex_1_695 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * 4 * (8 * 695 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨2, 106, 129, by decide, by decide, by decide⟩
private theorem ex_1_696 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * 4 * (8 * 696 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨2, 138, 113, by decide, by decide, by decide⟩
private theorem ex_1_697 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * 4 * (8 * 697 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨10, 206, 33, by decide, by decide, by decide⟩
private theorem ex_1_698 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * 4 * (8 * 698 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨4, 116, 125, by decide, by decide, by decide⟩
private theorem ex_1_699 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * 4 * (8 * 699 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨10, 62, 143, by decide, by decide, by decide⟩
private theorem ex_1_700 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * 4 * (8 * 700 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨10, 142, 111, by decide, by decide, by decide⟩
private theorem ex_1_701 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * 4 * (8 * 701 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨16, 40, 147, by decide, by decide, by decide⟩
private theorem ex_1_702 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * 4 * (8 * 702 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨2, 54, 145, by decide, by decide, by decide⟩
private theorem ex_1_703 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * 4 * (8 * 703 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨16, 72, 141, by decide, by decide, by decide⟩
private theorem ex_1_704 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * 4 * (8 * 704 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨10, 162, 97, by decide, by decide, by decide⟩
private theorem ex_1_705 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * 4 * (8 * 705 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨2, 126, 121, by decide, by decide, by decide⟩

private theorem blk_1_556_580 (b : ℕ) (hlo : 556 ≤ b) (hhi : b ≤ 580) : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * 4 * (8 * b + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := by
  interval_cases b
  · exact ex_1_556
  · exact ex_1_557
  · exact ex_1_558
  · exact ex_1_559
  · exact ex_1_560
  · exact ex_1_561
  · exact ex_1_562
  · exact ex_1_563
  · exact ex_1_564
  · exact ex_1_565
  · exact ex_1_566
  · exact ex_1_567
  · exact ex_1_568
  · exact ex_1_569
  · exact ex_1_570
  · exact ex_1_571
  · exact ex_1_572
  · exact ex_1_573
  · exact ex_1_574
  · exact ex_1_575
  · exact ex_1_576
  · exact ex_1_577
  · exact ex_1_578
  · exact ex_1_579
  · exact ex_1_580
private theorem blk_1_581_605 (b : ℕ) (hlo : 581 ≤ b) (hhi : b ≤ 605) : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * 4 * (8 * b + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := by
  interval_cases b
  · exact ex_1_581
  · exact ex_1_582
  · exact ex_1_583
  · exact ex_1_584
  · exact ex_1_585
  · exact ex_1_586
  · exact ex_1_587
  · exact ex_1_588
  · exact ex_1_589
  · exact ex_1_590
  · exact ex_1_591
  · exact ex_1_592
  · exact ex_1_593
  · exact ex_1_594
  · exact ex_1_595
  · exact ex_1_596
  · exact ex_1_597
  · exact ex_1_598
  · exact ex_1_599
  · exact ex_1_600
  · exact ex_1_601
  · exact ex_1_602
  · exact ex_1_603
  · exact ex_1_604
  · exact ex_1_605
private theorem blk_1_606_630 (b : ℕ) (hlo : 606 ≤ b) (hhi : b ≤ 630) : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * 4 * (8 * b + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := by
  interval_cases b
  · exact ex_1_606
  · exact ex_1_607
  · exact ex_1_608
  · exact ex_1_609
  · exact ex_1_610
  · exact ex_1_611
  · exact ex_1_612
  · exact ex_1_613
  · exact ex_1_614
  · exact ex_1_615
  · exact ex_1_616
  · exact ex_1_617
  · exact ex_1_618
  · exact ex_1_619
  · exact ex_1_620
  · exact ex_1_621
  · exact ex_1_622
  · exact ex_1_623
  · exact ex_1_624
  · exact ex_1_625
  · exact ex_1_626
  · exact ex_1_627
  · exact ex_1_628
  · exact ex_1_629
  · exact ex_1_630
private theorem blk_1_631_655 (b : ℕ) (hlo : 631 ≤ b) (hhi : b ≤ 655) : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * 4 * (8 * b + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := by
  interval_cases b
  · exact ex_1_631
  · exact ex_1_632
  · exact ex_1_633
  · exact ex_1_634
  · exact ex_1_635
  · exact ex_1_636
  · exact ex_1_637
  · exact ex_1_638
  · exact ex_1_639
  · exact ex_1_640
  · exact ex_1_641
  · exact ex_1_642
  · exact ex_1_643
  · exact ex_1_644
  · exact ex_1_645
  · exact ex_1_646
  · exact ex_1_647
  · exact ex_1_648
  · exact ex_1_649
  · exact ex_1_650
  · exact ex_1_651
  · exact ex_1_652
  · exact ex_1_653
  · exact ex_1_654
  · exact ex_1_655
private theorem blk_1_656_680 (b : ℕ) (hlo : 656 ≤ b) (hhi : b ≤ 680) : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * 4 * (8 * b + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := by
  interval_cases b
  · exact ex_1_656
  · exact ex_1_657
  · exact ex_1_658
  · exact ex_1_659
  · exact ex_1_660
  · exact ex_1_661
  · exact ex_1_662
  · exact ex_1_663
  · exact ex_1_664
  · exact ex_1_665
  · exact ex_1_666
  · exact ex_1_667
  · exact ex_1_668
  · exact ex_1_669
  · exact ex_1_670
  · exact ex_1_671
  · exact ex_1_672
  · exact ex_1_673
  · exact ex_1_674
  · exact ex_1_675
  · exact ex_1_676
  · exact ex_1_677
  · exact ex_1_678
  · exact ex_1_679
  · exact ex_1_680
private theorem blk_1_681_705 (b : ℕ) (hlo : 681 ≤ b) (hhi : b ≤ 705) : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * 4 * (8 * b + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := by
  interval_cases b
  · exact ex_1_681
  · exact ex_1_682
  · exact ex_1_683
  · exact ex_1_684
  · exact ex_1_685
  · exact ex_1_686
  · exact ex_1_687
  · exact ex_1_688
  · exact ex_1_689
  · exact ex_1_690
  · exact ex_1_691
  · exact ex_1_692
  · exact ex_1_693
  · exact ex_1_694
  · exact ex_1_695
  · exact ex_1_696
  · exact ex_1_697
  · exact ex_1_698
  · exact ex_1_699
  · exact ex_1_700
  · exact ex_1_701
  · exact ex_1_702
  · exact ex_1_703
  · exact ex_1_704
  · exact ex_1_705

private theorem rng_1 (b : ℕ) (hlo : 556 ≤ b) (hN : b ≤ 705) : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * 4 * (8 * b + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := by
  rcases Nat.lt_or_ge b 581 with h581 | h581
  · exact blk_1_556_580 b hlo (Nat.lt_succ_iff.mp h581)
  rcases Nat.lt_or_ge b 606 with h606 | h606
  · exact blk_1_581_605 b h581 (Nat.lt_succ_iff.mp h606)
  rcases Nat.lt_or_ge b 631 with h631 | h631
  · exact blk_1_606_630 b h606 (Nat.lt_succ_iff.mp h631)
  rcases Nat.lt_or_ge b 656 with h656 | h656
  · exact blk_1_631_655 b h631 (Nat.lt_succ_iff.mp h656)
  rcases Nat.lt_or_ge b 681 with h681 | h681
  · exact blk_1_656_680 b h656 (Nat.lt_succ_iff.mp h681)
  exact blk_1_681_705 b h681 hN

private theorem ex_2_556 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 2 ^ 2 = 6 * (8 * 556 + 5) ∧ A ≤ B ∧ (A % 3 = 2 % 3 ∨ A ≤ 2 * 2) := ⟨2, 82, 33, by decide, by decide, by decide⟩
private theorem ex_2_557 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 2 ^ 2 = 6 * (8 * 557 + 5) ∧ A ≤ B ∧ (A % 3 = 2 % 3 ∨ A ≤ 2 * 2) := ⟨4, 92, 15, by decide, by decide, by decide⟩
private theorem ex_2_558 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 2 ^ 2 = 6 * (8 * 558 + 5) ∧ A ≤ B ∧ (A % 3 = 2 % 3 ∨ A ≤ 2 * 2) := ⟨2, 22, 65, by decide, by decide, by decide⟩
private theorem ex_2_559 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 2 ^ 2 = 6 * (8 * 559 + 5) ∧ A ≤ B ∧ (A % 3 = 2 % 3 ∨ A ≤ 2 * 2) := ⟨2, 70, 45, by decide, by decide, by decide⟩
private theorem ex_2_560 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 2 ^ 2 = 6 * (8 * 560 + 5) ∧ A ≤ B ∧ (A % 3 = 2 % 3 ∨ A ≤ 2 * 2) := ⟨2, 54, 55, by decide, by decide, by decide⟩
private theorem ex_2_561 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 2 ^ 2 = 6 * (8 * 561 + 5) ∧ A ≤ B ∧ (A % 3 = 2 % 3 ∨ A ≤ 2 * 2) := ⟨2, 2, 67, by decide, by decide, by decide⟩
private theorem ex_2_562 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 2 ^ 2 = 6 * (8 * 562 + 5) ∧ A ≤ B ∧ (A % 3 = 2 % 3 ∨ A ≤ 2 * 2) := ⟨2, 50, 57, by decide, by decide, by decide⟩
private theorem ex_2_563 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 2 ^ 2 = 6 * (8 * 563 + 5) ∧ A ≤ B ∧ (A % 3 = 2 % 3 ∨ A ≤ 2 * 2) := ⟨2, 6, 67, by decide, by decide, by decide⟩
private theorem ex_2_564 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 2 ^ 2 = 6 * (8 * 564 + 5) ∧ A ≤ B ∧ (A % 3 = 2 % 3 ∨ A ≤ 2 * 2) := ⟨4, 24, 65, by decide, by decide, by decide⟩
private theorem ex_2_565 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 2 ^ 2 = 6 * (8 * 565 + 5) ∧ A ≤ B ∧ (A % 3 = 2 % 3 ∨ A ≤ 2 * 2) := ⟨2, 62, 51, by decide, by decide, by decide⟩
private theorem ex_2_566 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 2 ^ 2 = 6 * (8 * 566 + 5) ∧ A ≤ B ∧ (A % 3 = 2 % 3 ∨ A ≤ 2 * 2) := ⟨8, 8, 67, by decide, by decide, by decide⟩
private theorem ex_2_567 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 2 ^ 2 = 6 * (8 * 567 + 5) ∧ A ≤ B ∧ (A % 3 = 2 % 3 ∨ A ≤ 2 * 2) := ⟨2, 10, 67, by decide, by decide, by decide⟩
private theorem ex_2_568 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 2 ^ 2 = 6 * (8 * 568 + 5) ∧ A ≤ B ∧ (A % 3 = 2 % 3 ∨ A ≤ 2 * 2) := ⟨2, 34, 63, by decide, by decide, by decide⟩
private theorem ex_2_569 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 2 ^ 2 = 6 * (8 * 569 + 5) ∧ A ≤ B ∧ (A % 3 = 2 % 3 ∨ A ≤ 2 * 2) := ⟨14, 62, 51, by decide, by decide, by decide⟩
private theorem ex_2_570 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 2 ^ 2 = 6 * (8 * 570 + 5) ∧ A ≤ B ∧ (A % 3 = 2 % 3 ∨ A ≤ 2 * 2) := ⟨2, 26, 65, by decide, by decide, by decide⟩
private theorem ex_2_571 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 2 ^ 2 = 6 * (8 * 571 + 5) ∧ A ≤ B ∧ (A % 3 = 2 % 3 ∨ A ≤ 2 * 2) := ⟨4, 76, 41, by decide, by decide, by decide⟩
private theorem ex_2_572 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 2 ^ 2 = 6 * (8 * 572 + 5) ∧ A ≤ B ∧ (A % 3 = 2 % 3 ∨ A ≤ 2 * 2) := ⟨2, 66, 49, by decide, by decide, by decide⟩
private theorem ex_2_573 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 2 ^ 2 = 6 * (8 * 573 + 5) ∧ A ≤ B ∧ (A % 3 = 2 % 3 ∨ A ≤ 2 * 2) := ⟨2, 14, 67, by decide, by decide, by decide⟩
private theorem ex_2_574 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 2 ^ 2 = 6 * (8 * 574 + 5) ∧ A ≤ B ∧ (A % 3 = 2 % 3 ∨ A ≤ 2 * 2) := ⟨4, 56, 55, by decide, by decide, by decide⟩
private theorem ex_2_575 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 2 ^ 2 = 6 * (8 * 575 + 5) ∧ A ≤ B ∧ (A % 3 = 2 % 3 ∨ A ≤ 2 * 2) := ⟨2, 42, 61, by decide, by decide, by decide⟩
private theorem ex_2_576 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 2 ^ 2 = 6 * (8 * 576 + 5) ∧ A ≤ B ∧ (A % 3 = 2 % 3 ∨ A ≤ 2 * 2) := ⟨4, 60, 53, by decide, by decide, by decide⟩
private theorem ex_2_577 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 2 ^ 2 = 6 * (8 * 577 + 5) ∧ A ≤ B ∧ (A % 3 = 2 % 3 ∨ A ≤ 2 * 2) := ⟨4, 16, 67, by decide, by decide, by decide⟩
private theorem ex_2_578 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 2 ^ 2 = 6 * (8 * 578 + 5) ∧ A ≤ B ∧ (A % 3 = 2 % 3 ∨ A ≤ 2 * 2) := ⟨8, 16, 67, by decide, by decide, by decide⟩
private theorem ex_2_579 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 2 ^ 2 = 6 * (8 * 579 + 5) ∧ A ≤ B ∧ (A % 3 = 2 % 3 ∨ A ≤ 2 * 2) := ⟨4, 48, 59, by decide, by decide, by decide⟩
private theorem ex_2_580 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 2 ^ 2 = 6 * (8 * 580 + 5) ∧ A ≤ B ∧ (A % 3 = 2 % 3 ∨ A ≤ 2 * 2) := ⟨2, 94, 15, by decide, by decide, by decide⟩
private theorem ex_2_581 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 2 ^ 2 = 6 * (8 * 581 + 5) ∧ A ≤ B ∧ (A % 3 = 2 % 3 ∨ A ≤ 2 * 2) := ⟨2, 18, 67, by decide, by decide, by decide⟩
private theorem ex_2_582 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 2 ^ 2 = 6 * (8 * 582 + 5) ∧ A ≤ B ∧ (A % 3 = 2 % 3 ∨ A ≤ 2 * 2) := ⟨2, 70, 47, by decide, by decide, by decide⟩
private theorem ex_2_583 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 2 ^ 2 = 6 * (8 * 583 + 5) ∧ A ≤ B ∧ (A % 3 = 2 % 3 ∨ A ≤ 2 * 2) := ⟨8, 96, 7, by decide, by decide, by decide⟩
private theorem ex_2_584 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 2 ^ 2 = 6 * (8 * 584 + 5) ∧ A ≤ B ∧ (A % 3 = 2 % 3 ∨ A ≤ 2 * 2) := ⟨2, 30, 65, by decide, by decide, by decide⟩
private theorem ex_2_585 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 2 ^ 2 = 6 * (8 * 585 + 5) ∧ A ≤ B ∧ (A % 3 = 2 % 3 ∨ A ≤ 2 * 2) := ⟨8, 92, 21, by decide, by decide, by decide⟩
private theorem ex_2_586 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 2 ^ 2 = 6 * (8 * 586 + 5) ∧ A ≤ B ∧ (A % 3 = 2 % 3 ∨ A ≤ 2 * 2) := ⟨2, 38, 63, by decide, by decide, by decide⟩
private theorem ex_2_587 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 2 ^ 2 = 6 * (8 * 587 + 5) ∧ A ≤ B ∧ (A % 3 = 2 % 3 ∨ A ≤ 2 * 2) := ⟨8, 20, 67, by decide, by decide, by decide⟩
private theorem ex_2_588 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 2 ^ 2 = 6 * (8 * 588 + 5) ∧ A ≤ B ∧ (A % 3 = 2 % 3 ∨ A ≤ 2 * 2) := ⟨2, 54, 57, by decide, by decide, by decide⟩
private theorem ex_2_589 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 2 ^ 2 = 6 * (8 * 589 + 5) ∧ A ≤ B ∧ (A % 3 = 2 % 3 ∨ A ≤ 2 * 2) := ⟨4, 68, 49, by decide, by decide, by decide⟩
private theorem ex_2_590 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 2 ^ 2 = 6 * (8 * 590 + 5) ∧ A ≤ B ∧ (A % 3 = 2 % 3 ∨ A ≤ 2 * 2) := ⟨2, 78, 41, by decide, by decide, by decide⟩
private theorem ex_2_591 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 2 ^ 2 = 6 * (8 * 591 + 5) ∧ A ≤ B ∧ (A % 3 = 2 % 3 ∨ A ≤ 2 * 2) := ⟨2, 22, 67, by decide, by decide, by decide⟩
private theorem ex_2_592 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 2 ^ 2 = 6 * (8 * 592 + 5) ∧ A ≤ B ∧ (A % 3 = 2 % 3 ∨ A ≤ 2 * 2) := ⟨4, 32, 65, by decide, by decide, by decide⟩
private theorem ex_2_593 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 2 ^ 2 = 6 * (8 * 593 + 5) ∧ A ≤ B ∧ (A % 3 = 2 % 3 ∨ A ≤ 2 * 2) := ⟨8, 32, 65, by decide, by decide, by decide⟩
private theorem ex_2_594 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 2 ^ 2 = 6 * (8 * 594 + 5) ∧ A ≤ B ∧ (A % 3 = 2 % 3 ∨ A ≤ 2 * 2) := ⟨4, 84, 35, by decide, by decide, by decide⟩
private theorem ex_2_595 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 2 ^ 2 = 6 * (8 * 595 + 5) ∧ A ≤ B ∧ (A % 3 = 2 % 3 ∨ A ≤ 2 * 2) := ⟨2, 2, 69, by decide, by decide, by decide⟩
private theorem ex_2_596 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 2 ^ 2 = 6 * (8 * 596 + 5) ∧ A ≤ B ∧ (A % 3 = 2 % 3 ∨ A ≤ 2 * 2) := ⟨4, 4, 69, by decide, by decide, by decide⟩
private theorem ex_2_597 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 2 ^ 2 = 6 * (8 * 597 + 5) ∧ A ≤ B ∧ (A % 3 = 2 % 3 ∨ A ≤ 2 * 2) := ⟨2, 6, 69, by decide, by decide, by decide⟩
private theorem ex_2_598 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 2 ^ 2 = 6 * (8 * 598 + 5) ∧ A ≤ B ∧ (A % 3 = 2 % 3 ∨ A ≤ 2 * 2) := ⟨2, 86, 33, by decide, by decide, by decide⟩
private theorem ex_2_599 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 2 ^ 2 = 6 * (8 * 599 + 5) ∧ A ≤ B ∧ (A % 3 = 2 % 3 ∨ A ≤ 2 * 2) := ⟨4, 8, 69, by decide, by decide, by decide⟩
private theorem ex_2_600 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 2 ^ 2 = 6 * (8 * 600 + 5) ∧ A ≤ B ∧ (A % 3 = 2 % 3 ∨ A ≤ 2 * 2) := ⟨2, 34, 65, by decide, by decide, by decide⟩
private theorem ex_2_601 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 2 ^ 2 = 6 * (8 * 601 + 5) ∧ A ≤ B ∧ (A % 3 = 2 % 3 ∨ A ≤ 2 * 2) := ⟨2, 10, 69, by decide, by decide, by decide⟩
private theorem ex_2_602 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 2 ^ 2 = 6 * (8 * 602 + 5) ∧ A ≤ B ∧ (A % 3 = 2 % 3 ∨ A ≤ 2 * 2) := ⟨4, 56, 57, by decide, by decide, by decide⟩
private theorem ex_2_603 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 2 ^ 2 = 6 * (8 * 603 + 5) ∧ A ≤ B ∧ (A % 3 = 2 % 3 ∨ A ≤ 2 * 2) := ⟨2, 26, 67, by decide, by decide, by decide⟩
private theorem ex_2_604 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 2 ^ 2 = 6 * (8 * 604 + 5) ∧ A ≤ B ∧ (A % 3 = 2 % 3 ∨ A ≤ 2 * 2) := ⟨4, 12, 69, by decide, by decide, by decide⟩
private theorem ex_2_605 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 2 ^ 2 = 6 * (8 * 605 + 5) ∧ A ≤ B ∧ (A % 3 = 2 % 3 ∨ A ≤ 2 * 2) := ⟨8, 12, 69, by decide, by decide, by decide⟩
private theorem ex_2_606 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 2 ^ 2 = 6 * (8 * 606 + 5) ∧ A ≤ B ∧ (A % 3 = 2 % 3 ∨ A ≤ 2 * 2) := ⟨2, 42, 63, by decide, by decide, by decide⟩
private theorem ex_2_607 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 2 ^ 2 = 6 * (8 * 607 + 5) ∧ A ≤ B ∧ (A % 3 = 2 % 3 ∨ A ≤ 2 * 2) := ⟨2, 14, 69, by decide, by decide, by decide⟩
private theorem ex_2_608 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 2 ^ 2 = 6 * (8 * 608 + 5) ∧ A ≤ B ∧ (A % 3 = 2 % 3 ∨ A ≤ 2 * 2) := ⟨8, 64, 53, by decide, by decide, by decide⟩
private theorem ex_2_609 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 2 ^ 2 = 6 * (8 * 609 + 5) ∧ A ≤ B ∧ (A % 3 = 2 % 3 ∨ A ≤ 2 * 2) := ⟨4, 36, 65, by decide, by decide, by decide⟩
private theorem ex_2_610 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 2 ^ 2 = 6 * (8 * 610 + 5) ∧ A ≤ B ∧ (A % 3 = 2 % 3 ∨ A ≤ 2 * 2) := ⟨2, 82, 39, by decide, by decide, by decide⟩
private theorem ex_2_611 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 2 ^ 2 = 6 * (8 * 611 + 5) ∧ A ≤ B ∧ (A % 3 = 2 % 3 ∨ A ≤ 2 * 2) := ⟨2, 78, 43, by decide, by decide, by decide⟩
private theorem ex_2_612 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 2 ^ 2 = 6 * (8 * 612 + 5) ∧ A ≤ B ∧ (A % 3 = 2 % 3 ∨ A ≤ 2 * 2) := ⟨4, 84, 37, by decide, by decide, by decide⟩
private theorem ex_2_613 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 2 ^ 2 = 6 * (8 * 613 + 5) ∧ A ≤ B ∧ (A % 3 = 2 % 3 ∨ A ≤ 2 * 2) := ⟨8, 84, 37, by decide, by decide, by decide⟩
private theorem ex_2_614 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 2 ^ 2 = 6 * (8 * 614 + 5) ∧ A ≤ B ∧ (A % 3 = 2 % 3 ∨ A ≤ 2 * 2) := ⟨4, 68, 51, by decide, by decide, by decide⟩
private theorem ex_2_615 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 2 ^ 2 = 6 * (8 * 615 + 5) ∧ A ≤ B ∧ (A % 3 = 2 % 3 ∨ A ≤ 2 * 2) := ⟨2, 18, 69, by decide, by decide, by decide⟩
private theorem ex_2_616 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 2 ^ 2 = 6 * (8 * 616 + 5) ∧ A ≤ B ∧ (A % 3 = 2 % 3 ∨ A ≤ 2 * 2) := ⟨2, 58, 57, by decide, by decide, by decide⟩
private theorem ex_2_617 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 2 ^ 2 = 6 * (8 * 617 + 5) ∧ A ≤ B ∧ (A % 3 = 2 % 3 ∨ A ≤ 2 * 2) := ⟨2, 30, 67, by decide, by decide, by decide⟩
private theorem ex_2_618 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 2 ^ 2 = 6 * (8 * 618 + 5) ∧ A ≤ B ∧ (A % 3 = 2 % 3 ∨ A ≤ 2 * 2) := ⟨2, 38, 65, by decide, by decide, by decide⟩
private theorem ex_2_619 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 2 ^ 2 = 6 * (8 * 619 + 5) ∧ A ≤ B ∧ (A % 3 = 2 % 3 ∨ A ≤ 2 * 2) := ⟨14, 18, 69, by decide, by decide, by decide⟩
private theorem ex_2_620 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 2 ^ 2 = 6 * (8 * 620 + 5) ∧ A ≤ B ∧ (A % 3 = 2 % 3 ∨ A ≤ 2 * 2) := ⟨4, 20, 69, by decide, by decide, by decide⟩
private theorem ex_2_621 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 2 ^ 2 = 6 * (8 * 621 + 5) ∧ A ≤ B ∧ (A % 3 = 2 % 3 ∨ A ≤ 2 * 2) := ⟨2, 50, 61, by decide, by decide, by decide⟩
private theorem ex_2_622 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 2 ^ 2 = 6 * (8 * 622 + 5) ∧ A ≤ B ∧ (A % 3 = 2 % 3 ∨ A ≤ 2 * 2) := ⟨8, 96, 19, by decide, by decide, by decide⟩
private theorem ex_2_623 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 2 ^ 2 = 6 * (8 * 623 + 5) ∧ A ≤ B ∧ (A % 3 = 2 % 3 ∨ A ≤ 2 * 2) := ⟨2, 66, 53, by decide, by decide, by decide⟩
private theorem ex_2_624 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 2 ^ 2 = 6 * (8 * 624 + 5) ∧ A ≤ B ∧ (A % 3 = 2 % 3 ∨ A ≤ 2 * 2) := ⟨4, 72, 49, by decide, by decide, by decide⟩
private theorem ex_2_625 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 2 ^ 2 = 6 * (8 * 625 + 5) ∧ A ≤ B ∧ (A % 3 = 2 % 3 ∨ A ≤ 2 * 2) := ⟨2, 22, 69, by decide, by decide, by decide⟩
private theorem ex_2_626 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 2 ^ 2 = 6 * (8 * 626 + 5) ∧ A ≤ B ∧ (A % 3 = 2 % 3 ∨ A ≤ 2 * 2) := ⟨2, 90, 31, by decide, by decide, by decide⟩
private theorem ex_2_627 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 2 ^ 2 = 6 * (8 * 627 + 5) ∧ A ≤ B ∧ (A % 3 = 2 % 3 ∨ A ≤ 2 * 2) := ⟨8, 100, 3, by decide, by decide, by decide⟩
private theorem ex_2_628 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 2 ^ 2 = 6 * (8 * 628 + 5) ∧ A ≤ B ∧ (A % 3 = 2 % 3 ∨ A ≤ 2 * 2) := ⟨2, 46, 63, by decide, by decide, by decide⟩
private theorem ex_2_629 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 2 ^ 2 = 6 * (8 * 629 + 5) ∧ A ≤ B ∧ (A % 3 = 2 % 3 ∨ A ≤ 2 * 2) := ⟨8, 40, 65, by decide, by decide, by decide⟩
private theorem ex_2_630 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 2 ^ 2 = 6 * (8 * 630 + 5) ∧ A ≤ B ∧ (A % 3 = 2 % 3 ∨ A ≤ 2 * 2) := ⟨2, 2, 71, by decide, by decide, by decide⟩
private theorem ex_2_631 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 2 ^ 2 = 6 * (8 * 631 + 5) ∧ A ≤ B ∧ (A % 3 = 2 % 3 ∨ A ≤ 2 * 2) := ⟨2, 70, 51, by decide, by decide, by decide⟩
private theorem ex_2_632 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 2 ^ 2 = 6 * (8 * 632 + 5) ∧ A ≤ B ∧ (A % 3 = 2 % 3 ∨ A ≤ 2 * 2) := ⟨2, 6, 71, by decide, by decide, by decide⟩
private theorem ex_2_633 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 2 ^ 2 = 6 * (8 * 633 + 5) ∧ A ≤ B ∧ (A % 3 = 2 % 3 ∨ A ≤ 2 * 2) := ⟨2, 34, 67, by decide, by decide, by decide⟩
private theorem ex_2_634 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 2 ^ 2 = 6 * (8 * 634 + 5) ∧ A ≤ B ∧ (A % 3 = 2 % 3 ∨ A ≤ 2 * 2) := ⟨4, 8, 71, by decide, by decide, by decide⟩
private theorem ex_2_635 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 2 ^ 2 = 6 * (8 * 635 + 5) ∧ A ≤ B ∧ (A % 3 = 2 % 3 ∨ A ≤ 2 * 2) := ⟨4, 100, 9, by decide, by decide, by decide⟩
private theorem ex_2_636 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 2 ^ 2 = 6 * (8 * 636 + 5) ∧ A ≤ B ∧ (A % 3 = 2 % 3 ∨ A ≤ 2 * 2) := ⟨2, 10, 71, by decide, by decide, by decide⟩
private theorem ex_2_637 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 2 ^ 2 = 6 * (8 * 637 + 5) ∧ A ≤ B ∧ (A % 3 = 2 % 3 ∨ A ≤ 2 * 2) := ⟨2, 26, 69, by decide, by decide, by decide⟩
private theorem ex_2_638 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 2 ^ 2 = 6 * (8 * 638 + 5) ∧ A ≤ B ∧ (A % 3 = 2 % 3 ∨ A ≤ 2 * 2) := ⟨2, 42, 65, by decide, by decide, by decide⟩
private theorem ex_2_639 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 2 ^ 2 = 6 * (8 * 639 + 5) ∧ A ≤ B ∧ (A % 3 = 2 % 3 ∨ A ≤ 2 * 2) := ⟨4, 12, 71, by decide, by decide, by decide⟩
private theorem ex_2_640 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 2 ^ 2 = 6 * (8 * 640 + 5) ∧ A ≤ B ∧ (A % 3 = 2 % 3 ∨ A ≤ 2 * 2) := ⟨4, 48, 63, by decide, by decide, by decide⟩
private theorem ex_2_641 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 2 ^ 2 = 6 * (8 * 641 + 5) ∧ A ≤ B ∧ (A % 3 = 2 % 3 ∨ A ≤ 2 * 2) := ⟨8, 48, 63, by decide, by decide, by decide⟩
private theorem ex_2_642 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 2 ^ 2 = 6 * (8 * 642 + 5) ∧ A ≤ B ∧ (A % 3 = 2 % 3 ∨ A ≤ 2 * 2) := ⟨2, 14, 71, by decide, by decide, by decide⟩
private theorem ex_2_643 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 2 ^ 2 = 6 * (8 * 643 + 5) ∧ A ≤ B ∧ (A % 3 = 2 % 3 ∨ A ≤ 2 * 2) := ⟨2, 94, 27, by decide, by decide, by decide⟩
private theorem ex_2_644 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 2 ^ 2 = 6 * (8 * 644 + 5) ∧ A ≤ B ∧ (A % 3 = 2 % 3 ∨ A ≤ 2 * 2) := ⟨4, 28, 69, by decide, by decide, by decide⟩
private theorem ex_2_645 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 2 ^ 2 = 6 * (8 * 645 + 5) ∧ A ≤ B ∧ (A % 3 = 2 % 3 ∨ A ≤ 2 * 2) := ⟨2, 58, 59, by decide, by decide, by decide⟩
private theorem ex_2_646 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 2 ^ 2 = 6 * (8 * 646 + 5) ∧ A ≤ B ∧ (A % 3 = 2 % 3 ∨ A ≤ 2 * 2) := ⟨2, 62, 57, by decide, by decide, by decide⟩
private theorem ex_2_647 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 2 ^ 2 = 6 * (8 * 647 + 5) ∧ A ≤ B ∧ (A % 3 = 2 % 3 ∨ A ≤ 2 * 2) := ⟨2, 54, 61, by decide, by decide, by decide⟩
private theorem ex_2_648 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 2 ^ 2 = 6 * (8 * 648 + 5) ∧ A ≤ B ∧ (A % 3 = 2 % 3 ∨ A ≤ 2 * 2) := ⟨20, 48, 63, by decide, by decide, by decide⟩
private theorem ex_2_649 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 2 ^ 2 = 6 * (8 * 649 + 5) ∧ A ≤ B ∧ (A % 3 = 2 % 3 ∨ A ≤ 2 * 2) := ⟨4, 44, 65, by decide, by decide, by decide⟩
private theorem ex_2_650 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 2 ^ 2 = 6 * (8 * 650 + 5) ∧ A ≤ B ∧ (A % 3 = 2 % 3 ∨ A ≤ 2 * 2) := ⟨2, 18, 71, by decide, by decide, by decide⟩
private theorem ex_2_651 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 2 ^ 2 = 6 * (8 * 651 + 5) ∧ A ≤ B ∧ (A % 3 = 2 % 3 ∨ A ≤ 2 * 2) := ⟨2, 30, 69, by decide, by decide, by decide⟩
private theorem ex_2_652 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 2 ^ 2 = 6 * (8 * 652 + 5) ∧ A ≤ B ∧ (A % 3 = 2 % 3 ∨ A ≤ 2 * 2) := ⟨2, 50, 63, by decide, by decide, by decide⟩
private theorem ex_2_653 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 2 ^ 2 = 6 * (8 * 653 + 5) ∧ A ≤ B ∧ (A % 3 = 2 % 3 ∨ A ≤ 2 * 2) := ⟨2, 102, 5, by decide, by decide, by decide⟩
private theorem ex_2_654 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 2 ^ 2 = 6 * (8 * 654 + 5) ∧ A ≤ B ∧ (A % 3 = 2 % 3 ∨ A ≤ 2 * 2) := ⟨4, 96, 25, by decide, by decide, by decide⟩
private theorem ex_2_655 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 2 ^ 2 = 6 * (8 * 655 + 5) ∧ A ≤ B ∧ (A % 3 = 2 % 3 ∨ A ≤ 2 * 2) := ⟨2, 98, 21, by decide, by decide, by decide⟩
private theorem ex_2_656 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 2 ^ 2 = 6 * (8 * 656 + 5) ∧ A ≤ B ∧ (A % 3 = 2 % 3 ∨ A ≤ 2 * 2) := ⟨2, 78, 47, by decide, by decide, by decide⟩
private theorem ex_2_657 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 2 ^ 2 = 6 * (8 * 657 + 5) ∧ A ≤ B ∧ (A % 3 = 2 % 3 ∨ A ≤ 2 * 2) := ⟨2, 70, 53, by decide, by decide, by decide⟩
private theorem ex_2_658 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 2 ^ 2 = 6 * (8 * 658 + 5) ∧ A ≤ B ∧ (A % 3 = 2 % 3 ∨ A ≤ 2 * 2) := ⟨32, 76, 47, by decide, by decide, by decide⟩
private theorem ex_2_659 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 2 ^ 2 = 6 * (8 * 659 + 5) ∧ A ≤ B ∧ (A % 3 = 2 % 3 ∨ A ≤ 2 * 2) := ⟨2, 90, 35, by decide, by decide, by decide⟩
private theorem ex_2_660 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 2 ^ 2 = 6 * (8 * 660 + 5) ∧ A ≤ B ∧ (A % 3 = 2 % 3 ∨ A ≤ 2 * 2) := ⟨2, 22, 71, by decide, by decide, by decide⟩
private theorem ex_2_661 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 2 ^ 2 = 6 * (8 * 661 + 5) ∧ A ≤ B ∧ (A % 3 = 2 % 3 ∨ A ≤ 2 * 2) := ⟨4, 40, 67, by decide, by decide, by decide⟩
private theorem ex_2_662 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 2 ^ 2 = 6 * (8 * 662 + 5) ∧ A ≤ B ∧ (A % 3 = 2 % 3 ∨ A ≤ 2 * 2) := ⟨4, 64, 57, by decide, by decide, by decide⟩
private theorem ex_2_663 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 2 ^ 2 = 6 * (8 * 663 + 5) ∧ A ≤ B ∧ (A % 3 = 2 % 3 ∨ A ≤ 2 * 2) := ⟨8, 64, 57, by decide, by decide, by decide⟩
private theorem ex_2_664 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 2 ^ 2 = 6 * (8 * 664 + 5) ∧ A ≤ B ∧ (A % 3 = 2 % 3 ∨ A ≤ 2 * 2) := ⟨14, 22, 71, by decide, by decide, by decide⟩
private theorem ex_2_665 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 2 ^ 2 = 6 * (8 * 665 + 5) ∧ A ≤ B ∧ (A % 3 = 2 % 3 ∨ A ≤ 2 * 2) := ⟨2, 102, 11, by decide, by decide, by decide⟩
private theorem ex_2_666 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 2 ^ 2 = 6 * (8 * 666 + 5) ∧ A ≤ B ∧ (A % 3 = 2 % 3 ∨ A ≤ 2 * 2) := ⟨2, 2, 73, by decide, by decide, by decide⟩
private theorem ex_2_667 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 2 ^ 2 = 6 * (8 * 667 + 5) ∧ A ≤ B ∧ (A % 3 = 2 % 3 ∨ A ≤ 2 * 2) := ⟨2, 34, 69, by decide, by decide, by decide⟩
private theorem ex_2_668 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 2 ^ 2 = 6 * (8 * 668 + 5) ∧ A ≤ B ∧ (A % 3 = 2 % 3 ∨ A ≤ 2 * 2) := ⟨2, 6, 73, by decide, by decide, by decide⟩
private theorem ex_2_669 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 2 ^ 2 = 6 * (8 * 669 + 5) ∧ A ≤ B ∧ (A % 3 = 2 % 3 ∨ A ≤ 2 * 2) := ⟨14, 102, 11, by decide, by decide, by decide⟩
private theorem ex_2_670 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 2 ^ 2 = 6 * (8 * 670 + 5) ∧ A ≤ B ∧ (A % 3 = 2 % 3 ∨ A ≤ 2 * 2) := ⟨4, 8, 73, by decide, by decide, by decide⟩
private theorem ex_2_671 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 2 ^ 2 = 6 * (8 * 671 + 5) ∧ A ≤ B ∧ (A % 3 = 2 % 3 ∨ A ≤ 2 * 2) := ⟨2, 42, 67, by decide, by decide, by decide⟩
private theorem ex_2_672 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 2 ^ 2 = 6 * (8 * 672 + 5) ∧ A ≤ B ∧ (A % 3 = 2 % 3 ∨ A ≤ 2 * 2) := ⟨2, 10, 73, by decide, by decide, by decide⟩
private theorem ex_2_673 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 2 ^ 2 = 6 * (8 * 673 + 5) ∧ A ≤ B ∧ (A % 3 = 2 % 3 ∨ A ≤ 2 * 2) := ⟨2, 82, 45, by decide, by decide, by decide⟩
private theorem ex_2_674 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 2 ^ 2 = 6 * (8 * 674 + 5) ∧ A ≤ B ∧ (A % 3 = 2 % 3 ∨ A ≤ 2 * 2) := ⟨4, 88, 39, by decide, by decide, by decide⟩
private theorem ex_2_675 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 2 ^ 2 = 6 * (8 * 675 + 5) ∧ A ≤ B ∧ (A % 3 = 2 % 3 ∨ A ≤ 2 * 2) := ⟨2, 58, 61, by decide, by decide, by decide⟩
private theorem ex_2_676 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 2 ^ 2 = 6 * (8 * 676 + 5) ∧ A ≤ B ∧ (A % 3 = 2 % 3 ∨ A ≤ 2 * 2) := ⟨4, 36, 69, by decide, by decide, by decide⟩
private theorem ex_2_677 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 2 ^ 2 = 6 * (8 * 677 + 5) ∧ A ≤ B ∧ (A % 3 = 2 % 3 ∨ A ≤ 2 * 2) := ⟨2, 90, 37, by decide, by decide, by decide⟩
private theorem ex_2_678 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 2 ^ 2 = 6 * (8 * 678 + 5) ∧ A ≤ B ∧ (A % 3 = 2 % 3 ∨ A ≤ 2 * 2) := ⟨2, 14, 73, by decide, by decide, by decide⟩
private theorem ex_2_679 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 2 ^ 2 = 6 * (8 * 679 + 5) ∧ A ≤ B ∧ (A % 3 = 2 % 3 ∨ A ≤ 2 * 2) := ⟨4, 28, 71, by decide, by decide, by decide⟩
private theorem ex_2_680 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 2 ^ 2 = 6 * (8 * 680 + 5) ∧ A ≤ B ∧ (A % 3 = 2 % 3 ∨ A ≤ 2 * 2) := ⟨2, 78, 49, by decide, by decide, by decide⟩
private theorem ex_2_681 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 2 ^ 2 = 6 * (8 * 681 + 5) ∧ A ≤ B ∧ (A % 3 = 2 % 3 ∨ A ≤ 2 * 2) := ⟨4, 96, 29, by decide, by decide, by decide⟩
private theorem ex_2_682 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 2 ^ 2 = 6 * (8 * 682 + 5) ∧ A ≤ B ∧ (A % 3 = 2 % 3 ∨ A ≤ 2 * 2) := ⟨4, 16, 73, by decide, by decide, by decide⟩
private theorem ex_2_683 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 2 ^ 2 = 6 * (8 * 683 + 5) ∧ A ≤ B ∧ (A % 3 = 2 % 3 ∨ A ≤ 2 * 2) := ⟨8, 16, 73, by decide, by decide, by decide⟩
private theorem ex_2_684 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 2 ^ 2 = 6 * (8 * 684 + 5) ∧ A ≤ B ∧ (A % 3 = 2 % 3 ∨ A ≤ 2 * 2) := ⟨2, 50, 65, by decide, by decide, by decide⟩
private theorem ex_2_685 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 2 ^ 2 = 6 * (8 * 685 + 5) ∧ A ≤ B ∧ (A % 3 = 2 % 3 ∨ A ≤ 2 * 2) := ⟨2, 38, 69, by decide, by decide, by decide⟩
private theorem ex_2_686 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 2 ^ 2 = 6 * (8 * 686 + 5) ∧ A ≤ B ∧ (A % 3 = 2 % 3 ∨ A ≤ 2 * 2) := ⟨2, 18, 73, by decide, by decide, by decide⟩
private theorem ex_2_687 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 2 ^ 2 = 6 * (8 * 687 + 5) ∧ A ≤ B ∧ (A % 3 = 2 % 3 ∨ A ≤ 2 * 2) := ⟨8, 76, 51, by decide, by decide, by decide⟩
private theorem ex_2_688 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 2 ^ 2 = 6 * (8 * 688 + 5) ∧ A ≤ B ∧ (A % 3 = 2 % 3 ∨ A ≤ 2 * 2) := ⟨2, 94, 33, by decide, by decide, by decide⟩
private theorem ex_2_689 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 2 ^ 2 = 6 * (8 * 689 + 5) ∧ A ≤ B ∧ (A % 3 = 2 % 3 ∨ A ≤ 2 * 2) := ⟨14, 38, 69, by decide, by decide, by decide⟩
private theorem ex_2_690 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 2 ^ 2 = 6 * (8 * 690 + 5) ∧ A ≤ B ∧ (A % 3 = 2 % 3 ∨ A ≤ 2 * 2) := ⟨4, 60, 61, by decide, by decide, by decide⟩
private theorem ex_2_691 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 2 ^ 2 = 6 * (8 * 691 + 5) ∧ A ≤ B ∧ (A % 3 = 2 % 3 ∨ A ≤ 2 * 2) := ⟨2, 98, 27, by decide, by decide, by decide⟩
private theorem ex_2_692 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 2 ^ 2 = 6 * (8 * 692 + 5) ∧ A ≤ B ∧ (A % 3 = 2 % 3 ∨ A ≤ 2 * 2) := ⟨4, 56, 63, by decide, by decide, by decide⟩
private theorem ex_2_693 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 2 ^ 2 = 6 * (8 * 693 + 5) ∧ A ≤ B ∧ (A % 3 = 2 % 3 ∨ A ≤ 2 * 2) := ⟨2, 46, 67, by decide, by decide, by decide⟩
private theorem ex_2_694 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 2 ^ 2 = 6 * (8 * 694 + 5) ∧ A ≤ B ∧ (A % 3 = 2 % 3 ∨ A ≤ 2 * 2) := ⟨4, 32, 71, by decide, by decide, by decide⟩
private theorem ex_2_695 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 2 ^ 2 = 6 * (8 * 695 + 5) ∧ A ≤ B ∧ (A % 3 = 2 % 3 ∨ A ≤ 2 * 2) := ⟨2, 102, 19, by decide, by decide, by decide⟩
private theorem ex_2_696 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 2 ^ 2 = 6 * (8 * 696 + 5) ∧ A ≤ B ∧ (A % 3 = 2 % 3 ∨ A ≤ 2 * 2) := ⟨2, 22, 73, by decide, by decide, by decide⟩
private theorem ex_2_697 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 2 ^ 2 = 6 * (8 * 697 + 5) ∧ A ≤ B ∧ (A % 3 = 2 % 3 ∨ A ≤ 2 * 2) := ⟨4, 52, 65, by decide, by decide, by decide⟩
private theorem ex_2_698 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 2 ^ 2 = 6 * (8 * 698 + 5) ∧ A ≤ B ∧ (A % 3 = 2 % 3 ∨ A ≤ 2 * 2) := ⟨8, 52, 65, by decide, by decide, by decide⟩
private theorem ex_2_699 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 2 ^ 2 = 6 * (8 * 699 + 5) ∧ A ≤ B ∧ (A % 3 = 2 % 3 ∨ A ≤ 2 * 2) := ⟨14, 102, 19, by decide, by decide, by decide⟩
private theorem ex_2_700 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 2 ^ 2 = 6 * (8 * 700 + 5) ∧ A ≤ B ∧ (A % 3 = 2 % 3 ∨ A ≤ 2 * 2) := ⟨4, 80, 49, by decide, by decide, by decide⟩
private theorem ex_2_701 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 2 ^ 2 = 6 * (8 * 701 + 5) ∧ A ≤ B ∧ (A % 3 = 2 % 3 ∨ A ≤ 2 * 2) := ⟨8, 80, 49, by decide, by decide, by decide⟩
private theorem ex_2_702 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 2 ^ 2 = 6 * (8 * 702 + 5) ∧ A ≤ B ∧ (A % 3 = 2 % 3 ∨ A ≤ 2 * 2) := ⟨2, 34, 71, by decide, by decide, by decide⟩
private theorem ex_2_703 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 2 ^ 2 = 6 * (8 * 703 + 5) ∧ A ≤ B ∧ (A % 3 = 2 % 3 ∨ A ≤ 2 * 2) := ⟨2, 2, 75, by decide, by decide, by decide⟩
private theorem ex_2_704 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 2 ^ 2 = 6 * (8 * 704 + 5) ∧ A ≤ B ∧ (A % 3 = 2 % 3 ∨ A ≤ 2 * 2) := ⟨4, 4, 75, by decide, by decide, by decide⟩
private theorem ex_2_705 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 2 ^ 2 = 6 * (8 * 705 + 5) ∧ A ≤ B ∧ (A % 3 = 2 % 3 ∨ A ≤ 2 * 2) := ⟨2, 6, 75, by decide, by decide, by decide⟩

private theorem blk_2_556_580 (b : ℕ) (hlo : 556 ≤ b) (hhi : b ≤ 580) : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 2 ^ 2 = 6 * (8 * b + 5) ∧ A ≤ B ∧ (A % 3 = 2 % 3 ∨ A ≤ 2 * 2) := by
  interval_cases b
  · exact ex_2_556
  · exact ex_2_557
  · exact ex_2_558
  · exact ex_2_559
  · exact ex_2_560
  · exact ex_2_561
  · exact ex_2_562
  · exact ex_2_563
  · exact ex_2_564
  · exact ex_2_565
  · exact ex_2_566
  · exact ex_2_567
  · exact ex_2_568
  · exact ex_2_569
  · exact ex_2_570
  · exact ex_2_571
  · exact ex_2_572
  · exact ex_2_573
  · exact ex_2_574
  · exact ex_2_575
  · exact ex_2_576
  · exact ex_2_577
  · exact ex_2_578
  · exact ex_2_579
  · exact ex_2_580
private theorem blk_2_581_605 (b : ℕ) (hlo : 581 ≤ b) (hhi : b ≤ 605) : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 2 ^ 2 = 6 * (8 * b + 5) ∧ A ≤ B ∧ (A % 3 = 2 % 3 ∨ A ≤ 2 * 2) := by
  interval_cases b
  · exact ex_2_581
  · exact ex_2_582
  · exact ex_2_583
  · exact ex_2_584
  · exact ex_2_585
  · exact ex_2_586
  · exact ex_2_587
  · exact ex_2_588
  · exact ex_2_589
  · exact ex_2_590
  · exact ex_2_591
  · exact ex_2_592
  · exact ex_2_593
  · exact ex_2_594
  · exact ex_2_595
  · exact ex_2_596
  · exact ex_2_597
  · exact ex_2_598
  · exact ex_2_599
  · exact ex_2_600
  · exact ex_2_601
  · exact ex_2_602
  · exact ex_2_603
  · exact ex_2_604
  · exact ex_2_605
private theorem blk_2_606_630 (b : ℕ) (hlo : 606 ≤ b) (hhi : b ≤ 630) : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 2 ^ 2 = 6 * (8 * b + 5) ∧ A ≤ B ∧ (A % 3 = 2 % 3 ∨ A ≤ 2 * 2) := by
  interval_cases b
  · exact ex_2_606
  · exact ex_2_607
  · exact ex_2_608
  · exact ex_2_609
  · exact ex_2_610
  · exact ex_2_611
  · exact ex_2_612
  · exact ex_2_613
  · exact ex_2_614
  · exact ex_2_615
  · exact ex_2_616
  · exact ex_2_617
  · exact ex_2_618
  · exact ex_2_619
  · exact ex_2_620
  · exact ex_2_621
  · exact ex_2_622
  · exact ex_2_623
  · exact ex_2_624
  · exact ex_2_625
  · exact ex_2_626
  · exact ex_2_627
  · exact ex_2_628
  · exact ex_2_629
  · exact ex_2_630
private theorem blk_2_631_655 (b : ℕ) (hlo : 631 ≤ b) (hhi : b ≤ 655) : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 2 ^ 2 = 6 * (8 * b + 5) ∧ A ≤ B ∧ (A % 3 = 2 % 3 ∨ A ≤ 2 * 2) := by
  interval_cases b
  · exact ex_2_631
  · exact ex_2_632
  · exact ex_2_633
  · exact ex_2_634
  · exact ex_2_635
  · exact ex_2_636
  · exact ex_2_637
  · exact ex_2_638
  · exact ex_2_639
  · exact ex_2_640
  · exact ex_2_641
  · exact ex_2_642
  · exact ex_2_643
  · exact ex_2_644
  · exact ex_2_645
  · exact ex_2_646
  · exact ex_2_647
  · exact ex_2_648
  · exact ex_2_649
  · exact ex_2_650
  · exact ex_2_651
  · exact ex_2_652
  · exact ex_2_653
  · exact ex_2_654
  · exact ex_2_655
private theorem blk_2_656_680 (b : ℕ) (hlo : 656 ≤ b) (hhi : b ≤ 680) : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 2 ^ 2 = 6 * (8 * b + 5) ∧ A ≤ B ∧ (A % 3 = 2 % 3 ∨ A ≤ 2 * 2) := by
  interval_cases b
  · exact ex_2_656
  · exact ex_2_657
  · exact ex_2_658
  · exact ex_2_659
  · exact ex_2_660
  · exact ex_2_661
  · exact ex_2_662
  · exact ex_2_663
  · exact ex_2_664
  · exact ex_2_665
  · exact ex_2_666
  · exact ex_2_667
  · exact ex_2_668
  · exact ex_2_669
  · exact ex_2_670
  · exact ex_2_671
  · exact ex_2_672
  · exact ex_2_673
  · exact ex_2_674
  · exact ex_2_675
  · exact ex_2_676
  · exact ex_2_677
  · exact ex_2_678
  · exact ex_2_679
  · exact ex_2_680
private theorem blk_2_681_705 (b : ℕ) (hlo : 681 ≤ b) (hhi : b ≤ 705) : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 2 ^ 2 = 6 * (8 * b + 5) ∧ A ≤ B ∧ (A % 3 = 2 % 3 ∨ A ≤ 2 * 2) := by
  interval_cases b
  · exact ex_2_681
  · exact ex_2_682
  · exact ex_2_683
  · exact ex_2_684
  · exact ex_2_685
  · exact ex_2_686
  · exact ex_2_687
  · exact ex_2_688
  · exact ex_2_689
  · exact ex_2_690
  · exact ex_2_691
  · exact ex_2_692
  · exact ex_2_693
  · exact ex_2_694
  · exact ex_2_695
  · exact ex_2_696
  · exact ex_2_697
  · exact ex_2_698
  · exact ex_2_699
  · exact ex_2_700
  · exact ex_2_701
  · exact ex_2_702
  · exact ex_2_703
  · exact ex_2_704
  · exact ex_2_705

private theorem rng_2 (b : ℕ) (hlo : 556 ≤ b) (hN : b ≤ 705) : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 2 ^ 2 = 6 * (8 * b + 5) ∧ A ≤ B ∧ (A % 3 = 2 % 3 ∨ A ≤ 2 * 2) := by
  rcases Nat.lt_or_ge b 581 with h581 | h581
  · exact blk_2_556_580 b hlo (Nat.lt_succ_iff.mp h581)
  rcases Nat.lt_or_ge b 606 with h606 | h606
  · exact blk_2_581_605 b h581 (Nat.lt_succ_iff.mp h606)
  rcases Nat.lt_or_ge b 631 with h631 | h631
  · exact blk_2_606_630 b h606 (Nat.lt_succ_iff.mp h631)
  rcases Nat.lt_or_ge b 656 with h656 | h656
  · exact blk_2_631_655 b h631 (Nat.lt_succ_iff.mp h656)
  rcases Nat.lt_or_ge b 681 with h681 | h681
  · exact blk_2_656_680 b h656 (Nat.lt_succ_iff.mp h681)
  exact blk_2_681_705 b h681 hN

def H1 : Prop :=
  ∀ b : ℕ, 555 < b → b ≤ 705 → ∀ a : ℕ, a < 3 →
    let n := if a = 1 then 4 * (8 * b + 5) else 8 * b + 5
    let s : ℕ := if a = 2 then 2 else 1
    ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * s ^ 2 = 6 * n ∧ A ≤ B ∧ (A % 3 = s % 3 ∨ A ≤ 2 * s)

def H2 : Prop :=
  ∀ b : ℕ, 705 < b → ∀ a : ℕ, a < 3 →
    let n := if a = 1 then 4 * (8 * b + 5) else 8 * b + 5
    let s : ℕ := if a = 2 then 2 else 1
    ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * s ^ 2 = 6 * n ∧ A ≤ B ∧ (A % 3 = s % 3 ∨ A ≤ 2 * s)

theorem H1_holds : H1 := by
  intro b hlo hN a ha
  have hl : 556 ≤ b := by omega
  interval_cases a
  · refine Eq.mpr ?_ (rng_0 b hl hN); dsimp only; norm_num; try ring_nf
  · refine Eq.mpr ?_ (rng_1 b hl hN); dsimp only; norm_num; try ring_nf
  · refine Eq.mpr ?_ (rng_2 b hl hN); dsimp only; norm_num; try ring_nf

theorem main : H1 → H2 → OMA.R_oeis_a273432_R1_H4_R1_H1_R1_H2_R1.H2 := by
  intro h1 h2 b hb a ha
  by_cases hle : b ≤ 705
  · exact h1 b hb hle a ha
  · exact h2 b (by omega) a ha

end OMA.R_oeis_a273432_R1_H4_R1_H1_R1_H2_R1_H2_R1

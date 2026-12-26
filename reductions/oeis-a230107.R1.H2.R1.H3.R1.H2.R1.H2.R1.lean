import OMAReductions.R_oeis_a230107_R1_H2_R1_H3_R1_H2_R1
import Mathlib

/-! Threshold split for H2 of oeis-a230107.R1.H2.R1.H3.R1.H2.R1 at n = 750 (cases in [601, 750]). -/

namespace OMA.R_oeis_a230107_R1_H2_R1_H3_R1_H2_R1_H2_R1

open OMA.S_oeis_a230107

private lemma step_trans {k1 k2 x y z : ℕ} (h1 : step^[k1] x = y) (h2 : step^[k2] y = z) :
    step^[k1 + k2] x = z := by
  rw [add_comm, Function.iterate_add_apply, h1, h2]

private theorem exists_601 (h3 : 300 < 601) (hr : 601 % 9 = 6) (hs : ∀ y : ℕ, step y ≠ 601) :
    ∃ m : ℕ, 0 < m ∧ m < 601 ∧ 3 ∣ m ∧ ¬ 9 ∣ m ∧ ∃ i j : ℕ, step^[i] 601 = step^[j] m :=
  absurd hr (by decide)
private theorem exists_602 (h3 : 300 < 602) (hr : 602 % 9 = 6) (hs : ∀ y : ℕ, step y ≠ 602) :
    ∃ m : ℕ, 0 < m ∧ m < 602 ∧ 3 ∣ m ∧ ¬ 9 ∣ m ∧ ∃ i j : ℕ, step^[i] 602 = step^[j] m :=
  absurd hr (by decide)
private theorem exists_603 (h3 : 300 < 603) (hr : 603 % 9 = 6) (hs : ∀ y : ℕ, step y ≠ 603) :
    ∃ m : ℕ, 0 < m ∧ m < 603 ∧ 3 ∣ m ∧ ¬ 9 ∣ m ∧ ∃ i j : ℕ, step^[i] 603 = step^[j] m :=
  absurd hr (by decide)
private theorem exists_604 (h3 : 300 < 604) (hr : 604 % 9 = 6) (hs : ∀ y : ℕ, step y ≠ 604) :
    ∃ m : ℕ, 0 < m ∧ m < 604 ∧ 3 ∣ m ∧ ¬ 9 ∣ m ∧ ∃ i j : ℕ, step^[i] 604 = step^[j] m :=
  absurd hr (by decide)
private theorem exists_605 (h3 : 300 < 605) (hr : 605 % 9 = 6) (hs : ∀ y : ℕ, step y ≠ 605) :
    ∃ m : ℕ, 0 < m ∧ m < 605 ∧ 3 ∣ m ∧ ¬ 9 ∣ m ∧ ∃ i j : ℕ, step^[i] 605 = step^[j] m :=
  absurd hr (by decide)
private theorem exists_606 (h3 : 300 < 606) (hr : 606 % 9 = 6) (hs : ∀ y : ℕ, step y ≠ 606) :
    ∃ m : ℕ, 0 < m ∧ m < 606 ∧ 3 ∣ m ∧ ¬ 9 ∣ m ∧ ∃ i j : ℕ, step^[i] 606 = step^[j] m :=
  absurd hr (by decide)
private theorem exists_607 (h3 : 300 < 607) (hr : 607 % 9 = 6) (hs : ∀ y : ℕ, step y ≠ 607) :
    ∃ m : ℕ, 0 < m ∧ m < 607 ∧ 3 ∣ m ∧ ¬ 9 ∣ m ∧ ∃ i j : ℕ, step^[i] 607 = step^[j] m :=
  absurd hr (by decide)
private theorem exists_608 (h3 : 300 < 608) (hr : 608 % 9 = 6) (hs : ∀ y : ℕ, step y ≠ 608) :
    ∃ m : ℕ, 0 < m ∧ m < 608 ∧ 3 ∣ m ∧ ¬ 9 ∣ m ∧ ∃ i j : ℕ, step^[i] 608 = step^[j] m :=
  absurd hr (by decide)
private theorem exists_609 (h3 : 300 < 609) (hr : 609 % 9 = 6) (hs : ∀ y : ℕ, step y ≠ 609) :
    ∃ m : ℕ, 0 < m ∧ m < 609 ∧ 3 ∣ m ∧ ¬ 9 ∣ m ∧ ∃ i j : ℕ, step^[i] 609 = step^[j] m :=
  absurd (show step 588 = 609 by decide) (hs 588)
private theorem exists_610 (h3 : 300 < 610) (hr : 610 % 9 = 6) (hs : ∀ y : ℕ, step y ≠ 610) :
    ∃ m : ℕ, 0 < m ∧ m < 610 ∧ 3 ∣ m ∧ ¬ 9 ∣ m ∧ ∃ i j : ℕ, step^[i] 610 = step^[j] m :=
  absurd hr (by decide)
private theorem exists_611 (h3 : 300 < 611) (hr : 611 % 9 = 6) (hs : ∀ y : ℕ, step y ≠ 611) :
    ∃ m : ℕ, 0 < m ∧ m < 611 ∧ 3 ∣ m ∧ ¬ 9 ∣ m ∧ ∃ i j : ℕ, step^[i] 611 = step^[j] m :=
  absurd hr (by decide)
private theorem exists_612 (h3 : 300 < 612) (hr : 612 % 9 = 6) (hs : ∀ y : ℕ, step y ≠ 612) :
    ∃ m : ℕ, 0 < m ∧ m < 612 ∧ 3 ∣ m ∧ ¬ 9 ∣ m ∧ ∃ i j : ℕ, step^[i] 612 = step^[j] m :=
  absurd hr (by decide)
private theorem exists_613 (h3 : 300 < 613) (hr : 613 % 9 = 6) (hs : ∀ y : ℕ, step y ≠ 613) :
    ∃ m : ℕ, 0 < m ∧ m < 613 ∧ 3 ∣ m ∧ ¬ 9 ∣ m ∧ ∃ i j : ℕ, step^[i] 613 = step^[j] m :=
  absurd hr (by decide)
private theorem exists_614 (h3 : 300 < 614) (hr : 614 % 9 = 6) (hs : ∀ y : ℕ, step y ≠ 614) :
    ∃ m : ℕ, 0 < m ∧ m < 614 ∧ 3 ∣ m ∧ ¬ 9 ∣ m ∧ ∃ i j : ℕ, step^[i] 614 = step^[j] m :=
  absurd hr (by decide)
private theorem exists_615 (h3 : 300 < 615) (hr : 615 % 9 = 6) (hs : ∀ y : ℕ, step y ≠ 615) :
    ∃ m : ℕ, 0 < m ∧ m < 615 ∧ 3 ∣ m ∧ ¬ 9 ∣ m ∧ ∃ i j : ℕ, step^[i] 615 = step^[j] m :=
  absurd hr (by decide)
private theorem exists_616 (h3 : 300 < 616) (hr : 616 % 9 = 6) (hs : ∀ y : ℕ, step y ≠ 616) :
    ∃ m : ℕ, 0 < m ∧ m < 616 ∧ 3 ∣ m ∧ ¬ 9 ∣ m ∧ ∃ i j : ℕ, step^[i] 616 = step^[j] m :=
  absurd hr (by decide)
private theorem exists_617 (h3 : 300 < 617) (hr : 617 % 9 = 6) (hs : ∀ y : ℕ, step y ≠ 617) :
    ∃ m : ℕ, 0 < m ∧ m < 617 ∧ 3 ∣ m ∧ ¬ 9 ∣ m ∧ ∃ i j : ℕ, step^[i] 617 = step^[j] m :=
  absurd hr (by decide)
private theorem exists_618 (h3 : 300 < 618) (hr : 618 % 9 = 6) (hs : ∀ y : ℕ, step y ≠ 618) :
    ∃ m : ℕ, 0 < m ∧ m < 618 ∧ 3 ∣ m ∧ ¬ 9 ∣ m ∧ ∃ i j : ℕ, step^[i] 618 = step^[j] m :=
  absurd (show step 597 = 618 by decide) (hs 597)
private theorem exists_619 (h3 : 300 < 619) (hr : 619 % 9 = 6) (hs : ∀ y : ℕ, step y ≠ 619) :
    ∃ m : ℕ, 0 < m ∧ m < 619 ∧ 3 ∣ m ∧ ¬ 9 ∣ m ∧ ∃ i j : ℕ, step^[i] 619 = step^[j] m :=
  absurd hr (by decide)
private theorem exists_620 (h3 : 300 < 620) (hr : 620 % 9 = 6) (hs : ∀ y : ℕ, step y ≠ 620) :
    ∃ m : ℕ, 0 < m ∧ m < 620 ∧ 3 ∣ m ∧ ¬ 9 ∣ m ∧ ∃ i j : ℕ, step^[i] 620 = step^[j] m :=
  absurd hr (by decide)
private theorem exists_621 (h3 : 300 < 621) (hr : 621 % 9 = 6) (hs : ∀ y : ℕ, step y ≠ 621) :
    ∃ m : ℕ, 0 < m ∧ m < 621 ∧ 3 ∣ m ∧ ¬ 9 ∣ m ∧ ∃ i j : ℕ, step^[i] 621 = step^[j] m :=
  absurd hr (by decide)
private theorem exists_622 (h3 : 300 < 622) (hr : 622 % 9 = 6) (hs : ∀ y : ℕ, step y ≠ 622) :
    ∃ m : ℕ, 0 < m ∧ m < 622 ∧ 3 ∣ m ∧ ¬ 9 ∣ m ∧ ∃ i j : ℕ, step^[i] 622 = step^[j] m :=
  absurd hr (by decide)
private theorem exists_623 (h3 : 300 < 623) (hr : 623 % 9 = 6) (hs : ∀ y : ℕ, step y ≠ 623) :
    ∃ m : ℕ, 0 < m ∧ m < 623 ∧ 3 ∣ m ∧ ¬ 9 ∣ m ∧ ∃ i j : ℕ, step^[i] 623 = step^[j] m :=
  absurd hr (by decide)
private theorem exists_624 (h3 : 300 < 624) (hr : 624 % 9 = 6) (hs : ∀ y : ℕ, step y ≠ 624) :
    ∃ m : ℕ, 0 < m ∧ m < 624 ∧ 3 ∣ m ∧ ¬ 9 ∣ m ∧ ∃ i j : ℕ, step^[i] 624 = step^[j] m :=
  absurd hr (by decide)
private theorem exists_625 (h3 : 300 < 625) (hr : 625 % 9 = 6) (hs : ∀ y : ℕ, step y ≠ 625) :
    ∃ m : ℕ, 0 < m ∧ m < 625 ∧ 3 ∣ m ∧ ¬ 9 ∣ m ∧ ∃ i j : ℕ, step^[i] 625 = step^[j] m :=
  absurd hr (by decide)
private theorem exists_626 (h3 : 300 < 626) (hr : 626 % 9 = 6) (hs : ∀ y : ℕ, step y ≠ 626) :
    ∃ m : ℕ, 0 < m ∧ m < 626 ∧ 3 ∣ m ∧ ¬ 9 ∣ m ∧ ∃ i j : ℕ, step^[i] 626 = step^[j] m :=
  absurd hr (by decide)
private theorem exists_627 (h3 : 300 < 627) (hr : 627 % 9 = 6) (hs : ∀ y : ℕ, step y ≠ 627) :
    ∃ m : ℕ, 0 < m ∧ m < 627 ∧ 3 ∣ m ∧ ¬ 9 ∣ m ∧ ∃ i j : ℕ, step^[i] 627 = step^[j] m :=
  absurd (show step 615 = 627 by decide) (hs 615)
private theorem exists_628 (h3 : 300 < 628) (hr : 628 % 9 = 6) (hs : ∀ y : ℕ, step y ≠ 628) :
    ∃ m : ℕ, 0 < m ∧ m < 628 ∧ 3 ∣ m ∧ ¬ 9 ∣ m ∧ ∃ i j : ℕ, step^[i] 628 = step^[j] m :=
  absurd hr (by decide)
private theorem exists_629 (h3 : 300 < 629) (hr : 629 % 9 = 6) (hs : ∀ y : ℕ, step y ≠ 629) :
    ∃ m : ℕ, 0 < m ∧ m < 629 ∧ 3 ∣ m ∧ ¬ 9 ∣ m ∧ ∃ i j : ℕ, step^[i] 629 = step^[j] m :=
  absurd hr (by decide)
private theorem exists_630 (h3 : 300 < 630) (hr : 630 % 9 = 6) (hs : ∀ y : ℕ, step y ≠ 630) :
    ∃ m : ℕ, 0 < m ∧ m < 630 ∧ 3 ∣ m ∧ ¬ 9 ∣ m ∧ ∃ i j : ℕ, step^[i] 630 = step^[j] m :=
  absurd hr (by decide)
private theorem exists_631 (h3 : 300 < 631) (hr : 631 % 9 = 6) (hs : ∀ y : ℕ, step y ≠ 631) :
    ∃ m : ℕ, 0 < m ∧ m < 631 ∧ 3 ∣ m ∧ ¬ 9 ∣ m ∧ ∃ i j : ℕ, step^[i] 631 = step^[j] m :=
  absurd hr (by decide)
private theorem exists_632 (h3 : 300 < 632) (hr : 632 % 9 = 6) (hs : ∀ y : ℕ, step y ≠ 632) :
    ∃ m : ℕ, 0 < m ∧ m < 632 ∧ 3 ∣ m ∧ ¬ 9 ∣ m ∧ ∃ i j : ℕ, step^[i] 632 = step^[j] m :=
  absurd hr (by decide)
private theorem exists_633 (h3 : 300 < 633) (hr : 633 % 9 = 6) (hs : ∀ y : ℕ, step y ≠ 633) :
    ∃ m : ℕ, 0 < m ∧ m < 633 ∧ 3 ∣ m ∧ ¬ 9 ∣ m ∧ ∃ i j : ℕ, step^[i] 633 = step^[j] m :=
  absurd hr (by decide)
private theorem exists_634 (h3 : 300 < 634) (hr : 634 % 9 = 6) (hs : ∀ y : ℕ, step y ≠ 634) :
    ∃ m : ℕ, 0 < m ∧ m < 634 ∧ 3 ∣ m ∧ ¬ 9 ∣ m ∧ ∃ i j : ℕ, step^[i] 634 = step^[j] m :=
  absurd hr (by decide)
private theorem exists_635 (h3 : 300 < 635) (hr : 635 % 9 = 6) (hs : ∀ y : ℕ, step y ≠ 635) :
    ∃ m : ℕ, 0 < m ∧ m < 635 ∧ 3 ∣ m ∧ ¬ 9 ∣ m ∧ ∃ i j : ℕ, step^[i] 635 = step^[j] m :=
  absurd hr (by decide)
private theorem exists_636 (h3 : 300 < 636) (hr : 636 % 9 = 6) (hs : ∀ y : ℕ, step y ≠ 636) :
    ∃ m : ℕ, 0 < m ∧ m < 636 ∧ 3 ∣ m ∧ ¬ 9 ∣ m ∧ ∃ i j : ℕ, step^[i] 636 = step^[j] m :=
  absurd (show step 624 = 636 by decide) (hs 624)
private theorem exists_637 (h3 : 300 < 637) (hr : 637 % 9 = 6) (hs : ∀ y : ℕ, step y ≠ 637) :
    ∃ m : ℕ, 0 < m ∧ m < 637 ∧ 3 ∣ m ∧ ¬ 9 ∣ m ∧ ∃ i j : ℕ, step^[i] 637 = step^[j] m :=
  absurd hr (by decide)
private theorem exists_638 (h3 : 300 < 638) (hr : 638 % 9 = 6) (hs : ∀ y : ℕ, step y ≠ 638) :
    ∃ m : ℕ, 0 < m ∧ m < 638 ∧ 3 ∣ m ∧ ¬ 9 ∣ m ∧ ∃ i j : ℕ, step^[i] 638 = step^[j] m :=
  absurd hr (by decide)
private theorem exists_639 (h3 : 300 < 639) (hr : 639 % 9 = 6) (hs : ∀ y : ℕ, step y ≠ 639) :
    ∃ m : ℕ, 0 < m ∧ m < 639 ∧ 3 ∣ m ∧ ¬ 9 ∣ m ∧ ∃ i j : ℕ, step^[i] 639 = step^[j] m :=
  absurd hr (by decide)
private theorem exists_640 (h3 : 300 < 640) (hr : 640 % 9 = 6) (hs : ∀ y : ℕ, step y ≠ 640) :
    ∃ m : ℕ, 0 < m ∧ m < 640 ∧ 3 ∣ m ∧ ¬ 9 ∣ m ∧ ∃ i j : ℕ, step^[i] 640 = step^[j] m :=
  absurd hr (by decide)
private theorem exists_641 (h3 : 300 < 641) (hr : 641 % 9 = 6) (hs : ∀ y : ℕ, step y ≠ 641) :
    ∃ m : ℕ, 0 < m ∧ m < 641 ∧ 3 ∣ m ∧ ¬ 9 ∣ m ∧ ∃ i j : ℕ, step^[i] 641 = step^[j] m :=
  absurd hr (by decide)
private theorem exists_642 (h3 : 300 < 642) (hr : 642 % 9 = 6) (hs : ∀ y : ℕ, step y ≠ 642) :
    ∃ m : ℕ, 0 < m ∧ m < 642 ∧ 3 ∣ m ∧ ¬ 9 ∣ m ∧ ∃ i j : ℕ, step^[i] 642 = step^[j] m :=
  absurd hr (by decide)
private theorem exists_643 (h3 : 300 < 643) (hr : 643 % 9 = 6) (hs : ∀ y : ℕ, step y ≠ 643) :
    ∃ m : ℕ, 0 < m ∧ m < 643 ∧ 3 ∣ m ∧ ¬ 9 ∣ m ∧ ∃ i j : ℕ, step^[i] 643 = step^[j] m :=
  absurd hr (by decide)
private theorem exists_644 (h3 : 300 < 644) (hr : 644 % 9 = 6) (hs : ∀ y : ℕ, step y ≠ 644) :
    ∃ m : ℕ, 0 < m ∧ m < 644 ∧ 3 ∣ m ∧ ¬ 9 ∣ m ∧ ∃ i j : ℕ, step^[i] 644 = step^[j] m :=
  absurd hr (by decide)
private theorem exists_645 (h3 : 300 < 645) (hr : 645 % 9 = 6) (hs : ∀ y : ℕ, step y ≠ 645) :
    ∃ m : ℕ, 0 < m ∧ m < 645 ∧ 3 ∣ m ∧ ¬ 9 ∣ m ∧ ∃ i j : ℕ, step^[i] 645 = step^[j] m :=
  absurd (show step 633 = 645 by decide) (hs 633)
private theorem exists_646 (h3 : 300 < 646) (hr : 646 % 9 = 6) (hs : ∀ y : ℕ, step y ≠ 646) :
    ∃ m : ℕ, 0 < m ∧ m < 646 ∧ 3 ∣ m ∧ ¬ 9 ∣ m ∧ ∃ i j : ℕ, step^[i] 646 = step^[j] m :=
  absurd hr (by decide)
private theorem exists_647 (h3 : 300 < 647) (hr : 647 % 9 = 6) (hs : ∀ y : ℕ, step y ≠ 647) :
    ∃ m : ℕ, 0 < m ∧ m < 647 ∧ 3 ∣ m ∧ ¬ 9 ∣ m ∧ ∃ i j : ℕ, step^[i] 647 = step^[j] m :=
  absurd hr (by decide)
private theorem exists_648 (h3 : 300 < 648) (hr : 648 % 9 = 6) (hs : ∀ y : ℕ, step y ≠ 648) :
    ∃ m : ℕ, 0 < m ∧ m < 648 ∧ 3 ∣ m ∧ ¬ 9 ∣ m ∧ ∃ i j : ℕ, step^[i] 648 = step^[j] m :=
  absurd hr (by decide)
private theorem exists_649 (h3 : 300 < 649) (hr : 649 % 9 = 6) (hs : ∀ y : ℕ, step y ≠ 649) :
    ∃ m : ℕ, 0 < m ∧ m < 649 ∧ 3 ∣ m ∧ ¬ 9 ∣ m ∧ ∃ i j : ℕ, step^[i] 649 = step^[j] m :=
  absurd hr (by decide)
private theorem exists_650 (h3 : 300 < 650) (hr : 650 % 9 = 6) (hs : ∀ y : ℕ, step y ≠ 650) :
    ∃ m : ℕ, 0 < m ∧ m < 650 ∧ 3 ∣ m ∧ ¬ 9 ∣ m ∧ ∃ i j : ℕ, step^[i] 650 = step^[j] m :=
  absurd hr (by decide)
private theorem exists_651 (h3 : 300 < 651) (hr : 651 % 9 = 6) (hs : ∀ y : ℕ, step y ≠ 651) :
    ∃ m : ℕ, 0 < m ∧ m < 651 ∧ 3 ∣ m ∧ ¬ 9 ∣ m ∧ ∃ i j : ℕ, step^[i] 651 = step^[j] m :=
  absurd hr (by decide)
private theorem exists_652 (h3 : 300 < 652) (hr : 652 % 9 = 6) (hs : ∀ y : ℕ, step y ≠ 652) :
    ∃ m : ℕ, 0 < m ∧ m < 652 ∧ 3 ∣ m ∧ ¬ 9 ∣ m ∧ ∃ i j : ℕ, step^[i] 652 = step^[j] m :=
  absurd hr (by decide)
private theorem exists_653 (h3 : 300 < 653) (hr : 653 % 9 = 6) (hs : ∀ y : ℕ, step y ≠ 653) :
    ∃ m : ℕ, 0 < m ∧ m < 653 ∧ 3 ∣ m ∧ ¬ 9 ∣ m ∧ ∃ i j : ℕ, step^[i] 653 = step^[j] m :=
  absurd hr (by decide)
private theorem exists_654 (h3 : 300 < 654) (hr : 654 % 9 = 6) (hs : ∀ y : ℕ, step y ≠ 654) :
    ∃ m : ℕ, 0 < m ∧ m < 654 ∧ 3 ∣ m ∧ ¬ 9 ∣ m ∧ ∃ i j : ℕ, step^[i] 654 = step^[j] m :=
  absurd (show step 642 = 654 by decide) (hs 642)
private theorem exists_655 (h3 : 300 < 655) (hr : 655 % 9 = 6) (hs : ∀ y : ℕ, step y ≠ 655) :
    ∃ m : ℕ, 0 < m ∧ m < 655 ∧ 3 ∣ m ∧ ¬ 9 ∣ m ∧ ∃ i j : ℕ, step^[i] 655 = step^[j] m :=
  absurd hr (by decide)
private theorem exists_656 (h3 : 300 < 656) (hr : 656 % 9 = 6) (hs : ∀ y : ℕ, step y ≠ 656) :
    ∃ m : ℕ, 0 < m ∧ m < 656 ∧ 3 ∣ m ∧ ¬ 9 ∣ m ∧ ∃ i j : ℕ, step^[i] 656 = step^[j] m :=
  absurd hr (by decide)
private theorem exists_657 (h3 : 300 < 657) (hr : 657 % 9 = 6) (hs : ∀ y : ℕ, step y ≠ 657) :
    ∃ m : ℕ, 0 < m ∧ m < 657 ∧ 3 ∣ m ∧ ¬ 9 ∣ m ∧ ∃ i j : ℕ, step^[i] 657 = step^[j] m :=
  absurd hr (by decide)
private theorem exists_658 (h3 : 300 < 658) (hr : 658 % 9 = 6) (hs : ∀ y : ℕ, step y ≠ 658) :
    ∃ m : ℕ, 0 < m ∧ m < 658 ∧ 3 ∣ m ∧ ¬ 9 ∣ m ∧ ∃ i j : ℕ, step^[i] 658 = step^[j] m :=
  absurd hr (by decide)
private theorem exists_659 (h3 : 300 < 659) (hr : 659 % 9 = 6) (hs : ∀ y : ℕ, step y ≠ 659) :
    ∃ m : ℕ, 0 < m ∧ m < 659 ∧ 3 ∣ m ∧ ¬ 9 ∣ m ∧ ∃ i j : ℕ, step^[i] 659 = step^[j] m :=
  absurd hr (by decide)
private theorem exists_660 (h3 : 300 < 660) (hr : 660 % 9 = 6) (hs : ∀ y : ℕ, step y ≠ 660) :
    ∃ m : ℕ, 0 < m ∧ m < 660 ∧ 3 ∣ m ∧ ¬ 9 ∣ m ∧ ∃ i j : ℕ, step^[i] 660 = step^[j] m :=
  absurd hr (by decide)
private theorem exists_661 (h3 : 300 < 661) (hr : 661 % 9 = 6) (hs : ∀ y : ℕ, step y ≠ 661) :
    ∃ m : ℕ, 0 < m ∧ m < 661 ∧ 3 ∣ m ∧ ¬ 9 ∣ m ∧ ∃ i j : ℕ, step^[i] 661 = step^[j] m :=
  absurd hr (by decide)
private theorem exists_662 (h3 : 300 < 662) (hr : 662 % 9 = 6) (hs : ∀ y : ℕ, step y ≠ 662) :
    ∃ m : ℕ, 0 < m ∧ m < 662 ∧ 3 ∣ m ∧ ¬ 9 ∣ m ∧ ∃ i j : ℕ, step^[i] 662 = step^[j] m :=
  absurd hr (by decide)
private theorem exists_663 (h3 : 300 < 663) (hr : 663 % 9 = 6) (hs : ∀ y : ℕ, step y ≠ 663) :
    ∃ m : ℕ, 0 < m ∧ m < 663 ∧ 3 ∣ m ∧ ¬ 9 ∣ m ∧ ∃ i j : ℕ, step^[i] 663 = step^[j] m :=
  absurd (show step 651 = 663 by decide) (hs 651)
private theorem exists_664 (h3 : 300 < 664) (hr : 664 % 9 = 6) (hs : ∀ y : ℕ, step y ≠ 664) :
    ∃ m : ℕ, 0 < m ∧ m < 664 ∧ 3 ∣ m ∧ ¬ 9 ∣ m ∧ ∃ i j : ℕ, step^[i] 664 = step^[j] m :=
  absurd hr (by decide)
private theorem exists_665 (h3 : 300 < 665) (hr : 665 % 9 = 6) (hs : ∀ y : ℕ, step y ≠ 665) :
    ∃ m : ℕ, 0 < m ∧ m < 665 ∧ 3 ∣ m ∧ ¬ 9 ∣ m ∧ ∃ i j : ℕ, step^[i] 665 = step^[j] m :=
  absurd hr (by decide)
private theorem exists_666 (h3 : 300 < 666) (hr : 666 % 9 = 6) (hs : ∀ y : ℕ, step y ≠ 666) :
    ∃ m : ℕ, 0 < m ∧ m < 666 ∧ 3 ∣ m ∧ ¬ 9 ∣ m ∧ ∃ i j : ℕ, step^[i] 666 = step^[j] m :=
  absurd hr (by decide)
private theorem exists_667 (h3 : 300 < 667) (hr : 667 % 9 = 6) (hs : ∀ y : ℕ, step y ≠ 667) :
    ∃ m : ℕ, 0 < m ∧ m < 667 ∧ 3 ∣ m ∧ ¬ 9 ∣ m ∧ ∃ i j : ℕ, step^[i] 667 = step^[j] m :=
  absurd hr (by decide)
private theorem exists_668 (h3 : 300 < 668) (hr : 668 % 9 = 6) (hs : ∀ y : ℕ, step y ≠ 668) :
    ∃ m : ℕ, 0 < m ∧ m < 668 ∧ 3 ∣ m ∧ ¬ 9 ∣ m ∧ ∃ i j : ℕ, step^[i] 668 = step^[j] m :=
  absurd hr (by decide)
private theorem exists_669 (h3 : 300 < 669) (hr : 669 % 9 = 6) (hs : ∀ y : ℕ, step y ≠ 669) :
    ∃ m : ℕ, 0 < m ∧ m < 669 ∧ 3 ∣ m ∧ ¬ 9 ∣ m ∧ ∃ i j : ℕ, step^[i] 669 = step^[j] m :=
  absurd hr (by decide)
private theorem exists_670 (h3 : 300 < 670) (hr : 670 % 9 = 6) (hs : ∀ y : ℕ, step y ≠ 670) :
    ∃ m : ℕ, 0 < m ∧ m < 670 ∧ 3 ∣ m ∧ ¬ 9 ∣ m ∧ ∃ i j : ℕ, step^[i] 670 = step^[j] m :=
  absurd hr (by decide)
private theorem exists_671 (h3 : 300 < 671) (hr : 671 % 9 = 6) (hs : ∀ y : ℕ, step y ≠ 671) :
    ∃ m : ℕ, 0 < m ∧ m < 671 ∧ 3 ∣ m ∧ ¬ 9 ∣ m ∧ ∃ i j : ℕ, step^[i] 671 = step^[j] m :=
  absurd hr (by decide)
private theorem exists_672 (h3 : 300 < 672) (hr : 672 % 9 = 6) (hs : ∀ y : ℕ, step y ≠ 672) :
    ∃ m : ℕ, 0 < m ∧ m < 672 ∧ 3 ∣ m ∧ ¬ 9 ∣ m ∧ ∃ i j : ℕ, step^[i] 672 = step^[j] m :=
  absurd (show step 660 = 672 by decide) (hs 660)
private theorem exists_673 (h3 : 300 < 673) (hr : 673 % 9 = 6) (hs : ∀ y : ℕ, step y ≠ 673) :
    ∃ m : ℕ, 0 < m ∧ m < 673 ∧ 3 ∣ m ∧ ¬ 9 ∣ m ∧ ∃ i j : ℕ, step^[i] 673 = step^[j] m :=
  absurd hr (by decide)
private theorem exists_674 (h3 : 300 < 674) (hr : 674 % 9 = 6) (hs : ∀ y : ℕ, step y ≠ 674) :
    ∃ m : ℕ, 0 < m ∧ m < 674 ∧ 3 ∣ m ∧ ¬ 9 ∣ m ∧ ∃ i j : ℕ, step^[i] 674 = step^[j] m :=
  absurd hr (by decide)
private theorem exists_675 (h3 : 300 < 675) (hr : 675 % 9 = 6) (hs : ∀ y : ℕ, step y ≠ 675) :
    ∃ m : ℕ, 0 < m ∧ m < 675 ∧ 3 ∣ m ∧ ¬ 9 ∣ m ∧ ∃ i j : ℕ, step^[i] 675 = step^[j] m :=
  absurd hr (by decide)
private theorem exists_676 (h3 : 300 < 676) (hr : 676 % 9 = 6) (hs : ∀ y : ℕ, step y ≠ 676) :
    ∃ m : ℕ, 0 < m ∧ m < 676 ∧ 3 ∣ m ∧ ¬ 9 ∣ m ∧ ∃ i j : ℕ, step^[i] 676 = step^[j] m :=
  absurd hr (by decide)
private theorem exists_677 (h3 : 300 < 677) (hr : 677 % 9 = 6) (hs : ∀ y : ℕ, step y ≠ 677) :
    ∃ m : ℕ, 0 < m ∧ m < 677 ∧ 3 ∣ m ∧ ¬ 9 ∣ m ∧ ∃ i j : ℕ, step^[i] 677 = step^[j] m :=
  absurd hr (by decide)
private theorem exists_678 (h3 : 300 < 678) (hr : 678 % 9 = 6) (hs : ∀ y : ℕ, step y ≠ 678) :
    ∃ m : ℕ, 0 < m ∧ m < 678 ∧ 3 ∣ m ∧ ¬ 9 ∣ m ∧ ∃ i j : ℕ, step^[i] 678 = step^[j] m :=
  absurd hr (by decide)
private theorem exists_679 (h3 : 300 < 679) (hr : 679 % 9 = 6) (hs : ∀ y : ℕ, step y ≠ 679) :
    ∃ m : ℕ, 0 < m ∧ m < 679 ∧ 3 ∣ m ∧ ¬ 9 ∣ m ∧ ∃ i j : ℕ, step^[i] 679 = step^[j] m :=
  absurd hr (by decide)
private theorem exists_680 (h3 : 300 < 680) (hr : 680 % 9 = 6) (hs : ∀ y : ℕ, step y ≠ 680) :
    ∃ m : ℕ, 0 < m ∧ m < 680 ∧ 3 ∣ m ∧ ¬ 9 ∣ m ∧ ∃ i j : ℕ, step^[i] 680 = step^[j] m :=
  absurd hr (by decide)
private theorem exists_681 (h3 : 300 < 681) (hr : 681 % 9 = 6) (hs : ∀ y : ℕ, step y ≠ 681) :
    ∃ m : ℕ, 0 < m ∧ m < 681 ∧ 3 ∣ m ∧ ¬ 9 ∣ m ∧ ∃ i j : ℕ, step^[i] 681 = step^[j] m :=
  by
  refine ⟨3, by norm_num, by norm_num, by norm_num, by norm_num, 22, 83, ?_⟩
  exact ((step_trans (by decide : step^[15] 681 = 930) (by decide : step^[7] 930 = 1014))).trans ((step_trans (step_trans (step_trans (by decide : step^[15] 3 = 114) (by decide : step^[15] 114 = 237)) (step_trans (by decide : step^[15] 237 = 420) (by decide : step^[15] 420 = 624))) (step_trans (by decide : step^[15] 624 = 870) (by decide : step^[8] 870 = 1014)))).symm
private theorem exists_682 (h3 : 300 < 682) (hr : 682 % 9 = 6) (hs : ∀ y : ℕ, step y ≠ 682) :
    ∃ m : ℕ, 0 < m ∧ m < 682 ∧ 3 ∣ m ∧ ¬ 9 ∣ m ∧ ∃ i j : ℕ, step^[i] 682 = step^[j] m :=
  absurd hr (by decide)
private theorem exists_683 (h3 : 300 < 683) (hr : 683 % 9 = 6) (hs : ∀ y : ℕ, step y ≠ 683) :
    ∃ m : ℕ, 0 < m ∧ m < 683 ∧ 3 ∣ m ∧ ¬ 9 ∣ m ∧ ∃ i j : ℕ, step^[i] 683 = step^[j] m :=
  absurd hr (by decide)
private theorem exists_684 (h3 : 300 < 684) (hr : 684 % 9 = 6) (hs : ∀ y : ℕ, step y ≠ 684) :
    ∃ m : ℕ, 0 < m ∧ m < 684 ∧ 3 ∣ m ∧ ¬ 9 ∣ m ∧ ∃ i j : ℕ, step^[i] 684 = step^[j] m :=
  absurd hr (by decide)
private theorem exists_685 (h3 : 300 < 685) (hr : 685 % 9 = 6) (hs : ∀ y : ℕ, step y ≠ 685) :
    ∃ m : ℕ, 0 < m ∧ m < 685 ∧ 3 ∣ m ∧ ¬ 9 ∣ m ∧ ∃ i j : ℕ, step^[i] 685 = step^[j] m :=
  absurd hr (by decide)
private theorem exists_686 (h3 : 300 < 686) (hr : 686 % 9 = 6) (hs : ∀ y : ℕ, step y ≠ 686) :
    ∃ m : ℕ, 0 < m ∧ m < 686 ∧ 3 ∣ m ∧ ¬ 9 ∣ m ∧ ∃ i j : ℕ, step^[i] 686 = step^[j] m :=
  absurd hr (by decide)
private theorem exists_687 (h3 : 300 < 687) (hr : 687 % 9 = 6) (hs : ∀ y : ℕ, step y ≠ 687) :
    ∃ m : ℕ, 0 < m ∧ m < 687 ∧ 3 ∣ m ∧ ¬ 9 ∣ m ∧ ∃ i j : ℕ, step^[i] 687 = step^[j] m :=
  absurd hr (by decide)
private theorem exists_688 (h3 : 300 < 688) (hr : 688 % 9 = 6) (hs : ∀ y : ℕ, step y ≠ 688) :
    ∃ m : ℕ, 0 < m ∧ m < 688 ∧ 3 ∣ m ∧ ¬ 9 ∣ m ∧ ∃ i j : ℕ, step^[i] 688 = step^[j] m :=
  absurd hr (by decide)
private theorem exists_689 (h3 : 300 < 689) (hr : 689 % 9 = 6) (hs : ∀ y : ℕ, step y ≠ 689) :
    ∃ m : ℕ, 0 < m ∧ m < 689 ∧ 3 ∣ m ∧ ¬ 9 ∣ m ∧ ∃ i j : ℕ, step^[i] 689 = step^[j] m :=
  absurd hr (by decide)
private theorem exists_690 (h3 : 300 < 690) (hr : 690 % 9 = 6) (hs : ∀ y : ℕ, step y ≠ 690) :
    ∃ m : ℕ, 0 < m ∧ m < 690 ∧ 3 ∣ m ∧ ¬ 9 ∣ m ∧ ∃ i j : ℕ, step^[i] 690 = step^[j] m :=
  absurd (show step 669 = 690 by decide) (hs 669)
private theorem exists_691 (h3 : 300 < 691) (hr : 691 % 9 = 6) (hs : ∀ y : ℕ, step y ≠ 691) :
    ∃ m : ℕ, 0 < m ∧ m < 691 ∧ 3 ∣ m ∧ ¬ 9 ∣ m ∧ ∃ i j : ℕ, step^[i] 691 = step^[j] m :=
  absurd hr (by decide)
private theorem exists_692 (h3 : 300 < 692) (hr : 692 % 9 = 6) (hs : ∀ y : ℕ, step y ≠ 692) :
    ∃ m : ℕ, 0 < m ∧ m < 692 ∧ 3 ∣ m ∧ ¬ 9 ∣ m ∧ ∃ i j : ℕ, step^[i] 692 = step^[j] m :=
  absurd hr (by decide)
private theorem exists_693 (h3 : 300 < 693) (hr : 693 % 9 = 6) (hs : ∀ y : ℕ, step y ≠ 693) :
    ∃ m : ℕ, 0 < m ∧ m < 693 ∧ 3 ∣ m ∧ ¬ 9 ∣ m ∧ ∃ i j : ℕ, step^[i] 693 = step^[j] m :=
  absurd hr (by decide)
private theorem exists_694 (h3 : 300 < 694) (hr : 694 % 9 = 6) (hs : ∀ y : ℕ, step y ≠ 694) :
    ∃ m : ℕ, 0 < m ∧ m < 694 ∧ 3 ∣ m ∧ ¬ 9 ∣ m ∧ ∃ i j : ℕ, step^[i] 694 = step^[j] m :=
  absurd hr (by decide)
private theorem exists_695 (h3 : 300 < 695) (hr : 695 % 9 = 6) (hs : ∀ y : ℕ, step y ≠ 695) :
    ∃ m : ℕ, 0 < m ∧ m < 695 ∧ 3 ∣ m ∧ ¬ 9 ∣ m ∧ ∃ i j : ℕ, step^[i] 695 = step^[j] m :=
  absurd hr (by decide)
private theorem exists_696 (h3 : 300 < 696) (hr : 696 % 9 = 6) (hs : ∀ y : ℕ, step y ≠ 696) :
    ∃ m : ℕ, 0 < m ∧ m < 696 ∧ 3 ∣ m ∧ ¬ 9 ∣ m ∧ ∃ i j : ℕ, step^[i] 696 = step^[j] m :=
  absurd hr (by decide)
private theorem exists_697 (h3 : 300 < 697) (hr : 697 % 9 = 6) (hs : ∀ y : ℕ, step y ≠ 697) :
    ∃ m : ℕ, 0 < m ∧ m < 697 ∧ 3 ∣ m ∧ ¬ 9 ∣ m ∧ ∃ i j : ℕ, step^[i] 697 = step^[j] m :=
  absurd hr (by decide)
private theorem exists_698 (h3 : 300 < 698) (hr : 698 % 9 = 6) (hs : ∀ y : ℕ, step y ≠ 698) :
    ∃ m : ℕ, 0 < m ∧ m < 698 ∧ 3 ∣ m ∧ ¬ 9 ∣ m ∧ ∃ i j : ℕ, step^[i] 698 = step^[j] m :=
  absurd hr (by decide)
private theorem exists_699 (h3 : 300 < 699) (hr : 699 % 9 = 6) (hs : ∀ y : ℕ, step y ≠ 699) :
    ∃ m : ℕ, 0 < m ∧ m < 699 ∧ 3 ∣ m ∧ ¬ 9 ∣ m ∧ ∃ i j : ℕ, step^[i] 699 = step^[j] m :=
  absurd (show step 678 = 699 by decide) (hs 678)
private theorem exists_700 (h3 : 300 < 700) (hr : 700 % 9 = 6) (hs : ∀ y : ℕ, step y ≠ 700) :
    ∃ m : ℕ, 0 < m ∧ m < 700 ∧ 3 ∣ m ∧ ¬ 9 ∣ m ∧ ∃ i j : ℕ, step^[i] 700 = step^[j] m :=
  absurd hr (by decide)
private theorem exists_701 (h3 : 300 < 701) (hr : 701 % 9 = 6) (hs : ∀ y : ℕ, step y ≠ 701) :
    ∃ m : ℕ, 0 < m ∧ m < 701 ∧ 3 ∣ m ∧ ¬ 9 ∣ m ∧ ∃ i j : ℕ, step^[i] 701 = step^[j] m :=
  absurd hr (by decide)
private theorem exists_702 (h3 : 300 < 702) (hr : 702 % 9 = 6) (hs : ∀ y : ℕ, step y ≠ 702) :
    ∃ m : ℕ, 0 < m ∧ m < 702 ∧ 3 ∣ m ∧ ¬ 9 ∣ m ∧ ∃ i j : ℕ, step^[i] 702 = step^[j] m :=
  absurd hr (by decide)
private theorem exists_703 (h3 : 300 < 703) (hr : 703 % 9 = 6) (hs : ∀ y : ℕ, step y ≠ 703) :
    ∃ m : ℕ, 0 < m ∧ m < 703 ∧ 3 ∣ m ∧ ¬ 9 ∣ m ∧ ∃ i j : ℕ, step^[i] 703 = step^[j] m :=
  absurd hr (by decide)
private theorem exists_704 (h3 : 300 < 704) (hr : 704 % 9 = 6) (hs : ∀ y : ℕ, step y ≠ 704) :
    ∃ m : ℕ, 0 < m ∧ m < 704 ∧ 3 ∣ m ∧ ¬ 9 ∣ m ∧ ∃ i j : ℕ, step^[i] 704 = step^[j] m :=
  absurd hr (by decide)
private theorem exists_705 (h3 : 300 < 705) (hr : 705 % 9 = 6) (hs : ∀ y : ℕ, step y ≠ 705) :
    ∃ m : ℕ, 0 < m ∧ m < 705 ∧ 3 ∣ m ∧ ¬ 9 ∣ m ∧ ∃ i j : ℕ, step^[i] 705 = step^[j] m :=
  absurd hr (by decide)
private theorem exists_706 (h3 : 300 < 706) (hr : 706 % 9 = 6) (hs : ∀ y : ℕ, step y ≠ 706) :
    ∃ m : ℕ, 0 < m ∧ m < 706 ∧ 3 ∣ m ∧ ¬ 9 ∣ m ∧ ∃ i j : ℕ, step^[i] 706 = step^[j] m :=
  absurd hr (by decide)
private theorem exists_707 (h3 : 300 < 707) (hr : 707 % 9 = 6) (hs : ∀ y : ℕ, step y ≠ 707) :
    ∃ m : ℕ, 0 < m ∧ m < 707 ∧ 3 ∣ m ∧ ¬ 9 ∣ m ∧ ∃ i j : ℕ, step^[i] 707 = step^[j] m :=
  absurd hr (by decide)
private theorem exists_708 (h3 : 300 < 708) (hr : 708 % 9 = 6) (hs : ∀ y : ℕ, step y ≠ 708) :
    ∃ m : ℕ, 0 < m ∧ m < 708 ∧ 3 ∣ m ∧ ¬ 9 ∣ m ∧ ∃ i j : ℕ, step^[i] 708 = step^[j] m :=
  absurd (show step 687 = 708 by decide) (hs 687)
private theorem exists_709 (h3 : 300 < 709) (hr : 709 % 9 = 6) (hs : ∀ y : ℕ, step y ≠ 709) :
    ∃ m : ℕ, 0 < m ∧ m < 709 ∧ 3 ∣ m ∧ ¬ 9 ∣ m ∧ ∃ i j : ℕ, step^[i] 709 = step^[j] m :=
  absurd hr (by decide)
private theorem exists_710 (h3 : 300 < 710) (hr : 710 % 9 = 6) (hs : ∀ y : ℕ, step y ≠ 710) :
    ∃ m : ℕ, 0 < m ∧ m < 710 ∧ 3 ∣ m ∧ ¬ 9 ∣ m ∧ ∃ i j : ℕ, step^[i] 710 = step^[j] m :=
  absurd hr (by decide)
private theorem exists_711 (h3 : 300 < 711) (hr : 711 % 9 = 6) (hs : ∀ y : ℕ, step y ≠ 711) :
    ∃ m : ℕ, 0 < m ∧ m < 711 ∧ 3 ∣ m ∧ ¬ 9 ∣ m ∧ ∃ i j : ℕ, step^[i] 711 = step^[j] m :=
  absurd hr (by decide)
private theorem exists_712 (h3 : 300 < 712) (hr : 712 % 9 = 6) (hs : ∀ y : ℕ, step y ≠ 712) :
    ∃ m : ℕ, 0 < m ∧ m < 712 ∧ 3 ∣ m ∧ ¬ 9 ∣ m ∧ ∃ i j : ℕ, step^[i] 712 = step^[j] m :=
  absurd hr (by decide)
private theorem exists_713 (h3 : 300 < 713) (hr : 713 % 9 = 6) (hs : ∀ y : ℕ, step y ≠ 713) :
    ∃ m : ℕ, 0 < m ∧ m < 713 ∧ 3 ∣ m ∧ ¬ 9 ∣ m ∧ ∃ i j : ℕ, step^[i] 713 = step^[j] m :=
  absurd hr (by decide)
private theorem exists_714 (h3 : 300 < 714) (hr : 714 % 9 = 6) (hs : ∀ y : ℕ, step y ≠ 714) :
    ∃ m : ℕ, 0 < m ∧ m < 714 ∧ 3 ∣ m ∧ ¬ 9 ∣ m ∧ ∃ i j : ℕ, step^[i] 714 = step^[j] m :=
  absurd hr (by decide)
private theorem exists_715 (h3 : 300 < 715) (hr : 715 % 9 = 6) (hs : ∀ y : ℕ, step y ≠ 715) :
    ∃ m : ℕ, 0 < m ∧ m < 715 ∧ 3 ∣ m ∧ ¬ 9 ∣ m ∧ ∃ i j : ℕ, step^[i] 715 = step^[j] m :=
  absurd hr (by decide)
private theorem exists_716 (h3 : 300 < 716) (hr : 716 % 9 = 6) (hs : ∀ y : ℕ, step y ≠ 716) :
    ∃ m : ℕ, 0 < m ∧ m < 716 ∧ 3 ∣ m ∧ ¬ 9 ∣ m ∧ ∃ i j : ℕ, step^[i] 716 = step^[j] m :=
  absurd hr (by decide)
private theorem exists_717 (h3 : 300 < 717) (hr : 717 % 9 = 6) (hs : ∀ y : ℕ, step y ≠ 717) :
    ∃ m : ℕ, 0 < m ∧ m < 717 ∧ 3 ∣ m ∧ ¬ 9 ∣ m ∧ ∃ i j : ℕ, step^[i] 717 = step^[j] m :=
  absurd (show step 696 = 717 by decide) (hs 696)
private theorem exists_718 (h3 : 300 < 718) (hr : 718 % 9 = 6) (hs : ∀ y : ℕ, step y ≠ 718) :
    ∃ m : ℕ, 0 < m ∧ m < 718 ∧ 3 ∣ m ∧ ¬ 9 ∣ m ∧ ∃ i j : ℕ, step^[i] 718 = step^[j] m :=
  absurd hr (by decide)
private theorem exists_719 (h3 : 300 < 719) (hr : 719 % 9 = 6) (hs : ∀ y : ℕ, step y ≠ 719) :
    ∃ m : ℕ, 0 < m ∧ m < 719 ∧ 3 ∣ m ∧ ¬ 9 ∣ m ∧ ∃ i j : ℕ, step^[i] 719 = step^[j] m :=
  absurd hr (by decide)
private theorem exists_720 (h3 : 300 < 720) (hr : 720 % 9 = 6) (hs : ∀ y : ℕ, step y ≠ 720) :
    ∃ m : ℕ, 0 < m ∧ m < 720 ∧ 3 ∣ m ∧ ¬ 9 ∣ m ∧ ∃ i j : ℕ, step^[i] 720 = step^[j] m :=
  absurd hr (by decide)
private theorem exists_721 (h3 : 300 < 721) (hr : 721 % 9 = 6) (hs : ∀ y : ℕ, step y ≠ 721) :
    ∃ m : ℕ, 0 < m ∧ m < 721 ∧ 3 ∣ m ∧ ¬ 9 ∣ m ∧ ∃ i j : ℕ, step^[i] 721 = step^[j] m :=
  absurd hr (by decide)
private theorem exists_722 (h3 : 300 < 722) (hr : 722 % 9 = 6) (hs : ∀ y : ℕ, step y ≠ 722) :
    ∃ m : ℕ, 0 < m ∧ m < 722 ∧ 3 ∣ m ∧ ¬ 9 ∣ m ∧ ∃ i j : ℕ, step^[i] 722 = step^[j] m :=
  absurd hr (by decide)
private theorem exists_723 (h3 : 300 < 723) (hr : 723 % 9 = 6) (hs : ∀ y : ℕ, step y ≠ 723) :
    ∃ m : ℕ, 0 < m ∧ m < 723 ∧ 3 ∣ m ∧ ¬ 9 ∣ m ∧ ∃ i j : ℕ, step^[i] 723 = step^[j] m :=
  absurd hr (by decide)
private theorem exists_724 (h3 : 300 < 724) (hr : 724 % 9 = 6) (hs : ∀ y : ℕ, step y ≠ 724) :
    ∃ m : ℕ, 0 < m ∧ m < 724 ∧ 3 ∣ m ∧ ¬ 9 ∣ m ∧ ∃ i j : ℕ, step^[i] 724 = step^[j] m :=
  absurd hr (by decide)
private theorem exists_725 (h3 : 300 < 725) (hr : 725 % 9 = 6) (hs : ∀ y : ℕ, step y ≠ 725) :
    ∃ m : ℕ, 0 < m ∧ m < 725 ∧ 3 ∣ m ∧ ¬ 9 ∣ m ∧ ∃ i j : ℕ, step^[i] 725 = step^[j] m :=
  absurd hr (by decide)
private theorem exists_726 (h3 : 300 < 726) (hr : 726 % 9 = 6) (hs : ∀ y : ℕ, step y ≠ 726) :
    ∃ m : ℕ, 0 < m ∧ m < 726 ∧ 3 ∣ m ∧ ¬ 9 ∣ m ∧ ∃ i j : ℕ, step^[i] 726 = step^[j] m :=
  absurd (show step 714 = 726 by decide) (hs 714)
private theorem exists_727 (h3 : 300 < 727) (hr : 727 % 9 = 6) (hs : ∀ y : ℕ, step y ≠ 727) :
    ∃ m : ℕ, 0 < m ∧ m < 727 ∧ 3 ∣ m ∧ ¬ 9 ∣ m ∧ ∃ i j : ℕ, step^[i] 727 = step^[j] m :=
  absurd hr (by decide)
private theorem exists_728 (h3 : 300 < 728) (hr : 728 % 9 = 6) (hs : ∀ y : ℕ, step y ≠ 728) :
    ∃ m : ℕ, 0 < m ∧ m < 728 ∧ 3 ∣ m ∧ ¬ 9 ∣ m ∧ ∃ i j : ℕ, step^[i] 728 = step^[j] m :=
  absurd hr (by decide)
private theorem exists_729 (h3 : 300 < 729) (hr : 729 % 9 = 6) (hs : ∀ y : ℕ, step y ≠ 729) :
    ∃ m : ℕ, 0 < m ∧ m < 729 ∧ 3 ∣ m ∧ ¬ 9 ∣ m ∧ ∃ i j : ℕ, step^[i] 729 = step^[j] m :=
  absurd hr (by decide)
private theorem exists_730 (h3 : 300 < 730) (hr : 730 % 9 = 6) (hs : ∀ y : ℕ, step y ≠ 730) :
    ∃ m : ℕ, 0 < m ∧ m < 730 ∧ 3 ∣ m ∧ ¬ 9 ∣ m ∧ ∃ i j : ℕ, step^[i] 730 = step^[j] m :=
  absurd hr (by decide)
private theorem exists_731 (h3 : 300 < 731) (hr : 731 % 9 = 6) (hs : ∀ y : ℕ, step y ≠ 731) :
    ∃ m : ℕ, 0 < m ∧ m < 731 ∧ 3 ∣ m ∧ ¬ 9 ∣ m ∧ ∃ i j : ℕ, step^[i] 731 = step^[j] m :=
  absurd hr (by decide)
private theorem exists_732 (h3 : 300 < 732) (hr : 732 % 9 = 6) (hs : ∀ y : ℕ, step y ≠ 732) :
    ∃ m : ℕ, 0 < m ∧ m < 732 ∧ 3 ∣ m ∧ ¬ 9 ∣ m ∧ ∃ i j : ℕ, step^[i] 732 = step^[j] m :=
  absurd hr (by decide)
private theorem exists_733 (h3 : 300 < 733) (hr : 733 % 9 = 6) (hs : ∀ y : ℕ, step y ≠ 733) :
    ∃ m : ℕ, 0 < m ∧ m < 733 ∧ 3 ∣ m ∧ ¬ 9 ∣ m ∧ ∃ i j : ℕ, step^[i] 733 = step^[j] m :=
  absurd hr (by decide)
private theorem exists_734 (h3 : 300 < 734) (hr : 734 % 9 = 6) (hs : ∀ y : ℕ, step y ≠ 734) :
    ∃ m : ℕ, 0 < m ∧ m < 734 ∧ 3 ∣ m ∧ ¬ 9 ∣ m ∧ ∃ i j : ℕ, step^[i] 734 = step^[j] m :=
  absurd hr (by decide)
private theorem exists_735 (h3 : 300 < 735) (hr : 735 % 9 = 6) (hs : ∀ y : ℕ, step y ≠ 735) :
    ∃ m : ℕ, 0 < m ∧ m < 735 ∧ 3 ∣ m ∧ ¬ 9 ∣ m ∧ ∃ i j : ℕ, step^[i] 735 = step^[j] m :=
  absurd (show step 723 = 735 by decide) (hs 723)
private theorem exists_736 (h3 : 300 < 736) (hr : 736 % 9 = 6) (hs : ∀ y : ℕ, step y ≠ 736) :
    ∃ m : ℕ, 0 < m ∧ m < 736 ∧ 3 ∣ m ∧ ¬ 9 ∣ m ∧ ∃ i j : ℕ, step^[i] 736 = step^[j] m :=
  absurd hr (by decide)
private theorem exists_737 (h3 : 300 < 737) (hr : 737 % 9 = 6) (hs : ∀ y : ℕ, step y ≠ 737) :
    ∃ m : ℕ, 0 < m ∧ m < 737 ∧ 3 ∣ m ∧ ¬ 9 ∣ m ∧ ∃ i j : ℕ, step^[i] 737 = step^[j] m :=
  absurd hr (by decide)
private theorem exists_738 (h3 : 300 < 738) (hr : 738 % 9 = 6) (hs : ∀ y : ℕ, step y ≠ 738) :
    ∃ m : ℕ, 0 < m ∧ m < 738 ∧ 3 ∣ m ∧ ¬ 9 ∣ m ∧ ∃ i j : ℕ, step^[i] 738 = step^[j] m :=
  absurd hr (by decide)
private theorem exists_739 (h3 : 300 < 739) (hr : 739 % 9 = 6) (hs : ∀ y : ℕ, step y ≠ 739) :
    ∃ m : ℕ, 0 < m ∧ m < 739 ∧ 3 ∣ m ∧ ¬ 9 ∣ m ∧ ∃ i j : ℕ, step^[i] 739 = step^[j] m :=
  absurd hr (by decide)
private theorem exists_740 (h3 : 300 < 740) (hr : 740 % 9 = 6) (hs : ∀ y : ℕ, step y ≠ 740) :
    ∃ m : ℕ, 0 < m ∧ m < 740 ∧ 3 ∣ m ∧ ¬ 9 ∣ m ∧ ∃ i j : ℕ, step^[i] 740 = step^[j] m :=
  absurd hr (by decide)
private theorem exists_741 (h3 : 300 < 741) (hr : 741 % 9 = 6) (hs : ∀ y : ℕ, step y ≠ 741) :
    ∃ m : ℕ, 0 < m ∧ m < 741 ∧ 3 ∣ m ∧ ¬ 9 ∣ m ∧ ∃ i j : ℕ, step^[i] 741 = step^[j] m :=
  absurd hr (by decide)
private theorem exists_742 (h3 : 300 < 742) (hr : 742 % 9 = 6) (hs : ∀ y : ℕ, step y ≠ 742) :
    ∃ m : ℕ, 0 < m ∧ m < 742 ∧ 3 ∣ m ∧ ¬ 9 ∣ m ∧ ∃ i j : ℕ, step^[i] 742 = step^[j] m :=
  absurd hr (by decide)
private theorem exists_743 (h3 : 300 < 743) (hr : 743 % 9 = 6) (hs : ∀ y : ℕ, step y ≠ 743) :
    ∃ m : ℕ, 0 < m ∧ m < 743 ∧ 3 ∣ m ∧ ¬ 9 ∣ m ∧ ∃ i j : ℕ, step^[i] 743 = step^[j] m :=
  absurd hr (by decide)
private theorem exists_744 (h3 : 300 < 744) (hr : 744 % 9 = 6) (hs : ∀ y : ℕ, step y ≠ 744) :
    ∃ m : ℕ, 0 < m ∧ m < 744 ∧ 3 ∣ m ∧ ¬ 9 ∣ m ∧ ∃ i j : ℕ, step^[i] 744 = step^[j] m :=
  absurd (show step 732 = 744 by decide) (hs 732)
private theorem exists_745 (h3 : 300 < 745) (hr : 745 % 9 = 6) (hs : ∀ y : ℕ, step y ≠ 745) :
    ∃ m : ℕ, 0 < m ∧ m < 745 ∧ 3 ∣ m ∧ ¬ 9 ∣ m ∧ ∃ i j : ℕ, step^[i] 745 = step^[j] m :=
  absurd hr (by decide)
private theorem exists_746 (h3 : 300 < 746) (hr : 746 % 9 = 6) (hs : ∀ y : ℕ, step y ≠ 746) :
    ∃ m : ℕ, 0 < m ∧ m < 746 ∧ 3 ∣ m ∧ ¬ 9 ∣ m ∧ ∃ i j : ℕ, step^[i] 746 = step^[j] m :=
  absurd hr (by decide)
private theorem exists_747 (h3 : 300 < 747) (hr : 747 % 9 = 6) (hs : ∀ y : ℕ, step y ≠ 747) :
    ∃ m : ℕ, 0 < m ∧ m < 747 ∧ 3 ∣ m ∧ ¬ 9 ∣ m ∧ ∃ i j : ℕ, step^[i] 747 = step^[j] m :=
  absurd hr (by decide)
private theorem exists_748 (h3 : 300 < 748) (hr : 748 % 9 = 6) (hs : ∀ y : ℕ, step y ≠ 748) :
    ∃ m : ℕ, 0 < m ∧ m < 748 ∧ 3 ∣ m ∧ ¬ 9 ∣ m ∧ ∃ i j : ℕ, step^[i] 748 = step^[j] m :=
  absurd hr (by decide)
private theorem exists_749 (h3 : 300 < 749) (hr : 749 % 9 = 6) (hs : ∀ y : ℕ, step y ≠ 749) :
    ∃ m : ℕ, 0 < m ∧ m < 749 ∧ 3 ∣ m ∧ ¬ 9 ∣ m ∧ ∃ i j : ℕ, step^[i] 749 = step^[j] m :=
  absurd hr (by decide)
private theorem exists_750 (h3 : 300 < 750) (hr : 750 % 9 = 6) (hs : ∀ y : ℕ, step y ≠ 750) :
    ∃ m : ℕ, 0 < m ∧ m < 750 ∧ 3 ∣ m ∧ ¬ 9 ∣ m ∧ ∃ i j : ℕ, step^[i] 750 = step^[j] m :=
  absurd hr (by decide)

private theorem block_601_625 (n : ℕ) (hlo : 601 ≤ n) (hhi : n ≤ 625) (h0 : n % 9 = 6) (h1 : ∀ y : ℕ, step y ≠ n) :
    ∃ m : ℕ, 0 < m ∧ m < n ∧ 3 ∣ m ∧ ¬ 9 ∣ m ∧ ∃ i j : ℕ, step^[i] n = step^[j] m := by
  interval_cases n
  · exact exists_601 (by omega) h0 h1
  · exact exists_602 (by omega) h0 h1
  · exact exists_603 (by omega) h0 h1
  · exact exists_604 (by omega) h0 h1
  · exact exists_605 (by omega) h0 h1
  · exact exists_606 (by omega) h0 h1
  · exact exists_607 (by omega) h0 h1
  · exact exists_608 (by omega) h0 h1
  · exact exists_609 (by omega) h0 h1
  · exact exists_610 (by omega) h0 h1
  · exact exists_611 (by omega) h0 h1
  · exact exists_612 (by omega) h0 h1
  · exact exists_613 (by omega) h0 h1
  · exact exists_614 (by omega) h0 h1
  · exact exists_615 (by omega) h0 h1
  · exact exists_616 (by omega) h0 h1
  · exact exists_617 (by omega) h0 h1
  · exact exists_618 (by omega) h0 h1
  · exact exists_619 (by omega) h0 h1
  · exact exists_620 (by omega) h0 h1
  · exact exists_621 (by omega) h0 h1
  · exact exists_622 (by omega) h0 h1
  · exact exists_623 (by omega) h0 h1
  · exact exists_624 (by omega) h0 h1
  · exact exists_625 (by omega) h0 h1
private theorem block_626_650 (n : ℕ) (hlo : 626 ≤ n) (hhi : n ≤ 650) (h0 : n % 9 = 6) (h1 : ∀ y : ℕ, step y ≠ n) :
    ∃ m : ℕ, 0 < m ∧ m < n ∧ 3 ∣ m ∧ ¬ 9 ∣ m ∧ ∃ i j : ℕ, step^[i] n = step^[j] m := by
  interval_cases n
  · exact exists_626 (by omega) h0 h1
  · exact exists_627 (by omega) h0 h1
  · exact exists_628 (by omega) h0 h1
  · exact exists_629 (by omega) h0 h1
  · exact exists_630 (by omega) h0 h1
  · exact exists_631 (by omega) h0 h1
  · exact exists_632 (by omega) h0 h1
  · exact exists_633 (by omega) h0 h1
  · exact exists_634 (by omega) h0 h1
  · exact exists_635 (by omega) h0 h1
  · exact exists_636 (by omega) h0 h1
  · exact exists_637 (by omega) h0 h1
  · exact exists_638 (by omega) h0 h1
  · exact exists_639 (by omega) h0 h1
  · exact exists_640 (by omega) h0 h1
  · exact exists_641 (by omega) h0 h1
  · exact exists_642 (by omega) h0 h1
  · exact exists_643 (by omega) h0 h1
  · exact exists_644 (by omega) h0 h1
  · exact exists_645 (by omega) h0 h1
  · exact exists_646 (by omega) h0 h1
  · exact exists_647 (by omega) h0 h1
  · exact exists_648 (by omega) h0 h1
  · exact exists_649 (by omega) h0 h1
  · exact exists_650 (by omega) h0 h1
private theorem block_651_675 (n : ℕ) (hlo : 651 ≤ n) (hhi : n ≤ 675) (h0 : n % 9 = 6) (h1 : ∀ y : ℕ, step y ≠ n) :
    ∃ m : ℕ, 0 < m ∧ m < n ∧ 3 ∣ m ∧ ¬ 9 ∣ m ∧ ∃ i j : ℕ, step^[i] n = step^[j] m := by
  interval_cases n
  · exact exists_651 (by omega) h0 h1
  · exact exists_652 (by omega) h0 h1
  · exact exists_653 (by omega) h0 h1
  · exact exists_654 (by omega) h0 h1
  · exact exists_655 (by omega) h0 h1
  · exact exists_656 (by omega) h0 h1
  · exact exists_657 (by omega) h0 h1
  · exact exists_658 (by omega) h0 h1
  · exact exists_659 (by omega) h0 h1
  · exact exists_660 (by omega) h0 h1
  · exact exists_661 (by omega) h0 h1
  · exact exists_662 (by omega) h0 h1
  · exact exists_663 (by omega) h0 h1
  · exact exists_664 (by omega) h0 h1
  · exact exists_665 (by omega) h0 h1
  · exact exists_666 (by omega) h0 h1
  · exact exists_667 (by omega) h0 h1
  · exact exists_668 (by omega) h0 h1
  · exact exists_669 (by omega) h0 h1
  · exact exists_670 (by omega) h0 h1
  · exact exists_671 (by omega) h0 h1
  · exact exists_672 (by omega) h0 h1
  · exact exists_673 (by omega) h0 h1
  · exact exists_674 (by omega) h0 h1
  · exact exists_675 (by omega) h0 h1
private theorem block_676_700 (n : ℕ) (hlo : 676 ≤ n) (hhi : n ≤ 700) (h0 : n % 9 = 6) (h1 : ∀ y : ℕ, step y ≠ n) :
    ∃ m : ℕ, 0 < m ∧ m < n ∧ 3 ∣ m ∧ ¬ 9 ∣ m ∧ ∃ i j : ℕ, step^[i] n = step^[j] m := by
  interval_cases n
  · exact exists_676 (by omega) h0 h1
  · exact exists_677 (by omega) h0 h1
  · exact exists_678 (by omega) h0 h1
  · exact exists_679 (by omega) h0 h1
  · exact exists_680 (by omega) h0 h1
  · exact exists_681 (by omega) h0 h1
  · exact exists_682 (by omega) h0 h1
  · exact exists_683 (by omega) h0 h1
  · exact exists_684 (by omega) h0 h1
  · exact exists_685 (by omega) h0 h1
  · exact exists_686 (by omega) h0 h1
  · exact exists_687 (by omega) h0 h1
  · exact exists_688 (by omega) h0 h1
  · exact exists_689 (by omega) h0 h1
  · exact exists_690 (by omega) h0 h1
  · exact exists_691 (by omega) h0 h1
  · exact exists_692 (by omega) h0 h1
  · exact exists_693 (by omega) h0 h1
  · exact exists_694 (by omega) h0 h1
  · exact exists_695 (by omega) h0 h1
  · exact exists_696 (by omega) h0 h1
  · exact exists_697 (by omega) h0 h1
  · exact exists_698 (by omega) h0 h1
  · exact exists_699 (by omega) h0 h1
  · exact exists_700 (by omega) h0 h1
private theorem block_701_725 (n : ℕ) (hlo : 701 ≤ n) (hhi : n ≤ 725) (h0 : n % 9 = 6) (h1 : ∀ y : ℕ, step y ≠ n) :
    ∃ m : ℕ, 0 < m ∧ m < n ∧ 3 ∣ m ∧ ¬ 9 ∣ m ∧ ∃ i j : ℕ, step^[i] n = step^[j] m := by
  interval_cases n
  · exact exists_701 (by omega) h0 h1
  · exact exists_702 (by omega) h0 h1
  · exact exists_703 (by omega) h0 h1
  · exact exists_704 (by omega) h0 h1
  · exact exists_705 (by omega) h0 h1
  · exact exists_706 (by omega) h0 h1
  · exact exists_707 (by omega) h0 h1
  · exact exists_708 (by omega) h0 h1
  · exact exists_709 (by omega) h0 h1
  · exact exists_710 (by omega) h0 h1
  · exact exists_711 (by omega) h0 h1
  · exact exists_712 (by omega) h0 h1
  · exact exists_713 (by omega) h0 h1
  · exact exists_714 (by omega) h0 h1
  · exact exists_715 (by omega) h0 h1
  · exact exists_716 (by omega) h0 h1
  · exact exists_717 (by omega) h0 h1
  · exact exists_718 (by omega) h0 h1
  · exact exists_719 (by omega) h0 h1
  · exact exists_720 (by omega) h0 h1
  · exact exists_721 (by omega) h0 h1
  · exact exists_722 (by omega) h0 h1
  · exact exists_723 (by omega) h0 h1
  · exact exists_724 (by omega) h0 h1
  · exact exists_725 (by omega) h0 h1
private theorem block_726_750 (n : ℕ) (hlo : 726 ≤ n) (hhi : n ≤ 750) (h0 : n % 9 = 6) (h1 : ∀ y : ℕ, step y ≠ n) :
    ∃ m : ℕ, 0 < m ∧ m < n ∧ 3 ∣ m ∧ ¬ 9 ∣ m ∧ ∃ i j : ℕ, step^[i] n = step^[j] m := by
  interval_cases n
  · exact exists_726 (by omega) h0 h1
  · exact exists_727 (by omega) h0 h1
  · exact exists_728 (by omega) h0 h1
  · exact exists_729 (by omega) h0 h1
  · exact exists_730 (by omega) h0 h1
  · exact exists_731 (by omega) h0 h1
  · exact exists_732 (by omega) h0 h1
  · exact exists_733 (by omega) h0 h1
  · exact exists_734 (by omega) h0 h1
  · exact exists_735 (by omega) h0 h1
  · exact exists_736 (by omega) h0 h1
  · exact exists_737 (by omega) h0 h1
  · exact exists_738 (by omega) h0 h1
  · exact exists_739 (by omega) h0 h1
  · exact exists_740 (by omega) h0 h1
  · exact exists_741 (by omega) h0 h1
  · exact exists_742 (by omega) h0 h1
  · exact exists_743 (by omega) h0 h1
  · exact exists_744 (by omega) h0 h1
  · exact exists_745 (by omega) h0 h1
  · exact exists_746 (by omega) h0 h1
  · exact exists_747 (by omega) h0 h1
  · exact exists_748 (by omega) h0 h1
  · exact exists_749 (by omega) h0 h1
  · exact exists_750 (by omega) h0 h1

private theorem of_range (n : ℕ) (hlo : 601 ≤ n) (hN : n ≤ 750) (h0 : n % 9 = 6) (h1 : ∀ y : ℕ, step y ≠ n) :
    ∃ m : ℕ, 0 < m ∧ m < n ∧ 3 ∣ m ∧ ¬ 9 ∣ m ∧ ∃ i j : ℕ, step^[i] n = step^[j] m := by
  rcases Nat.lt_or_ge n 626 with h626 | h626
  · exact block_601_625 n hlo (Nat.lt_succ_iff.mp h626) h0 h1
  rcases Nat.lt_or_ge n 651 with h651 | h651
  · exact block_626_650 n h626 (Nat.lt_succ_iff.mp h651) h0 h1
  rcases Nat.lt_or_ge n 676 with h676 | h676
  · exact block_651_675 n h651 (Nat.lt_succ_iff.mp h676) h0 h1
  rcases Nat.lt_or_ge n 701 with h701 | h701
  · exact block_676_700 n h676 (Nat.lt_succ_iff.mp h701) h0 h1
  rcases Nat.lt_or_ge n 726 with h726 | h726
  · exact block_701_725 n h701 (Nat.lt_succ_iff.mp h726) h0 h1
  exact block_726_750 n h726 hN h0 h1

def H1 : Prop := ∀ n : ℕ, 600 < n → n ≤ 750 → n % 9 = 6 → (∀ y : ℕ, step y ≠ n) → ∃ m : ℕ, 0 < m ∧ m < n ∧ 3 ∣ m ∧ ¬ 9 ∣ m ∧ ∃ i j : ℕ, step^[i] n = step^[j] m

def H2 : Prop := ∀ n : ℕ, 750 < n → n % 9 = 6 → (∀ y : ℕ, step y ≠ n) → ∃ m : ℕ, 0 < m ∧ m < n ∧ 3 ∣ m ∧ ¬ 9 ∣ m ∧ ∃ i j : ℕ, step^[i] n = step^[j] m

theorem H1_holds : H1 := by
  intro n hlo hhi h0 h1
  have hl : 601 ≤ n := by omega
  exact of_range n hl hhi h0 h1

theorem main : H1 → H2 → OMA.R_oeis_a230107_R1_H2_R1_H3_R1_H2_R1.H2 := by
  intro h1 h2 n hlo a0 a1
  by_cases hle : n ≤ 750
  · exact h1 n hlo hle a0 a1
  · exact h2 n (by omega) a0 a1

end OMA.R_oeis_a230107_R1_H2_R1_H3_R1_H2_R1_H2_R1

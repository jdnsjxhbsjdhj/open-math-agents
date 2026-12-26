import OMAReductions.R_oeis_a195901_R1_H2_R1_H2_R1_H2_R1
import Mathlib

/-! Threshold split for H2 of oeis-a195901.R1.H2.R1.H2.R1.H2.R1 at n = 750 (cases in [601, 750]). -/

namespace OMA.R_oeis_a195901_R1_H2_R1_H2_R1_H2_R1_H2_R1

open OMA.S_oeis_a195901

private theorem exists_601 :
    ∃ k : ℕ, 1 ≤ k ∧ k < 601 ∧ Nat.Coprime k 601 ∧ (quots 601 k).foldr max 0 ≤ 5 := by
  refine ⟨105, by decide, by decide, by decide, by decide⟩
private theorem exists_602 :
    ∃ k : ℕ, 1 ≤ k ∧ k < 602 ∧ Nat.Coprime k 602 ∧ (quots 602 k).foldr max 0 ≤ 5 := by
  refine ⟨103, by decide, by decide, by decide, by decide⟩
private theorem exists_603 :
    ∃ k : ℕ, 1 ≤ k ∧ k < 603 ∧ Nat.Coprime k 603 ∧ (quots 603 k).foldr max 0 ≤ 5 := by
  refine ⟨106, by decide, by decide, by decide, by decide⟩
private theorem exists_604 :
    ∃ k : ℕ, 1 ≤ k ∧ k < 604 ∧ Nat.Coprime k 604 ∧ (quots 604 k).foldr max 0 ≤ 5 := by
  refine ⟨107, by decide, by decide, by decide, by decide⟩
private theorem exists_605 :
    ∃ k : ℕ, 1 ≤ k ∧ k < 605 ∧ Nat.Coprime k 605 ∧ (quots 605 k).foldr max 0 ≤ 5 := by
  refine ⟨106, by decide, by decide, by decide, by decide⟩
private theorem exists_606 :
    ∃ k : ℕ, 1 ≤ k ∧ k < 606 ∧ Nat.Coprime k 606 ∧ (quots 606 k).foldr max 0 ≤ 5 := by
  refine ⟨109, by decide, by decide, by decide, by decide⟩
private theorem exists_607 :
    ∃ k : ℕ, 1 ≤ k ∧ k < 607 ∧ Nat.Coprime k 607 ∧ (quots 607 k).foldr max 0 ≤ 5 := by
  refine ⟨105, by decide, by decide, by decide, by decide⟩
private theorem exists_608 :
    ∃ k : ℕ, 1 ≤ k ∧ k < 608 ∧ Nat.Coprime k 608 ∧ (quots 608 k).foldr max 0 ≤ 5 := by
  refine ⟨105, by decide, by decide, by decide, by decide⟩
private theorem exists_609 :
    ∃ k : ℕ, 1 ≤ k ∧ k < 609 ∧ Nat.Coprime k 609 ∧ (quots 609 k).foldr max 0 ≤ 5 := by
  refine ⟨109, by decide, by decide, by decide, by decide⟩
private theorem exists_610 :
    ∃ k : ℕ, 1 ≤ k ∧ k < 610 ∧ Nat.Coprime k 610 ∧ (quots 610 k).foldr max 0 ≤ 5 := by
  refine ⟨129, by decide, by decide, by decide, by decide⟩
private theorem exists_611 :
    ∃ k : ℕ, 1 ≤ k ∧ k < 611 ∧ Nat.Coprime k 611 ∧ (quots 611 k).foldr max 0 ≤ 5 := by
  refine ⟨107, by decide, by decide, by decide, by decide⟩
private theorem exists_612 :
    ∃ k : ℕ, 1 ≤ k ∧ k < 612 ∧ Nat.Coprime k 612 ∧ (quots 612 k).foldr max 0 ≤ 5 := by
  refine ⟨107, by decide, by decide, by decide, by decide⟩
private theorem exists_613 :
    ∃ k : ℕ, 1 ≤ k ∧ k < 613 ∧ Nat.Coprime k 613 ∧ (quots 613 k).foldr max 0 ≤ 5 := by
  refine ⟨105, by decide, by decide, by decide, by decide⟩
private theorem exists_614 :
    ∃ k : ℕ, 1 ≤ k ∧ k < 614 ∧ Nat.Coprime k 614 ∧ (quots 614 k).foldr max 0 ≤ 5 := by
  refine ⟨105, by decide, by decide, by decide, by decide⟩
private theorem exists_615 :
    ∃ k : ℕ, 1 ≤ k ∧ k < 615 ∧ Nat.Coprime k 615 ∧ (quots 615 k).foldr max 0 ≤ 5 := by
  refine ⟨113, by decide, by decide, by decide, by decide⟩
private theorem exists_616 :
    ∃ k : ℕ, 1 ≤ k ∧ k < 616 ∧ Nat.Coprime k 616 ∧ (quots 616 k).foldr max 0 ≤ 5 := by
  refine ⟨111, by decide, by decide, by decide, by decide⟩
private theorem exists_617 :
    ∃ k : ℕ, 1 ≤ k ∧ k < 617 ∧ Nat.Coprime k 617 ∧ (quots 617 k).foldr max 0 ≤ 5 := by
  refine ⟨106, by decide, by decide, by decide, by decide⟩
private theorem exists_618 :
    ∃ k : ℕ, 1 ≤ k ∧ k < 618 ∧ Nat.Coprime k 618 ∧ (quots 618 k).foldr max 0 ≤ 5 := by
  refine ⟨107, by decide, by decide, by decide, by decide⟩
private theorem exists_619 :
    ∃ k : ℕ, 1 ≤ k ∧ k < 619 ∧ Nat.Coprime k 619 ∧ (quots 619 k).foldr max 0 ≤ 5 := by
  refine ⟨106, by decide, by decide, by decide, by decide⟩
private theorem exists_620 :
    ∃ k : ℕ, 1 ≤ k ∧ k < 620 ∧ Nat.Coprime k 620 ∧ (quots 620 k).foldr max 0 ≤ 5 := by
  refine ⟨111, by decide, by decide, by decide, by decide⟩
private theorem exists_621 :
    ∃ k : ℕ, 1 ≤ k ∧ k < 621 ∧ Nat.Coprime k 621 ∧ (quots 621 k).foldr max 0 ≤ 5 := by
  refine ⟨109, by decide, by decide, by decide, by decide⟩
private theorem exists_622 :
    ∃ k : ℕ, 1 ≤ k ∧ k < 622 ∧ Nat.Coprime k 622 ∧ (quots 622 k).foldr max 0 ≤ 5 := by
  refine ⟨115, by decide, by decide, by decide, by decide⟩
private theorem exists_623 :
    ∃ k : ℕ, 1 ≤ k ∧ k < 623 ∧ Nat.Coprime k 623 ∧ (quots 623 k).foldr max 0 ≤ 5 := by
  refine ⟨107, by decide, by decide, by decide, by decide⟩
private theorem exists_624 :
    ∃ k : ℕ, 1 ≤ k ∧ k < 624 ∧ Nat.Coprime k 624 ∧ (quots 624 k).foldr max 0 ≤ 5 := by
  refine ⟨109, by decide, by decide, by decide, by decide⟩
private theorem exists_625 :
    ∃ k : ℕ, 1 ≤ k ∧ k < 625 ∧ Nat.Coprime k 625 ∧ (quots 625 k).foldr max 0 ≤ 5 := by
  refine ⟨107, by decide, by decide, by decide, by decide⟩
private theorem exists_626 :
    ∃ k : ℕ, 1 ≤ k ∧ k < 626 ∧ Nat.Coprime k 626 ∧ (quots 626 k).foldr max 0 ≤ 5 := by
  refine ⟨107, by decide, by decide, by decide, by decide⟩
private theorem exists_627 :
    ∃ k : ℕ, 1 ≤ k ∧ k < 627 ∧ Nat.Coprime k 627 ∧ (quots 627 k).foldr max 0 ≤ 5 := by
  refine ⟨113, by decide, by decide, by decide, by decide⟩
private theorem exists_628 :
    ∃ k : ℕ, 1 ≤ k ∧ k < 628 ∧ Nat.Coprime k 628 ∧ (quots 628 k).foldr max 0 ≤ 5 := by
  refine ⟨109, by decide, by decide, by decide, by decide⟩
private theorem exists_629 :
    ∃ k : ℕ, 1 ≤ k ∧ k < 629 ∧ Nat.Coprime k 629 ∧ (quots 629 k).foldr max 0 ≤ 5 := by
  refine ⟨109, by decide, by decide, by decide, by decide⟩
private theorem exists_630 :
    ∃ k : ℕ, 1 ≤ k ∧ k < 630 ∧ Nat.Coprime k 630 ∧ (quots 630 k).foldr max 0 ≤ 5 := by
  refine ⟨109, by decide, by decide, by decide, by decide⟩
private theorem exists_631 :
    ∃ k : ℕ, 1 ≤ k ∧ k < 631 ∧ Nat.Coprime k 631 ∧ (quots 631 k).foldr max 0 ≤ 5 := by
  refine ⟨108, by decide, by decide, by decide, by decide⟩
private theorem exists_632 :
    ∃ k : ℕ, 1 ≤ k ∧ k < 632 ∧ Nat.Coprime k 632 ∧ (quots 632 k).foldr max 0 ≤ 5 := by
  refine ⟨111, by decide, by decide, by decide, by decide⟩
private theorem exists_633 :
    ∃ k : ℕ, 1 ≤ k ∧ k < 633 ∧ Nat.Coprime k 633 ∧ (quots 633 k).foldr max 0 ≤ 5 := by
  refine ⟨109, by decide, by decide, by decide, by decide⟩
private theorem exists_634 :
    ∃ k : ℕ, 1 ≤ k ∧ k < 634 ∧ Nat.Coprime k 634 ∧ (quots 634 k).foldr max 0 ≤ 5 := by
  refine ⟨109, by decide, by decide, by decide, by decide⟩
private theorem exists_635 :
    ∃ k : ℕ, 1 ≤ k ∧ k < 635 ∧ Nat.Coprime k 635 ∧ (quots 635 k).foldr max 0 ≤ 5 := by
  refine ⟨109, by decide, by decide, by decide, by decide⟩
private theorem exists_636 :
    ∃ k : ℕ, 1 ≤ k ∧ k < 636 ∧ Nat.Coprime k 636 ∧ (quots 636 k).foldr max 0 ≤ 5 := by
  refine ⟨113, by decide, by decide, by decide, by decide⟩
private theorem exists_637 :
    ∃ k : ℕ, 1 ≤ k ∧ k < 637 ∧ Nat.Coprime k 637 ∧ (quots 637 k).foldr max 0 ≤ 5 := by
  refine ⟨109, by decide, by decide, by decide, by decide⟩
private theorem exists_638 :
    ∃ k : ℕ, 1 ≤ k ∧ k < 638 ∧ Nat.Coprime k 638 ∧ (quots 638 k).foldr max 0 ≤ 5 := by
  refine ⟨109, by decide, by decide, by decide, by decide⟩
private theorem exists_639 :
    ∃ k : ℕ, 1 ≤ k ∧ k < 639 ∧ Nat.Coprime k 639 ∧ (quots 639 k).foldr max 0 ≤ 5 := by
  refine ⟨110, by decide, by decide, by decide, by decide⟩
private theorem exists_640 :
    ∃ k : ℕ, 1 ≤ k ∧ k < 640 ∧ Nat.Coprime k 640 ∧ (quots 640 k).foldr max 0 ≤ 5 := by
  refine ⟨111, by decide, by decide, by decide, by decide⟩
private theorem exists_641 :
    ∃ k : ℕ, 1 ≤ k ∧ k < 641 ∧ Nat.Coprime k 641 ∧ (quots 641 k).foldr max 0 ≤ 5 := by
  refine ⟨110, by decide, by decide, by decide, by decide⟩
private theorem exists_642 :
    ∃ k : ℕ, 1 ≤ k ∧ k < 642 ∧ Nat.Coprime k 642 ∧ (quots 642 k).foldr max 0 ≤ 5 := by
  refine ⟨121, by decide, by decide, by decide, by decide⟩
private theorem exists_643 :
    ∃ k : ℕ, 1 ≤ k ∧ k < 643 ∧ Nat.Coprime k 643 ∧ (quots 643 k).foldr max 0 ≤ 5 := by
  refine ⟨111, by decide, by decide, by decide, by decide⟩
private theorem exists_644 :
    ∃ k : ℕ, 1 ≤ k ∧ k < 644 ∧ Nat.Coprime k 644 ∧ (quots 644 k).foldr max 0 ≤ 5 := by
  refine ⟨135, by decide, by decide, by decide, by decide⟩
private theorem exists_645 :
    ∃ k : ℕ, 1 ≤ k ∧ k < 645 ∧ Nat.Coprime k 645 ∧ (quots 645 k).foldr max 0 ≤ 5 := by
  refine ⟨113, by decide, by decide, by decide, by decide⟩
private theorem exists_646 :
    ∃ k : ℕ, 1 ≤ k ∧ k < 646 ∧ Nat.Coprime k 646 ∧ (quots 646 k).foldr max 0 ≤ 5 := by
  refine ⟨111, by decide, by decide, by decide, by decide⟩
private theorem exists_647 :
    ∃ k : ℕ, 1 ≤ k ∧ k < 647 ∧ Nat.Coprime k 647 ∧ (quots 647 k).foldr max 0 ≤ 5 := by
  refine ⟨111, by decide, by decide, by decide, by decide⟩
private theorem exists_648 :
    ∃ k : ℕ, 1 ≤ k ∧ k < 648 ∧ Nat.Coprime k 648 ∧ (quots 648 k).foldr max 0 ≤ 5 := by
  refine ⟨113, by decide, by decide, by decide, by decide⟩
private theorem exists_649 :
    ∃ k : ℕ, 1 ≤ k ∧ k < 649 ∧ Nat.Coprime k 649 ∧ (quots 649 k).foldr max 0 ≤ 5 := by
  refine ⟨117, by decide, by decide, by decide, by decide⟩
private theorem exists_650 :
    ∃ k : ℕ, 1 ≤ k ∧ k < 650 ∧ Nat.Coprime k 650 ∧ (quots 650 k).foldr max 0 ≤ 5 := by
  refine ⟨121, by decide, by decide, by decide, by decide⟩
private theorem exists_651 :
    ∃ k : ℕ, 1 ≤ k ∧ k < 651 ∧ Nat.Coprime k 651 ∧ (quots 651 k).foldr max 0 ≤ 5 := by
  refine ⟨113, by decide, by decide, by decide, by decide⟩
private theorem exists_652 :
    ∃ k : ℕ, 1 ≤ k ∧ k < 652 ∧ Nat.Coprime k 652 ∧ (quots 652 k).foldr max 0 ≤ 5 := by
  refine ⟨125, by decide, by decide, by decide, by decide⟩
private theorem exists_653 :
    ∃ k : ℕ, 1 ≤ k ∧ k < 653 ∧ Nat.Coprime k 653 ∧ (quots 653 k).foldr max 0 ≤ 5 := by
  refine ⟨116, by decide, by decide, by decide, by decide⟩
private theorem exists_654 :
    ∃ k : ℕ, 1 ≤ k ∧ k < 654 ∧ Nat.Coprime k 654 ∧ (quots 654 k).foldr max 0 ≤ 5 := by
  refine ⟨113, by decide, by decide, by decide, by decide⟩
private theorem exists_655 :
    ∃ k : ℕ, 1 ≤ k ∧ k < 655 ∧ Nat.Coprime k 655 ∧ (quots 655 k).foldr max 0 ≤ 5 := by
  refine ⟨112, by decide, by decide, by decide, by decide⟩
private theorem exists_656 :
    ∃ k : ℕ, 1 ≤ k ∧ k < 656 ∧ Nat.Coprime k 656 ∧ (quots 656 k).foldr max 0 ≤ 5 := by
  refine ⟨115, by decide, by decide, by decide, by decide⟩
private theorem exists_657 :
    ∃ k : ℕ, 1 ≤ k ∧ k < 657 ∧ Nat.Coprime k 657 ∧ (quots 657 k).foldr max 0 ≤ 5 := by
  refine ⟨113, by decide, by decide, by decide, by decide⟩
private theorem exists_658 :
    ∃ k : ℕ, 1 ≤ k ∧ k < 658 ∧ Nat.Coprime k 658 ∧ (quots 658 k).foldr max 0 ≤ 5 := by
  refine ⟨125, by decide, by decide, by decide, by decide⟩
private theorem exists_659 :
    ∃ k : ℕ, 1 ≤ k ∧ k < 659 ∧ Nat.Coprime k 659 ∧ (quots 659 k).foldr max 0 ≤ 5 := by
  refine ⟨114, by decide, by decide, by decide, by decide⟩
private theorem exists_660 :
    ∃ k : ℕ, 1 ≤ k ∧ k < 660 ∧ Nat.Coprime k 660 ∧ (quots 660 k).foldr max 0 ≤ 5 := by
  refine ⟨113, by decide, by decide, by decide, by decide⟩
private theorem exists_661 :
    ∃ k : ℕ, 1 ≤ k ∧ k < 661 ∧ Nat.Coprime k 661 ∧ (quots 661 k).foldr max 0 ≤ 5 := by
  refine ⟨113, by decide, by decide, by decide, by decide⟩
private theorem exists_662 :
    ∃ k : ℕ, 1 ≤ k ∧ k < 662 ∧ Nat.Coprime k 662 ∧ (quots 662 k).foldr max 0 ≤ 5 := by
  refine ⟨123, by decide, by decide, by decide, by decide⟩
private theorem exists_663 :
    ∃ k : ℕ, 1 ≤ k ∧ k < 663 ∧ Nat.Coprime k 663 ∧ (quots 663 k).foldr max 0 ≤ 5 := by
  refine ⟨118, by decide, by decide, by decide, by decide⟩
private theorem exists_664 :
    ∃ k : ℕ, 1 ≤ k ∧ k < 664 ∧ Nat.Coprime k 664 ∧ (quots 664 k).foldr max 0 ≤ 5 := by
  refine ⟨115, by decide, by decide, by decide, by decide⟩
private theorem exists_665 :
    ∃ k : ℕ, 1 ≤ k ∧ k < 665 ∧ Nat.Coprime k 665 ∧ (quots 665 k).foldr max 0 ≤ 5 := by
  refine ⟨122, by decide, by decide, by decide, by decide⟩
private theorem exists_666 :
    ∃ k : ℕ, 1 ≤ k ∧ k < 666 ∧ Nat.Coprime k 666 ∧ (quots 666 k).foldr max 0 ≤ 5 := by
  refine ⟨115, by decide, by decide, by decide, by decide⟩
private theorem exists_667 :
    ∃ k : ℕ, 1 ≤ k ∧ k < 667 ∧ Nat.Coprime k 667 ∧ (quots 667 k).foldr max 0 ≤ 5 := by
  refine ⟨114, by decide, by decide, by decide, by decide⟩
private theorem exists_668 :
    ∃ k : ℕ, 1 ≤ k ∧ k < 668 ∧ Nat.Coprime k 668 ∧ (quots 668 k).foldr max 0 ≤ 5 := by
  refine ⟨115, by decide, by decide, by decide, by decide⟩
private theorem exists_669 :
    ∃ k : ℕ, 1 ≤ k ∧ k < 669 ∧ Nat.Coprime k 669 ∧ (quots 669 k).foldr max 0 ≤ 5 := by
  refine ⟨116, by decide, by decide, by decide, by decide⟩
private theorem exists_670 :
    ∃ k : ℕ, 1 ≤ k ∧ k < 670 ∧ Nat.Coprime k 670 ∧ (quots 670 k).foldr max 0 ≤ 5 := by
  refine ⟨119, by decide, by decide, by decide, by decide⟩
private theorem exists_671 :
    ∃ k : ℕ, 1 ≤ k ∧ k < 671 ∧ Nat.Coprime k 671 ∧ (quots 671 k).foldr max 0 ≤ 5 := by
  refine ⟨116, by decide, by decide, by decide, by decide⟩
private theorem exists_672 :
    ∃ k : ℕ, 1 ≤ k ∧ k < 672 ∧ Nat.Coprime k 672 ∧ (quots 672 k).foldr max 0 ≤ 5 := by
  refine ⟨115, by decide, by decide, by decide, by decide⟩
private theorem exists_673 :
    ∃ k : ℕ, 1 ≤ k ∧ k < 673 ∧ Nat.Coprime k 673 ∧ (quots 673 k).foldr max 0 ≤ 5 := by
  refine ⟨115, by decide, by decide, by decide, by decide⟩
private theorem exists_674 :
    ∃ k : ℕ, 1 ≤ k ∧ k < 674 ∧ Nat.Coprime k 674 ∧ (quots 674 k).foldr max 0 ≤ 5 := by
  refine ⟨117, by decide, by decide, by decide, by decide⟩
private theorem exists_675 :
    ∃ k : ℕ, 1 ≤ k ∧ k < 675 ∧ Nat.Coprime k 675 ∧ (quots 675 k).foldr max 0 ≤ 5 := by
  refine ⟨118, by decide, by decide, by decide, by decide⟩
private theorem exists_676 :
    ∃ k : ℕ, 1 ≤ k ∧ k < 676 ∧ Nat.Coprime k 676 ∧ (quots 676 k).foldr max 0 ≤ 5 := by
  refine ⟨121, by decide, by decide, by decide, by decide⟩
private theorem exists_677 :
    ∃ k : ℕ, 1 ≤ k ∧ k < 677 ∧ Nat.Coprime k 677 ∧ (quots 677 k).foldr max 0 ≤ 5 := by
  refine ⟨119, by decide, by decide, by decide, by decide⟩
private theorem exists_678 :
    ∃ k : ℕ, 1 ≤ k ∧ k < 678 ∧ Nat.Coprime k 678 ∧ (quots 678 k).foldr max 0 ≤ 5 := by
  refine ⟨119, by decide, by decide, by decide, by decide⟩
private theorem exists_679 :
    ∃ k : ℕ, 1 ≤ k ∧ k < 679 ∧ Nat.Coprime k 679 ∧ (quots 679 k).foldr max 0 ≤ 5 := by
  refine ⟨116, by decide, by decide, by decide, by decide⟩
private theorem exists_680 :
    ∃ k : ℕ, 1 ≤ k ∧ k < 680 ∧ Nat.Coprime k 680 ∧ (quots 680 k).foldr max 0 ≤ 5 := by
  refine ⟨121, by decide, by decide, by decide, by decide⟩
private theorem exists_681 :
    ∃ k : ℕ, 1 ≤ k ∧ k < 681 ∧ Nat.Coprime k 681 ∧ (quots 681 k).foldr max 0 ≤ 5 := by
  refine ⟨118, by decide, by decide, by decide, by decide⟩
private theorem exists_682 :
    ∃ k : ℕ, 1 ≤ k ∧ k < 682 ∧ Nat.Coprime k 682 ∧ (quots 682 k).foldr max 0 ≤ 5 := by
  refine ⟨117, by decide, by decide, by decide, by decide⟩
private theorem exists_683 :
    ∃ k : ℕ, 1 ≤ k ∧ k < 683 ∧ Nat.Coprime k 683 ∧ (quots 683 k).foldr max 0 ≤ 5 := by
  refine ⟨118, by decide, by decide, by decide, by decide⟩
private theorem exists_684 :
    ∃ k : ℕ, 1 ≤ k ∧ k < 684 ∧ Nat.Coprime k 684 ∧ (quots 684 k).foldr max 0 ≤ 5 := by
  refine ⟨127, by decide, by decide, by decide, by decide⟩
private theorem exists_685 :
    ∃ k : ℕ, 1 ≤ k ∧ k < 685 ∧ Nat.Coprime k 685 ∧ (quots 685 k).foldr max 0 ≤ 5 := by
  refine ⟨126, by decide, by decide, by decide, by decide⟩
private theorem exists_686 :
    ∃ k : ℕ, 1 ≤ k ∧ k < 686 ∧ Nat.Coprime k 686 ∧ (quots 686 k).foldr max 0 ≤ 5 := by
  refine ⟨123, by decide, by decide, by decide, by decide⟩
private theorem exists_687 :
    ∃ k : ℕ, 1 ≤ k ∧ k < 687 ∧ Nat.Coprime k 687 ∧ (quots 687 k).foldr max 0 ≤ 5 := by
  refine ⟨118, by decide, by decide, by decide, by decide⟩
private theorem exists_688 :
    ∃ k : ℕ, 1 ≤ k ∧ k < 688 ∧ Nat.Coprime k 688 ∧ (quots 688 k).foldr max 0 ≤ 5 := by
  refine ⟨119, by decide, by decide, by decide, by decide⟩
private theorem exists_689 :
    ∃ k : ℕ, 1 ≤ k ∧ k < 689 ∧ Nat.Coprime k 689 ∧ (quots 689 k).foldr max 0 ≤ 5 := by
  refine ⟨118, by decide, by decide, by decide, by decide⟩
private theorem exists_690 :
    ∃ k : ℕ, 1 ≤ k ∧ k < 690 ∧ Nat.Coprime k 690 ∧ (quots 690 k).foldr max 0 ≤ 5 := by
  refine ⟨121, by decide, by decide, by decide, by decide⟩
private theorem exists_691 :
    ∃ k : ℕ, 1 ≤ k ∧ k < 691 ∧ Nat.Coprime k 691 ∧ (quots 691 k).foldr max 0 ≤ 5 := by
  refine ⟨119, by decide, by decide, by decide, by decide⟩
private theorem exists_692 :
    ∃ k : ℕ, 1 ≤ k ∧ k < 692 ∧ Nat.Coprime k 692 ∧ (quots 692 k).foldr max 0 ≤ 5 := by
  refine ⟨119, by decide, by decide, by decide, by decide⟩
private theorem exists_693 :
    ∃ k : ℕ, 1 ≤ k ∧ k < 693 ∧ Nat.Coprime k 693 ∧ (quots 693 k).foldr max 0 ≤ 5 := by
  refine ⟨125, by decide, by decide, by decide, by decide⟩
private theorem exists_694 :
    ∃ k : ℕ, 1 ≤ k ∧ k < 694 ∧ Nat.Coprime k 694 ∧ (quots 694 k).foldr max 0 ≤ 5 := by
  refine ⟨121, by decide, by decide, by decide, by decide⟩
private theorem exists_695 :
    ∃ k : ℕ, 1 ≤ k ∧ k < 695 ∧ Nat.Coprime k 695 ∧ (quots 695 k).foldr max 0 ≤ 5 := by
  refine ⟨119, by decide, by decide, by decide, by decide⟩
private theorem exists_696 :
    ∃ k : ℕ, 1 ≤ k ∧ k < 696 ∧ Nat.Coprime k 696 ∧ (quots 696 k).foldr max 0 ≤ 5 := by
  refine ⟨119, by decide, by decide, by decide, by decide⟩
private theorem exists_697 :
    ∃ k : ℕ, 1 ≤ k ∧ k < 697 ∧ Nat.Coprime k 697 ∧ (quots 697 k).foldr max 0 ≤ 5 := by
  refine ⟨120, by decide, by decide, by decide, by decide⟩
private theorem exists_698 :
    ∃ k : ℕ, 1 ≤ k ∧ k < 698 ∧ Nat.Coprime k 698 ∧ (quots 698 k).foldr max 0 ≤ 5 := by
  refine ⟨129, by decide, by decide, by decide, by decide⟩
private theorem exists_699 :
    ∃ k : ℕ, 1 ≤ k ∧ k < 699 ∧ Nat.Coprime k 699 ∧ (quots 699 k).foldr max 0 ≤ 5 := by
  refine ⟨122, by decide, by decide, by decide, by decide⟩
private theorem exists_700 :
    ∃ k : ℕ, 1 ≤ k ∧ k < 700 ∧ Nat.Coprime k 700 ∧ (quots 700 k).foldr max 0 ≤ 5 := by
  refine ⟨123, by decide, by decide, by decide, by decide⟩
private theorem exists_701 :
    ∃ k : ℕ, 1 ≤ k ∧ k < 701 ∧ Nat.Coprime k 701 ∧ (quots 701 k).foldr max 0 ≤ 5 := by
  refine ⟨121, by decide, by decide, by decide, by decide⟩
private theorem exists_702 :
    ∃ k : ℕ, 1 ≤ k ∧ k < 702 ∧ Nat.Coprime k 702 ∧ (quots 702 k).foldr max 0 ≤ 5 := by
  refine ⟨131, by decide, by decide, by decide, by decide⟩
private theorem exists_703 :
    ∃ k : ℕ, 1 ≤ k ∧ k < 703 ∧ Nat.Coprime k 703 ∧ (quots 703 k).foldr max 0 ≤ 5 := by
  refine ⟨121, by decide, by decide, by decide, by decide⟩
private theorem exists_704 :
    ∃ k : ℕ, 1 ≤ k ∧ k < 704 ∧ Nat.Coprime k 704 ∧ (quots 704 k).foldr max 0 ≤ 5 := by
  refine ⟨123, by decide, by decide, by decide, by decide⟩
private theorem exists_705 :
    ∃ k : ℕ, 1 ≤ k ∧ k < 705 ∧ Nat.Coprime k 705 ∧ (quots 705 k).foldr max 0 ≤ 5 := by
  refine ⟨121, by decide, by decide, by decide, by decide⟩
private theorem exists_706 :
    ∃ k : ℕ, 1 ≤ k ∧ k < 706 ∧ Nat.Coprime k 706 ∧ (quots 706 k).foldr max 0 ≤ 5 := by
  refine ⟨123, by decide, by decide, by decide, by decide⟩
private theorem exists_707 :
    ∃ k : ℕ, 1 ≤ k ∧ k < 707 ∧ Nat.Coprime k 707 ∧ (quots 707 k).foldr max 0 ≤ 5 := by
  refine ⟨121, by decide, by decide, by decide, by decide⟩
private theorem exists_708 :
    ∃ k : ℕ, 1 ≤ k ∧ k < 708 ∧ Nat.Coprime k 708 ∧ (quots 708 k).foldr max 0 ≤ 5 := by
  refine ⟨121, by decide, by decide, by decide, by decide⟩
private theorem exists_709 :
    ∃ k : ℕ, 1 ≤ k ∧ k < 709 ∧ Nat.Coprime k 709 ∧ (quots 709 k).foldr max 0 ≤ 5 := by
  refine ⟨122, by decide, by decide, by decide, by decide⟩
private theorem exists_710 :
    ∃ k : ℕ, 1 ≤ k ∧ k < 710 ∧ Nat.Coprime k 710 ∧ (quots 710 k).foldr max 0 ≤ 5 := by
  refine ⟨123, by decide, by decide, by decide, by decide⟩
private theorem exists_711 :
    ∃ k : ℕ, 1 ≤ k ∧ k < 711 ∧ Nat.Coprime k 711 ∧ (quots 711 k).foldr max 0 ≤ 5 := by
  refine ⟨122, by decide, by decide, by decide, by decide⟩
private theorem exists_712 :
    ∃ k : ℕ, 1 ≤ k ∧ k < 712 ∧ Nat.Coprime k 712 ∧ (quots 712 k).foldr max 0 ≤ 5 := by
  refine ⟨123, by decide, by decide, by decide, by decide⟩
private theorem exists_713 :
    ∃ k : ℕ, 1 ≤ k ∧ k < 713 ∧ Nat.Coprime k 713 ∧ (quots 713 k).foldr max 0 ≤ 5 := by
  refine ⟨122, by decide, by decide, by decide, by decide⟩
private theorem exists_714 :
    ∃ k : ℕ, 1 ≤ k ∧ k < 714 ∧ Nat.Coprime k 714 ∧ (quots 714 k).foldr max 0 ≤ 5 := by
  refine ⟨127, by decide, by decide, by decide, by decide⟩
private theorem exists_715 :
    ∃ k : ℕ, 1 ≤ k ∧ k < 715 ∧ Nat.Coprime k 715 ∧ (quots 715 k).foldr max 0 ≤ 5 := by
  refine ⟨124, by decide, by decide, by decide, by decide⟩
private theorem exists_716 :
    ∃ k : ℕ, 1 ≤ k ∧ k < 716 ∧ Nat.Coprime k 716 ∧ (quots 716 k).foldr max 0 ≤ 5 := by
  refine ⟨123, by decide, by decide, by decide, by decide⟩
private theorem exists_717 :
    ∃ k : ℕ, 1 ≤ k ∧ k < 717 ∧ Nat.Coprime k 717 ∧ (quots 717 k).foldr max 0 ≤ 5 := by
  refine ⟨124, by decide, by decide, by decide, by decide⟩
private theorem exists_718 :
    ∃ k : ℕ, 1 ≤ k ∧ k < 718 ∧ Nat.Coprime k 718 ∧ (quots 718 k).foldr max 0 ≤ 5 := by
  refine ⟨129, by decide, by decide, by decide, by decide⟩
private theorem exists_719 :
    ∃ k : ℕ, 1 ≤ k ∧ k < 719 ∧ Nat.Coprime k 719 ∧ (quots 719 k).foldr max 0 ≤ 5 := by
  refine ⟨128, by decide, by decide, by decide, by decide⟩
private theorem exists_720 :
    ∃ k : ℕ, 1 ≤ k ∧ k < 720 ∧ Nat.Coprime k 720 ∧ (quots 720 k).foldr max 0 ≤ 5 := by
  refine ⟨133, by decide, by decide, by decide, by decide⟩
private theorem exists_721 :
    ∃ k : ℕ, 1 ≤ k ∧ k < 721 ∧ Nat.Coprime k 721 ∧ (quots 721 k).foldr max 0 ≤ 5 := by
  refine ⟨124, by decide, by decide, by decide, by decide⟩
private theorem exists_722 :
    ∃ k : ℕ, 1 ≤ k ∧ k < 722 ∧ Nat.Coprime k 722 ∧ (quots 722 k).foldr max 0 ≤ 5 := by
  refine ⟨127, by decide, by decide, by decide, by decide⟩
private theorem exists_723 :
    ∃ k : ℕ, 1 ≤ k ∧ k < 723 ∧ Nat.Coprime k 723 ∧ (quots 723 k).foldr max 0 ≤ 5 := by
  refine ⟨125, by decide, by decide, by decide, by decide⟩
private theorem exists_724 :
    ∃ k : ℕ, 1 ≤ k ∧ k < 724 ∧ Nat.Coprime k 724 ∧ (quots 724 k).foldr max 0 ≤ 5 := by
  refine ⟨125, by decide, by decide, by decide, by decide⟩
private theorem exists_725 :
    ∃ k : ℕ, 1 ≤ k ∧ k < 725 ∧ Nat.Coprime k 725 ∧ (quots 725 k).foldr max 0 ≤ 5 := by
  refine ⟨127, by decide, by decide, by decide, by decide⟩
private theorem exists_726 :
    ∃ k : ℕ, 1 ≤ k ∧ k < 726 ∧ Nat.Coprime k 726 ∧ (quots 726 k).foldr max 0 ≤ 5 := by
  refine ⟨125, by decide, by decide, by decide, by decide⟩
private theorem exists_727 :
    ∃ k : ℕ, 1 ≤ k ∧ k < 727 ∧ Nat.Coprime k 727 ∧ (quots 727 k).foldr max 0 ≤ 5 := by
  refine ⟨125, by decide, by decide, by decide, by decide⟩
private theorem exists_728 :
    ∃ k : ℕ, 1 ≤ k ∧ k < 728 ∧ Nat.Coprime k 728 ∧ (quots 728 k).foldr max 0 ≤ 5 := by
  refine ⟨127, by decide, by decide, by decide, by decide⟩
private theorem exists_729 :
    ∃ k : ℕ, 1 ≤ k ∧ k < 729 ∧ Nat.Coprime k 729 ∧ (quots 729 k).foldr max 0 ≤ 5 := by
  refine ⟨127, by decide, by decide, by decide, by decide⟩
private theorem exists_730 :
    ∃ k : ℕ, 1 ≤ k ∧ k < 730 ∧ Nat.Coprime k 730 ∧ (quots 730 k).foldr max 0 ≤ 5 := by
  refine ⟨141, by decide, by decide, by decide, by decide⟩
private theorem exists_731 :
    ∃ k : ℕ, 1 ≤ k ∧ k < 731 ∧ Nat.Coprime k 731 ∧ (quots 731 k).foldr max 0 ≤ 5 := by
  refine ⟨125, by decide, by decide, by decide, by decide⟩
private theorem exists_732 :
    ∃ k : ℕ, 1 ≤ k ∧ k < 732 ∧ Nat.Coprime k 732 ∧ (quots 732 k).foldr max 0 ≤ 5 := by
  refine ⟨127, by decide, by decide, by decide, by decide⟩
private theorem exists_733 :
    ∃ k : ℕ, 1 ≤ k ∧ k < 733 ∧ Nat.Coprime k 733 ∧ (quots 733 k).foldr max 0 ≤ 5 := by
  refine ⟨127, by decide, by decide, by decide, by decide⟩
private theorem exists_734 :
    ∃ k : ℕ, 1 ≤ k ∧ k < 734 ∧ Nat.Coprime k 734 ∧ (quots 734 k).foldr max 0 ≤ 5 := by
  refine ⟨129, by decide, by decide, by decide, by decide⟩
private theorem exists_735 :
    ∃ k : ℕ, 1 ≤ k ∧ k < 735 ∧ Nat.Coprime k 735 ∧ (quots 735 k).foldr max 0 ≤ 5 := by
  refine ⟨127, by decide, by decide, by decide, by decide⟩
private theorem exists_736 :
    ∃ k : ℕ, 1 ≤ k ∧ k < 736 ∧ Nat.Coprime k 736 ∧ (quots 736 k).foldr max 0 ≤ 5 := by
  refine ⟨131, by decide, by decide, by decide, by decide⟩
private theorem exists_737 :
    ∃ k : ℕ, 1 ≤ k ∧ k < 737 ∧ Nat.Coprime k 737 ∧ (quots 737 k).foldr max 0 ≤ 5 := by
  refine ⟨126, by decide, by decide, by decide, by decide⟩
private theorem exists_738 :
    ∃ k : ℕ, 1 ≤ k ∧ k < 738 ∧ Nat.Coprime k 738 ∧ (quots 738 k).foldr max 0 ≤ 5 := by
  refine ⟨127, by decide, by decide, by decide, by decide⟩
private theorem exists_739 :
    ∃ k : ℕ, 1 ≤ k ∧ k < 739 ∧ Nat.Coprime k 739 ∧ (quots 739 k).foldr max 0 ≤ 5 := by
  refine ⟨128, by decide, by decide, by decide, by decide⟩
private theorem exists_740 :
    ∃ k : ℕ, 1 ≤ k ∧ k < 740 ∧ Nat.Coprime k 740 ∧ (quots 740 k).foldr max 0 ≤ 5 := by
  refine ⟨127, by decide, by decide, by decide, by decide⟩
private theorem exists_741 :
    ∃ k : ℕ, 1 ≤ k ∧ k < 741 ∧ Nat.Coprime k 741 ∧ (quots 741 k).foldr max 0 ≤ 5 := by
  refine ⟨136, by decide, by decide, by decide, by decide⟩
private theorem exists_742 :
    ∃ k : ℕ, 1 ≤ k ∧ k < 742 ∧ Nat.Coprime k 742 ∧ (quots 742 k).foldr max 0 ≤ 5 := by
  refine ⟨141, by decide, by decide, by decide, by decide⟩
private theorem exists_743 :
    ∃ k : ℕ, 1 ≤ k ∧ k < 743 ∧ Nat.Coprime k 743 ∧ (quots 743 k).foldr max 0 ≤ 5 := by
  refine ⟨132, by decide, by decide, by decide, by decide⟩
private theorem exists_744 :
    ∃ k : ℕ, 1 ≤ k ∧ k < 744 ∧ Nat.Coprime k 744 ∧ (quots 744 k).foldr max 0 ≤ 5 := by
  refine ⟨161, by decide, by decide, by decide, by decide⟩
private theorem exists_745 :
    ∃ k : ℕ, 1 ≤ k ∧ k < 745 ∧ Nat.Coprime k 745 ∧ (quots 745 k).foldr max 0 ≤ 5 := by
  refine ⟨128, by decide, by decide, by decide, by decide⟩
private theorem exists_746 :
    ∃ k : ℕ, 1 ≤ k ∧ k < 746 ∧ Nat.Coprime k 746 ∧ (quots 746 k).foldr max 0 ≤ 5 := by
  refine ⟨129, by decide, by decide, by decide, by decide⟩
private theorem exists_747 :
    ∃ k : ℕ, 1 ≤ k ∧ k < 747 ∧ Nat.Coprime k 747 ∧ (quots 747 k).foldr max 0 ≤ 5 := by
  refine ⟨131, by decide, by decide, by decide, by decide⟩
private theorem exists_748 :
    ∃ k : ℕ, 1 ≤ k ∧ k < 748 ∧ Nat.Coprime k 748 ∧ (quots 748 k).foldr max 0 ≤ 5 := by
  refine ⟨131, by decide, by decide, by decide, by decide⟩
private theorem exists_749 :
    ∃ k : ℕ, 1 ≤ k ∧ k < 749 ∧ Nat.Coprime k 749 ∧ (quots 749 k).foldr max 0 ≤ 5 := by
  refine ⟨128, by decide, by decide, by decide, by decide⟩
private theorem exists_750 :
    ∃ k : ℕ, 1 ≤ k ∧ k < 750 ∧ Nat.Coprime k 750 ∧ (quots 750 k).foldr max 0 ≤ 5 := by
  refine ⟨131, by decide, by decide, by decide, by decide⟩

private theorem block_601_625 (n : ℕ) (hlo : 601 ≤ n) (hhi : n ≤ 625) :
    ∃ k : ℕ, 1 ≤ k ∧ k < n ∧ Nat.Coprime k n ∧ (quots n k).foldr max 0 ≤ 5 := by
  interval_cases n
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
  · exact exists_621
  · exact exists_622
  · exact exists_623
  · exact exists_624
  · exact exists_625
private theorem block_626_650 (n : ℕ) (hlo : 626 ≤ n) (hhi : n ≤ 650) :
    ∃ k : ℕ, 1 ≤ k ∧ k < n ∧ Nat.Coprime k n ∧ (quots n k).foldr max 0 ≤ 5 := by
  interval_cases n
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
  · exact exists_646
  · exact exists_647
  · exact exists_648
  · exact exists_649
  · exact exists_650
private theorem block_651_675 (n : ℕ) (hlo : 651 ≤ n) (hhi : n ≤ 675) :
    ∃ k : ℕ, 1 ≤ k ∧ k < n ∧ Nat.Coprime k n ∧ (quots n k).foldr max 0 ≤ 5 := by
  interval_cases n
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
  · exact exists_671
  · exact exists_672
  · exact exists_673
  · exact exists_674
  · exact exists_675
private theorem block_676_700 (n : ℕ) (hlo : 676 ≤ n) (hhi : n ≤ 700) :
    ∃ k : ℕ, 1 ≤ k ∧ k < n ∧ Nat.Coprime k n ∧ (quots n k).foldr max 0 ≤ 5 := by
  interval_cases n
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
  · exact exists_696
  · exact exists_697
  · exact exists_698
  · exact exists_699
  · exact exists_700
private theorem block_701_725 (n : ℕ) (hlo : 701 ≤ n) (hhi : n ≤ 725) :
    ∃ k : ℕ, 1 ≤ k ∧ k < n ∧ Nat.Coprime k n ∧ (quots n k).foldr max 0 ≤ 5 := by
  interval_cases n
  · exact exists_701
  · exact exists_702
  · exact exists_703
  · exact exists_704
  · exact exists_705
  · exact exists_706
  · exact exists_707
  · exact exists_708
  · exact exists_709
  · exact exists_710
  · exact exists_711
  · exact exists_712
  · exact exists_713
  · exact exists_714
  · exact exists_715
  · exact exists_716
  · exact exists_717
  · exact exists_718
  · exact exists_719
  · exact exists_720
  · exact exists_721
  · exact exists_722
  · exact exists_723
  · exact exists_724
  · exact exists_725
private theorem block_726_750 (n : ℕ) (hlo : 726 ≤ n) (hhi : n ≤ 750) :
    ∃ k : ℕ, 1 ≤ k ∧ k < n ∧ Nat.Coprime k n ∧ (quots n k).foldr max 0 ≤ 5 := by
  interval_cases n
  · exact exists_726
  · exact exists_727
  · exact exists_728
  · exact exists_729
  · exact exists_730
  · exact exists_731
  · exact exists_732
  · exact exists_733
  · exact exists_734
  · exact exists_735
  · exact exists_736
  · exact exists_737
  · exact exists_738
  · exact exists_739
  · exact exists_740
  · exact exists_741
  · exact exists_742
  · exact exists_743
  · exact exists_744
  · exact exists_745
  · exact exists_746
  · exact exists_747
  · exact exists_748
  · exact exists_749
  · exact exists_750

private theorem of_range (n : ℕ) (hlo : 601 ≤ n) (hN : n ≤ 750) :
    ∃ k : ℕ, 1 ≤ k ∧ k < n ∧ Nat.Coprime k n ∧ (quots n k).foldr max 0 ≤ 5 := by
  rcases Nat.lt_or_ge n 626 with h626 | h626
  · exact block_601_625 n hlo (Nat.lt_succ_iff.mp h626)
  rcases Nat.lt_or_ge n 651 with h651 | h651
  · exact block_626_650 n h626 (Nat.lt_succ_iff.mp h651)
  rcases Nat.lt_or_ge n 676 with h676 | h676
  · exact block_651_675 n h651 (Nat.lt_succ_iff.mp h676)
  rcases Nat.lt_or_ge n 701 with h701 | h701
  · exact block_676_700 n h676 (Nat.lt_succ_iff.mp h701)
  rcases Nat.lt_or_ge n 726 with h726 | h726
  · exact block_701_725 n h701 (Nat.lt_succ_iff.mp h726)
  exact block_726_750 n h726 hN

def H1 : Prop := ∀ n : ℕ, 600 < n → n ≤ 750 → ∃ k : ℕ, 1 ≤ k ∧ k < n ∧ Nat.Coprime k n ∧ (quots n k).foldr max 0 ≤ 5

def H2 : Prop := ∀ n : ℕ, 750 < n → ∃ k : ℕ, 1 ≤ k ∧ k < n ∧ Nat.Coprime k n ∧ (quots n k).foldr max 0 ≤ 5

theorem H1_holds : H1 := by
  intro n hlo hhi
  have hl : 601 ≤ n := by omega
  exact of_range n hl hhi

theorem main : H1 → H2 → OMA.R_oeis_a195901_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 n hlo
  by_cases hle : n ≤ 750
  · exact h1 n hlo hle
  · exact h2 n (by omega)

end OMA.R_oeis_a195901_R1_H2_R1_H2_R1_H2_R1_H2_R1

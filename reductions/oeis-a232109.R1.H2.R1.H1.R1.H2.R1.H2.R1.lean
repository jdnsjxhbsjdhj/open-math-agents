import OMAReductions.R_oeis_a232109_R1_H2_R1_H1_R1_H2_R1
import Mathlib

/-! Threshold split for H2 of oeis-a232109.R1.H2.R1.H1.R1.H2.R1 at m = 783 (cases in [634, 783]). -/

namespace OMA.R_oeis_a232109_R1_H2_R1_H1_R1_H2_R1_H2_R1

private theorem exists_634 (hnp : ¬ (3 * 634 + 1).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 634 ∧ (6 * k + 5).Prime ∧ (3 * 634 + (9 * (k * (k + 1) / 2) + 1)).Prime :=
  ⟨4, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_635 (hnp : ¬ (3 * 635 + 1).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 635 ∧ (6 * k + 5).Prime ∧ (3 * 635 + (9 * (k * (k + 1) / 2) + 1)).Prime :=
  ⟨2, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_636 (hnp : ¬ (3 * 636 + 1).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 636 ∧ (6 * k + 5).Prime ∧ (3 * 636 + (9 * (k * (k + 1) / 2) + 1)).Prime :=
  ⟨4, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_637 (hnp : ¬ (3 * 637 + 1).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 637 ∧ (6 * k + 5).Prime ∧ (3 * 637 + (9 * (k * (k + 1) / 2) + 1)).Prime :=
  ⟨13, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_638 (hnp : ¬ (3 * 638 + 1).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 638 ∧ (6 * k + 5).Prime ∧ (3 * 638 + (9 * (k * (k + 1) / 2) + 1)).Prime :=
  ⟨8, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_639 (hnp : ¬ (3 * 639 + 1).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 639 ∧ (6 * k + 5).Prime ∧ (3 * 639 + (9 * (k * (k + 1) / 2) + 1)).Prime :=
  ⟨18, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_640 (hnp : ¬ (3 * 640 + 1).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 640 ∧ (6 * k + 5).Prime ∧ (3 * 640 + (9 * (k * (k + 1) / 2) + 1)).Prime :=
  ⟨4, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_641 (hnp : ¬ (3 * 641 + 1).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 641 ∧ (6 * k + 5).Prime ∧ (3 * 641 + (9 * (k * (k + 1) / 2) + 1)).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_642 (hnp : ¬ (3 * 642 + 1).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 642 ∧ (6 * k + 5).Prime ∧ (3 * 642 + (9 * (k * (k + 1) / 2) + 1)).Prime :=
  ⟨4, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_643 (hnp : ¬ (3 * 643 + 1).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 643 ∧ (6 * k + 5).Prime ∧ (3 * 643 + (9 * (k * (k + 1) / 2) + 1)).Prime :=
  ⟨13, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_644 (hnp : ¬ (3 * 644 + 1).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 644 ∧ (6 * k + 5).Prime ∧ (3 * 644 + (9 * (k * (k + 1) / 2) + 1)).Prime :=
  absurd (by norm_num) hnp
private theorem exists_645 (hnp : ¬ (3 * 645 + 1).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 645 ∧ (6 * k + 5).Prime ∧ (3 * 645 + (9 * (k * (k + 1) / 2) + 1)).Prime :=
  ⟨9, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_646 (hnp : ¬ (3 * 646 + 1).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 646 ∧ (6 * k + 5).Prime ∧ (3 * 646 + (9 * (k * (k + 1) / 2) + 1)).Prime :=
  ⟨3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_647 (hnp : ¬ (3 * 647 + 1).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 647 ∧ (6 * k + 5).Prime ∧ (3 * 647 + (9 * (k * (k + 1) / 2) + 1)).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_648 (hnp : ¬ (3 * 648 + 1).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 648 ∧ (6 * k + 5).Prime ∧ (3 * 648 + (9 * (k * (k + 1) / 2) + 1)).Prime :=
  ⟨3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_649 (hnp : ¬ (3 * 649 + 1).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 649 ∧ (6 * k + 5).Prime ∧ (3 * 649 + (9 * (k * (k + 1) / 2) + 1)).Prime :=
  ⟨6, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_650 (hnp : ¬ (3 * 650 + 1).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 650 ∧ (6 * k + 5).Prime ∧ (3 * 650 + (9 * (k * (k + 1) / 2) + 1)).Prime :=
  absurd (by norm_num) hnp
private theorem exists_651 (hnp : ¬ (3 * 651 + 1).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 651 ∧ (6 * k + 5).Prime ∧ (3 * 651 + (9 * (k * (k + 1) / 2) + 1)).Prime :=
  ⟨6, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_652 (hnp : ¬ (3 * 652 + 1).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 652 ∧ (6 * k + 5).Prime ∧ (3 * 652 + (9 * (k * (k + 1) / 2) + 1)).Prime :=
  ⟨3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_653 (hnp : ¬ (3 * 653 + 1).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 653 ∧ (6 * k + 5).Prime ∧ (3 * 653 + (9 * (k * (k + 1) / 2) + 1)).Prime :=
  ⟨2, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_654 (hnp : ¬ (3 * 654 + 1).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 654 ∧ (6 * k + 5).Prime ∧ (3 * 654 + (9 * (k * (k + 1) / 2) + 1)).Prime :=
  ⟨3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_655 (hnp : ¬ (3 * 655 + 1).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 655 ∧ (6 * k + 5).Prime ∧ (3 * 655 + (9 * (k * (k + 1) / 2) + 1)).Prime :=
  ⟨2, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_656 (hnp : ¬ (3 * 656 + 1).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 656 ∧ (6 * k + 5).Prime ∧ (3 * 656 + (9 * (k * (k + 1) / 2) + 1)).Prime :=
  ⟨7, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_657 (hnp : ¬ (3 * 657 + 1).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 657 ∧ (6 * k + 5).Prime ∧ (3 * 657 + (9 * (k * (k + 1) / 2) + 1)).Prime :=
  ⟨2, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_658 (hnp : ¬ (3 * 658 + 1).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 658 ∧ (6 * k + 5).Prime ∧ (3 * 658 + (9 * (k * (k + 1) / 2) + 1)).Prime :=
  ⟨3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_659 (hnp : ¬ (3 * 659 + 1).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 659 ∧ (6 * k + 5).Prime ∧ (3 * 659 + (9 * (k * (k + 1) / 2) + 1)).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_660 (hnp : ¬ (3 * 660 + 1).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 660 ∧ (6 * k + 5).Prime ∧ (3 * 660 + (9 * (k * (k + 1) / 2) + 1)).Prime :=
  ⟨32, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_661 (hnp : ¬ (3 * 661 + 1).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 661 ∧ (6 * k + 5).Prime ∧ (3 * 661 + (9 * (k * (k + 1) / 2) + 1)).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_662 (hnp : ¬ (3 * 662 + 1).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 662 ∧ (6 * k + 5).Prime ∧ (3 * 662 + (9 * (k * (k + 1) / 2) + 1)).Prime :=
  absurd (by norm_num) hnp
private theorem exists_663 (hnp : ¬ (3 * 663 + 1).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 663 ∧ (6 * k + 5).Prime ∧ (3 * 663 + (9 * (k * (k + 1) / 2) + 1)).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_664 (hnp : ¬ (3 * 664 + 1).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 664 ∧ (6 * k + 5).Prime ∧ (3 * 664 + (9 * (k * (k + 1) / 2) + 1)).Prime :=
  absurd (by norm_num) hnp
private theorem exists_665 (hnp : ¬ (3 * 665 + 1).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 665 ∧ (6 * k + 5).Prime ∧ (3 * 665 + (9 * (k * (k + 1) / 2) + 1)).Prime :=
  ⟨17, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_666 (hnp : ¬ (3 * 666 + 1).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 666 ∧ (6 * k + 5).Prime ∧ (3 * 666 + (9 * (k * (k + 1) / 2) + 1)).Prime :=
  absurd (by norm_num) hnp
private theorem exists_667 (hnp : ¬ (3 * 667 + 1).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 667 ∧ (6 * k + 5).Prime ∧ (3 * 667 + (9 * (k * (k + 1) / 2) + 1)).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_668 (hnp : ¬ (3 * 668 + 1).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 668 ∧ (6 * k + 5).Prime ∧ (3 * 668 + (9 * (k * (k + 1) / 2) + 1)).Prime :=
  ⟨16, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_669 (hnp : ¬ (3 * 669 + 1).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 669 ∧ (6 * k + 5).Prime ∧ (3 * 669 + (9 * (k * (k + 1) / 2) + 1)).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_670 (hnp : ¬ (3 * 670 + 1).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 670 ∧ (6 * k + 5).Prime ∧ (3 * 670 + (9 * (k * (k + 1) / 2) + 1)).Prime :=
  absurd (by norm_num) hnp
private theorem exists_671 (hnp : ¬ (3 * 671 + 1).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 671 ∧ (6 * k + 5).Prime ∧ (3 * 671 + (9 * (k * (k + 1) / 2) + 1)).Prime :=
  ⟨6, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_672 (hnp : ¬ (3 * 672 + 1).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 672 ∧ (6 * k + 5).Prime ∧ (3 * 672 + (9 * (k * (k + 1) / 2) + 1)).Prime :=
  absurd (by norm_num) hnp
private theorem exists_673 (hnp : ¬ (3 * 673 + 1).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 673 ∧ (6 * k + 5).Prime ∧ (3 * 673 + (9 * (k * (k + 1) / 2) + 1)).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_674 (hnp : ¬ (3 * 674 + 1).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 674 ∧ (6 * k + 5).Prime ∧ (3 * 674 + (9 * (k * (k + 1) / 2) + 1)).Prime :=
  ⟨4, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_675 (hnp : ¬ (3 * 675 + 1).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 675 ∧ (6 * k + 5).Prime ∧ (3 * 675 + (9 * (k * (k + 1) / 2) + 1)).Prime :=
  ⟨2, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_676 (hnp : ¬ (3 * 676 + 1).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 676 ∧ (6 * k + 5).Prime ∧ (3 * 676 + (9 * (k * (k + 1) / 2) + 1)).Prime :=
  absurd (by norm_num) hnp
private theorem exists_677 (hnp : ¬ (3 * 677 + 1).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 677 ∧ (6 * k + 5).Prime ∧ (3 * 677 + (9 * (k * (k + 1) / 2) + 1)).Prime :=
  ⟨6, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_678 (hnp : ¬ (3 * 678 + 1).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 678 ∧ (6 * k + 5).Prime ∧ (3 * 678 + (9 * (k * (k + 1) / 2) + 1)).Prime :=
  ⟨3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_679 (hnp : ¬ (3 * 679 + 1).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 679 ∧ (6 * k + 5).Prime ∧ (3 * 679 + (9 * (k * (k + 1) / 2) + 1)).Prime :=
  ⟨13, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_680 (hnp : ¬ (3 * 680 + 1).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 680 ∧ (6 * k + 5).Prime ∧ (3 * 680 + (9 * (k * (k + 1) / 2) + 1)).Prime :=
  ⟨4, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_681 (hnp : ¬ (3 * 681 + 1).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 681 ∧ (6 * k + 5).Prime ∧ (3 * 681 + (9 * (k * (k + 1) / 2) + 1)).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_682 (hnp : ¬ (3 * 682 + 1).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 682 ∧ (6 * k + 5).Prime ∧ (3 * 682 + (9 * (k * (k + 1) / 2) + 1)).Prime :=
  ⟨4, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_683 (hnp : ¬ (3 * 683 + 1).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 683 ∧ (6 * k + 5).Prime ∧ (3 * 683 + (9 * (k * (k + 1) / 2) + 1)).Prime :=
  ⟨6, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_684 (hnp : ¬ (3 * 684 + 1).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 684 ∧ (6 * k + 5).Prime ∧ (3 * 684 + (9 * (k * (k + 1) / 2) + 1)).Prime :=
  absurd (by norm_num) hnp
private theorem exists_685 (hnp : ¬ (3 * 685 + 1).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 685 ∧ (6 * k + 5).Prime ∧ (3 * 685 + (9 * (k * (k + 1) / 2) + 1)).Prime :=
  ⟨2, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_686 (hnp : ¬ (3 * 686 + 1).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 686 ∧ (6 * k + 5).Prime ∧ (3 * 686 + (9 * (k * (k + 1) / 2) + 1)).Prime :=
  ⟨3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_687 (hnp : ¬ (3 * 687 + 1).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 687 ∧ (6 * k + 5).Prime ∧ (3 * 687 + (9 * (k * (k + 1) / 2) + 1)).Prime :=
  ⟨2, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_688 (hnp : ¬ (3 * 688 + 1).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 688 ∧ (6 * k + 5).Prime ∧ (3 * 688 + (9 * (k * (k + 1) / 2) + 1)).Prime :=
  ⟨8, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_689 (hnp : ¬ (3 * 689 + 1).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 689 ∧ (6 * k + 5).Prime ∧ (3 * 689 + (9 * (k * (k + 1) / 2) + 1)).Prime :=
  ⟨9, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_690 (hnp : ¬ (3 * 690 + 1).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 690 ∧ (6 * k + 5).Prime ∧ (3 * 690 + (9 * (k * (k + 1) / 2) + 1)).Prime :=
  ⟨4, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_691 (hnp : ¬ (3 * 691 + 1).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 691 ∧ (6 * k + 5).Prime ∧ (3 * 691 + (9 * (k * (k + 1) / 2) + 1)).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_692 (hnp : ¬ (3 * 692 + 1).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 692 ∧ (6 * k + 5).Prime ∧ (3 * 692 + (9 * (k * (k + 1) / 2) + 1)).Prime :=
  ⟨3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_693 (hnp : ¬ (3 * 693 + 1).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 693 ∧ (6 * k + 5).Prime ∧ (3 * 693 + (9 * (k * (k + 1) / 2) + 1)).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_694 (hnp : ¬ (3 * 694 + 1).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 694 ∧ (6 * k + 5).Prime ∧ (3 * 694 + (9 * (k * (k + 1) / 2) + 1)).Prime :=
  absurd (by norm_num) hnp
private theorem exists_695 (hnp : ¬ (3 * 695 + 1).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 695 ∧ (6 * k + 5).Prime ∧ (3 * 695 + (9 * (k * (k + 1) / 2) + 1)).Prime :=
  ⟨2, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_696 (hnp : ¬ (3 * 696 + 1).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 696 ∧ (6 * k + 5).Prime ∧ (3 * 696 + (9 * (k * (k + 1) / 2) + 1)).Prime :=
  absurd (by norm_num) hnp
private theorem exists_697 (hnp : ¬ (3 * 697 + 1).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 697 ∧ (6 * k + 5).Prime ∧ (3 * 697 + (9 * (k * (k + 1) / 2) + 1)).Prime :=
  ⟨6, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_698 (hnp : ¬ (3 * 698 + 1).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 698 ∧ (6 * k + 5).Prime ∧ (3 * 698 + (9 * (k * (k + 1) / 2) + 1)).Prime :=
  ⟨7, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_699 (hnp : ¬ (3 * 699 + 1).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 699 ∧ (6 * k + 5).Prime ∧ (3 * 699 + (9 * (k * (k + 1) / 2) + 1)).Prime :=
  ⟨6, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_700 (hnp : ¬ (3 * 700 + 1).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 700 ∧ (6 * k + 5).Prime ∧ (3 * 700 + (9 * (k * (k + 1) / 2) + 1)).Prime :=
  ⟨24, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_701 (hnp : ¬ (3 * 701 + 1).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 701 ∧ (6 * k + 5).Prime ∧ (3 * 701 + (9 * (k * (k + 1) / 2) + 1)).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_702 (hnp : ¬ (3 * 702 + 1).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 702 ∧ (6 * k + 5).Prime ∧ (3 * 702 + (9 * (k * (k + 1) / 2) + 1)).Prime :=
  ⟨3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_703 (hnp : ¬ (3 * 703 + 1).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 703 ∧ (6 * k + 5).Prime ∧ (3 * 703 + (9 * (k * (k + 1) / 2) + 1)).Prime :=
  ⟨2, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_704 (hnp : ¬ (3 * 704 + 1).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 704 ∧ (6 * k + 5).Prime ∧ (3 * 704 + (9 * (k * (k + 1) / 2) + 1)).Prime :=
  absurd (by norm_num) hnp
private theorem exists_705 (hnp : ¬ (3 * 705 + 1).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 705 ∧ (6 * k + 5).Prime ∧ (3 * 705 + (9 * (k * (k + 1) / 2) + 1)).Prime :=
  ⟨2, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_706 (hnp : ¬ (3 * 706 + 1).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 706 ∧ (6 * k + 5).Prime ∧ (3 * 706 + (9 * (k * (k + 1) / 2) + 1)).Prime :=
  ⟨7, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_707 (hnp : ¬ (3 * 707 + 1).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 707 ∧ (6 * k + 5).Prime ∧ (3 * 707 + (9 * (k * (k + 1) / 2) + 1)).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_708 (hnp : ¬ (3 * 708 + 1).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 708 ∧ (6 * k + 5).Prime ∧ (3 * 708 + (9 * (k * (k + 1) / 2) + 1)).Prime :=
  ⟨3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_709 (hnp : ¬ (3 * 709 + 1).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 709 ∧ (6 * k + 5).Prime ∧ (3 * 709 + (9 * (k * (k + 1) / 2) + 1)).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_710 (hnp : ¬ (3 * 710 + 1).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 710 ∧ (6 * k + 5).Prime ∧ (3 * 710 + (9 * (k * (k + 1) / 2) + 1)).Prime :=
  absurd (by norm_num) hnp
private theorem exists_711 (hnp : ¬ (3 * 711 + 1).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 711 ∧ (6 * k + 5).Prime ∧ (3 * 711 + (9 * (k * (k + 1) / 2) + 1)).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_712 (hnp : ¬ (3 * 712 + 1).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 712 ∧ (6 * k + 5).Prime ∧ (3 * 712 + (9 * (k * (k + 1) / 2) + 1)).Prime :=
  absurd (by norm_num) hnp
private theorem exists_713 (hnp : ¬ (3 * 713 + 1).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 713 ∧ (6 * k + 5).Prime ∧ (3 * 713 + (9 * (k * (k + 1) / 2) + 1)).Prime :=
  ⟨17, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_714 (hnp : ¬ (3 * 714 + 1).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 714 ∧ (6 * k + 5).Prime ∧ (3 * 714 + (9 * (k * (k + 1) / 2) + 1)).Prime :=
  absurd (by norm_num) hnp
private theorem exists_715 (hnp : ¬ (3 * 715 + 1).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 715 ∧ (6 * k + 5).Prime ∧ (3 * 715 + (9 * (k * (k + 1) / 2) + 1)).Prime :=
  ⟨9, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_716 (hnp : ¬ (3 * 716 + 1).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 716 ∧ (6 * k + 5).Prime ∧ (3 * 716 + (9 * (k * (k + 1) / 2) + 1)).Prime :=
  ⟨3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_717 (hnp : ¬ (3 * 717 + 1).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 717 ∧ (6 * k + 5).Prime ∧ (3 * 717 + (9 * (k * (k + 1) / 2) + 1)).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_718 (hnp : ¬ (3 * 718 + 1).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 718 ∧ (6 * k + 5).Prime ∧ (3 * 718 + (9 * (k * (k + 1) / 2) + 1)).Prime :=
  ⟨11, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_719 (hnp : ¬ (3 * 719 + 1).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 719 ∧ (6 * k + 5).Prime ∧ (3 * 719 + (9 * (k * (k + 1) / 2) + 1)).Prime :=
  ⟨6, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_720 (hnp : ¬ (3 * 720 + 1).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 720 ∧ (6 * k + 5).Prime ∧ (3 * 720 + (9 * (k * (k + 1) / 2) + 1)).Prime :=
  absurd (by norm_num) hnp
private theorem exists_721 (hnp : ¬ (3 * 721 + 1).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 721 ∧ (6 * k + 5).Prime ∧ (3 * 721 + (9 * (k * (k + 1) / 2) + 1)).Prime :=
  ⟨14, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_722 (hnp : ¬ (3 * 722 + 1).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 722 ∧ (6 * k + 5).Prime ∧ (3 * 722 + (9 * (k * (k + 1) / 2) + 1)).Prime :=
  ⟨3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_723 (hnp : ¬ (3 * 723 + 1).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 723 ∧ (6 * k + 5).Prime ∧ (3 * 723 + (9 * (k * (k + 1) / 2) + 1)).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_724 (hnp : ¬ (3 * 724 + 1).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 724 ∧ (6 * k + 5).Prime ∧ (3 * 724 + (9 * (k * (k + 1) / 2) + 1)).Prime :=
  ⟨11, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_725 (hnp : ¬ (3 * 725 + 1).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 725 ∧ (6 * k + 5).Prime ∧ (3 * 725 + (9 * (k * (k + 1) / 2) + 1)).Prime :=
  ⟨2, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_726 (hnp : ¬ (3 * 726 + 1).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 726 ∧ (6 * k + 5).Prime ∧ (3 * 726 + (9 * (k * (k + 1) / 2) + 1)).Prime :=
  absurd (by norm_num) hnp
private theorem exists_727 (hnp : ¬ (3 * 727 + 1).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 727 ∧ (6 * k + 5).Prime ∧ (3 * 727 + (9 * (k * (k + 1) / 2) + 1)).Prime :=
  ⟨6, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_728 (hnp : ¬ (3 * 728 + 1).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 728 ∧ (6 * k + 5).Prime ∧ (3 * 728 + (9 * (k * (k + 1) / 2) + 1)).Prime :=
  ⟨3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_729 (hnp : ¬ (3 * 729 + 1).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 729 ∧ (6 * k + 5).Prime ∧ (3 * 729 + (9 * (k * (k + 1) / 2) + 1)).Prime :=
  ⟨6, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_730 (hnp : ¬ (3 * 730 + 1).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 730 ∧ (6 * k + 5).Prime ∧ (3 * 730 + (9 * (k * (k + 1) / 2) + 1)).Prime :=
  ⟨4, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_731 (hnp : ¬ (3 * 731 + 1).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 731 ∧ (6 * k + 5).Prime ∧ (3 * 731 + (9 * (k * (k + 1) / 2) + 1)).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_732 (hnp : ¬ (3 * 732 + 1).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 732 ∧ (6 * k + 5).Prime ∧ (3 * 732 + (9 * (k * (k + 1) / 2) + 1)).Prime :=
  ⟨3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_733 (hnp : ¬ (3 * 733 + 1).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 733 ∧ (6 * k + 5).Prime ∧ (3 * 733 + (9 * (k * (k + 1) / 2) + 1)).Prime :=
  ⟨6, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_734 (hnp : ¬ (3 * 734 + 1).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 734 ∧ (6 * k + 5).Prime ∧ (3 * 734 + (9 * (k * (k + 1) / 2) + 1)).Prime :=
  absurd (by norm_num) hnp
private theorem exists_735 (hnp : ¬ (3 * 735 + 1).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 735 ∧ (6 * k + 5).Prime ∧ (3 * 735 + (9 * (k * (k + 1) / 2) + 1)).Prime :=
  ⟨17, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_736 (hnp : ¬ (3 * 736 + 1).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 736 ∧ (6 * k + 5).Prime ∧ (3 * 736 + (9 * (k * (k + 1) / 2) + 1)).Prime :=
  ⟨11, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_737 (hnp : ¬ (3 * 737 + 1).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 737 ∧ (6 * k + 5).Prime ∧ (3 * 737 + (9 * (k * (k + 1) / 2) + 1)).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_738 (hnp : ¬ (3 * 738 + 1).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 738 ∧ (6 * k + 5).Prime ∧ (3 * 738 + (9 * (k * (k + 1) / 2) + 1)).Prime :=
  ⟨3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_739 (hnp : ¬ (3 * 739 + 1).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 739 ∧ (6 * k + 5).Prime ∧ (3 * 739 + (9 * (k * (k + 1) / 2) + 1)).Prime :=
  ⟨13, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_740 (hnp : ¬ (3 * 740 + 1).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 740 ∧ (6 * k + 5).Prime ∧ (3 * 740 + (9 * (k * (k + 1) / 2) + 1)).Prime :=
  absurd (by norm_num) hnp
private theorem exists_741 (hnp : ¬ (3 * 741 + 1).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 741 ∧ (6 * k + 5).Prime ∧ (3 * 741 + (9 * (k * (k + 1) / 2) + 1)).Prime :=
  ⟨2, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_742 (hnp : ¬ (3 * 742 + 1).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 742 ∧ (6 * k + 5).Prime ∧ (3 * 742 + (9 * (k * (k + 1) / 2) + 1)).Prime :=
  ⟨3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_743 (hnp : ¬ (3 * 743 + 1).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 743 ∧ (6 * k + 5).Prime ∧ (3 * 743 + (9 * (k * (k + 1) / 2) + 1)).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_744 (hnp : ¬ (3 * 744 + 1).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 744 ∧ (6 * k + 5).Prime ∧ (3 * 744 + (9 * (k * (k + 1) / 2) + 1)).Prime :=
  ⟨3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_745 (hnp : ¬ (3 * 745 + 1).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 745 ∧ (6 * k + 5).Prime ∧ (3 * 745 + (9 * (k * (k + 1) / 2) + 1)).Prime :=
  ⟨14, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_746 (hnp : ¬ (3 * 746 + 1).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 746 ∧ (6 * k + 5).Prime ∧ (3 * 746 + (9 * (k * (k + 1) / 2) + 1)).Prime :=
  absurd (by norm_num) hnp
private theorem exists_747 (hnp : ¬ (3 * 747 + 1).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 747 ∧ (6 * k + 5).Prime ∧ (3 * 747 + (9 * (k * (k + 1) / 2) + 1)).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_748 (hnp : ¬ (3 * 748 + 1).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 748 ∧ (6 * k + 5).Prime ∧ (3 * 748 + (9 * (k * (k + 1) / 2) + 1)).Prime :=
  ⟨16, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_749 (hnp : ¬ (3 * 749 + 1).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 749 ∧ (6 * k + 5).Prime ∧ (3 * 749 + (9 * (k * (k + 1) / 2) + 1)).Prime :=
  ⟨6, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_750 (hnp : ¬ (3 * 750 + 1).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 750 ∧ (6 * k + 5).Prime ∧ (3 * 750 + (9 * (k * (k + 1) / 2) + 1)).Prime :=
  absurd (by norm_num) hnp
private theorem exists_751 (hnp : ¬ (3 * 751 + 1).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 751 ∧ (6 * k + 5).Prime ∧ (3 * 751 + (9 * (k * (k + 1) / 2) + 1)).Prime :=
  ⟨2, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_752 (hnp : ¬ (3 * 752 + 1).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 752 ∧ (6 * k + 5).Prime ∧ (3 * 752 + (9 * (k * (k + 1) / 2) + 1)).Prime :=
  ⟨3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_753 (hnp : ¬ (3 * 753 + 1).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 753 ∧ (6 * k + 5).Prime ∧ (3 * 753 + (9 * (k * (k + 1) / 2) + 1)).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_754 (hnp : ¬ (3 * 754 + 1).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 754 ∧ (6 * k + 5).Prime ∧ (3 * 754 + (9 * (k * (k + 1) / 2) + 1)).Prime :=
  ⟨11, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_755 (hnp : ¬ (3 * 755 + 1).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 755 ∧ (6 * k + 5).Prime ∧ (3 * 755 + (9 * (k * (k + 1) / 2) + 1)).Prime :=
  ⟨2, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_756 (hnp : ¬ (3 * 756 + 1).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 756 ∧ (6 * k + 5).Prime ∧ (3 * 756 + (9 * (k * (k + 1) / 2) + 1)).Prime :=
  absurd (by norm_num) hnp
private theorem exists_757 (hnp : ¬ (3 * 757 + 1).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 757 ∧ (6 * k + 5).Prime ∧ (3 * 757 + (9 * (k * (k + 1) / 2) + 1)).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_758 (hnp : ¬ (3 * 758 + 1).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 758 ∧ (6 * k + 5).Prime ∧ (3 * 758 + (9 * (k * (k + 1) / 2) + 1)).Prime :=
  ⟨16, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_759 (hnp : ¬ (3 * 759 + 1).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 759 ∧ (6 * k + 5).Prime ∧ (3 * 759 + (9 * (k * (k + 1) / 2) + 1)).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_760 (hnp : ¬ (3 * 760 + 1).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 760 ∧ (6 * k + 5).Prime ∧ (3 * 760 + (9 * (k * (k + 1) / 2) + 1)).Prime :=
  absurd (by norm_num) hnp
private theorem exists_761 (hnp : ¬ (3 * 761 + 1).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 761 ∧ (6 * k + 5).Prime ∧ (3 * 761 + (9 * (k * (k + 1) / 2) + 1)).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_762 (hnp : ¬ (3 * 762 + 1).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 762 ∧ (6 * k + 5).Prime ∧ (3 * 762 + (9 * (k * (k + 1) / 2) + 1)).Prime :=
  absurd (by norm_num) hnp
private theorem exists_763 (hnp : ¬ (3 * 763 + 1).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 763 ∧ (6 * k + 5).Prime ∧ (3 * 763 + (9 * (k * (k + 1) / 2) + 1)).Prime :=
  ⟨13, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_764 (hnp : ¬ (3 * 764 + 1).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 764 ∧ (6 * k + 5).Prime ∧ (3 * 764 + (9 * (k * (k + 1) / 2) + 1)).Prime :=
  absurd (by norm_num) hnp
private theorem exists_765 (hnp : ¬ (3 * 765 + 1).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 765 ∧ (6 * k + 5).Prime ∧ (3 * 765 + (9 * (k * (k + 1) / 2) + 1)).Prime :=
  ⟨17, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_766 (hnp : ¬ (3 * 766 + 1).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 766 ∧ (6 * k + 5).Prime ∧ (3 * 766 + (9 * (k * (k + 1) / 2) + 1)).Prime :=
  ⟨4, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_767 (hnp : ¬ (3 * 767 + 1).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 767 ∧ (6 * k + 5).Prime ∧ (3 * 767 + (9 * (k * (k + 1) / 2) + 1)).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_768 (hnp : ¬ (3 * 768 + 1).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 768 ∧ (6 * k + 5).Prime ∧ (3 * 768 + (9 * (k * (k + 1) / 2) + 1)).Prime :=
  ⟨7, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_769 (hnp : ¬ (3 * 769 + 1).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 769 ∧ (6 * k + 5).Prime ∧ (3 * 769 + (9 * (k * (k + 1) / 2) + 1)).Prime :=
  ⟨9, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_770 (hnp : ¬ (3 * 770 + 1).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 770 ∧ (6 * k + 5).Prime ∧ (3 * 770 + (9 * (k * (k + 1) / 2) + 1)).Prime :=
  absurd (by norm_num) hnp
private theorem exists_771 (hnp : ¬ (3 * 771 + 1).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 771 ∧ (6 * k + 5).Prime ∧ (3 * 771 + (9 * (k * (k + 1) / 2) + 1)).Prime :=
  ⟨2, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_772 (hnp : ¬ (3 * 772 + 1).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 772 ∧ (6 * k + 5).Prime ∧ (3 * 772 + (9 * (k * (k + 1) / 2) + 1)).Prime :=
  ⟨3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_773 (hnp : ¬ (3 * 773 + 1).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 773 ∧ (6 * k + 5).Prime ∧ (3 * 773 + (9 * (k * (k + 1) / 2) + 1)).Prime :=
  ⟨2, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_774 (hnp : ¬ (3 * 774 + 1).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 774 ∧ (6 * k + 5).Prime ∧ (3 * 774 + (9 * (k * (k + 1) / 2) + 1)).Prime :=
  ⟨3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_775 (hnp : ¬ (3 * 775 + 1).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 775 ∧ (6 * k + 5).Prime ∧ (3 * 775 + (9 * (k * (k + 1) / 2) + 1)).Prime :=
  ⟨9, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_776 (hnp : ¬ (3 * 776 + 1).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 776 ∧ (6 * k + 5).Prime ∧ (3 * 776 + (9 * (k * (k + 1) / 2) + 1)).Prime :=
  ⟨3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_777 (hnp : ¬ (3 * 777 + 1).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 777 ∧ (6 * k + 5).Prime ∧ (3 * 777 + (9 * (k * (k + 1) / 2) + 1)).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_778 (hnp : ¬ (3 * 778 + 1).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 778 ∧ (6 * k + 5).Prime ∧ (3 * 778 + (9 * (k * (k + 1) / 2) + 1)).Prime :=
  ⟨3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_779 (hnp : ¬ (3 * 779 + 1).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 779 ∧ (6 * k + 5).Prime ∧ (3 * 779 + (9 * (k * (k + 1) / 2) + 1)).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_780 (hnp : ¬ (3 * 780 + 1).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 780 ∧ (6 * k + 5).Prime ∧ (3 * 780 + (9 * (k * (k + 1) / 2) + 1)).Prime :=
  absurd (by norm_num) hnp
private theorem exists_781 (hnp : ¬ (3 * 781 + 1).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 781 ∧ (6 * k + 5).Prime ∧ (3 * 781 + (9 * (k * (k + 1) / 2) + 1)).Prime :=
  ⟨2, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_782 (hnp : ¬ (3 * 782 + 1).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 782 ∧ (6 * k + 5).Prime ∧ (3 * 782 + (9 * (k * (k + 1) / 2) + 1)).Prime :=
  absurd (by norm_num) hnp
private theorem exists_783 (hnp : ¬ (3 * 783 + 1).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 783 ∧ (6 * k + 5).Prime ∧ (3 * 783 + (9 * (k * (k + 1) / 2) + 1)).Prime :=
  ⟨2, by norm_num, by norm_num, by norm_num, by norm_num⟩

private theorem block_634_658 (m : ℕ) (hlo : 634 ≤ m) (hhi : m ≤ 658) (h0 : ¬ (3 * m + 1).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < m ∧ (6 * k + 5).Prime ∧ (3 * m + (9 * (k * (k + 1) / 2) + 1)).Prime := by
  interval_cases m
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
  · exact exists_656 h0
  · exact exists_657 h0
  · exact exists_658 h0
private theorem block_659_683 (m : ℕ) (hlo : 659 ≤ m) (hhi : m ≤ 683) (h0 : ¬ (3 * m + 1).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < m ∧ (6 * k + 5).Prime ∧ (3 * m + (9 * (k * (k + 1) / 2) + 1)).Prime := by
  interval_cases m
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
  · exact exists_681 h0
  · exact exists_682 h0
  · exact exists_683 h0
private theorem block_684_708 (m : ℕ) (hlo : 684 ≤ m) (hhi : m ≤ 708) (h0 : ¬ (3 * m + 1).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < m ∧ (6 * k + 5).Prime ∧ (3 * m + (9 * (k * (k + 1) / 2) + 1)).Prime := by
  interval_cases m
  · exact exists_684 h0
  · exact exists_685 h0
  · exact exists_686 h0
  · exact exists_687 h0
  · exact exists_688 h0
  · exact exists_689 h0
  · exact exists_690 h0
  · exact exists_691 h0
  · exact exists_692 h0
  · exact exists_693 h0
  · exact exists_694 h0
  · exact exists_695 h0
  · exact exists_696 h0
  · exact exists_697 h0
  · exact exists_698 h0
  · exact exists_699 h0
  · exact exists_700 h0
  · exact exists_701 h0
  · exact exists_702 h0
  · exact exists_703 h0
  · exact exists_704 h0
  · exact exists_705 h0
  · exact exists_706 h0
  · exact exists_707 h0
  · exact exists_708 h0
private theorem block_709_733 (m : ℕ) (hlo : 709 ≤ m) (hhi : m ≤ 733) (h0 : ¬ (3 * m + 1).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < m ∧ (6 * k + 5).Prime ∧ (3 * m + (9 * (k * (k + 1) / 2) + 1)).Prime := by
  interval_cases m
  · exact exists_709 h0
  · exact exists_710 h0
  · exact exists_711 h0
  · exact exists_712 h0
  · exact exists_713 h0
  · exact exists_714 h0
  · exact exists_715 h0
  · exact exists_716 h0
  · exact exists_717 h0
  · exact exists_718 h0
  · exact exists_719 h0
  · exact exists_720 h0
  · exact exists_721 h0
  · exact exists_722 h0
  · exact exists_723 h0
  · exact exists_724 h0
  · exact exists_725 h0
  · exact exists_726 h0
  · exact exists_727 h0
  · exact exists_728 h0
  · exact exists_729 h0
  · exact exists_730 h0
  · exact exists_731 h0
  · exact exists_732 h0
  · exact exists_733 h0
private theorem block_734_758 (m : ℕ) (hlo : 734 ≤ m) (hhi : m ≤ 758) (h0 : ¬ (3 * m + 1).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < m ∧ (6 * k + 5).Prime ∧ (3 * m + (9 * (k * (k + 1) / 2) + 1)).Prime := by
  interval_cases m
  · exact exists_734 h0
  · exact exists_735 h0
  · exact exists_736 h0
  · exact exists_737 h0
  · exact exists_738 h0
  · exact exists_739 h0
  · exact exists_740 h0
  · exact exists_741 h0
  · exact exists_742 h0
  · exact exists_743 h0
  · exact exists_744 h0
  · exact exists_745 h0
  · exact exists_746 h0
  · exact exists_747 h0
  · exact exists_748 h0
  · exact exists_749 h0
  · exact exists_750 h0
  · exact exists_751 h0
  · exact exists_752 h0
  · exact exists_753 h0
  · exact exists_754 h0
  · exact exists_755 h0
  · exact exists_756 h0
  · exact exists_757 h0
  · exact exists_758 h0
private theorem block_759_783 (m : ℕ) (hlo : 759 ≤ m) (hhi : m ≤ 783) (h0 : ¬ (3 * m + 1).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < m ∧ (6 * k + 5).Prime ∧ (3 * m + (9 * (k * (k + 1) / 2) + 1)).Prime := by
  interval_cases m
  · exact exists_759 h0
  · exact exists_760 h0
  · exact exists_761 h0
  · exact exists_762 h0
  · exact exists_763 h0
  · exact exists_764 h0
  · exact exists_765 h0
  · exact exists_766 h0
  · exact exists_767 h0
  · exact exists_768 h0
  · exact exists_769 h0
  · exact exists_770 h0
  · exact exists_771 h0
  · exact exists_772 h0
  · exact exists_773 h0
  · exact exists_774 h0
  · exact exists_775 h0
  · exact exists_776 h0
  · exact exists_777 h0
  · exact exists_778 h0
  · exact exists_779 h0
  · exact exists_780 h0
  · exact exists_781 h0
  · exact exists_782 h0
  · exact exists_783 h0

private theorem of_range (m : ℕ) (hlo : 634 ≤ m) (hN : m ≤ 783) (h0 : ¬ (3 * m + 1).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < m ∧ (6 * k + 5).Prime ∧ (3 * m + (9 * (k * (k + 1) / 2) + 1)).Prime := by
  rcases Nat.lt_or_ge m 659 with h659 | h659
  · exact block_634_658 m hlo (Nat.lt_succ_iff.mp h659) h0
  rcases Nat.lt_or_ge m 684 with h684 | h684
  · exact block_659_683 m h659 (Nat.lt_succ_iff.mp h684) h0
  rcases Nat.lt_or_ge m 709 with h709 | h709
  · exact block_684_708 m h684 (Nat.lt_succ_iff.mp h709) h0
  rcases Nat.lt_or_ge m 734 with h734 | h734
  · exact block_709_733 m h709 (Nat.lt_succ_iff.mp h734) h0
  rcases Nat.lt_or_ge m 759 with h759 | h759
  · exact block_734_758 m h734 (Nat.lt_succ_iff.mp h759) h0
  exact block_759_783 m h759 hN h0

def H1 : Prop := ∀ m : ℕ, 633 < m → m ≤ 783 → ¬ (3 * m + 1).Prime → ∃ k : ℕ, 0 < k ∧ 2 * k < m ∧ (6 * k + 5).Prime ∧ (3 * m + (9 * (k * (k + 1) / 2) + 1)).Prime

def H2 : Prop := ∀ m : ℕ, 783 < m → ¬ (3 * m + 1).Prime → ∃ k : ℕ, 0 < k ∧ 2 * k < m ∧ (6 * k + 5).Prime ∧ (3 * m + (9 * (k * (k + 1) / 2) + 1)).Prime

theorem H1_holds : H1 := by
  intro m hlo hhi h0
  have hl : 634 ≤ m := by omega
  exact of_range m hl hhi h0

theorem main : H1 → H2 → OMA.R_oeis_a232109_R1_H2_R1_H1_R1_H2_R1.H2 := by
  intro h1 h2 m hlo a0
  by_cases hle : m ≤ 783
  · exact h1 m hlo hle a0
  · exact h2 m (by omega) a0

end OMA.R_oeis_a232109_R1_H2_R1_H1_R1_H2_R1_H2_R1

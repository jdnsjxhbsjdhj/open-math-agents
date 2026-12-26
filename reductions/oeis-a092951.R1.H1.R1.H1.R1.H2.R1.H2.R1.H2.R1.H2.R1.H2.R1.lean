import OMAReductions.R_oeis_a092951_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1
import Mathlib

/-! Threshold split for H2 of oeis-a092951.R1.H1.R1.H1.R1.H2.R1.H2.R1.H2.R1.H2.R1 at n = 800 (cases in [651, 800]). -/

namespace OMA.R_oeis_a092951_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

private theorem exists_651 (he : 651 % 2 = 0) (hc : ¬ Nat.Prime (2 * 651 + 1)) :
    ∃ k, 1 ≤ k ∧ k ≤ 651 ∧ k % 2 = 1 ∧ Nat.Prime (2 * 651 + k ^ 2) :=
  absurd he (by decide)
private theorem exists_652 (he : 652 % 2 = 0) (hc : ¬ Nat.Prime (2 * 652 + 1)) :
    ∃ k, 1 ≤ k ∧ k ≤ 652 ∧ k % 2 = 1 ∧ Nat.Prime (2 * 652 + k ^ 2) :=
  ⟨33, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_653 (he : 653 % 2 = 0) (hc : ¬ Nat.Prime (2 * 653 + 1)) :
    ∃ k, 1 ≤ k ∧ k ≤ 653 ∧ k % 2 = 1 ∧ Nat.Prime (2 * 653 + k ^ 2) :=
  absurd he (by decide)
private theorem exists_654 (he : 654 % 2 = 0) (hc : ¬ Nat.Prime (2 * 654 + 1)) :
    ∃ k, 1 ≤ k ∧ k ≤ 654 ∧ k % 2 = 1 ∧ Nat.Prime (2 * 654 + k ^ 2) :=
  ⟨11, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_655 (he : 655 % 2 = 0) (hc : ¬ Nat.Prime (2 * 655 + 1)) :
    ∃ k, 1 ≤ k ∧ k ≤ 655 ∧ k % 2 = 1 ∧ Nat.Prime (2 * 655 + k ^ 2) :=
  absurd he (by decide)
private theorem exists_656 (he : 656 % 2 = 0) (hc : ¬ Nat.Prime (2 * 656 + 1)) :
    ∃ k, 1 ≤ k ∧ k ≤ 656 ∧ k % 2 = 1 ∧ Nat.Prime (2 * 656 + k ^ 2) :=
  ⟨3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_657 (he : 657 % 2 = 0) (hc : ¬ Nat.Prime (2 * 657 + 1)) :
    ∃ k, 1 ≤ k ∧ k ≤ 657 ∧ k % 2 = 1 ∧ Nat.Prime (2 * 657 + k ^ 2) :=
  absurd he (by decide)
private theorem exists_658 (he : 658 % 2 = 0) (hc : ¬ Nat.Prime (2 * 658 + 1)) :
    ∃ k, 1 ≤ k ∧ k ≤ 658 ∧ k % 2 = 1 ∧ Nat.Prime (2 * 658 + k ^ 2) :=
  ⟨39, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_659 (he : 659 % 2 = 0) (hc : ¬ Nat.Prime (2 * 659 + 1)) :
    ∃ k, 1 ≤ k ∧ k ≤ 659 ∧ k % 2 = 1 ∧ Nat.Prime (2 * 659 + k ^ 2) :=
  absurd he (by decide)
private theorem exists_660 (he : 660 % 2 = 0) (hc : ¬ Nat.Prime (2 * 660 + 1)) :
    ∃ k, 1 ≤ k ∧ k ≤ 660 ∧ k % 2 = 1 ∧ Nat.Prime (2 * 660 + k ^ 2) :=
  absurd (by norm_num) hc
private theorem exists_661 (he : 661 % 2 = 0) (hc : ¬ Nat.Prime (2 * 661 + 1)) :
    ∃ k, 1 ≤ k ∧ k ≤ 661 ∧ k % 2 = 1 ∧ Nat.Prime (2 * 661 + k ^ 2) :=
  absurd he (by decide)
private theorem exists_662 (he : 662 % 2 = 0) (hc : ¬ Nat.Prime (2 * 662 + 1)) :
    ∃ k, 1 ≤ k ∧ k ≤ 662 ∧ k % 2 = 1 ∧ Nat.Prime (2 * 662 + k ^ 2) :=
  ⟨7, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_663 (he : 663 % 2 = 0) (hc : ¬ Nat.Prime (2 * 663 + 1)) :
    ∃ k, 1 ≤ k ∧ k ≤ 663 ∧ k % 2 = 1 ∧ Nat.Prime (2 * 663 + k ^ 2) :=
  absurd he (by decide)
private theorem exists_664 (he : 664 % 2 = 0) (hc : ¬ Nat.Prime (2 * 664 + 1)) :
    ∃ k, 1 ≤ k ∧ k ≤ 664 ∧ k % 2 = 1 ∧ Nat.Prime (2 * 664 + k ^ 2) :=
  ⟨9, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_665 (he : 665 % 2 = 0) (hc : ¬ Nat.Prime (2 * 665 + 1)) :
    ∃ k, 1 ≤ k ∧ k ≤ 665 ∧ k % 2 = 1 ∧ Nat.Prime (2 * 665 + k ^ 2) :=
  absurd he (by decide)
private theorem exists_666 (he : 666 % 2 = 0) (hc : ¬ Nat.Prime (2 * 666 + 1)) :
    ∃ k, 1 ≤ k ∧ k ≤ 666 ∧ k % 2 = 1 ∧ Nat.Prime (2 * 666 + k ^ 2) :=
  ⟨7, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_667 (he : 667 % 2 = 0) (hc : ¬ Nat.Prime (2 * 667 + 1)) :
    ∃ k, 1 ≤ k ∧ k ≤ 667 ∧ k % 2 = 1 ∧ Nat.Prime (2 * 667 + k ^ 2) :=
  absurd he (by decide)
private theorem exists_668 (he : 668 % 2 = 0) (hc : ¬ Nat.Prime (2 * 668 + 1)) :
    ∃ k, 1 ≤ k ∧ k ≤ 668 ∧ k % 2 = 1 ∧ Nat.Prime (2 * 668 + k ^ 2) :=
  ⟨5, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_669 (he : 669 % 2 = 0) (hc : ¬ Nat.Prime (2 * 669 + 1)) :
    ∃ k, 1 ≤ k ∧ k ≤ 669 ∧ k % 2 = 1 ∧ Nat.Prime (2 * 669 + k ^ 2) :=
  absurd he (by decide)
private theorem exists_670 (he : 670 % 2 = 0) (hc : ¬ Nat.Prime (2 * 670 + 1)) :
    ∃ k, 1 ≤ k ∧ k ≤ 670 ∧ k % 2 = 1 ∧ Nat.Prime (2 * 670 + k ^ 2) :=
  ⟨27, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_671 (he : 671 % 2 = 0) (hc : ¬ Nat.Prime (2 * 671 + 1)) :
    ∃ k, 1 ≤ k ∧ k ≤ 671 ∧ k % 2 = 1 ∧ Nat.Prime (2 * 671 + k ^ 2) :=
  absurd he (by decide)
private theorem exists_672 (he : 672 % 2 = 0) (hc : ¬ Nat.Prime (2 * 672 + 1)) :
    ∃ k, 1 ≤ k ∧ k ≤ 672 ∧ k % 2 = 1 ∧ Nat.Prime (2 * 672 + k ^ 2) :=
  ⟨23, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_673 (he : 673 % 2 = 0) (hc : ¬ Nat.Prime (2 * 673 + 1)) :
    ∃ k, 1 ≤ k ∧ k ≤ 673 ∧ k % 2 = 1 ∧ Nat.Prime (2 * 673 + k ^ 2) :=
  absurd he (by decide)
private theorem exists_674 (he : 674 % 2 = 0) (hc : ¬ Nat.Prime (2 * 674 + 1)) :
    ∃ k, 1 ≤ k ∧ k ≤ 674 ∧ k % 2 = 1 ∧ Nat.Prime (2 * 674 + k ^ 2) :=
  ⟨5, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_675 (he : 675 % 2 = 0) (hc : ¬ Nat.Prime (2 * 675 + 1)) :
    ∃ k, 1 ≤ k ∧ k ≤ 675 ∧ k % 2 = 1 ∧ Nat.Prime (2 * 675 + k ^ 2) :=
  absurd he (by decide)
private theorem exists_676 (he : 676 % 2 = 0) (hc : ¬ Nat.Prime (2 * 676 + 1)) :
    ∃ k, 1 ≤ k ∧ k ≤ 676 ∧ k % 2 = 1 ∧ Nat.Prime (2 * 676 + k ^ 2) :=
  ⟨3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_677 (he : 677 % 2 = 0) (hc : ¬ Nat.Prime (2 * 677 + 1)) :
    ∃ k, 1 ≤ k ∧ k ≤ 677 ∧ k % 2 = 1 ∧ Nat.Prime (2 * 677 + k ^ 2) :=
  absurd he (by decide)
private theorem exists_678 (he : 678 % 2 = 0) (hc : ¬ Nat.Prime (2 * 678 + 1)) :
    ∃ k, 1 ≤ k ∧ k ≤ 678 ∧ k % 2 = 1 ∧ Nat.Prime (2 * 678 + k ^ 2) :=
  ⟨5, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_679 (he : 679 % 2 = 0) (hc : ¬ Nat.Prime (2 * 679 + 1)) :
    ∃ k, 1 ≤ k ∧ k ≤ 679 ∧ k % 2 = 1 ∧ Nat.Prime (2 * 679 + k ^ 2) :=
  absurd he (by decide)
private theorem exists_680 (he : 680 % 2 = 0) (hc : ¬ Nat.Prime (2 * 680 + 1)) :
    ∃ k, 1 ≤ k ∧ k ≤ 680 ∧ k % 2 = 1 ∧ Nat.Prime (2 * 680 + k ^ 2) :=
  absurd (by norm_num) hc
private theorem exists_681 (he : 681 % 2 = 0) (hc : ¬ Nat.Prime (2 * 681 + 1)) :
    ∃ k, 1 ≤ k ∧ k ≤ 681 ∧ k % 2 = 1 ∧ Nat.Prime (2 * 681 + k ^ 2) :=
  absurd he (by decide)
private theorem exists_682 (he : 682 % 2 = 0) (hc : ¬ Nat.Prime (2 * 682 + 1)) :
    ∃ k, 1 ≤ k ∧ k ≤ 682 ∧ k % 2 = 1 ∧ Nat.Prime (2 * 682 + k ^ 2) :=
  ⟨3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_683 (he : 683 % 2 = 0) (hc : ¬ Nat.Prime (2 * 683 + 1)) :
    ∃ k, 1 ≤ k ∧ k ≤ 683 ∧ k % 2 = 1 ∧ Nat.Prime (2 * 683 + k ^ 2) :=
  absurd he (by decide)
private theorem exists_684 (he : 684 % 2 = 0) (hc : ¬ Nat.Prime (2 * 684 + 1)) :
    ∃ k, 1 ≤ k ∧ k ≤ 684 ∧ k % 2 = 1 ∧ Nat.Prime (2 * 684 + k ^ 2) :=
  ⟨11, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_685 (he : 685 % 2 = 0) (hc : ¬ Nat.Prime (2 * 685 + 1)) :
    ∃ k, 1 ≤ k ∧ k ≤ 685 ∧ k % 2 = 1 ∧ Nat.Prime (2 * 685 + k ^ 2) :=
  absurd he (by decide)
private theorem exists_686 (he : 686 % 2 = 0) (hc : ¬ Nat.Prime (2 * 686 + 1)) :
    ∃ k, 1 ≤ k ∧ k ≤ 686 ∧ k % 2 = 1 ∧ Nat.Prime (2 * 686 + k ^ 2) :=
  absurd (by norm_num) hc
private theorem exists_687 (he : 687 % 2 = 0) (hc : ¬ Nat.Prime (2 * 687 + 1)) :
    ∃ k, 1 ≤ k ∧ k ≤ 687 ∧ k % 2 = 1 ∧ Nat.Prime (2 * 687 + k ^ 2) :=
  absurd he (by decide)
private theorem exists_688 (he : 688 % 2 = 0) (hc : ¬ Nat.Prime (2 * 688 + 1)) :
    ∃ k, 1 ≤ k ∧ k ≤ 688 ∧ k % 2 = 1 ∧ Nat.Prime (2 * 688 + k ^ 2) :=
  ⟨15, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_689 (he : 689 % 2 = 0) (hc : ¬ Nat.Prime (2 * 689 + 1)) :
    ∃ k, 1 ≤ k ∧ k ≤ 689 ∧ k % 2 = 1 ∧ Nat.Prime (2 * 689 + k ^ 2) :=
  absurd he (by decide)
private theorem exists_690 (he : 690 % 2 = 0) (hc : ¬ Nat.Prime (2 * 690 + 1)) :
    ∃ k, 1 ≤ k ∧ k ≤ 690 ∧ k % 2 = 1 ∧ Nat.Prime (2 * 690 + k ^ 2) :=
  absurd (by norm_num) hc
private theorem exists_691 (he : 691 % 2 = 0) (hc : ¬ Nat.Prime (2 * 691 + 1)) :
    ∃ k, 1 ≤ k ∧ k ≤ 691 ∧ k % 2 = 1 ∧ Nat.Prime (2 * 691 + k ^ 2) :=
  absurd he (by decide)
private theorem exists_692 (he : 692 % 2 = 0) (hc : ¬ Nat.Prime (2 * 692 + 1)) :
    ∃ k, 1 ≤ k ∧ k ≤ 692 ∧ k % 2 = 1 ∧ Nat.Prime (2 * 692 + k ^ 2) :=
  ⟨5, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_693 (he : 693 % 2 = 0) (hc : ¬ Nat.Prime (2 * 693 + 1)) :
    ∃ k, 1 ≤ k ∧ k ≤ 693 ∧ k % 2 = 1 ∧ Nat.Prime (2 * 693 + k ^ 2) :=
  absurd he (by decide)
private theorem exists_694 (he : 694 % 2 = 0) (hc : ¬ Nat.Prime (2 * 694 + 1)) :
    ∃ k, 1 ≤ k ∧ k ≤ 694 ∧ k % 2 = 1 ∧ Nat.Prime (2 * 694 + k ^ 2) :=
  ⟨15, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_695 (he : 695 % 2 = 0) (hc : ¬ Nat.Prime (2 * 695 + 1)) :
    ∃ k, 1 ≤ k ∧ k ≤ 695 ∧ k % 2 = 1 ∧ Nat.Prime (2 * 695 + k ^ 2) :=
  absurd he (by decide)
private theorem exists_696 (he : 696 % 2 = 0) (hc : ¬ Nat.Prime (2 * 696 + 1)) :
    ∃ k, 1 ≤ k ∧ k ≤ 696 ∧ k % 2 = 1 ∧ Nat.Prime (2 * 696 + k ^ 2) :=
  ⟨19, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_697 (he : 697 % 2 = 0) (hc : ¬ Nat.Prime (2 * 697 + 1)) :
    ∃ k, 1 ≤ k ∧ k ≤ 697 ∧ k % 2 = 1 ∧ Nat.Prime (2 * 697 + k ^ 2) :=
  absurd he (by decide)
private theorem exists_698 (he : 698 % 2 = 0) (hc : ¬ Nat.Prime (2 * 698 + 1)) :
    ∃ k, 1 ≤ k ∧ k ≤ 698 ∧ k % 2 = 1 ∧ Nat.Prime (2 * 698 + k ^ 2) :=
  ⟨15, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_699 (he : 699 % 2 = 0) (hc : ¬ Nat.Prime (2 * 699 + 1)) :
    ∃ k, 1 ≤ k ∧ k ≤ 699 ∧ k % 2 = 1 ∧ Nat.Prime (2 * 699 + k ^ 2) :=
  absurd he (by decide)
private theorem exists_700 (he : 700 % 2 = 0) (hc : ¬ Nat.Prime (2 * 700 + 1)) :
    ∃ k, 1 ≤ k ∧ k ≤ 700 ∧ k % 2 = 1 ∧ Nat.Prime (2 * 700 + k ^ 2) :=
  ⟨3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_701 (he : 701 % 2 = 0) (hc : ¬ Nat.Prime (2 * 701 + 1)) :
    ∃ k, 1 ≤ k ∧ k ≤ 701 ∧ k % 2 = 1 ∧ Nat.Prime (2 * 701 + k ^ 2) :=
  absurd he (by decide)
private theorem exists_702 (he : 702 % 2 = 0) (hc : ¬ Nat.Prime (2 * 702 + 1)) :
    ∃ k, 1 ≤ k ∧ k ≤ 702 ∧ k % 2 = 1 ∧ Nat.Prime (2 * 702 + k ^ 2) :=
  ⟨5, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_703 (he : 703 % 2 = 0) (hc : ¬ Nat.Prime (2 * 703 + 1)) :
    ∃ k, 1 ≤ k ∧ k ≤ 703 ∧ k % 2 = 1 ∧ Nat.Prime (2 * 703 + k ^ 2) :=
  absurd he (by decide)
private theorem exists_704 (he : 704 % 2 = 0) (hc : ¬ Nat.Prime (2 * 704 + 1)) :
    ∃ k, 1 ≤ k ∧ k ≤ 704 ∧ k % 2 = 1 ∧ Nat.Prime (2 * 704 + k ^ 2) :=
  absurd (by norm_num) hc
private theorem exists_705 (he : 705 % 2 = 0) (hc : ¬ Nat.Prime (2 * 705 + 1)) :
    ∃ k, 1 ≤ k ∧ k ≤ 705 ∧ k % 2 = 1 ∧ Nat.Prime (2 * 705 + k ^ 2) :=
  absurd he (by decide)
private theorem exists_706 (he : 706 % 2 = 0) (hc : ¬ Nat.Prime (2 * 706 + 1)) :
    ∃ k, 1 ≤ k ∧ k ≤ 706 ∧ k % 2 = 1 ∧ Nat.Prime (2 * 706 + k ^ 2) :=
  ⟨9, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_707 (he : 707 % 2 = 0) (hc : ¬ Nat.Prime (2 * 707 + 1)) :
    ∃ k, 1 ≤ k ∧ k ≤ 707 ∧ k % 2 = 1 ∧ Nat.Prime (2 * 707 + k ^ 2) :=
  absurd he (by decide)
private theorem exists_708 (he : 708 % 2 = 0) (hc : ¬ Nat.Prime (2 * 708 + 1)) :
    ∃ k, 1 ≤ k ∧ k ≤ 708 ∧ k % 2 = 1 ∧ Nat.Prime (2 * 708 + k ^ 2) :=
  ⟨19, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_709 (he : 709 % 2 = 0) (hc : ¬ Nat.Prime (2 * 709 + 1)) :
    ∃ k, 1 ≤ k ∧ k ≤ 709 ∧ k % 2 = 1 ∧ Nat.Prime (2 * 709 + k ^ 2) :=
  absurd he (by decide)
private theorem exists_710 (he : 710 % 2 = 0) (hc : ¬ Nat.Prime (2 * 710 + 1)) :
    ∃ k, 1 ≤ k ∧ k ≤ 710 ∧ k % 2 = 1 ∧ Nat.Prime (2 * 710 + k ^ 2) :=
  ⟨3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_711 (he : 711 % 2 = 0) (hc : ¬ Nat.Prime (2 * 711 + 1)) :
    ∃ k, 1 ≤ k ∧ k ≤ 711 ∧ k % 2 = 1 ∧ Nat.Prime (2 * 711 + k ^ 2) :=
  absurd he (by decide)
private theorem exists_712 (he : 712 % 2 = 0) (hc : ¬ Nat.Prime (2 * 712 + 1)) :
    ∃ k, 1 ≤ k ∧ k ≤ 712 ∧ k % 2 = 1 ∧ Nat.Prime (2 * 712 + k ^ 2) :=
  ⟨3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_713 (he : 713 % 2 = 0) (hc : ¬ Nat.Prime (2 * 713 + 1)) :
    ∃ k, 1 ≤ k ∧ k ≤ 713 ∧ k % 2 = 1 ∧ Nat.Prime (2 * 713 + k ^ 2) :=
  absurd he (by decide)
private theorem exists_714 (he : 714 % 2 = 0) (hc : ¬ Nat.Prime (2 * 714 + 1)) :
    ∃ k, 1 ≤ k ∧ k ≤ 714 ∧ k % 2 = 1 ∧ Nat.Prime (2 * 714 + k ^ 2) :=
  absurd (by norm_num) hc
private theorem exists_715 (he : 715 % 2 = 0) (hc : ¬ Nat.Prime (2 * 715 + 1)) :
    ∃ k, 1 ≤ k ∧ k ≤ 715 ∧ k % 2 = 1 ∧ Nat.Prime (2 * 715 + k ^ 2) :=
  absurd he (by decide)
private theorem exists_716 (he : 716 % 2 = 0) (hc : ¬ Nat.Prime (2 * 716 + 1)) :
    ∃ k, 1 ≤ k ∧ k ≤ 716 ∧ k % 2 = 1 ∧ Nat.Prime (2 * 716 + k ^ 2) :=
  absurd (by norm_num) hc
private theorem exists_717 (he : 717 % 2 = 0) (hc : ¬ Nat.Prime (2 * 717 + 1)) :
    ∃ k, 1 ≤ k ∧ k ≤ 717 ∧ k % 2 = 1 ∧ Nat.Prime (2 * 717 + k ^ 2) :=
  absurd he (by decide)
private theorem exists_718 (he : 718 % 2 = 0) (hc : ¬ Nat.Prime (2 * 718 + 1)) :
    ∃ k, 1 ≤ k ∧ k ≤ 718 ∧ k % 2 = 1 ∧ Nat.Prime (2 * 718 + k ^ 2) :=
  ⟨21, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_719 (he : 719 % 2 = 0) (hc : ¬ Nat.Prime (2 * 719 + 1)) :
    ∃ k, 1 ≤ k ∧ k ≤ 719 ∧ k % 2 = 1 ∧ Nat.Prime (2 * 719 + k ^ 2) :=
  absurd he (by decide)
private theorem exists_720 (he : 720 % 2 = 0) (hc : ¬ Nat.Prime (2 * 720 + 1)) :
    ∃ k, 1 ≤ k ∧ k ≤ 720 ∧ k % 2 = 1 ∧ Nat.Prime (2 * 720 + k ^ 2) :=
  ⟨7, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_721 (he : 721 % 2 = 0) (hc : ¬ Nat.Prime (2 * 721 + 1)) :
    ∃ k, 1 ≤ k ∧ k ≤ 721 ∧ k % 2 = 1 ∧ Nat.Prime (2 * 721 + k ^ 2) :=
  absurd he (by decide)
private theorem exists_722 (he : 722 % 2 = 0) (hc : ¬ Nat.Prime (2 * 722 + 1)) :
    ∃ k, 1 ≤ k ∧ k ≤ 722 ∧ k % 2 = 1 ∧ Nat.Prime (2 * 722 + k ^ 2) :=
  ⟨3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_723 (he : 723 % 2 = 0) (hc : ¬ Nat.Prime (2 * 723 + 1)) :
    ∃ k, 1 ≤ k ∧ k ≤ 723 ∧ k % 2 = 1 ∧ Nat.Prime (2 * 723 + k ^ 2) :=
  absurd he (by decide)
private theorem exists_724 (he : 724 % 2 = 0) (hc : ¬ Nat.Prime (2 * 724 + 1)) :
    ∃ k, 1 ≤ k ∧ k ≤ 724 ∧ k % 2 = 1 ∧ Nat.Prime (2 * 724 + k ^ 2) :=
  ⟨21, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_725 (he : 725 % 2 = 0) (hc : ¬ Nat.Prime (2 * 725 + 1)) :
    ∃ k, 1 ≤ k ∧ k ≤ 725 ∧ k % 2 = 1 ∧ Nat.Prime (2 * 725 + k ^ 2) :=
  absurd he (by decide)
private theorem exists_726 (he : 726 % 2 = 0) (hc : ¬ Nat.Prime (2 * 726 + 1)) :
    ∃ k, 1 ≤ k ∧ k ≤ 726 ∧ k % 2 = 1 ∧ Nat.Prime (2 * 726 + k ^ 2) :=
  absurd (by norm_num) hc
private theorem exists_727 (he : 727 % 2 = 0) (hc : ¬ Nat.Prime (2 * 727 + 1)) :
    ∃ k, 1 ≤ k ∧ k ≤ 727 ∧ k % 2 = 1 ∧ Nat.Prime (2 * 727 + k ^ 2) :=
  absurd he (by decide)
private theorem exists_728 (he : 728 % 2 = 0) (hc : ¬ Nat.Prime (2 * 728 + 1)) :
    ∃ k, 1 ≤ k ∧ k ≤ 728 ∧ k % 2 = 1 ∧ Nat.Prime (2 * 728 + k ^ 2) :=
  ⟨5, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_729 (he : 729 % 2 = 0) (hc : ¬ Nat.Prime (2 * 729 + 1)) :
    ∃ k, 1 ≤ k ∧ k ≤ 729 ∧ k % 2 = 1 ∧ Nat.Prime (2 * 729 + k ^ 2) :=
  absurd he (by decide)
private theorem exists_730 (he : 730 % 2 = 0) (hc : ¬ Nat.Prime (2 * 730 + 1)) :
    ∃ k, 1 ≤ k ∧ k ≤ 730 ∧ k % 2 = 1 ∧ Nat.Prime (2 * 730 + k ^ 2) :=
  ⟨21, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_731 (he : 731 % 2 = 0) (hc : ¬ Nat.Prime (2 * 731 + 1)) :
    ∃ k, 1 ≤ k ∧ k ≤ 731 ∧ k % 2 = 1 ∧ Nat.Prime (2 * 731 + k ^ 2) :=
  absurd he (by decide)
private theorem exists_732 (he : 732 % 2 = 0) (hc : ¬ Nat.Prime (2 * 732 + 1)) :
    ∃ k, 1 ≤ k ∧ k ≤ 732 ∧ k % 2 = 1 ∧ Nat.Prime (2 * 732 + k ^ 2) :=
  ⟨5, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_733 (he : 733 % 2 = 0) (hc : ¬ Nat.Prime (2 * 733 + 1)) :
    ∃ k, 1 ≤ k ∧ k ≤ 733 ∧ k % 2 = 1 ∧ Nat.Prime (2 * 733 + k ^ 2) :=
  absurd he (by decide)
private theorem exists_734 (he : 734 % 2 = 0) (hc : ¬ Nat.Prime (2 * 734 + 1)) :
    ∃ k, 1 ≤ k ∧ k ≤ 734 ∧ k % 2 = 1 ∧ Nat.Prime (2 * 734 + k ^ 2) :=
  ⟨5, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_735 (he : 735 % 2 = 0) (hc : ¬ Nat.Prime (2 * 735 + 1)) :
    ∃ k, 1 ≤ k ∧ k ≤ 735 ∧ k % 2 = 1 ∧ Nat.Prime (2 * 735 + k ^ 2) :=
  absurd he (by decide)
private theorem exists_736 (he : 736 % 2 = 0) (hc : ¬ Nat.Prime (2 * 736 + 1)) :
    ∃ k, 1 ≤ k ∧ k ≤ 736 ∧ k % 2 = 1 ∧ Nat.Prime (2 * 736 + k ^ 2) :=
  ⟨3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_737 (he : 737 % 2 = 0) (hc : ¬ Nat.Prime (2 * 737 + 1)) :
    ∃ k, 1 ≤ k ∧ k ≤ 737 ∧ k % 2 = 1 ∧ Nat.Prime (2 * 737 + k ^ 2) :=
  absurd he (by decide)
private theorem exists_738 (he : 738 % 2 = 0) (hc : ¬ Nat.Prime (2 * 738 + 1)) :
    ∃ k, 1 ≤ k ∧ k ≤ 738 ∧ k % 2 = 1 ∧ Nat.Prime (2 * 738 + k ^ 2) :=
  ⟨11, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_739 (he : 739 % 2 = 0) (hc : ¬ Nat.Prime (2 * 739 + 1)) :
    ∃ k, 1 ≤ k ∧ k ≤ 739 ∧ k % 2 = 1 ∧ Nat.Prime (2 * 739 + k ^ 2) :=
  absurd he (by decide)
private theorem exists_740 (he : 740 % 2 = 0) (hc : ¬ Nat.Prime (2 * 740 + 1)) :
    ∃ k, 1 ≤ k ∧ k ≤ 740 ∧ k % 2 = 1 ∧ Nat.Prime (2 * 740 + k ^ 2) :=
  absurd (by norm_num) hc
private theorem exists_741 (he : 741 % 2 = 0) (hc : ¬ Nat.Prime (2 * 741 + 1)) :
    ∃ k, 1 ≤ k ∧ k ≤ 741 ∧ k % 2 = 1 ∧ Nat.Prime (2 * 741 + k ^ 2) :=
  absurd he (by decide)
private theorem exists_742 (he : 742 % 2 = 0) (hc : ¬ Nat.Prime (2 * 742 + 1)) :
    ∃ k, 1 ≤ k ∧ k ≤ 742 ∧ k % 2 = 1 ∧ Nat.Prime (2 * 742 + k ^ 2) :=
  ⟨3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_743 (he : 743 % 2 = 0) (hc : ¬ Nat.Prime (2 * 743 + 1)) :
    ∃ k, 1 ≤ k ∧ k ≤ 743 ∧ k % 2 = 1 ∧ Nat.Prime (2 * 743 + k ^ 2) :=
  absurd he (by decide)
private theorem exists_744 (he : 744 % 2 = 0) (hc : ¬ Nat.Prime (2 * 744 + 1)) :
    ∃ k, 1 ≤ k ∧ k ≤ 744 ∧ k % 2 = 1 ∧ Nat.Prime (2 * 744 + k ^ 2) :=
  absurd (by norm_num) hc
private theorem exists_745 (he : 745 % 2 = 0) (hc : ¬ Nat.Prime (2 * 745 + 1)) :
    ∃ k, 1 ≤ k ∧ k ≤ 745 ∧ k % 2 = 1 ∧ Nat.Prime (2 * 745 + k ^ 2) :=
  absurd he (by decide)
private theorem exists_746 (he : 746 % 2 = 0) (hc : ¬ Nat.Prime (2 * 746 + 1)) :
    ∃ k, 1 ≤ k ∧ k ≤ 746 ∧ k % 2 = 1 ∧ Nat.Prime (2 * 746 + k ^ 2) :=
  absurd (by norm_num) hc
private theorem exists_747 (he : 747 % 2 = 0) (hc : ¬ Nat.Prime (2 * 747 + 1)) :
    ∃ k, 1 ≤ k ∧ k ≤ 747 ∧ k % 2 = 1 ∧ Nat.Prime (2 * 747 + k ^ 2) :=
  absurd he (by decide)
private theorem exists_748 (he : 748 % 2 = 0) (hc : ¬ Nat.Prime (2 * 748 + 1)) :
    ∃ k, 1 ≤ k ∧ k ≤ 748 ∧ k % 2 = 1 ∧ Nat.Prime (2 * 748 + k ^ 2) :=
  ⟨15, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_749 (he : 749 % 2 = 0) (hc : ¬ Nat.Prime (2 * 749 + 1)) :
    ∃ k, 1 ≤ k ∧ k ≤ 749 ∧ k % 2 = 1 ∧ Nat.Prime (2 * 749 + k ^ 2) :=
  absurd he (by decide)
private theorem exists_750 (he : 750 % 2 = 0) (hc : ¬ Nat.Prime (2 * 750 + 1)) :
    ∃ k, 1 ≤ k ∧ k ≤ 750 ∧ k % 2 = 1 ∧ Nat.Prime (2 * 750 + k ^ 2) :=
  ⟨7, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_751 (he : 751 % 2 = 0) (hc : ¬ Nat.Prime (2 * 751 + 1)) :
    ∃ k, 1 ≤ k ∧ k ≤ 751 ∧ k % 2 = 1 ∧ Nat.Prime (2 * 751 + k ^ 2) :=
  absurd he (by decide)
private theorem exists_752 (he : 752 % 2 = 0) (hc : ¬ Nat.Prime (2 * 752 + 1)) :
    ∃ k, 1 ≤ k ∧ k ≤ 752 ∧ k % 2 = 1 ∧ Nat.Prime (2 * 752 + k ^ 2) :=
  ⟨7, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_753 (he : 753 % 2 = 0) (hc : ¬ Nat.Prime (2 * 753 + 1)) :
    ∃ k, 1 ≤ k ∧ k ≤ 753 ∧ k % 2 = 1 ∧ Nat.Prime (2 * 753 + k ^ 2) :=
  absurd he (by decide)
private theorem exists_754 (he : 754 % 2 = 0) (hc : ¬ Nat.Prime (2 * 754 + 1)) :
    ∃ k, 1 ≤ k ∧ k ≤ 754 ∧ k % 2 = 1 ∧ Nat.Prime (2 * 754 + k ^ 2) :=
  ⟨15, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_755 (he : 755 % 2 = 0) (hc : ¬ Nat.Prime (2 * 755 + 1)) :
    ∃ k, 1 ≤ k ∧ k ≤ 755 ∧ k % 2 = 1 ∧ Nat.Prime (2 * 755 + k ^ 2) :=
  absurd he (by decide)
private theorem exists_756 (he : 756 % 2 = 0) (hc : ¬ Nat.Prime (2 * 756 + 1)) :
    ∃ k, 1 ≤ k ∧ k ≤ 756 ∧ k % 2 = 1 ∧ Nat.Prime (2 * 756 + k ^ 2) :=
  ⟨17, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_757 (he : 757 % 2 = 0) (hc : ¬ Nat.Prime (2 * 757 + 1)) :
    ∃ k, 1 ≤ k ∧ k ≤ 757 ∧ k % 2 = 1 ∧ Nat.Prime (2 * 757 + k ^ 2) :=
  absurd he (by decide)
private theorem exists_758 (he : 758 % 2 = 0) (hc : ¬ Nat.Prime (2 * 758 + 1)) :
    ∃ k, 1 ≤ k ∧ k ≤ 758 ∧ k % 2 = 1 ∧ Nat.Prime (2 * 758 + k ^ 2) :=
  ⟨9, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_759 (he : 759 % 2 = 0) (hc : ¬ Nat.Prime (2 * 759 + 1)) :
    ∃ k, 1 ≤ k ∧ k ≤ 759 ∧ k % 2 = 1 ∧ Nat.Prime (2 * 759 + k ^ 2) :=
  absurd he (by decide)
private theorem exists_760 (he : 760 % 2 = 0) (hc : ¬ Nat.Prime (2 * 760 + 1)) :
    ∃ k, 1 ≤ k ∧ k ≤ 760 ∧ k % 2 = 1 ∧ Nat.Prime (2 * 760 + k ^ 2) :=
  ⟨9, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_761 (he : 761 % 2 = 0) (hc : ¬ Nat.Prime (2 * 761 + 1)) :
    ∃ k, 1 ≤ k ∧ k ≤ 761 ∧ k % 2 = 1 ∧ Nat.Prime (2 * 761 + k ^ 2) :=
  absurd he (by decide)
private theorem exists_762 (he : 762 % 2 = 0) (hc : ¬ Nat.Prime (2 * 762 + 1)) :
    ∃ k, 1 ≤ k ∧ k ≤ 762 ∧ k % 2 = 1 ∧ Nat.Prime (2 * 762 + k ^ 2) :=
  ⟨5, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_763 (he : 763 % 2 = 0) (hc : ¬ Nat.Prime (2 * 763 + 1)) :
    ∃ k, 1 ≤ k ∧ k ≤ 763 ∧ k % 2 = 1 ∧ Nat.Prime (2 * 763 + k ^ 2) :=
  absurd he (by decide)
private theorem exists_764 (he : 764 % 2 = 0) (hc : ¬ Nat.Prime (2 * 764 + 1)) :
    ∃ k, 1 ≤ k ∧ k ≤ 764 ∧ k % 2 = 1 ∧ Nat.Prime (2 * 764 + k ^ 2) :=
  ⟨5, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_765 (he : 765 % 2 = 0) (hc : ¬ Nat.Prime (2 * 765 + 1)) :
    ∃ k, 1 ≤ k ∧ k ≤ 765 ∧ k % 2 = 1 ∧ Nat.Prime (2 * 765 + k ^ 2) :=
  absurd he (by decide)
private theorem exists_766 (he : 766 % 2 = 0) (hc : ¬ Nat.Prime (2 * 766 + 1)) :
    ∃ k, 1 ≤ k ∧ k ≤ 766 ∧ k % 2 = 1 ∧ Nat.Prime (2 * 766 + k ^ 2) :=
  ⟨9, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_767 (he : 767 % 2 = 0) (hc : ¬ Nat.Prime (2 * 767 + 1)) :
    ∃ k, 1 ≤ k ∧ k ≤ 767 ∧ k % 2 = 1 ∧ Nat.Prime (2 * 767 + k ^ 2) :=
  absurd he (by decide)
private theorem exists_768 (he : 768 % 2 = 0) (hc : ¬ Nat.Prime (2 * 768 + 1)) :
    ∃ k, 1 ≤ k ∧ k ≤ 768 ∧ k % 2 = 1 ∧ Nat.Prime (2 * 768 + k ^ 2) :=
  ⟨11, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_769 (he : 769 % 2 = 0) (hc : ¬ Nat.Prime (2 * 769 + 1)) :
    ∃ k, 1 ≤ k ∧ k ≤ 769 ∧ k % 2 = 1 ∧ Nat.Prime (2 * 769 + k ^ 2) :=
  absurd he (by decide)
private theorem exists_770 (he : 770 % 2 = 0) (hc : ¬ Nat.Prime (2 * 770 + 1)) :
    ∃ k, 1 ≤ k ∧ k ≤ 770 ∧ k % 2 = 1 ∧ Nat.Prime (2 * 770 + k ^ 2) :=
  ⟨3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_771 (he : 771 % 2 = 0) (hc : ¬ Nat.Prime (2 * 771 + 1)) :
    ∃ k, 1 ≤ k ∧ k ≤ 771 ∧ k % 2 = 1 ∧ Nat.Prime (2 * 771 + k ^ 2) :=
  absurd he (by decide)
private theorem exists_772 (he : 772 % 2 = 0) (hc : ¬ Nat.Prime (2 * 772 + 1)) :
    ∃ k, 1 ≤ k ∧ k ≤ 772 ∧ k % 2 = 1 ∧ Nat.Prime (2 * 772 + k ^ 2) :=
  ⟨3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_773 (he : 773 % 2 = 0) (hc : ¬ Nat.Prime (2 * 773 + 1)) :
    ∃ k, 1 ≤ k ∧ k ≤ 773 ∧ k % 2 = 1 ∧ Nat.Prime (2 * 773 + k ^ 2) :=
  absurd he (by decide)
private theorem exists_774 (he : 774 % 2 = 0) (hc : ¬ Nat.Prime (2 * 774 + 1)) :
    ∃ k, 1 ≤ k ∧ k ≤ 774 ∧ k % 2 = 1 ∧ Nat.Prime (2 * 774 + k ^ 2) :=
  absurd (by norm_num) hc
private theorem exists_775 (he : 775 % 2 = 0) (hc : ¬ Nat.Prime (2 * 775 + 1)) :
    ∃ k, 1 ≤ k ∧ k ≤ 775 ∧ k % 2 = 1 ∧ Nat.Prime (2 * 775 + k ^ 2) :=
  absurd he (by decide)
private theorem exists_776 (he : 776 % 2 = 0) (hc : ¬ Nat.Prime (2 * 776 + 1)) :
    ∃ k, 1 ≤ k ∧ k ≤ 776 ∧ k % 2 = 1 ∧ Nat.Prime (2 * 776 + k ^ 2) :=
  absurd (by norm_num) hc
private theorem exists_777 (he : 777 % 2 = 0) (hc : ¬ Nat.Prime (2 * 777 + 1)) :
    ∃ k, 1 ≤ k ∧ k ≤ 777 ∧ k % 2 = 1 ∧ Nat.Prime (2 * 777 + k ^ 2) :=
  absurd he (by decide)
private theorem exists_778 (he : 778 % 2 = 0) (hc : ¬ Nat.Prime (2 * 778 + 1)) :
    ∃ k, 1 ≤ k ∧ k ≤ 778 ∧ k % 2 = 1 ∧ Nat.Prime (2 * 778 + k ^ 2) :=
  ⟨9, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_779 (he : 779 % 2 = 0) (hc : ¬ Nat.Prime (2 * 779 + 1)) :
    ∃ k, 1 ≤ k ∧ k ≤ 779 ∧ k % 2 = 1 ∧ Nat.Prime (2 * 779 + k ^ 2) :=
  absurd he (by decide)
private theorem exists_780 (he : 780 % 2 = 0) (hc : ¬ Nat.Prime (2 * 780 + 1)) :
    ∃ k, 1 ≤ k ∧ k ≤ 780 ∧ k % 2 = 1 ∧ Nat.Prime (2 * 780 + k ^ 2) :=
  ⟨7, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_781 (he : 781 % 2 = 0) (hc : ¬ Nat.Prime (2 * 781 + 1)) :
    ∃ k, 1 ≤ k ∧ k ≤ 781 ∧ k % 2 = 1 ∧ Nat.Prime (2 * 781 + k ^ 2) :=
  absurd he (by decide)
private theorem exists_782 (he : 782 % 2 = 0) (hc : ¬ Nat.Prime (2 * 782 + 1)) :
    ∃ k, 1 ≤ k ∧ k ≤ 782 ∧ k % 2 = 1 ∧ Nat.Prime (2 * 782 + k ^ 2) :=
  ⟨7, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_783 (he : 783 % 2 = 0) (hc : ¬ Nat.Prime (2 * 783 + 1)) :
    ∃ k, 1 ≤ k ∧ k ≤ 783 ∧ k % 2 = 1 ∧ Nat.Prime (2 * 783 + k ^ 2) :=
  absurd he (by decide)
private theorem exists_784 (he : 784 % 2 = 0) (hc : ¬ Nat.Prime (2 * 784 + 1)) :
    ∃ k, 1 ≤ k ∧ k ≤ 784 ∧ k % 2 = 1 ∧ Nat.Prime (2 * 784 + k ^ 2) :=
  ⟨27, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_785 (he : 785 % 2 = 0) (hc : ¬ Nat.Prime (2 * 785 + 1)) :
    ∃ k, 1 ≤ k ∧ k ≤ 785 ∧ k % 2 = 1 ∧ Nat.Prime (2 * 785 + k ^ 2) :=
  absurd he (by decide)
private theorem exists_786 (he : 786 % 2 = 0) (hc : ¬ Nat.Prime (2 * 786 + 1)) :
    ∃ k, 1 ≤ k ∧ k ≤ 786 ∧ k % 2 = 1 ∧ Nat.Prime (2 * 786 + k ^ 2) :=
  ⟨5, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_787 (he : 787 % 2 = 0) (hc : ¬ Nat.Prime (2 * 787 + 1)) :
    ∃ k, 1 ≤ k ∧ k ≤ 787 ∧ k % 2 = 1 ∧ Nat.Prime (2 * 787 + k ^ 2) :=
  absurd he (by decide)
private theorem exists_788 (he : 788 % 2 = 0) (hc : ¬ Nat.Prime (2 * 788 + 1)) :
    ∃ k, 1 ≤ k ∧ k ≤ 788 ∧ k % 2 = 1 ∧ Nat.Prime (2 * 788 + k ^ 2) :=
  ⟨5, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_789 (he : 789 % 2 = 0) (hc : ¬ Nat.Prime (2 * 789 + 1)) :
    ∃ k, 1 ≤ k ∧ k ≤ 789 ∧ k % 2 = 1 ∧ Nat.Prime (2 * 789 + k ^ 2) :=
  absurd he (by decide)
private theorem exists_790 (he : 790 % 2 = 0) (hc : ¬ Nat.Prime (2 * 790 + 1)) :
    ∃ k, 1 ≤ k ∧ k ≤ 790 ∧ k % 2 = 1 ∧ Nat.Prime (2 * 790 + k ^ 2) :=
  ⟨27, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_791 (he : 791 % 2 = 0) (hc : ¬ Nat.Prime (2 * 791 + 1)) :
    ∃ k, 1 ≤ k ∧ k ≤ 791 ∧ k % 2 = 1 ∧ Nat.Prime (2 * 791 + k ^ 2) :=
  absurd he (by decide)
private theorem exists_792 (he : 792 % 2 = 0) (hc : ¬ Nat.Prime (2 * 792 + 1)) :
    ∃ k, 1 ≤ k ∧ k ≤ 792 ∧ k % 2 = 1 ∧ Nat.Prime (2 * 792 + k ^ 2) :=
  ⟨5, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_793 (he : 793 % 2 = 0) (hc : ¬ Nat.Prime (2 * 793 + 1)) :
    ∃ k, 1 ≤ k ∧ k ≤ 793 ∧ k % 2 = 1 ∧ Nat.Prime (2 * 793 + k ^ 2) :=
  absurd he (by decide)
private theorem exists_794 (he : 794 % 2 = 0) (hc : ¬ Nat.Prime (2 * 794 + 1)) :
    ∃ k, 1 ≤ k ∧ k ≤ 794 ∧ k % 2 = 1 ∧ Nat.Prime (2 * 794 + k ^ 2) :=
  ⟨3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_795 (he : 795 % 2 = 0) (hc : ¬ Nat.Prime (2 * 795 + 1)) :
    ∃ k, 1 ≤ k ∧ k ≤ 795 ∧ k % 2 = 1 ∧ Nat.Prime (2 * 795 + k ^ 2) :=
  absurd he (by decide)
private theorem exists_796 (he : 796 % 2 = 0) (hc : ¬ Nat.Prime (2 * 796 + 1)) :
    ∃ k, 1 ≤ k ∧ k ≤ 796 ∧ k % 2 = 1 ∧ Nat.Prime (2 * 796 + k ^ 2) :=
  ⟨3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_797 (he : 797 % 2 = 0) (hc : ¬ Nat.Prime (2 * 797 + 1)) :
    ∃ k, 1 ≤ k ∧ k ≤ 797 ∧ k % 2 = 1 ∧ Nat.Prime (2 * 797 + k ^ 2) :=
  absurd he (by decide)
private theorem exists_798 (he : 798 % 2 = 0) (hc : ¬ Nat.Prime (2 * 798 + 1)) :
    ∃ k, 1 ≤ k ∧ k ≤ 798 ∧ k % 2 = 1 ∧ Nat.Prime (2 * 798 + k ^ 2) :=
  absurd (by norm_num) hc
private theorem exists_799 (he : 799 % 2 = 0) (hc : ¬ Nat.Prime (2 * 799 + 1)) :
    ∃ k, 1 ≤ k ∧ k ≤ 799 ∧ k % 2 = 1 ∧ Nat.Prime (2 * 799 + k ^ 2) :=
  absurd he (by decide)
private theorem exists_800 (he : 800 % 2 = 0) (hc : ¬ Nat.Prime (2 * 800 + 1)) :
    ∃ k, 1 ≤ k ∧ k ≤ 800 ∧ k % 2 = 1 ∧ Nat.Prime (2 * 800 + k ^ 2) :=
  absurd (by norm_num) hc

private theorem block_651_675 (n : ℕ) (hlo : 651 ≤ n) (hhi : n ≤ 675) (h0 : n % 2 = 0) (h1 : ¬ Nat.Prime (2 * n + 1)) :
    ∃ k, 1 ≤ k ∧ k ≤ n ∧ k % 2 = 1 ∧ Nat.Prime (2 * n + k ^ 2) := by
  interval_cases n
  · exact exists_651 h0 h1
  · exact exists_652 h0 h1
  · exact exists_653 h0 h1
  · exact exists_654 h0 h1
  · exact exists_655 h0 h1
  · exact exists_656 h0 h1
  · exact exists_657 h0 h1
  · exact exists_658 h0 h1
  · exact exists_659 h0 h1
  · exact exists_660 h0 h1
  · exact exists_661 h0 h1
  · exact exists_662 h0 h1
  · exact exists_663 h0 h1
  · exact exists_664 h0 h1
  · exact exists_665 h0 h1
  · exact exists_666 h0 h1
  · exact exists_667 h0 h1
  · exact exists_668 h0 h1
  · exact exists_669 h0 h1
  · exact exists_670 h0 h1
  · exact exists_671 h0 h1
  · exact exists_672 h0 h1
  · exact exists_673 h0 h1
  · exact exists_674 h0 h1
  · exact exists_675 h0 h1
private theorem block_676_700 (n : ℕ) (hlo : 676 ≤ n) (hhi : n ≤ 700) (h0 : n % 2 = 0) (h1 : ¬ Nat.Prime (2 * n + 1)) :
    ∃ k, 1 ≤ k ∧ k ≤ n ∧ k % 2 = 1 ∧ Nat.Prime (2 * n + k ^ 2) := by
  interval_cases n
  · exact exists_676 h0 h1
  · exact exists_677 h0 h1
  · exact exists_678 h0 h1
  · exact exists_679 h0 h1
  · exact exists_680 h0 h1
  · exact exists_681 h0 h1
  · exact exists_682 h0 h1
  · exact exists_683 h0 h1
  · exact exists_684 h0 h1
  · exact exists_685 h0 h1
  · exact exists_686 h0 h1
  · exact exists_687 h0 h1
  · exact exists_688 h0 h1
  · exact exists_689 h0 h1
  · exact exists_690 h0 h1
  · exact exists_691 h0 h1
  · exact exists_692 h0 h1
  · exact exists_693 h0 h1
  · exact exists_694 h0 h1
  · exact exists_695 h0 h1
  · exact exists_696 h0 h1
  · exact exists_697 h0 h1
  · exact exists_698 h0 h1
  · exact exists_699 h0 h1
  · exact exists_700 h0 h1
private theorem block_701_725 (n : ℕ) (hlo : 701 ≤ n) (hhi : n ≤ 725) (h0 : n % 2 = 0) (h1 : ¬ Nat.Prime (2 * n + 1)) :
    ∃ k, 1 ≤ k ∧ k ≤ n ∧ k % 2 = 1 ∧ Nat.Prime (2 * n + k ^ 2) := by
  interval_cases n
  · exact exists_701 h0 h1
  · exact exists_702 h0 h1
  · exact exists_703 h0 h1
  · exact exists_704 h0 h1
  · exact exists_705 h0 h1
  · exact exists_706 h0 h1
  · exact exists_707 h0 h1
  · exact exists_708 h0 h1
  · exact exists_709 h0 h1
  · exact exists_710 h0 h1
  · exact exists_711 h0 h1
  · exact exists_712 h0 h1
  · exact exists_713 h0 h1
  · exact exists_714 h0 h1
  · exact exists_715 h0 h1
  · exact exists_716 h0 h1
  · exact exists_717 h0 h1
  · exact exists_718 h0 h1
  · exact exists_719 h0 h1
  · exact exists_720 h0 h1
  · exact exists_721 h0 h1
  · exact exists_722 h0 h1
  · exact exists_723 h0 h1
  · exact exists_724 h0 h1
  · exact exists_725 h0 h1
private theorem block_726_750 (n : ℕ) (hlo : 726 ≤ n) (hhi : n ≤ 750) (h0 : n % 2 = 0) (h1 : ¬ Nat.Prime (2 * n + 1)) :
    ∃ k, 1 ≤ k ∧ k ≤ n ∧ k % 2 = 1 ∧ Nat.Prime (2 * n + k ^ 2) := by
  interval_cases n
  · exact exists_726 h0 h1
  · exact exists_727 h0 h1
  · exact exists_728 h0 h1
  · exact exists_729 h0 h1
  · exact exists_730 h0 h1
  · exact exists_731 h0 h1
  · exact exists_732 h0 h1
  · exact exists_733 h0 h1
  · exact exists_734 h0 h1
  · exact exists_735 h0 h1
  · exact exists_736 h0 h1
  · exact exists_737 h0 h1
  · exact exists_738 h0 h1
  · exact exists_739 h0 h1
  · exact exists_740 h0 h1
  · exact exists_741 h0 h1
  · exact exists_742 h0 h1
  · exact exists_743 h0 h1
  · exact exists_744 h0 h1
  · exact exists_745 h0 h1
  · exact exists_746 h0 h1
  · exact exists_747 h0 h1
  · exact exists_748 h0 h1
  · exact exists_749 h0 h1
  · exact exists_750 h0 h1
private theorem block_751_775 (n : ℕ) (hlo : 751 ≤ n) (hhi : n ≤ 775) (h0 : n % 2 = 0) (h1 : ¬ Nat.Prime (2 * n + 1)) :
    ∃ k, 1 ≤ k ∧ k ≤ n ∧ k % 2 = 1 ∧ Nat.Prime (2 * n + k ^ 2) := by
  interval_cases n
  · exact exists_751 h0 h1
  · exact exists_752 h0 h1
  · exact exists_753 h0 h1
  · exact exists_754 h0 h1
  · exact exists_755 h0 h1
  · exact exists_756 h0 h1
  · exact exists_757 h0 h1
  · exact exists_758 h0 h1
  · exact exists_759 h0 h1
  · exact exists_760 h0 h1
  · exact exists_761 h0 h1
  · exact exists_762 h0 h1
  · exact exists_763 h0 h1
  · exact exists_764 h0 h1
  · exact exists_765 h0 h1
  · exact exists_766 h0 h1
  · exact exists_767 h0 h1
  · exact exists_768 h0 h1
  · exact exists_769 h0 h1
  · exact exists_770 h0 h1
  · exact exists_771 h0 h1
  · exact exists_772 h0 h1
  · exact exists_773 h0 h1
  · exact exists_774 h0 h1
  · exact exists_775 h0 h1
private theorem block_776_800 (n : ℕ) (hlo : 776 ≤ n) (hhi : n ≤ 800) (h0 : n % 2 = 0) (h1 : ¬ Nat.Prime (2 * n + 1)) :
    ∃ k, 1 ≤ k ∧ k ≤ n ∧ k % 2 = 1 ∧ Nat.Prime (2 * n + k ^ 2) := by
  interval_cases n
  · exact exists_776 h0 h1
  · exact exists_777 h0 h1
  · exact exists_778 h0 h1
  · exact exists_779 h0 h1
  · exact exists_780 h0 h1
  · exact exists_781 h0 h1
  · exact exists_782 h0 h1
  · exact exists_783 h0 h1
  · exact exists_784 h0 h1
  · exact exists_785 h0 h1
  · exact exists_786 h0 h1
  · exact exists_787 h0 h1
  · exact exists_788 h0 h1
  · exact exists_789 h0 h1
  · exact exists_790 h0 h1
  · exact exists_791 h0 h1
  · exact exists_792 h0 h1
  · exact exists_793 h0 h1
  · exact exists_794 h0 h1
  · exact exists_795 h0 h1
  · exact exists_796 h0 h1
  · exact exists_797 h0 h1
  · exact exists_798 h0 h1
  · exact exists_799 h0 h1
  · exact exists_800 h0 h1

private theorem of_range (n : ℕ) (hlo : 651 ≤ n) (hN : n ≤ 800) (h0 : n % 2 = 0) (h1 : ¬ Nat.Prime (2 * n + 1)) :
    ∃ k, 1 ≤ k ∧ k ≤ n ∧ k % 2 = 1 ∧ Nat.Prime (2 * n + k ^ 2) := by
  rcases Nat.lt_or_ge n 676 with h676 | h676
  · exact block_651_675 n hlo (Nat.lt_succ_iff.mp h676) h0 h1
  rcases Nat.lt_or_ge n 701 with h701 | h701
  · exact block_676_700 n h676 (Nat.lt_succ_iff.mp h701) h0 h1
  rcases Nat.lt_or_ge n 726 with h726 | h726
  · exact block_701_725 n h701 (Nat.lt_succ_iff.mp h726) h0 h1
  rcases Nat.lt_or_ge n 751 with h751 | h751
  · exact block_726_750 n h726 (Nat.lt_succ_iff.mp h751) h0 h1
  rcases Nat.lt_or_ge n 776 with h776 | h776
  · exact block_751_775 n h751 (Nat.lt_succ_iff.mp h776) h0 h1
  exact block_776_800 n h776 hN h0 h1

def H1 : Prop := ∀ n : ℕ, 650 < n → n ≤ 800 → n % 2 = 0 → ¬ Nat.Prime (2 * n + 1) → ∃ k, 1 ≤ k ∧ k ≤ n ∧ k % 2 = 1 ∧ Nat.Prime (2 * n + k ^ 2)

def H2 : Prop := ∀ n : ℕ, 800 < n → n % 2 = 0 → ¬ Nat.Prime (2 * n + 1) → ∃ k, 1 ≤ k ∧ k ≤ n ∧ k % 2 = 1 ∧ Nat.Prime (2 * n + k ^ 2)

theorem H1_holds : H1 := by
  intro n hlo hhi h0 h1
  have hl : 651 ≤ n := by omega
  exact of_range n hl hhi h0 h1

theorem main : H1 → H2 → OMA.R_oeis_a092951_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 n hlo a0 a1
  by_cases hle : n ≤ 800
  · exact h1 n hlo hle a0 a1
  · exact h2 n (by omega) a0 a1

end OMA.R_oeis_a092951_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

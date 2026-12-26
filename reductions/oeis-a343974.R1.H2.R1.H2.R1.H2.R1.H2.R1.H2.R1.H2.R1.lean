import OMAReductions.R_oeis_a343974_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
import Mathlib

/-! Threshold split for H2 of oeis-a343974.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1 at n = 800 (cases in [651, 800]). -/

namespace OMA.R_oeis_a343974_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

private theorem exists_651 (hnp : ¬ (6 * 651 + 7).Prime) :
    ∃ a b : ℕ, a + b = 651 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  ⟨0, 651, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_652 (hnp : ¬ (6 * 652 + 7).Prime) :
    ∃ a b : ℕ, a + b = 652 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  absurd (by norm_num) hnp
private theorem exists_653 (hnp : ¬ (6 * 653 + 7).Prime) :
    ∃ a b : ℕ, a + b = 653 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  ⟨0, 653, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_654 (hnp : ¬ (6 * 654 + 7).Prime) :
    ∃ a b : ℕ, a + b = 654 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  absurd (by norm_num) hnp
private theorem exists_655 (hnp : ¬ (6 * 655 + 7).Prime) :
    ∃ a b : ℕ, a + b = 655 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  ⟨1, 654, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_656 (hnp : ¬ (6 * 656 + 7).Prime) :
    ∃ a b : ℕ, a + b = 656 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  absurd (by norm_num) hnp
private theorem exists_657 (hnp : ¬ (6 * 657 + 7).Prime) :
    ∃ a b : ℕ, a + b = 657 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  ⟨0, 657, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_658 (hnp : ¬ (6 * 658 + 7).Prime) :
    ∃ a b : ℕ, a + b = 658 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  ⟨1, 657, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_659 (hnp : ¬ (6 * 659 + 7).Prime) :
    ∃ a b : ℕ, a + b = 659 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  ⟨2, 657, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_660 (hnp : ¬ (6 * 660 + 7).Prime) :
    ∃ a b : ℕ, a + b = 660 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  absurd (by norm_num) hnp
private theorem exists_661 (hnp : ¬ (6 * 661 + 7).Prime) :
    ∃ a b : ℕ, a + b = 661 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  ⟨4, 657, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_662 (hnp : ¬ (6 * 662 + 7).Prime) :
    ∃ a b : ℕ, a + b = 662 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  ⟨9, 653, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_663 (hnp : ¬ (6 * 663 + 7).Prime) :
    ∃ a b : ℕ, a + b = 663 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  ⟨6, 657, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_664 (hnp : ¬ (6 * 664 + 7).Prime) :
    ∃ a b : ℕ, a + b = 664 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  ⟨0, 664, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_665 (hnp : ¬ (6 * 665 + 7).Prime) :
    ∃ a b : ℕ, a + b = 665 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  ⟨1, 664, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_666 (hnp : ¬ (6 * 666 + 7).Prime) :
    ∃ a b : ℕ, a + b = 666 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  absurd (by norm_num) hnp
private theorem exists_667 (hnp : ¬ (6 * 667 + 7).Prime) :
    ∃ a b : ℕ, a + b = 667 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  ⟨0, 667, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_668 (hnp : ¬ (6 * 668 + 7).Prime) :
    ∃ a b : ℕ, a + b = 668 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  ⟨0, 668, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_669 (hnp : ¬ (6 * 669 + 7).Prime) :
    ∃ a b : ℕ, a + b = 669 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  absurd (by norm_num) hnp
private theorem exists_670 (hnp : ¬ (6 * 670 + 7).Prime) :
    ∃ a b : ℕ, a + b = 670 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  absurd (by norm_num) hnp
private theorem exists_671 (hnp : ¬ (6 * 671 + 7).Prime) :
    ∃ a b : ℕ, a + b = 671 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  ⟨2, 669, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_672 (hnp : ¬ (6 * 672 + 7).Prime) :
    ∃ a b : ℕ, a + b = 672 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  ⟨4, 668, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_673 (hnp : ¬ (6 * 673 + 7).Prime) :
    ∃ a b : ℕ, a + b = 673 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  ⟨4, 669, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_674 (hnp : ¬ (6 * 674 + 7).Prime) :
    ∃ a b : ℕ, a + b = 674 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  absurd (by norm_num) hnp
private theorem exists_675 (hnp : ¬ (6 * 675 + 7).Prime) :
    ∃ a b : ℕ, a + b = 675 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  absurd (by norm_num) hnp
private theorem exists_676 (hnp : ¬ (6 * 676 + 7).Prime) :
    ∃ a b : ℕ, a + b = 676 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  ⟨2, 674, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_677 (hnp : ¬ (6 * 677 + 7).Prime) :
    ∃ a b : ℕ, a + b = 677 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  ⟨9, 668, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_678 (hnp : ¬ (6 * 678 + 7).Prime) :
    ∃ a b : ℕ, a + b = 678 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  ⟨0, 678, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_679 (hnp : ¬ (6 * 679 + 7).Prime) :
    ∃ a b : ℕ, a + b = 679 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  ⟨0, 679, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_680 (hnp : ¬ (6 * 680 + 7).Prime) :
    ∃ a b : ℕ, a + b = 680 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  ⟨1, 679, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_681 (hnp : ¬ (6 * 681 + 7).Prime) :
    ∃ a b : ℕ, a + b = 681 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  absurd (by norm_num) hnp
private theorem exists_682 (hnp : ¬ (6 * 682 + 7).Prime) :
    ∃ a b : ℕ, a + b = 682 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  absurd (by norm_num) hnp
private theorem exists_683 (hnp : ¬ (6 * 683 + 7).Prime) :
    ∃ a b : ℕ, a + b = 683 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  ⟨2, 681, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_684 (hnp : ¬ (6 * 684 + 7).Prime) :
    ∃ a b : ℕ, a + b = 684 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  absurd (by norm_num) hnp
private theorem exists_685 (hnp : ¬ (6 * 685 + 7).Prime) :
    ∃ a b : ℕ, a + b = 685 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  ⟨4, 681, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_686 (hnp : ¬ (6 * 686 + 7).Prime) :
    ∃ a b : ℕ, a + b = 686 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  ⟨17, 669, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_687 (hnp : ¬ (6 * 687 + 7).Prime) :
    ∃ a b : ℕ, a + b = 687 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  absurd (by norm_num) hnp
private theorem exists_688 (hnp : ¬ (6 * 688 + 7).Prime) :
    ∃ a b : ℕ, a + b = 688 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  ⟨0, 688, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_689 (hnp : ¬ (6 * 689 + 7).Prime) :
    ∃ a b : ℕ, a + b = 689 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  ⟨0, 689, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_690 (hnp : ¬ (6 * 690 + 7).Prime) :
    ∃ a b : ℕ, a + b = 690 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  ⟨1, 689, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_691 (hnp : ¬ (6 * 691 + 7).Prime) :
    ∃ a b : ℕ, a + b = 691 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  absurd (by norm_num) hnp
private theorem exists_692 (hnp : ¬ (6 * 692 + 7).Prime) :
    ∃ a b : ℕ, a + b = 692 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  absurd (by norm_num) hnp
private theorem exists_693 (hnp : ¬ (6 * 693 + 7).Prime) :
    ∃ a b : ℕ, a + b = 693 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  ⟨1, 692, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_694 (hnp : ¬ (6 * 694 + 7).Prime) :
    ∃ a b : ℕ, a + b = 694 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  ⟨2, 692, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_695 (hnp : ¬ (6 * 695 + 7).Prime) :
    ∃ a b : ℕ, a + b = 695 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  absurd (by norm_num) hnp
private theorem exists_696 (hnp : ¬ (6 * 696 + 7).Prime) :
    ∃ a b : ℕ, a + b = 696 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  ⟨4, 692, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_697 (hnp : ¬ (6 * 697 + 7).Prime) :
    ∃ a b : ℕ, a + b = 697 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  ⟨9, 688, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_698 (hnp : ¬ (6 * 698 + 7).Prime) :
    ∃ a b : ℕ, a + b = 698 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  ⟨6, 692, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_699 (hnp : ¬ (6 * 699 + 7).Prime) :
    ∃ a b : ℕ, a + b = 699 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  absurd (by norm_num) hnp
private theorem exists_700 (hnp : ¬ (6 * 700 + 7).Prime) :
    ∃ a b : ℕ, a + b = 700 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  ⟨11, 689, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_701 (hnp : ¬ (6 * 701 + 7).Prime) :
    ∃ a b : ℕ, a + b = 701 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  ⟨0, 701, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_702 (hnp : ¬ (6 * 702 + 7).Prime) :
    ∃ a b : ℕ, a + b = 702 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  absurd (by norm_num) hnp
private theorem exists_703 (hnp : ¬ (6 * 703 + 7).Prime) :
    ∃ a b : ℕ, a + b = 703 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  ⟨1, 702, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_704 (hnp : ¬ (6 * 704 + 7).Prime) :
    ∃ a b : ℕ, a + b = 704 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  absurd (by norm_num) hnp
private theorem exists_705 (hnp : ¬ (6 * 705 + 7).Prime) :
    ∃ a b : ℕ, a + b = 705 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  ⟨1, 704, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_706 (hnp : ¬ (6 * 706 + 7).Prime) :
    ∃ a b : ℕ, a + b = 706 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  absurd (by norm_num) hnp
private theorem exists_707 (hnp : ¬ (6 * 707 + 7).Prime) :
    ∃ a b : ℕ, a + b = 707 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  ⟨1, 706, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_708 (hnp : ¬ (6 * 708 + 7).Prime) :
    ∃ a b : ℕ, a + b = 708 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  ⟨0, 708, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_709 (hnp : ¬ (6 * 709 + 7).Prime) :
    ∃ a b : ℕ, a + b = 709 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  absurd (by norm_num) hnp
private theorem exists_710 (hnp : ¬ (6 * 710 + 7).Prime) :
    ∃ a b : ℕ, a + b = 710 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  ⟨1, 709, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_711 (hnp : ¬ (6 * 711 + 7).Prime) :
    ∃ a b : ℕ, a + b = 711 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  absurd (by norm_num) hnp
private theorem exists_712 (hnp : ¬ (6 * 712 + 7).Prime) :
    ∃ a b : ℕ, a + b = 712 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  ⟨1, 711, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_713 (hnp : ¬ (6 * 713 + 7).Prime) :
    ∃ a b : ℕ, a + b = 713 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  ⟨0, 713, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_714 (hnp : ¬ (6 * 714 + 7).Prime) :
    ∃ a b : ℕ, a + b = 714 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  ⟨0, 714, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_715 (hnp : ¬ (6 * 715 + 7).Prime) :
    ∃ a b : ℕ, a + b = 715 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  absurd (by norm_num) hnp
private theorem exists_716 (hnp : ¬ (6 * 716 + 7).Prime) :
    ∃ a b : ℕ, a + b = 716 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  ⟨2, 714, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_717 (hnp : ¬ (6 * 717 + 7).Prime) :
    ∃ a b : ℕ, a + b = 717 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  ⟨4, 713, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_718 (hnp : ¬ (6 * 718 + 7).Prime) :
    ∃ a b : ℕ, a + b = 718 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  ⟨4, 714, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_719 (hnp : ¬ (6 * 719 + 7).Prime) :
    ∃ a b : ℕ, a + b = 719 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  ⟨6, 713, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_720 (hnp : ¬ (6 * 720 + 7).Prime) :
    ∃ a b : ℕ, a + b = 720 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  absurd (by norm_num) hnp
private theorem exists_721 (hnp : ¬ (6 * 721 + 7).Prime) :
    ∃ a b : ℕ, a + b = 721 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  ⟨17, 704, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_722 (hnp : ¬ (6 * 722 + 7).Prime) :
    ∃ a b : ℕ, a + b = 722 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  absurd (by norm_num) hnp
private theorem exists_723 (hnp : ¬ (6 * 723 + 7).Prime) :
    ∃ a b : ℕ, a + b = 723 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  ⟨1, 722, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_724 (hnp : ¬ (6 * 724 + 7).Prime) :
    ∃ a b : ℕ, a + b = 724 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  ⟨0, 724, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_725 (hnp : ¬ (6 * 725 + 7).Prime) :
    ∃ a b : ℕ, a + b = 725 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  absurd (by norm_num) hnp
private theorem exists_726 (hnp : ¬ (6 * 726 + 7).Prime) :
    ∃ a b : ℕ, a + b = 726 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  absurd (by norm_num) hnp
private theorem exists_727 (hnp : ¬ (6 * 727 + 7).Prime) :
    ∃ a b : ℕ, a + b = 727 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  ⟨16, 711, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_728 (hnp : ¬ (6 * 728 + 7).Prime) :
    ∃ a b : ℕ, a + b = 728 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  ⟨0, 728, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_729 (hnp : ¬ (6 * 729 + 7).Prime) :
    ∃ a b : ℕ, a + b = 729 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  ⟨1, 728, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_730 (hnp : ¬ (6 * 730 + 7).Prime) :
    ∃ a b : ℕ, a + b = 730 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  ⟨2, 728, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_731 (hnp : ¬ (6 * 731 + 7).Prime) :
    ∃ a b : ℕ, a + b = 731 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  ⟨0, 731, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_732 (hnp : ¬ (6 * 732 + 7).Prime) :
    ∃ a b : ℕ, a + b = 732 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  ⟨0, 732, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_733 (hnp : ¬ (6 * 733 + 7).Prime) :
    ∃ a b : ℕ, a + b = 733 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  ⟨1, 732, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_734 (hnp : ¬ (6 * 734 + 7).Prime) :
    ∃ a b : ℕ, a + b = 734 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  ⟨0, 734, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_735 (hnp : ¬ (6 * 735 + 7).Prime) :
    ∃ a b : ℕ, a + b = 735 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  ⟨1, 734, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_736 (hnp : ¬ (6 * 736 + 7).Prime) :
    ∃ a b : ℕ, a + b = 736 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  absurd (by norm_num) hnp
private theorem exists_737 (hnp : ¬ (6 * 737 + 7).Prime) :
    ∃ a b : ℕ, a + b = 737 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  ⟨1, 736, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_738 (hnp : ¬ (6 * 738 + 7).Prime) :
    ∃ a b : ℕ, a + b = 738 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  ⟨2, 736, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_739 (hnp : ¬ (6 * 739 + 7).Prime) :
    ∃ a b : ℕ, a + b = 739 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  absurd (by norm_num) hnp
private theorem exists_740 (hnp : ¬ (6 * 740 + 7).Prime) :
    ∃ a b : ℕ, a + b = 740 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  absurd (by norm_num) hnp
private theorem exists_741 (hnp : ¬ (6 * 741 + 7).Prime) :
    ∃ a b : ℕ, a + b = 741 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  ⟨0, 741, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_742 (hnp : ¬ (6 * 742 + 7).Prime) :
    ∃ a b : ℕ, a + b = 742 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  ⟨0, 742, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_743 (hnp : ¬ (6 * 743 + 7).Prime) :
    ∃ a b : ℕ, a + b = 743 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  ⟨0, 743, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_744 (hnp : ¬ (6 * 744 + 7).Prime) :
    ∃ a b : ℕ, a + b = 744 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  ⟨1, 743, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_745 (hnp : ¬ (6 * 745 + 7).Prime) :
    ∃ a b : ℕ, a + b = 745 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  ⟨2, 743, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_746 (hnp : ¬ (6 * 746 + 7).Prime) :
    ∃ a b : ℕ, a + b = 746 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  absurd (by norm_num) hnp
private theorem exists_747 (hnp : ¬ (6 * 747 + 7).Prime) :
    ∃ a b : ℕ, a + b = 747 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  ⟨1, 746, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_748 (hnp : ¬ (6 * 748 + 7).Prime) :
    ∃ a b : ℕ, a + b = 748 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  ⟨0, 748, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_749 (hnp : ¬ (6 * 749 + 7).Prime) :
    ∃ a b : ℕ, a + b = 749 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  ⟨1, 748, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_750 (hnp : ¬ (6 * 750 + 7).Prime) :
    ∃ a b : ℕ, a + b = 750 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  absurd (by norm_num) hnp
private theorem exists_751 (hnp : ¬ (6 * 751 + 7).Prime) :
    ∃ a b : ℕ, a + b = 751 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  absurd (by norm_num) hnp
private theorem exists_752 (hnp : ¬ (6 * 752 + 7).Prime) :
    ∃ a b : ℕ, a + b = 752 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  absurd (by norm_num) hnp
private theorem exists_753 (hnp : ¬ (6 * 753 + 7).Prime) :
    ∃ a b : ℕ, a + b = 753 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  ⟨0, 753, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_754 (hnp : ¬ (6 * 754 + 7).Prime) :
    ∃ a b : ℕ, a + b = 754 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  ⟨1, 753, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_755 (hnp : ¬ (6 * 755 + 7).Prime) :
    ∃ a b : ℕ, a + b = 755 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  ⟨2, 753, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_756 (hnp : ¬ (6 * 756 + 7).Prime) :
    ∃ a b : ℕ, a + b = 756 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  ⟨4, 752, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_757 (hnp : ¬ (6 * 757 + 7).Prime) :
    ∃ a b : ℕ, a + b = 757 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  absurd (by norm_num) hnp
private theorem exists_758 (hnp : ¬ (6 * 758 + 7).Prime) :
    ∃ a b : ℕ, a + b = 758 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  ⟨1, 757, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_759 (hnp : ¬ (6 * 759 + 7).Prime) :
    ∃ a b : ℕ, a + b = 759 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  absurd (by norm_num) hnp
private theorem exists_760 (hnp : ¬ (6 * 760 + 7).Prime) :
    ∃ a b : ℕ, a + b = 760 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  absurd (by norm_num) hnp
private theorem exists_761 (hnp : ¬ (6 * 761 + 7).Prime) :
    ∃ a b : ℕ, a + b = 761 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  ⟨4, 757, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_762 (hnp : ¬ (6 * 762 + 7).Prime) :
    ∃ a b : ℕ, a + b = 762 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  ⟨9, 753, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_763 (hnp : ¬ (6 * 763 + 7).Prime) :
    ∃ a b : ℕ, a + b = 763 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  ⟨0, 763, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_764 (hnp : ¬ (6 * 764 + 7).Prime) :
    ∃ a b : ℕ, a + b = 764 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  absurd (by norm_num) hnp
private theorem exists_765 (hnp : ¬ (6 * 765 + 7).Prime) :
    ∃ a b : ℕ, a + b = 765 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  absurd (by norm_num) hnp
private theorem exists_766 (hnp : ¬ (6 * 766 + 7).Prime) :
    ∃ a b : ℕ, a + b = 766 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  absurd (by norm_num) hnp
private theorem exists_767 (hnp : ¬ (6 * 767 + 7).Prime) :
    ∃ a b : ℕ, a + b = 767 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  ⟨4, 763, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_768 (hnp : ¬ (6 * 768 + 7).Prime) :
    ∃ a b : ℕ, a + b = 768 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  ⟨11, 757, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_769 (hnp : ¬ (6 * 769 + 7).Prime) :
    ∃ a b : ℕ, a + b = 769 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  absurd (by norm_num) hnp
private theorem exists_770 (hnp : ¬ (6 * 770 + 7).Prime) :
    ∃ a b : ℕ, a + b = 770 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  ⟨17, 753, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_771 (hnp : ¬ (6 * 771 + 7).Prime) :
    ∃ a b : ℕ, a + b = 771 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  ⟨29, 742, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_772 (hnp : ¬ (6 * 772 + 7).Prime) :
    ∃ a b : ℕ, a + b = 772 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  absurd (by norm_num) hnp
private theorem exists_773 (hnp : ¬ (6 * 773 + 7).Prime) :
    ∃ a b : ℕ, a + b = 773 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  ⟨0, 773, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_774 (hnp : ¬ (6 * 774 + 7).Prime) :
    ∃ a b : ℕ, a + b = 774 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  absurd (by norm_num) hnp
private theorem exists_775 (hnp : ¬ (6 * 775 + 7).Prime) :
    ∃ a b : ℕ, a + b = 775 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  absurd (by norm_num) hnp
private theorem exists_776 (hnp : ¬ (6 * 776 + 7).Prime) :
    ∃ a b : ℕ, a + b = 776 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  absurd (by norm_num) hnp
private theorem exists_777 (hnp : ¬ (6 * 777 + 7).Prime) :
    ∃ a b : ℕ, a + b = 777 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  ⟨4, 773, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_778 (hnp : ¬ (6 * 778 + 7).Prime) :
    ∃ a b : ℕ, a + b = 778 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  ⟨0, 778, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_779 (hnp : ¬ (6 * 779 + 7).Prime) :
    ∃ a b : ℕ, a + b = 779 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  ⟨0, 779, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_780 (hnp : ¬ (6 * 780 + 7).Prime) :
    ∃ a b : ℕ, a + b = 780 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  ⟨1, 779, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_781 (hnp : ¬ (6 * 781 + 7).Prime) :
    ∃ a b : ℕ, a + b = 781 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  ⟨0, 781, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_782 (hnp : ¬ (6 * 782 + 7).Prime) :
    ∃ a b : ℕ, a + b = 782 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  ⟨1, 781, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_783 (hnp : ¬ (6 * 783 + 7).Prime) :
    ∃ a b : ℕ, a + b = 783 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  ⟨0, 783, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_784 (hnp : ¬ (6 * 784 + 7).Prime) :
    ∃ a b : ℕ, a + b = 784 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  ⟨1, 783, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_785 (hnp : ¬ (6 * 785 + 7).Prime) :
    ∃ a b : ℕ, a + b = 785 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  ⟨2, 783, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_786 (hnp : ¬ (6 * 786 + 7).Prime) :
    ∃ a b : ℕ, a + b = 786 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  absurd (by norm_num) hnp
private theorem exists_787 (hnp : ¬ (6 * 787 + 7).Prime) :
    ∃ a b : ℕ, a + b = 787 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  absurd (by norm_num) hnp
private theorem exists_788 (hnp : ¬ (6 * 788 + 7).Prime) :
    ∃ a b : ℕ, a + b = 788 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  ⟨0, 788, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_789 (hnp : ¬ (6 * 789 + 7).Prime) :
    ∃ a b : ℕ, a + b = 789 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  ⟨1, 788, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_790 (hnp : ¬ (6 * 790 + 7).Prime) :
    ∃ a b : ℕ, a + b = 790 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  ⟨2, 788, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_791 (hnp : ¬ (6 * 791 + 7).Prime) :
    ∃ a b : ℕ, a + b = 791 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  ⟨0, 791, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_792 (hnp : ¬ (6 * 792 + 7).Prime) :
    ∃ a b : ℕ, a + b = 792 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  absurd (by norm_num) hnp
private theorem exists_793 (hnp : ¬ (6 * 793 + 7).Prime) :
    ∃ a b : ℕ, a + b = 793 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  ⟨2, 791, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_794 (hnp : ¬ (6 * 794 + 7).Prime) :
    ∃ a b : ℕ, a + b = 794 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  ⟨6, 788, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_795 (hnp : ¬ (6 * 795 + 7).Prime) :
    ∃ a b : ℕ, a + b = 795 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  ⟨4, 791, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_796 (hnp : ¬ (6 * 796 + 7).Prime) :
    ∃ a b : ℕ, a + b = 796 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  absurd (by norm_num) hnp
private theorem exists_797 (hnp : ¬ (6 * 797 + 7).Prime) :
    ∃ a b : ℕ, a + b = 797 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  absurd (by norm_num) hnp
private theorem exists_798 (hnp : ¬ (6 * 798 + 7).Prime) :
    ∃ a b : ℕ, a + b = 798 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  ⟨0, 798, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_799 (hnp : ¬ (6 * 799 + 7).Prime) :
    ∃ a b : ℕ, a + b = 799 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  absurd (by norm_num) hnp
private theorem exists_800 (hnp : ¬ (6 * 800 + 7).Prime) :
    ∃ a b : ℕ, a + b = 800 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  ⟨1, 799, by norm_num, by norm_num, by norm_num, by norm_num⟩

private theorem block_651_675 (n : ℕ) (hlo : 651 ≤ n) (hhi : n ≤ 675) (h0 : ¬ (6 * n + 7).Prime) :
    ∃ a b : ℕ, a + b = n ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime := by
  interval_cases n
  · exact exists_651 h0
  · exact exists_652 h0
  · exact exists_653 h0
  · exact exists_654 h0
  · exact exists_655 h0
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
private theorem block_676_700 (n : ℕ) (hlo : 676 ≤ n) (hhi : n ≤ 700) (h0 : ¬ (6 * n + 7).Prime) :
    ∃ a b : ℕ, a + b = n ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime := by
  interval_cases n
  · exact exists_676 h0
  · exact exists_677 h0
  · exact exists_678 h0
  · exact exists_679 h0
  · exact exists_680 h0
  · exact exists_681 h0
  · exact exists_682 h0
  · exact exists_683 h0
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
private theorem block_701_725 (n : ℕ) (hlo : 701 ≤ n) (hhi : n ≤ 725) (h0 : ¬ (6 * n + 7).Prime) :
    ∃ a b : ℕ, a + b = n ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime := by
  interval_cases n
  · exact exists_701 h0
  · exact exists_702 h0
  · exact exists_703 h0
  · exact exists_704 h0
  · exact exists_705 h0
  · exact exists_706 h0
  · exact exists_707 h0
  · exact exists_708 h0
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
private theorem block_726_750 (n : ℕ) (hlo : 726 ≤ n) (hhi : n ≤ 750) (h0 : ¬ (6 * n + 7).Prime) :
    ∃ a b : ℕ, a + b = n ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime := by
  interval_cases n
  · exact exists_726 h0
  · exact exists_727 h0
  · exact exists_728 h0
  · exact exists_729 h0
  · exact exists_730 h0
  · exact exists_731 h0
  · exact exists_732 h0
  · exact exists_733 h0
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
private theorem block_751_775 (n : ℕ) (hlo : 751 ≤ n) (hhi : n ≤ 775) (h0 : ¬ (6 * n + 7).Prime) :
    ∃ a b : ℕ, a + b = n ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime := by
  interval_cases n
  · exact exists_751 h0
  · exact exists_752 h0
  · exact exists_753 h0
  · exact exists_754 h0
  · exact exists_755 h0
  · exact exists_756 h0
  · exact exists_757 h0
  · exact exists_758 h0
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
private theorem block_776_800 (n : ℕ) (hlo : 776 ≤ n) (hhi : n ≤ 800) (h0 : ¬ (6 * n + 7).Prime) :
    ∃ a b : ℕ, a + b = n ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime := by
  interval_cases n
  · exact exists_776 h0
  · exact exists_777 h0
  · exact exists_778 h0
  · exact exists_779 h0
  · exact exists_780 h0
  · exact exists_781 h0
  · exact exists_782 h0
  · exact exists_783 h0
  · exact exists_784 h0
  · exact exists_785 h0
  · exact exists_786 h0
  · exact exists_787 h0
  · exact exists_788 h0
  · exact exists_789 h0
  · exact exists_790 h0
  · exact exists_791 h0
  · exact exists_792 h0
  · exact exists_793 h0
  · exact exists_794 h0
  · exact exists_795 h0
  · exact exists_796 h0
  · exact exists_797 h0
  · exact exists_798 h0
  · exact exists_799 h0
  · exact exists_800 h0

private theorem of_range (n : ℕ) (hlo : 651 ≤ n) (hN : n ≤ 800) (h0 : ¬ (6 * n + 7).Prime) :
    ∃ a b : ℕ, a + b = n ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime := by
  rcases Nat.lt_or_ge n 676 with h676 | h676
  · exact block_651_675 n hlo (Nat.lt_succ_iff.mp h676) h0
  rcases Nat.lt_or_ge n 701 with h701 | h701
  · exact block_676_700 n h676 (Nat.lt_succ_iff.mp h701) h0
  rcases Nat.lt_or_ge n 726 with h726 | h726
  · exact block_701_725 n h701 (Nat.lt_succ_iff.mp h726) h0
  rcases Nat.lt_or_ge n 751 with h751 | h751
  · exact block_726_750 n h726 (Nat.lt_succ_iff.mp h751) h0
  rcases Nat.lt_or_ge n 776 with h776 | h776
  · exact block_751_775 n h751 (Nat.lt_succ_iff.mp h776) h0
  exact block_776_800 n h776 hN h0

def H1 : Prop := ∀ n : ℕ, 650 < n → n ≤ 800 → ¬ (6 * n + 7).Prime → ∃ a b : ℕ, a + b = n ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime

def H2 : Prop := ∀ n : ℕ, 800 < n → ¬ (6 * n + 7).Prime → ∃ a b : ℕ, a + b = n ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime

theorem H1_holds : H1 := by
  intro n hlo hhi h0
  have hl : 651 ≤ n := by omega
  exact of_range n hl hhi h0

theorem main : H1 → H2 → OMA.R_oeis_a343974_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 n hlo a0
  by_cases hle : n ≤ 800
  · exact h1 n hlo hle a0
  · exact h2 n (by omega) a0

end OMA.R_oeis_a343974_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

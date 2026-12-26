import OMAReductions.R_oeis_a282135_R1_H2_R1_H3_R1_H2_R1_H2_R1
import Mathlib

/-! Threshold split for H2 of oeis-a282135.R1.H2.R1.H3.R1.H2.R1.H2.R1 at k = 800 (cases in [651, 800]). -/

namespace OMA.R_oeis_a282135_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1

private theorem exists_651 (h1 : ¬ (3 * 651 + 2).Prime) (h2 : ¬ (6 * 651 + 1).Prime) : ∃ a b : ℕ, (6 * a + 5).Prime ∧ (6 * b + 5).Prime ∧ a < b ∧ a + b + 1 = 651 :=
  absurd (by norm_num) h2
private theorem exists_652 (h1 : ¬ (3 * 652 + 2).Prime) (h2 : ¬ (6 * 652 + 1).Prime) : ∃ a b : ℕ, (6 * a + 5).Prime ∧ (6 * b + 5).Prime ∧ a < b ∧ a + b + 1 = 652 :=
  ⟨0, 651, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_653 (h1 : ¬ (3 * 653 + 2).Prime) (h2 : ¬ (6 * 653 + 1).Prime) : ∃ a b : ℕ, (6 * a + 5).Prime ∧ (6 * b + 5).Prime ∧ a < b ∧ a + b + 1 = 653 :=
  absurd (by norm_num) h2
private theorem exists_654 (h1 : ¬ (3 * 654 + 2).Prime) (h2 : ¬ (6 * 654 + 1).Prime) : ∃ a b : ℕ, (6 * a + 5).Prime ∧ (6 * b + 5).Prime ∧ a < b ∧ a + b + 1 = 654 :=
  ⟨0, 653, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_655 (h1 : ¬ (3 * 655 + 2).Prime) (h2 : ¬ (6 * 655 + 1).Prime) : ∃ a b : ℕ, (6 * a + 5).Prime ∧ (6 * b + 5).Prime ∧ a < b ∧ a + b + 1 = 655 :=
  absurd (by norm_num) h2
private theorem exists_656 (h1 : ¬ (3 * 656 + 2).Prime) (h2 : ¬ (6 * 656 + 1).Prime) : ∃ a b : ℕ, (6 * a + 5).Prime ∧ (6 * b + 5).Prime ∧ a < b ∧ a + b + 1 = 656 :=
  ⟨1, 654, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_657 (h1 : ¬ (3 * 657 + 2).Prime) (h2 : ¬ (6 * 657 + 1).Prime) : ∃ a b : ℕ, (6 * a + 5).Prime ∧ (6 * b + 5).Prime ∧ a < b ∧ a + b + 1 = 657 :=
  absurd (by norm_num) h1
private theorem exists_658 (h1 : ¬ (3 * 658 + 2).Prime) (h2 : ¬ (6 * 658 + 1).Prime) : ∃ a b : ℕ, (6 * a + 5).Prime ∧ (6 * b + 5).Prime ∧ a < b ∧ a + b + 1 = 658 :=
  ⟨0, 657, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_659 (h1 : ¬ (3 * 659 + 2).Prime) (h2 : ¬ (6 * 659 + 1).Prime) : ∃ a b : ℕ, (6 * a + 5).Prime ∧ (6 * b + 5).Prime ∧ a < b ∧ a + b + 1 = 659 :=
  absurd (by norm_num) h1
private theorem exists_660 (h1 : ¬ (3 * 660 + 2).Prime) (h2 : ¬ (6 * 660 + 1).Prime) : ∃ a b : ℕ, (6 * a + 5).Prime ∧ (6 * b + 5).Prime ∧ a < b ∧ a + b + 1 = 660 :=
  ⟨2, 657, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_661 (h1 : ¬ (3 * 661 + 2).Prime) (h2 : ¬ (6 * 661 + 1).Prime) : ∃ a b : ℕ, (6 * a + 5).Prime ∧ (6 * b + 5).Prime ∧ a < b ∧ a + b + 1 = 661 :=
  absurd (by norm_num) h2
private theorem exists_662 (h1 : ¬ (3 * 662 + 2).Prime) (h2 : ¬ (6 * 662 + 1).Prime) : ∃ a b : ℕ, (6 * a + 5).Prime ∧ (6 * b + 5).Prime ∧ a < b ∧ a + b + 1 = 662 :=
  ⟨4, 657, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_663 (h1 : ¬ (3 * 663 + 2).Prime) (h2 : ¬ (6 * 663 + 1).Prime) : ∃ a b : ℕ, (6 * a + 5).Prime ∧ (6 * b + 5).Prime ∧ a < b ∧ a + b + 1 = 663 :=
  ⟨8, 654, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_664 (h1 : ¬ (3 * 664 + 2).Prime) (h2 : ¬ (6 * 664 + 1).Prime) : ∃ a b : ℕ, (6 * a + 5).Prime ∧ (6 * b + 5).Prime ∧ a < b ∧ a + b + 1 = 664 :=
  ⟨6, 657, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_665 (h1 : ¬ (3 * 665 + 2).Prime) (h2 : ¬ (6 * 665 + 1).Prime) : ∃ a b : ℕ, (6 * a + 5).Prime ∧ (6 * b + 5).Prime ∧ a < b ∧ a + b + 1 = 665 :=
  absurd (by norm_num) h1
private theorem exists_666 (h1 : ¬ (3 * 666 + 2).Prime) (h2 : ¬ (6 * 666 + 1).Prime) : ∃ a b : ℕ, (6 * a + 5).Prime ∧ (6 * b + 5).Prime ∧ a < b ∧ a + b + 1 = 666 :=
  ⟨1, 664, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_667 (h1 : ¬ (3 * 667 + 2).Prime) (h2 : ¬ (6 * 667 + 1).Prime) : ∃ a b : ℕ, (6 * a + 5).Prime ∧ (6 * b + 5).Prime ∧ a < b ∧ a + b + 1 = 667 :=
  absurd (by norm_num) h1
private theorem exists_668 (h1 : ¬ (3 * 668 + 2).Prime) (h2 : ¬ (6 * 668 + 1).Prime) : ∃ a b : ℕ, (6 * a + 5).Prime ∧ (6 * b + 5).Prime ∧ a < b ∧ a + b + 1 = 668 :=
  ⟨0, 667, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_669 (h1 : ¬ (3 * 669 + 2).Prime) (h2 : ¬ (6 * 669 + 1).Prime) : ∃ a b : ℕ, (6 * a + 5).Prime ∧ (6 * b + 5).Prime ∧ a < b ∧ a + b + 1 = 669 :=
  ⟨0, 668, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_670 (h1 : ¬ (3 * 670 + 2).Prime) (h2 : ¬ (6 * 670 + 1).Prime) : ∃ a b : ℕ, (6 * a + 5).Prime ∧ (6 * b + 5).Prime ∧ a < b ∧ a + b + 1 = 670 :=
  absurd (by norm_num) h2
private theorem exists_671 (h1 : ¬ (3 * 671 + 2).Prime) (h2 : ¬ (6 * 671 + 1).Prime) : ∃ a b : ℕ, (6 * a + 5).Prime ∧ (6 * b + 5).Prime ∧ a < b ∧ a + b + 1 = 671 :=
  absurd (by norm_num) h2
private theorem exists_672 (h1 : ¬ (3 * 672 + 2).Prime) (h2 : ¬ (6 * 672 + 1).Prime) : ∃ a b : ℕ, (6 * a + 5).Prime ∧ (6 * b + 5).Prime ∧ a < b ∧ a + b + 1 = 672 :=
  ⟨2, 669, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_673 (h1 : ¬ (3 * 673 + 2).Prime) (h2 : ¬ (6 * 673 + 1).Prime) : ∃ a b : ℕ, (6 * a + 5).Prime ∧ (6 * b + 5).Prime ∧ a < b ∧ a + b + 1 = 673 :=
  ⟨3, 669, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_674 (h1 : ¬ (3 * 674 + 2).Prime) (h2 : ¬ (6 * 674 + 1).Prime) : ∃ a b : ℕ, (6 * a + 5).Prime ∧ (6 * b + 5).Prime ∧ a < b ∧ a + b + 1 = 674 :=
  ⟨4, 669, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_675 (h1 : ¬ (3 * 675 + 2).Prime) (h2 : ¬ (6 * 675 + 1).Prime) : ∃ a b : ℕ, (6 * a + 5).Prime ∧ (6 * b + 5).Prime ∧ a < b ∧ a + b + 1 = 675 :=
  absurd (by norm_num) h1
private theorem exists_676 (h1 : ¬ (3 * 676 + 2).Prime) (h2 : ¬ (6 * 676 + 1).Prime) : ∃ a b : ℕ, (6 * a + 5).Prime ∧ (6 * b + 5).Prime ∧ a < b ∧ a + b + 1 = 676 :=
  absurd (by norm_num) h2
private theorem exists_677 (h1 : ¬ (3 * 677 + 2).Prime) (h2 : ¬ (6 * 677 + 1).Prime) : ∃ a b : ℕ, (6 * a + 5).Prime ∧ (6 * b + 5).Prime ∧ a < b ∧ a + b + 1 = 677 :=
  ⟨2, 674, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_678 (h1 : ¬ (3 * 678 + 2).Prime) (h2 : ¬ (6 * 678 + 1).Prime) : ∃ a b : ℕ, (6 * a + 5).Prime ∧ (6 * b + 5).Prime ∧ a < b ∧ a + b + 1 = 678 :=
  ⟨3, 674, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_679 (h1 : ¬ (3 * 679 + 2).Prime) (h2 : ¬ (6 * 679 + 1).Prime) : ∃ a b : ℕ, (6 * a + 5).Prime ∧ (6 * b + 5).Prime ∧ a < b ∧ a + b + 1 = 679 :=
  absurd (by norm_num) h1
private theorem exists_680 (h1 : ¬ (3 * 680 + 2).Prime) (h2 : ¬ (6 * 680 + 1).Prime) : ∃ a b : ℕ, (6 * a + 5).Prime ∧ (6 * b + 5).Prime ∧ a < b ∧ a + b + 1 = 680 :=
  ⟨0, 679, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_681 (h1 : ¬ (3 * 681 + 2).Prime) (h2 : ¬ (6 * 681 + 1).Prime) : ∃ a b : ℕ, (6 * a + 5).Prime ∧ (6 * b + 5).Prime ∧ a < b ∧ a + b + 1 = 681 :=
  ⟨1, 679, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_682 (h1 : ¬ (3 * 682 + 2).Prime) (h2 : ¬ (6 * 682 + 1).Prime) : ∃ a b : ℕ, (6 * a + 5).Prime ∧ (6 * b + 5).Prime ∧ a < b ∧ a + b + 1 = 682 :=
  absurd (by norm_num) h2
private theorem exists_683 (h1 : ¬ (3 * 683 + 2).Prime) (h2 : ¬ (6 * 683 + 1).Prime) : ∃ a b : ℕ, (6 * a + 5).Prime ∧ (6 * b + 5).Prime ∧ a < b ∧ a + b + 1 = 683 :=
  absurd (by norm_num) h2
private theorem exists_684 (h1 : ¬ (3 * 684 + 2).Prime) (h2 : ¬ (6 * 684 + 1).Prime) : ∃ a b : ℕ, (6 * a + 5).Prime ∧ (6 * b + 5).Prime ∧ a < b ∧ a + b + 1 = 684 :=
  ⟨2, 681, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_685 (h1 : ¬ (3 * 685 + 2).Prime) (h2 : ¬ (6 * 685 + 1).Prime) : ∃ a b : ℕ, (6 * a + 5).Prime ∧ (6 * b + 5).Prime ∧ a < b ∧ a + b + 1 = 685 :=
  absurd (by norm_num) h2
private theorem exists_686 (h1 : ¬ (3 * 686 + 2).Prime) (h2 : ¬ (6 * 686 + 1).Prime) : ∃ a b : ℕ, (6 * a + 5).Prime ∧ (6 * b + 5).Prime ∧ a < b ∧ a + b + 1 = 686 :=
  ⟨4, 681, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_687 (h1 : ¬ (3 * 687 + 2).Prime) (h2 : ¬ (6 * 687 + 1).Prime) : ∃ a b : ℕ, (6 * a + 5).Prime ∧ (6 * b + 5).Prime ∧ a < b ∧ a + b + 1 = 687 :=
  absurd (by norm_num) h1
private theorem exists_688 (h1 : ¬ (3 * 688 + 2).Prime) (h2 : ¬ (6 * 688 + 1).Prime) : ∃ a b : ℕ, (6 * a + 5).Prime ∧ (6 * b + 5).Prime ∧ a < b ∧ a + b + 1 = 688 :=
  absurd (by norm_num) h2
private theorem exists_689 (h1 : ¬ (3 * 689 + 2).Prime) (h2 : ¬ (6 * 689 + 1).Prime) : ∃ a b : ℕ, (6 * a + 5).Prime ∧ (6 * b + 5).Prime ∧ a < b ∧ a + b + 1 = 689 :=
  absurd (by norm_num) h1
private theorem exists_690 (h1 : ¬ (3 * 690 + 2).Prime) (h2 : ¬ (6 * 690 + 1).Prime) : ∃ a b : ℕ, (6 * a + 5).Prime ∧ (6 * b + 5).Prime ∧ a < b ∧ a + b + 1 = 690 :=
  ⟨0, 689, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_691 (h1 : ¬ (3 * 691 + 2).Prime) (h2 : ¬ (6 * 691 + 1).Prime) : ∃ a b : ℕ, (6 * a + 5).Prime ∧ (6 * b + 5).Prime ∧ a < b ∧ a + b + 1 = 691 :=
  ⟨1, 689, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_692 (h1 : ¬ (3 * 692 + 2).Prime) (h2 : ¬ (6 * 692 + 1).Prime) : ∃ a b : ℕ, (6 * a + 5).Prime ∧ (6 * b + 5).Prime ∧ a < b ∧ a + b + 1 = 692 :=
  absurd (by norm_num) h2
private theorem exists_693 (h1 : ¬ (3 * 693 + 2).Prime) (h2 : ¬ (6 * 693 + 1).Prime) : ∃ a b : ℕ, (6 * a + 5).Prime ∧ (6 * b + 5).Prime ∧ a < b ∧ a + b + 1 = 693 :=
  absurd (by norm_num) h1
private theorem exists_694 (h1 : ¬ (3 * 694 + 2).Prime) (h2 : ¬ (6 * 694 + 1).Prime) : ∃ a b : ℕ, (6 * a + 5).Prime ∧ (6 * b + 5).Prime ∧ a < b ∧ a + b + 1 = 694 :=
  ⟨1, 692, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_695 (h1 : ¬ (3 * 695 + 2).Prime) (h2 : ¬ (6 * 695 + 1).Prime) : ∃ a b : ℕ, (6 * a + 5).Prime ∧ (6 * b + 5).Prime ∧ a < b ∧ a + b + 1 = 695 :=
  absurd (by norm_num) h1
private theorem exists_696 (h1 : ¬ (3 * 696 + 2).Prime) (h2 : ¬ (6 * 696 + 1).Prime) : ∃ a b : ℕ, (6 * a + 5).Prime ∧ (6 * b + 5).Prime ∧ a < b ∧ a + b + 1 = 696 :=
  absurd (by norm_num) h2
private theorem exists_697 (h1 : ¬ (3 * 697 + 2).Prime) (h2 : ¬ (6 * 697 + 1).Prime) : ∃ a b : ℕ, (6 * a + 5).Prime ∧ (6 * b + 5).Prime ∧ a < b ∧ a + b + 1 = 697 :=
  ⟨4, 692, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_698 (h1 : ¬ (3 * 698 + 2).Prime) (h2 : ¬ (6 * 698 + 1).Prime) : ∃ a b : ℕ, (6 * a + 5).Prime ∧ (6 * b + 5).Prime ∧ a < b ∧ a + b + 1 = 698 :=
  ⟨8, 689, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_699 (h1 : ¬ (3 * 699 + 2).Prime) (h2 : ¬ (6 * 699 + 1).Prime) : ∃ a b : ℕ, (6 * a + 5).Prime ∧ (6 * b + 5).Prime ∧ a < b ∧ a + b + 1 = 699 :=
  absurd (by norm_num) h1
private theorem exists_700 (h1 : ¬ (3 * 700 + 2).Prime) (h2 : ¬ (6 * 700 + 1).Prime) : ∃ a b : ℕ, (6 * a + 5).Prime ∧ (6 * b + 5).Prime ∧ a < b ∧ a + b + 1 = 700 :=
  absurd (by norm_num) h2
private theorem exists_701 (h1 : ¬ (3 * 701 + 2).Prime) (h2 : ¬ (6 * 701 + 1).Prime) : ∃ a b : ℕ, (6 * a + 5).Prime ∧ (6 * b + 5).Prime ∧ a < b ∧ a + b + 1 = 701 :=
  ⟨8, 692, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_702 (h1 : ¬ (3 * 702 + 2).Prime) (h2 : ¬ (6 * 702 + 1).Prime) : ∃ a b : ℕ, (6 * a + 5).Prime ∧ (6 * b + 5).Prime ∧ a < b ∧ a + b + 1 = 702 :=
  ⟨0, 701, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_703 (h1 : ¬ (3 * 703 + 2).Prime) (h2 : ¬ (6 * 703 + 1).Prime) : ∃ a b : ℕ, (6 * a + 5).Prime ∧ (6 * b + 5).Prime ∧ a < b ∧ a + b + 1 = 703 :=
  absurd (by norm_num) h1
private theorem exists_704 (h1 : ¬ (3 * 704 + 2).Prime) (h2 : ¬ (6 * 704 + 1).Prime) : ∃ a b : ℕ, (6 * a + 5).Prime ∧ (6 * b + 5).Prime ∧ a < b ∧ a + b + 1 = 704 :=
  ⟨1, 702, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_705 (h1 : ¬ (3 * 705 + 2).Prime) (h2 : ¬ (6 * 705 + 1).Prime) : ∃ a b : ℕ, (6 * a + 5).Prime ∧ (6 * b + 5).Prime ∧ a < b ∧ a + b + 1 = 705 :=
  absurd (by norm_num) h2
private theorem exists_706 (h1 : ¬ (3 * 706 + 2).Prime) (h2 : ¬ (6 * 706 + 1).Prime) : ∃ a b : ℕ, (6 * a + 5).Prime ∧ (6 * b + 5).Prime ∧ a < b ∧ a + b + 1 = 706 :=
  ⟨1, 704, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_707 (h1 : ¬ (3 * 707 + 2).Prime) (h2 : ¬ (6 * 707 + 1).Prime) : ∃ a b : ℕ, (6 * a + 5).Prime ∧ (6 * b + 5).Prime ∧ a < b ∧ a + b + 1 = 707 :=
  absurd (by norm_num) h2
private theorem exists_708 (h1 : ¬ (3 * 708 + 2).Prime) (h2 : ¬ (6 * 708 + 1).Prime) : ∃ a b : ℕ, (6 * a + 5).Prime ∧ (6 * b + 5).Prime ∧ a < b ∧ a + b + 1 = 708 :=
  ⟨1, 706, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_709 (h1 : ¬ (3 * 709 + 2).Prime) (h2 : ¬ (6 * 709 + 1).Prime) : ∃ a b : ℕ, (6 * a + 5).Prime ∧ (6 * b + 5).Prime ∧ a < b ∧ a + b + 1 = 709 :=
  absurd (by norm_num) h1
private theorem exists_710 (h1 : ¬ (3 * 710 + 2).Prime) (h2 : ¬ (6 * 710 + 1).Prime) : ∃ a b : ℕ, (6 * a + 5).Prime ∧ (6 * b + 5).Prime ∧ a < b ∧ a + b + 1 = 710 :=
  absurd (by norm_num) h2
private theorem exists_711 (h1 : ¬ (3 * 711 + 2).Prime) (h2 : ¬ (6 * 711 + 1).Prime) : ∃ a b : ℕ, (6 * a + 5).Prime ∧ (6 * b + 5).Prime ∧ a < b ∧ a + b + 1 = 711 :=
  ⟨1, 709, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_712 (h1 : ¬ (3 * 712 + 2).Prime) (h2 : ¬ (6 * 712 + 1).Prime) : ∃ a b : ℕ, (6 * a + 5).Prime ∧ (6 * b + 5).Prime ∧ a < b ∧ a + b + 1 = 712 :=
  absurd (by norm_num) h2
private theorem exists_713 (h1 : ¬ (3 * 713 + 2).Prime) (h2 : ¬ (6 * 713 + 1).Prime) : ∃ a b : ℕ, (6 * a + 5).Prime ∧ (6 * b + 5).Prime ∧ a < b ∧ a + b + 1 = 713 :=
  absurd (by norm_num) h1
private theorem exists_714 (h1 : ¬ (3 * 714 + 2).Prime) (h2 : ¬ (6 * 714 + 1).Prime) : ∃ a b : ℕ, (6 * a + 5).Prime ∧ (6 * b + 5).Prime ∧ a < b ∧ a + b + 1 = 714 :=
  ⟨0, 713, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_715 (h1 : ¬ (3 * 715 + 2).Prime) (h2 : ¬ (6 * 715 + 1).Prime) : ∃ a b : ℕ, (6 * a + 5).Prime ∧ (6 * b + 5).Prime ∧ a < b ∧ a + b + 1 = 715 :=
  ⟨0, 714, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_716 (h1 : ¬ (3 * 716 + 2).Prime) (h2 : ¬ (6 * 716 + 1).Prime) : ∃ a b : ℕ, (6 * a + 5).Prime ∧ (6 * b + 5).Prime ∧ a < b ∧ a + b + 1 = 716 :=
  absurd (by norm_num) h2
private theorem exists_717 (h1 : ¬ (3 * 717 + 2).Prime) (h2 : ¬ (6 * 717 + 1).Prime) : ∃ a b : ℕ, (6 * a + 5).Prime ∧ (6 * b + 5).Prime ∧ a < b ∧ a + b + 1 = 717 :=
  absurd (by norm_num) h1
private theorem exists_718 (h1 : ¬ (3 * 718 + 2).Prime) (h2 : ¬ (6 * 718 + 1).Prime) : ∃ a b : ℕ, (6 * a + 5).Prime ∧ (6 * b + 5).Prime ∧ a < b ∧ a + b + 1 = 718 :=
  ⟨3, 714, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_719 (h1 : ¬ (3 * 719 + 2).Prime) (h2 : ¬ (6 * 719 + 1).Prime) : ∃ a b : ℕ, (6 * a + 5).Prime ∧ (6 * b + 5).Prime ∧ a < b ∧ a + b + 1 = 719 :=
  ⟨4, 714, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_720 (h1 : ¬ (3 * 720 + 2).Prime) (h2 : ¬ (6 * 720 + 1).Prime) : ∃ a b : ℕ, (6 * a + 5).Prime ∧ (6 * b + 5).Prime ∧ a < b ∧ a + b + 1 = 720 :=
  ⟨6, 713, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_721 (h1 : ¬ (3 * 721 + 2).Prime) (h2 : ¬ (6 * 721 + 1).Prime) : ∃ a b : ℕ, (6 * a + 5).Prime ∧ (6 * b + 5).Prime ∧ a < b ∧ a + b + 1 = 721 :=
  absurd (by norm_num) h2
private theorem exists_722 (h1 : ¬ (3 * 722 + 2).Prime) (h2 : ¬ (6 * 722 + 1).Prime) : ∃ a b : ℕ, (6 * a + 5).Prime ∧ (6 * b + 5).Prime ∧ a < b ∧ a + b + 1 = 722 :=
  ⟨7, 714, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_723 (h1 : ¬ (3 * 723 + 2).Prime) (h2 : ¬ (6 * 723 + 1).Prime) : ∃ a b : ℕ, (6 * a + 5).Prime ∧ (6 * b + 5).Prime ∧ a < b ∧ a + b + 1 = 723 :=
  absurd (by norm_num) h2
private theorem exists_724 (h1 : ¬ (3 * 724 + 2).Prime) (h2 : ¬ (6 * 724 + 1).Prime) : ∃ a b : ℕ, (6 * a + 5).Prime ∧ (6 * b + 5).Prime ∧ a < b ∧ a + b + 1 = 724 :=
  ⟨1, 722, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_725 (h1 : ¬ (3 * 725 + 2).Prime) (h2 : ¬ (6 * 725 + 1).Prime) : ∃ a b : ℕ, (6 * a + 5).Prime ∧ (6 * b + 5).Prime ∧ a < b ∧ a + b + 1 = 725 :=
  ⟨0, 724, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_726 (h1 : ¬ (3 * 726 + 2).Prime) (h2 : ¬ (6 * 726 + 1).Prime) : ∃ a b : ℕ, (6 * a + 5).Prime ∧ (6 * b + 5).Prime ∧ a < b ∧ a + b + 1 = 726 :=
  absurd (by norm_num) h2
private theorem exists_727 (h1 : ¬ (3 * 727 + 2).Prime) (h2 : ¬ (6 * 727 + 1).Prime) : ∃ a b : ℕ, (6 * a + 5).Prime ∧ (6 * b + 5).Prime ∧ a < b ∧ a + b + 1 = 727 :=
  absurd (by norm_num) h2
private theorem exists_728 (h1 : ¬ (3 * 728 + 2).Prime) (h2 : ¬ (6 * 728 + 1).Prime) : ∃ a b : ℕ, (6 * a + 5).Prime ∧ (6 * b + 5).Prime ∧ a < b ∧ a + b + 1 = 728 :=
  ⟨3, 724, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_729 (h1 : ¬ (3 * 729 + 2).Prime) (h2 : ¬ (6 * 729 + 1).Prime) : ∃ a b : ℕ, (6 * a + 5).Prime ∧ (6 * b + 5).Prime ∧ a < b ∧ a + b + 1 = 729 :=
  ⟨0, 728, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_730 (h1 : ¬ (3 * 730 + 2).Prime) (h2 : ¬ (6 * 730 + 1).Prime) : ∃ a b : ℕ, (6 * a + 5).Prime ∧ (6 * b + 5).Prime ∧ a < b ∧ a + b + 1 = 730 :=
  ⟨1, 728, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_731 (h1 : ¬ (3 * 731 + 2).Prime) (h2 : ¬ (6 * 731 + 1).Prime) : ∃ a b : ℕ, (6 * a + 5).Prime ∧ (6 * b + 5).Prime ∧ a < b ∧ a + b + 1 = 731 :=
  ⟨2, 728, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_732 (h1 : ¬ (3 * 732 + 2).Prime) (h2 : ¬ (6 * 732 + 1).Prime) : ∃ a b : ℕ, (6 * a + 5).Prime ∧ (6 * b + 5).Prime ∧ a < b ∧ a + b + 1 = 732 :=
  ⟨0, 731, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_733 (h1 : ¬ (3 * 733 + 2).Prime) (h2 : ¬ (6 * 733 + 1).Prime) : ∃ a b : ℕ, (6 * a + 5).Prime ∧ (6 * b + 5).Prime ∧ a < b ∧ a + b + 1 = 733 :=
  ⟨0, 732, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_734 (h1 : ¬ (3 * 734 + 2).Prime) (h2 : ¬ (6 * 734 + 1).Prime) : ∃ a b : ℕ, (6 * a + 5).Prime ∧ (6 * b + 5).Prime ∧ a < b ∧ a + b + 1 = 734 :=
  ⟨1, 732, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_735 (h1 : ¬ (3 * 735 + 2).Prime) (h2 : ¬ (6 * 735 + 1).Prime) : ∃ a b : ℕ, (6 * a + 5).Prime ∧ (6 * b + 5).Prime ∧ a < b ∧ a + b + 1 = 735 :=
  absurd (by norm_num) h1
private theorem exists_736 (h1 : ¬ (3 * 736 + 2).Prime) (h2 : ¬ (6 * 736 + 1).Prime) : ∃ a b : ℕ, (6 * a + 5).Prime ∧ (6 * b + 5).Prime ∧ a < b ∧ a + b + 1 = 736 :=
  ⟨1, 734, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_737 (h1 : ¬ (3 * 737 + 2).Prime) (h2 : ¬ (6 * 737 + 1).Prime) : ∃ a b : ℕ, (6 * a + 5).Prime ∧ (6 * b + 5).Prime ∧ a < b ∧ a + b + 1 = 737 :=
  absurd (by norm_num) h1
private theorem exists_738 (h1 : ¬ (3 * 738 + 2).Prime) (h2 : ¬ (6 * 738 + 1).Prime) : ∃ a b : ℕ, (6 * a + 5).Prime ∧ (6 * b + 5).Prime ∧ a < b ∧ a + b + 1 = 738 :=
  ⟨1, 736, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_739 (h1 : ¬ (3 * 739 + 2).Prime) (h2 : ¬ (6 * 739 + 1).Prime) : ∃ a b : ℕ, (6 * a + 5).Prime ∧ (6 * b + 5).Prime ∧ a < b ∧ a + b + 1 = 739 :=
  ⟨2, 736, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_740 (h1 : ¬ (3 * 740 + 2).Prime) (h2 : ¬ (6 * 740 + 1).Prime) : ∃ a b : ℕ, (6 * a + 5).Prime ∧ (6 * b + 5).Prime ∧ a < b ∧ a + b + 1 = 740 :=
  absurd (by norm_num) h2
private theorem exists_741 (h1 : ¬ (3 * 741 + 2).Prime) (h2 : ¬ (6 * 741 + 1).Prime) : ∃ a b : ℕ, (6 * a + 5).Prime ∧ (6 * b + 5).Prime ∧ a < b ∧ a + b + 1 = 741 :=
  absurd (by norm_num) h2
private theorem exists_742 (h1 : ¬ (3 * 742 + 2).Prime) (h2 : ¬ (6 * 742 + 1).Prime) : ∃ a b : ℕ, (6 * a + 5).Prime ∧ (6 * b + 5).Prime ∧ a < b ∧ a + b + 1 = 742 :=
  ⟨0, 741, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_743 (h1 : ¬ (3 * 743 + 2).Prime) (h2 : ¬ (6 * 743 + 1).Prime) : ∃ a b : ℕ, (6 * a + 5).Prime ∧ (6 * b + 5).Prime ∧ a < b ∧ a + b + 1 = 743 :=
  ⟨0, 742, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_744 (h1 : ¬ (3 * 744 + 2).Prime) (h2 : ¬ (6 * 744 + 1).Prime) : ∃ a b : ℕ, (6 * a + 5).Prime ∧ (6 * b + 5).Prime ∧ a < b ∧ a + b + 1 = 744 :=
  ⟨0, 743, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_745 (h1 : ¬ (3 * 745 + 2).Prime) (h2 : ¬ (6 * 745 + 1).Prime) : ∃ a b : ℕ, (6 * a + 5).Prime ∧ (6 * b + 5).Prime ∧ a < b ∧ a + b + 1 = 745 :=
  absurd (by norm_num) h1
private theorem exists_746 (h1 : ¬ (3 * 746 + 2).Prime) (h2 : ¬ (6 * 746 + 1).Prime) : ∃ a b : ℕ, (6 * a + 5).Prime ∧ (6 * b + 5).Prime ∧ a < b ∧ a + b + 1 = 746 :=
  ⟨2, 743, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_747 (h1 : ¬ (3 * 747 + 2).Prime) (h2 : ¬ (6 * 747 + 1).Prime) : ∃ a b : ℕ, (6 * a + 5).Prime ∧ (6 * b + 5).Prime ∧ a < b ∧ a + b + 1 = 747 :=
  absurd (by norm_num) h1
private theorem exists_748 (h1 : ¬ (3 * 748 + 2).Prime) (h2 : ¬ (6 * 748 + 1).Prime) : ∃ a b : ℕ, (6 * a + 5).Prime ∧ (6 * b + 5).Prime ∧ a < b ∧ a + b + 1 = 748 :=
  ⟨1, 746, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_749 (h1 : ¬ (3 * 749 + 2).Prime) (h2 : ¬ (6 * 749 + 1).Prime) : ∃ a b : ℕ, (6 * a + 5).Prime ∧ (6 * b + 5).Prime ∧ a < b ∧ a + b + 1 = 749 :=
  ⟨0, 748, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_750 (h1 : ¬ (3 * 750 + 2).Prime) (h2 : ¬ (6 * 750 + 1).Prime) : ∃ a b : ℕ, (6 * a + 5).Prime ∧ (6 * b + 5).Prime ∧ a < b ∧ a + b + 1 = 750 :=
  ⟨1, 748, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_751 (h1 : ¬ (3 * 751 + 2).Prime) (h2 : ¬ (6 * 751 + 1).Prime) : ∃ a b : ℕ, (6 * a + 5).Prime ∧ (6 * b + 5).Prime ∧ a < b ∧ a + b + 1 = 751 :=
  absurd (by norm_num) h2
private theorem exists_752 (h1 : ¬ (3 * 752 + 2).Prime) (h2 : ¬ (6 * 752 + 1).Prime) : ∃ a b : ℕ, (6 * a + 5).Prime ∧ (6 * b + 5).Prime ∧ a < b ∧ a + b + 1 = 752 :=
  absurd (by norm_num) h2
private theorem exists_753 (h1 : ¬ (3 * 753 + 2).Prime) (h2 : ¬ (6 * 753 + 1).Prime) : ∃ a b : ℕ, (6 * a + 5).Prime ∧ (6 * b + 5).Prime ∧ a < b ∧ a + b + 1 = 753 :=
  absurd (by norm_num) h2
private theorem exists_754 (h1 : ¬ (3 * 754 + 2).Prime) (h2 : ¬ (6 * 754 + 1).Prime) : ∃ a b : ℕ, (6 * a + 5).Prime ∧ (6 * b + 5).Prime ∧ a < b ∧ a + b + 1 = 754 :=
  ⟨0, 753, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_755 (h1 : ¬ (3 * 755 + 2).Prime) (h2 : ¬ (6 * 755 + 1).Prime) : ∃ a b : ℕ, (6 * a + 5).Prime ∧ (6 * b + 5).Prime ∧ a < b ∧ a + b + 1 = 755 :=
  absurd (by norm_num) h1
private theorem exists_756 (h1 : ¬ (3 * 756 + 2).Prime) (h2 : ¬ (6 * 756 + 1).Prime) : ∃ a b : ℕ, (6 * a + 5).Prime ∧ (6 * b + 5).Prime ∧ a < b ∧ a + b + 1 = 756 :=
  ⟨2, 753, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_757 (h1 : ¬ (3 * 757 + 2).Prime) (h2 : ¬ (6 * 757 + 1).Prime) : ∃ a b : ℕ, (6 * a + 5).Prime ∧ (6 * b + 5).Prime ∧ a < b ∧ a + b + 1 = 757 :=
  absurd (by norm_num) h1
private theorem exists_758 (h1 : ¬ (3 * 758 + 2).Prime) (h2 : ¬ (6 * 758 + 1).Prime) : ∃ a b : ℕ, (6 * a + 5).Prime ∧ (6 * b + 5).Prime ∧ a < b ∧ a + b + 1 = 758 :=
  absurd (by norm_num) h2
private theorem exists_759 (h1 : ¬ (3 * 759 + 2).Prime) (h2 : ¬ (6 * 759 + 1).Prime) : ∃ a b : ℕ, (6 * a + 5).Prime ∧ (6 * b + 5).Prime ∧ a < b ∧ a + b + 1 = 759 :=
  ⟨1, 757, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_760 (h1 : ¬ (3 * 760 + 2).Prime) (h2 : ¬ (6 * 760 + 1).Prime) : ∃ a b : ℕ, (6 * a + 5).Prime ∧ (6 * b + 5).Prime ∧ a < b ∧ a + b + 1 = 760 :=
  absurd (by norm_num) h2
private theorem exists_761 (h1 : ¬ (3 * 761 + 2).Prime) (h2 : ¬ (6 * 761 + 1).Prime) : ∃ a b : ℕ, (6 * a + 5).Prime ∧ (6 * b + 5).Prime ∧ a < b ∧ a + b + 1 = 761 :=
  absurd (by norm_num) h2
private theorem exists_762 (h1 : ¬ (3 * 762 + 2).Prime) (h2 : ¬ (6 * 762 + 1).Prime) : ∃ a b : ℕ, (6 * a + 5).Prime ∧ (6 * b + 5).Prime ∧ a < b ∧ a + b + 1 = 762 :=
  ⟨4, 757, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_763 (h1 : ¬ (3 * 763 + 2).Prime) (h2 : ¬ (6 * 763 + 1).Prime) : ∃ a b : ℕ, (6 * a + 5).Prime ∧ (6 * b + 5).Prime ∧ a < b ∧ a + b + 1 = 763 :=
  ⟨9, 753, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_764 (h1 : ¬ (3 * 764 + 2).Prime) (h2 : ¬ (6 * 764 + 1).Prime) : ∃ a b : ℕ, (6 * a + 5).Prime ∧ (6 * b + 5).Prime ∧ a < b ∧ a + b + 1 = 764 :=
  ⟨0, 763, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_765 (h1 : ¬ (3 * 765 + 2).Prime) (h2 : ¬ (6 * 765 + 1).Prime) : ∃ a b : ℕ, (6 * a + 5).Prime ∧ (6 * b + 5).Prime ∧ a < b ∧ a + b + 1 = 765 :=
  absurd (by norm_num) h1
private theorem exists_766 (h1 : ¬ (3 * 766 + 2).Prime) (h2 : ¬ (6 * 766 + 1).Prime) : ∃ a b : ℕ, (6 * a + 5).Prime ∧ (6 * b + 5).Prime ∧ a < b ∧ a + b + 1 = 766 :=
  absurd (by norm_num) h2
private theorem exists_767 (h1 : ¬ (3 * 767 + 2).Prime) (h2 : ¬ (6 * 767 + 1).Prime) : ∃ a b : ℕ, (6 * a + 5).Prime ∧ (6 * b + 5).Prime ∧ a < b ∧ a + b + 1 = 767 :=
  absurd (by norm_num) h2
private theorem exists_768 (h1 : ¬ (3 * 768 + 2).Prime) (h2 : ¬ (6 * 768 + 1).Prime) : ∃ a b : ℕ, (6 * a + 5).Prime ∧ (6 * b + 5).Prime ∧ a < b ∧ a + b + 1 = 768 :=
  ⟨4, 763, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_769 (h1 : ¬ (3 * 769 + 2).Prime) (h2 : ¬ (6 * 769 + 1).Prime) : ∃ a b : ℕ, (6 * a + 5).Prime ∧ (6 * b + 5).Prime ∧ a < b ∧ a + b + 1 = 769 :=
  absurd (by norm_num) h1
private theorem exists_770 (h1 : ¬ (3 * 770 + 2).Prime) (h2 : ¬ (6 * 770 + 1).Prime) : ∃ a b : ℕ, (6 * a + 5).Prime ∧ (6 * b + 5).Prime ∧ a < b ∧ a + b + 1 = 770 :=
  absurd (by norm_num) h2
private theorem exists_771 (h1 : ¬ (3 * 771 + 2).Prime) (h2 : ¬ (6 * 771 + 1).Prime) : ∃ a b : ℕ, (6 * a + 5).Prime ∧ (6 * b + 5).Prime ∧ a < b ∧ a + b + 1 = 771 :=
  ⟨7, 763, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_772 (h1 : ¬ (3 * 772 + 2).Prime) (h2 : ¬ (6 * 772 + 1).Prime) : ∃ a b : ℕ, (6 * a + 5).Prime ∧ (6 * b + 5).Prime ∧ a < b ∧ a + b + 1 = 772 :=
  ⟨8, 763, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_773 (h1 : ¬ (3 * 773 + 2).Prime) (h2 : ¬ (6 * 773 + 1).Prime) : ∃ a b : ℕ, (6 * a + 5).Prime ∧ (6 * b + 5).Prime ∧ a < b ∧ a + b + 1 = 773 :=
  absurd (by norm_num) h2
private theorem exists_774 (h1 : ¬ (3 * 774 + 2).Prime) (h2 : ¬ (6 * 774 + 1).Prime) : ∃ a b : ℕ, (6 * a + 5).Prime ∧ (6 * b + 5).Prime ∧ a < b ∧ a + b + 1 = 774 :=
  ⟨0, 773, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_775 (h1 : ¬ (3 * 775 + 2).Prime) (h2 : ¬ (6 * 775 + 1).Prime) : ∃ a b : ℕ, (6 * a + 5).Prime ∧ (6 * b + 5).Prime ∧ a < b ∧ a + b + 1 = 775 :=
  absurd (by norm_num) h2
private theorem exists_776 (h1 : ¬ (3 * 776 + 2).Prime) (h2 : ¬ (6 * 776 + 1).Prime) : ∃ a b : ℕ, (6 * a + 5).Prime ∧ (6 * b + 5).Prime ∧ a < b ∧ a + b + 1 = 776 :=
  absurd (by norm_num) h2
private theorem exists_777 (h1 : ¬ (3 * 777 + 2).Prime) (h2 : ¬ (6 * 777 + 1).Prime) : ∃ a b : ℕ, (6 * a + 5).Prime ∧ (6 * b + 5).Prime ∧ a < b ∧ a + b + 1 = 777 :=
  absurd (by norm_num) h1
private theorem exists_778 (h1 : ¬ (3 * 778 + 2).Prime) (h2 : ¬ (6 * 778 + 1).Prime) : ∃ a b : ℕ, (6 * a + 5).Prime ∧ (6 * b + 5).Prime ∧ a < b ∧ a + b + 1 = 778 :=
  ⟨3, 774, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_779 (h1 : ¬ (3 * 779 + 2).Prime) (h2 : ¬ (6 * 779 + 1).Prime) : ∃ a b : ℕ, (6 * a + 5).Prime ∧ (6 * b + 5).Prime ∧ a < b ∧ a + b + 1 = 779 :=
  absurd (by norm_num) h1
private theorem exists_780 (h1 : ¬ (3 * 780 + 2).Prime) (h2 : ¬ (6 * 780 + 1).Prime) : ∃ a b : ℕ, (6 * a + 5).Prime ∧ (6 * b + 5).Prime ∧ a < b ∧ a + b + 1 = 780 :=
  ⟨0, 779, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_781 (h1 : ¬ (3 * 781 + 2).Prime) (h2 : ¬ (6 * 781 + 1).Prime) : ∃ a b : ℕ, (6 * a + 5).Prime ∧ (6 * b + 5).Prime ∧ a < b ∧ a + b + 1 = 781 :=
  ⟨1, 779, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_782 (h1 : ¬ (3 * 782 + 2).Prime) (h2 : ¬ (6 * 782 + 1).Prime) : ∃ a b : ℕ, (6 * a + 5).Prime ∧ (6 * b + 5).Prime ∧ a < b ∧ a + b + 1 = 782 :=
  ⟨0, 781, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_783 (h1 : ¬ (3 * 783 + 2).Prime) (h2 : ¬ (6 * 783 + 1).Prime) : ∃ a b : ℕ, (6 * a + 5).Prime ∧ (6 * b + 5).Prime ∧ a < b ∧ a + b + 1 = 783 :=
  absurd (by norm_num) h1
private theorem exists_784 (h1 : ¬ (3 * 784 + 2).Prime) (h2 : ¬ (6 * 784 + 1).Prime) : ∃ a b : ℕ, (6 * a + 5).Prime ∧ (6 * b + 5).Prime ∧ a < b ∧ a + b + 1 = 784 :=
  ⟨0, 783, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_785 (h1 : ¬ (3 * 785 + 2).Prime) (h2 : ¬ (6 * 785 + 1).Prime) : ∃ a b : ℕ, (6 * a + 5).Prime ∧ (6 * b + 5).Prime ∧ a < b ∧ a + b + 1 = 785 :=
  absurd (by norm_num) h1
private theorem exists_786 (h1 : ¬ (3 * 786 + 2).Prime) (h2 : ¬ (6 * 786 + 1).Prime) : ∃ a b : ℕ, (6 * a + 5).Prime ∧ (6 * b + 5).Prime ∧ a < b ∧ a + b + 1 = 786 :=
  ⟨2, 783, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_787 (h1 : ¬ (3 * 787 + 2).Prime) (h2 : ¬ (6 * 787 + 1).Prime) : ∃ a b : ℕ, (6 * a + 5).Prime ∧ (6 * b + 5).Prime ∧ a < b ∧ a + b + 1 = 787 :=
  absurd (by norm_num) h2
private theorem exists_788 (h1 : ¬ (3 * 788 + 2).Prime) (h2 : ¬ (6 * 788 + 1).Prime) : ∃ a b : ℕ, (6 * a + 5).Prime ∧ (6 * b + 5).Prime ∧ a < b ∧ a + b + 1 = 788 :=
  absurd (by norm_num) h2
private theorem exists_789 (h1 : ¬ (3 * 789 + 2).Prime) (h2 : ¬ (6 * 789 + 1).Prime) : ∃ a b : ℕ, (6 * a + 5).Prime ∧ (6 * b + 5).Prime ∧ a < b ∧ a + b + 1 = 789 :=
  ⟨0, 788, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_790 (h1 : ¬ (3 * 790 + 2).Prime) (h2 : ¬ (6 * 790 + 1).Prime) : ∃ a b : ℕ, (6 * a + 5).Prime ∧ (6 * b + 5).Prime ∧ a < b ∧ a + b + 1 = 790 :=
  ⟨1, 788, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_791 (h1 : ¬ (3 * 791 + 2).Prime) (h2 : ¬ (6 * 791 + 1).Prime) : ∃ a b : ℕ, (6 * a + 5).Prime ∧ (6 * b + 5).Prime ∧ a < b ∧ a + b + 1 = 791 :=
  ⟨2, 788, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_792 (h1 : ¬ (3 * 792 + 2).Prime) (h2 : ¬ (6 * 792 + 1).Prime) : ∃ a b : ℕ, (6 * a + 5).Prime ∧ (6 * b + 5).Prime ∧ a < b ∧ a + b + 1 = 792 :=
  ⟨0, 791, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_793 (h1 : ¬ (3 * 793 + 2).Prime) (h2 : ¬ (6 * 793 + 1).Prime) : ∃ a b : ℕ, (6 * a + 5).Prime ∧ (6 * b + 5).Prime ∧ a < b ∧ a + b + 1 = 793 :=
  absurd (by norm_num) h1
private theorem exists_794 (h1 : ¬ (3 * 794 + 2).Prime) (h2 : ¬ (6 * 794 + 1).Prime) : ∃ a b : ℕ, (6 * a + 5).Prime ∧ (6 * b + 5).Prime ∧ a < b ∧ a + b + 1 = 794 :=
  ⟨2, 791, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_795 (h1 : ¬ (3 * 795 + 2).Prime) (h2 : ¬ (6 * 795 + 1).Prime) : ∃ a b : ℕ, (6 * a + 5).Prime ∧ (6 * b + 5).Prime ∧ a < b ∧ a + b + 1 = 795 :=
  ⟨3, 791, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_796 (h1 : ¬ (3 * 796 + 2).Prime) (h2 : ¬ (6 * 796 + 1).Prime) : ∃ a b : ℕ, (6 * a + 5).Prime ∧ (6 * b + 5).Prime ∧ a < b ∧ a + b + 1 = 796 :=
  ⟨4, 791, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_797 (h1 : ¬ (3 * 797 + 2).Prime) (h2 : ¬ (6 * 797 + 1).Prime) : ∃ a b : ℕ, (6 * a + 5).Prime ∧ (6 * b + 5).Prime ∧ a < b ∧ a + b + 1 = 797 :=
  absurd (by norm_num) h1
private theorem exists_798 (h1 : ¬ (3 * 798 + 2).Prime) (h2 : ¬ (6 * 798 + 1).Prime) : ∃ a b : ℕ, (6 * a + 5).Prime ∧ (6 * b + 5).Prime ∧ a < b ∧ a + b + 1 = 798 :=
  absurd (by norm_num) h2
private theorem exists_799 (h1 : ¬ (3 * 799 + 2).Prime) (h2 : ¬ (6 * 799 + 1).Prime) : ∃ a b : ℕ, (6 * a + 5).Prime ∧ (6 * b + 5).Prime ∧ a < b ∧ a + b + 1 = 799 :=
  absurd (by norm_num) h1
private theorem exists_800 (h1 : ¬ (3 * 800 + 2).Prime) (h2 : ¬ (6 * 800 + 1).Prime) : ∃ a b : ℕ, (6 * a + 5).Prime ∧ (6 * b + 5).Prime ∧ a < b ∧ a + b + 1 = 800 :=
  absurd (by norm_num) h2

private theorem block_651_675 (k : ℕ) (hlo : 651 ≤ k) (hhi : k ≤ 675) (h0 : ¬ (3 * k + 2).Prime) (h1 : ¬ (6 * k + 1).Prime) :
    ∃ a b : ℕ, (6 * a + 5).Prime ∧ (6 * b + 5).Prime ∧ a < b ∧ a + b + 1 = k := by
  interval_cases k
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
private theorem block_676_700 (k : ℕ) (hlo : 676 ≤ k) (hhi : k ≤ 700) (h0 : ¬ (3 * k + 2).Prime) (h1 : ¬ (6 * k + 1).Prime) :
    ∃ a b : ℕ, (6 * a + 5).Prime ∧ (6 * b + 5).Prime ∧ a < b ∧ a + b + 1 = k := by
  interval_cases k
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
private theorem block_701_725 (k : ℕ) (hlo : 701 ≤ k) (hhi : k ≤ 725) (h0 : ¬ (3 * k + 2).Prime) (h1 : ¬ (6 * k + 1).Prime) :
    ∃ a b : ℕ, (6 * a + 5).Prime ∧ (6 * b + 5).Prime ∧ a < b ∧ a + b + 1 = k := by
  interval_cases k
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
private theorem block_726_750 (k : ℕ) (hlo : 726 ≤ k) (hhi : k ≤ 750) (h0 : ¬ (3 * k + 2).Prime) (h1 : ¬ (6 * k + 1).Prime) :
    ∃ a b : ℕ, (6 * a + 5).Prime ∧ (6 * b + 5).Prime ∧ a < b ∧ a + b + 1 = k := by
  interval_cases k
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
private theorem block_751_775 (k : ℕ) (hlo : 751 ≤ k) (hhi : k ≤ 775) (h0 : ¬ (3 * k + 2).Prime) (h1 : ¬ (6 * k + 1).Prime) :
    ∃ a b : ℕ, (6 * a + 5).Prime ∧ (6 * b + 5).Prime ∧ a < b ∧ a + b + 1 = k := by
  interval_cases k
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
private theorem block_776_800 (k : ℕ) (hlo : 776 ≤ k) (hhi : k ≤ 800) (h0 : ¬ (3 * k + 2).Prime) (h1 : ¬ (6 * k + 1).Prime) :
    ∃ a b : ℕ, (6 * a + 5).Prime ∧ (6 * b + 5).Prime ∧ a < b ∧ a + b + 1 = k := by
  interval_cases k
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

private theorem of_range (k : ℕ) (hlo : 651 ≤ k) (hN : k ≤ 800) (h0 : ¬ (3 * k + 2).Prime) (h1 : ¬ (6 * k + 1).Prime) :
    ∃ a b : ℕ, (6 * a + 5).Prime ∧ (6 * b + 5).Prime ∧ a < b ∧ a + b + 1 = k := by
  rcases Nat.lt_or_ge k 676 with h676 | h676
  · exact block_651_675 k hlo (Nat.lt_succ_iff.mp h676) h0 h1
  rcases Nat.lt_or_ge k 701 with h701 | h701
  · exact block_676_700 k h676 (Nat.lt_succ_iff.mp h701) h0 h1
  rcases Nat.lt_or_ge k 726 with h726 | h726
  · exact block_701_725 k h701 (Nat.lt_succ_iff.mp h726) h0 h1
  rcases Nat.lt_or_ge k 751 with h751 | h751
  · exact block_726_750 k h726 (Nat.lt_succ_iff.mp h751) h0 h1
  rcases Nat.lt_or_ge k 776 with h776 | h776
  · exact block_751_775 k h751 (Nat.lt_succ_iff.mp h776) h0 h1
  exact block_776_800 k h776 hN h0 h1

def H1 : Prop := ∀ k : ℕ, 650 < k → k ≤ 800 → ¬ (3 * k + 2).Prime → ¬ (6 * k + 1).Prime → ∃ a b : ℕ, (6 * a + 5).Prime ∧ (6 * b + 5).Prime ∧ a < b ∧ a + b + 1 = k

def H2 : Prop := ∀ k : ℕ, 800 < k → ¬ (3 * k + 2).Prime → ¬ (6 * k + 1).Prime → ∃ a b : ℕ, (6 * a + 5).Prime ∧ (6 * b + 5).Prime ∧ a < b ∧ a + b + 1 = k

theorem H1_holds : H1 := by
  intro k hlo hhi h0 h1
  have hl : 651 ≤ k := by omega
  exact of_range k hl hhi h0 h1

theorem main : H1 → H2 → OMA.R_oeis_a282135_R1_H2_R1_H3_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 k hlo a0 a1
  by_cases hle : k ≤ 800
  · exact h1 k hlo hle a0 a1
  · exact h2 k (by omega) a0 a1

end OMA.R_oeis_a282135_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1

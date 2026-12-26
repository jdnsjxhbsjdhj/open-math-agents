import OMAReductions.R_oeis_a273302_R1_H2_R1_H2_R1_H2_R1
import Mathlib

/-! Threshold split for H2 of oeis-a273302.R1.H2.R1.H2.R1.H2.R1 at n = 850 (cases in [701, 850]). -/

namespace OMA.R_oeis_a273302_R1_H2_R1_H2_R1_H2_R1_H2_R1

private theorem exists_701 : ∃ x y z w : ℕ, 701 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ IsSquare (x + 3 * y + 5 * z) :=
  ⟨0, 0, 5, 26, by norm_num, ⟨5, by norm_num⟩⟩
private theorem exists_702 : ∃ x y z w : ℕ, 702 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ IsSquare (x + 3 * y + 5 * z) :=
  ⟨0, 2, 23, 13, by norm_num, ⟨11, by norm_num⟩⟩
private theorem exists_703 : ∃ x y z w : ℕ, 703 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ IsSquare (x + 3 * y + 5 * z) :=
  ⟨2, 19, 17, 7, by norm_num, ⟨12, by norm_num⟩⟩
private theorem exists_704 : ∃ x y z w : ℕ, 704 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ IsSquare (x + 3 * y + 5 * z) :=
  ⟨0, 8, 8, 24, by norm_num, ⟨8, by norm_num⟩⟩
private theorem exists_705 : ∃ x y z w : ℕ, 705 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ IsSquare (x + 3 * y + 5 * z) :=
  ⟨0, 5, 2, 26, by norm_num, ⟨5, by norm_num⟩⟩
private theorem exists_706 : ∃ x y z w : ℕ, 706 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ IsSquare (x + 3 * y + 5 * z) :=
  ⟨0, 3, 11, 24, by norm_num, ⟨8, by norm_num⟩⟩
private theorem exists_707 : ∃ x y z w : ℕ, 707 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ IsSquare (x + 3 * y + 5 * z) :=
  ⟨0, 15, 11, 19, by norm_num, ⟨10, by norm_num⟩⟩
private theorem exists_708 : ∃ x y z w : ℕ, 708 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ IsSquare (x + 3 * y + 5 * z) :=
  ⟨1, 1, 9, 25, by norm_num, ⟨7, by norm_num⟩⟩
private theorem exists_709 : ∃ x y z w : ℕ, 709 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ IsSquare (x + 3 * y + 5 * z) :=
  ⟨0, 12, 9, 22, by norm_num, ⟨9, by norm_num⟩⟩
private theorem exists_710 : ∃ x y z w : ℕ, 710 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ IsSquare (x + 3 * y + 5 * z) :=
  ⟨0, 13, 21, 10, by norm_num, ⟨12, by norm_num⟩⟩
private theorem exists_711 : ∃ x y z w : ℕ, 711 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ IsSquare (x + 3 * y + 5 * z) :=
  ⟨1, 6, 25, 7, by norm_num, ⟨12, by norm_num⟩⟩
private theorem exists_712 : ∃ x y z w : ℕ, 712 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ IsSquare (x + 3 * y + 5 * z) :=
  ⟨0, 18, 18, 8, by norm_num, ⟨12, by norm_num⟩⟩
private theorem exists_713 : ∃ x y z w : ℕ, 713 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ IsSquare (x + 3 * y + 5 * z) :=
  ⟨0, 2, 15, 22, by norm_num, ⟨9, by norm_num⟩⟩
private theorem exists_714 : ∃ x y z w : ℕ, 714 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ IsSquare (x + 3 * y + 5 * z) :=
  ⟨0, 5, 17, 20, by norm_num, ⟨10, by norm_num⟩⟩
private theorem exists_715 : ∃ x y z w : ℕ, 715 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ IsSquare (x + 3 * y + 5 * z) :=
  ⟨3, 7, 24, 9, by norm_num, ⟨12, by norm_num⟩⟩
private theorem exists_716 : ∃ x y z w : ℕ, 716 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ IsSquare (x + 3 * y + 5 * z) :=
  ⟨0, 2, 6, 26, by norm_num, ⟨6, by norm_num⟩⟩
private theorem exists_717 : ∃ x y z w : ℕ, 717 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ IsSquare (x + 3 * y + 5 * z) :=
  ⟨2, 6, 1, 26, by norm_num, ⟨5, by norm_num⟩⟩
private theorem exists_718 : ∃ x y z w : ℕ, 718 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ IsSquare (x + 3 * y + 5 * z) :=
  ⟨0, 22, 3, 15, by norm_num, ⟨9, by norm_num⟩⟩
private theorem exists_719 : ∃ x y z w : ℕ, 719 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ IsSquare (x + 3 * y + 5 * z) :=
  ⟨2, 21, 7, 15, by norm_num, ⟨10, by norm_num⟩⟩
private theorem exists_720 : ∃ x y z w : ℕ, 720 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ IsSquare (x + 3 * y + 5 * z) :=
  ⟨0, 12, 0, 24, by norm_num, ⟨6, by norm_num⟩⟩
private theorem exists_721 : ∃ x y z w : ℕ, 721 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ IsSquare (x + 3 * y + 5 * z) :=
  ⟨0, 8, 24, 9, by norm_num, ⟨12, by norm_num⟩⟩
private theorem exists_722 : ∃ x y z w : ℕ, 722 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ IsSquare (x + 3 * y + 5 * z) :=
  ⟨0, 7, 12, 23, by norm_num, ⟨9, by norm_num⟩⟩
private theorem exists_723 : ∃ x y z w : ℕ, 723 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ IsSquare (x + 3 * y + 5 * z) :=
  ⟨0, 13, 5, 23, by norm_num, ⟨8, by norm_num⟩⟩
private theorem exists_724 : ∃ x y z w : ℕ, 724 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ IsSquare (x + 3 * y + 5 * z) :=
  ⟨0, 0, 20, 18, by norm_num, ⟨10, by norm_num⟩⟩
private theorem exists_725 : ∃ x y z w : ℕ, 725 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ IsSquare (x + 3 * y + 5 * z) :=
  ⟨0, 17, 6, 20, by norm_num, ⟨9, by norm_num⟩⟩
private theorem exists_726 : ∃ x y z w : ℕ, 726 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ IsSquare (x + 3 * y + 5 * z) :=
  ⟨0, 22, 11, 11, by norm_num, ⟨11, by norm_num⟩⟩
private theorem exists_727 : ∃ x y z w : ℕ, 727 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ IsSquare (x + 3 * y + 5 * z) :=
  ⟨1, 10, 1, 25, by norm_num, ⟨6, by norm_num⟩⟩
private theorem exists_728 : ∃ x y z w : ℕ, 728 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ IsSquare (x + 3 * y + 5 * z) :=
  ⟨0, 18, 2, 20, by norm_num, ⟨8, by norm_num⟩⟩
private theorem exists_729 : ∃ x y z w : ℕ, 729 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ IsSquare (x + 3 * y + 5 * z) :=
  ⟨0, 0, 0, 27, by norm_num, ⟨0, by norm_num⟩⟩
private theorem exists_730 : ∃ x y z w : ℕ, 730 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ IsSquare (x + 3 * y + 5 * z) :=
  ⟨0, 27, 0, 1, by norm_num, ⟨9, by norm_num⟩⟩
private theorem exists_731 : ∃ x y z w : ℕ, 731 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ IsSquare (x + 3 * y + 5 * z) :=
  ⟨0, 13, 21, 11, by norm_num, ⟨12, by norm_num⟩⟩
private theorem exists_732 : ∃ x y z w : ℕ, 732 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ IsSquare (x + 3 * y + 5 * z) :=
  ⟨1, 1, 1, 27, by norm_num, ⟨3, by norm_num⟩⟩
private theorem exists_733 : ∃ x y z w : ℕ, 733 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ IsSquare (x + 3 * y + 5 * z) :=
  ⟨0, 27, 0, 2, by norm_num, ⟨9, by norm_num⟩⟩
private theorem exists_734 : ∃ x y z w : ℕ, 734 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ IsSquare (x + 3 * y + 5 * z) :=
  ⟨0, 7, 3, 26, by norm_num, ⟨6, by norm_num⟩⟩
private theorem exists_735 : ∃ x y z w : ℕ, 735 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ IsSquare (x + 3 * y + 5 * z) :=
  ⟨1, 23, 6, 13, by norm_num, ⟨10, by norm_num⟩⟩
private theorem exists_736 : ∃ x y z w : ℕ, 736 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ IsSquare (x + 3 * y + 5 * z) :=
  ⟨4, 0, 12, 24, by norm_num, ⟨8, by norm_num⟩⟩
private theorem exists_737 : ∃ x y z w : ℕ, 737 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ IsSquare (x + 3 * y + 5 * z) :=
  ⟨0, 2, 2, 27, by norm_num, ⟨4, by norm_num⟩⟩
private theorem exists_738 : ∃ x y z w : ℕ, 738 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ IsSquare (x + 3 * y + 5 * z) :=
  ⟨0, 3, 0, 27, by norm_num, ⟨3, by norm_num⟩⟩
private theorem exists_739 : ∃ x y z w : ℕ, 739 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ IsSquare (x + 3 * y + 5 * z) :=
  ⟨0, 3, 27, 1, by norm_num, ⟨12, by norm_num⟩⟩
private theorem exists_740 : ∃ x y z w : ℕ, 740 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ IsSquare (x + 3 * y + 5 * z) :=
  ⟨0, 8, 24, 10, by norm_num, ⟨12, by norm_num⟩⟩
private theorem exists_741 : ∃ x y z w : ℕ, 741 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ IsSquare (x + 3 * y + 5 * z) :=
  ⟨0, 17, 14, 16, by norm_num, ⟨11, by norm_num⟩⟩
private theorem exists_742 : ∃ x y z w : ℕ, 742 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ IsSquare (x + 3 * y + 5 * z) :=
  ⟨0, 3, 27, 2, by norm_num, ⟨12, by norm_num⟩⟩
private theorem exists_743 : ∃ x y z w : ℕ, 743 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ IsSquare (x + 3 * y + 5 * z) :=
  ⟨1, 6, 9, 25, by norm_num, ⟨8, by norm_num⟩⟩
private theorem exists_744 : ∃ x y z w : ℕ, 744 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ IsSquare (x + 3 * y + 5 * z) :=
  ⟨2, 14, 20, 12, by norm_num, ⟨12, by norm_num⟩⟩
private theorem exists_745 : ∃ x y z w : ℕ, 745 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ IsSquare (x + 3 * y + 5 * z) :=
  ⟨0, 27, 0, 4, by norm_num, ⟨9, by norm_num⟩⟩
private theorem exists_746 : ∃ x y z w : ℕ, 746 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ IsSquare (x + 3 * y + 5 * z) :=
  ⟨0, 15, 11, 20, by norm_num, ⟨10, by norm_num⟩⟩
private theorem exists_747 : ∃ x y z w : ℕ, 747 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ IsSquare (x + 3 * y + 5 * z) :=
  ⟨0, 3, 27, 3, by norm_num, ⟨12, by norm_num⟩⟩
private theorem exists_748 : ∃ x y z w : ℕ, 748 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ IsSquare (x + 3 * y + 5 * z) :=
  ⟨0, 18, 18, 10, by norm_num, ⟨12, by norm_num⟩⟩
private theorem exists_749 : ∃ x y z w : ℕ, 749 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ IsSquare (x + 3 * y + 5 * z) :=
  ⟨0, 3, 8, 26, by norm_num, ⟨7, by norm_num⟩⟩
private theorem exists_750 : ∃ x y z w : ℕ, 750 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ IsSquare (x + 3 * y + 5 * z) :=
  ⟨0, 25, 5, 10, by norm_num, ⟨10, by norm_num⟩⟩
private theorem exists_751 : ∃ x y z w : ℕ, 751 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ IsSquare (x + 3 * y + 5 * z) :=
  ⟨3, 2, 27, 3, by norm_num, ⟨12, by norm_num⟩⟩
private theorem exists_752 : ∃ x y z w : ℕ, 752 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ IsSquare (x + 3 * y + 5 * z) :=
  ⟨8, 12, 20, 12, by norm_num, ⟨12, by norm_num⟩⟩
private theorem exists_753 : ∃ x y z w : ℕ, 753 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ IsSquare (x + 3 * y + 5 * z) :=
  ⟨0, 8, 8, 25, by norm_num, ⟨8, by norm_num⟩⟩
private theorem exists_754 : ∃ x y z w : ℕ, 754 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ IsSquare (x + 3 * y + 5 * z) :=
  ⟨0, 0, 5, 27, by norm_num, ⟨5, by norm_num⟩⟩
private theorem exists_755 : ∃ x y z w : ℕ, 755 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ IsSquare (x + 3 * y + 5 * z) :=
  ⟨0, 3, 11, 25, by norm_num, ⟨8, by norm_num⟩⟩
private theorem exists_756 : ∃ x y z w : ℕ, 756 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ IsSquare (x + 3 * y + 5 * z) :=
  ⟨1, 5, 21, 17, by norm_num, ⟨11, by norm_num⟩⟩
private theorem exists_757 : ∃ x y z w : ℕ, 757 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ IsSquare (x + 3 * y + 5 * z) :=
  ⟨0, 12, 17, 18, by norm_num, ⟨11, by norm_num⟩⟩
private theorem exists_758 : ∃ x y z w : ℕ, 758 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ IsSquare (x + 3 * y + 5 * z) :=
  ⟨0, 2, 15, 23, by norm_num, ⟨9, by norm_num⟩⟩
private theorem exists_759 : ∃ x y z w : ℕ, 759 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ IsSquare (x + 3 * y + 5 * z) :=
  ⟨1, 1, 9, 26, by norm_num, ⟨7, by norm_num⟩⟩
private theorem exists_760 : ∃ x y z w : ℕ, 760 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ IsSquare (x + 3 * y + 5 * z) :=
  ⟨2, 4, 26, 8, by norm_num, ⟨12, by norm_num⟩⟩
private theorem exists_761 : ∃ x y z w : ℕ, 761 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ IsSquare (x + 3 * y + 5 * z) :=
  ⟨0, 0, 20, 19, by norm_num, ⟨10, by norm_num⟩⟩
private theorem exists_762 : ∃ x y z w : ℕ, 762 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ IsSquare (x + 3 * y + 5 * z) :=
  ⟨1, 6, 25, 10, by norm_num, ⟨12, by norm_num⟩⟩
private theorem exists_763 : ∃ x y z w : ℕ, 763 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ IsSquare (x + 3 * y + 5 * z) :=
  ⟨0, 3, 27, 5, by norm_num, ⟨12, by norm_num⟩⟩
private theorem exists_764 : ∃ x y z w : ℕ, 764 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ IsSquare (x + 3 * y + 5 * z) :=
  ⟨3, 1, 15, 23, by norm_num, ⟨9, by norm_num⟩⟩
private theorem exists_765 : ∃ x y z w : ℕ, 765 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ IsSquare (x + 3 * y + 5 * z) :=
  ⟨0, 8, 5, 26, by norm_num, ⟨7, by norm_num⟩⟩
private theorem exists_766 : ∃ x y z w : ℕ, 766 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ IsSquare (x + 3 * y + 5 * z) :=
  ⟨0, 17, 6, 21, by norm_num, ⟨9, by norm_num⟩⟩
private theorem exists_767 : ∃ x y z w : ℕ, 767 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ IsSquare (x + 3 * y + 5 * z) :=
  ⟨1, 18, 9, 19, by norm_num, ⟨10, by norm_num⟩⟩
private theorem exists_768 : ∃ x y z w : ℕ, 768 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ IsSquare (x + 3 * y + 5 * z) :=
  ⟨16, 16, 0, 16, by norm_num, ⟨8, by norm_num⟩⟩
private theorem exists_769 : ∃ x y z w : ℕ, 769 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ IsSquare (x + 3 * y + 5 * z) :=
  ⟨0, 2, 6, 27, by norm_num, ⟨6, by norm_num⟩⟩
private theorem exists_770 : ∃ x y z w : ℕ, 770 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ IsSquare (x + 3 * y + 5 * z) :=
  ⟨0, 13, 5, 24, by norm_num, ⟨8, by norm_num⟩⟩
private theorem exists_771 : ∃ x y z w : ℕ, 771 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ IsSquare (x + 3 * y + 5 * z) :=
  ⟨0, 25, 5, 11, by norm_num, ⟨10, by norm_num⟩⟩
private theorem exists_772 : ∃ x y z w : ℕ, 772 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ IsSquare (x + 3 * y + 5 * z) :=
  ⟨4, 20, 16, 10, by norm_num, ⟨12, by norm_num⟩⟩
private theorem exists_773 : ∃ x y z w : ℕ, 773 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ IsSquare (x + 3 * y + 5 * z) :=
  ⟨0, 7, 20, 18, by norm_num, ⟨11, by norm_num⟩⟩
private theorem exists_774 : ∃ x y z w : ℕ, 774 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ IsSquare (x + 3 * y + 5 * z) :=
  ⟨0, 3, 27, 6, by norm_num, ⟨12, by norm_num⟩⟩
private theorem exists_775 : ∃ x y z w : ℕ, 775 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ IsSquare (x + 3 * y + 5 * z) :=
  ⟨1, 3, 18, 21, by norm_num, ⟨10, by norm_num⟩⟩
private theorem exists_776 : ∃ x y z w : ℕ, 776 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ IsSquare (x + 3 * y + 5 * z) :=
  ⟨2, 24, 14, 0, by norm_num, ⟨12, by norm_num⟩⟩
private theorem exists_777 : ∃ x y z w : ℕ, 777 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ IsSquare (x + 3 * y + 5 * z) :=
  ⟨1, 10, 10, 24, by norm_num, ⟨9, by norm_num⟩⟩
private theorem exists_778 : ∃ x y z w : ℕ, 778 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ IsSquare (x + 3 * y + 5 * z) :=
  ⟨0, 27, 0, 7, by norm_num, ⟨9, by norm_num⟩⟩
private theorem exists_779 : ∃ x y z w : ℕ, 779 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ IsSquare (x + 3 * y + 5 * z) :=
  ⟨0, 13, 21, 13, by norm_num, ⟨12, by norm_num⟩⟩
private theorem exists_780 : ∃ x y z w : ℕ, 780 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ IsSquare (x + 3 * y + 5 * z) :=
  ⟨0, 10, 14, 22, by norm_num, ⟨10, by norm_num⟩⟩
private theorem exists_781 : ∃ x y z w : ℕ, 781 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ IsSquare (x + 3 * y + 5 * z) :=
  ⟨5, 8, 4, 26, by norm_num, ⟨7, by norm_num⟩⟩
private theorem exists_782 : ∃ x y z w : ℕ, 782 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ IsSquare (x + 3 * y + 5 * z) :=
  ⟨0, 22, 3, 17, by norm_num, ⟨9, by norm_num⟩⟩
private theorem exists_783 : ∃ x y z w : ℕ, 783 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ IsSquare (x + 3 * y + 5 * z) :=
  ⟨1, 6, 25, 11, by norm_num, ⟨12, by norm_num⟩⟩
private theorem exists_784 : ∃ x y z w : ℕ, 784 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ IsSquare (x + 3 * y + 5 * z) :=
  ⟨0, 0, 0, 28, by norm_num, ⟨0, by norm_num⟩⟩
private theorem exists_785 : ∃ x y z w : ℕ, 785 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ IsSquare (x + 3 * y + 5 * z) :=
  ⟨1, 0, 0, 28, by norm_num, ⟨1, by norm_num⟩⟩
private theorem exists_786 : ∃ x y z w : ℕ, 786 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ IsSquare (x + 3 * y + 5 * z) :=
  ⟨1, 0, 16, 23, by norm_num, ⟨9, by norm_num⟩⟩
private theorem exists_787 : ∃ x y z w : ℕ, 787 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ IsSquare (x + 3 * y + 5 * z) :=
  ⟨0, 3, 27, 7, by norm_num, ⟨12, by norm_num⟩⟩
private theorem exists_788 : ∃ x y z w : ℕ, 788 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ IsSquare (x + 3 * y + 5 * z) :=
  ⟨0, 20, 8, 18, by norm_num, ⟨10, by norm_num⟩⟩
private theorem exists_789 : ∃ x y z w : ℕ, 789 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ IsSquare (x + 3 * y + 5 * z) :=
  ⟨0, 2, 23, 16, by norm_num, ⟨11, by norm_num⟩⟩
private theorem exists_790 : ∃ x y z w : ℕ, 790 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ IsSquare (x + 3 * y + 5 * z) :=
  ⟨0, 23, 15, 6, by norm_num, ⟨12, by norm_num⟩⟩
private theorem exists_791 : ∃ x y z w : ℕ, 791 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ IsSquare (x + 3 * y + 5 * z) :=
  ⟨1, 5, 21, 18, by norm_num, ⟨11, by norm_num⟩⟩
private theorem exists_792 : ∃ x y z w : ℕ, 792 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ IsSquare (x + 3 * y + 5 * z) :=
  ⟨0, 2, 2, 28, by norm_num, ⟨4, by norm_num⟩⟩
private theorem exists_793 : ∃ x y z w : ℕ, 793 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ IsSquare (x + 3 * y + 5 * z) :=
  ⟨0, 3, 0, 28, by norm_num, ⟨3, by norm_num⟩⟩
private theorem exists_794 : ∃ x y z w : ℕ, 794 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ IsSquare (x + 3 * y + 5 * z) :=
  ⟨0, 12, 17, 19, by norm_num, ⟨11, by norm_num⟩⟩
private theorem exists_795 : ∃ x y z w : ℕ, 795 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ IsSquare (x + 3 * y + 5 * z) :=
  ⟨1, 1, 28, 3, by norm_num, ⟨12, by norm_num⟩⟩
private theorem exists_796 : ∃ x y z w : ℕ, 796 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ IsSquare (x + 3 * y + 5 * z) :=
  ⟨1, 25, 1, 13, by norm_num, ⟨9, by norm_num⟩⟩
private theorem exists_797 : ∃ x y z w : ℕ, 797 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ IsSquare (x + 3 * y + 5 * z) :=
  ⟨0, 27, 8, 2, by norm_num, ⟨11, by norm_num⟩⟩
private theorem exists_798 : ∃ x y z w : ℕ, 798 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ IsSquare (x + 3 * y + 5 * z) :=
  ⟨0, 5, 17, 22, by norm_num, ⟨10, by norm_num⟩⟩
private theorem exists_799 : ∃ x y z w : ℕ, 799 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ IsSquare (x + 3 * y + 5 * z) :=
  ⟨3, 22, 15, 9, by norm_num, ⟨12, by norm_num⟩⟩
private theorem exists_800 : ∃ x y z w : ℕ, 800 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ IsSquare (x + 3 * y + 5 * z) :=
  ⟨0, 0, 20, 20, by norm_num, ⟨10, by norm_num⟩⟩
private theorem exists_801 : ∃ x y z w : ℕ, 801 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ IsSquare (x + 3 * y + 5 * z) :=
  ⟨0, 12, 9, 24, by norm_num, ⟨9, by norm_num⟩⟩
private theorem exists_802 : ∃ x y z w : ℕ, 802 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ IsSquare (x + 3 * y + 5 * z) :=
  ⟨0, 3, 8, 27, by norm_num, ⟨7, by norm_num⟩⟩
private theorem exists_803 : ∃ x y z w : ℕ, 803 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ IsSquare (x + 3 * y + 5 * z) :=
  ⟨0, 23, 15, 7, by norm_num, ⟨12, by norm_num⟩⟩
private theorem exists_804 : ∃ x y z w : ℕ, 804 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ IsSquare (x + 3 * y + 5 * z) :=
  ⟨0, 8, 8, 26, by norm_num, ⟨8, by norm_num⟩⟩
private theorem exists_805 : ∃ x y z w : ℕ, 805 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ IsSquare (x + 3 * y + 5 * z) :=
  ⟨0, 2, 15, 24, by norm_num, ⟨9, by norm_num⟩⟩
private theorem exists_806 : ∃ x y z w : ℕ, 806 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ IsSquare (x + 3 * y + 5 * z) :=
  ⟨0, 3, 11, 26, by norm_num, ⟨8, by norm_num⟩⟩
private theorem exists_807 : ∃ x y z w : ℕ, 807 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ IsSquare (x + 3 * y + 5 * z) :=
  ⟨1, 11, 3, 26, by norm_num, ⟨7, by norm_num⟩⟩
private theorem exists_808 : ∃ x y z w : ℕ, 808 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ IsSquare (x + 3 * y + 5 * z) :=
  ⟨8, 2, 26, 8, by norm_num, ⟨12, by norm_num⟩⟩
private theorem exists_809 : ∃ x y z w : ℕ, 809 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ IsSquare (x + 3 * y + 5 * z) :=
  ⟨0, 0, 5, 28, by norm_num, ⟨5, by norm_num⟩⟩
private theorem exists_810 : ∃ x y z w : ℕ, 810 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ IsSquare (x + 3 * y + 5 * z) :=
  ⟨0, 7, 20, 19, by norm_num, ⟨11, by norm_num⟩⟩
private theorem exists_811 : ∃ x y z w : ℕ, 811 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ IsSquare (x + 3 * y + 5 * z) :=
  ⟨1, 1, 28, 5, by norm_num, ⟨12, by norm_num⟩⟩
private theorem exists_812 : ∃ x y z w : ℕ, 812 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ IsSquare (x + 3 * y + 5 * z) :=
  ⟨0, 18, 2, 22, by norm_num, ⟨8, by norm_num⟩⟩
private theorem exists_813 : ∃ x y z w : ℕ, 813 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ IsSquare (x + 3 * y + 5 * z) :=
  ⟨0, 5, 2, 28, by norm_num, ⟨5, by norm_num⟩⟩
private theorem exists_814 : ∃ x y z w : ℕ, 814 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ IsSquare (x + 3 * y + 5 * z) :=
  ⟨1, 16, 19, 14, by norm_num, ⟨12, by norm_num⟩⟩
private theorem exists_815 : ∃ x y z w : ℕ, 815 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ IsSquare (x + 3 * y + 5 * z) :=
  ⟨3, 9, 14, 23, by norm_num, ⟨10, by norm_num⟩⟩
private theorem exists_816 : ∃ x y z w : ℕ, 816 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ IsSquare (x + 3 * y + 5 * z) :=
  ⟨4, 0, 28, 4, by norm_num, ⟨12, by norm_num⟩⟩
private theorem exists_817 : ∃ x y z w : ℕ, 817 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ IsSquare (x + 3 * y + 5 * z) :=
  ⟨0, 18, 18, 13, by norm_num, ⟨12, by norm_num⟩⟩
private theorem exists_818 : ∃ x y z w : ℕ, 818 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ IsSquare (x + 3 * y + 5 * z) :=
  ⟨0, 7, 12, 25, by norm_num, ⟨9, by norm_num⟩⟩
private theorem exists_819 : ∃ x y z w : ℕ, 819 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ IsSquare (x + 3 * y + 5 * z) :=
  ⟨0, 3, 27, 9, by norm_num, ⟨12, by norm_num⟩⟩
private theorem exists_820 : ∃ x y z w : ℕ, 820 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ IsSquare (x + 3 * y + 5 * z) :=
  ⟨0, 12, 0, 26, by norm_num, ⟨6, by norm_num⟩⟩
private theorem exists_821 : ∃ x y z w : ℕ, 821 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ IsSquare (x + 3 * y + 5 * z) :=
  ⟨2, 3, 22, 18, by norm_num, ⟨11, by norm_num⟩⟩
private theorem exists_822 : ∃ x y z w : ℕ, 822 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ IsSquare (x + 3 * y + 5 * z) :=
  ⟨0, 2, 23, 17, by norm_num, ⟨11, by norm_num⟩⟩
private theorem exists_823 : ∃ x y z w : ℕ, 823 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ IsSquare (x + 3 * y + 5 * z) :=
  ⟨1, 25, 1, 14, by norm_num, ⟨9, by norm_num⟩⟩
private theorem exists_824 : ∃ x y z w : ℕ, 824 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ IsSquare (x + 3 * y + 5 * z) :=
  ⟨0, 2, 6, 28, by norm_num, ⟨6, by norm_num⟩⟩
private theorem exists_825 : ∃ x y z w : ℕ, 825 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ IsSquare (x + 3 * y + 5 * z) :=
  ⟨0, 10, 14, 23, by norm_num, ⟨10, by norm_num⟩⟩
private theorem exists_826 : ∃ x y z w : ℕ, 826 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ IsSquare (x + 3 * y + 5 * z) :=
  ⟨1, 5, 4, 28, by norm_num, ⟨6, by norm_num⟩⟩
private theorem exists_827 : ∃ x y z w : ℕ, 827 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ IsSquare (x + 3 * y + 5 * z) :=
  ⟨3, 17, 23, 0, by norm_num, ⟨13, by norm_num⟩⟩
private theorem exists_828 : ∃ x y z w : ℕ, 828 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ IsSquare (x + 3 * y + 5 * z) :=
  ⟨1, 5, 21, 19, by norm_num, ⟨11, by norm_num⟩⟩
private theorem exists_829 : ∃ x y z w : ℕ, 829 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ IsSquare (x + 3 * y + 5 * z) :=
  ⟨0, 27, 0, 10, by norm_num, ⟨9, by norm_num⟩⟩
private theorem exists_830 : ∃ x y z w : ℕ, 830 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ IsSquare (x + 3 * y + 5 * z) :=
  ⟨0, 15, 11, 22, by norm_num, ⟨10, by norm_num⟩⟩
private theorem exists_831 : ∃ x y z w : ℕ, 831 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ IsSquare (x + 3 * y + 5 * z) :=
  ⟨1, 6, 25, 13, by norm_num, ⟨12, by norm_num⟩⟩
private theorem exists_832 : ∃ x y z w : ℕ, 832 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ IsSquare (x + 3 * y + 5 * z) :=
  ⟨4, 4, 4, 28, by norm_num, ⟨6, by norm_num⟩⟩
private theorem exists_833 : ∃ x y z w : ℕ, 833 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ IsSquare (x + 3 * y + 5 * z) :=
  ⟨0, 12, 17, 20, by norm_num, ⟨11, by norm_num⟩⟩
private theorem exists_834 : ∃ x y z w : ℕ, 834 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ IsSquare (x + 3 * y + 5 * z) :=
  ⟨1, 0, 7, 28, by norm_num, ⟨6, by norm_num⟩⟩
private theorem exists_835 : ∃ x y z w : ℕ, 835 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ IsSquare (x + 3 * y + 5 * z) :=
  ⟨0, 13, 21, 15, by norm_num, ⟨12, by norm_num⟩⟩
private theorem exists_836 : ∃ x y z w : ℕ, 836 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ IsSquare (x + 3 * y + 5 * z) :=
  ⟨0, 8, 24, 14, by norm_num, ⟨12, by norm_num⟩⟩
private theorem exists_837 : ∃ x y z w : ℕ, 837 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ IsSquare (x + 3 * y + 5 * z) :=
  ⟨1, 16, 24, 2, by norm_num, ⟨13, by norm_num⟩⟩
private theorem exists_838 : ∃ x y z w : ℕ, 838 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ IsSquare (x + 3 * y + 5 * z) :=
  ⟨0, 3, 27, 10, by norm_num, ⟨12, by norm_num⟩⟩
private theorem exists_839 : ∃ x y z w : ℕ, 839 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ IsSquare (x + 3 * y + 5 * z) :=
  ⟨2, 9, 23, 15, by norm_num, ⟨12, by norm_num⟩⟩
private theorem exists_840 : ∃ x y z w : ℕ, 840 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ IsSquare (x + 3 * y + 5 * z) :=
  ⟨2, 4, 26, 12, by norm_num, ⟨12, by norm_num⟩⟩
private theorem exists_841 : ∃ x y z w : ℕ, 841 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ IsSquare (x + 3 * y + 5 * z) :=
  ⟨0, 0, 0, 29, by norm_num, ⟨0, by norm_num⟩⟩
private theorem exists_842 : ∃ x y z w : ℕ, 842 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ IsSquare (x + 3 * y + 5 * z) :=
  ⟨0, 7, 3, 28, by norm_num, ⟨6, by norm_num⟩⟩
private theorem exists_843 : ∃ x y z w : ℕ, 843 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ IsSquare (x + 3 * y + 5 * z) :=
  ⟨0, 5, 17, 23, by norm_num, ⟨10, by norm_num⟩⟩
private theorem exists_844 : ∃ x y z w : ℕ, 844 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ IsSquare (x + 3 * y + 5 * z) :=
  ⟨0, 18, 18, 14, by norm_num, ⟨12, by norm_num⟩⟩
private theorem exists_845 : ∃ x y z w : ℕ, 845 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ IsSquare (x + 3 * y + 5 * z) :=
  ⟨0, 13, 26, 0, by norm_num, ⟨13, by norm_num⟩⟩
private theorem exists_846 : ∃ x y z w : ℕ, 846 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ IsSquare (x + 3 * y + 5 * z) :=
  ⟨0, 13, 26, 1, by norm_num, ⟨13, by norm_num⟩⟩
private theorem exists_847 : ∃ x y z w : ℕ, 847 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ IsSquare (x + 3 * y + 5 * z) :=
  ⟨1, 6, 9, 27, by norm_num, ⟨8, by norm_num⟩⟩
private theorem exists_848 : ∃ x y z w : ℕ, 848 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ IsSquare (x + 3 * y + 5 * z) :=
  ⟨16, 0, 4, 24, by norm_num, ⟨6, by norm_num⟩⟩
private theorem exists_849 : ∃ x y z w : ℕ, 849 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ IsSquare (x + 3 * y + 5 * z) :=
  ⟨0, 2, 2, 29, by norm_num, ⟨4, by norm_num⟩⟩
private theorem exists_850 : ∃ x y z w : ℕ, 850 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ IsSquare (x + 3 * y + 5 * z) :=
  ⟨0, 3, 0, 29, by norm_num, ⟨3, by norm_num⟩⟩

private theorem block_701_725 (n : ℕ) (hlo : 701 ≤ n) (hhi : n ≤ 725) :
    ∃ x y z w : ℕ, n = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ IsSquare (x + 3 * y + 5 * z) := by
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
    ∃ x y z w : ℕ, n = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ IsSquare (x + 3 * y + 5 * z) := by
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
private theorem block_751_775 (n : ℕ) (hlo : 751 ≤ n) (hhi : n ≤ 775) :
    ∃ x y z w : ℕ, n = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ IsSquare (x + 3 * y + 5 * z) := by
  interval_cases n
  · exact exists_751
  · exact exists_752
  · exact exists_753
  · exact exists_754
  · exact exists_755
  · exact exists_756
  · exact exists_757
  · exact exists_758
  · exact exists_759
  · exact exists_760
  · exact exists_761
  · exact exists_762
  · exact exists_763
  · exact exists_764
  · exact exists_765
  · exact exists_766
  · exact exists_767
  · exact exists_768
  · exact exists_769
  · exact exists_770
  · exact exists_771
  · exact exists_772
  · exact exists_773
  · exact exists_774
  · exact exists_775
private theorem block_776_800 (n : ℕ) (hlo : 776 ≤ n) (hhi : n ≤ 800) :
    ∃ x y z w : ℕ, n = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ IsSquare (x + 3 * y + 5 * z) := by
  interval_cases n
  · exact exists_776
  · exact exists_777
  · exact exists_778
  · exact exists_779
  · exact exists_780
  · exact exists_781
  · exact exists_782
  · exact exists_783
  · exact exists_784
  · exact exists_785
  · exact exists_786
  · exact exists_787
  · exact exists_788
  · exact exists_789
  · exact exists_790
  · exact exists_791
  · exact exists_792
  · exact exists_793
  · exact exists_794
  · exact exists_795
  · exact exists_796
  · exact exists_797
  · exact exists_798
  · exact exists_799
  · exact exists_800
private theorem block_801_825 (n : ℕ) (hlo : 801 ≤ n) (hhi : n ≤ 825) :
    ∃ x y z w : ℕ, n = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ IsSquare (x + 3 * y + 5 * z) := by
  interval_cases n
  · exact exists_801
  · exact exists_802
  · exact exists_803
  · exact exists_804
  · exact exists_805
  · exact exists_806
  · exact exists_807
  · exact exists_808
  · exact exists_809
  · exact exists_810
  · exact exists_811
  · exact exists_812
  · exact exists_813
  · exact exists_814
  · exact exists_815
  · exact exists_816
  · exact exists_817
  · exact exists_818
  · exact exists_819
  · exact exists_820
  · exact exists_821
  · exact exists_822
  · exact exists_823
  · exact exists_824
  · exact exists_825
private theorem block_826_850 (n : ℕ) (hlo : 826 ≤ n) (hhi : n ≤ 850) :
    ∃ x y z w : ℕ, n = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ IsSquare (x + 3 * y + 5 * z) := by
  interval_cases n
  · exact exists_826
  · exact exists_827
  · exact exists_828
  · exact exists_829
  · exact exists_830
  · exact exists_831
  · exact exists_832
  · exact exists_833
  · exact exists_834
  · exact exists_835
  · exact exists_836
  · exact exists_837
  · exact exists_838
  · exact exists_839
  · exact exists_840
  · exact exists_841
  · exact exists_842
  · exact exists_843
  · exact exists_844
  · exact exists_845
  · exact exists_846
  · exact exists_847
  · exact exists_848
  · exact exists_849
  · exact exists_850

private theorem of_range (n : ℕ) (hlo : 701 ≤ n) (hN : n ≤ 850) :
    ∃ x y z w : ℕ, n = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ IsSquare (x + 3 * y + 5 * z) := by
  rcases Nat.lt_or_ge n 726 with h726 | h726
  · exact block_701_725 n hlo (Nat.lt_succ_iff.mp h726)
  rcases Nat.lt_or_ge n 751 with h751 | h751
  · exact block_726_750 n h726 (Nat.lt_succ_iff.mp h751)
  rcases Nat.lt_or_ge n 776 with h776 | h776
  · exact block_751_775 n h751 (Nat.lt_succ_iff.mp h776)
  rcases Nat.lt_or_ge n 801 with h801 | h801
  · exact block_776_800 n h776 (Nat.lt_succ_iff.mp h801)
  rcases Nat.lt_or_ge n 826 with h826 | h826
  · exact block_801_825 n h801 (Nat.lt_succ_iff.mp h826)
  exact block_826_850 n h826 hN

def H1 : Prop := ∀ n : ℕ, 700 < n → n ≤ 850 → ∃ x y z w : ℕ, n = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ IsSquare (x + 3 * y + 5 * z)

def H2 : Prop := ∀ n : ℕ, 850 < n → ∃ x y z w : ℕ, n = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ IsSquare (x + 3 * y + 5 * z)

theorem H1_holds : H1 := by
  intro n hlo hhi
  have hl : 701 ≤ n := by omega
  exact of_range n hl hhi

theorem main : H1 → H2 → OMA.R_oeis_a273302_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 n hlo
  by_cases hle : n ≤ 850
  · exact h1 n hlo hle
  · exact h2 n (by omega)

end OMA.R_oeis_a273302_R1_H2_R1_H2_R1_H2_R1_H2_R1

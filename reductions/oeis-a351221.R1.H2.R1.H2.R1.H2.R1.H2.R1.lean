import OMAReductions.R_oeis_a351221_R1_H2_R1_H2_R1_H2_R1
import Mathlib

/-! Threshold split for H2 of oeis-a351221.R1.H2.R1.H2.R1.H2.R1 at n = 900 (cases in [751, 900]). -/

namespace OMA.R_oeis_a351221_R1_H2_R1_H2_R1_H2_R1_H2_R1

private theorem exists_751 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 751 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨1, 1, 5, 25, by norm_num, by norm_num⟩
private theorem exists_752 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 752 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨3, 6, 71, 379, by norm_num, by norm_num⟩
private theorem exists_753 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 753 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨1, 2, 4, 25, by norm_num, by norm_num⟩
private theorem exists_754 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 754 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨1, 0, 9, 5, by norm_num, by norm_num⟩
private theorem exists_755 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 755 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨1, 1, 9, 5, by norm_num, by norm_num⟩
private theorem exists_756 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 756 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨1, 0, 3, 27, by norm_num, by norm_num⟩
private theorem exists_757 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 757 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨1, 1, 3, 27, by norm_num, by norm_num⟩
private theorem exists_758 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 758 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨5, 5, 169, 2646, by norm_num, by norm_num⟩
private theorem exists_759 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 759 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨5, 9, 197, 1919, by norm_num, by norm_num⟩
private theorem exists_760 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 760 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨1, 3, 3, 2, by norm_num, by norm_num⟩
private theorem exists_761 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 761 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨5, 14, 162, 331, by norm_num, by norm_num⟩
private theorem exists_762 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 762 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨1, 3, 2, 5, by norm_num, by norm_num⟩
private theorem exists_763 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 763 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨15, 37, 1553, 48783, by norm_num, by norm_num⟩
private theorem exists_764 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 764 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨1, 2, 6, 22, by norm_num, by norm_num⟩
private theorem exists_765 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 765 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨1, 0, 9, 6, by norm_num, by norm_num⟩
private theorem exists_766 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 766 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨1, 1, 9, 6, by norm_num, by norm_num⟩
private theorem exists_767 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 767 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨1, 2, 3, 26, by norm_num, by norm_num⟩
private theorem exists_768 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 768 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨1, 0, 8, 16, by norm_num, by norm_num⟩
private theorem exists_769 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 769 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨1, 1, 8, 16, by norm_num, by norm_num⟩
private theorem exists_770 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 770 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨3, 7, 5, 666, by norm_num, by norm_num⟩
private theorem exists_771 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 771 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨9, 22, 143, 17130, by norm_num, by norm_num⟩
private theorem exists_772 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 772 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨1, 2, 8, 14, by norm_num, by norm_num⟩
private theorem exists_773 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 773 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨1, 3, 2, 6, by norm_num, by norm_num⟩
private theorem exists_774 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 774 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨4, 2, 71, 1677, by norm_num, by norm_num⟩
private theorem exists_775 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 775 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨2, 0, 15, 215, by norm_num, by norm_num⟩
private theorem exists_776 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 776 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨2, 2, 15, 215, by norm_num, by norm_num⟩
private theorem exists_777 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 777 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨4, 9, 83, 1442, by norm_num, by norm_num⟩
private theorem exists_778 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 778 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨1, 0, 9, 7, by norm_num, by norm_num⟩
private theorem exists_779 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 779 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨1, 1, 9, 7, by norm_num, by norm_num⟩
private theorem exists_780 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 780 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨3, 2, 50, 666, by norm_num, by norm_num⟩
private theorem exists_781 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 781 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨1, 3, 3, 5, by norm_num, by norm_num⟩
private theorem exists_782 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 782 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨3, 0, 53, 649, by norm_num, by norm_num⟩
private theorem exists_783 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 783 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨2, 6, 15, 9, by norm_num, by norm_num⟩
private theorem exists_784 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 784 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨1, 0, 0, 28, by norm_num, by norm_num⟩
private theorem exists_785 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 785 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨1, 0, 1, 28, by norm_num, by norm_num⟩
private theorem exists_786 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 786 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨1, 1, 1, 28, by norm_num, by norm_num⟩
private theorem exists_787 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 787 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨3, 0, 83, 44, by norm_num, by norm_num⟩
private theorem exists_788 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 788 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨3, 2, 83, 51, by norm_num, by norm_num⟩
private theorem exists_789 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 789 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨15, 24, 749, 91520, by norm_num, by norm_num⟩
private theorem exists_790 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 790 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨2, 6, 15, 23, by norm_num, by norm_num⟩
private theorem exists_791 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 791 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨5, 9, 157, 2821, by norm_num, by norm_num⟩
private theorem exists_792 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 792 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨1, 0, 2, 28, by norm_num, by norm_num⟩
private theorem exists_793 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 793 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨1, 0, 4, 27, by norm_num, by norm_num⟩
private theorem exists_794 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 794 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨1, 1, 4, 27, by norm_num, by norm_num⟩
private theorem exists_795 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 795 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨2, 2, 31, 145, by norm_num, by norm_num⟩
private theorem exists_796 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 796 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨10, 10, 791, 17323, by norm_num, by norm_num⟩
private theorem exists_797 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 797 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨1, 2, 9, 2, by norm_num, by norm_num⟩
private theorem exists_798 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 798 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨3, 7, 73, 274, by norm_num, by norm_num⟩
private theorem exists_799 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 799 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨11, 32, 551, 13208, by norm_num, by norm_num⟩
private theorem exists_800 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 800 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨6, 5, 331, 1022, by norm_num, by norm_num⟩
private theorem exists_801 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 801 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨1, 0, 5, 26, by norm_num, by norm_num⟩
private theorem exists_802 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 802 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨1, 1, 5, 26, by norm_num, by norm_num⟩
private theorem exists_803 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 803 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨12, 22, 343, 47371, by norm_num, by norm_num⟩
private theorem exists_804 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 804 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨1, 2, 4, 26, by norm_num, by norm_num⟩
private theorem exists_805 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 805 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨1, 3, 3, 7, by norm_num, by norm_num⟩
private theorem exists_806 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 806 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨5, 15, 61, 988, by norm_num, by norm_num⟩
private theorem exists_807 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 807 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨1, 2, 7, 20, by norm_num, by norm_num⟩
private theorem exists_808 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 808 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨2, 1, 35, 94, by norm_num, by norm_num⟩
private theorem exists_809 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 809 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨1, 2, 6, 23, by norm_num, by norm_num⟩
private theorem exists_810 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 810 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨1, 0, 9, 9, by norm_num, by norm_num⟩
private theorem exists_811 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 811 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨1, 0, 3, 28, by norm_num, by norm_num⟩
private theorem exists_812 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 812 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨1, 1, 3, 28, by norm_num, by norm_num⟩
private theorem exists_813 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 813 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨3, 5, 62, 582, by norm_num, by norm_num⟩
private theorem exists_814 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 814 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨1, 2, 5, 25, by norm_num, by norm_num⟩
private theorem exists_815 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 815 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨11, 18, 295, 37204, by norm_num, by norm_num⟩
private theorem exists_816 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 816 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨3, 2, 79, 319, by norm_num, by norm_num⟩
private theorem exists_817 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 817 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨3, 6, 56, 611, by norm_num, by norm_num⟩
private theorem exists_818 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 818 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨1, 2, 9, 5, by norm_num, by norm_num⟩
private theorem exists_819 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 819 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨4, 7, 115, 1310, by norm_num, by norm_num⟩
private theorem exists_820 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 820 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨1, 2, 3, 27, by norm_num, by norm_num⟩
private theorem exists_821 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 821 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨3, 1, 59, 627, by norm_num, by norm_num⟩
private theorem exists_822 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 822 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨6, 17, 67, 3730, by norm_num, by norm_num⟩
private theorem exists_823 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 823 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨5, 2, 143, 3152, by norm_num, by norm_num⟩
private theorem exists_824 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 824 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨7, 18, 31, 7931, by norm_num, by norm_num⟩
private theorem exists_825 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 825 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨9, 16, 382, 19129, by norm_num, by norm_num⟩
private theorem exists_826 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 826 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨3, 5, 80, 273, by norm_num, by norm_num⟩
private theorem exists_827 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 827 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨1, 0, 7, 22, by norm_num, by norm_num⟩
private theorem exists_828 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 828 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨1, 1, 7, 22, by norm_num, by norm_num⟩
private theorem exists_829 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 829 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨1, 0, 9, 10, by norm_num, by norm_num⟩
private theorem exists_830 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 830 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨1, 1, 9, 10, by norm_num, by norm_num⟩
private theorem exists_831 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 831 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨3, 7, 29, 681, by norm_num, by norm_num⟩
private theorem exists_832 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 832 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨1, 2, 8, 16, by norm_num, by norm_num⟩
private theorem exists_833 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 833 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨3, 8, 34, 553, by norm_num, by norm_num⟩
private theorem exists_834 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 834 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨2, 0, 23, 203, by norm_num, by norm_num⟩
private theorem exists_835 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 835 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨2, 2, 23, 203, by norm_num, by norm_num⟩
private theorem exists_836 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 836 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨1, 0, 8, 18, by norm_num, by norm_num⟩
private theorem exists_837 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 837 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨1, 1, 8, 18, by norm_num, by norm_num⟩
private theorem exists_838 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 838 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨23, 56, 4533, 8283, by norm_num, by norm_num⟩
private theorem exists_839 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 839 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨2, 4, 15, 215, by norm_num, by norm_num⟩
private theorem exists_840 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 840 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨9, 11, 47, 21084, by norm_num, by norm_num⟩
private theorem exists_841 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 841 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨1, 0, 0, 29, by norm_num, by norm_num⟩
private theorem exists_842 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 842 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨1, 0, 1, 29, by norm_num, by norm_num⟩
private theorem exists_843 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 843 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨1, 1, 1, 29, by norm_num, by norm_num⟩
private theorem exists_844 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 844 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨3, 1, 55, 670, by norm_num, by norm_num⟩
private theorem exists_845 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 845 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨3, 7, 11, 705, by norm_num, by norm_num⟩
private theorem exists_846 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 846 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨3, 1, 53, 684, by norm_num, by norm_num⟩
private theorem exists_847 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 847 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨17, 44, 1427, 101402, by norm_num, by norm_num⟩
private theorem exists_848 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 848 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨1, 0, 4, 28, by norm_num, by norm_num⟩
private theorem exists_849 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 849 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨1, 0, 2, 29, by norm_num, by norm_num⟩
private theorem exists_850 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 850 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨1, 0, 9, 11, by norm_num, by norm_num⟩
private theorem exists_851 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 851 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨1, 1, 9, 11, by norm_num, by norm_num⟩
private theorem exists_852 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 852 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨15, 0, 11, 98513, by norm_num, by norm_num⟩
private theorem exists_853 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 853 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨2, 5, 11, 194, by norm_num, by norm_num⟩
private theorem exists_854 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 854 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨1, 0, 5, 27, by norm_num, by norm_num⟩
private theorem exists_855 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 855 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨1, 1, 5, 27, by norm_num, by norm_num⟩
private theorem exists_856 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 856 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨1, 2, 2, 28, by norm_num, by norm_num⟩
private theorem exists_857 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 857 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨1, 2, 4, 27, by norm_num, by norm_num⟩
private theorem exists_858 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 858 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨1, 3, 2, 11, by norm_num, by norm_num⟩
private theorem exists_859 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 859 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨2, 1, 35, 110, by norm_num, by norm_num⟩
private theorem exists_860 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 860 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨6, 4, 79, 6295, by norm_num, by norm_num⟩
private theorem exists_861 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 861 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨6, 0, 143, 6103, by norm_num, by norm_num⟩
private theorem exists_862 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 862 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨6, 6, 143, 6103, by norm_num, by norm_num⟩
private theorem exists_863 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 863 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨1, 3, 5, 3, by norm_num, by norm_num⟩
private theorem exists_864 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 864 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨3, 8, 71, 99, by norm_num, by norm_num⟩
private theorem exists_865 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 865 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨1, 2, 5, 26, by norm_num, by norm_num⟩
private theorem exists_866 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 866 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨7, 17, 346, 6027, by norm_num, by norm_num⟩
private theorem exists_867 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 867 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨3, 4, 67, 572, by norm_num, by norm_num⟩
private theorem exists_868 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 868 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨1, 0, 3, 29, by norm_num, by norm_num⟩
private theorem exists_869 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 869 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨1, 1, 3, 29, by norm_num, by norm_num⟩
private theorem exists_870 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 870 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨1, 3, 5, 4, by norm_num, by norm_num⟩
private theorem exists_871 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 871 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨7, 0, 75, 10102, by norm_num, by norm_num⟩
private theorem exists_872 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 872 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨1, 0, 7, 23, by norm_num, by norm_num⟩
private theorem exists_873 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 873 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨1, 0, 8, 19, by norm_num, by norm_num⟩
private theorem exists_874 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 874 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨1, 1, 8, 19, by norm_num, by norm_num⟩
private theorem exists_875 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 875 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨1, 2, 3, 28, by norm_num, by norm_num⟩
private theorem exists_876 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 876 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨9, 26, 539, 189, by norm_num, by norm_num⟩
private theorem exists_877 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 877 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨1, 3, 3, 11, by norm_num, by norm_num⟩
private theorem exists_878 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 878 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨4, 12, 7, 781, by norm_num, by norm_num⟩
private theorem exists_879 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 879 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨1, 3, 5, 5, by norm_num, by norm_num⟩
private theorem exists_880 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 880 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨4, 12, 63, 607, by norm_num, by norm_num⟩
private theorem exists_881 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 881 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨1, 3, 2, 12, by norm_num, by norm_num⟩
private theorem exists_882 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 882 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨3, 7, 70, 427, by norm_num, by norm_num⟩
private theorem exists_883 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 883 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨2, 0, 7, 237, by norm_num, by norm_num⟩
private theorem exists_884 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 884 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨2, 2, 7, 237, by norm_num, by norm_num⟩
private theorem exists_885 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 885 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨3, 2, 85, 176, by norm_num, by norm_num⟩
private theorem exists_886 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 886 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨5, 9, 237, 16, by norm_num, by norm_num⟩
private theorem exists_887 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 887 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨2, 3, 7, 236, by norm_num, by norm_num⟩
private theorem exists_888 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 888 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨3, 2, 74, 492, by norm_num, by norm_num⟩
private theorem exists_889 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 889 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨13, 15, 1476, 32620, by norm_num, by norm_num⟩
private theorem exists_890 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 890 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨1, 3, 5, 6, by norm_num, by norm_num⟩
private theorem exists_891 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 891 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨1, 2, 7, 22, by norm_num, by norm_num⟩
private theorem exists_892 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 892 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨1, 0, 6, 26, by norm_num, by norm_num⟩
private theorem exists_893 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 893 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨1, 1, 6, 26, by norm_num, by norm_num⟩
private theorem exists_894 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 894 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨6, 17, 259, 446, by norm_num, by norm_num⟩
private theorem exists_895 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 895 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨3, 8, 71, 180, by norm_num, by norm_num⟩
private theorem exists_896 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 896 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨9, 25, 335, 13944, by norm_num, by norm_num⟩
private theorem exists_897 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 897 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨3, 9, 38, 260, by norm_num, by norm_num⟩
private theorem exists_898 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 898 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨1, 0, 9, 13, by norm_num, by norm_num⟩
private theorem exists_899 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 899 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨1, 1, 9, 13, by norm_num, by norm_num⟩
private theorem exists_900 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 900 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨1, 0, 0, 30, by norm_num, by norm_num⟩

private theorem block_751_775 (n : ℕ) (hlo : 751 ≤ n) (hhi : n ≤ 775) :
    ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * n = x ^ 6 + y ^ 3 + z ^ 2 := by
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
    ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * n = x ^ 6 + y ^ 3 + z ^ 2 := by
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
    ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * n = x ^ 6 + y ^ 3 + z ^ 2 := by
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
    ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * n = x ^ 6 + y ^ 3 + z ^ 2 := by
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
private theorem block_851_875 (n : ℕ) (hlo : 851 ≤ n) (hhi : n ≤ 875) :
    ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * n = x ^ 6 + y ^ 3 + z ^ 2 := by
  interval_cases n
  · exact exists_851
  · exact exists_852
  · exact exists_853
  · exact exists_854
  · exact exists_855
  · exact exists_856
  · exact exists_857
  · exact exists_858
  · exact exists_859
  · exact exists_860
  · exact exists_861
  · exact exists_862
  · exact exists_863
  · exact exists_864
  · exact exists_865
  · exact exists_866
  · exact exists_867
  · exact exists_868
  · exact exists_869
  · exact exists_870
  · exact exists_871
  · exact exists_872
  · exact exists_873
  · exact exists_874
  · exact exists_875
private theorem block_876_900 (n : ℕ) (hlo : 876 ≤ n) (hhi : n ≤ 900) :
    ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * n = x ^ 6 + y ^ 3 + z ^ 2 := by
  interval_cases n
  · exact exists_876
  · exact exists_877
  · exact exists_878
  · exact exists_879
  · exact exists_880
  · exact exists_881
  · exact exists_882
  · exact exists_883
  · exact exists_884
  · exact exists_885
  · exact exists_886
  · exact exists_887
  · exact exists_888
  · exact exists_889
  · exact exists_890
  · exact exists_891
  · exact exists_892
  · exact exists_893
  · exact exists_894
  · exact exists_895
  · exact exists_896
  · exact exists_897
  · exact exists_898
  · exact exists_899
  · exact exists_900

private theorem of_range (n : ℕ) (hlo : 751 ≤ n) (hN : n ≤ 900) :
    ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * n = x ^ 6 + y ^ 3 + z ^ 2 := by
  rcases Nat.lt_or_ge n 776 with h776 | h776
  · exact block_751_775 n hlo (Nat.lt_succ_iff.mp h776)
  rcases Nat.lt_or_ge n 801 with h801 | h801
  · exact block_776_800 n h776 (Nat.lt_succ_iff.mp h801)
  rcases Nat.lt_or_ge n 826 with h826 | h826
  · exact block_801_825 n h801 (Nat.lt_succ_iff.mp h826)
  rcases Nat.lt_or_ge n 851 with h851 | h851
  · exact block_826_850 n h826 (Nat.lt_succ_iff.mp h851)
  rcases Nat.lt_or_ge n 876 with h876 | h876
  · exact block_851_875 n h851 (Nat.lt_succ_iff.mp h876)
  exact block_876_900 n h876 hN

def H1 : Prop := ∀ n : ℕ, 750 < n → n ≤ 900 → ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * n = x ^ 6 + y ^ 3 + z ^ 2

def H2 : Prop := ∀ n : ℕ, 900 < n → ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * n = x ^ 6 + y ^ 3 + z ^ 2

theorem H1_holds : H1 := by
  intro n hlo hhi
  have hl : 751 ≤ n := by omega
  exact of_range n hl hhi

theorem main : H1 → H2 → OMA.R_oeis_a351221_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 n hlo
  by_cases hle : n ≤ 900
  · exact h1 n hlo hle
  · exact h2 n (by omega)

end OMA.R_oeis_a351221_R1_H2_R1_H2_R1_H2_R1_H2_R1

import OMAReductions.R_oeis_a282172_R1_H2_R1_H2_R1_H2_R1_H2_R1
import Mathlib

/-! Threshold split for H2 of oeis-a282172.R1.H2.R1.H2.R1.H2.R1.H2.R1 at n = 900 (cases in [751, 900]). -/

namespace OMA.R_oeis_a282172_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

open OMA.S_oeis_a282172

private theorem exists_751 (ho : Odd 751) : ∃ a b c d e : ℕ, 751 = tet a + tet b + tet c + tet d + tet e :=
  ⟨0, 0, 3, 11, 13, by norm_num [tet]⟩
private theorem exists_752 (ho : Odd 752) : ∃ a b c d e : ℕ, 752 = tet a + tet b + tet c + tet d + tet e :=
  absurd ho (by decide)
private theorem exists_753 (ho : Odd 753) : ∃ a b c d e : ℕ, 753 = tet a + tet b + tet c + tet d + tet e :=
  ⟨0, 2, 9, 10, 12, by norm_num [tet]⟩
private theorem exists_754 (ho : Odd 754) : ∃ a b c d e : ℕ, 754 = tet a + tet b + tet c + tet d + tet e :=
  absurd ho (by decide)
private theorem exists_755 (ho : Odd 755) : ∃ a b c d e : ℕ, 755 = tet a + tet b + tet c + tet d + tet e :=
  ⟨0, 2, 3, 11, 13, by norm_num [tet]⟩
private theorem exists_756 (ho : Odd 756) : ∃ a b c d e : ℕ, 756 = tet a + tet b + tet c + tet d + tet e :=
  absurd ho (by decide)
private theorem exists_757 (ho : Odd 757) : ∃ a b c d e : ℕ, 757 = tet a + tet b + tet c + tet d + tet e :=
  ⟨0, 1, 4, 6, 15, by norm_num [tet]⟩
private theorem exists_758 (ho : Odd 758) : ∃ a b c d e : ℕ, 758 = tet a + tet b + tet c + tet d + tet e :=
  absurd ho (by decide)
private theorem exists_759 (ho : Odd 759) : ∃ a b c d e : ℕ, 759 = tet a + tet b + tet c + tet d + tet e :=
  ⟨0, 0, 7, 10, 13, by norm_num [tet]⟩
private theorem exists_760 (ho : Odd 760) : ∃ a b c d e : ℕ, 760 = tet a + tet b + tet c + tet d + tet e :=
  absurd ho (by decide)
private theorem exists_761 (ho : Odd 761) : ∃ a b c d e : ℕ, 761 = tet a + tet b + tet c + tet d + tet e :=
  ⟨0, 0, 4, 11, 13, by norm_num [tet]⟩
private theorem exists_762 (ho : Odd 762) : ∃ a b c d e : ℕ, 762 = tet a + tet b + tet c + tet d + tet e :=
  absurd ho (by decide)
private theorem exists_763 (ho : Odd 763) : ∃ a b c d e : ℕ, 763 = tet a + tet b + tet c + tet d + tet e :=
  ⟨0, 0, 5, 12, 12, by norm_num [tet]⟩
private theorem exists_764 (ho : Odd 764) : ∃ a b c d e : ℕ, 764 = tet a + tet b + tet c + tet d + tet e :=
  absurd ho (by decide)
private theorem exists_765 (ho : Odd 765) : ∃ a b c d e : ℕ, 765 = tet a + tet b + tet c + tet d + tet e :=
  ⟨0, 0, 1, 7, 15, by norm_num [tet]⟩
private theorem exists_766 (ho : Odd 766) : ∃ a b c d e : ℕ, 766 = tet a + tet b + tet c + tet d + tet e :=
  absurd ho (by decide)
private theorem exists_767 (ho : Odd 767) : ∃ a b c d e : ℕ, 767 = tet a + tet b + tet c + tet d + tet e :=
  ⟨0, 2, 5, 12, 12, by norm_num [tet]⟩
private theorem exists_768 (ho : Odd 768) : ∃ a b c d e : ℕ, 768 = tet a + tet b + tet c + tet d + tet e :=
  absurd ho (by decide)
private theorem exists_769 (ho : Odd 769) : ∃ a b c d e : ℕ, 769 = tet a + tet b + tet c + tet d + tet e :=
  ⟨0, 1, 2, 7, 15, by norm_num [tet]⟩
private theorem exists_770 (ho : Odd 770) : ∃ a b c d e : ℕ, 770 = tet a + tet b + tet c + tet d + tet e :=
  absurd ho (by decide)
private theorem exists_771 (ho : Odd 771) : ∃ a b c d e : ℕ, 771 = tet a + tet b + tet c + tet d + tet e :=
  ⟨0, 0, 5, 6, 15, by norm_num [tet]⟩
private theorem exists_772 (ho : Odd 772) : ∃ a b c d e : ℕ, 772 = tet a + tet b + tet c + tet d + tet e :=
  absurd ho (by decide)
private theorem exists_773 (ho : Odd 773) : ∃ a b c d e : ℕ, 773 = tet a + tet b + tet c + tet d + tet e :=
  ⟨0, 3, 5, 12, 12, by norm_num [tet]⟩
private theorem exists_774 (ho : Odd 774) : ∃ a b c d e : ℕ, 774 = tet a + tet b + tet c + tet d + tet e :=
  absurd ho (by decide)
private theorem exists_775 (ho : Odd 775) : ∃ a b c d e : ℕ, 775 = tet a + tet b + tet c + tet d + tet e :=
  ⟨0, 1, 3, 7, 15, by norm_num [tet]⟩
private theorem exists_776 (ho : Odd 776) : ∃ a b c d e : ℕ, 776 = tet a + tet b + tet c + tet d + tet e :=
  absurd ho (by decide)
private theorem exists_777 (ho : Odd 777) : ∃ a b c d e : ℕ, 777 = tet a + tet b + tet c + tet d + tet e :=
  ⟨0, 1, 5, 11, 13, by norm_num [tet]⟩
private theorem exists_778 (ho : Odd 778) : ∃ a b c d e : ℕ, 778 = tet a + tet b + tet c + tet d + tet e :=
  absurd ho (by decide)
private theorem exists_779 (ho : Odd 779) : ∃ a b c d e : ℕ, 779 = tet a + tet b + tet c + tet d + tet e :=
  ⟨0, 4, 7, 10, 13, by norm_num [tet]⟩
private theorem exists_780 (ho : Odd 780) : ∃ a b c d e : ℕ, 780 = tet a + tet b + tet c + tet d + tet e :=
  absurd ho (by decide)
private theorem exists_781 (ho : Odd 781) : ∃ a b c d e : ℕ, 781 = tet a + tet b + tet c + tet d + tet e :=
  ⟨0, 0, 1, 10, 14, by norm_num [tet]⟩
private theorem exists_782 (ho : Odd 782) : ∃ a b c d e : ℕ, 782 = tet a + tet b + tet c + tet d + tet e :=
  absurd ho (by decide)
private theorem exists_783 (ho : Odd 783) : ∃ a b c d e : ℕ, 783 = tet a + tet b + tet c + tet d + tet e :=
  ⟨0, 4, 5, 12, 12, by norm_num [tet]⟩
private theorem exists_784 (ho : Odd 784) : ∃ a b c d e : ℕ, 784 = tet a + tet b + tet c + tet d + tet e :=
  absurd ho (by decide)
private theorem exists_785 (ho : Odd 785) : ∃ a b c d e : ℕ, 785 = tet a + tet b + tet c + tet d + tet e :=
  ⟨0, 0, 9, 9, 13, by norm_num [tet]⟩
private theorem exists_786 (ho : Odd 786) : ∃ a b c d e : ℕ, 786 = tet a + tet b + tet c + tet d + tet e :=
  absurd ho (by decide)
private theorem exists_787 (ho : Odd 787) : ∃ a b c d e : ℕ, 787 = tet a + tet b + tet c + tet d + tet e :=
  ⟨0, 6, 6, 10, 13, by norm_num [tet]⟩
private theorem exists_788 (ho : Odd 788) : ∃ a b c d e : ℕ, 788 = tet a + tet b + tet c + tet d + tet e :=
  absurd ho (by decide)
private theorem exists_789 (ho : Odd 789) : ∃ a b c d e : ℕ, 789 = tet a + tet b + tet c + tet d + tet e :=
  ⟨0, 2, 9, 9, 13, by norm_num [tet]⟩
private theorem exists_790 (ho : Odd 790) : ∃ a b c d e : ℕ, 790 = tet a + tet b + tet c + tet d + tet e :=
  absurd ho (by decide)
private theorem exists_791 (ho : Odd 791) : ∃ a b c d e : ℕ, 791 = tet a + tet b + tet c + tet d + tet e :=
  ⟨0, 1, 3, 10, 14, by norm_num [tet]⟩
private theorem exists_792 (ho : Odd 792) : ∃ a b c d e : ℕ, 792 = tet a + tet b + tet c + tet d + tet e :=
  absurd ho (by decide)
private theorem exists_793 (ho : Odd 793) : ∃ a b c d e : ℕ, 793 = tet a + tet b + tet c + tet d + tet e :=
  ⟨0, 1, 6, 6, 15, by norm_num [tet]⟩
private theorem exists_794 (ho : Odd 794) : ∃ a b c d e : ℕ, 794 = tet a + tet b + tet c + tet d + tet e :=
  absurd ho (by decide)
private theorem exists_795 (ho : Odd 795) : ∃ a b c d e : ℕ, 795 = tet a + tet b + tet c + tet d + tet e :=
  ⟨0, 0, 8, 10, 13, by norm_num [tet]⟩
private theorem exists_796 (ho : Odd 796) : ∃ a b c d e : ℕ, 796 = tet a + tet b + tet c + tet d + tet e :=
  absurd ho (by decide)
private theorem exists_797 (ho : Odd 797) : ∃ a b c d e : ℕ, 797 = tet a + tet b + tet c + tet d + tet e :=
  ⟨0, 0, 6, 11, 13, by norm_num [tet]⟩
private theorem exists_798 (ho : Odd 798) : ∃ a b c d e : ℕ, 798 = tet a + tet b + tet c + tet d + tet e :=
  absurd ho (by decide)
private theorem exists_799 (ho : Odd 799) : ∃ a b c d e : ℕ, 799 = tet a + tet b + tet c + tet d + tet e :=
  ⟨0, 0, 5, 7, 15, by norm_num [tet]⟩
private theorem exists_800 (ho : Odd 800) : ∃ a b c d e : ℕ, 800 = tet a + tet b + tet c + tet d + tet e :=
  absurd ho (by decide)
private theorem exists_801 (ho : Odd 801) : ∃ a b c d e : ℕ, 801 = tet a + tet b + tet c + tet d + tet e :=
  ⟨0, 0, 1, 8, 15, by norm_num [tet]⟩
private theorem exists_802 (ho : Odd 802) : ∃ a b c d e : ℕ, 802 = tet a + tet b + tet c + tet d + tet e :=
  absurd ho (by decide)
private theorem exists_803 (ho : Odd 803) : ∃ a b c d e : ℕ, 803 = tet a + tet b + tet c + tet d + tet e :=
  ⟨0, 2, 5, 7, 15, by norm_num [tet]⟩
private theorem exists_804 (ho : Odd 804) : ∃ a b c d e : ℕ, 804 = tet a + tet b + tet c + tet d + tet e :=
  absurd ho (by decide)
private theorem exists_805 (ho : Odd 805) : ∃ a b c d e : ℕ, 805 = tet a + tet b + tet c + tet d + tet e :=
  ⟨0, 1, 2, 8, 15, by norm_num [tet]⟩
private theorem exists_806 (ho : Odd 806) : ∃ a b c d e : ℕ, 806 = tet a + tet b + tet c + tet d + tet e :=
  absurd ho (by decide)
private theorem exists_807 (ho : Odd 807) : ∃ a b c d e : ℕ, 807 = tet a + tet b + tet c + tet d + tet e :=
  ⟨0, 3, 6, 11, 13, by norm_num [tet]⟩
private theorem exists_808 (ho : Odd 808) : ∃ a b c d e : ℕ, 808 = tet a + tet b + tet c + tet d + tet e :=
  absurd ho (by decide)
private theorem exists_809 (ho : Odd 809) : ∃ a b c d e : ℕ, 809 = tet a + tet b + tet c + tet d + tet e :=
  ⟨0, 0, 7, 9, 14, by norm_num [tet]⟩
private theorem exists_810 (ho : Odd 810) : ∃ a b c d e : ℕ, 810 = tet a + tet b + tet c + tet d + tet e :=
  absurd ho (by decide)
private theorem exists_811 (ho : Odd 811) : ∃ a b c d e : ℕ, 811 = tet a + tet b + tet c + tet d + tet e :=
  ⟨0, 1, 3, 8, 15, by norm_num [tet]⟩
private theorem exists_812 (ho : Odd 812) : ∃ a b c d e : ℕ, 812 = tet a + tet b + tet c + tet d + tet e :=
  absurd ho (by decide)
private theorem exists_813 (ho : Odd 813) : ∃ a b c d e : ℕ, 813 = tet a + tet b + tet c + tet d + tet e :=
  ⟨0, 1, 7, 12, 12, by norm_num [tet]⟩
private theorem exists_814 (ho : Odd 814) : ∃ a b c d e : ℕ, 814 = tet a + tet b + tet c + tet d + tet e :=
  absurd ho (by decide)
private theorem exists_815 (ho : Odd 815) : ∃ a b c d e : ℕ, 815 = tet a + tet b + tet c + tet d + tet e :=
  ⟨0, 0, 5, 10, 14, by norm_num [tet]⟩
private theorem exists_816 (ho : Odd 816) : ∃ a b c d e : ℕ, 816 = tet a + tet b + tet c + tet d + tet e :=
  absurd ho (by decide)
private theorem exists_817 (ho : Odd 817) : ∃ a b c d e : ℕ, 817 = tet a + tet b + tet c + tet d + tet e :=
  ⟨0, 0, 0, 1, 16, by norm_num [tet]⟩
private theorem exists_818 (ho : Odd 818) : ∃ a b c d e : ℕ, 818 = tet a + tet b + tet c + tet d + tet e :=
  absurd ho (by decide)
private theorem exists_819 (ho : Odd 819) : ∃ a b c d e : ℕ, 819 = tet a + tet b + tet c + tet d + tet e :=
  ⟨0, 0, 0, 12, 13, by norm_num [tet]⟩
private theorem exists_820 (ho : Odd 820) : ∃ a b c d e : ℕ, 820 = tet a + tet b + tet c + tet d + tet e :=
  absurd ho (by decide)
private theorem exists_821 (ho : Odd 821) : ∃ a b c d e : ℕ, 821 = tet a + tet b + tet c + tet d + tet e :=
  ⟨0, 0, 1, 2, 16, by norm_num [tet]⟩
private theorem exists_822 (ho : Odd 822) : ∃ a b c d e : ℕ, 822 = tet a + tet b + tet c + tet d + tet e :=
  absurd ho (by decide)
private theorem exists_823 (ho : Odd 823) : ∃ a b c d e : ℕ, 823 = tet a + tet b + tet c + tet d + tet e :=
  ⟨0, 0, 2, 12, 13, by norm_num [tet]⟩
private theorem exists_824 (ho : Odd 824) : ∃ a b c d e : ℕ, 824 = tet a + tet b + tet c + tet d + tet e :=
  absurd ho (by decide)
private theorem exists_825 (ho : Odd 825) : ∃ a b c d e : ℕ, 825 = tet a + tet b + tet c + tet d + tet e :=
  ⟨0, 0, 7, 11, 13, by norm_num [tet]⟩
private theorem exists_826 (ho : Odd 826) : ∃ a b c d e : ℕ, 826 = tet a + tet b + tet c + tet d + tet e :=
  absurd ho (by decide)
private theorem exists_827 (ho : Odd 827) : ∃ a b c d e : ℕ, 827 = tet a + tet b + tet c + tet d + tet e :=
  ⟨0, 0, 1, 3, 16, by norm_num [tet]⟩
private theorem exists_828 (ho : Odd 828) : ∃ a b c d e : ℕ, 828 = tet a + tet b + tet c + tet d + tet e :=
  absurd ho (by decide)
private theorem exists_829 (ho : Odd 829) : ∃ a b c d e : ℕ, 829 = tet a + tet b + tet c + tet d + tet e :=
  ⟨0, 0, 3, 12, 13, by norm_num [tet]⟩
private theorem exists_830 (ho : Odd 830) : ∃ a b c d e : ℕ, 830 = tet a + tet b + tet c + tet d + tet e :=
  absurd ho (by decide)
private theorem exists_831 (ho : Odd 831) : ∃ a b c d e : ℕ, 831 = tet a + tet b + tet c + tet d + tet e :=
  ⟨0, 1, 2, 3, 16, by norm_num [tet]⟩
private theorem exists_832 (ho : Odd 832) : ∃ a b c d e : ℕ, 832 = tet a + tet b + tet c + tet d + tet e :=
  absurd ho (by decide)
private theorem exists_833 (ho : Odd 833) : ∃ a b c d e : ℕ, 833 = tet a + tet b + tet c + tet d + tet e :=
  ⟨0, 2, 3, 12, 13, by norm_num [tet]⟩
private theorem exists_834 (ho : Odd 834) : ∃ a b c d e : ℕ, 834 = tet a + tet b + tet c + tet d + tet e :=
  absurd ho (by decide)
private theorem exists_835 (ho : Odd 835) : ∃ a b c d e : ℕ, 835 = tet a + tet b + tet c + tet d + tet e :=
  ⟨0, 0, 5, 8, 15, by norm_num [tet]⟩
private theorem exists_836 (ho : Odd 836) : ∃ a b c d e : ℕ, 836 = tet a + tet b + tet c + tet d + tet e :=
  absurd ho (by decide)
private theorem exists_837 (ho : Odd 837) : ∃ a b c d e : ℕ, 837 = tet a + tet b + tet c + tet d + tet e :=
  ⟨0, 0, 1, 4, 16, by norm_num [tet]⟩
private theorem exists_838 (ho : Odd 838) : ∃ a b c d e : ℕ, 838 = tet a + tet b + tet c + tet d + tet e :=
  absurd ho (by decide)
private theorem exists_839 (ho : Odd 839) : ∃ a b c d e : ℕ, 839 = tet a + tet b + tet c + tet d + tet e :=
  ⟨0, 0, 4, 12, 13, by norm_num [tet]⟩
private theorem exists_840 (ho : Odd 840) : ∃ a b c d e : ℕ, 840 = tet a + tet b + tet c + tet d + tet e :=
  absurd ho (by decide)
private theorem exists_841 (ho : Odd 841) : ∃ a b c d e : ℕ, 841 = tet a + tet b + tet c + tet d + tet e :=
  ⟨0, 1, 2, 4, 16, by norm_num [tet]⟩
private theorem exists_842 (ho : Odd 842) : ∃ a b c d e : ℕ, 842 = tet a + tet b + tet c + tet d + tet e :=
  absurd ho (by decide)
private theorem exists_843 (ho : Odd 843) : ∃ a b c d e : ℕ, 843 = tet a + tet b + tet c + tet d + tet e :=
  ⟨0, 2, 4, 12, 13, by norm_num [tet]⟩
private theorem exists_844 (ho : Odd 844) : ∃ a b c d e : ℕ, 844 = tet a + tet b + tet c + tet d + tet e :=
  absurd ho (by decide)
private theorem exists_845 (ho : Odd 845) : ∃ a b c d e : ℕ, 845 = tet a + tet b + tet c + tet d + tet e :=
  ⟨0, 0, 0, 9, 15, by norm_num [tet]⟩
private theorem exists_846 (ho : Odd 846) : ∃ a b c d e : ℕ, 846 = tet a + tet b + tet c + tet d + tet e :=
  absurd ho (by decide)
private theorem exists_847 (ho : Odd 847) : ∃ a b c d e : ℕ, 847 = tet a + tet b + tet c + tet d + tet e :=
  ⟨0, 0, 1, 11, 14, by norm_num [tet]⟩
private theorem exists_848 (ho : Odd 848) : ∃ a b c d e : ℕ, 848 = tet a + tet b + tet c + tet d + tet e :=
  absurd ho (by decide)
private theorem exists_849 (ho : Odd 849) : ∃ a b c d e : ℕ, 849 = tet a + tet b + tet c + tet d + tet e :=
  ⟨0, 0, 2, 9, 15, by norm_num [tet]⟩
private theorem exists_850 (ho : Odd 850) : ∃ a b c d e : ℕ, 850 = tet a + tet b + tet c + tet d + tet e :=
  absurd ho (by decide)
private theorem exists_851 (ho : Odd 851) : ∃ a b c d e : ℕ, 851 = tet a + tet b + tet c + tet d + tet e :=
  ⟨0, 0, 0, 5, 16, by norm_num [tet]⟩
private theorem exists_852 (ho : Odd 852) : ∃ a b c d e : ℕ, 852 = tet a + tet b + tet c + tet d + tet e :=
  absurd ho (by decide)
private theorem exists_853 (ho : Odd 853) : ∃ a b c d e : ℕ, 853 = tet a + tet b + tet c + tet d + tet e :=
  ⟨0, 1, 1, 5, 16, by norm_num [tet]⟩
private theorem exists_854 (ho : Odd 854) : ∃ a b c d e : ℕ, 854 = tet a + tet b + tet c + tet d + tet e :=
  absurd ho (by decide)
private theorem exists_855 (ho : Odd 855) : ∃ a b c d e : ℕ, 855 = tet a + tet b + tet c + tet d + tet e :=
  ⟨0, 0, 2, 5, 16, by norm_num [tet]⟩
private theorem exists_856 (ho : Odd 856) : ∃ a b c d e : ℕ, 856 = tet a + tet b + tet c + tet d + tet e :=
  absurd ho (by decide)
private theorem exists_857 (ho : Odd 857) : ∃ a b c d e : ℕ, 857 = tet a + tet b + tet c + tet d + tet e :=
  ⟨0, 1, 3, 11, 14, by norm_num [tet]⟩
private theorem exists_858 (ho : Odd 858) : ∃ a b c d e : ℕ, 858 = tet a + tet b + tet c + tet d + tet e :=
  absurd ho (by decide)
private theorem exists_859 (ho : Odd 859) : ∃ a b c d e : ℕ, 859 = tet a + tet b + tet c + tet d + tet e :=
  ⟨0, 1, 11, 11, 11, by norm_num [tet]⟩
private theorem exists_860 (ho : Odd 860) : ∃ a b c d e : ℕ, 860 = tet a + tet b + tet c + tet d + tet e :=
  absurd ho (by decide)
private theorem exists_861 (ho : Odd 861) : ∃ a b c d e : ℕ, 861 = tet a + tet b + tet c + tet d + tet e :=
  ⟨0, 0, 3, 5, 16, by norm_num [tet]⟩
private theorem exists_862 (ho : Odd 862) : ∃ a b c d e : ℕ, 862 = tet a + tet b + tet c + tet d + tet e :=
  absurd ho (by decide)
private theorem exists_863 (ho : Odd 863) : ∃ a b c d e : ℕ, 863 = tet a + tet b + tet c + tet d + tet e :=
  ⟨1, 1, 3, 5, 16, by norm_num [tet]⟩
private theorem exists_864 (ho : Odd 864) : ∃ a b c d e : ℕ, 864 = tet a + tet b + tet c + tet d + tet e :=
  absurd ho (by decide)
private theorem exists_865 (ho : Odd 865) : ∃ a b c d e : ℕ, 865 = tet a + tet b + tet c + tet d + tet e :=
  ⟨0, 0, 4, 9, 15, by norm_num [tet]⟩
private theorem exists_866 (ho : Odd 866) : ∃ a b c d e : ℕ, 866 = tet a + tet b + tet c + tet d + tet e :=
  absurd ho (by decide)
private theorem exists_867 (ho : Odd 867) : ∃ a b c d e : ℕ, 867 = tet a + tet b + tet c + tet d + tet e :=
  ⟨0, 1, 4, 11, 14, by norm_num [tet]⟩
private theorem exists_868 (ho : Odd 868) : ∃ a b c d e : ℕ, 868 = tet a + tet b + tet c + tet d + tet e :=
  absurd ho (by decide)
private theorem exists_869 (ho : Odd 869) : ∃ a b c d e : ℕ, 869 = tet a + tet b + tet c + tet d + tet e :=
  ⟨0, 2, 4, 9, 15, by norm_num [tet]⟩
private theorem exists_870 (ho : Odd 870) : ∃ a b c d e : ℕ, 870 = tet a + tet b + tet c + tet d + tet e :=
  absurd ho (by decide)
private theorem exists_871 (ho : Odd 871) : ∃ a b c d e : ℕ, 871 = tet a + tet b + tet c + tet d + tet e :=
  ⟨0, 0, 4, 5, 16, by norm_num [tet]⟩
private theorem exists_872 (ho : Odd 872) : ∃ a b c d e : ℕ, 872 = tet a + tet b + tet c + tet d + tet e :=
  absurd ho (by decide)
private theorem exists_873 (ho : Odd 873) : ∃ a b c d e : ℕ, 873 = tet a + tet b + tet c + tet d + tet e :=
  ⟨0, 0, 1, 6, 16, by norm_num [tet]⟩
private theorem exists_874 (ho : Odd 874) : ∃ a b c d e : ℕ, 874 = tet a + tet b + tet c + tet d + tet e :=
  absurd ho (by decide)
private theorem exists_875 (ho : Odd 875) : ∃ a b c d e : ℕ, 875 = tet a + tet b + tet c + tet d + tet e :=
  ⟨0, 0, 6, 12, 13, by norm_num [tet]⟩
private theorem exists_876 (ho : Odd 876) : ∃ a b c d e : ℕ, 876 = tet a + tet b + tet c + tet d + tet e :=
  absurd ho (by decide)
private theorem exists_877 (ho : Odd 877) : ∃ a b c d e : ℕ, 877 = tet a + tet b + tet c + tet d + tet e :=
  ⟨0, 1, 2, 6, 16, by norm_num [tet]⟩
private theorem exists_878 (ho : Odd 878) : ∃ a b c d e : ℕ, 878 = tet a + tet b + tet c + tet d + tet e :=
  absurd ho (by decide)
private theorem exists_879 (ho : Odd 879) : ∃ a b c d e : ℕ, 879 = tet a + tet b + tet c + tet d + tet e :=
  ⟨0, 2, 6, 12, 13, by norm_num [tet]⟩
private theorem exists_880 (ho : Odd 880) : ∃ a b c d e : ℕ, 880 = tet a + tet b + tet c + tet d + tet e :=
  absurd ho (by decide)
private theorem exists_881 (ho : Odd 881) : ∃ a b c d e : ℕ, 881 = tet a + tet b + tet c + tet d + tet e :=
  ⟨0, 0, 5, 11, 14, by norm_num [tet]⟩
private theorem exists_882 (ho : Odd 882) : ∃ a b c d e : ℕ, 882 = tet a + tet b + tet c + tet d + tet e :=
  absurd ho (by decide)
private theorem exists_883 (ho : Odd 883) : ∃ a b c d e : ℕ, 883 = tet a + tet b + tet c + tet d + tet e :=
  ⟨0, 1, 3, 6, 16, by norm_num [tet]⟩
private theorem exists_884 (ho : Odd 884) : ∃ a b c d e : ℕ, 884 = tet a + tet b + tet c + tet d + tet e :=
  absurd ho (by decide)
private theorem exists_885 (ho : Odd 885) : ∃ a b c d e : ℕ, 885 = tet a + tet b + tet c + tet d + tet e :=
  ⟨0, 1, 7, 8, 15, by norm_num [tet]⟩
private theorem exists_886 (ho : Odd 886) : ∃ a b c d e : ℕ, 886 = tet a + tet b + tet c + tet d + tet e :=
  absurd ho (by decide)
private theorem exists_887 (ho : Odd 887) : ∃ a b c d e : ℕ, 887 = tet a + tet b + tet c + tet d + tet e :=
  ⟨0, 1, 5, 5, 16, by norm_num [tet]⟩
private theorem exists_888 (ho : Odd 888) : ∃ a b c d e : ℕ, 888 = tet a + tet b + tet c + tet d + tet e :=
  absurd ho (by decide)
private theorem exists_889 (ho : Odd 889) : ∃ a b c d e : ℕ, 889 = tet a + tet b + tet c + tet d + tet e :=
  ⟨0, 5, 5, 12, 13, by norm_num [tet]⟩
private theorem exists_890 (ho : Odd 890) : ∃ a b c d e : ℕ, 890 = tet a + tet b + tet c + tet d + tet e :=
  absurd ho (by decide)
private theorem exists_891 (ho : Odd 891) : ∃ a b c d e : ℕ, 891 = tet a + tet b + tet c + tet d + tet e :=
  ⟨0, 1, 9, 9, 14, by norm_num [tet]⟩
private theorem exists_892 (ho : Odd 892) : ∃ a b c d e : ℕ, 892 = tet a + tet b + tet c + tet d + tet e :=
  absurd ho (by decide)
private theorem exists_893 (ho : Odd 893) : ∃ a b c d e : ℕ, 893 = tet a + tet b + tet c + tet d + tet e :=
  ⟨0, 0, 9, 12, 12, by norm_num [tet]⟩
private theorem exists_894 (ho : Odd 894) : ∃ a b c d e : ℕ, 894 = tet a + tet b + tet c + tet d + tet e :=
  absurd ho (by decide)
private theorem exists_895 (ho : Odd 895) : ∃ a b c d e : ℕ, 895 = tet a + tet b + tet c + tet d + tet e :=
  ⟨0, 0, 10, 10, 13, by norm_num [tet]⟩
private theorem exists_896 (ho : Odd 896) : ∃ a b c d e : ℕ, 896 = tet a + tet b + tet c + tet d + tet e :=
  absurd ho (by decide)
private theorem exists_897 (ho : Odd 897) : ∃ a b c d e : ℕ, 897 = tet a + tet b + tet c + tet d + tet e :=
  ⟨0, 2, 9, 12, 12, by norm_num [tet]⟩
private theorem exists_898 (ho : Odd 898) : ∃ a b c d e : ℕ, 898 = tet a + tet b + tet c + tet d + tet e :=
  absurd ho (by decide)
private theorem exists_899 (ho : Odd 899) : ∃ a b c d e : ℕ, 899 = tet a + tet b + tet c + tet d + tet e :=
  ⟨0, 2, 10, 10, 13, by norm_num [tet]⟩
private theorem exists_900 (ho : Odd 900) : ∃ a b c d e : ℕ, 900 = tet a + tet b + tet c + tet d + tet e :=
  absurd ho (by decide)

private theorem block_751_775 (n : ℕ) (hlo : 751 ≤ n) (hhi : n ≤ 775) (h0 : Odd n) :
    ∃ a b c d e : ℕ, n = tet a + tet b + tet c + tet d + tet e := by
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
private theorem block_776_800 (n : ℕ) (hlo : 776 ≤ n) (hhi : n ≤ 800) (h0 : Odd n) :
    ∃ a b c d e : ℕ, n = tet a + tet b + tet c + tet d + tet e := by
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
private theorem block_801_825 (n : ℕ) (hlo : 801 ≤ n) (hhi : n ≤ 825) (h0 : Odd n) :
    ∃ a b c d e : ℕ, n = tet a + tet b + tet c + tet d + tet e := by
  interval_cases n
  · exact exists_801 h0
  · exact exists_802 h0
  · exact exists_803 h0
  · exact exists_804 h0
  · exact exists_805 h0
  · exact exists_806 h0
  · exact exists_807 h0
  · exact exists_808 h0
  · exact exists_809 h0
  · exact exists_810 h0
  · exact exists_811 h0
  · exact exists_812 h0
  · exact exists_813 h0
  · exact exists_814 h0
  · exact exists_815 h0
  · exact exists_816 h0
  · exact exists_817 h0
  · exact exists_818 h0
  · exact exists_819 h0
  · exact exists_820 h0
  · exact exists_821 h0
  · exact exists_822 h0
  · exact exists_823 h0
  · exact exists_824 h0
  · exact exists_825 h0
private theorem block_826_850 (n : ℕ) (hlo : 826 ≤ n) (hhi : n ≤ 850) (h0 : Odd n) :
    ∃ a b c d e : ℕ, n = tet a + tet b + tet c + tet d + tet e := by
  interval_cases n
  · exact exists_826 h0
  · exact exists_827 h0
  · exact exists_828 h0
  · exact exists_829 h0
  · exact exists_830 h0
  · exact exists_831 h0
  · exact exists_832 h0
  · exact exists_833 h0
  · exact exists_834 h0
  · exact exists_835 h0
  · exact exists_836 h0
  · exact exists_837 h0
  · exact exists_838 h0
  · exact exists_839 h0
  · exact exists_840 h0
  · exact exists_841 h0
  · exact exists_842 h0
  · exact exists_843 h0
  · exact exists_844 h0
  · exact exists_845 h0
  · exact exists_846 h0
  · exact exists_847 h0
  · exact exists_848 h0
  · exact exists_849 h0
  · exact exists_850 h0
private theorem block_851_875 (n : ℕ) (hlo : 851 ≤ n) (hhi : n ≤ 875) (h0 : Odd n) :
    ∃ a b c d e : ℕ, n = tet a + tet b + tet c + tet d + tet e := by
  interval_cases n
  · exact exists_851 h0
  · exact exists_852 h0
  · exact exists_853 h0
  · exact exists_854 h0
  · exact exists_855 h0
  · exact exists_856 h0
  · exact exists_857 h0
  · exact exists_858 h0
  · exact exists_859 h0
  · exact exists_860 h0
  · exact exists_861 h0
  · exact exists_862 h0
  · exact exists_863 h0
  · exact exists_864 h0
  · exact exists_865 h0
  · exact exists_866 h0
  · exact exists_867 h0
  · exact exists_868 h0
  · exact exists_869 h0
  · exact exists_870 h0
  · exact exists_871 h0
  · exact exists_872 h0
  · exact exists_873 h0
  · exact exists_874 h0
  · exact exists_875 h0
private theorem block_876_900 (n : ℕ) (hlo : 876 ≤ n) (hhi : n ≤ 900) (h0 : Odd n) :
    ∃ a b c d e : ℕ, n = tet a + tet b + tet c + tet d + tet e := by
  interval_cases n
  · exact exists_876 h0
  · exact exists_877 h0
  · exact exists_878 h0
  · exact exists_879 h0
  · exact exists_880 h0
  · exact exists_881 h0
  · exact exists_882 h0
  · exact exists_883 h0
  · exact exists_884 h0
  · exact exists_885 h0
  · exact exists_886 h0
  · exact exists_887 h0
  · exact exists_888 h0
  · exact exists_889 h0
  · exact exists_890 h0
  · exact exists_891 h0
  · exact exists_892 h0
  · exact exists_893 h0
  · exact exists_894 h0
  · exact exists_895 h0
  · exact exists_896 h0
  · exact exists_897 h0
  · exact exists_898 h0
  · exact exists_899 h0
  · exact exists_900 h0

private theorem of_range (n : ℕ) (hlo : 751 ≤ n) (hN : n ≤ 900) (h0 : Odd n) :
    ∃ a b c d e : ℕ, n = tet a + tet b + tet c + tet d + tet e := by
  rcases Nat.lt_or_ge n 776 with h776 | h776
  · exact block_751_775 n hlo (Nat.lt_succ_iff.mp h776) h0
  rcases Nat.lt_or_ge n 801 with h801 | h801
  · exact block_776_800 n h776 (Nat.lt_succ_iff.mp h801) h0
  rcases Nat.lt_or_ge n 826 with h826 | h826
  · exact block_801_825 n h801 (Nat.lt_succ_iff.mp h826) h0
  rcases Nat.lt_or_ge n 851 with h851 | h851
  · exact block_826_850 n h826 (Nat.lt_succ_iff.mp h851) h0
  rcases Nat.lt_or_ge n 876 with h876 | h876
  · exact block_851_875 n h851 (Nat.lt_succ_iff.mp h876) h0
  exact block_876_900 n h876 hN h0

def H1 : Prop := ∀ n : ℕ, 750 < n → n ≤ 900 → Odd n → ∃ a b c d e : ℕ, n = tet a + tet b + tet c + tet d + tet e

def H2 : Prop := ∀ n : ℕ, 900 < n → Odd n → ∃ a b c d e : ℕ, n = tet a + tet b + tet c + tet d + tet e

theorem H1_holds : H1 := by
  intro n hlo hhi h0
  have hl : 751 ≤ n := by omega
  exact of_range n hl hhi h0

theorem main : H1 → H2 → OMA.R_oeis_a282172_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 n hlo a0
  by_cases hle : n ≤ 900
  · exact h1 n hlo hle a0
  · exact h2 n (by omega) a0

end OMA.R_oeis_a282172_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

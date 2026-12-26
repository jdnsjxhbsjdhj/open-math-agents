import OMAReductions.R_oeis_a087243_R1_H2_R1_H3_R1_H2_R1_H2_R1
import Mathlib

/-! Threshold split for H2 of oeis-a087243.R1.H2.R1.H3.R1.H2.R1.H2.R1 at k = 916 (cases in [767, 916]). -/

namespace OMA.R_oeis_a087243_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1

private theorem exists_767 (_h0 : ¬ (6 * 767 + 7).Prime) : ∃ a : ℕ, (6 * a + 1).Prime ∧ (6 * (a + 767) + 5).Prime :=
  ⟨5, by norm_num, by norm_num⟩
private theorem exists_768 (_h0 : ¬ (6 * 768 + 7).Prime) : ∃ a : ℕ, (6 * a + 1).Prime ∧ (6 * (a + 768) + 5).Prime :=
  ⟨5, by norm_num, by norm_num⟩
private theorem exists_769 (_h0 : ¬ (6 * 769 + 7).Prime) : ∃ a : ℕ, (6 * a + 1).Prime ∧ (6 * (a + 769) + 5).Prime :=
  ⟨3, by norm_num, by norm_num⟩
private theorem exists_770 (_h0 : ¬ (6 * 770 + 7).Prime) : ∃ a : ℕ, (6 * a + 1).Prime ∧ (6 * (a + 770) + 5).Prime :=
  ⟨2, by norm_num, by norm_num⟩
private theorem exists_771 (_h0 : ¬ (6 * 771 + 7).Prime) : ∃ a : ℕ, (6 * a + 1).Prime ∧ (6 * (a + 771) + 5).Prime :=
  ⟨1, by norm_num, by norm_num⟩
private theorem exists_772 (_h0 : ¬ (6 * 772 + 7).Prime) : ∃ a : ℕ, (6 * a + 1).Prime ∧ (6 * (a + 772) + 5).Prime :=
  ⟨1, by norm_num, by norm_num⟩
private theorem exists_773 (_h0 : ¬ (6 * 773 + 7).Prime) : ∃ a : ℕ, (6 * a + 1).Prime ∧ (6 * (a + 773) + 5).Prime :=
  ⟨1, by norm_num, by norm_num⟩
private theorem exists_774 (_h0 : ¬ (6 * 774 + 7).Prime) : ∃ a : ℕ, (6 * a + 1).Prime ∧ (6 * (a + 774) + 5).Prime :=
  ⟨5, by norm_num, by norm_num⟩
private theorem exists_775 (_h0 : ¬ (6 * 775 + 7).Prime) : ∃ a : ℕ, (6 * a + 1).Prime ∧ (6 * (a + 775) + 5).Prime :=
  ⟨3, by norm_num, by norm_num⟩
private theorem exists_776 (_h0 : ¬ (6 * 776 + 7).Prime) : ∃ a : ℕ, (6 * a + 1).Prime ∧ (6 * (a + 776) + 5).Prime :=
  ⟨2, by norm_num, by norm_num⟩
private theorem exists_777 (_h0 : ¬ (6 * 777 + 7).Prime) : ∃ a : ℕ, (6 * a + 1).Prime ∧ (6 * (a + 777) + 5).Prime :=
  ⟨1, by norm_num, by norm_num⟩
private theorem exists_778 (_h0 : ¬ (6 * 778 + 7).Prime) : ∃ a : ℕ, (6 * a + 1).Prime ∧ (6 * (a + 778) + 5).Prime :=
  ⟨1, by norm_num, by norm_num⟩
private theorem exists_779 (_h0 : ¬ (6 * 779 + 7).Prime) : ∃ a : ℕ, (6 * a + 1).Prime ∧ (6 * (a + 779) + 5).Prime :=
  ⟨2, by norm_num, by norm_num⟩
private theorem exists_780 (_h0 : ¬ (6 * 780 + 7).Prime) : ∃ a : ℕ, (6 * a + 1).Prime ∧ (6 * (a + 780) + 5).Prime :=
  ⟨1, by norm_num, by norm_num⟩
private theorem exists_781 (_h0 : ¬ (6 * 781 + 7).Prime) : ∃ a : ℕ, (6 * a + 1).Prime ∧ (6 * (a + 781) + 5).Prime :=
  ⟨2, by norm_num, by norm_num⟩
private theorem exists_782 (_h0 : ¬ (6 * 782 + 7).Prime) : ∃ a : ℕ, (6 * a + 1).Prime ∧ (6 * (a + 782) + 5).Prime :=
  ⟨1, by norm_num, by norm_num⟩
private theorem exists_783 (_h0 : ¬ (6 * 783 + 7).Prime) : ∃ a : ℕ, (6 * a + 1).Prime ∧ (6 * (a + 783) + 5).Prime :=
  ⟨3, by norm_num, by norm_num⟩
private theorem exists_784 (_h0 : ¬ (6 * 784 + 7).Prime) : ∃ a : ℕ, (6 * a + 1).Prime ∧ (6 * (a + 784) + 5).Prime :=
  ⟨2, by norm_num, by norm_num⟩
private theorem exists_785 (_h0 : ¬ (6 * 785 + 7).Prime) : ∃ a : ℕ, (6 * a + 1).Prime ∧ (6 * (a + 785) + 5).Prime :=
  ⟨1, by norm_num, by norm_num⟩
private theorem exists_786 (_h0 : ¬ (6 * 786 + 7).Prime) : ∃ a : ℕ, (6 * a + 1).Prime ∧ (6 * (a + 786) + 5).Prime :=
  ⟨2, by norm_num, by norm_num⟩
private theorem exists_787 (_h0 : ¬ (6 * 787 + 7).Prime) : ∃ a : ℕ, (6 * a + 1).Prime ∧ (6 * (a + 787) + 5).Prime :=
  ⟨1, by norm_num, by norm_num⟩
private theorem exists_788 (_h0 : ¬ (6 * 788 + 7).Prime) : ∃ a : ℕ, (6 * a + 1).Prime ∧ (6 * (a + 788) + 5).Prime :=
  ⟨3, by norm_num, by norm_num⟩
private theorem exists_789 (_h0 : ¬ (6 * 789 + 7).Prime) : ∃ a : ℕ, (6 * a + 1).Prime ∧ (6 * (a + 789) + 5).Prime :=
  ⟨2, by norm_num, by norm_num⟩
private theorem exists_790 (_h0 : ¬ (6 * 790 + 7).Prime) : ∃ a : ℕ, (6 * a + 1).Prime ∧ (6 * (a + 790) + 5).Prime :=
  ⟨1, by norm_num, by norm_num⟩
private theorem exists_791 (_h0 : ¬ (6 * 791 + 7).Prime) : ∃ a : ℕ, (6 * a + 1).Prime ∧ (6 * (a + 791) + 5).Prime :=
  ⟨6, by norm_num, by norm_num⟩
private theorem exists_792 (_h0 : ¬ (6 * 792 + 7).Prime) : ∃ a : ℕ, (6 * a + 1).Prime ∧ (6 * (a + 792) + 5).Prime :=
  ⟨5, by norm_num, by norm_num⟩
private theorem exists_793 (_h0 : ¬ (6 * 793 + 7).Prime) : ∃ a : ℕ, (6 * a + 1).Prime ∧ (6 * (a + 793) + 5).Prime :=
  ⟨5, by norm_num, by norm_num⟩
private theorem exists_794 (_h0 : ¬ (6 * 794 + 7).Prime) : ∃ a : ℕ, (6 * a + 1).Prime ∧ (6 * (a + 794) + 5).Prime :=
  ⟨3, by norm_num, by norm_num⟩
private theorem exists_795 (_h0 : ¬ (6 * 795 + 7).Prime) : ∃ a : ℕ, (6 * a + 1).Prime ∧ (6 * (a + 795) + 5).Prime :=
  ⟨2, by norm_num, by norm_num⟩
private theorem exists_796 (_h0 : ¬ (6 * 796 + 7).Prime) : ∃ a : ℕ, (6 * a + 1).Prime ∧ (6 * (a + 796) + 5).Prime :=
  ⟨1, by norm_num, by norm_num⟩
private theorem exists_797 (_h0 : ¬ (6 * 797 + 7).Prime) : ∃ a : ℕ, (6 * a + 1).Prime ∧ (6 * (a + 797) + 5).Prime :=
  ⟨1, by norm_num, by norm_num⟩
private theorem exists_798 (_h0 : ¬ (6 * 798 + 7).Prime) : ∃ a : ℕ, (6 * a + 1).Prime ∧ (6 * (a + 798) + 5).Prime :=
  ⟨1, by norm_num, by norm_num⟩
private theorem exists_799 (_h0 : ¬ (6 * 799 + 7).Prime) : ∃ a : ℕ, (6 * a + 1).Prime ∧ (6 * (a + 799) + 5).Prime :=
  ⟨3, by norm_num, by norm_num⟩
private theorem exists_800 (_h0 : ¬ (6 * 800 + 7).Prime) : ∃ a : ℕ, (6 * a + 1).Prime ∧ (6 * (a + 800) + 5).Prime :=
  ⟨2, by norm_num, by norm_num⟩
private theorem exists_801 (_h0 : ¬ (6 * 801 + 7).Prime) : ∃ a : ℕ, (6 * a + 1).Prime ∧ (6 * (a + 801) + 5).Prime :=
  ⟨1, by norm_num, by norm_num⟩
private theorem exists_802 (_h0 : ¬ (6 * 802 + 7).Prime) : ∃ a : ℕ, (6 * a + 1).Prime ∧ (6 * (a + 802) + 5).Prime :=
  ⟨10, by norm_num, by norm_num⟩
private theorem exists_803 (_h0 : ¬ (6 * 803 + 7).Prime) : ∃ a : ℕ, (6 * a + 1).Prime ∧ (6 * (a + 803) + 5).Prime :=
  ⟨11, by norm_num, by norm_num⟩
private theorem exists_804 (_h0 : ¬ (6 * 804 + 7).Prime) : ∃ a : ℕ, (6 * a + 1).Prime ∧ (6 * (a + 804) + 5).Prime :=
  ⟨7, by norm_num, by norm_num⟩
private theorem exists_805 (_h0 : ¬ (6 * 805 + 7).Prime) : ∃ a : ℕ, (6 * a + 1).Prime ∧ (6 * (a + 805) + 5).Prime :=
  ⟨6, by norm_num, by norm_num⟩
private theorem exists_806 (_h0 : ¬ (6 * 806 + 7).Prime) : ∃ a : ℕ, (6 * a + 1).Prime ∧ (6 * (a + 806) + 5).Prime :=
  ⟨5, by norm_num, by norm_num⟩
private theorem exists_807 (_h0 : ¬ (6 * 807 + 7).Prime) : ∃ a : ℕ, (6 * a + 1).Prime ∧ (6 * (a + 807) + 5).Prime :=
  ⟨5, by norm_num, by norm_num⟩
private theorem exists_808 (_h0 : ¬ (6 * 808 + 7).Prime) : ∃ a : ℕ, (6 * a + 1).Prime ∧ (6 * (a + 808) + 5).Prime :=
  ⟨3, by norm_num, by norm_num⟩
private theorem exists_809 (_h0 : ¬ (6 * 809 + 7).Prime) : ∃ a : ℕ, (6 * a + 1).Prime ∧ (6 * (a + 809) + 5).Prime :=
  ⟨2, by norm_num, by norm_num⟩
private theorem exists_810 (_h0 : ¬ (6 * 810 + 7).Prime) : ∃ a : ℕ, (6 * a + 1).Prime ∧ (6 * (a + 810) + 5).Prime :=
  ⟨1, by norm_num, by norm_num⟩
private theorem exists_811 (_h0 : ¬ (6 * 811 + 7).Prime) : ∃ a : ℕ, (6 * a + 1).Prime ∧ (6 * (a + 811) + 5).Prime :=
  ⟨1, by norm_num, by norm_num⟩
private theorem exists_812 (_h0 : ¬ (6 * 812 + 7).Prime) : ∃ a : ℕ, (6 * a + 1).Prime ∧ (6 * (a + 812) + 5).Prime :=
  ⟨2, by norm_num, by norm_num⟩
private theorem exists_813 (_h0 : ¬ (6 * 813 + 7).Prime) : ∃ a : ℕ, (6 * a + 1).Prime ∧ (6 * (a + 813) + 5).Prime :=
  ⟨1, by norm_num, by norm_num⟩
private theorem exists_814 (_h0 : ¬ (6 * 814 + 7).Prime) : ∃ a : ℕ, (6 * a + 1).Prime ∧ (6 * (a + 814) + 5).Prime :=
  ⟨5, by norm_num, by norm_num⟩
private theorem exists_815 (_h0 : ¬ (6 * 815 + 7).Prime) : ∃ a : ℕ, (6 * a + 1).Prime ∧ (6 * (a + 815) + 5).Prime :=
  ⟨6, by norm_num, by norm_num⟩
private theorem exists_816 (_h0 : ¬ (6 * 816 + 7).Prime) : ∃ a : ℕ, (6 * a + 1).Prime ∧ (6 * (a + 816) + 5).Prime :=
  ⟨3, by norm_num, by norm_num⟩
private theorem exists_817 (_h0 : ¬ (6 * 817 + 7).Prime) : ∃ a : ℕ, (6 * a + 1).Prime ∧ (6 * (a + 817) + 5).Prime :=
  ⟨2, by norm_num, by norm_num⟩
private theorem exists_818 (_h0 : ¬ (6 * 818 + 7).Prime) : ∃ a : ℕ, (6 * a + 1).Prime ∧ (6 * (a + 818) + 5).Prime :=
  ⟨1, by norm_num, by norm_num⟩
private theorem exists_819 (_h0 : ¬ (6 * 819 + 7).Prime) : ∃ a : ℕ, (6 * a + 1).Prime ∧ (6 * (a + 819) + 5).Prime :=
  ⟨2, by norm_num, by norm_num⟩
private theorem exists_820 (_h0 : ¬ (6 * 820 + 7).Prime) : ∃ a : ℕ, (6 * a + 1).Prime ∧ (6 * (a + 820) + 5).Prime :=
  ⟨1, by norm_num, by norm_num⟩
private theorem exists_821 (_h0 : ¬ (6 * 821 + 7).Prime) : ∃ a : ℕ, (6 * a + 1).Prime ∧ (6 * (a + 821) + 5).Prime :=
  ⟨1, by norm_num, by norm_num⟩
private theorem exists_822 (_h0 : ¬ (6 * 822 + 7).Prime) : ∃ a : ℕ, (6 * a + 1).Prime ∧ (6 * (a + 822) + 5).Prime :=
  ⟨1, by norm_num, by norm_num⟩
private theorem exists_823 (_h0 : ¬ (6 * 823 + 7).Prime) : ∃ a : ℕ, (6 * a + 1).Prime ∧ (6 * (a + 823) + 5).Prime :=
  ⟨5, by norm_num, by norm_num⟩
private theorem exists_824 (_h0 : ¬ (6 * 824 + 7).Prime) : ∃ a : ℕ, (6 * a + 1).Prime ∧ (6 * (a + 824) + 5).Prime :=
  ⟨3, by norm_num, by norm_num⟩
private theorem exists_825 (_h0 : ¬ (6 * 825 + 7).Prime) : ∃ a : ℕ, (6 * a + 1).Prime ∧ (6 * (a + 825) + 5).Prime :=
  ⟨2, by norm_num, by norm_num⟩
private theorem exists_826 (_h0 : ¬ (6 * 826 + 7).Prime) : ∃ a : ℕ, (6 * a + 1).Prime ∧ (6 * (a + 826) + 5).Prime :=
  ⟨1, by norm_num, by norm_num⟩
private theorem exists_827 (_h0 : ¬ (6 * 827 + 7).Prime) : ∃ a : ℕ, (6 * a + 1).Prime ∧ (6 * (a + 827) + 5).Prime :=
  ⟨1, by norm_num, by norm_num⟩
private theorem exists_828 (_h0 : ¬ (6 * 828 + 7).Prime) : ∃ a : ℕ, (6 * a + 1).Prime ∧ (6 * (a + 828) + 5).Prime :=
  ⟨5, by norm_num, by norm_num⟩
private theorem exists_829 (_h0 : ¬ (6 * 829 + 7).Prime) : ∃ a : ℕ, (6 * a + 1).Prime ∧ (6 * (a + 829) + 5).Prime :=
  ⟨5, by norm_num, by norm_num⟩
private theorem exists_830 (_h0 : ¬ (6 * 830 + 7).Prime) : ∃ a : ℕ, (6 * a + 1).Prime ∧ (6 * (a + 830) + 5).Prime :=
  ⟨3, by norm_num, by norm_num⟩
private theorem exists_831 (_h0 : ¬ (6 * 831 + 7).Prime) : ∃ a : ℕ, (6 * a + 1).Prime ∧ (6 * (a + 831) + 5).Prime :=
  ⟨2, by norm_num, by norm_num⟩
private theorem exists_832 (_h0 : ¬ (6 * 832 + 7).Prime) : ∃ a : ℕ, (6 * a + 1).Prime ∧ (6 * (a + 832) + 5).Prime :=
  ⟨1, by norm_num, by norm_num⟩
private theorem exists_833 (_h0 : ¬ (6 * 833 + 7).Prime) : ∃ a : ℕ, (6 * a + 1).Prime ∧ (6 * (a + 833) + 5).Prime :=
  ⟨1, by norm_num, by norm_num⟩
private theorem exists_834 (_h0 : ¬ (6 * 834 + 7).Prime) : ∃ a : ℕ, (6 * a + 1).Prime ∧ (6 * (a + 834) + 5).Prime :=
  ⟨2, by norm_num, by norm_num⟩
private theorem exists_835 (_h0 : ¬ (6 * 835 + 7).Prime) : ∃ a : ℕ, (6 * a + 1).Prime ∧ (6 * (a + 835) + 5).Prime :=
  ⟨1, by norm_num, by norm_num⟩
private theorem exists_836 (_h0 : ¬ (6 * 836 + 7).Prime) : ∃ a : ℕ, (6 * a + 1).Prime ∧ (6 * (a + 836) + 5).Prime :=
  ⟨3, by norm_num, by norm_num⟩
private theorem exists_837 (_h0 : ¬ (6 * 837 + 7).Prime) : ∃ a : ℕ, (6 * a + 1).Prime ∧ (6 * (a + 837) + 5).Prime :=
  ⟨2, by norm_num, by norm_num⟩
private theorem exists_838 (_h0 : ¬ (6 * 838 + 7).Prime) : ∃ a : ℕ, (6 * a + 1).Prime ∧ (6 * (a + 838) + 5).Prime :=
  ⟨1, by norm_num, by norm_num⟩
private theorem exists_839 (_h0 : ¬ (6 * 839 + 7).Prime) : ∃ a : ℕ, (6 * a + 1).Prime ∧ (6 * (a + 839) + 5).Prime :=
  ⟨2, by norm_num, by norm_num⟩
private theorem exists_840 (_h0 : ¬ (6 * 840 + 7).Prime) : ∃ a : ℕ, (6 * a + 1).Prime ∧ (6 * (a + 840) + 5).Prime :=
  ⟨1, by norm_num, by norm_num⟩
private theorem exists_841 (_h0 : ¬ (6 * 841 + 7).Prime) : ∃ a : ℕ, (6 * a + 1).Prime ∧ (6 * (a + 841) + 5).Prime :=
  ⟨5, by norm_num, by norm_num⟩
private theorem exists_842 (_h0 : ¬ (6 * 842 + 7).Prime) : ∃ a : ℕ, (6 * a + 1).Prime ∧ (6 * (a + 842) + 5).Prime :=
  ⟨5, by norm_num, by norm_num⟩
private theorem exists_843 (_h0 : ¬ (6 * 843 + 7).Prime) : ∃ a : ℕ, (6 * a + 1).Prime ∧ (6 * (a + 843) + 5).Prime :=
  ⟨3, by norm_num, by norm_num⟩
private theorem exists_844 (_h0 : ¬ (6 * 844 + 7).Prime) : ∃ a : ℕ, (6 * a + 1).Prime ∧ (6 * (a + 844) + 5).Prime :=
  ⟨2, by norm_num, by norm_num⟩
private theorem exists_845 (_h0 : ¬ (6 * 845 + 7).Prime) : ∃ a : ℕ, (6 * a + 1).Prime ∧ (6 * (a + 845) + 5).Prime :=
  ⟨1, by norm_num, by norm_num⟩
private theorem exists_846 (_h0 : ¬ (6 * 846 + 7).Prime) : ∃ a : ℕ, (6 * a + 1).Prime ∧ (6 * (a + 846) + 5).Prime :=
  ⟨1, by norm_num, by norm_num⟩
private theorem exists_847 (_h0 : ¬ (6 * 847 + 7).Prime) : ∃ a : ℕ, (6 * a + 1).Prime ∧ (6 * (a + 847) + 5).Prime :=
  ⟨2, by norm_num, by norm_num⟩
private theorem exists_848 (_h0 : ¬ (6 * 848 + 7).Prime) : ∃ a : ℕ, (6 * a + 1).Prime ∧ (6 * (a + 848) + 5).Prime :=
  ⟨1, by norm_num, by norm_num⟩
private theorem exists_849 (_h0 : ¬ (6 * 849 + 7).Prime) : ∃ a : ℕ, (6 * a + 1).Prime ∧ (6 * (a + 849) + 5).Prime :=
  ⟨12, by norm_num, by norm_num⟩
private theorem exists_850 (_h0 : ¬ (6 * 850 + 7).Prime) : ∃ a : ℕ, (6 * a + 1).Prime ∧ (6 * (a + 850) + 5).Prime :=
  ⟨7, by norm_num, by norm_num⟩
private theorem exists_851 (_h0 : ¬ (6 * 851 + 7).Prime) : ∃ a : ℕ, (6 * a + 1).Prime ∧ (6 * (a + 851) + 5).Prime :=
  ⟨6, by norm_num, by norm_num⟩
private theorem exists_852 (_h0 : ¬ (6 * 852 + 7).Prime) : ∃ a : ℕ, (6 * a + 1).Prime ∧ (6 * (a + 852) + 5).Prime :=
  ⟨5, by norm_num, by norm_num⟩
private theorem exists_853 (_h0 : ¬ (6 * 853 + 7).Prime) : ∃ a : ℕ, (6 * a + 1).Prime ∧ (6 * (a + 853) + 5).Prime :=
  ⟨5, by norm_num, by norm_num⟩
private theorem exists_854 (_h0 : ¬ (6 * 854 + 7).Prime) : ∃ a : ℕ, (6 * a + 1).Prime ∧ (6 * (a + 854) + 5).Prime :=
  ⟨3, by norm_num, by norm_num⟩
private theorem exists_855 (_h0 : ¬ (6 * 855 + 7).Prime) : ∃ a : ℕ, (6 * a + 1).Prime ∧ (6 * (a + 855) + 5).Prime :=
  ⟨2, by norm_num, by norm_num⟩
private theorem exists_856 (_h0 : ¬ (6 * 856 + 7).Prime) : ∃ a : ℕ, (6 * a + 1).Prime ∧ (6 * (a + 856) + 5).Prime :=
  ⟨1, by norm_num, by norm_num⟩
private theorem exists_857 (_h0 : ¬ (6 * 857 + 7).Prime) : ∃ a : ℕ, (6 * a + 1).Prime ∧ (6 * (a + 857) + 5).Prime :=
  ⟨1, by norm_num, by norm_num⟩
private theorem exists_858 (_h0 : ¬ (6 * 858 + 7).Prime) : ∃ a : ℕ, (6 * a + 1).Prime ∧ (6 * (a + 858) + 5).Prime :=
  ⟨3, by norm_num, by norm_num⟩
private theorem exists_859 (_h0 : ¬ (6 * 859 + 7).Prime) : ∃ a : ℕ, (6 * a + 1).Prime ∧ (6 * (a + 859) + 5).Prime :=
  ⟨2, by norm_num, by norm_num⟩
private theorem exists_860 (_h0 : ¬ (6 * 860 + 7).Prime) : ∃ a : ℕ, (6 * a + 1).Prime ∧ (6 * (a + 860) + 5).Prime :=
  ⟨1, by norm_num, by norm_num⟩
private theorem exists_861 (_h0 : ¬ (6 * 861 + 7).Prime) : ∃ a : ℕ, (6 * a + 1).Prime ∧ (6 * (a + 861) + 5).Prime :=
  ⟨3, by norm_num, by norm_num⟩
private theorem exists_862 (_h0 : ¬ (6 * 862 + 7).Prime) : ∃ a : ℕ, (6 * a + 1).Prime ∧ (6 * (a + 862) + 5).Prime :=
  ⟨2, by norm_num, by norm_num⟩
private theorem exists_863 (_h0 : ¬ (6 * 863 + 7).Prime) : ∃ a : ℕ, (6 * a + 1).Prime ∧ (6 * (a + 863) + 5).Prime :=
  ⟨1, by norm_num, by norm_num⟩
private theorem exists_864 (_h0 : ¬ (6 * 864 + 7).Prime) : ∃ a : ℕ, (6 * a + 1).Prime ∧ (6 * (a + 864) + 5).Prime :=
  ⟨7, by norm_num, by norm_num⟩
private theorem exists_865 (_h0 : ¬ (6 * 865 + 7).Prime) : ∃ a : ℕ, (6 * a + 1).Prime ∧ (6 * (a + 865) + 5).Prime :=
  ⟨6, by norm_num, by norm_num⟩
private theorem exists_866 (_h0 : ¬ (6 * 866 + 7).Prime) : ∃ a : ℕ, (6 * a + 1).Prime ∧ (6 * (a + 866) + 5).Prime :=
  ⟨5, by norm_num, by norm_num⟩
private theorem exists_867 (_h0 : ¬ (6 * 867 + 7).Prime) : ∃ a : ℕ, (6 * a + 1).Prime ∧ (6 * (a + 867) + 5).Prime :=
  ⟨5, by norm_num, by norm_num⟩
private theorem exists_868 (_h0 : ¬ (6 * 868 + 7).Prime) : ∃ a : ℕ, (6 * a + 1).Prime ∧ (6 * (a + 868) + 5).Prime :=
  ⟨3, by norm_num, by norm_num⟩
private theorem exists_869 (_h0 : ¬ (6 * 869 + 7).Prime) : ∃ a : ℕ, (6 * a + 1).Prime ∧ (6 * (a + 869) + 5).Prime :=
  ⟨2, by norm_num, by norm_num⟩
private theorem exists_870 (_h0 : ¬ (6 * 870 + 7).Prime) : ∃ a : ℕ, (6 * a + 1).Prime ∧ (6 * (a + 870) + 5).Prime :=
  ⟨1, by norm_num, by norm_num⟩
private theorem exists_871 (_h0 : ¬ (6 * 871 + 7).Prime) : ∃ a : ℕ, (6 * a + 1).Prime ∧ (6 * (a + 871) + 5).Prime :=
  ⟨1, by norm_num, by norm_num⟩
private theorem exists_872 (_h0 : ¬ (6 * 872 + 7).Prime) : ∃ a : ℕ, (6 * a + 1).Prime ∧ (6 * (a + 872) + 5).Prime :=
  ⟨6, by norm_num, by norm_num⟩
private theorem exists_873 (_h0 : ¬ (6 * 873 + 7).Prime) : ∃ a : ℕ, (6 * a + 1).Prime ∧ (6 * (a + 873) + 5).Prime :=
  ⟨3, by norm_num, by norm_num⟩
private theorem exists_874 (_h0 : ¬ (6 * 874 + 7).Prime) : ∃ a : ℕ, (6 * a + 1).Prime ∧ (6 * (a + 874) + 5).Prime :=
  ⟨2, by norm_num, by norm_num⟩
private theorem exists_875 (_h0 : ¬ (6 * 875 + 7).Prime) : ∃ a : ℕ, (6 * a + 1).Prime ∧ (6 * (a + 875) + 5).Prime :=
  ⟨1, by norm_num, by norm_num⟩
private theorem exists_876 (_h0 : ¬ (6 * 876 + 7).Prime) : ∃ a : ℕ, (6 * a + 1).Prime ∧ (6 * (a + 876) + 5).Prime :=
  ⟨2, by norm_num, by norm_num⟩
private theorem exists_877 (_h0 : ¬ (6 * 877 + 7).Prime) : ∃ a : ℕ, (6 * a + 1).Prime ∧ (6 * (a + 877) + 5).Prime :=
  ⟨1, by norm_num, by norm_num⟩
private theorem exists_878 (_h0 : ¬ (6 * 878 + 7).Prime) : ∃ a : ℕ, (6 * a + 1).Prime ∧ (6 * (a + 878) + 5).Prime :=
  ⟨1, by norm_num, by norm_num⟩
private theorem exists_879 (_h0 : ¬ (6 * 879 + 7).Prime) : ∃ a : ℕ, (6 * a + 1).Prime ∧ (6 * (a + 879) + 5).Prime :=
  ⟨3, by norm_num, by norm_num⟩
private theorem exists_880 (_h0 : ¬ (6 * 880 + 7).Prime) : ∃ a : ℕ, (6 * a + 1).Prime ∧ (6 * (a + 880) + 5).Prime :=
  ⟨2, by norm_num, by norm_num⟩
private theorem exists_881 (_h0 : ¬ (6 * 881 + 7).Prime) : ∃ a : ℕ, (6 * a + 1).Prime ∧ (6 * (a + 881) + 5).Prime :=
  ⟨1, by norm_num, by norm_num⟩
private theorem exists_882 (_h0 : ¬ (6 * 882 + 7).Prime) : ∃ a : ℕ, (6 * a + 1).Prime ∧ (6 * (a + 882) + 5).Prime :=
  ⟨1, by norm_num, by norm_num⟩
private theorem exists_883 (_h0 : ¬ (6 * 883 + 7).Prime) : ∃ a : ℕ, (6 * a + 1).Prime ∧ (6 * (a + 883) + 5).Prime :=
  ⟨1, by norm_num, by norm_num⟩
private theorem exists_884 (_h0 : ¬ (6 * 884 + 7).Prime) : ∃ a : ℕ, (6 * a + 1).Prime ∧ (6 * (a + 884) + 5).Prime :=
  ⟨7, by norm_num, by norm_num⟩
private theorem exists_885 (_h0 : ¬ (6 * 885 + 7).Prime) : ∃ a : ℕ, (6 * a + 1).Prime ∧ (6 * (a + 885) + 5).Prime :=
  ⟨3, by norm_num, by norm_num⟩
private theorem exists_886 (_h0 : ¬ (6 * 886 + 7).Prime) : ∃ a : ℕ, (6 * a + 1).Prime ∧ (6 * (a + 886) + 5).Prime :=
  ⟨2, by norm_num, by norm_num⟩
private theorem exists_887 (_h0 : ¬ (6 * 887 + 7).Prime) : ∃ a : ℕ, (6 * a + 1).Prime ∧ (6 * (a + 887) + 5).Prime :=
  ⟨1, by norm_num, by norm_num⟩
private theorem exists_888 (_h0 : ¬ (6 * 888 + 7).Prime) : ∃ a : ℕ, (6 * a + 1).Prime ∧ (6 * (a + 888) + 5).Prime :=
  ⟨3, by norm_num, by norm_num⟩
private theorem exists_889 (_h0 : ¬ (6 * 889 + 7).Prime) : ∃ a : ℕ, (6 * a + 1).Prime ∧ (6 * (a + 889) + 5).Prime :=
  ⟨2, by norm_num, by norm_num⟩
private theorem exists_890 (_h0 : ¬ (6 * 890 + 7).Prime) : ∃ a : ℕ, (6 * a + 1).Prime ∧ (6 * (a + 890) + 5).Prime :=
  ⟨1, by norm_num, by norm_num⟩
private theorem exists_891 (_h0 : ¬ (6 * 891 + 7).Prime) : ∃ a : ℕ, (6 * a + 1).Prime ∧ (6 * (a + 891) + 5).Prime :=
  ⟨5, by norm_num, by norm_num⟩
private theorem exists_892 (_h0 : ¬ (6 * 892 + 7).Prime) : ∃ a : ℕ, (6 * a + 1).Prime ∧ (6 * (a + 892) + 5).Prime :=
  ⟨5, by norm_num, by norm_num⟩
private theorem exists_893 (_h0 : ¬ (6 * 893 + 7).Prime) : ∃ a : ℕ, (6 * a + 1).Prime ∧ (6 * (a + 893) + 5).Prime :=
  ⟨3, by norm_num, by norm_num⟩
private theorem exists_894 (_h0 : ¬ (6 * 894 + 7).Prime) : ∃ a : ℕ, (6 * a + 1).Prime ∧ (6 * (a + 894) + 5).Prime :=
  ⟨2, by norm_num, by norm_num⟩
private theorem exists_895 (_h0 : ¬ (6 * 895 + 7).Prime) : ∃ a : ℕ, (6 * a + 1).Prime ∧ (6 * (a + 895) + 5).Prime :=
  ⟨1, by norm_num, by norm_num⟩
private theorem exists_896 (_h0 : ¬ (6 * 896 + 7).Prime) : ∃ a : ℕ, (6 * a + 1).Prime ∧ (6 * (a + 896) + 5).Prime :=
  ⟨1, by norm_num, by norm_num⟩
private theorem exists_897 (_h0 : ¬ (6 * 897 + 7).Prime) : ∃ a : ℕ, (6 * a + 1).Prime ∧ (6 * (a + 897) + 5).Prime :=
  ⟨1, by norm_num, by norm_num⟩
private theorem exists_898 (_h0 : ¬ (6 * 898 + 7).Prime) : ∃ a : ℕ, (6 * a + 1).Prime ∧ (6 * (a + 898) + 5).Prime :=
  ⟨1, by norm_num, by norm_num⟩
private theorem exists_899 (_h0 : ¬ (6 * 899 + 7).Prime) : ∃ a : ℕ, (6 * a + 1).Prime ∧ (6 * (a + 899) + 5).Prime :=
  ⟨3, by norm_num, by norm_num⟩
private theorem exists_900 (_h0 : ¬ (6 * 900 + 7).Prime) : ∃ a : ℕ, (6 * a + 1).Prime ∧ (6 * (a + 900) + 5).Prime :=
  ⟨2, by norm_num, by norm_num⟩
private theorem exists_901 (_h0 : ¬ (6 * 901 + 7).Prime) : ∃ a : ℕ, (6 * a + 1).Prime ∧ (6 * (a + 901) + 5).Prime :=
  ⟨1, by norm_num, by norm_num⟩
private theorem exists_902 (_h0 : ¬ (6 * 902 + 7).Prime) : ∃ a : ℕ, (6 * a + 1).Prime ∧ (6 * (a + 902) + 5).Prime :=
  ⟨10, by norm_num, by norm_num⟩
private theorem exists_903 (_h0 : ¬ (6 * 903 + 7).Prime) : ∃ a : ℕ, (6 * a + 1).Prime ∧ (6 * (a + 903) + 5).Prime :=
  ⟨3, by norm_num, by norm_num⟩
private theorem exists_904 (_h0 : ¬ (6 * 904 + 7).Prime) : ∃ a : ℕ, (6 * a + 1).Prime ∧ (6 * (a + 904) + 5).Prime :=
  ⟨2, by norm_num, by norm_num⟩
private theorem exists_905 (_h0 : ¬ (6 * 905 + 7).Prime) : ∃ a : ℕ, (6 * a + 1).Prime ∧ (6 * (a + 905) + 5).Prime :=
  ⟨1, by norm_num, by norm_num⟩
private theorem exists_906 (_h0 : ¬ (6 * 906 + 7).Prime) : ∃ a : ℕ, (6 * a + 1).Prime ∧ (6 * (a + 906) + 5).Prime :=
  ⟨5, by norm_num, by norm_num⟩
private theorem exists_907 (_h0 : ¬ (6 * 907 + 7).Prime) : ∃ a : ℕ, (6 * a + 1).Prime ∧ (6 * (a + 907) + 5).Prime :=
  ⟨5, by norm_num, by norm_num⟩
private theorem exists_908 (_h0 : ¬ (6 * 908 + 7).Prime) : ∃ a : ℕ, (6 * a + 1).Prime ∧ (6 * (a + 908) + 5).Prime :=
  ⟨3, by norm_num, by norm_num⟩
private theorem exists_909 (_h0 : ¬ (6 * 909 + 7).Prime) : ∃ a : ℕ, (6 * a + 1).Prime ∧ (6 * (a + 909) + 5).Prime :=
  ⟨2, by norm_num, by norm_num⟩
private theorem exists_910 (_h0 : ¬ (6 * 910 + 7).Prime) : ∃ a : ℕ, (6 * a + 1).Prime ∧ (6 * (a + 910) + 5).Prime :=
  ⟨1, by norm_num, by norm_num⟩
private theorem exists_911 (_h0 : ¬ (6 * 911 + 7).Prime) : ∃ a : ℕ, (6 * a + 1).Prime ∧ (6 * (a + 911) + 5).Prime :=
  ⟨1, by norm_num, by norm_num⟩
private theorem exists_912 (_h0 : ¬ (6 * 912 + 7).Prime) : ∃ a : ℕ, (6 * a + 1).Prime ∧ (6 * (a + 912) + 5).Prime :=
  ⟨1, by norm_num, by norm_num⟩
private theorem exists_913 (_h0 : ¬ (6 * 913 + 7).Prime) : ∃ a : ℕ, (6 * a + 1).Prime ∧ (6 * (a + 913) + 5).Prime :=
  ⟨3, by norm_num, by norm_num⟩
private theorem exists_914 (_h0 : ¬ (6 * 914 + 7).Prime) : ∃ a : ℕ, (6 * a + 1).Prime ∧ (6 * (a + 914) + 5).Prime :=
  ⟨2, by norm_num, by norm_num⟩
private theorem exists_915 (_h0 : ¬ (6 * 915 + 7).Prime) : ∃ a : ℕ, (6 * a + 1).Prime ∧ (6 * (a + 915) + 5).Prime :=
  ⟨1, by norm_num, by norm_num⟩
private theorem exists_916 (_h0 : ¬ (6 * 916 + 7).Prime) : ∃ a : ℕ, (6 * a + 1).Prime ∧ (6 * (a + 916) + 5).Prime :=
  ⟨1, by norm_num, by norm_num⟩

private theorem block_767_791 (k : ℕ) (hlo : 767 ≤ k) (hhi : k ≤ 791) (h0 : ¬ (6 * k + 7).Prime) :
    ∃ a : ℕ, (6 * a + 1).Prime ∧ (6 * (a + k) + 5).Prime := by
  interval_cases k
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
  · exact exists_784 h0
  · exact exists_785 h0
  · exact exists_786 h0
  · exact exists_787 h0
  · exact exists_788 h0
  · exact exists_789 h0
  · exact exists_790 h0
  · exact exists_791 h0
private theorem block_792_816 (k : ℕ) (hlo : 792 ≤ k) (hhi : k ≤ 816) (h0 : ¬ (6 * k + 7).Prime) :
    ∃ a : ℕ, (6 * a + 1).Prime ∧ (6 * (a + k) + 5).Prime := by
  interval_cases k
  · exact exists_792 h0
  · exact exists_793 h0
  · exact exists_794 h0
  · exact exists_795 h0
  · exact exists_796 h0
  · exact exists_797 h0
  · exact exists_798 h0
  · exact exists_799 h0
  · exact exists_800 h0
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
private theorem block_817_841 (k : ℕ) (hlo : 817 ≤ k) (hhi : k ≤ 841) (h0 : ¬ (6 * k + 7).Prime) :
    ∃ a : ℕ, (6 * a + 1).Prime ∧ (6 * (a + k) + 5).Prime := by
  interval_cases k
  · exact exists_817 h0
  · exact exists_818 h0
  · exact exists_819 h0
  · exact exists_820 h0
  · exact exists_821 h0
  · exact exists_822 h0
  · exact exists_823 h0
  · exact exists_824 h0
  · exact exists_825 h0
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
private theorem block_842_866 (k : ℕ) (hlo : 842 ≤ k) (hhi : k ≤ 866) (h0 : ¬ (6 * k + 7).Prime) :
    ∃ a : ℕ, (6 * a + 1).Prime ∧ (6 * (a + k) + 5).Prime := by
  interval_cases k
  · exact exists_842 h0
  · exact exists_843 h0
  · exact exists_844 h0
  · exact exists_845 h0
  · exact exists_846 h0
  · exact exists_847 h0
  · exact exists_848 h0
  · exact exists_849 h0
  · exact exists_850 h0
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
private theorem block_867_891 (k : ℕ) (hlo : 867 ≤ k) (hhi : k ≤ 891) (h0 : ¬ (6 * k + 7).Prime) :
    ∃ a : ℕ, (6 * a + 1).Prime ∧ (6 * (a + k) + 5).Prime := by
  interval_cases k
  · exact exists_867 h0
  · exact exists_868 h0
  · exact exists_869 h0
  · exact exists_870 h0
  · exact exists_871 h0
  · exact exists_872 h0
  · exact exists_873 h0
  · exact exists_874 h0
  · exact exists_875 h0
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
private theorem block_892_916 (k : ℕ) (hlo : 892 ≤ k) (hhi : k ≤ 916) (h0 : ¬ (6 * k + 7).Prime) :
    ∃ a : ℕ, (6 * a + 1).Prime ∧ (6 * (a + k) + 5).Prime := by
  interval_cases k
  · exact exists_892 h0
  · exact exists_893 h0
  · exact exists_894 h0
  · exact exists_895 h0
  · exact exists_896 h0
  · exact exists_897 h0
  · exact exists_898 h0
  · exact exists_899 h0
  · exact exists_900 h0
  · exact exists_901 h0
  · exact exists_902 h0
  · exact exists_903 h0
  · exact exists_904 h0
  · exact exists_905 h0
  · exact exists_906 h0
  · exact exists_907 h0
  · exact exists_908 h0
  · exact exists_909 h0
  · exact exists_910 h0
  · exact exists_911 h0
  · exact exists_912 h0
  · exact exists_913 h0
  · exact exists_914 h0
  · exact exists_915 h0
  · exact exists_916 h0

private theorem of_range (k : ℕ) (hlo : 767 ≤ k) (hN : k ≤ 916) (h0 : ¬ (6 * k + 7).Prime) :
    ∃ a : ℕ, (6 * a + 1).Prime ∧ (6 * (a + k) + 5).Prime := by
  rcases Nat.lt_or_ge k 792 with h792 | h792
  · exact block_767_791 k hlo (Nat.lt_succ_iff.mp h792) h0
  rcases Nat.lt_or_ge k 817 with h817 | h817
  · exact block_792_816 k h792 (Nat.lt_succ_iff.mp h817) h0
  rcases Nat.lt_or_ge k 842 with h842 | h842
  · exact block_817_841 k h817 (Nat.lt_succ_iff.mp h842) h0
  rcases Nat.lt_or_ge k 867 with h867 | h867
  · exact block_842_866 k h842 (Nat.lt_succ_iff.mp h867) h0
  rcases Nat.lt_or_ge k 892 with h892 | h892
  · exact block_867_891 k h867 (Nat.lt_succ_iff.mp h892) h0
  exact block_892_916 k h892 hN h0

def H1 : Prop := ∀ k : ℕ, 766 < k → k ≤ 916 → ¬ (6 * k + 7).Prime → ∃ a : ℕ, (6 * a + 1).Prime ∧ (6 * (a + k) + 5).Prime

def H2 : Prop := ∀ k : ℕ, 916 < k → ¬ (6 * k + 7).Prime → ∃ a : ℕ, (6 * a + 1).Prime ∧ (6 * (a + k) + 5).Prime

theorem H1_holds : H1 := by
  intro k hlo hhi h0
  have hl : 767 ≤ k := by omega
  exact of_range k hl hhi h0

theorem main : H1 → H2 → OMA.R_oeis_a087243_R1_H2_R1_H3_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 k hlo a0
  by_cases hle : k ≤ 916
  · exact h1 k hlo hle a0
  · exact h2 k (by omega) a0

end OMA.R_oeis_a087243_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1

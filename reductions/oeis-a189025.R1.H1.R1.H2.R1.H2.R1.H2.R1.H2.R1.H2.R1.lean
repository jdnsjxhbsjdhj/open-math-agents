import OMAReductions.R_oeis_a189025_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1
import Mathlib

/-! Threshold split for H2 of oeis-a189025.R1.H1.R1.H2.R1.H2.R1.H2.R1.H2.R1 at n = 903 (cases in [754, 903]). -/

namespace OMA.R_oeis_a189025_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

private theorem exists_754 (he : Even 754) : ∃ p : ℕ, p.Prime ∧ p ≤ 754 ∧ (754 - p) ^ 2 < 4 * 754 :=
  ⟨751, by norm_num, by norm_num, by norm_num⟩
private theorem exists_755 (he : Even 755) : ∃ p : ℕ, p.Prime ∧ p ≤ 755 ∧ (755 - p) ^ 2 < 4 * 755 :=
  absurd he (by decide)
private theorem exists_756 (he : Even 756) : ∃ p : ℕ, p.Prime ∧ p ≤ 756 ∧ (756 - p) ^ 2 < 4 * 756 :=
  ⟨751, by norm_num, by norm_num, by norm_num⟩
private theorem exists_757 (he : Even 757) : ∃ p : ℕ, p.Prime ∧ p ≤ 757 ∧ (757 - p) ^ 2 < 4 * 757 :=
  absurd he (by decide)
private theorem exists_758 (he : Even 758) : ∃ p : ℕ, p.Prime ∧ p ≤ 758 ∧ (758 - p) ^ 2 < 4 * 758 :=
  ⟨757, by norm_num, by norm_num, by norm_num⟩
private theorem exists_759 (he : Even 759) : ∃ p : ℕ, p.Prime ∧ p ≤ 759 ∧ (759 - p) ^ 2 < 4 * 759 :=
  absurd he (by decide)
private theorem exists_760 (he : Even 760) : ∃ p : ℕ, p.Prime ∧ p ≤ 760 ∧ (760 - p) ^ 2 < 4 * 760 :=
  ⟨757, by norm_num, by norm_num, by norm_num⟩
private theorem exists_761 (he : Even 761) : ∃ p : ℕ, p.Prime ∧ p ≤ 761 ∧ (761 - p) ^ 2 < 4 * 761 :=
  absurd he (by decide)
private theorem exists_762 (he : Even 762) : ∃ p : ℕ, p.Prime ∧ p ≤ 762 ∧ (762 - p) ^ 2 < 4 * 762 :=
  ⟨761, by norm_num, by norm_num, by norm_num⟩
private theorem exists_763 (he : Even 763) : ∃ p : ℕ, p.Prime ∧ p ≤ 763 ∧ (763 - p) ^ 2 < 4 * 763 :=
  absurd he (by decide)
private theorem exists_764 (he : Even 764) : ∃ p : ℕ, p.Prime ∧ p ≤ 764 ∧ (764 - p) ^ 2 < 4 * 764 :=
  ⟨761, by norm_num, by norm_num, by norm_num⟩
private theorem exists_765 (he : Even 765) : ∃ p : ℕ, p.Prime ∧ p ≤ 765 ∧ (765 - p) ^ 2 < 4 * 765 :=
  absurd he (by decide)
private theorem exists_766 (he : Even 766) : ∃ p : ℕ, p.Prime ∧ p ≤ 766 ∧ (766 - p) ^ 2 < 4 * 766 :=
  ⟨761, by norm_num, by norm_num, by norm_num⟩
private theorem exists_767 (he : Even 767) : ∃ p : ℕ, p.Prime ∧ p ≤ 767 ∧ (767 - p) ^ 2 < 4 * 767 :=
  absurd he (by decide)
private theorem exists_768 (he : Even 768) : ∃ p : ℕ, p.Prime ∧ p ≤ 768 ∧ (768 - p) ^ 2 < 4 * 768 :=
  ⟨761, by norm_num, by norm_num, by norm_num⟩
private theorem exists_769 (he : Even 769) : ∃ p : ℕ, p.Prime ∧ p ≤ 769 ∧ (769 - p) ^ 2 < 4 * 769 :=
  absurd he (by decide)
private theorem exists_770 (he : Even 770) : ∃ p : ℕ, p.Prime ∧ p ≤ 770 ∧ (770 - p) ^ 2 < 4 * 770 :=
  ⟨769, by norm_num, by norm_num, by norm_num⟩
private theorem exists_771 (he : Even 771) : ∃ p : ℕ, p.Prime ∧ p ≤ 771 ∧ (771 - p) ^ 2 < 4 * 771 :=
  absurd he (by decide)
private theorem exists_772 (he : Even 772) : ∃ p : ℕ, p.Prime ∧ p ≤ 772 ∧ (772 - p) ^ 2 < 4 * 772 :=
  ⟨769, by norm_num, by norm_num, by norm_num⟩
private theorem exists_773 (he : Even 773) : ∃ p : ℕ, p.Prime ∧ p ≤ 773 ∧ (773 - p) ^ 2 < 4 * 773 :=
  absurd he (by decide)
private theorem exists_774 (he : Even 774) : ∃ p : ℕ, p.Prime ∧ p ≤ 774 ∧ (774 - p) ^ 2 < 4 * 774 :=
  ⟨773, by norm_num, by norm_num, by norm_num⟩
private theorem exists_775 (he : Even 775) : ∃ p : ℕ, p.Prime ∧ p ≤ 775 ∧ (775 - p) ^ 2 < 4 * 775 :=
  absurd he (by decide)
private theorem exists_776 (he : Even 776) : ∃ p : ℕ, p.Prime ∧ p ≤ 776 ∧ (776 - p) ^ 2 < 4 * 776 :=
  ⟨773, by norm_num, by norm_num, by norm_num⟩
private theorem exists_777 (he : Even 777) : ∃ p : ℕ, p.Prime ∧ p ≤ 777 ∧ (777 - p) ^ 2 < 4 * 777 :=
  absurd he (by decide)
private theorem exists_778 (he : Even 778) : ∃ p : ℕ, p.Prime ∧ p ≤ 778 ∧ (778 - p) ^ 2 < 4 * 778 :=
  ⟨773, by norm_num, by norm_num, by norm_num⟩
private theorem exists_779 (he : Even 779) : ∃ p : ℕ, p.Prime ∧ p ≤ 779 ∧ (779 - p) ^ 2 < 4 * 779 :=
  absurd he (by decide)
private theorem exists_780 (he : Even 780) : ∃ p : ℕ, p.Prime ∧ p ≤ 780 ∧ (780 - p) ^ 2 < 4 * 780 :=
  ⟨773, by norm_num, by norm_num, by norm_num⟩
private theorem exists_781 (he : Even 781) : ∃ p : ℕ, p.Prime ∧ p ≤ 781 ∧ (781 - p) ^ 2 < 4 * 781 :=
  absurd he (by decide)
private theorem exists_782 (he : Even 782) : ∃ p : ℕ, p.Prime ∧ p ≤ 782 ∧ (782 - p) ^ 2 < 4 * 782 :=
  ⟨773, by norm_num, by norm_num, by norm_num⟩
private theorem exists_783 (he : Even 783) : ∃ p : ℕ, p.Prime ∧ p ≤ 783 ∧ (783 - p) ^ 2 < 4 * 783 :=
  absurd he (by decide)
private theorem exists_784 (he : Even 784) : ∃ p : ℕ, p.Prime ∧ p ≤ 784 ∧ (784 - p) ^ 2 < 4 * 784 :=
  ⟨773, by norm_num, by norm_num, by norm_num⟩
private theorem exists_785 (he : Even 785) : ∃ p : ℕ, p.Prime ∧ p ≤ 785 ∧ (785 - p) ^ 2 < 4 * 785 :=
  absurd he (by decide)
private theorem exists_786 (he : Even 786) : ∃ p : ℕ, p.Prime ∧ p ≤ 786 ∧ (786 - p) ^ 2 < 4 * 786 :=
  ⟨773, by norm_num, by norm_num, by norm_num⟩
private theorem exists_787 (he : Even 787) : ∃ p : ℕ, p.Prime ∧ p ≤ 787 ∧ (787 - p) ^ 2 < 4 * 787 :=
  absurd he (by decide)
private theorem exists_788 (he : Even 788) : ∃ p : ℕ, p.Prime ∧ p ≤ 788 ∧ (788 - p) ^ 2 < 4 * 788 :=
  ⟨787, by norm_num, by norm_num, by norm_num⟩
private theorem exists_789 (he : Even 789) : ∃ p : ℕ, p.Prime ∧ p ≤ 789 ∧ (789 - p) ^ 2 < 4 * 789 :=
  absurd he (by decide)
private theorem exists_790 (he : Even 790) : ∃ p : ℕ, p.Prime ∧ p ≤ 790 ∧ (790 - p) ^ 2 < 4 * 790 :=
  ⟨787, by norm_num, by norm_num, by norm_num⟩
private theorem exists_791 (he : Even 791) : ∃ p : ℕ, p.Prime ∧ p ≤ 791 ∧ (791 - p) ^ 2 < 4 * 791 :=
  absurd he (by decide)
private theorem exists_792 (he : Even 792) : ∃ p : ℕ, p.Prime ∧ p ≤ 792 ∧ (792 - p) ^ 2 < 4 * 792 :=
  ⟨787, by norm_num, by norm_num, by norm_num⟩
private theorem exists_793 (he : Even 793) : ∃ p : ℕ, p.Prime ∧ p ≤ 793 ∧ (793 - p) ^ 2 < 4 * 793 :=
  absurd he (by decide)
private theorem exists_794 (he : Even 794) : ∃ p : ℕ, p.Prime ∧ p ≤ 794 ∧ (794 - p) ^ 2 < 4 * 794 :=
  ⟨787, by norm_num, by norm_num, by norm_num⟩
private theorem exists_795 (he : Even 795) : ∃ p : ℕ, p.Prime ∧ p ≤ 795 ∧ (795 - p) ^ 2 < 4 * 795 :=
  absurd he (by decide)
private theorem exists_796 (he : Even 796) : ∃ p : ℕ, p.Prime ∧ p ≤ 796 ∧ (796 - p) ^ 2 < 4 * 796 :=
  ⟨787, by norm_num, by norm_num, by norm_num⟩
private theorem exists_797 (he : Even 797) : ∃ p : ℕ, p.Prime ∧ p ≤ 797 ∧ (797 - p) ^ 2 < 4 * 797 :=
  absurd he (by decide)
private theorem exists_798 (he : Even 798) : ∃ p : ℕ, p.Prime ∧ p ≤ 798 ∧ (798 - p) ^ 2 < 4 * 798 :=
  ⟨797, by norm_num, by norm_num, by norm_num⟩
private theorem exists_799 (he : Even 799) : ∃ p : ℕ, p.Prime ∧ p ≤ 799 ∧ (799 - p) ^ 2 < 4 * 799 :=
  absurd he (by decide)
private theorem exists_800 (he : Even 800) : ∃ p : ℕ, p.Prime ∧ p ≤ 800 ∧ (800 - p) ^ 2 < 4 * 800 :=
  ⟨797, by norm_num, by norm_num, by norm_num⟩
private theorem exists_801 (he : Even 801) : ∃ p : ℕ, p.Prime ∧ p ≤ 801 ∧ (801 - p) ^ 2 < 4 * 801 :=
  absurd he (by decide)
private theorem exists_802 (he : Even 802) : ∃ p : ℕ, p.Prime ∧ p ≤ 802 ∧ (802 - p) ^ 2 < 4 * 802 :=
  ⟨797, by norm_num, by norm_num, by norm_num⟩
private theorem exists_803 (he : Even 803) : ∃ p : ℕ, p.Prime ∧ p ≤ 803 ∧ (803 - p) ^ 2 < 4 * 803 :=
  absurd he (by decide)
private theorem exists_804 (he : Even 804) : ∃ p : ℕ, p.Prime ∧ p ≤ 804 ∧ (804 - p) ^ 2 < 4 * 804 :=
  ⟨797, by norm_num, by norm_num, by norm_num⟩
private theorem exists_805 (he : Even 805) : ∃ p : ℕ, p.Prime ∧ p ≤ 805 ∧ (805 - p) ^ 2 < 4 * 805 :=
  absurd he (by decide)
private theorem exists_806 (he : Even 806) : ∃ p : ℕ, p.Prime ∧ p ≤ 806 ∧ (806 - p) ^ 2 < 4 * 806 :=
  ⟨797, by norm_num, by norm_num, by norm_num⟩
private theorem exists_807 (he : Even 807) : ∃ p : ℕ, p.Prime ∧ p ≤ 807 ∧ (807 - p) ^ 2 < 4 * 807 :=
  absurd he (by decide)
private theorem exists_808 (he : Even 808) : ∃ p : ℕ, p.Prime ∧ p ≤ 808 ∧ (808 - p) ^ 2 < 4 * 808 :=
  ⟨797, by norm_num, by norm_num, by norm_num⟩
private theorem exists_809 (he : Even 809) : ∃ p : ℕ, p.Prime ∧ p ≤ 809 ∧ (809 - p) ^ 2 < 4 * 809 :=
  absurd he (by decide)
private theorem exists_810 (he : Even 810) : ∃ p : ℕ, p.Prime ∧ p ≤ 810 ∧ (810 - p) ^ 2 < 4 * 810 :=
  ⟨809, by norm_num, by norm_num, by norm_num⟩
private theorem exists_811 (he : Even 811) : ∃ p : ℕ, p.Prime ∧ p ≤ 811 ∧ (811 - p) ^ 2 < 4 * 811 :=
  absurd he (by decide)
private theorem exists_812 (he : Even 812) : ∃ p : ℕ, p.Prime ∧ p ≤ 812 ∧ (812 - p) ^ 2 < 4 * 812 :=
  ⟨811, by norm_num, by norm_num, by norm_num⟩
private theorem exists_813 (he : Even 813) : ∃ p : ℕ, p.Prime ∧ p ≤ 813 ∧ (813 - p) ^ 2 < 4 * 813 :=
  absurd he (by decide)
private theorem exists_814 (he : Even 814) : ∃ p : ℕ, p.Prime ∧ p ≤ 814 ∧ (814 - p) ^ 2 < 4 * 814 :=
  ⟨811, by norm_num, by norm_num, by norm_num⟩
private theorem exists_815 (he : Even 815) : ∃ p : ℕ, p.Prime ∧ p ≤ 815 ∧ (815 - p) ^ 2 < 4 * 815 :=
  absurd he (by decide)
private theorem exists_816 (he : Even 816) : ∃ p : ℕ, p.Prime ∧ p ≤ 816 ∧ (816 - p) ^ 2 < 4 * 816 :=
  ⟨811, by norm_num, by norm_num, by norm_num⟩
private theorem exists_817 (he : Even 817) : ∃ p : ℕ, p.Prime ∧ p ≤ 817 ∧ (817 - p) ^ 2 < 4 * 817 :=
  absurd he (by decide)
private theorem exists_818 (he : Even 818) : ∃ p : ℕ, p.Prime ∧ p ≤ 818 ∧ (818 - p) ^ 2 < 4 * 818 :=
  ⟨811, by norm_num, by norm_num, by norm_num⟩
private theorem exists_819 (he : Even 819) : ∃ p : ℕ, p.Prime ∧ p ≤ 819 ∧ (819 - p) ^ 2 < 4 * 819 :=
  absurd he (by decide)
private theorem exists_820 (he : Even 820) : ∃ p : ℕ, p.Prime ∧ p ≤ 820 ∧ (820 - p) ^ 2 < 4 * 820 :=
  ⟨811, by norm_num, by norm_num, by norm_num⟩
private theorem exists_821 (he : Even 821) : ∃ p : ℕ, p.Prime ∧ p ≤ 821 ∧ (821 - p) ^ 2 < 4 * 821 :=
  absurd he (by decide)
private theorem exists_822 (he : Even 822) : ∃ p : ℕ, p.Prime ∧ p ≤ 822 ∧ (822 - p) ^ 2 < 4 * 822 :=
  ⟨821, by norm_num, by norm_num, by norm_num⟩
private theorem exists_823 (he : Even 823) : ∃ p : ℕ, p.Prime ∧ p ≤ 823 ∧ (823 - p) ^ 2 < 4 * 823 :=
  absurd he (by decide)
private theorem exists_824 (he : Even 824) : ∃ p : ℕ, p.Prime ∧ p ≤ 824 ∧ (824 - p) ^ 2 < 4 * 824 :=
  ⟨823, by norm_num, by norm_num, by norm_num⟩
private theorem exists_825 (he : Even 825) : ∃ p : ℕ, p.Prime ∧ p ≤ 825 ∧ (825 - p) ^ 2 < 4 * 825 :=
  absurd he (by decide)
private theorem exists_826 (he : Even 826) : ∃ p : ℕ, p.Prime ∧ p ≤ 826 ∧ (826 - p) ^ 2 < 4 * 826 :=
  ⟨823, by norm_num, by norm_num, by norm_num⟩
private theorem exists_827 (he : Even 827) : ∃ p : ℕ, p.Prime ∧ p ≤ 827 ∧ (827 - p) ^ 2 < 4 * 827 :=
  absurd he (by decide)
private theorem exists_828 (he : Even 828) : ∃ p : ℕ, p.Prime ∧ p ≤ 828 ∧ (828 - p) ^ 2 < 4 * 828 :=
  ⟨827, by norm_num, by norm_num, by norm_num⟩
private theorem exists_829 (he : Even 829) : ∃ p : ℕ, p.Prime ∧ p ≤ 829 ∧ (829 - p) ^ 2 < 4 * 829 :=
  absurd he (by decide)
private theorem exists_830 (he : Even 830) : ∃ p : ℕ, p.Prime ∧ p ≤ 830 ∧ (830 - p) ^ 2 < 4 * 830 :=
  ⟨829, by norm_num, by norm_num, by norm_num⟩
private theorem exists_831 (he : Even 831) : ∃ p : ℕ, p.Prime ∧ p ≤ 831 ∧ (831 - p) ^ 2 < 4 * 831 :=
  absurd he (by decide)
private theorem exists_832 (he : Even 832) : ∃ p : ℕ, p.Prime ∧ p ≤ 832 ∧ (832 - p) ^ 2 < 4 * 832 :=
  ⟨829, by norm_num, by norm_num, by norm_num⟩
private theorem exists_833 (he : Even 833) : ∃ p : ℕ, p.Prime ∧ p ≤ 833 ∧ (833 - p) ^ 2 < 4 * 833 :=
  absurd he (by decide)
private theorem exists_834 (he : Even 834) : ∃ p : ℕ, p.Prime ∧ p ≤ 834 ∧ (834 - p) ^ 2 < 4 * 834 :=
  ⟨829, by norm_num, by norm_num, by norm_num⟩
private theorem exists_835 (he : Even 835) : ∃ p : ℕ, p.Prime ∧ p ≤ 835 ∧ (835 - p) ^ 2 < 4 * 835 :=
  absurd he (by decide)
private theorem exists_836 (he : Even 836) : ∃ p : ℕ, p.Prime ∧ p ≤ 836 ∧ (836 - p) ^ 2 < 4 * 836 :=
  ⟨829, by norm_num, by norm_num, by norm_num⟩
private theorem exists_837 (he : Even 837) : ∃ p : ℕ, p.Prime ∧ p ≤ 837 ∧ (837 - p) ^ 2 < 4 * 837 :=
  absurd he (by decide)
private theorem exists_838 (he : Even 838) : ∃ p : ℕ, p.Prime ∧ p ≤ 838 ∧ (838 - p) ^ 2 < 4 * 838 :=
  ⟨829, by norm_num, by norm_num, by norm_num⟩
private theorem exists_839 (he : Even 839) : ∃ p : ℕ, p.Prime ∧ p ≤ 839 ∧ (839 - p) ^ 2 < 4 * 839 :=
  absurd he (by decide)
private theorem exists_840 (he : Even 840) : ∃ p : ℕ, p.Prime ∧ p ≤ 840 ∧ (840 - p) ^ 2 < 4 * 840 :=
  ⟨839, by norm_num, by norm_num, by norm_num⟩
private theorem exists_841 (he : Even 841) : ∃ p : ℕ, p.Prime ∧ p ≤ 841 ∧ (841 - p) ^ 2 < 4 * 841 :=
  absurd he (by decide)
private theorem exists_842 (he : Even 842) : ∃ p : ℕ, p.Prime ∧ p ≤ 842 ∧ (842 - p) ^ 2 < 4 * 842 :=
  ⟨839, by norm_num, by norm_num, by norm_num⟩
private theorem exists_843 (he : Even 843) : ∃ p : ℕ, p.Prime ∧ p ≤ 843 ∧ (843 - p) ^ 2 < 4 * 843 :=
  absurd he (by decide)
private theorem exists_844 (he : Even 844) : ∃ p : ℕ, p.Prime ∧ p ≤ 844 ∧ (844 - p) ^ 2 < 4 * 844 :=
  ⟨839, by norm_num, by norm_num, by norm_num⟩
private theorem exists_845 (he : Even 845) : ∃ p : ℕ, p.Prime ∧ p ≤ 845 ∧ (845 - p) ^ 2 < 4 * 845 :=
  absurd he (by decide)
private theorem exists_846 (he : Even 846) : ∃ p : ℕ, p.Prime ∧ p ≤ 846 ∧ (846 - p) ^ 2 < 4 * 846 :=
  ⟨839, by norm_num, by norm_num, by norm_num⟩
private theorem exists_847 (he : Even 847) : ∃ p : ℕ, p.Prime ∧ p ≤ 847 ∧ (847 - p) ^ 2 < 4 * 847 :=
  absurd he (by decide)
private theorem exists_848 (he : Even 848) : ∃ p : ℕ, p.Prime ∧ p ≤ 848 ∧ (848 - p) ^ 2 < 4 * 848 :=
  ⟨839, by norm_num, by norm_num, by norm_num⟩
private theorem exists_849 (he : Even 849) : ∃ p : ℕ, p.Prime ∧ p ≤ 849 ∧ (849 - p) ^ 2 < 4 * 849 :=
  absurd he (by decide)
private theorem exists_850 (he : Even 850) : ∃ p : ℕ, p.Prime ∧ p ≤ 850 ∧ (850 - p) ^ 2 < 4 * 850 :=
  ⟨839, by norm_num, by norm_num, by norm_num⟩
private theorem exists_851 (he : Even 851) : ∃ p : ℕ, p.Prime ∧ p ≤ 851 ∧ (851 - p) ^ 2 < 4 * 851 :=
  absurd he (by decide)
private theorem exists_852 (he : Even 852) : ∃ p : ℕ, p.Prime ∧ p ≤ 852 ∧ (852 - p) ^ 2 < 4 * 852 :=
  ⟨839, by norm_num, by norm_num, by norm_num⟩
private theorem exists_853 (he : Even 853) : ∃ p : ℕ, p.Prime ∧ p ≤ 853 ∧ (853 - p) ^ 2 < 4 * 853 :=
  absurd he (by decide)
private theorem exists_854 (he : Even 854) : ∃ p : ℕ, p.Prime ∧ p ≤ 854 ∧ (854 - p) ^ 2 < 4 * 854 :=
  ⟨853, by norm_num, by norm_num, by norm_num⟩
private theorem exists_855 (he : Even 855) : ∃ p : ℕ, p.Prime ∧ p ≤ 855 ∧ (855 - p) ^ 2 < 4 * 855 :=
  absurd he (by decide)
private theorem exists_856 (he : Even 856) : ∃ p : ℕ, p.Prime ∧ p ≤ 856 ∧ (856 - p) ^ 2 < 4 * 856 :=
  ⟨853, by norm_num, by norm_num, by norm_num⟩
private theorem exists_857 (he : Even 857) : ∃ p : ℕ, p.Prime ∧ p ≤ 857 ∧ (857 - p) ^ 2 < 4 * 857 :=
  absurd he (by decide)
private theorem exists_858 (he : Even 858) : ∃ p : ℕ, p.Prime ∧ p ≤ 858 ∧ (858 - p) ^ 2 < 4 * 858 :=
  ⟨857, by norm_num, by norm_num, by norm_num⟩
private theorem exists_859 (he : Even 859) : ∃ p : ℕ, p.Prime ∧ p ≤ 859 ∧ (859 - p) ^ 2 < 4 * 859 :=
  absurd he (by decide)
private theorem exists_860 (he : Even 860) : ∃ p : ℕ, p.Prime ∧ p ≤ 860 ∧ (860 - p) ^ 2 < 4 * 860 :=
  ⟨859, by norm_num, by norm_num, by norm_num⟩
private theorem exists_861 (he : Even 861) : ∃ p : ℕ, p.Prime ∧ p ≤ 861 ∧ (861 - p) ^ 2 < 4 * 861 :=
  absurd he (by decide)
private theorem exists_862 (he : Even 862) : ∃ p : ℕ, p.Prime ∧ p ≤ 862 ∧ (862 - p) ^ 2 < 4 * 862 :=
  ⟨859, by norm_num, by norm_num, by norm_num⟩
private theorem exists_863 (he : Even 863) : ∃ p : ℕ, p.Prime ∧ p ≤ 863 ∧ (863 - p) ^ 2 < 4 * 863 :=
  absurd he (by decide)
private theorem exists_864 (he : Even 864) : ∃ p : ℕ, p.Prime ∧ p ≤ 864 ∧ (864 - p) ^ 2 < 4 * 864 :=
  ⟨863, by norm_num, by norm_num, by norm_num⟩
private theorem exists_865 (he : Even 865) : ∃ p : ℕ, p.Prime ∧ p ≤ 865 ∧ (865 - p) ^ 2 < 4 * 865 :=
  absurd he (by decide)
private theorem exists_866 (he : Even 866) : ∃ p : ℕ, p.Prime ∧ p ≤ 866 ∧ (866 - p) ^ 2 < 4 * 866 :=
  ⟨863, by norm_num, by norm_num, by norm_num⟩
private theorem exists_867 (he : Even 867) : ∃ p : ℕ, p.Prime ∧ p ≤ 867 ∧ (867 - p) ^ 2 < 4 * 867 :=
  absurd he (by decide)
private theorem exists_868 (he : Even 868) : ∃ p : ℕ, p.Prime ∧ p ≤ 868 ∧ (868 - p) ^ 2 < 4 * 868 :=
  ⟨863, by norm_num, by norm_num, by norm_num⟩
private theorem exists_869 (he : Even 869) : ∃ p : ℕ, p.Prime ∧ p ≤ 869 ∧ (869 - p) ^ 2 < 4 * 869 :=
  absurd he (by decide)
private theorem exists_870 (he : Even 870) : ∃ p : ℕ, p.Prime ∧ p ≤ 870 ∧ (870 - p) ^ 2 < 4 * 870 :=
  ⟨863, by norm_num, by norm_num, by norm_num⟩
private theorem exists_871 (he : Even 871) : ∃ p : ℕ, p.Prime ∧ p ≤ 871 ∧ (871 - p) ^ 2 < 4 * 871 :=
  absurd he (by decide)
private theorem exists_872 (he : Even 872) : ∃ p : ℕ, p.Prime ∧ p ≤ 872 ∧ (872 - p) ^ 2 < 4 * 872 :=
  ⟨863, by norm_num, by norm_num, by norm_num⟩
private theorem exists_873 (he : Even 873) : ∃ p : ℕ, p.Prime ∧ p ≤ 873 ∧ (873 - p) ^ 2 < 4 * 873 :=
  absurd he (by decide)
private theorem exists_874 (he : Even 874) : ∃ p : ℕ, p.Prime ∧ p ≤ 874 ∧ (874 - p) ^ 2 < 4 * 874 :=
  ⟨863, by norm_num, by norm_num, by norm_num⟩
private theorem exists_875 (he : Even 875) : ∃ p : ℕ, p.Prime ∧ p ≤ 875 ∧ (875 - p) ^ 2 < 4 * 875 :=
  absurd he (by decide)
private theorem exists_876 (he : Even 876) : ∃ p : ℕ, p.Prime ∧ p ≤ 876 ∧ (876 - p) ^ 2 < 4 * 876 :=
  ⟨863, by norm_num, by norm_num, by norm_num⟩
private theorem exists_877 (he : Even 877) : ∃ p : ℕ, p.Prime ∧ p ≤ 877 ∧ (877 - p) ^ 2 < 4 * 877 :=
  absurd he (by decide)
private theorem exists_878 (he : Even 878) : ∃ p : ℕ, p.Prime ∧ p ≤ 878 ∧ (878 - p) ^ 2 < 4 * 878 :=
  ⟨877, by norm_num, by norm_num, by norm_num⟩
private theorem exists_879 (he : Even 879) : ∃ p : ℕ, p.Prime ∧ p ≤ 879 ∧ (879 - p) ^ 2 < 4 * 879 :=
  absurd he (by decide)
private theorem exists_880 (he : Even 880) : ∃ p : ℕ, p.Prime ∧ p ≤ 880 ∧ (880 - p) ^ 2 < 4 * 880 :=
  ⟨877, by norm_num, by norm_num, by norm_num⟩
private theorem exists_881 (he : Even 881) : ∃ p : ℕ, p.Prime ∧ p ≤ 881 ∧ (881 - p) ^ 2 < 4 * 881 :=
  absurd he (by decide)
private theorem exists_882 (he : Even 882) : ∃ p : ℕ, p.Prime ∧ p ≤ 882 ∧ (882 - p) ^ 2 < 4 * 882 :=
  ⟨881, by norm_num, by norm_num, by norm_num⟩
private theorem exists_883 (he : Even 883) : ∃ p : ℕ, p.Prime ∧ p ≤ 883 ∧ (883 - p) ^ 2 < 4 * 883 :=
  absurd he (by decide)
private theorem exists_884 (he : Even 884) : ∃ p : ℕ, p.Prime ∧ p ≤ 884 ∧ (884 - p) ^ 2 < 4 * 884 :=
  ⟨883, by norm_num, by norm_num, by norm_num⟩
private theorem exists_885 (he : Even 885) : ∃ p : ℕ, p.Prime ∧ p ≤ 885 ∧ (885 - p) ^ 2 < 4 * 885 :=
  absurd he (by decide)
private theorem exists_886 (he : Even 886) : ∃ p : ℕ, p.Prime ∧ p ≤ 886 ∧ (886 - p) ^ 2 < 4 * 886 :=
  ⟨883, by norm_num, by norm_num, by norm_num⟩
private theorem exists_887 (he : Even 887) : ∃ p : ℕ, p.Prime ∧ p ≤ 887 ∧ (887 - p) ^ 2 < 4 * 887 :=
  absurd he (by decide)
private theorem exists_888 (he : Even 888) : ∃ p : ℕ, p.Prime ∧ p ≤ 888 ∧ (888 - p) ^ 2 < 4 * 888 :=
  ⟨887, by norm_num, by norm_num, by norm_num⟩
private theorem exists_889 (he : Even 889) : ∃ p : ℕ, p.Prime ∧ p ≤ 889 ∧ (889 - p) ^ 2 < 4 * 889 :=
  absurd he (by decide)
private theorem exists_890 (he : Even 890) : ∃ p : ℕ, p.Prime ∧ p ≤ 890 ∧ (890 - p) ^ 2 < 4 * 890 :=
  ⟨887, by norm_num, by norm_num, by norm_num⟩
private theorem exists_891 (he : Even 891) : ∃ p : ℕ, p.Prime ∧ p ≤ 891 ∧ (891 - p) ^ 2 < 4 * 891 :=
  absurd he (by decide)
private theorem exists_892 (he : Even 892) : ∃ p : ℕ, p.Prime ∧ p ≤ 892 ∧ (892 - p) ^ 2 < 4 * 892 :=
  ⟨887, by norm_num, by norm_num, by norm_num⟩
private theorem exists_893 (he : Even 893) : ∃ p : ℕ, p.Prime ∧ p ≤ 893 ∧ (893 - p) ^ 2 < 4 * 893 :=
  absurd he (by decide)
private theorem exists_894 (he : Even 894) : ∃ p : ℕ, p.Prime ∧ p ≤ 894 ∧ (894 - p) ^ 2 < 4 * 894 :=
  ⟨887, by norm_num, by norm_num, by norm_num⟩
private theorem exists_895 (he : Even 895) : ∃ p : ℕ, p.Prime ∧ p ≤ 895 ∧ (895 - p) ^ 2 < 4 * 895 :=
  absurd he (by decide)
private theorem exists_896 (he : Even 896) : ∃ p : ℕ, p.Prime ∧ p ≤ 896 ∧ (896 - p) ^ 2 < 4 * 896 :=
  ⟨887, by norm_num, by norm_num, by norm_num⟩
private theorem exists_897 (he : Even 897) : ∃ p : ℕ, p.Prime ∧ p ≤ 897 ∧ (897 - p) ^ 2 < 4 * 897 :=
  absurd he (by decide)
private theorem exists_898 (he : Even 898) : ∃ p : ℕ, p.Prime ∧ p ≤ 898 ∧ (898 - p) ^ 2 < 4 * 898 :=
  ⟨887, by norm_num, by norm_num, by norm_num⟩
private theorem exists_899 (he : Even 899) : ∃ p : ℕ, p.Prime ∧ p ≤ 899 ∧ (899 - p) ^ 2 < 4 * 899 :=
  absurd he (by decide)
private theorem exists_900 (he : Even 900) : ∃ p : ℕ, p.Prime ∧ p ≤ 900 ∧ (900 - p) ^ 2 < 4 * 900 :=
  ⟨887, by norm_num, by norm_num, by norm_num⟩
private theorem exists_901 (he : Even 901) : ∃ p : ℕ, p.Prime ∧ p ≤ 901 ∧ (901 - p) ^ 2 < 4 * 901 :=
  absurd he (by decide)
private theorem exists_902 (he : Even 902) : ∃ p : ℕ, p.Prime ∧ p ≤ 902 ∧ (902 - p) ^ 2 < 4 * 902 :=
  ⟨887, by norm_num, by norm_num, by norm_num⟩
private theorem exists_903 (he : Even 903) : ∃ p : ℕ, p.Prime ∧ p ≤ 903 ∧ (903 - p) ^ 2 < 4 * 903 :=
  absurd he (by decide)

private theorem block_754_778 (n : ℕ) (hlo : 754 ≤ n) (hhi : n ≤ 778) (h0 : Even n) :
    ∃ p : ℕ, p.Prime ∧ p ≤ n ∧ (n - p) ^ 2 < 4 * n := by
  interval_cases n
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
  · exact exists_776 h0
  · exact exists_777 h0
  · exact exists_778 h0
private theorem block_779_803 (n : ℕ) (hlo : 779 ≤ n) (hhi : n ≤ 803) (h0 : Even n) :
    ∃ p : ℕ, p.Prime ∧ p ≤ n ∧ (n - p) ^ 2 < 4 * n := by
  interval_cases n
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
  · exact exists_801 h0
  · exact exists_802 h0
  · exact exists_803 h0
private theorem block_804_828 (n : ℕ) (hlo : 804 ≤ n) (hhi : n ≤ 828) (h0 : Even n) :
    ∃ p : ℕ, p.Prime ∧ p ≤ n ∧ (n - p) ^ 2 < 4 * n := by
  interval_cases n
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
  · exact exists_826 h0
  · exact exists_827 h0
  · exact exists_828 h0
private theorem block_829_853 (n : ℕ) (hlo : 829 ≤ n) (hhi : n ≤ 853) (h0 : Even n) :
    ∃ p : ℕ, p.Prime ∧ p ≤ n ∧ (n - p) ^ 2 < 4 * n := by
  interval_cases n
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
  · exact exists_851 h0
  · exact exists_852 h0
  · exact exists_853 h0
private theorem block_854_878 (n : ℕ) (hlo : 854 ≤ n) (hhi : n ≤ 878) (h0 : Even n) :
    ∃ p : ℕ, p.Prime ∧ p ≤ n ∧ (n - p) ^ 2 < 4 * n := by
  interval_cases n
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
  · exact exists_876 h0
  · exact exists_877 h0
  · exact exists_878 h0
private theorem block_879_903 (n : ℕ) (hlo : 879 ≤ n) (hhi : n ≤ 903) (h0 : Even n) :
    ∃ p : ℕ, p.Prime ∧ p ≤ n ∧ (n - p) ^ 2 < 4 * n := by
  interval_cases n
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
  · exact exists_901 h0
  · exact exists_902 h0
  · exact exists_903 h0

private theorem of_range (n : ℕ) (hlo : 754 ≤ n) (hN : n ≤ 903) (h0 : Even n) :
    ∃ p : ℕ, p.Prime ∧ p ≤ n ∧ (n - p) ^ 2 < 4 * n := by
  rcases Nat.lt_or_ge n 779 with h779 | h779
  · exact block_754_778 n hlo (Nat.lt_succ_iff.mp h779) h0
  rcases Nat.lt_or_ge n 804 with h804 | h804
  · exact block_779_803 n h779 (Nat.lt_succ_iff.mp h804) h0
  rcases Nat.lt_or_ge n 829 with h829 | h829
  · exact block_804_828 n h804 (Nat.lt_succ_iff.mp h829) h0
  rcases Nat.lt_or_ge n 854 with h854 | h854
  · exact block_829_853 n h829 (Nat.lt_succ_iff.mp h854) h0
  rcases Nat.lt_or_ge n 879 with h879 | h879
  · exact block_854_878 n h854 (Nat.lt_succ_iff.mp h879) h0
  exact block_879_903 n h879 hN h0

def H1 : Prop := ∀ n : ℕ, 753 < n → n ≤ 903 → Even n → ∃ p : ℕ, p.Prime ∧ p ≤ n ∧ (n - p) ^ 2 < 4 * n

def H2 : Prop := ∀ n : ℕ, 903 < n → Even n → ∃ p : ℕ, p.Prime ∧ p ≤ n ∧ (n - p) ^ 2 < 4 * n

theorem H1_holds : H1 := by
  intro n hlo hhi h0
  have hl : 754 ≤ n := by omega
  exact of_range n hl hhi h0

theorem main : H1 → H2 → OMA.R_oeis_a189025_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 n hlo a0
  by_cases hle : n ≤ 903
  · exact h1 n hlo hle a0
  · exact h2 n (by omega) a0

end OMA.R_oeis_a189025_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

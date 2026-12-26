import OMAReductions.R_oeis_a306513_R1_H2_R2_H1_R1_H2_R1_H2_R1
import Mathlib

/-! Threshold split for H2 of oeis-a306513.R1.H2.R2.H1.R1.H2.R1.H2.R1 at n = 950 (cases in [801, 950]). -/

namespace OMA.R_oeis_a306513_R1_H2_R2_H1_R1_H2_R1_H2_R1_H2_R1

private theorem exists_801 (ho : Odd 801) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 801 + 2 :=
  ⟨3, 1601, by norm_num, by norm_num, by norm_num⟩
private theorem exists_802 (ho : Odd 802) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 802 + 2 :=
  absurd ho (by decide)
private theorem exists_803 (ho : Odd 803) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 803 + 2 :=
  ⟨7, 1601, by norm_num, by norm_num, by norm_num⟩
private theorem exists_804 (ho : Odd 804) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 804 + 2 :=
  absurd ho (by decide)
private theorem exists_805 (ho : Odd 805) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 805 + 2 :=
  ⟨3, 1609, by norm_num, by norm_num, by norm_num⟩
private theorem exists_806 (ho : Odd 806) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 806 + 2 :=
  absurd ho (by decide)
private theorem exists_807 (ho : Odd 807) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 807 + 2 :=
  ⟨3, 1613, by norm_num, by norm_num, by norm_num⟩
private theorem exists_808 (ho : Odd 808) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 808 + 2 :=
  absurd ho (by decide)
private theorem exists_809 (ho : Odd 809) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 809 + 2 :=
  ⟨7, 1613, by norm_num, by norm_num, by norm_num⟩
private theorem exists_810 (ho : Odd 810) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 810 + 2 :=
  absurd ho (by decide)
private theorem exists_811 (ho : Odd 811) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 811 + 2 :=
  ⟨3, 1621, by norm_num, by norm_num, by norm_num⟩
private theorem exists_812 (ho : Odd 812) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 812 + 2 :=
  absurd ho (by decide)
private theorem exists_813 (ho : Odd 813) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 813 + 2 :=
  ⟨7, 1621, by norm_num, by norm_num, by norm_num⟩
private theorem exists_814 (ho : Odd 814) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 814 + 2 :=
  absurd ho (by decide)
private theorem exists_815 (ho : Odd 815) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 815 + 2 :=
  ⟨5, 1627, by norm_num, by norm_num, by norm_num⟩
private theorem exists_816 (ho : Odd 816) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 816 + 2 :=
  absurd ho (by decide)
private theorem exists_817 (ho : Odd 817) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 817 + 2 :=
  ⟨17, 1619, by norm_num, by norm_num, by norm_num⟩
private theorem exists_818 (ho : Odd 818) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 818 + 2 :=
  absurd ho (by decide)
private theorem exists_819 (ho : Odd 819) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 819 + 2 :=
  ⟨3, 1637, by norm_num, by norm_num, by norm_num⟩
private theorem exists_820 (ho : Odd 820) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 820 + 2 :=
  absurd ho (by decide)
private theorem exists_821 (ho : Odd 821) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 821 + 2 :=
  ⟨7, 1637, by norm_num, by norm_num, by norm_num⟩
private theorem exists_822 (ho : Odd 822) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 822 + 2 :=
  absurd ho (by decide)
private theorem exists_823 (ho : Odd 823) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 823 + 2 :=
  ⟨11, 1637, by norm_num, by norm_num, by norm_num⟩
private theorem exists_824 (ho : Odd 824) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 824 + 2 :=
  absurd ho (by decide)
private theorem exists_825 (ho : Odd 825) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 825 + 2 :=
  ⟨31, 1621, by norm_num, by norm_num, by norm_num⟩
private theorem exists_826 (ho : Odd 826) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 826 + 2 :=
  absurd ho (by decide)
private theorem exists_827 (ho : Odd 827) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 827 + 2 :=
  ⟨19, 1637, by norm_num, by norm_num, by norm_num⟩
private theorem exists_828 (ho : Odd 828) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 828 + 2 :=
  absurd ho (by decide)
private theorem exists_829 (ho : Odd 829) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 829 + 2 :=
  ⟨3, 1657, by norm_num, by norm_num, by norm_num⟩
private theorem exists_830 (ho : Odd 830) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 830 + 2 :=
  absurd ho (by decide)
private theorem exists_831 (ho : Odd 831) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 831 + 2 :=
  ⟨7, 1657, by norm_num, by norm_num, by norm_num⟩
private theorem exists_832 (ho : Odd 832) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 832 + 2 :=
  absurd ho (by decide)
private theorem exists_833 (ho : Odd 833) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 833 + 2 :=
  ⟨5, 1663, by norm_num, by norm_num, by norm_num⟩
private theorem exists_834 (ho : Odd 834) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 834 + 2 :=
  absurd ho (by decide)
private theorem exists_835 (ho : Odd 835) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 835 + 2 :=
  ⟨3, 1669, by norm_num, by norm_num, by norm_num⟩
private theorem exists_836 (ho : Odd 836) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 836 + 2 :=
  absurd ho (by decide)
private theorem exists_837 (ho : Odd 837) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 837 + 2 :=
  ⟨7, 1669, by norm_num, by norm_num, by norm_num⟩
private theorem exists_838 (ho : Odd 838) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 838 + 2 :=
  absurd ho (by decide)
private theorem exists_839 (ho : Odd 839) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 839 + 2 :=
  ⟨11, 1669, by norm_num, by norm_num, by norm_num⟩
private theorem exists_840 (ho : Odd 840) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 840 + 2 :=
  absurd ho (by decide)
private theorem exists_841 (ho : Odd 841) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 841 + 2 :=
  ⟨17, 1667, by norm_num, by norm_num, by norm_num⟩
private theorem exists_842 (ho : Odd 842) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 842 + 2 :=
  absurd ho (by decide)
private theorem exists_843 (ho : Odd 843) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 843 + 2 :=
  ⟨19, 1669, by norm_num, by norm_num, by norm_num⟩
private theorem exists_844 (ho : Odd 844) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 844 + 2 :=
  absurd ho (by decide)
private theorem exists_845 (ho : Odd 845) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 845 + 2 :=
  ⟨23, 1669, by norm_num, by norm_num, by norm_num⟩
private theorem exists_846 (ho : Odd 846) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 846 + 2 :=
  absurd ho (by decide)
private theorem exists_847 (ho : Odd 847) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 847 + 2 :=
  ⟨3, 1693, by norm_num, by norm_num, by norm_num⟩
private theorem exists_848 (ho : Odd 848) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 848 + 2 :=
  absurd ho (by decide)
private theorem exists_849 (ho : Odd 849) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 849 + 2 :=
  ⟨3, 1697, by norm_num, by norm_num, by norm_num⟩
private theorem exists_850 (ho : Odd 850) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 850 + 2 :=
  absurd ho (by decide)
private theorem exists_851 (ho : Odd 851) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 851 + 2 :=
  ⟨5, 1699, by norm_num, by norm_num, by norm_num⟩
private theorem exists_852 (ho : Odd 852) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 852 + 2 :=
  absurd ho (by decide)
private theorem exists_853 (ho : Odd 853) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 853 + 2 :=
  ⟨11, 1697, by norm_num, by norm_num, by norm_num⟩
private theorem exists_854 (ho : Odd 854) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 854 + 2 :=
  absurd ho (by decide)
private theorem exists_855 (ho : Odd 855) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 855 + 2 :=
  ⟨3, 1709, by norm_num, by norm_num, by norm_num⟩
private theorem exists_856 (ho : Odd 856) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 856 + 2 :=
  absurd ho (by decide)
private theorem exists_857 (ho : Odd 857) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 857 + 2 :=
  ⟨7, 1709, by norm_num, by norm_num, by norm_num⟩
private theorem exists_858 (ho : Odd 858) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 858 + 2 :=
  absurd ho (by decide)
private theorem exists_859 (ho : Odd 859) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 859 + 2 :=
  ⟨11, 1709, by norm_num, by norm_num, by norm_num⟩
private theorem exists_860 (ho : Odd 860) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 860 + 2 :=
  absurd ho (by decide)
private theorem exists_861 (ho : Odd 861) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 861 + 2 :=
  ⟨3, 1721, by norm_num, by norm_num, by norm_num⟩
private theorem exists_862 (ho : Odd 862) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 862 + 2 :=
  absurd ho (by decide)
private theorem exists_863 (ho : Odd 863) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 863 + 2 :=
  ⟨5, 1723, by norm_num, by norm_num, by norm_num⟩
private theorem exists_864 (ho : Odd 864) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 864 + 2 :=
  absurd ho (by decide)
private theorem exists_865 (ho : Odd 865) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 865 + 2 :=
  ⟨11, 1721, by norm_num, by norm_num, by norm_num⟩
private theorem exists_866 (ho : Odd 866) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 866 + 2 :=
  absurd ho (by decide)
private theorem exists_867 (ho : Odd 867) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 867 + 2 :=
  ⟨3, 1733, by norm_num, by norm_num, by norm_num⟩
private theorem exists_868 (ho : Odd 868) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 868 + 2 :=
  absurd ho (by decide)
private theorem exists_869 (ho : Odd 869) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 869 + 2 :=
  ⟨7, 1733, by norm_num, by norm_num, by norm_num⟩
private theorem exists_870 (ho : Odd 870) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 870 + 2 :=
  absurd ho (by decide)
private theorem exists_871 (ho : Odd 871) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 871 + 2 :=
  ⟨3, 1741, by norm_num, by norm_num, by norm_num⟩
private theorem exists_872 (ho : Odd 872) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 872 + 2 :=
  absurd ho (by decide)
private theorem exists_873 (ho : Odd 873) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 873 + 2 :=
  ⟨7, 1741, by norm_num, by norm_num, by norm_num⟩
private theorem exists_874 (ho : Odd 874) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 874 + 2 :=
  absurd ho (by decide)
private theorem exists_875 (ho : Odd 875) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 875 + 2 :=
  ⟨5, 1747, by norm_num, by norm_num, by norm_num⟩
private theorem exists_876 (ho : Odd 876) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 876 + 2 :=
  absurd ho (by decide)
private theorem exists_877 (ho : Odd 877) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 877 + 2 :=
  ⟨3, 1753, by norm_num, by norm_num, by norm_num⟩
private theorem exists_878 (ho : Odd 878) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 878 + 2 :=
  absurd ho (by decide)
private theorem exists_879 (ho : Odd 879) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 879 + 2 :=
  ⟨7, 1753, by norm_num, by norm_num, by norm_num⟩
private theorem exists_880 (ho : Odd 880) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 880 + 2 :=
  absurd ho (by decide)
private theorem exists_881 (ho : Odd 881) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 881 + 2 :=
  ⟨5, 1759, by norm_num, by norm_num, by norm_num⟩
private theorem exists_882 (ho : Odd 882) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 882 + 2 :=
  absurd ho (by decide)
private theorem exists_883 (ho : Odd 883) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 883 + 2 :=
  ⟨47, 1721, by norm_num, by norm_num, by norm_num⟩
private theorem exists_884 (ho : Odd 884) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 884 + 2 :=
  absurd ho (by decide)
private theorem exists_885 (ho : Odd 885) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 885 + 2 :=
  ⟨13, 1759, by norm_num, by norm_num, by norm_num⟩
private theorem exists_886 (ho : Odd 886) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 886 + 2 :=
  absurd ho (by decide)
private theorem exists_887 (ho : Odd 887) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 887 + 2 :=
  ⟨17, 1759, by norm_num, by norm_num, by norm_num⟩
private theorem exists_888 (ho : Odd 888) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 888 + 2 :=
  absurd ho (by decide)
private theorem exists_889 (ho : Odd 889) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 889 + 2 :=
  ⟨3, 1777, by norm_num, by norm_num, by norm_num⟩
private theorem exists_890 (ho : Odd 890) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 890 + 2 :=
  absurd ho (by decide)
private theorem exists_891 (ho : Odd 891) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 891 + 2 :=
  ⟨7, 1777, by norm_num, by norm_num, by norm_num⟩
private theorem exists_892 (ho : Odd 892) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 892 + 2 :=
  absurd ho (by decide)
private theorem exists_893 (ho : Odd 893) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 893 + 2 :=
  ⟨5, 1783, by norm_num, by norm_num, by norm_num⟩
private theorem exists_894 (ho : Odd 894) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 894 + 2 :=
  absurd ho (by decide)
private theorem exists_895 (ho : Odd 895) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 895 + 2 :=
  ⟨3, 1789, by norm_num, by norm_num, by norm_num⟩
private theorem exists_896 (ho : Odd 896) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 896 + 2 :=
  absurd ho (by decide)
private theorem exists_897 (ho : Odd 897) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 897 + 2 :=
  ⟨7, 1789, by norm_num, by norm_num, by norm_num⟩
private theorem exists_898 (ho : Odd 898) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 898 + 2 :=
  absurd ho (by decide)
private theorem exists_899 (ho : Odd 899) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 899 + 2 :=
  ⟨11, 1789, by norm_num, by norm_num, by norm_num⟩
private theorem exists_900 (ho : Odd 900) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 900 + 2 :=
  absurd ho (by decide)
private theorem exists_901 (ho : Odd 901) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 901 + 2 :=
  ⟨3, 1801, by norm_num, by norm_num, by norm_num⟩
private theorem exists_902 (ho : Odd 902) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 902 + 2 :=
  absurd ho (by decide)
private theorem exists_903 (ho : Odd 903) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 903 + 2 :=
  ⟨7, 1801, by norm_num, by norm_num, by norm_num⟩
private theorem exists_904 (ho : Odd 904) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 904 + 2 :=
  absurd ho (by decide)
private theorem exists_905 (ho : Odd 905) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 905 + 2 :=
  ⟨11, 1801, by norm_num, by norm_num, by norm_num⟩
private theorem exists_906 (ho : Odd 906) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 906 + 2 :=
  absurd ho (by decide)
private theorem exists_907 (ho : Odd 907) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 907 + 2 :=
  ⟨5, 1811, by norm_num, by norm_num, by norm_num⟩
private theorem exists_908 (ho : Odd 908) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 908 + 2 :=
  absurd ho (by decide)
private theorem exists_909 (ho : Odd 909) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 909 + 2 :=
  ⟨19, 1801, by norm_num, by norm_num, by norm_num⟩
private theorem exists_910 (ho : Odd 910) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 910 + 2 :=
  absurd ho (by decide)
private theorem exists_911 (ho : Odd 911) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 911 + 2 :=
  ⟨13, 1811, by norm_num, by norm_num, by norm_num⟩
private theorem exists_912 (ho : Odd 912) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 912 + 2 :=
  absurd ho (by decide)
private theorem exists_913 (ho : Odd 913) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 913 + 2 :=
  ⟨5, 1823, by norm_num, by norm_num, by norm_num⟩
private theorem exists_914 (ho : Odd 914) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 914 + 2 :=
  absurd ho (by decide)
private theorem exists_915 (ho : Odd 915) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 915 + 2 :=
  ⟨31, 1801, by norm_num, by norm_num, by norm_num⟩
private theorem exists_916 (ho : Odd 916) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 916 + 2 :=
  absurd ho (by decide)
private theorem exists_917 (ho : Odd 917) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 917 + 2 :=
  ⟨5, 1831, by norm_num, by norm_num, by norm_num⟩
private theorem exists_918 (ho : Odd 918) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 918 + 2 :=
  absurd ho (by decide)
private theorem exists_919 (ho : Odd 919) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 919 + 2 :=
  ⟨17, 1823, by norm_num, by norm_num, by norm_num⟩
private theorem exists_920 (ho : Odd 920) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 920 + 2 :=
  absurd ho (by decide)
private theorem exists_921 (ho : Odd 921) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 921 + 2 :=
  ⟨13, 1831, by norm_num, by norm_num, by norm_num⟩
private theorem exists_922 (ho : Odd 922) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 922 + 2 :=
  absurd ho (by decide)
private theorem exists_923 (ho : Odd 923) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 923 + 2 :=
  ⟨17, 1831, by norm_num, by norm_num, by norm_num⟩
private theorem exists_924 (ho : Odd 924) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 924 + 2 :=
  absurd ho (by decide)
private theorem exists_925 (ho : Odd 925) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 925 + 2 :=
  ⟨5, 1847, by norm_num, by norm_num, by norm_num⟩
private theorem exists_926 (ho : Odd 926) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 926 + 2 :=
  absurd ho (by decide)
private theorem exists_927 (ho : Odd 927) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 927 + 2 :=
  ⟨67, 1789, by norm_num, by norm_num, by norm_num⟩
private theorem exists_928 (ho : Odd 928) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 928 + 2 :=
  absurd ho (by decide)
private theorem exists_929 (ho : Odd 929) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 929 + 2 :=
  ⟨13, 1847, by norm_num, by norm_num, by norm_num⟩
private theorem exists_930 (ho : Odd 930) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 930 + 2 :=
  absurd ho (by decide)
private theorem exists_931 (ho : Odd 931) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 931 + 2 :=
  ⟨3, 1861, by norm_num, by norm_num, by norm_num⟩
private theorem exists_932 (ho : Odd 932) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 932 + 2 :=
  absurd ho (by decide)
private theorem exists_933 (ho : Odd 933) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 933 + 2 :=
  ⟨7, 1861, by norm_num, by norm_num, by norm_num⟩
private theorem exists_934 (ho : Odd 934) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 934 + 2 :=
  absurd ho (by decide)
private theorem exists_935 (ho : Odd 935) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 935 + 2 :=
  ⟨5, 1867, by norm_num, by norm_num, by norm_num⟩
private theorem exists_936 (ho : Odd 936) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 936 + 2 :=
  absurd ho (by decide)
private theorem exists_937 (ho : Odd 937) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 937 + 2 :=
  ⟨3, 1873, by norm_num, by norm_num, by norm_num⟩
private theorem exists_938 (ho : Odd 938) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 938 + 2 :=
  absurd ho (by decide)
private theorem exists_939 (ho : Odd 939) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 939 + 2 :=
  ⟨3, 1877, by norm_num, by norm_num, by norm_num⟩
private theorem exists_940 (ho : Odd 940) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 940 + 2 :=
  absurd ho (by decide)
private theorem exists_941 (ho : Odd 941) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 941 + 2 :=
  ⟨5, 1879, by norm_num, by norm_num, by norm_num⟩
private theorem exists_942 (ho : Odd 942) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 942 + 2 :=
  absurd ho (by decide)
private theorem exists_943 (ho : Odd 943) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 943 + 2 :=
  ⟨11, 1877, by norm_num, by norm_num, by norm_num⟩
private theorem exists_944 (ho : Odd 944) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 944 + 2 :=
  absurd ho (by decide)
private theorem exists_945 (ho : Odd 945) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 945 + 2 :=
  ⟨3, 1889, by norm_num, by norm_num, by norm_num⟩
private theorem exists_946 (ho : Odd 946) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 946 + 2 :=
  absurd ho (by decide)
private theorem exists_947 (ho : Odd 947) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 947 + 2 :=
  ⟨7, 1889, by norm_num, by norm_num, by norm_num⟩
private theorem exists_948 (ho : Odd 948) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 948 + 2 :=
  absurd ho (by decide)
private theorem exists_949 (ho : Odd 949) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 949 + 2 :=
  ⟨11, 1889, by norm_num, by norm_num, by norm_num⟩
private theorem exists_950 (ho : Odd 950) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 950 + 2 :=
  absurd ho (by decide)

private theorem block_801_825 (n : ℕ) (hlo : 801 ≤ n) (hhi : n ≤ 825) (h0 : Odd n) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * n + 2 := by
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
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * n + 2 := by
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
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * n + 2 := by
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
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * n + 2 := by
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
private theorem block_901_925 (n : ℕ) (hlo : 901 ≤ n) (hhi : n ≤ 925) (h0 : Odd n) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * n + 2 := by
  interval_cases n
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
  · exact exists_917 h0
  · exact exists_918 h0
  · exact exists_919 h0
  · exact exists_920 h0
  · exact exists_921 h0
  · exact exists_922 h0
  · exact exists_923 h0
  · exact exists_924 h0
  · exact exists_925 h0
private theorem block_926_950 (n : ℕ) (hlo : 926 ≤ n) (hhi : n ≤ 950) (h0 : Odd n) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * n + 2 := by
  interval_cases n
  · exact exists_926 h0
  · exact exists_927 h0
  · exact exists_928 h0
  · exact exists_929 h0
  · exact exists_930 h0
  · exact exists_931 h0
  · exact exists_932 h0
  · exact exists_933 h0
  · exact exists_934 h0
  · exact exists_935 h0
  · exact exists_936 h0
  · exact exists_937 h0
  · exact exists_938 h0
  · exact exists_939 h0
  · exact exists_940 h0
  · exact exists_941 h0
  · exact exists_942 h0
  · exact exists_943 h0
  · exact exists_944 h0
  · exact exists_945 h0
  · exact exists_946 h0
  · exact exists_947 h0
  · exact exists_948 h0
  · exact exists_949 h0
  · exact exists_950 h0

private theorem of_range (n : ℕ) (hlo : 801 ≤ n) (hN : n ≤ 950) (h0 : Odd n) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * n + 2 := by
  rcases Nat.lt_or_ge n 826 with h826 | h826
  · exact block_801_825 n hlo (Nat.lt_succ_iff.mp h826) h0
  rcases Nat.lt_or_ge n 851 with h851 | h851
  · exact block_826_850 n h826 (Nat.lt_succ_iff.mp h851) h0
  rcases Nat.lt_or_ge n 876 with h876 | h876
  · exact block_851_875 n h851 (Nat.lt_succ_iff.mp h876) h0
  rcases Nat.lt_or_ge n 901 with h901 | h901
  · exact block_876_900 n h876 (Nat.lt_succ_iff.mp h901) h0
  rcases Nat.lt_or_ge n 926 with h926 | h926
  · exact block_901_925 n h901 (Nat.lt_succ_iff.mp h926) h0
  exact block_926_950 n h926 hN h0

def H1 : Prop := ∀ n : ℕ, 800 < n → n ≤ 950 → Odd n → ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * n + 2

def H2 : Prop := ∀ n : ℕ, 950 < n → Odd n → ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * n + 2

theorem H1_holds : H1 := by
  intro n hlo hhi h0
  have hl : 801 ≤ n := by omega
  exact of_range n hl hhi h0

theorem main : H1 → H2 → OMA.R_oeis_a306513_R1_H2_R2_H1_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 n hlo a0
  by_cases hle : n ≤ 950
  · exact h1 n hlo hle a0
  · exact h2 n (by omega) a0

end OMA.R_oeis_a306513_R1_H2_R2_H1_R1_H2_R1_H2_R1_H2_R1

import OMAReductions.R_oeis_a111252_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
import Mathlib

/-! Threshold split for H2 of oeis-a111252.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1 at k = 950 (cases in [801, 950]). -/

namespace OMA.R_oeis_a111252_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

private theorem exists_801 (hm : 801 % 3 = 2) (hp : (2 * 801 + 1).Prime) : ∃ p : ℕ, p.Prime ∧ 801 ^ 2 < p ∧ p < (801 + 1) ^ 2 :=
  by exact absurd hm (by decide)
private theorem exists_802 (hm : 802 % 3 = 2) (hp : (2 * 802 + 1).Prime) : ∃ p : ℕ, p.Prime ∧ 802 ^ 2 < p ∧ p < (802 + 1) ^ 2 :=
  by exact absurd hm (by decide)
private theorem exists_803 (hm : 803 % 3 = 2) (hp : (2 * 803 + 1).Prime) : ∃ p : ℕ, p.Prime ∧ 803 ^ 2 < p ∧ p < (803 + 1) ^ 2 :=
  ⟨644837, by norm_num, by norm_num, by norm_num⟩
private theorem exists_804 (hm : 804 % 3 = 2) (hp : (2 * 804 + 1).Prime) : ∃ p : ℕ, p.Prime ∧ 804 ^ 2 < p ∧ p < (804 + 1) ^ 2 :=
  by exact absurd hm (by decide)
private theorem exists_805 (hm : 805 % 3 = 2) (hp : (2 * 805 + 1).Prime) : ∃ p : ℕ, p.Prime ∧ 805 ^ 2 < p ∧ p < (805 + 1) ^ 2 :=
  by exact absurd hm (by decide)
private theorem exists_806 (hm : 806 % 3 = 2) (hp : (2 * 806 + 1).Prime) : ∃ p : ℕ, p.Prime ∧ 806 ^ 2 < p ∧ p < (806 + 1) ^ 2 :=
  ⟨649639, by norm_num, by norm_num, by norm_num⟩
private theorem exists_807 (hm : 807 % 3 = 2) (hp : (2 * 807 + 1).Prime) : ∃ p : ℕ, p.Prime ∧ 807 ^ 2 < p ∧ p < (807 + 1) ^ 2 :=
  by exact absurd hm (by decide)
private theorem exists_808 (hm : 808 % 3 = 2) (hp : (2 * 808 + 1).Prime) : ∃ p : ℕ, p.Prime ∧ 808 ^ 2 < p ∧ p < (808 + 1) ^ 2 :=
  by exact absurd hm (by decide)
private theorem exists_809 (hm : 809 % 3 = 2) (hp : (2 * 809 + 1).Prime) : ∃ p : ℕ, p.Prime ∧ 809 ^ 2 < p ∧ p < (809 + 1) ^ 2 :=
  ⟨654491, by norm_num, by norm_num, by norm_num⟩
private theorem exists_810 (hm : 810 % 3 = 2) (hp : (2 * 810 + 1).Prime) : ∃ p : ℕ, p.Prime ∧ 810 ^ 2 < p ∧ p < (810 + 1) ^ 2 :=
  by exact absurd hm (by decide)
private theorem exists_811 (hm : 811 % 3 = 2) (hp : (2 * 811 + 1).Prime) : ∃ p : ℕ, p.Prime ∧ 811 ^ 2 < p ∧ p < (811 + 1) ^ 2 :=
  by exact absurd hm (by decide)
private theorem exists_812 (hm : 812 % 3 = 2) (hp : (2 * 812 + 1).Prime) : ∃ p : ℕ, p.Prime ∧ 812 ^ 2 < p ∧ p < (812 + 1) ^ 2 :=
  by exact absurd hp (by norm_num)
private theorem exists_813 (hm : 813 % 3 = 2) (hp : (2 * 813 + 1).Prime) : ∃ p : ℕ, p.Prime ∧ 813 ^ 2 < p ∧ p < (813 + 1) ^ 2 :=
  by exact absurd hm (by decide)
private theorem exists_814 (hm : 814 % 3 = 2) (hp : (2 * 814 + 1).Prime) : ∃ p : ℕ, p.Prime ∧ 814 ^ 2 < p ∧ p < (814 + 1) ^ 2 :=
  by exact absurd hm (by decide)
private theorem exists_815 (hm : 815 % 3 = 2) (hp : (2 * 815 + 1).Prime) : ∃ p : ℕ, p.Prime ∧ 815 ^ 2 < p ∧ p < (815 + 1) ^ 2 :=
  by exact absurd hp (by norm_num)
private theorem exists_816 (hm : 816 % 3 = 2) (hp : (2 * 816 + 1).Prime) : ∃ p : ℕ, p.Prime ∧ 816 ^ 2 < p ∧ p < (816 + 1) ^ 2 :=
  by exact absurd hm (by decide)
private theorem exists_817 (hm : 817 % 3 = 2) (hp : (2 * 817 + 1).Prime) : ∃ p : ℕ, p.Prime ∧ 817 ^ 2 < p ∧ p < (817 + 1) ^ 2 :=
  by exact absurd hm (by decide)
private theorem exists_818 (hm : 818 % 3 = 2) (hp : (2 * 818 + 1).Prime) : ∃ p : ℕ, p.Prime ∧ 818 ^ 2 < p ∧ p < (818 + 1) ^ 2 :=
  ⟨669127, by norm_num, by norm_num, by norm_num⟩
private theorem exists_819 (hm : 819 % 3 = 2) (hp : (2 * 819 + 1).Prime) : ∃ p : ℕ, p.Prime ∧ 819 ^ 2 < p ∧ p < (819 + 1) ^ 2 :=
  by exact absurd hm (by decide)
private theorem exists_820 (hm : 820 % 3 = 2) (hp : (2 * 820 + 1).Prime) : ∃ p : ℕ, p.Prime ∧ 820 ^ 2 < p ∧ p < (820 + 1) ^ 2 :=
  by exact absurd hm (by decide)
private theorem exists_821 (hm : 821 % 3 = 2) (hp : (2 * 821 + 1).Prime) : ∃ p : ℕ, p.Prime ∧ 821 ^ 2 < p ∧ p < (821 + 1) ^ 2 :=
  by exact absurd hp (by norm_num)
private theorem exists_822 (hm : 822 % 3 = 2) (hp : (2 * 822 + 1).Prime) : ∃ p : ℕ, p.Prime ∧ 822 ^ 2 < p ∧ p < (822 + 1) ^ 2 :=
  by exact absurd hm (by decide)
private theorem exists_823 (hm : 823 % 3 = 2) (hp : (2 * 823 + 1).Prime) : ∃ p : ℕ, p.Prime ∧ 823 ^ 2 < p ∧ p < (823 + 1) ^ 2 :=
  by exact absurd hm (by decide)
private theorem exists_824 (hm : 824 % 3 = 2) (hp : (2 * 824 + 1).Prime) : ∃ p : ℕ, p.Prime ∧ 824 ^ 2 < p ∧ p < (824 + 1) ^ 2 :=
  by exact absurd hp (by norm_num)
private theorem exists_825 (hm : 825 % 3 = 2) (hp : (2 * 825 + 1).Prime) : ∃ p : ℕ, p.Prime ∧ 825 ^ 2 < p ∧ p < (825 + 1) ^ 2 :=
  by exact absurd hm (by decide)
private theorem exists_826 (hm : 826 % 3 = 2) (hp : (2 * 826 + 1).Prime) : ∃ p : ℕ, p.Prime ∧ 826 ^ 2 < p ∧ p < (826 + 1) ^ 2 :=
  by exact absurd hm (by decide)
private theorem exists_827 (hm : 827 % 3 = 2) (hp : (2 * 827 + 1).Prime) : ∃ p : ℕ, p.Prime ∧ 827 ^ 2 < p ∧ p < (827 + 1) ^ 2 :=
  by exact absurd hp (by norm_num)
private theorem exists_828 (hm : 828 % 3 = 2) (hp : (2 * 828 + 1).Prime) : ∃ p : ℕ, p.Prime ∧ 828 ^ 2 < p ∧ p < (828 + 1) ^ 2 :=
  by exact absurd hm (by decide)
private theorem exists_829 (hm : 829 % 3 = 2) (hp : (2 * 829 + 1).Prime) : ∃ p : ℕ, p.Prime ∧ 829 ^ 2 < p ∧ p < (829 + 1) ^ 2 :=
  by exact absurd hm (by decide)
private theorem exists_830 (hm : 830 % 3 = 2) (hp : (2 * 830 + 1).Prime) : ∃ p : ℕ, p.Prime ∧ 830 ^ 2 < p ∧ p < (830 + 1) ^ 2 :=
  by exact absurd hp (by norm_num)
private theorem exists_831 (hm : 831 % 3 = 2) (hp : (2 * 831 + 1).Prime) : ∃ p : ℕ, p.Prime ∧ 831 ^ 2 < p ∧ p < (831 + 1) ^ 2 :=
  by exact absurd hm (by decide)
private theorem exists_832 (hm : 832 % 3 = 2) (hp : (2 * 832 + 1).Prime) : ∃ p : ℕ, p.Prime ∧ 832 ^ 2 < p ∧ p < (832 + 1) ^ 2 :=
  by exact absurd hm (by decide)
private theorem exists_833 (hm : 833 % 3 = 2) (hp : (2 * 833 + 1).Prime) : ∃ p : ℕ, p.Prime ∧ 833 ^ 2 < p ∧ p < (833 + 1) ^ 2 :=
  ⟨693943, by norm_num, by norm_num, by norm_num⟩
private theorem exists_834 (hm : 834 % 3 = 2) (hp : (2 * 834 + 1).Prime) : ∃ p : ℕ, p.Prime ∧ 834 ^ 2 < p ∧ p < (834 + 1) ^ 2 :=
  by exact absurd hm (by decide)
private theorem exists_835 (hm : 835 % 3 = 2) (hp : (2 * 835 + 1).Prime) : ∃ p : ℕ, p.Prime ∧ 835 ^ 2 < p ∧ p < (835 + 1) ^ 2 :=
  by exact absurd hm (by decide)
private theorem exists_836 (hm : 836 % 3 = 2) (hp : (2 * 836 + 1).Prime) : ∃ p : ℕ, p.Prime ∧ 836 ^ 2 < p ∧ p < (836 + 1) ^ 2 :=
  by exact absurd hp (by norm_num)
private theorem exists_837 (hm : 837 % 3 = 2) (hp : (2 * 837 + 1).Prime) : ∃ p : ℕ, p.Prime ∧ 837 ^ 2 < p ∧ p < (837 + 1) ^ 2 :=
  by exact absurd hm (by decide)
private theorem exists_838 (hm : 838 % 3 = 2) (hp : (2 * 838 + 1).Prime) : ∃ p : ℕ, p.Prime ∧ 838 ^ 2 < p ∧ p < (838 + 1) ^ 2 :=
  by exact absurd hm (by decide)
private theorem exists_839 (hm : 839 % 3 = 2) (hp : (2 * 839 + 1).Prime) : ∃ p : ℕ, p.Prime ∧ 839 ^ 2 < p ∧ p < (839 + 1) ^ 2 :=
  by exact absurd hp (by norm_num)
private theorem exists_840 (hm : 840 % 3 = 2) (hp : (2 * 840 + 1).Prime) : ∃ p : ℕ, p.Prime ∧ 840 ^ 2 < p ∧ p < (840 + 1) ^ 2 :=
  by exact absurd hm (by decide)
private theorem exists_841 (hm : 841 % 3 = 2) (hp : (2 * 841 + 1).Prime) : ∃ p : ℕ, p.Prime ∧ 841 ^ 2 < p ∧ p < (841 + 1) ^ 2 :=
  by exact absurd hm (by decide)
private theorem exists_842 (hm : 842 % 3 = 2) (hp : (2 * 842 + 1).Prime) : ∃ p : ℕ, p.Prime ∧ 842 ^ 2 < p ∧ p < (842 + 1) ^ 2 :=
  by exact absurd hp (by norm_num)
private theorem exists_843 (hm : 843 % 3 = 2) (hp : (2 * 843 + 1).Prime) : ∃ p : ℕ, p.Prime ∧ 843 ^ 2 < p ∧ p < (843 + 1) ^ 2 :=
  by exact absurd hm (by decide)
private theorem exists_844 (hm : 844 % 3 = 2) (hp : (2 * 844 + 1).Prime) : ∃ p : ℕ, p.Prime ∧ 844 ^ 2 < p ∧ p < (844 + 1) ^ 2 :=
  by exact absurd hm (by decide)
private theorem exists_845 (hm : 845 % 3 = 2) (hp : (2 * 845 + 1).Prime) : ∃ p : ℕ, p.Prime ∧ 845 ^ 2 < p ∧ p < (845 + 1) ^ 2 :=
  by exact absurd hp (by norm_num)
private theorem exists_846 (hm : 846 % 3 = 2) (hp : (2 * 846 + 1).Prime) : ∃ p : ℕ, p.Prime ∧ 846 ^ 2 < p ∧ p < (846 + 1) ^ 2 :=
  by exact absurd hm (by decide)
private theorem exists_847 (hm : 847 % 3 = 2) (hp : (2 * 847 + 1).Prime) : ∃ p : ℕ, p.Prime ∧ 847 ^ 2 < p ∧ p < (847 + 1) ^ 2 :=
  by exact absurd hm (by decide)
private theorem exists_848 (hm : 848 % 3 = 2) (hp : (2 * 848 + 1).Prime) : ∃ p : ℕ, p.Prime ∧ 848 ^ 2 < p ∧ p < (848 + 1) ^ 2 :=
  ⟨719119, by norm_num, by norm_num, by norm_num⟩
private theorem exists_849 (hm : 849 % 3 = 2) (hp : (2 * 849 + 1).Prime) : ∃ p : ℕ, p.Prime ∧ 849 ^ 2 < p ∧ p < (849 + 1) ^ 2 :=
  by exact absurd hm (by decide)
private theorem exists_850 (hm : 850 % 3 = 2) (hp : (2 * 850 + 1).Prime) : ∃ p : ℕ, p.Prime ∧ 850 ^ 2 < p ∧ p < (850 + 1) ^ 2 :=
  by exact absurd hm (by decide)
private theorem exists_851 (hm : 851 % 3 = 2) (hp : (2 * 851 + 1).Prime) : ∃ p : ℕ, p.Prime ∧ 851 ^ 2 < p ∧ p < (851 + 1) ^ 2 :=
  by exact absurd hp (by norm_num)
private theorem exists_852 (hm : 852 % 3 = 2) (hp : (2 * 852 + 1).Prime) : ∃ p : ℕ, p.Prime ∧ 852 ^ 2 < p ∧ p < (852 + 1) ^ 2 :=
  by exact absurd hm (by decide)
private theorem exists_853 (hm : 853 % 3 = 2) (hp : (2 * 853 + 1).Prime) : ∃ p : ℕ, p.Prime ∧ 853 ^ 2 < p ∧ p < (853 + 1) ^ 2 :=
  by exact absurd hm (by decide)
private theorem exists_854 (hm : 854 % 3 = 2) (hp : (2 * 854 + 1).Prime) : ∃ p : ℕ, p.Prime ∧ 854 ^ 2 < p ∧ p < (854 + 1) ^ 2 :=
  ⟨729329, by norm_num, by norm_num, by norm_num⟩
private theorem exists_855 (hm : 855 % 3 = 2) (hp : (2 * 855 + 1).Prime) : ∃ p : ℕ, p.Prime ∧ 855 ^ 2 < p ∧ p < (855 + 1) ^ 2 :=
  by exact absurd hm (by decide)
private theorem exists_856 (hm : 856 % 3 = 2) (hp : (2 * 856 + 1).Prime) : ∃ p : ℕ, p.Prime ∧ 856 ^ 2 < p ∧ p < (856 + 1) ^ 2 :=
  by exact absurd hm (by decide)
private theorem exists_857 (hm : 857 % 3 = 2) (hp : (2 * 857 + 1).Prime) : ∃ p : ℕ, p.Prime ∧ 857 ^ 2 < p ∧ p < (857 + 1) ^ 2 :=
  by exact absurd hp (by norm_num)
private theorem exists_858 (hm : 858 % 3 = 2) (hp : (2 * 858 + 1).Prime) : ∃ p : ℕ, p.Prime ∧ 858 ^ 2 < p ∧ p < (858 + 1) ^ 2 :=
  by exact absurd hm (by decide)
private theorem exists_859 (hm : 859 % 3 = 2) (hp : (2 * 859 + 1).Prime) : ∃ p : ℕ, p.Prime ∧ 859 ^ 2 < p ∧ p < (859 + 1) ^ 2 :=
  by exact absurd hm (by decide)
private theorem exists_860 (hm : 860 % 3 = 2) (hp : (2 * 860 + 1).Prime) : ∃ p : ℕ, p.Prime ∧ 860 ^ 2 < p ∧ p < (860 + 1) ^ 2 :=
  ⟨739601, by norm_num, by norm_num, by norm_num⟩
private theorem exists_861 (hm : 861 % 3 = 2) (hp : (2 * 861 + 1).Prime) : ∃ p : ℕ, p.Prime ∧ 861 ^ 2 < p ∧ p < (861 + 1) ^ 2 :=
  by exact absurd hm (by decide)
private theorem exists_862 (hm : 862 % 3 = 2) (hp : (2 * 862 + 1).Prime) : ∃ p : ℕ, p.Prime ∧ 862 ^ 2 < p ∧ p < (862 + 1) ^ 2 :=
  by exact absurd hm (by decide)
private theorem exists_863 (hm : 863 % 3 = 2) (hp : (2 * 863 + 1).Prime) : ∃ p : ℕ, p.Prime ∧ 863 ^ 2 < p ∧ p < (863 + 1) ^ 2 :=
  by exact absurd hp (by norm_num)
private theorem exists_864 (hm : 864 % 3 = 2) (hp : (2 * 864 + 1).Prime) : ∃ p : ℕ, p.Prime ∧ 864 ^ 2 < p ∧ p < (864 + 1) ^ 2 :=
  by exact absurd hm (by decide)
private theorem exists_865 (hm : 865 % 3 = 2) (hp : (2 * 865 + 1).Prime) : ∃ p : ℕ, p.Prime ∧ 865 ^ 2 < p ∧ p < (865 + 1) ^ 2 :=
  by exact absurd hm (by decide)
private theorem exists_866 (hm : 866 % 3 = 2) (hp : (2 * 866 + 1).Prime) : ∃ p : ℕ, p.Prime ∧ 866 ^ 2 < p ∧ p < (866 + 1) ^ 2 :=
  ⟨749971, by norm_num, by norm_num, by norm_num⟩
private theorem exists_867 (hm : 867 % 3 = 2) (hp : (2 * 867 + 1).Prime) : ∃ p : ℕ, p.Prime ∧ 867 ^ 2 < p ∧ p < (867 + 1) ^ 2 :=
  by exact absurd hm (by decide)
private theorem exists_868 (hm : 868 % 3 = 2) (hp : (2 * 868 + 1).Prime) : ∃ p : ℕ, p.Prime ∧ 868 ^ 2 < p ∧ p < (868 + 1) ^ 2 :=
  by exact absurd hm (by decide)
private theorem exists_869 (hm : 869 % 3 = 2) (hp : (2 * 869 + 1).Prime) : ∃ p : ℕ, p.Prime ∧ 869 ^ 2 < p ∧ p < (869 + 1) ^ 2 :=
  by exact absurd hp (by norm_num)
private theorem exists_870 (hm : 870 % 3 = 2) (hp : (2 * 870 + 1).Prime) : ∃ p : ℕ, p.Prime ∧ 870 ^ 2 < p ∧ p < (870 + 1) ^ 2 :=
  by exact absurd hm (by decide)
private theorem exists_871 (hm : 871 % 3 = 2) (hp : (2 * 871 + 1).Prime) : ∃ p : ℕ, p.Prime ∧ 871 ^ 2 < p ∧ p < (871 + 1) ^ 2 :=
  by exact absurd hm (by decide)
private theorem exists_872 (hm : 872 % 3 = 2) (hp : (2 * 872 + 1).Prime) : ∃ p : ℕ, p.Prime ∧ 872 ^ 2 < p ∧ p < (872 + 1) ^ 2 :=
  by exact absurd hp (by norm_num)
private theorem exists_873 (hm : 873 % 3 = 2) (hp : (2 * 873 + 1).Prime) : ∃ p : ℕ, p.Prime ∧ 873 ^ 2 < p ∧ p < (873 + 1) ^ 2 :=
  by exact absurd hm (by decide)
private theorem exists_874 (hm : 874 % 3 = 2) (hp : (2 * 874 + 1).Prime) : ∃ p : ℕ, p.Prime ∧ 874 ^ 2 < p ∧ p < (874 + 1) ^ 2 :=
  by exact absurd hm (by decide)
private theorem exists_875 (hm : 875 % 3 = 2) (hp : (2 * 875 + 1).Prime) : ∃ p : ℕ, p.Prime ∧ 875 ^ 2 < p ∧ p < (875 + 1) ^ 2 :=
  by exact absurd hp (by norm_num)
private theorem exists_876 (hm : 876 % 3 = 2) (hp : (2 * 876 + 1).Prime) : ∃ p : ℕ, p.Prime ∧ 876 ^ 2 < p ∧ p < (876 + 1) ^ 2 :=
  by exact absurd hm (by decide)
private theorem exists_877 (hm : 877 % 3 = 2) (hp : (2 * 877 + 1).Prime) : ∃ p : ℕ, p.Prime ∧ 877 ^ 2 < p ∧ p < (877 + 1) ^ 2 :=
  by exact absurd hm (by decide)
private theorem exists_878 (hm : 878 % 3 = 2) (hp : (2 * 878 + 1).Prime) : ∃ p : ℕ, p.Prime ∧ 878 ^ 2 < p ∧ p < (878 + 1) ^ 2 :=
  by exact absurd hp (by norm_num)
private theorem exists_879 (hm : 879 % 3 = 2) (hp : (2 * 879 + 1).Prime) : ∃ p : ℕ, p.Prime ∧ 879 ^ 2 < p ∧ p < (879 + 1) ^ 2 :=
  by exact absurd hm (by decide)
private theorem exists_880 (hm : 880 % 3 = 2) (hp : (2 * 880 + 1).Prime) : ∃ p : ℕ, p.Prime ∧ 880 ^ 2 < p ∧ p < (880 + 1) ^ 2 :=
  by exact absurd hm (by decide)
private theorem exists_881 (hm : 881 % 3 = 2) (hp : (2 * 881 + 1).Prime) : ∃ p : ℕ, p.Prime ∧ 881 ^ 2 < p ∧ p < (881 + 1) ^ 2 :=
  by exact absurd hp (by norm_num)
private theorem exists_882 (hm : 882 % 3 = 2) (hp : (2 * 882 + 1).Prime) : ∃ p : ℕ, p.Prime ∧ 882 ^ 2 < p ∧ p < (882 + 1) ^ 2 :=
  by exact absurd hm (by decide)
private theorem exists_883 (hm : 883 % 3 = 2) (hp : (2 * 883 + 1).Prime) : ∃ p : ℕ, p.Prime ∧ 883 ^ 2 < p ∧ p < (883 + 1) ^ 2 :=
  by exact absurd hm (by decide)
private theorem exists_884 (hm : 884 % 3 = 2) (hp : (2 * 884 + 1).Prime) : ∃ p : ℕ, p.Prime ∧ 884 ^ 2 < p ∧ p < (884 + 1) ^ 2 :=
  by exact absurd hp (by norm_num)
private theorem exists_885 (hm : 885 % 3 = 2) (hp : (2 * 885 + 1).Prime) : ∃ p : ℕ, p.Prime ∧ 885 ^ 2 < p ∧ p < (885 + 1) ^ 2 :=
  by exact absurd hm (by decide)
private theorem exists_886 (hm : 886 % 3 = 2) (hp : (2 * 886 + 1).Prime) : ∃ p : ℕ, p.Prime ∧ 886 ^ 2 < p ∧ p < (886 + 1) ^ 2 :=
  by exact absurd hm (by decide)
private theorem exists_887 (hm : 887 % 3 = 2) (hp : (2 * 887 + 1).Prime) : ∃ p : ℕ, p.Prime ∧ 887 ^ 2 < p ∧ p < (887 + 1) ^ 2 :=
  by exact absurd hp (by norm_num)
private theorem exists_888 (hm : 888 % 3 = 2) (hp : (2 * 888 + 1).Prime) : ∃ p : ℕ, p.Prime ∧ 888 ^ 2 < p ∧ p < (888 + 1) ^ 2 :=
  by exact absurd hm (by decide)
private theorem exists_889 (hm : 889 % 3 = 2) (hp : (2 * 889 + 1).Prime) : ∃ p : ℕ, p.Prime ∧ 889 ^ 2 < p ∧ p < (889 + 1) ^ 2 :=
  by exact absurd hm (by decide)
private theorem exists_890 (hm : 890 % 3 = 2) (hp : (2 * 890 + 1).Prime) : ∃ p : ℕ, p.Prime ∧ 890 ^ 2 < p ∧ p < (890 + 1) ^ 2 :=
  by exact absurd hp (by norm_num)
private theorem exists_891 (hm : 891 % 3 = 2) (hp : (2 * 891 + 1).Prime) : ∃ p : ℕ, p.Prime ∧ 891 ^ 2 < p ∧ p < (891 + 1) ^ 2 :=
  by exact absurd hm (by decide)
private theorem exists_892 (hm : 892 % 3 = 2) (hp : (2 * 892 + 1).Prime) : ∃ p : ℕ, p.Prime ∧ 892 ^ 2 < p ∧ p < (892 + 1) ^ 2 :=
  by exact absurd hm (by decide)
private theorem exists_893 (hm : 893 % 3 = 2) (hp : (2 * 893 + 1).Prime) : ∃ p : ℕ, p.Prime ∧ 893 ^ 2 < p ∧ p < (893 + 1) ^ 2 :=
  ⟨797473, by norm_num, by norm_num, by norm_num⟩
private theorem exists_894 (hm : 894 % 3 = 2) (hp : (2 * 894 + 1).Prime) : ∃ p : ℕ, p.Prime ∧ 894 ^ 2 < p ∧ p < (894 + 1) ^ 2 :=
  by exact absurd hm (by decide)
private theorem exists_895 (hm : 895 % 3 = 2) (hp : (2 * 895 + 1).Prime) : ∃ p : ℕ, p.Prime ∧ 895 ^ 2 < p ∧ p < (895 + 1) ^ 2 :=
  by exact absurd hm (by decide)
private theorem exists_896 (hm : 896 % 3 = 2) (hp : (2 * 896 + 1).Prime) : ∃ p : ℕ, p.Prime ∧ 896 ^ 2 < p ∧ p < (896 + 1) ^ 2 :=
  by exact absurd hp (by norm_num)
private theorem exists_897 (hm : 897 % 3 = 2) (hp : (2 * 897 + 1).Prime) : ∃ p : ℕ, p.Prime ∧ 897 ^ 2 < p ∧ p < (897 + 1) ^ 2 :=
  by exact absurd hm (by decide)
private theorem exists_898 (hm : 898 % 3 = 2) (hp : (2 * 898 + 1).Prime) : ∃ p : ℕ, p.Prime ∧ 898 ^ 2 < p ∧ p < (898 + 1) ^ 2 :=
  by exact absurd hm (by decide)
private theorem exists_899 (hm : 899 % 3 = 2) (hp : (2 * 899 + 1).Prime) : ∃ p : ℕ, p.Prime ∧ 899 ^ 2 < p ∧ p < (899 + 1) ^ 2 :=
  by exact absurd hp (by norm_num)
private theorem exists_900 (hm : 900 % 3 = 2) (hp : (2 * 900 + 1).Prime) : ∃ p : ℕ, p.Prime ∧ 900 ^ 2 < p ∧ p < (900 + 1) ^ 2 :=
  by exact absurd hm (by decide)
private theorem exists_901 (hm : 901 % 3 = 2) (hp : (2 * 901 + 1).Prime) : ∃ p : ℕ, p.Prime ∧ 901 ^ 2 < p ∧ p < (901 + 1) ^ 2 :=
  by exact absurd hm (by decide)
private theorem exists_902 (hm : 902 % 3 = 2) (hp : (2 * 902 + 1).Prime) : ∃ p : ℕ, p.Prime ∧ 902 ^ 2 < p ∧ p < (902 + 1) ^ 2 :=
  by exact absurd hp (by norm_num)
private theorem exists_903 (hm : 903 % 3 = 2) (hp : (2 * 903 + 1).Prime) : ∃ p : ℕ, p.Prime ∧ 903 ^ 2 < p ∧ p < (903 + 1) ^ 2 :=
  by exact absurd hm (by decide)
private theorem exists_904 (hm : 904 % 3 = 2) (hp : (2 * 904 + 1).Prime) : ∃ p : ℕ, p.Prime ∧ 904 ^ 2 < p ∧ p < (904 + 1) ^ 2 :=
  by exact absurd hm (by decide)
private theorem exists_905 (hm : 905 % 3 = 2) (hp : (2 * 905 + 1).Prime) : ∃ p : ℕ, p.Prime ∧ 905 ^ 2 < p ∧ p < (905 + 1) ^ 2 :=
  ⟨819029, by norm_num, by norm_num, by norm_num⟩
private theorem exists_906 (hm : 906 % 3 = 2) (hp : (2 * 906 + 1).Prime) : ∃ p : ℕ, p.Prime ∧ 906 ^ 2 < p ∧ p < (906 + 1) ^ 2 :=
  by exact absurd hm (by decide)
private theorem exists_907 (hm : 907 % 3 = 2) (hp : (2 * 907 + 1).Prime) : ∃ p : ℕ, p.Prime ∧ 907 ^ 2 < p ∧ p < (907 + 1) ^ 2 :=
  by exact absurd hm (by decide)
private theorem exists_908 (hm : 908 % 3 = 2) (hp : (2 * 908 + 1).Prime) : ∃ p : ℕ, p.Prime ∧ 908 ^ 2 < p ∧ p < (908 + 1) ^ 2 :=
  by exact absurd hp (by norm_num)
private theorem exists_909 (hm : 909 % 3 = 2) (hp : (2 * 909 + 1).Prime) : ∃ p : ℕ, p.Prime ∧ 909 ^ 2 < p ∧ p < (909 + 1) ^ 2 :=
  by exact absurd hm (by decide)
private theorem exists_910 (hm : 910 % 3 = 2) (hp : (2 * 910 + 1).Prime) : ∃ p : ℕ, p.Prime ∧ 910 ^ 2 < p ∧ p < (910 + 1) ^ 2 :=
  by exact absurd hm (by decide)
private theorem exists_911 (hm : 911 % 3 = 2) (hp : (2 * 911 + 1).Prime) : ∃ p : ℕ, p.Prime ∧ 911 ^ 2 < p ∧ p < (911 + 1) ^ 2 :=
  ⟨829949, by norm_num, by norm_num, by norm_num⟩
private theorem exists_912 (hm : 912 % 3 = 2) (hp : (2 * 912 + 1).Prime) : ∃ p : ℕ, p.Prime ∧ 912 ^ 2 < p ∧ p < (912 + 1) ^ 2 :=
  by exact absurd hm (by decide)
private theorem exists_913 (hm : 913 % 3 = 2) (hp : (2 * 913 + 1).Prime) : ∃ p : ℕ, p.Prime ∧ 913 ^ 2 < p ∧ p < (913 + 1) ^ 2 :=
  by exact absurd hm (by decide)
private theorem exists_914 (hm : 914 % 3 = 2) (hp : (2 * 914 + 1).Prime) : ∃ p : ℕ, p.Prime ∧ 914 ^ 2 < p ∧ p < (914 + 1) ^ 2 :=
  by exact absurd hp (by norm_num)
private theorem exists_915 (hm : 915 % 3 = 2) (hp : (2 * 915 + 1).Prime) : ∃ p : ℕ, p.Prime ∧ 915 ^ 2 < p ∧ p < (915 + 1) ^ 2 :=
  by exact absurd hm (by decide)
private theorem exists_916 (hm : 916 % 3 = 2) (hp : (2 * 916 + 1).Prime) : ∃ p : ℕ, p.Prime ∧ 916 ^ 2 < p ∧ p < (916 + 1) ^ 2 :=
  by exact absurd hm (by decide)
private theorem exists_917 (hm : 917 % 3 = 2) (hp : (2 * 917 + 1).Prime) : ∃ p : ℕ, p.Prime ∧ 917 ^ 2 < p ∧ p < (917 + 1) ^ 2 :=
  by exact absurd hp (by norm_num)
private theorem exists_918 (hm : 918 % 3 = 2) (hp : (2 * 918 + 1).Prime) : ∃ p : ℕ, p.Prime ∧ 918 ^ 2 < p ∧ p < (918 + 1) ^ 2 :=
  by exact absurd hm (by decide)
private theorem exists_919 (hm : 919 % 3 = 2) (hp : (2 * 919 + 1).Prime) : ∃ p : ℕ, p.Prime ∧ 919 ^ 2 < p ∧ p < (919 + 1) ^ 2 :=
  by exact absurd hm (by decide)
private theorem exists_920 (hm : 920 % 3 = 2) (hp : (2 * 920 + 1).Prime) : ∃ p : ℕ, p.Prime ∧ 920 ^ 2 < p ∧ p < (920 + 1) ^ 2 :=
  by exact absurd hp (by norm_num)
private theorem exists_921 (hm : 921 % 3 = 2) (hp : (2 * 921 + 1).Prime) : ∃ p : ℕ, p.Prime ∧ 921 ^ 2 < p ∧ p < (921 + 1) ^ 2 :=
  by exact absurd hm (by decide)
private theorem exists_922 (hm : 922 % 3 = 2) (hp : (2 * 922 + 1).Prime) : ∃ p : ℕ, p.Prime ∧ 922 ^ 2 < p ∧ p < (922 + 1) ^ 2 :=
  by exact absurd hm (by decide)
private theorem exists_923 (hm : 923 % 3 = 2) (hp : (2 * 923 + 1).Prime) : ∃ p : ℕ, p.Prime ∧ 923 ^ 2 < p ∧ p < (923 + 1) ^ 2 :=
  ⟨851953, by norm_num, by norm_num, by norm_num⟩
private theorem exists_924 (hm : 924 % 3 = 2) (hp : (2 * 924 + 1).Prime) : ∃ p : ℕ, p.Prime ∧ 924 ^ 2 < p ∧ p < (924 + 1) ^ 2 :=
  by exact absurd hm (by decide)
private theorem exists_925 (hm : 925 % 3 = 2) (hp : (2 * 925 + 1).Prime) : ∃ p : ℕ, p.Prime ∧ 925 ^ 2 < p ∧ p < (925 + 1) ^ 2 :=
  by exact absurd hm (by decide)
private theorem exists_926 (hm : 926 % 3 = 2) (hp : (2 * 926 + 1).Prime) : ∃ p : ℕ, p.Prime ∧ 926 ^ 2 < p ∧ p < (926 + 1) ^ 2 :=
  by exact absurd hp (by norm_num)
private theorem exists_927 (hm : 927 % 3 = 2) (hp : (2 * 927 + 1).Prime) : ∃ p : ℕ, p.Prime ∧ 927 ^ 2 < p ∧ p < (927 + 1) ^ 2 :=
  by exact absurd hm (by decide)
private theorem exists_928 (hm : 928 % 3 = 2) (hp : (2 * 928 + 1).Prime) : ∃ p : ℕ, p.Prime ∧ 928 ^ 2 < p ∧ p < (928 + 1) ^ 2 :=
  by exact absurd hm (by decide)
private theorem exists_929 (hm : 929 % 3 = 2) (hp : (2 * 929 + 1).Prime) : ∃ p : ℕ, p.Prime ∧ 929 ^ 2 < p ∧ p < (929 + 1) ^ 2 :=
  by exact absurd hp (by norm_num)
private theorem exists_930 (hm : 930 % 3 = 2) (hp : (2 * 930 + 1).Prime) : ∃ p : ℕ, p.Prime ∧ 930 ^ 2 < p ∧ p < (930 + 1) ^ 2 :=
  by exact absurd hm (by decide)
private theorem exists_931 (hm : 931 % 3 = 2) (hp : (2 * 931 + 1).Prime) : ∃ p : ℕ, p.Prime ∧ 931 ^ 2 < p ∧ p < (931 + 1) ^ 2 :=
  by exact absurd hm (by decide)
private theorem exists_932 (hm : 932 % 3 = 2) (hp : (2 * 932 + 1).Prime) : ∃ p : ℕ, p.Prime ∧ 932 ^ 2 < p ∧ p < (932 + 1) ^ 2 :=
  by exact absurd hp (by norm_num)
private theorem exists_933 (hm : 933 % 3 = 2) (hp : (2 * 933 + 1).Prime) : ∃ p : ℕ, p.Prime ∧ 933 ^ 2 < p ∧ p < (933 + 1) ^ 2 :=
  by exact absurd hm (by decide)
private theorem exists_934 (hm : 934 % 3 = 2) (hp : (2 * 934 + 1).Prime) : ∃ p : ℕ, p.Prime ∧ 934 ^ 2 < p ∧ p < (934 + 1) ^ 2 :=
  by exact absurd hm (by decide)
private theorem exists_935 (hm : 935 % 3 = 2) (hp : (2 * 935 + 1).Prime) : ∃ p : ℕ, p.Prime ∧ 935 ^ 2 < p ∧ p < (935 + 1) ^ 2 :=
  ⟨874229, by norm_num, by norm_num, by norm_num⟩
private theorem exists_936 (hm : 936 % 3 = 2) (hp : (2 * 936 + 1).Prime) : ∃ p : ℕ, p.Prime ∧ 936 ^ 2 < p ∧ p < (936 + 1) ^ 2 :=
  by exact absurd hm (by decide)
private theorem exists_937 (hm : 937 % 3 = 2) (hp : (2 * 937 + 1).Prime) : ∃ p : ℕ, p.Prime ∧ 937 ^ 2 < p ∧ p < (937 + 1) ^ 2 :=
  by exact absurd hm (by decide)
private theorem exists_938 (hm : 938 % 3 = 2) (hp : (2 * 938 + 1).Prime) : ∃ p : ℕ, p.Prime ∧ 938 ^ 2 < p ∧ p < (938 + 1) ^ 2 :=
  ⟨879859, by norm_num, by norm_num, by norm_num⟩
private theorem exists_939 (hm : 939 % 3 = 2) (hp : (2 * 939 + 1).Prime) : ∃ p : ℕ, p.Prime ∧ 939 ^ 2 < p ∧ p < (939 + 1) ^ 2 :=
  by exact absurd hm (by decide)
private theorem exists_940 (hm : 940 % 3 = 2) (hp : (2 * 940 + 1).Prime) : ∃ p : ℕ, p.Prime ∧ 940 ^ 2 < p ∧ p < (940 + 1) ^ 2 :=
  by exact absurd hm (by decide)
private theorem exists_941 (hm : 941 % 3 = 2) (hp : (2 * 941 + 1).Prime) : ∃ p : ℕ, p.Prime ∧ 941 ^ 2 < p ∧ p < (941 + 1) ^ 2 :=
  by exact absurd hp (by norm_num)
private theorem exists_942 (hm : 942 % 3 = 2) (hp : (2 * 942 + 1).Prime) : ∃ p : ℕ, p.Prime ∧ 942 ^ 2 < p ∧ p < (942 + 1) ^ 2 :=
  by exact absurd hm (by decide)
private theorem exists_943 (hm : 943 % 3 = 2) (hp : (2 * 943 + 1).Prime) : ∃ p : ℕ, p.Prime ∧ 943 ^ 2 < p ∧ p < (943 + 1) ^ 2 :=
  by exact absurd hm (by decide)
private theorem exists_944 (hm : 944 % 3 = 2) (hp : (2 * 944 + 1).Prime) : ∃ p : ℕ, p.Prime ∧ 944 ^ 2 < p ∧ p < (944 + 1) ^ 2 :=
  ⟨891151, by norm_num, by norm_num, by norm_num⟩
private theorem exists_945 (hm : 945 % 3 = 2) (hp : (2 * 945 + 1).Prime) : ∃ p : ℕ, p.Prime ∧ 945 ^ 2 < p ∧ p < (945 + 1) ^ 2 :=
  by exact absurd hm (by decide)
private theorem exists_946 (hm : 946 % 3 = 2) (hp : (2 * 946 + 1).Prime) : ∃ p : ℕ, p.Prime ∧ 946 ^ 2 < p ∧ p < (946 + 1) ^ 2 :=
  by exact absurd hm (by decide)
private theorem exists_947 (hm : 947 % 3 = 2) (hp : (2 * 947 + 1).Prime) : ∃ p : ℕ, p.Prime ∧ 947 ^ 2 < p ∧ p < (947 + 1) ^ 2 :=
  by exact absurd hp (by norm_num)
private theorem exists_948 (hm : 948 % 3 = 2) (hp : (2 * 948 + 1).Prime) : ∃ p : ℕ, p.Prime ∧ 948 ^ 2 < p ∧ p < (948 + 1) ^ 2 :=
  by exact absurd hm (by decide)
private theorem exists_949 (hm : 949 % 3 = 2) (hp : (2 * 949 + 1).Prime) : ∃ p : ℕ, p.Prime ∧ 949 ^ 2 < p ∧ p < (949 + 1) ^ 2 :=
  by exact absurd hm (by decide)
private theorem exists_950 (hm : 950 % 3 = 2) (hp : (2 * 950 + 1).Prime) : ∃ p : ℕ, p.Prime ∧ 950 ^ 2 < p ∧ p < (950 + 1) ^ 2 :=
  ⟨902501, by norm_num, by norm_num, by norm_num⟩

private theorem block_801_825 (k : ℕ) (hlo : 801 ≤ k) (hhi : k ≤ 825) (h0 : k % 3 = 2) (h1 : (2 * k + 1).Prime) :
    ∃ p : ℕ, p.Prime ∧ k ^ 2 < p ∧ p < (k + 1) ^ 2 := by
  interval_cases k
  · exact exists_801 h0 h1
  · exact exists_802 h0 h1
  · exact exists_803 h0 h1
  · exact exists_804 h0 h1
  · exact exists_805 h0 h1
  · exact exists_806 h0 h1
  · exact exists_807 h0 h1
  · exact exists_808 h0 h1
  · exact exists_809 h0 h1
  · exact exists_810 h0 h1
  · exact exists_811 h0 h1
  · exact exists_812 h0 h1
  · exact exists_813 h0 h1
  · exact exists_814 h0 h1
  · exact exists_815 h0 h1
  · exact exists_816 h0 h1
  · exact exists_817 h0 h1
  · exact exists_818 h0 h1
  · exact exists_819 h0 h1
  · exact exists_820 h0 h1
  · exact exists_821 h0 h1
  · exact exists_822 h0 h1
  · exact exists_823 h0 h1
  · exact exists_824 h0 h1
  · exact exists_825 h0 h1
private theorem block_826_850 (k : ℕ) (hlo : 826 ≤ k) (hhi : k ≤ 850) (h0 : k % 3 = 2) (h1 : (2 * k + 1).Prime) :
    ∃ p : ℕ, p.Prime ∧ k ^ 2 < p ∧ p < (k + 1) ^ 2 := by
  interval_cases k
  · exact exists_826 h0 h1
  · exact exists_827 h0 h1
  · exact exists_828 h0 h1
  · exact exists_829 h0 h1
  · exact exists_830 h0 h1
  · exact exists_831 h0 h1
  · exact exists_832 h0 h1
  · exact exists_833 h0 h1
  · exact exists_834 h0 h1
  · exact exists_835 h0 h1
  · exact exists_836 h0 h1
  · exact exists_837 h0 h1
  · exact exists_838 h0 h1
  · exact exists_839 h0 h1
  · exact exists_840 h0 h1
  · exact exists_841 h0 h1
  · exact exists_842 h0 h1
  · exact exists_843 h0 h1
  · exact exists_844 h0 h1
  · exact exists_845 h0 h1
  · exact exists_846 h0 h1
  · exact exists_847 h0 h1
  · exact exists_848 h0 h1
  · exact exists_849 h0 h1
  · exact exists_850 h0 h1
private theorem block_851_875 (k : ℕ) (hlo : 851 ≤ k) (hhi : k ≤ 875) (h0 : k % 3 = 2) (h1 : (2 * k + 1).Prime) :
    ∃ p : ℕ, p.Prime ∧ k ^ 2 < p ∧ p < (k + 1) ^ 2 := by
  interval_cases k
  · exact exists_851 h0 h1
  · exact exists_852 h0 h1
  · exact exists_853 h0 h1
  · exact exists_854 h0 h1
  · exact exists_855 h0 h1
  · exact exists_856 h0 h1
  · exact exists_857 h0 h1
  · exact exists_858 h0 h1
  · exact exists_859 h0 h1
  · exact exists_860 h0 h1
  · exact exists_861 h0 h1
  · exact exists_862 h0 h1
  · exact exists_863 h0 h1
  · exact exists_864 h0 h1
  · exact exists_865 h0 h1
  · exact exists_866 h0 h1
  · exact exists_867 h0 h1
  · exact exists_868 h0 h1
  · exact exists_869 h0 h1
  · exact exists_870 h0 h1
  · exact exists_871 h0 h1
  · exact exists_872 h0 h1
  · exact exists_873 h0 h1
  · exact exists_874 h0 h1
  · exact exists_875 h0 h1
private theorem block_876_900 (k : ℕ) (hlo : 876 ≤ k) (hhi : k ≤ 900) (h0 : k % 3 = 2) (h1 : (2 * k + 1).Prime) :
    ∃ p : ℕ, p.Prime ∧ k ^ 2 < p ∧ p < (k + 1) ^ 2 := by
  interval_cases k
  · exact exists_876 h0 h1
  · exact exists_877 h0 h1
  · exact exists_878 h0 h1
  · exact exists_879 h0 h1
  · exact exists_880 h0 h1
  · exact exists_881 h0 h1
  · exact exists_882 h0 h1
  · exact exists_883 h0 h1
  · exact exists_884 h0 h1
  · exact exists_885 h0 h1
  · exact exists_886 h0 h1
  · exact exists_887 h0 h1
  · exact exists_888 h0 h1
  · exact exists_889 h0 h1
  · exact exists_890 h0 h1
  · exact exists_891 h0 h1
  · exact exists_892 h0 h1
  · exact exists_893 h0 h1
  · exact exists_894 h0 h1
  · exact exists_895 h0 h1
  · exact exists_896 h0 h1
  · exact exists_897 h0 h1
  · exact exists_898 h0 h1
  · exact exists_899 h0 h1
  · exact exists_900 h0 h1
private theorem block_901_925 (k : ℕ) (hlo : 901 ≤ k) (hhi : k ≤ 925) (h0 : k % 3 = 2) (h1 : (2 * k + 1).Prime) :
    ∃ p : ℕ, p.Prime ∧ k ^ 2 < p ∧ p < (k + 1) ^ 2 := by
  interval_cases k
  · exact exists_901 h0 h1
  · exact exists_902 h0 h1
  · exact exists_903 h0 h1
  · exact exists_904 h0 h1
  · exact exists_905 h0 h1
  · exact exists_906 h0 h1
  · exact exists_907 h0 h1
  · exact exists_908 h0 h1
  · exact exists_909 h0 h1
  · exact exists_910 h0 h1
  · exact exists_911 h0 h1
  · exact exists_912 h0 h1
  · exact exists_913 h0 h1
  · exact exists_914 h0 h1
  · exact exists_915 h0 h1
  · exact exists_916 h0 h1
  · exact exists_917 h0 h1
  · exact exists_918 h0 h1
  · exact exists_919 h0 h1
  · exact exists_920 h0 h1
  · exact exists_921 h0 h1
  · exact exists_922 h0 h1
  · exact exists_923 h0 h1
  · exact exists_924 h0 h1
  · exact exists_925 h0 h1
private theorem block_926_950 (k : ℕ) (hlo : 926 ≤ k) (hhi : k ≤ 950) (h0 : k % 3 = 2) (h1 : (2 * k + 1).Prime) :
    ∃ p : ℕ, p.Prime ∧ k ^ 2 < p ∧ p < (k + 1) ^ 2 := by
  interval_cases k
  · exact exists_926 h0 h1
  · exact exists_927 h0 h1
  · exact exists_928 h0 h1
  · exact exists_929 h0 h1
  · exact exists_930 h0 h1
  · exact exists_931 h0 h1
  · exact exists_932 h0 h1
  · exact exists_933 h0 h1
  · exact exists_934 h0 h1
  · exact exists_935 h0 h1
  · exact exists_936 h0 h1
  · exact exists_937 h0 h1
  · exact exists_938 h0 h1
  · exact exists_939 h0 h1
  · exact exists_940 h0 h1
  · exact exists_941 h0 h1
  · exact exists_942 h0 h1
  · exact exists_943 h0 h1
  · exact exists_944 h0 h1
  · exact exists_945 h0 h1
  · exact exists_946 h0 h1
  · exact exists_947 h0 h1
  · exact exists_948 h0 h1
  · exact exists_949 h0 h1
  · exact exists_950 h0 h1

private theorem of_range (k : ℕ) (hlo : 801 ≤ k) (hN : k ≤ 950) (h0 : k % 3 = 2) (h1 : (2 * k + 1).Prime) :
    ∃ p : ℕ, p.Prime ∧ k ^ 2 < p ∧ p < (k + 1) ^ 2 := by
  rcases Nat.lt_or_ge k 826 with h826 | h826
  · exact block_801_825 k hlo (Nat.lt_succ_iff.mp h826) h0 h1
  rcases Nat.lt_or_ge k 851 with h851 | h851
  · exact block_826_850 k h826 (Nat.lt_succ_iff.mp h851) h0 h1
  rcases Nat.lt_or_ge k 876 with h876 | h876
  · exact block_851_875 k h851 (Nat.lt_succ_iff.mp h876) h0 h1
  rcases Nat.lt_or_ge k 901 with h901 | h901
  · exact block_876_900 k h876 (Nat.lt_succ_iff.mp h901) h0 h1
  rcases Nat.lt_or_ge k 926 with h926 | h926
  · exact block_901_925 k h901 (Nat.lt_succ_iff.mp h926) h0 h1
  exact block_926_950 k h926 hN h0 h1

def H1 : Prop := ∀ k : ℕ, 800 < k → k ≤ 950 → k % 3 = 2 → (2 * k + 1).Prime → ∃ p : ℕ, p.Prime ∧ k ^ 2 < p ∧ p < (k + 1) ^ 2

def H2 : Prop := ∀ k : ℕ, 950 < k → k % 3 = 2 → (2 * k + 1).Prime → ∃ p : ℕ, p.Prime ∧ k ^ 2 < p ∧ p < (k + 1) ^ 2

theorem H1_holds : H1 := by
  intro k hlo hhi h0 h1
  have hl : 801 ≤ k := by omega
  exact of_range k hl hhi h0 h1

theorem main : H1 → H2 → OMA.R_oeis_a111252_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 k hlo a0 a1
  by_cases hle : k ≤ 950
  · exact h1 k hlo hle a0 a1
  · exact h2 k (by omega) a0 a1

end OMA.R_oeis_a111252_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

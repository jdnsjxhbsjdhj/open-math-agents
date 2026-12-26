import OMAReductions.R_oeis_a132399_R2_H1_R1_H2_R1_H2_R1
import Mathlib

/-! Threshold split for H2 of oeis-a132399.R2.H1.R1.H2.R1.H2.R1 at n = 966 (cases in [817, 966]). -/

namespace OMA.R_oeis_a132399_R2_H1_R1_H2_R1_H2_R1_H2_R1

open OMA.S_oeis_a132399

private theorem exists_817 (he : Even 817) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 817 :=
  by rcases he with ⟨j, hj⟩; omega
private theorem exists_818 (he : Even 818) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 818 :=
  ⟨797, 6, Or.inr (by norm_num), by norm_num [T]⟩
private theorem exists_819 (he : Even 819) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 819 :=
  by rcases he with ⟨j, hj⟩; omega
private theorem exists_820 (he : Even 820) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 820 :=
  ⟨79, 38, Or.inr (by norm_num), by norm_num [T]⟩
private theorem exists_821 (he : Even 821) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 821 :=
  by rcases he with ⟨j, hj⟩; omega
private theorem exists_822 (he : Even 822) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 822 :=
  ⟨821, 1, Or.inr (by norm_num), by norm_num [T]⟩
private theorem exists_823 (he : Even 823) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 823 :=
  by rcases he with ⟨j, hj⟩; omega
private theorem exists_824 (he : Even 824) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 824 :=
  ⟨823, 1, Or.inr (by norm_num), by norm_num [T]⟩
private theorem exists_825 (he : Even 825) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 825 :=
  by rcases he with ⟨j, hj⟩; omega
private theorem exists_826 (he : Even 826) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 826 :=
  ⟨823, 2, Or.inr (by norm_num), by norm_num [T]⟩
private theorem exists_827 (he : Even 827) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 827 :=
  by rcases he with ⟨j, hj⟩; omega
private theorem exists_828 (he : Even 828) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 828 :=
  ⟨827, 1, Or.inr (by norm_num), by norm_num [T]⟩
private theorem exists_829 (he : Even 829) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 829 :=
  by rcases he with ⟨j, hj⟩; omega
private theorem exists_830 (he : Even 830) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 830 :=
  ⟨829, 1, Or.inr (by norm_num), by norm_num [T]⟩
private theorem exists_831 (he : Even 831) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 831 :=
  by rcases he with ⟨j, hj⟩; omega
private theorem exists_832 (he : Even 832) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 832 :=
  ⟨829, 2, Or.inr (by norm_num), by norm_num [T]⟩
private theorem exists_833 (he : Even 833) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 833 :=
  by rcases he with ⟨j, hj⟩; omega
private theorem exists_834 (he : Even 834) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 834 :=
  ⟨743, 13, Or.inr (by norm_num), by norm_num [T]⟩
private theorem exists_835 (he : Even 835) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 835 :=
  by rcases he with ⟨j, hj⟩; omega
private theorem exists_836 (he : Even 836) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 836 :=
  ⟨821, 5, Or.inr (by norm_num), by norm_num [T]⟩
private theorem exists_837 (he : Even 837) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 837 :=
  by rcases he with ⟨j, hj⟩; omega
private theorem exists_838 (he : Even 838) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 838 :=
  ⟨823, 5, Or.inr (by norm_num), by norm_num [T]⟩
private theorem exists_839 (he : Even 839) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 839 :=
  by rcases he with ⟨j, hj⟩; omega
private theorem exists_840 (he : Even 840) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 840 :=
  ⟨839, 1, Or.inr (by norm_num), by norm_num [T]⟩
private theorem exists_841 (he : Even 841) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 841 :=
  by rcases he with ⟨j, hj⟩; omega
private theorem exists_842 (he : Even 842) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 842 :=
  ⟨839, 2, Or.inr (by norm_num), by norm_num [T]⟩
private theorem exists_843 (he : Even 843) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 843 :=
  by rcases he with ⟨j, hj⟩; omega
private theorem exists_844 (he : Even 844) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 844 :=
  ⟨829, 5, Or.inr (by norm_num), by norm_num [T]⟩
private theorem exists_845 (he : Even 845) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 845 :=
  by rcases he with ⟨j, hj⟩; omega
private theorem exists_846 (he : Even 846) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 846 :=
  ⟨593, 22, Or.inr (by norm_num), by norm_num [T]⟩
private theorem exists_847 (he : Even 847) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 847 :=
  by rcases he with ⟨j, hj⟩; omega
private theorem exists_848 (he : Even 848) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 848 :=
  ⟨827, 6, Or.inr (by norm_num), by norm_num [T]⟩
private theorem exists_849 (he : Even 849) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 849 :=
  by rcases he with ⟨j, hj⟩; omega
private theorem exists_850 (he : Even 850) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 850 :=
  ⟨829, 6, Or.inr (by norm_num), by norm_num [T]⟩
private theorem exists_851 (he : Even 851) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 851 :=
  by rcases he with ⟨j, hj⟩; omega
private theorem exists_852 (he : Even 852) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 852 :=
  ⟨797, 10, Or.inr (by norm_num), by norm_num [T]⟩
private theorem exists_853 (he : Even 853) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 853 :=
  by rcases he with ⟨j, hj⟩; omega
private theorem exists_854 (he : Even 854) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 854 :=
  ⟨853, 1, Or.inr (by norm_num), by norm_num [T]⟩
private theorem exists_855 (he : Even 855) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 855 :=
  by rcases he with ⟨j, hj⟩; omega
private theorem exists_856 (he : Even 856) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 856 :=
  ⟨853, 2, Or.inr (by norm_num), by norm_num [T]⟩
private theorem exists_857 (he : Even 857) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 857 :=
  by rcases he with ⟨j, hj⟩; omega
private theorem exists_858 (he : Even 858) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 858 :=
  ⟨857, 1, Or.inr (by norm_num), by norm_num [T]⟩
private theorem exists_859 (he : Even 859) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 859 :=
  by rcases he with ⟨j, hj⟩; omega
private theorem exists_860 (he : Even 860) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 860 :=
  ⟨859, 1, Or.inr (by norm_num), by norm_num [T]⟩
private theorem exists_861 (he : Even 861) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 861 :=
  by rcases he with ⟨j, hj⟩; omega
private theorem exists_862 (he : Even 862) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 862 :=
  ⟨859, 2, Or.inr (by norm_num), by norm_num [T]⟩
private theorem exists_863 (he : Even 863) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 863 :=
  by rcases he with ⟨j, hj⟩; omega
private theorem exists_864 (he : Even 864) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 864 :=
  ⟨863, 1, Or.inr (by norm_num), by norm_num [T]⟩
private theorem exists_865 (he : Even 865) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 865 :=
  by rcases he with ⟨j, hj⟩; omega
private theorem exists_866 (he : Even 866) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 866 :=
  ⟨863, 2, Or.inr (by norm_num), by norm_num [T]⟩
private theorem exists_867 (he : Even 867) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 867 :=
  by rcases he with ⟨j, hj⟩; omega
private theorem exists_868 (he : Even 868) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 868 :=
  ⟨853, 5, Or.inr (by norm_num), by norm_num [T]⟩
private theorem exists_869 (he : Even 869) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 869 :=
  by rcases he with ⟨j, hj⟩; omega
private theorem exists_870 (he : Even 870) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 870 :=
  ⟨617, 22, Or.inr (by norm_num), by norm_num [T]⟩
private theorem exists_871 (he : Even 871) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 871 :=
  by rcases he with ⟨j, hj⟩; omega
private theorem exists_872 (he : Even 872) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 872 :=
  ⟨857, 5, Or.inr (by norm_num), by norm_num [T]⟩
private theorem exists_873 (he : Even 873) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 873 :=
  by rcases he with ⟨j, hj⟩; omega
private theorem exists_874 (he : Even 874) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 874 :=
  ⟨859, 5, Or.inr (by norm_num), by norm_num [T]⟩
private theorem exists_875 (he : Even 875) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 875 :=
  by rcases he with ⟨j, hj⟩; omega
private theorem exists_876 (he : Even 876) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 876 :=
  ⟨821, 10, Or.inr (by norm_num), by norm_num [T]⟩
private theorem exists_877 (he : Even 877) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 877 :=
  by rcases he with ⟨j, hj⟩; omega
private theorem exists_878 (he : Even 878) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 878 :=
  ⟨877, 1, Or.inr (by norm_num), by norm_num [T]⟩
private theorem exists_879 (he : Even 879) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 879 :=
  by rcases he with ⟨j, hj⟩; omega
private theorem exists_880 (he : Even 880) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 880 :=
  ⟨877, 2, Or.inr (by norm_num), by norm_num [T]⟩
private theorem exists_881 (he : Even 881) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 881 :=
  by rcases he with ⟨j, hj⟩; omega
private theorem exists_882 (he : Even 882) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 882 :=
  ⟨881, 1, Or.inr (by norm_num), by norm_num [T]⟩
private theorem exists_883 (he : Even 883) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 883 :=
  by rcases he with ⟨j, hj⟩; omega
private theorem exists_884 (he : Even 884) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 884 :=
  ⟨883, 1, Or.inr (by norm_num), by norm_num [T]⟩
private theorem exists_885 (he : Even 885) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 885 :=
  by rcases he with ⟨j, hj⟩; omega
private theorem exists_886 (he : Even 886) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 886 :=
  ⟨883, 2, Or.inr (by norm_num), by norm_num [T]⟩
private theorem exists_887 (he : Even 887) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 887 :=
  by rcases he with ⟨j, hj⟩; omega
private theorem exists_888 (he : Even 888) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 888 :=
  ⟨887, 1, Or.inr (by norm_num), by norm_num [T]⟩
private theorem exists_889 (he : Even 889) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 889 :=
  by rcases he with ⟨j, hj⟩; omega
private theorem exists_890 (he : Even 890) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 890 :=
  ⟨887, 2, Or.inr (by norm_num), by norm_num [T]⟩
private theorem exists_891 (he : Even 891) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 891 :=
  by rcases he with ⟨j, hj⟩; omega
private theorem exists_892 (he : Even 892) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 892 :=
  ⟨877, 5, Or.inr (by norm_num), by norm_num [T]⟩
private theorem exists_893 (he : Even 893) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 893 :=
  by rcases he with ⟨j, hj⟩; omega
private theorem exists_894 (he : Even 894) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 894 :=
  ⟨839, 10, Or.inr (by norm_num), by norm_num [T]⟩
private theorem exists_895 (he : Even 895) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 895 :=
  by rcases he with ⟨j, hj⟩; omega
private theorem exists_896 (he : Even 896) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 896 :=
  ⟨881, 5, Or.inr (by norm_num), by norm_num [T]⟩
private theorem exists_897 (he : Even 897) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 897 :=
  by rcases he with ⟨j, hj⟩; omega
private theorem exists_898 (he : Even 898) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 898 :=
  ⟨883, 5, Or.inr (by norm_num), by norm_num [T]⟩
private theorem exists_899 (he : Even 899) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 899 :=
  by rcases he with ⟨j, hj⟩; omega
private theorem exists_900 (he : Even 900) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 900 :=
  ⟨809, 13, Or.inr (by norm_num), by norm_num [T]⟩
private theorem exists_901 (he : Even 901) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 901 :=
  by rcases he with ⟨j, hj⟩; omega
private theorem exists_902 (he : Even 902) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 902 :=
  ⟨887, 5, Or.inr (by norm_num), by norm_num [T]⟩
private theorem exists_903 (he : Even 903) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 903 :=
  by rcases he with ⟨j, hj⟩; omega
private theorem exists_904 (he : Even 904) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 904 :=
  ⟨883, 6, Or.inr (by norm_num), by norm_num [T]⟩
private theorem exists_905 (he : Even 905) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 905 :=
  by rcases he with ⟨j, hj⟩; omega
private theorem exists_906 (he : Even 906) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 906 :=
  ⟨653, 22, Or.inr (by norm_num), by norm_num [T]⟩
private theorem exists_907 (he : Even 907) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 907 :=
  by rcases he with ⟨j, hj⟩; omega
private theorem exists_908 (he : Even 908) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 908 :=
  ⟨907, 1, Or.inr (by norm_num), by norm_num [T]⟩
private theorem exists_909 (he : Even 909) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 909 :=
  by rcases he with ⟨j, hj⟩; omega
private theorem exists_910 (he : Even 910) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 910 :=
  ⟨907, 2, Or.inr (by norm_num), by norm_num [T]⟩
private theorem exists_911 (he : Even 911) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 911 :=
  by rcases he with ⟨j, hj⟩; omega
private theorem exists_912 (he : Even 912) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 912 :=
  ⟨911, 1, Or.inr (by norm_num), by norm_num [T]⟩
private theorem exists_913 (he : Even 913) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 913 :=
  by rcases he with ⟨j, hj⟩; omega
private theorem exists_914 (he : Even 914) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 914 :=
  ⟨911, 2, Or.inr (by norm_num), by norm_num [T]⟩
private theorem exists_915 (he : Even 915) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 915 :=
  by rcases he with ⟨j, hj⟩; omega
private theorem exists_916 (he : Even 916) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 916 :=
  ⟨811, 14, Or.inr (by norm_num), by norm_num [T]⟩
private theorem exists_917 (he : Even 917) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 917 :=
  by rcases he with ⟨j, hj⟩; omega
private theorem exists_918 (he : Even 918) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 918 :=
  ⟨863, 10, Or.inr (by norm_num), by norm_num [T]⟩
private theorem exists_919 (he : Even 919) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 919 :=
  by rcases he with ⟨j, hj⟩; omega
private theorem exists_920 (he : Even 920) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 920 :=
  ⟨919, 1, Or.inr (by norm_num), by norm_num [T]⟩
private theorem exists_921 (he : Even 921) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 921 :=
  by rcases he with ⟨j, hj⟩; omega
private theorem exists_922 (he : Even 922) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 922 :=
  ⟨919, 2, Or.inr (by norm_num), by norm_num [T]⟩
private theorem exists_923 (he : Even 923) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 923 :=
  by rcases he with ⟨j, hj⟩; omega
private theorem exists_924 (he : Even 924) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 924 :=
  ⟨599, 25, Or.inr (by norm_num), by norm_num [T]⟩
private theorem exists_925 (he : Even 925) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 925 :=
  by rcases he with ⟨j, hj⟩; omega
private theorem exists_926 (he : Even 926) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 926 :=
  ⟨911, 5, Or.inr (by norm_num), by norm_num [T]⟩
private theorem exists_927 (he : Even 927) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 927 :=
  by rcases he with ⟨j, hj⟩; omega
private theorem exists_928 (he : Even 928) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 928 :=
  ⟨907, 6, Or.inr (by norm_num), by norm_num [T]⟩
private theorem exists_929 (he : Even 929) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 929 :=
  by rcases he with ⟨j, hj⟩; omega
private theorem exists_930 (he : Even 930) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 930 :=
  ⟨929, 1, Or.inr (by norm_num), by norm_num [T]⟩
private theorem exists_931 (he : Even 931) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 931 :=
  by rcases he with ⟨j, hj⟩; omega
private theorem exists_932 (he : Even 932) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 932 :=
  ⟨929, 2, Or.inr (by norm_num), by norm_num [T]⟩
private theorem exists_933 (he : Even 933) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 933 :=
  by rcases he with ⟨j, hj⟩; omega
private theorem exists_934 (he : Even 934) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 934 :=
  ⟨919, 5, Or.inr (by norm_num), by norm_num [T]⟩
private theorem exists_935 (he : Even 935) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 935 :=
  by rcases he with ⟨j, hj⟩; omega
private theorem exists_936 (he : Even 936) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 936 :=
  ⟨881, 10, Or.inr (by norm_num), by norm_num [T]⟩
private theorem exists_937 (he : Even 937) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 937 :=
  by rcases he with ⟨j, hj⟩; omega
private theorem exists_938 (he : Even 938) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 938 :=
  ⟨937, 1, Or.inr (by norm_num), by norm_num [T]⟩
private theorem exists_939 (he : Even 939) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 939 :=
  by rcases he with ⟨j, hj⟩; omega
private theorem exists_940 (he : Even 940) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 940 :=
  ⟨937, 2, Or.inr (by norm_num), by norm_num [T]⟩
private theorem exists_941 (he : Even 941) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 941 :=
  by rcases he with ⟨j, hj⟩; omega
private theorem exists_942 (he : Even 942) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 942 :=
  ⟨941, 1, Or.inr (by norm_num), by norm_num [T]⟩
private theorem exists_943 (he : Even 943) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 943 :=
  by rcases he with ⟨j, hj⟩; omega
private theorem exists_944 (he : Even 944) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 944 :=
  ⟨941, 2, Or.inr (by norm_num), by norm_num [T]⟩
private theorem exists_945 (he : Even 945) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 945 :=
  by rcases he with ⟨j, hj⟩; omega
private theorem exists_946 (he : Even 946) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 946 :=
  ⟨43, 42, Or.inr (by norm_num), by norm_num [T]⟩
private theorem exists_947 (he : Even 947) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 947 :=
  by rcases he with ⟨j, hj⟩; omega
private theorem exists_948 (he : Even 948) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 948 :=
  ⟨947, 1, Or.inr (by norm_num), by norm_num [T]⟩
private theorem exists_949 (he : Even 949) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 949 :=
  by rcases he with ⟨j, hj⟩; omega
private theorem exists_950 (he : Even 950) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 950 :=
  ⟨947, 2, Or.inr (by norm_num), by norm_num [T]⟩
private theorem exists_951 (he : Even 951) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 951 :=
  by rcases he with ⟨j, hj⟩; omega
private theorem exists_952 (he : Even 952) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 952 :=
  ⟨937, 5, Or.inr (by norm_num), by norm_num [T]⟩
private theorem exists_953 (he : Even 953) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 953 :=
  by rcases he with ⟨j, hj⟩; omega
private theorem exists_954 (he : Even 954) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 954 :=
  ⟨953, 1, Or.inr (by norm_num), by norm_num [T]⟩
private theorem exists_955 (he : Even 955) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 955 :=
  by rcases he with ⟨j, hj⟩; omega
private theorem exists_956 (he : Even 956) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 956 :=
  ⟨953, 2, Or.inr (by norm_num), by norm_num [T]⟩
private theorem exists_957 (he : Even 957) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 957 :=
  by rcases he with ⟨j, hj⟩; omega
private theorem exists_958 (he : Even 958) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 958 :=
  ⟨937, 6, Or.inr (by norm_num), by norm_num [T]⟩
private theorem exists_959 (he : Even 959) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 959 :=
  by rcases he with ⟨j, hj⟩; omega
private theorem exists_960 (he : Even 960) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 960 :=
  ⟨257, 37, Or.inr (by norm_num), by norm_num [T]⟩
private theorem exists_961 (he : Even 961) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 961 :=
  by rcases he with ⟨j, hj⟩; omega
private theorem exists_962 (he : Even 962) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 962 :=
  ⟨947, 5, Or.inr (by norm_num), by norm_num [T]⟩
private theorem exists_963 (he : Even 963) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 963 :=
  by rcases he with ⟨j, hj⟩; omega
private theorem exists_964 (he : Even 964) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 964 :=
  ⟨919, 9, Or.inr (by norm_num), by norm_num [T]⟩
private theorem exists_965 (he : Even 965) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 965 :=
  by rcases he with ⟨j, hj⟩; omega
private theorem exists_966 (he : Even 966) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 966 :=
  ⟨911, 10, Or.inr (by norm_num), by norm_num [T]⟩

private theorem block_817_841 (n : ℕ) (hlo : 817 ≤ n) (hhi : n ≤ 841) (h0 : Even n) :
    ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = n := by
  interval_cases n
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
private theorem block_842_866 (n : ℕ) (hlo : 842 ≤ n) (hhi : n ≤ 866) (h0 : Even n) :
    ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = n := by
  interval_cases n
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
private theorem block_867_891 (n : ℕ) (hlo : 867 ≤ n) (hhi : n ≤ 891) (h0 : Even n) :
    ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = n := by
  interval_cases n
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
private theorem block_892_916 (n : ℕ) (hlo : 892 ≤ n) (hhi : n ≤ 916) (h0 : Even n) :
    ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = n := by
  interval_cases n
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
private theorem block_917_941 (n : ℕ) (hlo : 917 ≤ n) (hhi : n ≤ 941) (h0 : Even n) :
    ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = n := by
  interval_cases n
  · exact exists_917 h0
  · exact exists_918 h0
  · exact exists_919 h0
  · exact exists_920 h0
  · exact exists_921 h0
  · exact exists_922 h0
  · exact exists_923 h0
  · exact exists_924 h0
  · exact exists_925 h0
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
private theorem block_942_966 (n : ℕ) (hlo : 942 ≤ n) (hhi : n ≤ 966) (h0 : Even n) :
    ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = n := by
  interval_cases n
  · exact exists_942 h0
  · exact exists_943 h0
  · exact exists_944 h0
  · exact exists_945 h0
  · exact exists_946 h0
  · exact exists_947 h0
  · exact exists_948 h0
  · exact exists_949 h0
  · exact exists_950 h0
  · exact exists_951 h0
  · exact exists_952 h0
  · exact exists_953 h0
  · exact exists_954 h0
  · exact exists_955 h0
  · exact exists_956 h0
  · exact exists_957 h0
  · exact exists_958 h0
  · exact exists_959 h0
  · exact exists_960 h0
  · exact exists_961 h0
  · exact exists_962 h0
  · exact exists_963 h0
  · exact exists_964 h0
  · exact exists_965 h0
  · exact exists_966 h0

private theorem of_range (n : ℕ) (hlo : 817 ≤ n) (hN : n ≤ 966) (h0 : Even n) :
    ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = n := by
  rcases Nat.lt_or_ge n 842 with h842 | h842
  · exact block_817_841 n hlo (Nat.lt_succ_iff.mp h842) h0
  rcases Nat.lt_or_ge n 867 with h867 | h867
  · exact block_842_866 n h842 (Nat.lt_succ_iff.mp h867) h0
  rcases Nat.lt_or_ge n 892 with h892 | h892
  · exact block_867_891 n h867 (Nat.lt_succ_iff.mp h892) h0
  rcases Nat.lt_or_ge n 917 with h917 | h917
  · exact block_892_916 n h892 (Nat.lt_succ_iff.mp h917) h0
  rcases Nat.lt_or_ge n 942 with h942 | h942
  · exact block_917_941 n h917 (Nat.lt_succ_iff.mp h942) h0
  exact block_942_966 n h942 hN h0

def H1 : Prop := ∀ n : ℕ, 816 < n → n ≤ 966 → Even n → ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = n

def H2 : Prop := ∀ n : ℕ, 966 < n → Even n → ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = n

theorem H1_holds : H1 := by
  intro n hlo hhi h0
  have hl : 817 ≤ n := by omega
  exact of_range n hl hhi h0

theorem main : H1 → H2 → OMA.R_oeis_a132399_R2_H1_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 n hlo a0
  by_cases hle : n ≤ 966
  · exact h1 n hlo hle a0
  · exact h2 n (by omega) a0

end OMA.R_oeis_a132399_R2_H1_R1_H2_R1_H2_R1_H2_R1

import OMAReductions.R_oeis_a132399_R2_H2_R1_H2_R1_H2_R1
import Mathlib

/-! Threshold split for H2 of oeis-a132399.R2.H2.R1.H2.R1.H2.R1 at n = 966 (cases in [817, 966]). -/

namespace OMA.R_oeis_a132399_R2_H2_R1_H2_R1_H2_R1_H2_R1

open OMA.S_oeis_a132399

private theorem exists_817 (ho : Odd 817) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 817 :=
  ⟨811, 3, Or.inr (by norm_num), by norm_num [T]⟩
private theorem exists_818 (ho : Odd 818) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 818 :=
  by rcases ho with ⟨j, hj⟩; omega
private theorem exists_819 (ho : Odd 819) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 819 :=
  ⟨809, 4, Or.inr (by norm_num), by norm_num [T]⟩
private theorem exists_820 (ho : Odd 820) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 820 :=
  by rcases ho with ⟨j, hj⟩; omega
private theorem exists_821 (ho : Odd 821) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 821 :=
  ⟨821, 0, Or.inr (by norm_num), by norm_num [T]⟩
private theorem exists_822 (ho : Odd 822) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 822 :=
  by rcases ho with ⟨j, hj⟩; omega
private theorem exists_823 (ho : Odd 823) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 823 :=
  ⟨823, 0, Or.inr (by norm_num), by norm_num [T]⟩
private theorem exists_824 (ho : Odd 824) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 824 :=
  by rcases ho with ⟨j, hj⟩; omega
private theorem exists_825 (ho : Odd 825) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 825 :=
  ⟨797, 7, Or.inr (by norm_num), by norm_num [T]⟩
private theorem exists_826 (ho : Odd 826) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 826 :=
  by rcases ho with ⟨j, hj⟩; omega
private theorem exists_827 (ho : Odd 827) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 827 :=
  ⟨827, 0, Or.inr (by norm_num), by norm_num [T]⟩
private theorem exists_828 (ho : Odd 828) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 828 :=
  by rcases ho with ⟨j, hj⟩; omega
private theorem exists_829 (ho : Odd 829) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 829 :=
  ⟨829, 0, Or.inr (by norm_num), by norm_num [T]⟩
private theorem exists_830 (ho : Odd 830) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 830 :=
  by rcases ho with ⟨j, hj⟩; omega
private theorem exists_831 (ho : Odd 831) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 831 :=
  ⟨821, 4, Or.inr (by norm_num), by norm_num [T]⟩
private theorem exists_832 (ho : Odd 832) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 832 :=
  by rcases ho with ⟨j, hj⟩; omega
private theorem exists_833 (ho : Odd 833) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 833 :=
  ⟨827, 3, Or.inr (by norm_num), by norm_num [T]⟩
private theorem exists_834 (ho : Odd 834) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 834 :=
  by rcases ho with ⟨j, hj⟩; omega
private theorem exists_835 (ho : Odd 835) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 835 :=
  ⟨829, 3, Or.inr (by norm_num), by norm_num [T]⟩
private theorem exists_836 (ho : Odd 836) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 836 :=
  by rcases ho with ⟨j, hj⟩; omega
private theorem exists_837 (ho : Odd 837) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 837 :=
  ⟨827, 4, Or.inr (by norm_num), by norm_num [T]⟩
private theorem exists_838 (ho : Odd 838) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 838 :=
  by rcases ho with ⟨j, hj⟩; omega
private theorem exists_839 (ho : Odd 839) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 839 :=
  ⟨839, 0, Or.inr (by norm_num), by norm_num [T]⟩
private theorem exists_840 (ho : Odd 840) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 840 :=
  by rcases ho with ⟨j, hj⟩; omega
private theorem exists_841 (ho : Odd 841) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 841 :=
  ⟨631, 20, Or.inr (by norm_num), by norm_num [T]⟩
private theorem exists_842 (ho : Odd 842) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 842 :=
  by rcases ho with ⟨j, hj⟩; omega
private theorem exists_843 (ho : Odd 843) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 843 :=
  ⟨653, 19, Or.inr (by norm_num), by norm_num [T]⟩
private theorem exists_844 (ho : Odd 844) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 844 :=
  by rcases ho with ⟨j, hj⟩; omega
private theorem exists_845 (ho : Odd 845) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 845 :=
  ⟨839, 3, Or.inr (by norm_num), by norm_num [T]⟩
private theorem exists_846 (ho : Odd 846) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 846 :=
  by rcases ho with ⟨j, hj⟩; omega
private theorem exists_847 (ho : Odd 847) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 847 :=
  ⟨811, 8, Or.inr (by norm_num), by norm_num [T]⟩
private theorem exists_848 (ho : Odd 848) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 848 :=
  by rcases ho with ⟨j, hj⟩; omega
private theorem exists_849 (ho : Odd 849) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 849 :=
  ⟨839, 4, Or.inr (by norm_num), by norm_num [T]⟩
private theorem exists_850 (ho : Odd 850) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 850 :=
  by rcases ho with ⟨j, hj⟩; omega
private theorem exists_851 (ho : Odd 851) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 851 :=
  ⟨823, 7, Or.inr (by norm_num), by norm_num [T]⟩
private theorem exists_852 (ho : Odd 852) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 852 :=
  by rcases ho with ⟨j, hj⟩; omega
private theorem exists_853 (ho : Odd 853) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 853 :=
  ⟨853, 0, Or.inr (by norm_num), by norm_num [T]⟩
private theorem exists_854 (ho : Odd 854) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 854 :=
  by rcases ho with ⟨j, hj⟩; omega
private theorem exists_855 (ho : Odd 855) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 855 :=
  ⟨827, 7, Or.inr (by norm_num), by norm_num [T]⟩
private theorem exists_856 (ho : Odd 856) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 856 :=
  by rcases ho with ⟨j, hj⟩; omega
private theorem exists_857 (ho : Odd 857) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 857 :=
  ⟨857, 0, Or.inr (by norm_num), by norm_num [T]⟩
private theorem exists_858 (ho : Odd 858) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 858 :=
  by rcases ho with ⟨j, hj⟩; omega
private theorem exists_859 (ho : Odd 859) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 859 :=
  ⟨859, 0, Or.inr (by norm_num), by norm_num [T]⟩
private theorem exists_860 (ho : Odd 860) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 860 :=
  by rcases ho with ⟨j, hj⟩; omega
private theorem exists_861 (ho : Odd 861) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 861 :=
  ⟨41, 40, Or.inr (by norm_num), by norm_num [T]⟩
private theorem exists_862 (ho : Odd 862) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 862 :=
  by rcases ho with ⟨j, hj⟩; omega
private theorem exists_863 (ho : Odd 863) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 863 :=
  ⟨863, 0, Or.inr (by norm_num), by norm_num [T]⟩
private theorem exists_864 (ho : Odd 864) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 864 :=
  by rcases ho with ⟨j, hj⟩; omega
private theorem exists_865 (ho : Odd 865) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 865 :=
  ⟨859, 3, Or.inr (by norm_num), by norm_num [T]⟩
private theorem exists_866 (ho : Odd 866) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 866 :=
  by rcases ho with ⟨j, hj⟩; omega
private theorem exists_867 (ho : Odd 867) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 867 :=
  ⟨857, 4, Or.inr (by norm_num), by norm_num [T]⟩
private theorem exists_868 (ho : Odd 868) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 868 :=
  by rcases ho with ⟨j, hj⟩; omega
private theorem exists_869 (ho : Odd 869) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 869 :=
  ⟨863, 3, Or.inr (by norm_num), by norm_num [T]⟩
private theorem exists_870 (ho : Odd 870) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 870 :=
  by rcases ho with ⟨j, hj⟩; omega
private theorem exists_871 (ho : Odd 871) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 871 :=
  ⟨751, 15, Or.inr (by norm_num), by norm_num [T]⟩
private theorem exists_872 (ho : Odd 872) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 872 :=
  by rcases ho with ⟨j, hj⟩; omega
private theorem exists_873 (ho : Odd 873) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 873 :=
  ⟨863, 4, Or.inr (by norm_num), by norm_num [T]⟩
private theorem exists_874 (ho : Odd 874) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 874 :=
  by rcases ho with ⟨j, hj⟩; omega
private theorem exists_875 (ho : Odd 875) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 875 :=
  ⟨839, 8, Or.inr (by norm_num), by norm_num [T]⟩
private theorem exists_876 (ho : Odd 876) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 876 :=
  by rcases ho with ⟨j, hj⟩; omega
private theorem exists_877 (ho : Odd 877) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 877 :=
  ⟨877, 0, Or.inr (by norm_num), by norm_num [T]⟩
private theorem exists_878 (ho : Odd 878) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 878 :=
  by rcases ho with ⟨j, hj⟩; omega
private theorem exists_879 (ho : Odd 879) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 879 :=
  ⟨743, 16, Or.inr (by norm_num), by norm_num [T]⟩
private theorem exists_880 (ho : Odd 880) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 880 :=
  by rcases ho with ⟨j, hj⟩; omega
private theorem exists_881 (ho : Odd 881) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 881 :=
  ⟨881, 0, Or.inr (by norm_num), by norm_num [T]⟩
private theorem exists_882 (ho : Odd 882) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 882 :=
  by rcases ho with ⟨j, hj⟩; omega
private theorem exists_883 (ho : Odd 883) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 883 :=
  ⟨883, 0, Or.inr (by norm_num), by norm_num [T]⟩
private theorem exists_884 (ho : Odd 884) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 884 :=
  by rcases ho with ⟨j, hj⟩; omega
private theorem exists_885 (ho : Odd 885) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 885 :=
  ⟨857, 7, Or.inr (by norm_num), by norm_num [T]⟩
private theorem exists_886 (ho : Odd 886) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 886 :=
  by rcases ho with ⟨j, hj⟩; omega
private theorem exists_887 (ho : Odd 887) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 887 :=
  ⟨887, 0, Or.inr (by norm_num), by norm_num [T]⟩
private theorem exists_888 (ho : Odd 888) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 888 :=
  by rcases ho with ⟨j, hj⟩; omega
private theorem exists_889 (ho : Odd 889) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 889 :=
  ⟨883, 3, Or.inr (by norm_num), by norm_num [T]⟩
private theorem exists_890 (ho : Odd 890) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 890 :=
  by rcases ho with ⟨j, hj⟩; omega
private theorem exists_891 (ho : Odd 891) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 891 :=
  ⟨881, 4, Or.inr (by norm_num), by norm_num [T]⟩
private theorem exists_892 (ho : Odd 892) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 892 :=
  by rcases ho with ⟨j, hj⟩; omega
private theorem exists_893 (ho : Odd 893) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 893 :=
  ⟨887, 3, Or.inr (by norm_num), by norm_num [T]⟩
private theorem exists_894 (ho : Odd 894) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 894 :=
  by rcases ho with ⟨j, hj⟩; omega
private theorem exists_895 (ho : Odd 895) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 895 :=
  ⟨859, 8, Or.inr (by norm_num), by norm_num [T]⟩
private theorem exists_896 (ho : Odd 896) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 896 :=
  by rcases ho with ⟨j, hj⟩; omega
private theorem exists_897 (ho : Odd 897) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 897 :=
  ⟨887, 4, Or.inr (by norm_num), by norm_num [T]⟩
private theorem exists_898 (ho : Odd 898) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 898 :=
  by rcases ho with ⟨j, hj⟩; omega
private theorem exists_899 (ho : Odd 899) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 899 :=
  ⟨863, 8, Or.inr (by norm_num), by norm_num [T]⟩
private theorem exists_900 (ho : Odd 900) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 900 :=
  by rcases ho with ⟨j, hj⟩; omega
private theorem exists_901 (ho : Odd 901) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 901 :=
  ⟨823, 12, Or.inr (by norm_num), by norm_num [T]⟩
private theorem exists_902 (ho : Odd 902) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 902 :=
  by rcases ho with ⟨j, hj⟩; omega
private theorem exists_903 (ho : Odd 903) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 903 :=
  ⟨83, 40, Or.inr (by norm_num), by norm_num [T]⟩
private theorem exists_904 (ho : Odd 904) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 904 :=
  by rcases ho with ⟨j, hj⟩; omega
private theorem exists_905 (ho : Odd 905) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 905 :=
  ⟨877, 7, Or.inr (by norm_num), by norm_num [T]⟩
private theorem exists_906 (ho : Odd 906) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 906 :=
  by rcases ho with ⟨j, hj⟩; omega
private theorem exists_907 (ho : Odd 907) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 907 :=
  ⟨907, 0, Or.inr (by norm_num), by norm_num [T]⟩
private theorem exists_908 (ho : Odd 908) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 908 :=
  by rcases ho with ⟨j, hj⟩; omega
private theorem exists_909 (ho : Odd 909) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 909 :=
  ⟨881, 7, Or.inr (by norm_num), by norm_num [T]⟩
private theorem exists_910 (ho : Odd 910) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 910 :=
  by rcases ho with ⟨j, hj⟩; omega
private theorem exists_911 (ho : Odd 911) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 911 :=
  ⟨911, 0, Or.inr (by norm_num), by norm_num [T]⟩
private theorem exists_912 (ho : Odd 912) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 912 :=
  by rcases ho with ⟨j, hj⟩; omega
private theorem exists_913 (ho : Odd 913) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 913 :=
  ⟨907, 3, Or.inr (by norm_num), by norm_num [T]⟩
private theorem exists_914 (ho : Odd 914) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 914 :=
  by rcases ho with ⟨j, hj⟩; omega
private theorem exists_915 (ho : Odd 915) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 915 :=
  ⟨887, 7, Or.inr (by norm_num), by norm_num [T]⟩
private theorem exists_916 (ho : Odd 916) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 916 :=
  by rcases ho with ⟨j, hj⟩; omega
private theorem exists_917 (ho : Odd 917) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 917 :=
  ⟨911, 3, Or.inr (by norm_num), by norm_num [T]⟩
private theorem exists_918 (ho : Odd 918) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 918 :=
  by rcases ho with ⟨j, hj⟩; omega
private theorem exists_919 (ho : Odd 919) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 919 :=
  ⟨919, 0, Or.inr (by norm_num), by norm_num [T]⟩
private theorem exists_920 (ho : Odd 920) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 920 :=
  by rcases ho with ⟨j, hj⟩; omega
private theorem exists_921 (ho : Odd 921) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 921 :=
  ⟨911, 4, Or.inr (by norm_num), by norm_num [T]⟩
private theorem exists_922 (ho : Odd 922) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 922 :=
  by rcases ho with ⟨j, hj⟩; omega
private theorem exists_923 (ho : Odd 923) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 923 :=
  ⟨887, 8, Or.inr (by norm_num), by norm_num [T]⟩
private theorem exists_924 (ho : Odd 924) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 924 :=
  by rcases ho with ⟨j, hj⟩; omega
private theorem exists_925 (ho : Odd 925) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 925 :=
  ⟨919, 3, Or.inr (by norm_num), by norm_num [T]⟩
private theorem exists_926 (ho : Odd 926) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 926 :=
  by rcases ho with ⟨j, hj⟩; omega
private theorem exists_927 (ho : Odd 927) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 927 :=
  ⟨521, 28, Or.inr (by norm_num), by norm_num [T]⟩
private theorem exists_928 (ho : Odd 928) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 928 :=
  by rcases ho with ⟨j, hj⟩; omega
private theorem exists_929 (ho : Odd 929) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 929 :=
  ⟨929, 0, Or.inr (by norm_num), by norm_num [T]⟩
private theorem exists_930 (ho : Odd 930) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 930 :=
  by rcases ho with ⟨j, hj⟩; omega
private theorem exists_931 (ho : Odd 931) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 931 :=
  ⟨853, 12, Or.inr (by norm_num), by norm_num [T]⟩
private theorem exists_932 (ho : Odd 932) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 932 :=
  by rcases ho with ⟨j, hj⟩; omega
private theorem exists_933 (ho : Odd 933) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 933 :=
  ⟨797, 16, Or.inr (by norm_num), by norm_num [T]⟩
private theorem exists_934 (ho : Odd 934) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 934 :=
  by rcases ho with ⟨j, hj⟩; omega
private theorem exists_935 (ho : Odd 935) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 935 :=
  ⟨929, 3, Or.inr (by norm_num), by norm_num [T]⟩
private theorem exists_936 (ho : Odd 936) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 936 :=
  by rcases ho with ⟨j, hj⟩; omega
private theorem exists_937 (ho : Odd 937) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 937 :=
  ⟨937, 0, Or.inr (by norm_num), by norm_num [T]⟩
private theorem exists_938 (ho : Odd 938) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 938 :=
  by rcases ho with ⟨j, hj⟩; omega
private theorem exists_939 (ho : Odd 939) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 939 :=
  ⟨929, 4, Or.inr (by norm_num), by norm_num [T]⟩
private theorem exists_940 (ho : Odd 940) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 940 :=
  by rcases ho with ⟨j, hj⟩; omega
private theorem exists_941 (ho : Odd 941) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 941 :=
  ⟨941, 0, Or.inr (by norm_num), by norm_num [T]⟩
private theorem exists_942 (ho : Odd 942) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 942 :=
  by rcases ho with ⟨j, hj⟩; omega
private theorem exists_943 (ho : Odd 943) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 943 :=
  ⟨937, 3, Or.inr (by norm_num), by norm_num [T]⟩
private theorem exists_944 (ho : Odd 944) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 944 :=
  by rcases ho with ⟨j, hj⟩; omega
private theorem exists_945 (ho : Odd 945) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 945 :=
  ⟨809, 16, Or.inr (by norm_num), by norm_num [T]⟩
private theorem exists_946 (ho : Odd 946) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 946 :=
  by rcases ho with ⟨j, hj⟩; omega
private theorem exists_947 (ho : Odd 947) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 947 :=
  ⟨947, 0, Or.inr (by norm_num), by norm_num [T]⟩
private theorem exists_948 (ho : Odd 948) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 948 :=
  by rcases ho with ⟨j, hj⟩; omega
private theorem exists_949 (ho : Odd 949) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 949 :=
  ⟨883, 11, Or.inr (by norm_num), by norm_num [T]⟩
private theorem exists_950 (ho : Odd 950) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 950 :=
  by rcases ho with ⟨j, hj⟩; omega
private theorem exists_951 (ho : Odd 951) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 951 :=
  ⟨941, 4, Or.inr (by norm_num), by norm_num [T]⟩
private theorem exists_952 (ho : Odd 952) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 952 :=
  by rcases ho with ⟨j, hj⟩; omega
private theorem exists_953 (ho : Odd 953) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 953 :=
  ⟨953, 0, Or.inr (by norm_num), by norm_num [T]⟩
private theorem exists_954 (ho : Odd 954) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 954 :=
  by rcases ho with ⟨j, hj⟩; omega
private theorem exists_955 (ho : Odd 955) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 955 :=
  ⟨919, 8, Or.inr (by norm_num), by norm_num [T]⟩
private theorem exists_956 (ho : Odd 956) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 956 :=
  by rcases ho with ⟨j, hj⟩; omega
private theorem exists_957 (ho : Odd 957) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 957 :=
  ⟨947, 4, Or.inr (by norm_num), by norm_num [T]⟩
private theorem exists_958 (ho : Odd 958) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 958 :=
  by rcases ho with ⟨j, hj⟩; omega
private theorem exists_959 (ho : Odd 959) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 959 :=
  ⟨953, 3, Or.inr (by norm_num), by norm_num [T]⟩
private theorem exists_960 (ho : Odd 960) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 960 :=
  by rcases ho with ⟨j, hj⟩; omega
private theorem exists_961 (ho : Odd 961) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 961 :=
  ⟨883, 12, Or.inr (by norm_num), by norm_num [T]⟩
private theorem exists_962 (ho : Odd 962) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 962 :=
  by rcases ho with ⟨j, hj⟩; omega
private theorem exists_963 (ho : Odd 963) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 963 :=
  ⟨953, 4, Or.inr (by norm_num), by norm_num [T]⟩
private theorem exists_964 (ho : Odd 964) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 964 :=
  by rcases ho with ⟨j, hj⟩; omega
private theorem exists_965 (ho : Odd 965) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 965 :=
  ⟨937, 7, Or.inr (by norm_num), by norm_num [T]⟩
private theorem exists_966 (ho : Odd 966) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 966 :=
  by rcases ho with ⟨j, hj⟩; omega

private theorem block_817_841 (n : ℕ) (hlo : 817 ≤ n) (hhi : n ≤ 841) (h0 : Odd n) :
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
private theorem block_842_866 (n : ℕ) (hlo : 842 ≤ n) (hhi : n ≤ 866) (h0 : Odd n) :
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
private theorem block_867_891 (n : ℕ) (hlo : 867 ≤ n) (hhi : n ≤ 891) (h0 : Odd n) :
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
private theorem block_892_916 (n : ℕ) (hlo : 892 ≤ n) (hhi : n ≤ 916) (h0 : Odd n) :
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
private theorem block_917_941 (n : ℕ) (hlo : 917 ≤ n) (hhi : n ≤ 941) (h0 : Odd n) :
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
private theorem block_942_966 (n : ℕ) (hlo : 942 ≤ n) (hhi : n ≤ 966) (h0 : Odd n) :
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

private theorem of_range (n : ℕ) (hlo : 817 ≤ n) (hN : n ≤ 966) (h0 : Odd n) :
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

def H1 : Prop := ∀ n : ℕ, 816 < n → n ≤ 966 → Odd n → ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = n

def H2 : Prop := ∀ n : ℕ, 966 < n → Odd n → ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = n

theorem H1_holds : H1 := by
  intro n hlo hhi h0
  have hl : 817 ≤ n := by omega
  exact of_range n hl hhi h0

theorem main : H1 → H2 → OMA.R_oeis_a132399_R2_H2_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 n hlo a0
  by_cases hle : n ≤ 966
  · exact h1 n hlo hle a0
  · exact h2 n (by omega) a0

end OMA.R_oeis_a132399_R2_H2_R1_H2_R1_H2_R1_H2_R1

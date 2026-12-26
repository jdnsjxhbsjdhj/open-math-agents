import OMAReductions.R_oeis_a276717_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
import Mathlib

/-! Threshold split for H2 of oeis-a276717.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1 at n = 1020 (cases in [871, 1020]). -/

namespace OMA.R_oeis_a276717_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

private theorem exists_871 (_h2 : 2 < 871) (_hne : 871 ≠ 1331) : ∃ p x k : ℕ, p.Prime ∧ 1 < x ∧ 1 < k ∧ p + x ^ k = 871 ^ 2 :=
  ⟨1741, 870, 2, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_872 (_h2 : 2 < 872) (_hne : 872 ≠ 1331) : ∃ p x k : ℕ, p.Prime ∧ 1 < x ∧ 1 < k ∧ p + x ^ k = 872 ^ 2 :=
  ⟨759053, 11, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_873 (_h2 : 2 < 873) (_hne : 873 ≠ 1331) : ∃ p x k : ℕ, p.Prime ∧ 1 < x ∧ 1 < k ∧ p + x ^ k = 873 ^ 2 :=
  ⟨762121, 2, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_874 (_h2 : 2 < 874) (_hne : 874 ≠ 1331) : ∃ p x k : ℕ, p.Prime ∧ 1 < x ∧ 1 < k ∧ p + x ^ k = 874 ^ 2 :=
  ⟨1747, 873, 2, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_875 (_h2 : 2 < 875) (_hne : 875 ≠ 1331) : ∃ p x k : ℕ, p.Prime ∧ 1 < x ∧ 1 < k ∧ p + x ^ k = 875 ^ 2 :=
  ⟨765409, 6, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_876 (_h2 : 2 < 876) (_hne : 876 ≠ 1331) : ∃ p x k : ℕ, p.Prime ∧ 1 < x ∧ 1 < k ∧ p + x ^ k = 876 ^ 2 :=
  ⟨561997, 59, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_877 (_h2 : 2 < 877) (_hne : 877 ≠ 1331) : ∃ p x k : ℕ, p.Prime ∧ 1 < x ∧ 1 < k ∧ p + x ^ k = 877 ^ 2 :=
  ⟨1753, 876, 2, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_878 (_h2 : 2 < 878) (_hne : 878 ≠ 1331) : ∃ p x k : ℕ, p.Prime ∧ 1 < x ∧ 1 < k ∧ p + x ^ k = 878 ^ 2 :=
  ⟨769553, 11, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_879 (_h2 : 2 < 879) (_hne : 879 ≠ 1331) : ∃ p x k : ℕ, p.Prime ∧ 1 < x ∧ 1 < k ∧ p + x ^ k = 879 ^ 2 :=
  ⟨761993, 22, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_880 (_h2 : 2 < 880) (_hne : 880 ≠ 1331) : ∃ p x k : ℕ, p.Prime ∧ 1 < x ∧ 1 < k ∧ p + x ^ k = 880 ^ 2 :=
  ⟨1759, 879, 2, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_881 (_h2 : 2 < 881) (_hne : 881 ≠ 1331) : ∃ p x k : ℕ, p.Prime ∧ 1 < x ∧ 1 < k ∧ p + x ^ k = 881 ^ 2 :=
  ⟨773417, 14, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_882 (_h2 : 2 < 882) (_hne : 882 ≠ 1331) : ∃ p x k : ℕ, p.Prime ∧ 1 < x ∧ 1 < k ∧ p + x ^ k = 882 ^ 2 :=
  ⟨748133, 31, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_883 (_h2 : 2 < 883) (_hne : 883 ≠ 1331) : ∃ p x k : ℕ, p.Prime ∧ 1 < x ∧ 1 < k ∧ p + x ^ k = 883 ^ 2 :=
  ⟨604073, 56, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_884 (_h2 : 2 < 884) (_hne : 884 ≠ 1331) : ∃ p x k : ℕ, p.Prime ∧ 1 < x ∧ 1 < k ∧ p + x ^ k = 884 ^ 2 :=
  ⟨778081, 15, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_885 (_h2 : 2 < 885) (_hne : 885 ≠ 1331) : ∃ p x k : ℕ, p.Prime ∧ 1 < x ∧ 1 < k ∧ p + x ^ k = 885 ^ 2 :=
  ⟨765649, 26, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_886 (_h2 : 2 < 886) (_hne : 886 ≠ 1331) : ∃ p x k : ℕ, p.Prime ∧ 1 < x ∧ 1 < k ∧ p + x ^ k = 886 ^ 2 :=
  ⟨765313, 27, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_887 (_h2 : 2 < 887) (_hne : 887 ≠ 1331) : ∃ p x k : ℕ, p.Prime ∧ 1 < x ∧ 1 < k ∧ p + x ^ k = 887 ^ 2 :=
  ⟨786553, 6, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_888 (_h2 : 2 < 888) (_hne : 888 ≠ 1331) : ∃ p x k : ℕ, p.Prime ∧ 1 < x ∧ 1 < k ∧ p + x ^ k = 888 ^ 2 :=
  ⟨788419, 5, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_889 (_h2 : 2 < 889) (_hne : 889 ≠ 1331) : ∃ p x k : ℕ, p.Prime ∧ 1 < x ∧ 1 < k ∧ p + x ^ k = 889 ^ 2 :=
  ⟨1777, 888, 2, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_890 (_h2 : 2 < 890) (_hne : 890 ≠ 1331) : ∃ p x k : ℕ, p.Prime ∧ 1 < x ∧ 1 < k ∧ p + x ^ k = 890 ^ 2 :=
  ⟨792073, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_891 (_h2 : 2 < 891) (_hne : 891 ≠ 1331) : ∃ p x k : ℕ, p.Prime ∧ 1 < x ∧ 1 < k ∧ p + x ^ k = 891 ^ 2 :=
  ⟨792881, 10, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_892 (_h2 : 2 < 892) (_hne : 892 ≠ 1331) : ∃ p x k : ℕ, p.Prime ∧ 1 < x ∧ 1 < k ∧ p + x ^ k = 892 ^ 2 :=
  ⟨1783, 891, 2, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_893 (_h2 : 2 < 893) (_hne : 893 ≠ 1331) : ∃ p x k : ℕ, p.Prime ∧ 1 < x ∧ 1 < k ∧ p + x ^ k = 893 ^ 2 :=
  ⟨796937, 8, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_894 (_h2 : 2 < 894) (_hne : 894 ≠ 1331) : ∃ p x k : ℕ, p.Prime ∧ 1 < x ∧ 1 < k ∧ p + x ^ k = 894 ^ 2 :=
  ⟨1787, 893, 2, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_895 (_h2 : 2 < 895) (_hne : 895 ≠ 1331) : ∃ p x k : ℕ, p.Prime ∧ 1 < x ∧ 1 < k ∧ p + x ^ k = 895 ^ 2 :=
  ⟨1789, 894, 2, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_896 (_h2 : 2 < 896) (_hne : 896 ≠ 1331) : ∃ p x k : ℕ, p.Prime ∧ 1 < x ∧ 1 < k ∧ p + x ^ k = 896 ^ 2 :=
  ⟨799441, 15, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_897 (_h2 : 2 < 897) (_hne : 897 ≠ 1331) : ∃ p x k : ℕ, p.Prime ∧ 1 < x ∧ 1 < k ∧ p + x ^ k = 897 ^ 2 :=
  ⟨803609, 10, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_898 (_h2 : 2 < 898) (_hne : 898 ≠ 1331) : ∃ p x k : ℕ, p.Prime ∧ 1 < x ∧ 1 < k ∧ p + x ^ k = 898 ^ 2 :=
  ⟨805073, 11, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_899 (_h2 : 2 < 899) (_hne : 899 ≠ 1331) : ∃ p x k : ℕ, p.Prime ∧ 1 < x ∧ 1 < k ∧ p + x ^ k = 899 ^ 2 :=
  ⟨807689, 8, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_900 (_h2 : 2 < 900) (_hne : 900 ≠ 1331) : ∃ p x k : ℕ, p.Prime ∧ 1 < x ∧ 1 < k ∧ p + x ^ k = 900 ^ 2 :=
  ⟨803141, 19, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_901 (_h2 : 2 < 901) (_hne : 901 ≠ 1331) : ∃ p x k : ℕ, p.Prime ∧ 1 < x ∧ 1 < k ∧ p + x ^ k = 901 ^ 2 :=
  ⟨1801, 900, 2, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_902 (_h2 : 2 < 902) (_hne : 902 ≠ 1331) : ∃ p x k : ℕ, p.Prime ∧ 1 < x ∧ 1 < k ∧ p + x ^ k = 902 ^ 2 :=
  ⟨813577, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_903 (_h2 : 2 < 903) (_hne : 903 ≠ 1331) : ∃ p x k : ℕ, p.Prime ∧ 1 < x ∧ 1 < k ∧ p + x ^ k = 903 ^ 2 :=
  ⟨815401, 2, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_904 (_h2 : 2 < 904) (_hne : 904 ≠ 1331) : ∃ p x k : ℕ, p.Prime ∧ 1 < x ∧ 1 < k ∧ p + x ^ k = 904 ^ 2 :=
  ⟨726091, 45, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_905 (_h2 : 2 < 905) (_hne : 905 ≠ 1331) : ∃ p x k : ℕ, p.Prime ∧ 1 < x ∧ 1 < k ∧ p + x ^ k = 905 ^ 2 :=
  ⟨819017, 2, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_906 (_h2 : 2 < 906) (_hne : 906 ≠ 1331) : ∃ p x k : ℕ, p.Prime ∧ 1 < x ∧ 1 < k ∧ p + x ^ k = 906 ^ 2 :=
  ⟨1811, 905, 2, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_907 (_h2 : 2 < 907) (_hne : 907 ≠ 1331) : ∃ p x k : ℕ, p.Prime ∧ 1 < x ∧ 1 < k ∧ p + x ^ k = 907 ^ 2 :=
  ⟨822433, 6, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_908 (_h2 : 2 < 908) (_hne : 908 ≠ 1331) : ∃ p x k : ℕ, p.Prime ∧ 1 < x ∧ 1 < k ∧ p + x ^ k = 908 ^ 2 :=
  ⟨824437, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_909 (_h2 : 2 < 909) (_hne : 909 ≠ 1331) : ∃ p x k : ℕ, p.Prime ∧ 1 < x ∧ 1 < k ∧ p + x ^ k = 909 ^ 2 :=
  ⟨825281, 10, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_910 (_h2 : 2 < 910) (_hne : 910 ≠ 1331) : ∃ p x k : ℕ, p.Prime ∧ 1 < x ∧ 1 < k ∧ p + x ^ k = 910 ^ 2 :=
  ⟨815933, 23, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_911 (_h2 : 2 < 911) (_hne : 911 ≠ 1331) : ∃ p x k : ℕ, p.Prime ∧ 1 < x ∧ 1 < k ∧ p + x ^ k = 911 ^ 2 :=
  ⟨317921, 80, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_912 (_h2 : 2 < 912) (_hne : 912 ≠ 1331) : ∃ p x k : ℕ, p.Prime ∧ 1 < x ∧ 1 < k ∧ p + x ^ k = 912 ^ 2 :=
  ⟨1823, 911, 2, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_913 (_h2 : 2 < 913) (_hne : 913 ≠ 1331) : ∃ p x k : ℕ, p.Prime ∧ 1 < x ∧ 1 < k ∧ p + x ^ k = 913 ^ 2 :=
  ⟨833353, 6, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_914 (_h2 : 2 < 914) (_hne : 914 ≠ 1331) : ∃ p x k : ℕ, p.Prime ∧ 1 < x ∧ 1 < k ∧ p + x ^ k = 914 ^ 2 :=
  ⟨835369, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_915 (_h2 : 2 < 915) (_hne : 915 ≠ 1331) : ∃ p x k : ℕ, p.Prime ∧ 1 < x ∧ 1 < k ∧ p + x ^ k = 915 ^ 2 :=
  ⟨836713, 8, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_916 (_h2 : 2 < 916) (_hne : 916 ≠ 1331) : ∃ p x k : ℕ, p.Prime ∧ 1 < x ∧ 1 < k ∧ p + x ^ k = 916 ^ 2 :=
  ⟨1831, 915, 2, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_917 (_h2 : 2 < 917) (_hne : 917 ≠ 1331) : ∃ p x k : ℕ, p.Prime ∧ 1 < x ∧ 1 < k ∧ p + x ^ k = 917 ^ 2 :=
  ⟨839161, 12, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_918 (_h2 : 2 < 918) (_hne : 918 ≠ 1331) : ∃ p x k : ℕ, p.Prime ∧ 1 < x ∧ 1 < k ∧ p + x ^ k = 918 ^ 2 :=
  ⟨842599, 5, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_919 (_h2 : 2 < 919) (_hne : 919 ≠ 1331) : ∃ p x k : ℕ, p.Prime ∧ 1 < x ∧ 1 < k ∧ p + x ^ k = 919 ^ 2 :=
  ⟨844553, 2, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_920 (_h2 : 2 < 920) (_hne : 920 ≠ 1331) : ∃ p x k : ℕ, p.Prime ∧ 1 < x ∧ 1 < k ∧ p + x ^ k = 920 ^ 2 :=
  ⟨845069, 11, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_921 (_h2 : 2 < 921) (_hne : 921 ≠ 1331) : ∃ p x k : ℕ, p.Prime ∧ 1 < x ∧ 1 < k ∧ p + x ^ k = 921 ^ 2 :=
  ⟨847729, 8, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_922 (_h2 : 2 < 922) (_hne : 922 ≠ 1331) : ∃ p x k : ℕ, p.Prime ∧ 1 < x ∧ 1 < k ∧ p + x ^ k = 922 ^ 2 :=
  ⟨840823, 21, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_923 (_h2 : 2 < 923) (_hne : 923 ≠ 1331) : ∃ p x k : ℕ, p.Prime ∧ 1 < x ∧ 1 < k ∧ p + x ^ k = 923 ^ 2 :=
  ⟨797057, 38, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_924 (_h2 : 2 < 924) (_hne : 924 ≠ 1331) : ∃ p x k : ℕ, p.Prime ∧ 1 < x ∧ 1 < k ∧ p + x ^ k = 924 ^ 2 :=
  ⟨1847, 923, 2, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_925 (_h2 : 2 < 925) (_hne : 925 ≠ 1331) : ∃ p x k : ℕ, p.Prime ∧ 1 < x ∧ 1 < k ∧ p + x ^ k = 925 ^ 2 :=
  ⟨852881, 14, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_926 (_h2 : 2 < 926) (_hne : 926 ≠ 1331) : ∃ p x k : ℕ, p.Prime ∧ 1 < x ∧ 1 < k ∧ p + x ^ k = 926 ^ 2 :=
  ⟨852563, 17, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_927 (_h2 : 2 < 927) (_hne : 927 ≠ 1331) : ∃ p x k : ℕ, p.Prime ∧ 1 < x ∧ 1 < k ∧ p + x ^ k = 927 ^ 2 :=
  ⟨859321, 2, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_928 (_h2 : 2 < 928) (_hne : 928 ≠ 1331) : ∃ p x k : ℕ, p.Prime ∧ 1 < x ∧ 1 < k ∧ p + x ^ k = 928 ^ 2 :=
  ⟨861059, 5, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_929 (_h2 : 2 < 929) (_hne : 929 ≠ 1331) : ∃ p x k : ℕ, p.Prime ∧ 1 < x ∧ 1 < k ∧ p + x ^ k = 929 ^ 2 :=
  ⟨860297, 14, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_930 (_h2 : 2 < 930) (_hne : 930 ≠ 1331) : ∃ p x k : ℕ, p.Prime ∧ 1 < x ∧ 1 < k ∧ p + x ^ k = 930 ^ 2 :=
  ⟨862703, 13, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_931 (_h2 : 2 < 931) (_hne : 931 ≠ 1331) : ∃ p x k : ℕ, p.Prime ∧ 1 < x ∧ 1 < k ∧ p + x ^ k = 931 ^ 2 :=
  ⟨1861, 930, 2, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_932 (_h2 : 2 < 932) (_hne : 932 ≠ 1331) : ∃ p x k : ℕ, p.Prime ∧ 1 < x ∧ 1 < k ∧ p + x ^ k = 932 ^ 2 :=
  ⟨863711, 17, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_933 (_h2 : 2 < 933) (_hne : 933 ≠ 1331) : ∃ p x k : ℕ, p.Prime ∧ 1 < x ∧ 1 < k ∧ p + x ^ k = 933 ^ 2 :=
  ⟨869489, 10, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_934 (_h2 : 2 < 934) (_hne : 934 ≠ 1331) : ∃ p x k : ℕ, p.Prime ∧ 1 < x ∧ 1 < k ∧ p + x ^ k = 934 ^ 2 :=
  ⟨1867, 933, 2, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_935 (_h2 : 2 < 935) (_hne : 935 ≠ 1331) : ∃ p x k : ℕ, p.Prime ∧ 1 < x ∧ 1 < k ∧ p + x ^ k = 935 ^ 2 :=
  ⟨874217, 2, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_936 (_h2 : 2 < 936) (_hne : 936 ≠ 1331) : ∃ p x k : ℕ, p.Prime ∧ 1 < x ∧ 1 < k ∧ p + x ^ k = 936 ^ 2 :=
  ⟨1871, 935, 2, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_937 (_h2 : 2 < 937) (_hne : 937 ≠ 1331) : ∃ p x k : ℕ, p.Prime ∧ 1 < x ∧ 1 < k ∧ p + x ^ k = 937 ^ 2 :=
  ⟨1873, 936, 2, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_938 (_h2 : 2 < 938) (_hne : 938 ≠ 1331) : ∃ p x k : ℕ, p.Prime ∧ 1 < x ∧ 1 < k ∧ p + x ^ k = 938 ^ 2 :=
  ⟨879817, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_939 (_h2 : 2 < 939) (_hne : 939 ≠ 1331) : ∃ p x k : ℕ, p.Prime ∧ 1 < x ∧ 1 < k ∧ p + x ^ k = 939 ^ 2 :=
  ⟨1877, 938, 2, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_940 (_h2 : 2 < 940) (_hne : 940 ≠ 1331) : ∃ p x k : ℕ, p.Prime ∧ 1 < x ∧ 1 < k ∧ p + x ^ k = 940 ^ 2 :=
  ⟨1879, 939, 2, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_941 (_h2 : 2 < 941) (_hne : 941 ≠ 1331) : ∃ p x k : ℕ, p.Prime ∧ 1 < x ∧ 1 < k ∧ p + x ^ k = 941 ^ 2 :=
  ⟨885473, 2, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_942 (_h2 : 2 < 942) (_hne : 942 ≠ 1331) : ∃ p x k : ℕ, p.Prime ∧ 1 < x ∧ 1 < k ∧ p + x ^ k = 942 ^ 2 :=
  ⟨882451, 17, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_943 (_h2 : 2 < 943) (_hne : 943 ≠ 1331) : ∃ p x k : ℕ, p.Prime ∧ 1 < x ∧ 1 < k ∧ p + x ^ k = 943 ^ 2 :=
  ⟨888737, 8, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_944 (_h2 : 2 < 944) (_hne : 944 ≠ 1331) : ∃ p x k : ℕ, p.Prime ∧ 1 < x ∧ 1 < k ∧ p + x ^ k = 944 ^ 2 :=
  ⟨855199, 33, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_945 (_h2 : 2 < 945) (_hne : 945 ≠ 1331) : ∃ p x k : ℕ, p.Prime ∧ 1 < x ∧ 1 < k ∧ p + x ^ k = 945 ^ 2 :=
  ⟨1889, 944, 2, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_946 (_h2 : 2 < 946) (_hne : 946 ≠ 1331) : ∃ p x k : ℕ, p.Prime ∧ 1 < x ∧ 1 < k ∧ p + x ^ k = 946 ^ 2 :=
  ⟨894791, 5, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_947 (_h2 : 2 < 947) (_hne : 947 ≠ 1331) : ∃ p x k : ℕ, p.Prime ∧ 1 < x ∧ 1 < k ∧ p + x ^ k = 947 ^ 2 :=
  ⟨896297, 8, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_948 (_h2 : 2 < 948) (_hne : 948 ≠ 1331) : ∃ p x k : ℕ, p.Prime ∧ 1 < x ∧ 1 < k ∧ p + x ^ k = 948 ^ 2 :=
  ⟨898361, 7, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_949 (_h2 : 2 < 949) (_hne : 949 ≠ 1331) : ∃ p x k : ℕ, p.Prime ∧ 1 < x ∧ 1 < k ∧ p + x ^ k = 949 ^ 2 :=
  ⟨900593, 2, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_950 (_h2 : 2 < 950) (_hne : 950 ≠ 1331) : ∃ p x k : ℕ, p.Prime ∧ 1 < x ∧ 1 < k ∧ p + x ^ k = 950 ^ 2 :=
  ⟨901169, 11, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_951 (_h2 : 2 < 951) (_hne : 951 ≠ 1331) : ∃ p x k : ℕ, p.Prime ∧ 1 < x ∧ 1 < k ∧ p + x ^ k = 951 ^ 2 :=
  ⟨1901, 950, 2, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_952 (_h2 : 2 < 952) (_hne : 952 ≠ 1331) : ∃ p x k : ℕ, p.Prime ∧ 1 < x ∧ 1 < k ∧ p + x ^ k = 952 ^ 2 :=
  ⟨906179, 5, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_953 (_h2 : 2 < 953) (_hne : 953 ≠ 1331) : ∃ p x k : ℕ, p.Prime ∧ 1 < x ∧ 1 < k ∧ p + x ^ k = 953 ^ 2 :=
  ⟨906481, 12, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_954 (_h2 : 2 < 954) (_hne : 954 ≠ 1331) : ∃ p x k : ℕ, p.Prime ∧ 1 < x ∧ 1 < k ∧ p + x ^ k = 954 ^ 2 :=
  ⟨1907, 953, 2, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_955 (_h2 : 2 < 955) (_hne : 955 ≠ 1331) : ∃ p x k : ℕ, p.Prime ∧ 1 < x ∧ 1 < k ∧ p + x ^ k = 955 ^ 2 :=
  ⟨909281, 14, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_956 (_h2 : 2 < 956) (_hne : 956 ≠ 1331) : ∃ p x k : ℕ, p.Prime ∧ 1 < x ∧ 1 < k ∧ p + x ^ k = 956 ^ 2 :=
  ⟨913811, 5, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_957 (_h2 : 2 < 957) (_hne : 957 ≠ 1331) : ∃ p x k : ℕ, p.Prime ∧ 1 < x ∧ 1 < k ∧ p + x ^ k = 957 ^ 2 :=
  ⟨1913, 956, 2, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_958 (_h2 : 2 < 958) (_hne : 958 ≠ 1331) : ∃ p x k : ℕ, p.Prime ∧ 1 < x ∧ 1 < k ∧ p + x ^ k = 958 ^ 2 :=
  ⟨917737, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_959 (_h2 : 2 < 959) (_hne : 959 ≠ 1331) : ∃ p x k : ℕ, p.Prime ∧ 1 < x ∧ 1 < k ∧ p + x ^ k = 959 ^ 2 :=
  ⟨919169, 8, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_960 (_h2 : 2 < 960) (_hne : 960 ≠ 1331) : ∃ p x k : ℕ, p.Prime ∧ 1 < x ∧ 1 < k ∧ p + x ^ k = 960 ^ 2 :=
  ⟨921257, 7, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_961 (_h2 : 2 < 961) (_hne : 961 ≠ 1331) : ∃ p x k : ℕ, p.Prime ∧ 1 < x ∧ 1 < k ∧ p + x ^ k = 961 ^ 2 :=
  ⟨923513, 2, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_962 (_h2 : 2 < 962) (_hne : 962 ≠ 1331) : ∃ p x k : ℕ, p.Prime ∧ 1 < x ∧ 1 < k ∧ p + x ^ k = 962 ^ 2 :=
  ⟨922069, 15, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_963 (_h2 : 2 < 963) (_hne : 963 ≠ 1331) : ∃ p x k : ℕ, p.Prime ∧ 1 < x ∧ 1 < k ∧ p + x ^ k = 963 ^ 2 :=
  ⟨927361, 2, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_964 (_h2 : 2 < 964) (_hne : 964 ≠ 1331) : ∃ p x k : ℕ, p.Prime ∧ 1 < x ∧ 1 < k ∧ p + x ^ k = 964 ^ 2 :=
  ⟨929171, 5, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_965 (_h2 : 2 < 965) (_hne : 965 ≠ 1331) : ∃ p x k : ℕ, p.Prime ∧ 1 < x ∧ 1 < k ∧ p + x ^ k = 965 ^ 2 :=
  ⟨929497, 12, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_966 (_h2 : 2 < 966) (_hne : 966 ≠ 1331) : ∃ p x k : ℕ, p.Prime ∧ 1 < x ∧ 1 < k ∧ p + x ^ k = 966 ^ 2 :=
  ⟨1931, 965, 2, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_967 (_h2 : 2 < 967) (_hne : 967 ≠ 1331) : ∃ p x k : ℕ, p.Prime ∧ 1 < x ∧ 1 < k ∧ p + x ^ k = 967 ^ 2 :=
  ⟨1933, 966, 2, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_968 (_h2 : 2 < 968) (_hne : 968 ≠ 1331) : ∃ p x k : ℕ, p.Prime ∧ 1 < x ∧ 1 < k ∧ p + x ^ k = 968 ^ 2 :=
  ⟨933649, 15, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_969 (_h2 : 2 < 969) (_hne : 969 ≠ 1331) : ∃ p x k : ℕ, p.Prime ∧ 1 < x ∧ 1 < k ∧ p + x ^ k = 969 ^ 2 :=
  ⟨938953, 2, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_970 (_h2 : 2 < 970) (_hne : 970 ≠ 1331) : ∃ p x k : ℕ, p.Prime ∧ 1 < x ∧ 1 < k ∧ p + x ^ k = 970 ^ 2 :=
  ⟨931639, 21, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_971 (_h2 : 2 < 971) (_hne : 971 ≠ 1331) : ∃ p x k : ℕ, p.Prime ∧ 1 < x ∧ 1 < k ∧ p + x ^ k = 971 ^ 2 :=
  ⟨940097, 14, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_972 (_h2 : 2 < 972) (_hne : 972 ≠ 1331) : ∃ p x k : ℕ, p.Prime ∧ 1 < x ∧ 1 < k ∧ p + x ^ k = 972 ^ 2 :=
  ⟨944659, 5, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_973 (_h2 : 2 < 973) (_hne : 973 ≠ 1331) : ∃ p x k : ℕ, p.Prime ∧ 1 < x ∧ 1 < k ∧ p + x ^ k = 973 ^ 2 :=
  ⟨946513, 6, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_974 (_h2 : 2 < 974) (_hne : 974 ≠ 1331) : ∃ p x k : ℕ, p.Prime ∧ 1 < x ∧ 1 < k ∧ p + x ^ k = 974 ^ 2 :=
  ⟨948551, 5, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_975 (_h2 : 2 < 975) (_hne : 975 ≠ 1331) : ∃ p x k : ℕ, p.Prime ∧ 1 < x ∧ 1 < k ∧ p + x ^ k = 975 ^ 2 :=
  ⟨1949, 974, 2, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_976 (_h2 : 2 < 976) (_hne : 976 ≠ 1331) : ∃ p x k : ℕ, p.Prime ∧ 1 < x ∧ 1 < k ∧ p + x ^ k = 976 ^ 2 :=
  ⟨1951, 975, 2, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_977 (_h2 : 2 < 977) (_hne : 977 ≠ 1331) : ∃ p x k : ℕ, p.Prime ∧ 1 < x ∧ 1 < k ∧ p + x ^ k = 977 ^ 2 :=
  ⟨936953, 26, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_978 (_h2 : 2 < 978) (_hne : 978 ≠ 1331) : ∃ p x k : ℕ, p.Prime ∧ 1 < x ∧ 1 < k ∧ p + x ^ k = 978 ^ 2 :=
  ⟨955153, 11, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_979 (_h2 : 2 < 979) (_hne : 979 ≠ 1331) : ∃ p x k : ℕ, p.Prime ∧ 1 < x ∧ 1 < k ∧ p + x ^ k = 979 ^ 2 :=
  ⟨956713, 12, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_980 (_h2 : 2 < 980) (_hne : 980 ≠ 1331) : ∃ p x k : ℕ, p.Prime ∧ 1 < x ∧ 1 < k ∧ p + x ^ k = 980 ^ 2 :=
  ⟨960373, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_981 (_h2 : 2 < 981) (_hne : 981 ≠ 1331) : ∃ p x k : ℕ, p.Prime ∧ 1 < x ∧ 1 < k ∧ p + x ^ k = 981 ^ 2 :=
  ⟨959617, 14, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_982 (_h2 : 2 < 982) (_hne : 982 ≠ 1331) : ∃ p x k : ℕ, p.Prime ∧ 1 < x ∧ 1 < k ∧ p + x ^ k = 982 ^ 2 :=
  ⟨964297, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_983 (_h2 : 2 < 983) (_hne : 983 ≠ 1331) : ∃ p x k : ℕ, p.Prime ∧ 1 < x ∧ 1 < k ∧ p + x ^ k = 983 ^ 2 :=
  ⟨965777, 8, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_984 (_h2 : 2 < 984) (_hne : 984 ≠ 1331) : ∃ p x k : ℕ, p.Prime ∧ 1 < x ∧ 1 < k ∧ p + x ^ k = 984 ^ 2 :=
  ⟨963343, 17, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_985 (_h2 : 2 < 985) (_hne : 985 ≠ 1331) : ∃ p x k : ℕ, p.Prime ∧ 1 < x ∧ 1 < k ∧ p + x ^ k = 985 ^ 2 :=
  ⟨970217, 2, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_986 (_h2 : 2 < 986) (_hne : 986 ≠ 1331) : ∃ p x k : ℕ, p.Prime ∧ 1 < x ∧ 1 < k ∧ p + x ^ k = 986 ^ 2 :=
  ⟨972071, 5, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_987 (_h2 : 2 < 987) (_hne : 987 ≠ 1331) : ∃ p x k : ℕ, p.Prime ∧ 1 < x ∧ 1 < k ∧ p + x ^ k = 987 ^ 2 :=
  ⟨1973, 986, 2, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_988 (_h2 : 2 < 988) (_hne : 988 ≠ 1331) : ∃ p x k : ℕ, p.Prime ∧ 1 < x ∧ 1 < k ∧ p + x ^ k = 988 ^ 2 :=
  ⟨976117, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_989 (_h2 : 2 < 989) (_hne : 989 ≠ 1331) : ∃ p x k : ℕ, p.Prime ∧ 1 < x ∧ 1 < k ∧ p + x ^ k = 989 ^ 2 :=
  ⟨978113, 2, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_990 (_h2 : 2 < 990) (_hne : 990 ≠ 1331) : ∃ p x k : ℕ, p.Prime ∧ 1 < x ∧ 1 < k ∧ p + x ^ k = 990 ^ 2 :=
  ⟨1979, 989, 2, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_991 (_h2 : 2 < 991) (_hne : 991 ≠ 1331) : ∃ p x k : ℕ, p.Prime ∧ 1 < x ∧ 1 < k ∧ p + x ^ k = 991 ^ 2 :=
  ⟨981569, 8, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_992 (_h2 : 2 < 992) (_hne : 992 ≠ 1331) : ∃ p x k : ℕ, p.Prime ∧ 1 < x ∧ 1 < k ∧ p + x ^ k = 992 ^ 2 :=
  ⟨984037, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_993 (_h2 : 2 < 993) (_hne : 993 ≠ 1331) : ∃ p x k : ℕ, p.Prime ∧ 1 < x ∧ 1 < k ∧ p + x ^ k = 993 ^ 2 :=
  ⟨978049, 20, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_994 (_h2 : 2 < 994) (_hne : 994 ≠ 1331) : ∃ p x k : ℕ, p.Prime ∧ 1 < x ∧ 1 < k ∧ p + x ^ k = 994 ^ 2 :=
  ⟨1987, 993, 2, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_995 (_h2 : 2 < 995) (_hne : 995 ≠ 1331) : ∃ p x k : ℕ, p.Prime ∧ 1 < x ∧ 1 < k ∧ p + x ^ k = 995 ^ 2 :=
  ⟨988297, 12, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_996 (_h2 : 2 < 996) (_hne : 996 ≠ 1331) : ∃ p x k : ℕ, p.Prime ∧ 1 < x ∧ 1 < k ∧ p + x ^ k = 996 ^ 2 :=
  ⟨967627, 29, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_997 (_h2 : 2 < 997) (_hne : 997 ≠ 1331) : ∃ p x k : ℕ, p.Prime ∧ 1 < x ∧ 1 < k ∧ p + x ^ k = 997 ^ 2 :=
  ⟨1993, 996, 2, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_998 (_h2 : 2 < 998) (_hne : 998 ≠ 1331) : ∃ p x k : ℕ, p.Prime ∧ 1 < x ∧ 1 < k ∧ p + x ^ k = 998 ^ 2 :=
  ⟨991091, 17, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_999 (_h2 : 2 < 999) (_hne : 999 ≠ 1331) : ∃ p x k : ℕ, p.Prime ∧ 1 < x ∧ 1 < k ∧ p + x ^ k = 999 ^ 2 :=
  ⟨1997, 998, 2, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1000 (_h2 : 2 < 1000) (_hne : 1000 ≠ 1331) : ∃ p x k : ℕ, p.Prime ∧ 1 < x ∧ 1 < k ∧ p + x ^ k = 1000 ^ 2 :=
  ⟨1999, 999, 2, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1001 (_h2 : 2 < 1001) (_hne : 1001 ≠ 1331) : ∃ p x k : ℕ, p.Prime ∧ 1 < x ∧ 1 < k ∧ p + x ^ k = 1001 ^ 2 :=
  ⟨1000273, 12, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1002 (_h2 : 2 < 1002) (_hne : 1002 ≠ 1331) : ∃ p x k : ℕ, p.Prime ∧ 1 < x ∧ 1 < k ∧ p + x ^ k = 1002 ^ 2 :=
  ⟨2003, 1001, 2, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1003 (_h2 : 2 < 1003) (_hne : 1003 ≠ 1331) : ∃ p x k : ℕ, p.Prime ∧ 1 < x ∧ 1 < k ∧ p + x ^ k = 1003 ^ 2 :=
  ⟨998009, 20, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1004 (_h2 : 2 < 1004) (_hne : 1004 ≠ 1331) : ∃ p x k : ℕ, p.Prime ∧ 1 < x ∧ 1 < k ∧ p + x ^ k = 1004 ^ 2 :=
  ⟨1007891, 5, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1005 (_h2 : 2 < 1005) (_hne : 1005 ≠ 1331) : ∃ p x k : ℕ, p.Prime ∧ 1 < x ∧ 1 < k ∧ p + x ^ k = 1005 ^ 2 :=
  ⟨999377, 22, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1006 (_h2 : 2 < 1006) (_hne : 1006 ≠ 1331) : ∃ p x k : ℕ, p.Prime ∧ 1 < x ∧ 1 < k ∧ p + x ^ k = 1006 ^ 2 :=
  ⟨2011, 1005, 2, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1007 (_h2 : 2 < 1007) (_hne : 1007 ≠ 1331) : ∃ p x k : ℕ, p.Prime ∧ 1 < x ∧ 1 < k ∧ p + x ^ k = 1007 ^ 2 :=
  ⟨1013833, 6, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1008 (_h2 : 2 < 1008) (_hne : 1008 ≠ 1331) : ∃ p x k : ℕ, p.Prime ∧ 1 < x ∧ 1 < k ∧ p + x ^ k = 1008 ^ 2 :=
  ⟨1003897, 23, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1009 (_h2 : 2 < 1009) (_hne : 1009 ≠ 1331) : ∃ p x k : ℕ, p.Prime ∧ 1 < x ∧ 1 < k ∧ p + x ^ k = 1009 ^ 2 :=
  ⟨2017, 1008, 2, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1010 (_h2 : 2 < 1010) (_hne : 1010 ≠ 1331) : ∃ p x k : ℕ, p.Prime ∧ 1 < x ∧ 1 < k ∧ p + x ^ k = 1010 ^ 2 :=
  ⟨1018769, 11, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1011 (_h2 : 2 < 1011) (_hne : 1011 ≠ 1331) : ∃ p x k : ℕ, p.Prime ∧ 1 < x ∧ 1 < k ∧ p + x ^ k = 1011 ^ 2 :=
  ⟨1022113, 2, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1012 (_h2 : 2 < 1012) (_hne : 1012 ≠ 1331) : ∃ p x k : ℕ, p.Prime ∧ 1 < x ∧ 1 < k ∧ p + x ^ k = 1012 ^ 2 :=
  ⟨1004461, 27, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1013 (_h2 : 2 < 1013) (_hne : 1013 ≠ 1331) : ∃ p x k : ℕ, p.Prime ∧ 1 < x ∧ 1 < k ∧ p + x ^ k = 1013 ^ 2 :=
  ⟨1020337, 18, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1014 (_h2 : 2 < 1014) (_hne : 1014 ≠ 1331) : ∃ p x k : ℕ, p.Prime ∧ 1 < x ∧ 1 < k ∧ p + x ^ k = 1014 ^ 2 :=
  ⟨2027, 1013, 2, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1015 (_h2 : 2 < 1015) (_hne : 1015 ≠ 1331) : ∃ p x k : ℕ, p.Prime ∧ 1 < x ∧ 1 < k ∧ p + x ^ k = 1015 ^ 2 :=
  ⟨2029, 1014, 2, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1016 (_h2 : 2 < 1016) (_hne : 1016 ≠ 1331) : ∃ p x k : ℕ, p.Prime ∧ 1 < x ∧ 1 < k ∧ p + x ^ k = 1016 ^ 2 :=
  ⟨1032131, 5, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1017 (_h2 : 2 < 1017) (_hne : 1017 ≠ 1331) : ∃ p x k : ℕ, p.Prime ∧ 1 < x ∧ 1 < k ∧ p + x ^ k = 1017 ^ 2 :=
  ⟨1034281, 2, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1018 (_h2 : 2 < 1018) (_hne : 1018 ≠ 1331) : ∃ p x k : ℕ, p.Prime ∧ 1 < x ∧ 1 < k ∧ p + x ^ k = 1018 ^ 2 :=
  ⟨1036297, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1019 (_h2 : 2 < 1019) (_hne : 1019 ≠ 1331) : ∃ p x k : ℕ, p.Prime ∧ 1 < x ∧ 1 < k ∧ p + x ^ k = 1019 ^ 2 :=
  ⟨1030361, 20, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1020 (_h2 : 2 < 1020) (_hne : 1020 ≠ 1331) : ∃ p x k : ℕ, p.Prime ∧ 1 < x ∧ 1 < k ∧ p + x ^ k = 1020 ^ 2 :=
  ⟨2039, 1019, 2, by norm_num, by norm_num, by norm_num, by norm_num⟩

private theorem block_871_895 (n : ℕ) (hlo : 871 ≤ n) (hhi : n ≤ 895) (h0 : 2 < n) (h1 : n ≠ 1331) :
    ∃ p x k : ℕ, p.Prime ∧ 1 < x ∧ 1 < k ∧ p + x ^ k = n ^ 2 := by
  interval_cases n
  · exact exists_871 h0 h1
  · exact exists_872 h0 h1
  · exact exists_873 h0 h1
  · exact exists_874 h0 h1
  · exact exists_875 h0 h1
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
private theorem block_896_920 (n : ℕ) (hlo : 896 ≤ n) (hhi : n ≤ 920) (h0 : 2 < n) (h1 : n ≠ 1331) :
    ∃ p x k : ℕ, p.Prime ∧ 1 < x ∧ 1 < k ∧ p + x ^ k = n ^ 2 := by
  interval_cases n
  · exact exists_896 h0 h1
  · exact exists_897 h0 h1
  · exact exists_898 h0 h1
  · exact exists_899 h0 h1
  · exact exists_900 h0 h1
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
private theorem block_921_945 (n : ℕ) (hlo : 921 ≤ n) (hhi : n ≤ 945) (h0 : 2 < n) (h1 : n ≠ 1331) :
    ∃ p x k : ℕ, p.Prime ∧ 1 < x ∧ 1 < k ∧ p + x ^ k = n ^ 2 := by
  interval_cases n
  · exact exists_921 h0 h1
  · exact exists_922 h0 h1
  · exact exists_923 h0 h1
  · exact exists_924 h0 h1
  · exact exists_925 h0 h1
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
private theorem block_946_970 (n : ℕ) (hlo : 946 ≤ n) (hhi : n ≤ 970) (h0 : 2 < n) (h1 : n ≠ 1331) :
    ∃ p x k : ℕ, p.Prime ∧ 1 < x ∧ 1 < k ∧ p + x ^ k = n ^ 2 := by
  interval_cases n
  · exact exists_946 h0 h1
  · exact exists_947 h0 h1
  · exact exists_948 h0 h1
  · exact exists_949 h0 h1
  · exact exists_950 h0 h1
  · exact exists_951 h0 h1
  · exact exists_952 h0 h1
  · exact exists_953 h0 h1
  · exact exists_954 h0 h1
  · exact exists_955 h0 h1
  · exact exists_956 h0 h1
  · exact exists_957 h0 h1
  · exact exists_958 h0 h1
  · exact exists_959 h0 h1
  · exact exists_960 h0 h1
  · exact exists_961 h0 h1
  · exact exists_962 h0 h1
  · exact exists_963 h0 h1
  · exact exists_964 h0 h1
  · exact exists_965 h0 h1
  · exact exists_966 h0 h1
  · exact exists_967 h0 h1
  · exact exists_968 h0 h1
  · exact exists_969 h0 h1
  · exact exists_970 h0 h1
private theorem block_971_995 (n : ℕ) (hlo : 971 ≤ n) (hhi : n ≤ 995) (h0 : 2 < n) (h1 : n ≠ 1331) :
    ∃ p x k : ℕ, p.Prime ∧ 1 < x ∧ 1 < k ∧ p + x ^ k = n ^ 2 := by
  interval_cases n
  · exact exists_971 h0 h1
  · exact exists_972 h0 h1
  · exact exists_973 h0 h1
  · exact exists_974 h0 h1
  · exact exists_975 h0 h1
  · exact exists_976 h0 h1
  · exact exists_977 h0 h1
  · exact exists_978 h0 h1
  · exact exists_979 h0 h1
  · exact exists_980 h0 h1
  · exact exists_981 h0 h1
  · exact exists_982 h0 h1
  · exact exists_983 h0 h1
  · exact exists_984 h0 h1
  · exact exists_985 h0 h1
  · exact exists_986 h0 h1
  · exact exists_987 h0 h1
  · exact exists_988 h0 h1
  · exact exists_989 h0 h1
  · exact exists_990 h0 h1
  · exact exists_991 h0 h1
  · exact exists_992 h0 h1
  · exact exists_993 h0 h1
  · exact exists_994 h0 h1
  · exact exists_995 h0 h1
private theorem block_996_1020 (n : ℕ) (hlo : 996 ≤ n) (hhi : n ≤ 1020) (h0 : 2 < n) (h1 : n ≠ 1331) :
    ∃ p x k : ℕ, p.Prime ∧ 1 < x ∧ 1 < k ∧ p + x ^ k = n ^ 2 := by
  interval_cases n
  · exact exists_996 h0 h1
  · exact exists_997 h0 h1
  · exact exists_998 h0 h1
  · exact exists_999 h0 h1
  · exact exists_1000 h0 h1
  · exact exists_1001 h0 h1
  · exact exists_1002 h0 h1
  · exact exists_1003 h0 h1
  · exact exists_1004 h0 h1
  · exact exists_1005 h0 h1
  · exact exists_1006 h0 h1
  · exact exists_1007 h0 h1
  · exact exists_1008 h0 h1
  · exact exists_1009 h0 h1
  · exact exists_1010 h0 h1
  · exact exists_1011 h0 h1
  · exact exists_1012 h0 h1
  · exact exists_1013 h0 h1
  · exact exists_1014 h0 h1
  · exact exists_1015 h0 h1
  · exact exists_1016 h0 h1
  · exact exists_1017 h0 h1
  · exact exists_1018 h0 h1
  · exact exists_1019 h0 h1
  · exact exists_1020 h0 h1

private theorem of_range (n : ℕ) (hlo : 871 ≤ n) (hN : n ≤ 1020) (h0 : 2 < n) (h1 : n ≠ 1331) :
    ∃ p x k : ℕ, p.Prime ∧ 1 < x ∧ 1 < k ∧ p + x ^ k = n ^ 2 := by
  rcases Nat.lt_or_ge n 896 with h896 | h896
  · exact block_871_895 n hlo (Nat.lt_succ_iff.mp h896) h0 h1
  rcases Nat.lt_or_ge n 921 with h921 | h921
  · exact block_896_920 n h896 (Nat.lt_succ_iff.mp h921) h0 h1
  rcases Nat.lt_or_ge n 946 with h946 | h946
  · exact block_921_945 n h921 (Nat.lt_succ_iff.mp h946) h0 h1
  rcases Nat.lt_or_ge n 971 with h971 | h971
  · exact block_946_970 n h946 (Nat.lt_succ_iff.mp h971) h0 h1
  rcases Nat.lt_or_ge n 996 with h996 | h996
  · exact block_971_995 n h971 (Nat.lt_succ_iff.mp h996) h0 h1
  exact block_996_1020 n h996 hN h0 h1

def H1 : Prop := ∀ n : ℕ, 870 < n → n ≤ 1020 → 2 < n → n ≠ 1331 → ∃ p x k : ℕ, p.Prime ∧ 1 < x ∧ 1 < k ∧ p + x ^ k = n ^ 2

def H2 : Prop := ∀ n : ℕ, 1020 < n → 2 < n → n ≠ 1331 → ∃ p x k : ℕ, p.Prime ∧ 1 < x ∧ 1 < k ∧ p + x ^ k = n ^ 2

theorem H1_holds : H1 := by
  intro n hlo hhi h0 h1
  have hl : 871 ≤ n := by omega
  exact of_range n hl hhi h0 h1

theorem main : H1 → H2 → OMA.R_oeis_a276717_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 n hlo a0 a1
  by_cases hle : n ≤ 1020
  · exact h1 n hlo hle a0 a1
  · exact h2 n (by omega) a0 a1

end OMA.R_oeis_a276717_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

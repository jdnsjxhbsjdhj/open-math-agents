import OMAReductions.R_oeis_a219252_R1_H1_R1_H2_R1_H2_R1
import Mathlib

/-! Threshold split for H2 of oeis-a219252.R1.H1.R1.H2.R1.H2.R1 at m = 1000 (cases in [851, 1000]). -/

namespace OMA.R_oeis_a219252_R1_H1_R1_H2_R1_H2_R1_H2_R1

private theorem exists_851 (ho : Odd 851) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 851 = p + 4 * q :=
  ⟨839, 3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_852 (ho : Odd 852) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 852 = p + 4 * q :=
  absurd ho (by decide)
private theorem exists_853 (ho : Odd 853) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 853 = p + 4 * q :=
  ⟨809, 11, by norm_num, by norm_num, by norm_num⟩
private theorem exists_854 (ho : Odd 854) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 854 = p + 4 * q :=
  absurd ho (by decide)
private theorem exists_855 (ho : Odd 855) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 855 = p + 4 * q :=
  ⟨827, 7, by norm_num, by norm_num, by norm_num⟩
private theorem exists_856 (ho : Odd 856) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 856 = p + 4 * q :=
  absurd ho (by decide)
private theorem exists_857 (ho : Odd 857) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 857 = p + 4 * q :=
  ⟨829, 7, by norm_num, by norm_num, by norm_num⟩
private theorem exists_858 (ho : Odd 858) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 858 = p + 4 * q :=
  absurd ho (by decide)
private theorem exists_859 (ho : Odd 859) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 859 = p + 4 * q :=
  ⟨839, 5, by norm_num, by norm_num, by norm_num⟩
private theorem exists_860 (ho : Odd 860) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 860 = p + 4 * q :=
  absurd ho (by decide)
private theorem exists_861 (ho : Odd 861) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 861 = p + 4 * q :=
  ⟨853, 2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_862 (ho : Odd 862) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 862 = p + 4 * q :=
  absurd ho (by decide)
private theorem exists_863 (ho : Odd 863) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 863 = p + 4 * q :=
  ⟨811, 13, by norm_num, by norm_num, by norm_num⟩
private theorem exists_864 (ho : Odd 864) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 864 = p + 4 * q :=
  absurd ho (by decide)
private theorem exists_865 (ho : Odd 865) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 865 = p + 4 * q :=
  ⟨857, 2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_866 (ho : Odd 866) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 866 = p + 4 * q :=
  absurd ho (by decide)
private theorem exists_867 (ho : Odd 867) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 867 = p + 4 * q :=
  ⟨859, 2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_868 (ho : Odd 868) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 868 = p + 4 * q :=
  absurd ho (by decide)
private theorem exists_869 (ho : Odd 869) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 869 = p + 4 * q :=
  ⟨857, 3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_870 (ho : Odd 870) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 870 = p + 4 * q :=
  absurd ho (by decide)
private theorem exists_871 (ho : Odd 871) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 871 = p + 4 * q :=
  ⟨863, 2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_872 (ho : Odd 872) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 872 = p + 4 * q :=
  absurd ho (by decide)
private theorem exists_873 (ho : Odd 873) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 873 = p + 4 * q :=
  ⟨853, 5, by norm_num, by norm_num, by norm_num⟩
private theorem exists_874 (ho : Odd 874) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 874 = p + 4 * q :=
  absurd ho (by decide)
private theorem exists_875 (ho : Odd 875) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 875 = p + 4 * q :=
  ⟨863, 3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_876 (ho : Odd 876) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 876 = p + 4 * q :=
  absurd ho (by decide)
private theorem exists_877 (ho : Odd 877) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 877 = p + 4 * q :=
  ⟨857, 5, by norm_num, by norm_num, by norm_num⟩
private theorem exists_878 (ho : Odd 878) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 878 = p + 4 * q :=
  absurd ho (by decide)
private theorem exists_879 (ho : Odd 879) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 879 = p + 4 * q :=
  ⟨859, 5, by norm_num, by norm_num, by norm_num⟩
private theorem exists_880 (ho : Odd 880) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 880 = p + 4 * q :=
  absurd ho (by decide)
private theorem exists_881 (ho : Odd 881) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 881 = p + 4 * q :=
  ⟨853, 7, by norm_num, by norm_num, by norm_num⟩
private theorem exists_882 (ho : Odd 882) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 882 = p + 4 * q :=
  absurd ho (by decide)
private theorem exists_883 (ho : Odd 883) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 883 = p + 4 * q :=
  ⟨863, 5, by norm_num, by norm_num, by norm_num⟩
private theorem exists_884 (ho : Odd 884) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 884 = p + 4 * q :=
  absurd ho (by decide)
private theorem exists_885 (ho : Odd 885) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 885 = p + 4 * q :=
  ⟨877, 2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_886 (ho : Odd 886) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 886 = p + 4 * q :=
  absurd ho (by decide)
private theorem exists_887 (ho : Odd 887) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 887 = p + 4 * q :=
  ⟨859, 7, by norm_num, by norm_num, by norm_num⟩
private theorem exists_888 (ho : Odd 888) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 888 = p + 4 * q :=
  absurd ho (by decide)
private theorem exists_889 (ho : Odd 889) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 889 = p + 4 * q :=
  ⟨881, 2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_890 (ho : Odd 890) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 890 = p + 4 * q :=
  absurd ho (by decide)
private theorem exists_891 (ho : Odd 891) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 891 = p + 4 * q :=
  ⟨883, 2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_892 (ho : Odd 892) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 892 = p + 4 * q :=
  absurd ho (by decide)
private theorem exists_893 (ho : Odd 893) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 893 = p + 4 * q :=
  ⟨881, 3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_894 (ho : Odd 894) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 894 = p + 4 * q :=
  absurd ho (by decide)
private theorem exists_895 (ho : Odd 895) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 895 = p + 4 * q :=
  ⟨887, 2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_896 (ho : Odd 896) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 896 = p + 4 * q :=
  absurd ho (by decide)
private theorem exists_897 (ho : Odd 897) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 897 = p + 4 * q :=
  ⟨877, 5, by norm_num, by norm_num, by norm_num⟩
private theorem exists_898 (ho : Odd 898) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 898 = p + 4 * q :=
  absurd ho (by decide)
private theorem exists_899 (ho : Odd 899) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 899 = p + 4 * q :=
  ⟨887, 3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_900 (ho : Odd 900) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 900 = p + 4 * q :=
  absurd ho (by decide)
private theorem exists_901 (ho : Odd 901) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 901 = p + 4 * q :=
  ⟨881, 5, by norm_num, by norm_num, by norm_num⟩
private theorem exists_902 (ho : Odd 902) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 902 = p + 4 * q :=
  absurd ho (by decide)
private theorem exists_903 (ho : Odd 903) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 903 = p + 4 * q :=
  ⟨883, 5, by norm_num, by norm_num, by norm_num⟩
private theorem exists_904 (ho : Odd 904) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 904 = p + 4 * q :=
  absurd ho (by decide)
private theorem exists_905 (ho : Odd 905) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 905 = p + 4 * q :=
  ⟨877, 7, by norm_num, by norm_num, by norm_num⟩
private theorem exists_906 (ho : Odd 906) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 906 = p + 4 * q :=
  absurd ho (by decide)
private theorem exists_907 (ho : Odd 907) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 907 = p + 4 * q :=
  ⟨887, 5, by norm_num, by norm_num, by norm_num⟩
private theorem exists_908 (ho : Odd 908) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 908 = p + 4 * q :=
  absurd ho (by decide)
private theorem exists_909 (ho : Odd 909) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 909 = p + 4 * q :=
  ⟨881, 7, by norm_num, by norm_num, by norm_num⟩
private theorem exists_910 (ho : Odd 910) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 910 = p + 4 * q :=
  absurd ho (by decide)
private theorem exists_911 (ho : Odd 911) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 911 = p + 4 * q :=
  ⟨883, 7, by norm_num, by norm_num, by norm_num⟩
private theorem exists_912 (ho : Odd 912) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 912 = p + 4 * q :=
  absurd ho (by decide)
private theorem exists_913 (ho : Odd 913) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 913 = p + 4 * q :=
  ⟨821, 23, by norm_num, by norm_num, by norm_num⟩
private theorem exists_914 (ho : Odd 914) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 914 = p + 4 * q :=
  absurd ho (by decide)
private theorem exists_915 (ho : Odd 915) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 915 = p + 4 * q :=
  ⟨907, 2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_916 (ho : Odd 916) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 916 = p + 4 * q :=
  absurd ho (by decide)
private theorem exists_917 (ho : Odd 917) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 917 = p + 4 * q :=
  ⟨769, 37, by norm_num, by norm_num, by norm_num⟩
private theorem exists_918 (ho : Odd 918) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 918 = p + 4 * q :=
  absurd ho (by decide)
private theorem exists_919 (ho : Odd 919) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 919 = p + 4 * q :=
  ⟨911, 2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_920 (ho : Odd 920) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 920 = p + 4 * q :=
  absurd ho (by decide)
private theorem exists_921 (ho : Odd 921) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 921 = p + 4 * q :=
  ⟨877, 11, by norm_num, by norm_num, by norm_num⟩
private theorem exists_922 (ho : Odd 922) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 922 = p + 4 * q :=
  absurd ho (by decide)
private theorem exists_923 (ho : Odd 923) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 923 = p + 4 * q :=
  ⟨911, 3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_924 (ho : Odd 924) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 924 = p + 4 * q :=
  absurd ho (by decide)
private theorem exists_925 (ho : Odd 925) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 925 = p + 4 * q :=
  ⟨881, 11, by norm_num, by norm_num, by norm_num⟩
private theorem exists_926 (ho : Odd 926) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 926 = p + 4 * q :=
  absurd ho (by decide)
private theorem exists_927 (ho : Odd 927) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 927 = p + 4 * q :=
  ⟨919, 2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_928 (ho : Odd 928) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 928 = p + 4 * q :=
  absurd ho (by decide)
private theorem exists_929 (ho : Odd 929) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 929 = p + 4 * q :=
  ⟨877, 13, by norm_num, by norm_num, by norm_num⟩
private theorem exists_930 (ho : Odd 930) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 930 = p + 4 * q :=
  absurd ho (by decide)
private theorem exists_931 (ho : Odd 931) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 931 = p + 4 * q :=
  ⟨919, 3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_932 (ho : Odd 932) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 932 = p + 4 * q :=
  absurd ho (by decide)
private theorem exists_933 (ho : Odd 933) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 933 = p + 4 * q :=
  ⟨881, 13, by norm_num, by norm_num, by norm_num⟩
private theorem exists_934 (ho : Odd 934) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 934 = p + 4 * q :=
  absurd ho (by decide)
private theorem exists_935 (ho : Odd 935) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 935 = p + 4 * q :=
  ⟨907, 7, by norm_num, by norm_num, by norm_num⟩
private theorem exists_936 (ho : Odd 936) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 936 = p + 4 * q :=
  absurd ho (by decide)
private theorem exists_937 (ho : Odd 937) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 937 = p + 4 * q :=
  ⟨929, 2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_938 (ho : Odd 938) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 938 = p + 4 * q :=
  absurd ho (by decide)
private theorem exists_939 (ho : Odd 939) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 939 = p + 4 * q :=
  ⟨919, 5, by norm_num, by norm_num, by norm_num⟩
private theorem exists_940 (ho : Odd 940) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 940 = p + 4 * q :=
  absurd ho (by decide)
private theorem exists_941 (ho : Odd 941) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 941 = p + 4 * q :=
  ⟨929, 3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_942 (ho : Odd 942) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 942 = p + 4 * q :=
  absurd ho (by decide)
private theorem exists_943 (ho : Odd 943) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 943 = p + 4 * q :=
  ⟨827, 29, by norm_num, by norm_num, by norm_num⟩
private theorem exists_944 (ho : Odd 944) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 944 = p + 4 * q :=
  absurd ho (by decide)
private theorem exists_945 (ho : Odd 945) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 945 = p + 4 * q :=
  ⟨937, 2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_946 (ho : Odd 946) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 946 = p + 4 * q :=
  absurd ho (by decide)
private theorem exists_947 (ho : Odd 947) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 947 = p + 4 * q :=
  ⟨919, 7, by norm_num, by norm_num, by norm_num⟩
private theorem exists_948 (ho : Odd 948) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 948 = p + 4 * q :=
  absurd ho (by decide)
private theorem exists_949 (ho : Odd 949) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 949 = p + 4 * q :=
  ⟨941, 2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_950 (ho : Odd 950) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 950 = p + 4 * q :=
  absurd ho (by decide)
private theorem exists_951 (ho : Odd 951) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 951 = p + 4 * q :=
  ⟨907, 11, by norm_num, by norm_num, by norm_num⟩
private theorem exists_952 (ho : Odd 952) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 952 = p + 4 * q :=
  absurd ho (by decide)
private theorem exists_953 (ho : Odd 953) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 953 = p + 4 * q :=
  ⟨941, 3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_954 (ho : Odd 954) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 954 = p + 4 * q :=
  absurd ho (by decide)
private theorem exists_955 (ho : Odd 955) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 955 = p + 4 * q :=
  ⟨947, 2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_956 (ho : Odd 956) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 956 = p + 4 * q :=
  absurd ho (by decide)
private theorem exists_957 (ho : Odd 957) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 957 = p + 4 * q :=
  ⟨937, 5, by norm_num, by norm_num, by norm_num⟩
private theorem exists_958 (ho : Odd 958) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 958 = p + 4 * q :=
  absurd ho (by decide)
private theorem exists_959 (ho : Odd 959) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 959 = p + 4 * q :=
  ⟨947, 3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_960 (ho : Odd 960) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 960 = p + 4 * q :=
  absurd ho (by decide)
private theorem exists_961 (ho : Odd 961) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 961 = p + 4 * q :=
  ⟨953, 2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_962 (ho : Odd 962) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 962 = p + 4 * q :=
  absurd ho (by decide)
private theorem exists_963 (ho : Odd 963) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 963 = p + 4 * q :=
  ⟨919, 11, by norm_num, by norm_num, by norm_num⟩
private theorem exists_964 (ho : Odd 964) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 964 = p + 4 * q :=
  absurd ho (by decide)
private theorem exists_965 (ho : Odd 965) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 965 = p + 4 * q :=
  ⟨953, 3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_966 (ho : Odd 966) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 966 = p + 4 * q :=
  absurd ho (by decide)
private theorem exists_967 (ho : Odd 967) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 967 = p + 4 * q :=
  ⟨947, 5, by norm_num, by norm_num, by norm_num⟩
private theorem exists_968 (ho : Odd 968) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 968 = p + 4 * q :=
  absurd ho (by decide)
private theorem exists_969 (ho : Odd 969) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 969 = p + 4 * q :=
  ⟨941, 7, by norm_num, by norm_num, by norm_num⟩
private theorem exists_970 (ho : Odd 970) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 970 = p + 4 * q :=
  absurd ho (by decide)
private theorem exists_971 (ho : Odd 971) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 971 = p + 4 * q :=
  ⟨919, 13, by norm_num, by norm_num, by norm_num⟩
private theorem exists_972 (ho : Odd 972) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 972 = p + 4 * q :=
  absurd ho (by decide)
private theorem exists_973 (ho : Odd 973) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 973 = p + 4 * q :=
  ⟨953, 5, by norm_num, by norm_num, by norm_num⟩
private theorem exists_974 (ho : Odd 974) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 974 = p + 4 * q :=
  absurd ho (by decide)
private theorem exists_975 (ho : Odd 975) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 975 = p + 4 * q :=
  ⟨967, 2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_976 (ho : Odd 976) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 976 = p + 4 * q :=
  absurd ho (by decide)
private theorem exists_977 (ho : Odd 977) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 977 = p + 4 * q :=
  ⟨853, 31, by norm_num, by norm_num, by norm_num⟩
private theorem exists_978 (ho : Odd 978) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 978 = p + 4 * q :=
  absurd ho (by decide)
private theorem exists_979 (ho : Odd 979) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 979 = p + 4 * q :=
  ⟨971, 2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_980 (ho : Odd 980) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 980 = p + 4 * q :=
  absurd ho (by decide)
private theorem exists_981 (ho : Odd 981) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 981 = p + 4 * q :=
  ⟨953, 7, by norm_num, by norm_num, by norm_num⟩
private theorem exists_982 (ho : Odd 982) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 982 = p + 4 * q :=
  absurd ho (by decide)
private theorem exists_983 (ho : Odd 983) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 983 = p + 4 * q :=
  ⟨971, 3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_984 (ho : Odd 984) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 984 = p + 4 * q :=
  absurd ho (by decide)
private theorem exists_985 (ho : Odd 985) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 985 = p + 4 * q :=
  ⟨977, 2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_986 (ho : Odd 986) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 986 = p + 4 * q :=
  absurd ho (by decide)
private theorem exists_987 (ho : Odd 987) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 987 = p + 4 * q :=
  ⟨967, 5, by norm_num, by norm_num, by norm_num⟩
private theorem exists_988 (ho : Odd 988) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 988 = p + 4 * q :=
  absurd ho (by decide)
private theorem exists_989 (ho : Odd 989) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 989 = p + 4 * q :=
  ⟨977, 3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_990 (ho : Odd 990) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 990 = p + 4 * q :=
  absurd ho (by decide)
private theorem exists_991 (ho : Odd 991) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 991 = p + 4 * q :=
  ⟨983, 2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_992 (ho : Odd 992) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 992 = p + 4 * q :=
  absurd ho (by decide)
private theorem exists_993 (ho : Odd 993) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 993 = p + 4 * q :=
  ⟨941, 13, by norm_num, by norm_num, by norm_num⟩
private theorem exists_994 (ho : Odd 994) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 994 = p + 4 * q :=
  absurd ho (by decide)
private theorem exists_995 (ho : Odd 995) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 995 = p + 4 * q :=
  ⟨983, 3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_996 (ho : Odd 996) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 996 = p + 4 * q :=
  absurd ho (by decide)
private theorem exists_997 (ho : Odd 997) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 997 = p + 4 * q :=
  ⟨977, 5, by norm_num, by norm_num, by norm_num⟩
private theorem exists_998 (ho : Odd 998) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 998 = p + 4 * q :=
  absurd ho (by decide)
private theorem exists_999 (ho : Odd 999) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 999 = p + 4 * q :=
  ⟨991, 2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1000 (ho : Odd 1000) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 1000 = p + 4 * q :=
  absurd ho (by decide)

private theorem block_851_875 (m : ℕ) (hlo : 851 ≤ m) (hhi : m ≤ 875) (h0 : Odd m) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ m = p + 4 * q := by
  interval_cases m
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
private theorem block_876_900 (m : ℕ) (hlo : 876 ≤ m) (hhi : m ≤ 900) (h0 : Odd m) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ m = p + 4 * q := by
  interval_cases m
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
private theorem block_901_925 (m : ℕ) (hlo : 901 ≤ m) (hhi : m ≤ 925) (h0 : Odd m) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ m = p + 4 * q := by
  interval_cases m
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
private theorem block_926_950 (m : ℕ) (hlo : 926 ≤ m) (hhi : m ≤ 950) (h0 : Odd m) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ m = p + 4 * q := by
  interval_cases m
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
private theorem block_951_975 (m : ℕ) (hlo : 951 ≤ m) (hhi : m ≤ 975) (h0 : Odd m) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ m = p + 4 * q := by
  interval_cases m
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
  · exact exists_967 h0
  · exact exists_968 h0
  · exact exists_969 h0
  · exact exists_970 h0
  · exact exists_971 h0
  · exact exists_972 h0
  · exact exists_973 h0
  · exact exists_974 h0
  · exact exists_975 h0
private theorem block_976_1000 (m : ℕ) (hlo : 976 ≤ m) (hhi : m ≤ 1000) (h0 : Odd m) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ m = p + 4 * q := by
  interval_cases m
  · exact exists_976 h0
  · exact exists_977 h0
  · exact exists_978 h0
  · exact exists_979 h0
  · exact exists_980 h0
  · exact exists_981 h0
  · exact exists_982 h0
  · exact exists_983 h0
  · exact exists_984 h0
  · exact exists_985 h0
  · exact exists_986 h0
  · exact exists_987 h0
  · exact exists_988 h0
  · exact exists_989 h0
  · exact exists_990 h0
  · exact exists_991 h0
  · exact exists_992 h0
  · exact exists_993 h0
  · exact exists_994 h0
  · exact exists_995 h0
  · exact exists_996 h0
  · exact exists_997 h0
  · exact exists_998 h0
  · exact exists_999 h0
  · exact exists_1000 h0

private theorem of_range (m : ℕ) (hlo : 851 ≤ m) (hN : m ≤ 1000) (h0 : Odd m) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ m = p + 4 * q := by
  rcases Nat.lt_or_ge m 876 with h876 | h876
  · exact block_851_875 m hlo (Nat.lt_succ_iff.mp h876) h0
  rcases Nat.lt_or_ge m 901 with h901 | h901
  · exact block_876_900 m h876 (Nat.lt_succ_iff.mp h901) h0
  rcases Nat.lt_or_ge m 926 with h926 | h926
  · exact block_901_925 m h901 (Nat.lt_succ_iff.mp h926) h0
  rcases Nat.lt_or_ge m 951 with h951 | h951
  · exact block_926_950 m h926 (Nat.lt_succ_iff.mp h951) h0
  rcases Nat.lt_or_ge m 976 with h976 | h976
  · exact block_951_975 m h951 (Nat.lt_succ_iff.mp h976) h0
  exact block_976_1000 m h976 hN h0

def H1 : Prop := ∀ m : ℕ, 850 < m → m ≤ 1000 → Odd m → ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ m = p + 4 * q

def H2 : Prop := ∀ m : ℕ, 1000 < m → Odd m → ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ m = p + 4 * q

theorem H1_holds : H1 := by
  intro m hlo hhi h0
  have hl : 851 ≤ m := by omega
  exact of_range m hl hhi h0

theorem main : H1 → H2 → OMA.R_oeis_a219252_R1_H1_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 m hlo a0
  by_cases hle : m ≤ 1000
  · exact h1 m hlo hle a0
  · exact h2 m (by omega) a0

end OMA.R_oeis_a219252_R1_H1_R1_H2_R1_H2_R1_H2_R1

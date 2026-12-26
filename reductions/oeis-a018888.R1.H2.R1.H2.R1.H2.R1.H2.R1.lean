import OMAReductions.R_oeis_a018888_R1_H2_R1_H2_R1_H2_R1
import Mathlib

/-! Threshold split for H2 of oeis-a018888.R1.H2.R1.H2.R1.H2.R1 at n = 1054 (cases in [905, 1054]). -/

namespace OMA.R_oeis_a018888_R1_H2_R1_H2_R1_H2_R1_H2_R1

open OMA.S_oeis_a018888

private theorem exists_905 (h8 : ¬ 8 ∣ 905) : SumSevenCubes 905 :=
  ⟨![9, 5, 3, 2, 2, 2, 0], by simp [Fin.sum_univ_succ]⟩
private theorem exists_906 (h8 : ¬ 8 ∣ 906) : SumSevenCubes 906 :=
  ⟨![9, 5, 3, 2, 2, 2, 1], by simp [Fin.sum_univ_succ]⟩
private theorem exists_907 (h8 : ¬ 8 ∣ 907) : SumSevenCubes 907 :=
  ⟨![8, 7, 3, 2, 2, 2, 1], by simp [Fin.sum_univ_succ]⟩
private theorem exists_908 (h8 : ¬ 8 ∣ 908) : SumSevenCubes 908 :=
  ⟨![9, 5, 3, 3, 0, 0, 0], by simp [Fin.sum_univ_succ]⟩
private theorem exists_909 (h8 : ¬ 8 ∣ 909) : SumSevenCubes 909 :=
  ⟨![9, 5, 3, 3, 1, 0, 0], by simp [Fin.sum_univ_succ]⟩
private theorem exists_910 (h8 : ¬ 8 ∣ 910) : SumSevenCubes 910 :=
  ⟨![9, 5, 3, 3, 1, 1, 0], by simp [Fin.sum_univ_succ]⟩
private theorem exists_911 (h8 : ¬ 8 ∣ 911) : SumSevenCubes 911 :=
  ⟨![9, 5, 3, 3, 1, 1, 1], by simp [Fin.sum_univ_succ]⟩
private theorem exists_912 (h8 : ¬ 8 ∣ 912) : SumSevenCubes 912 :=
  absurd (by decide) h8
private theorem exists_913 (h8 : ¬ 8 ∣ 913) : SumSevenCubes 913 :=
  ⟨![9, 5, 3, 2, 2, 2, 2], by simp [Fin.sum_univ_succ]⟩
private theorem exists_914 (h8 : ¬ 8 ∣ 914) : SumSevenCubes 914 :=
  ⟨![8, 7, 3, 2, 2, 2, 2], by simp [Fin.sum_univ_succ]⟩
private theorem exists_915 (h8 : ¬ 8 ∣ 915) : SumSevenCubes 915 :=
  ⟨![8, 6, 5, 3, 3, 2, 0], by simp [Fin.sum_univ_succ]⟩
private theorem exists_916 (h8 : ¬ 8 ∣ 916) : SumSevenCubes 916 :=
  ⟨![9, 5, 3, 3, 2, 0, 0], by simp [Fin.sum_univ_succ]⟩
private theorem exists_917 (h8 : ¬ 8 ∣ 917) : SumSevenCubes 917 :=
  ⟨![9, 5, 3, 3, 2, 1, 0], by simp [Fin.sum_univ_succ]⟩
private theorem exists_918 (h8 : ¬ 8 ∣ 918) : SumSevenCubes 918 :=
  ⟨![9, 5, 4, 0, 0, 0, 0], by simp [Fin.sum_univ_succ]⟩
private theorem exists_919 (h8 : ¬ 8 ∣ 919) : SumSevenCubes 919 :=
  ⟨![9, 5, 4, 1, 0, 0, 0], by simp [Fin.sum_univ_succ]⟩
private theorem exists_920 (h8 : ¬ 8 ∣ 920) : SumSevenCubes 920 :=
  absurd (by decide) h8
private theorem exists_921 (h8 : ¬ 8 ∣ 921) : SumSevenCubes 921 :=
  ⟨![9, 5, 4, 1, 1, 1, 0], by simp [Fin.sum_univ_succ]⟩
private theorem exists_922 (h8 : ¬ 8 ∣ 922) : SumSevenCubes 922 :=
  ⟨![9, 5, 4, 1, 1, 1, 1], by simp [Fin.sum_univ_succ]⟩
private theorem exists_923 (h8 : ¬ 8 ∣ 923) : SumSevenCubes 923 :=
  ⟨![9, 4, 4, 4, 1, 1, 0], by simp [Fin.sum_univ_succ]⟩
private theorem exists_924 (h8 : ¬ 8 ∣ 924) : SumSevenCubes 924 :=
  ⟨![9, 5, 3, 3, 2, 2, 0], by simp [Fin.sum_univ_succ]⟩
private theorem exists_925 (h8 : ¬ 8 ∣ 925) : SumSevenCubes 925 :=
  ⟨![9, 5, 3, 3, 2, 2, 1], by simp [Fin.sum_univ_succ]⟩
private theorem exists_926 (h8 : ¬ 8 ∣ 926) : SumSevenCubes 926 :=
  ⟨![9, 5, 4, 2, 0, 0, 0], by simp [Fin.sum_univ_succ]⟩
private theorem exists_927 (h8 : ¬ 8 ∣ 927) : SumSevenCubes 927 :=
  ⟨![9, 5, 4, 2, 1, 0, 0], by simp [Fin.sum_univ_succ]⟩
private theorem exists_928 (h8 : ¬ 8 ∣ 928) : SumSevenCubes 928 :=
  absurd (by decide) h8
private theorem exists_929 (h8 : ¬ 8 ∣ 929) : SumSevenCubes 929 :=
  ⟨![9, 5, 4, 2, 1, 1, 1], by simp [Fin.sum_univ_succ]⟩
private theorem exists_930 (h8 : ¬ 8 ∣ 930) : SumSevenCubes 930 :=
  ⟨![9, 4, 4, 4, 2, 1, 0], by simp [Fin.sum_univ_succ]⟩
private theorem exists_931 (h8 : ¬ 8 ∣ 931) : SumSevenCubes 931 :=
  ⟨![9, 4, 4, 4, 2, 1, 1], by simp [Fin.sum_univ_succ]⟩
private theorem exists_932 (h8 : ¬ 8 ∣ 932) : SumSevenCubes 932 :=
  ⟨![9, 5, 3, 3, 2, 2, 2], by simp [Fin.sum_univ_succ]⟩
private theorem exists_933 (h8 : ¬ 8 ∣ 933) : SumSevenCubes 933 :=
  ⟨![8, 7, 3, 3, 2, 2, 2], by simp [Fin.sum_univ_succ]⟩
private theorem exists_934 (h8 : ¬ 8 ∣ 934) : SumSevenCubes 934 :=
  ⟨![9, 5, 4, 2, 2, 0, 0], by simp [Fin.sum_univ_succ]⟩
private theorem exists_935 (h8 : ¬ 8 ∣ 935) : SumSevenCubes 935 :=
  ⟨![9, 5, 4, 2, 2, 1, 0], by simp [Fin.sum_univ_succ]⟩
private theorem exists_936 (h8 : ¬ 8 ∣ 936) : SumSevenCubes 936 :=
  absurd (by decide) h8
private theorem exists_937 (h8 : ¬ 8 ∣ 937) : SumSevenCubes 937 :=
  ⟨![9, 5, 3, 3, 3, 1, 1], by simp [Fin.sum_univ_succ]⟩
private theorem exists_938 (h8 : ¬ 8 ∣ 938) : SumSevenCubes 938 :=
  ⟨![9, 4, 4, 4, 2, 2, 1], by simp [Fin.sum_univ_succ]⟩
private theorem exists_939 (h8 : ¬ 8 ∣ 939) : SumSevenCubes 939 :=
  ⟨![9, 4, 4, 3, 3, 3, 1], by simp [Fin.sum_univ_succ]⟩
private theorem exists_940 (h8 : ¬ 8 ∣ 940) : SumSevenCubes 940 :=
  ⟨![7, 7, 5, 4, 4, 1, 0], by simp [Fin.sum_univ_succ]⟩
private theorem exists_941 (h8 : ¬ 8 ∣ 941) : SumSevenCubes 941 :=
  ⟨![8, 6, 5, 4, 2, 2, 2], by simp [Fin.sum_univ_succ]⟩
private theorem exists_942 (h8 : ¬ 8 ∣ 942) : SumSevenCubes 942 :=
  ⟨![9, 5, 4, 2, 2, 2, 0], by simp [Fin.sum_univ_succ]⟩
private theorem exists_943 (h8 : ¬ 8 ∣ 943) : SumSevenCubes 943 :=
  ⟨![9, 5, 4, 2, 2, 2, 1], by simp [Fin.sum_univ_succ]⟩
private theorem exists_944 (h8 : ¬ 8 ∣ 944) : SumSevenCubes 944 :=
  absurd (by decide) h8
private theorem exists_945 (h8 : ¬ 8 ∣ 945) : SumSevenCubes 945 :=
  ⟨![9, 6, 0, 0, 0, 0, 0], by simp [Fin.sum_univ_succ]⟩
private theorem exists_946 (h8 : ¬ 8 ∣ 946) : SumSevenCubes 946 :=
  ⟨![9, 6, 1, 0, 0, 0, 0], by simp [Fin.sum_univ_succ]⟩
private theorem exists_947 (h8 : ¬ 8 ∣ 947) : SumSevenCubes 947 :=
  ⟨![9, 6, 1, 1, 0, 0, 0], by simp [Fin.sum_univ_succ]⟩
private theorem exists_948 (h8 : ¬ 8 ∣ 948) : SumSevenCubes 948 :=
  ⟨![9, 6, 1, 1, 1, 0, 0], by simp [Fin.sum_univ_succ]⟩
private theorem exists_949 (h8 : ¬ 8 ∣ 949) : SumSevenCubes 949 :=
  ⟨![9, 6, 1, 1, 1, 1, 0], by simp [Fin.sum_univ_succ]⟩
private theorem exists_950 (h8 : ¬ 8 ∣ 950) : SumSevenCubes 950 :=
  ⟨![9, 6, 1, 1, 1, 1, 1], by simp [Fin.sum_univ_succ]⟩
private theorem exists_951 (h8 : ¬ 8 ∣ 951) : SumSevenCubes 951 :=
  ⟨![9, 5, 3, 3, 3, 2, 2], by simp [Fin.sum_univ_succ]⟩
private theorem exists_952 (h8 : ¬ 8 ∣ 952) : SumSevenCubes 952 :=
  absurd (by decide) h8
private theorem exists_953 (h8 : ¬ 8 ∣ 953) : SumSevenCubes 953 :=
  ⟨![9, 6, 2, 0, 0, 0, 0], by simp [Fin.sum_univ_succ]⟩
private theorem exists_954 (h8 : ¬ 8 ∣ 954) : SumSevenCubes 954 :=
  ⟨![9, 6, 2, 1, 0, 0, 0], by simp [Fin.sum_univ_succ]⟩
private theorem exists_955 (h8 : ¬ 8 ∣ 955) : SumSevenCubes 955 :=
  ⟨![9, 6, 2, 1, 1, 0, 0], by simp [Fin.sum_univ_succ]⟩
private theorem exists_956 (h8 : ¬ 8 ∣ 956) : SumSevenCubes 956 :=
  ⟨![9, 6, 2, 1, 1, 1, 0], by simp [Fin.sum_univ_succ]⟩
private theorem exists_957 (h8 : ¬ 8 ∣ 957) : SumSevenCubes 957 :=
  ⟨![9, 6, 2, 1, 1, 1, 1], by simp [Fin.sum_univ_succ]⟩
private theorem exists_958 (h8 : ¬ 8 ∣ 958) : SumSevenCubes 958 :=
  ⟨![7, 7, 6, 3, 3, 1, 1], by simp [Fin.sum_univ_succ]⟩
private theorem exists_959 (h8 : ¬ 8 ∣ 959) : SumSevenCubes 959 :=
  ⟨![8, 5, 5, 5, 4, 2, 0], by simp [Fin.sum_univ_succ]⟩
private theorem exists_960 (h8 : ¬ 8 ∣ 960) : SumSevenCubes 960 :=
  absurd (by decide) h8
private theorem exists_961 (h8 : ¬ 8 ∣ 961) : SumSevenCubes 961 :=
  ⟨![9, 6, 2, 2, 0, 0, 0], by simp [Fin.sum_univ_succ]⟩
private theorem exists_962 (h8 : ¬ 8 ∣ 962) : SumSevenCubes 962 :=
  ⟨![9, 6, 2, 2, 1, 0, 0], by simp [Fin.sum_univ_succ]⟩
private theorem exists_963 (h8 : ¬ 8 ∣ 963) : SumSevenCubes 963 :=
  ⟨![9, 6, 2, 2, 1, 1, 0], by simp [Fin.sum_univ_succ]⟩
private theorem exists_964 (h8 : ¬ 8 ∣ 964) : SumSevenCubes 964 :=
  ⟨![9, 6, 2, 2, 1, 1, 1], by simp [Fin.sum_univ_succ]⟩
private theorem exists_965 (h8 : ¬ 8 ∣ 965) : SumSevenCubes 965 :=
  ⟨![9, 4, 4, 3, 3, 3, 3], by simp [Fin.sum_univ_succ]⟩
private theorem exists_966 (h8 : ¬ 8 ∣ 966) : SumSevenCubes 966 :=
  ⟨![7, 7, 6, 4, 0, 0, 0], by simp [Fin.sum_univ_succ]⟩
private theorem exists_967 (h8 : ¬ 8 ∣ 967) : SumSevenCubes 967 :=
  ⟨![8, 5, 5, 5, 4, 2, 2], by simp [Fin.sum_univ_succ]⟩
private theorem exists_968 (h8 : ¬ 8 ∣ 968) : SumSevenCubes 968 :=
  absurd (by decide) h8
private theorem exists_969 (h8 : ¬ 8 ∣ 969) : SumSevenCubes 969 :=
  ⟨![9, 6, 2, 2, 2, 0, 0], by simp [Fin.sum_univ_succ]⟩
private theorem exists_970 (h8 : ¬ 8 ∣ 970) : SumSevenCubes 970 :=
  ⟨![9, 6, 2, 2, 2, 1, 0], by simp [Fin.sum_univ_succ]⟩
private theorem exists_971 (h8 : ¬ 8 ∣ 971) : SumSevenCubes 971 :=
  ⟨![9, 6, 2, 2, 2, 1, 1], by simp [Fin.sum_univ_succ]⟩
private theorem exists_972 (h8 : ¬ 8 ∣ 972) : SumSevenCubes 972 :=
  ⟨![9, 6, 3, 0, 0, 0, 0], by simp [Fin.sum_univ_succ]⟩
private theorem exists_973 (h8 : ¬ 8 ∣ 973) : SumSevenCubes 973 :=
  ⟨![9, 6, 3, 1, 0, 0, 0], by simp [Fin.sum_univ_succ]⟩
private theorem exists_974 (h8 : ¬ 8 ∣ 974) : SumSevenCubes 974 :=
  ⟨![9, 6, 3, 1, 1, 0, 0], by simp [Fin.sum_univ_succ]⟩
private theorem exists_975 (h8 : ¬ 8 ∣ 975) : SumSevenCubes 975 :=
  ⟨![9, 6, 3, 1, 1, 1, 0], by simp [Fin.sum_univ_succ]⟩
private theorem exists_976 (h8 : ¬ 8 ∣ 976) : SumSevenCubes 976 :=
  absurd (by decide) h8
private theorem exists_977 (h8 : ¬ 8 ∣ 977) : SumSevenCubes 977 :=
  ⟨![9, 6, 2, 2, 2, 2, 0], by simp [Fin.sum_univ_succ]⟩
private theorem exists_978 (h8 : ¬ 8 ∣ 978) : SumSevenCubes 978 :=
  ⟨![9, 6, 2, 2, 2, 2, 1], by simp [Fin.sum_univ_succ]⟩
private theorem exists_979 (h8 : ¬ 8 ∣ 979) : SumSevenCubes 979 :=
  ⟨![9, 5, 5, 0, 0, 0, 0], by simp [Fin.sum_univ_succ]⟩
private theorem exists_980 (h8 : ¬ 8 ∣ 980) : SumSevenCubes 980 :=
  ⟨![9, 6, 3, 2, 0, 0, 0], by simp [Fin.sum_univ_succ]⟩
private theorem exists_981 (h8 : ¬ 8 ∣ 981) : SumSevenCubes 981 :=
  ⟨![9, 6, 3, 2, 1, 0, 0], by simp [Fin.sum_univ_succ]⟩
private theorem exists_982 (h8 : ¬ 8 ∣ 982) : SumSevenCubes 982 :=
  ⟨![9, 6, 3, 2, 1, 1, 0], by simp [Fin.sum_univ_succ]⟩
private theorem exists_983 (h8 : ¬ 8 ∣ 983) : SumSevenCubes 983 :=
  ⟨![9, 6, 3, 2, 1, 1, 1], by simp [Fin.sum_univ_succ]⟩
private theorem exists_984 (h8 : ¬ 8 ∣ 984) : SumSevenCubes 984 :=
  absurd (by decide) h8
private theorem exists_985 (h8 : ¬ 8 ∣ 985) : SumSevenCubes 985 :=
  ⟨![9, 6, 2, 2, 2, 2, 2], by simp [Fin.sum_univ_succ]⟩
private theorem exists_986 (h8 : ¬ 8 ∣ 986) : SumSevenCubes 986 :=
  ⟨![9, 4, 4, 4, 4, 1, 0], by simp [Fin.sum_univ_succ]⟩
private theorem exists_987 (h8 : ¬ 8 ∣ 987) : SumSevenCubes 987 :=
  ⟨![9, 5, 5, 2, 0, 0, 0], by simp [Fin.sum_univ_succ]⟩
private theorem exists_988 (h8 : ¬ 8 ∣ 988) : SumSevenCubes 988 :=
  ⟨![9, 6, 3, 2, 2, 0, 0], by simp [Fin.sum_univ_succ]⟩
private theorem exists_989 (h8 : ¬ 8 ∣ 989) : SumSevenCubes 989 :=
  ⟨![9, 6, 3, 2, 2, 1, 0], by simp [Fin.sum_univ_succ]⟩
private theorem exists_990 (h8 : ¬ 8 ∣ 990) : SumSevenCubes 990 :=
  ⟨![9, 6, 3, 2, 2, 1, 1], by simp [Fin.sum_univ_succ]⟩
private theorem exists_991 (h8 : ¬ 8 ∣ 991) : SumSevenCubes 991 :=
  ⟨![9, 5, 4, 4, 2, 1, 0], by simp [Fin.sum_univ_succ]⟩
private theorem exists_992 (h8 : ¬ 8 ∣ 992) : SumSevenCubes 992 :=
  absurd (by decide) h8
private theorem exists_993 (h8 : ¬ 8 ∣ 993) : SumSevenCubes 993 :=
  ⟨![9, 4, 4, 4, 4, 2, 0], by simp [Fin.sum_univ_succ]⟩
private theorem exists_994 (h8 : ¬ 8 ∣ 994) : SumSevenCubes 994 :=
  ⟨![9, 4, 4, 4, 4, 2, 1], by simp [Fin.sum_univ_succ]⟩
private theorem exists_995 (h8 : ¬ 8 ∣ 995) : SumSevenCubes 995 :=
  ⟨![9, 5, 5, 2, 2, 0, 0], by simp [Fin.sum_univ_succ]⟩
private theorem exists_996 (h8 : ¬ 8 ∣ 996) : SumSevenCubes 996 :=
  ⟨![9, 6, 3, 2, 2, 2, 0], by simp [Fin.sum_univ_succ]⟩
private theorem exists_997 (h8 : ¬ 8 ∣ 997) : SumSevenCubes 997 :=
  ⟨![9, 6, 3, 2, 2, 2, 1], by simp [Fin.sum_univ_succ]⟩
private theorem exists_998 (h8 : ¬ 8 ∣ 998) : SumSevenCubes 998 :=
  ⟨![9, 5, 4, 4, 2, 2, 0], by simp [Fin.sum_univ_succ]⟩
private theorem exists_999 (h8 : ¬ 8 ∣ 999) : SumSevenCubes 999 :=
  ⟨![9, 6, 3, 3, 0, 0, 0], by simp [Fin.sum_univ_succ]⟩
private theorem exists_1000 (h8 : ¬ 8 ∣ 1000) : SumSevenCubes 1000 :=
  absurd (by decide) h8
private theorem exists_1001 (h8 : ¬ 8 ∣ 1001) : SumSevenCubes 1001 :=
  ⟨![10, 1, 0, 0, 0, 0, 0], by simp [Fin.sum_univ_succ]⟩
private theorem exists_1002 (h8 : ¬ 8 ∣ 1002) : SumSevenCubes 1002 :=
  ⟨![10, 1, 1, 0, 0, 0, 0], by simp [Fin.sum_univ_succ]⟩
private theorem exists_1003 (h8 : ¬ 8 ∣ 1003) : SumSevenCubes 1003 :=
  ⟨![10, 1, 1, 1, 0, 0, 0], by simp [Fin.sum_univ_succ]⟩
private theorem exists_1004 (h8 : ¬ 8 ∣ 1004) : SumSevenCubes 1004 :=
  ⟨![10, 1, 1, 1, 1, 0, 0], by simp [Fin.sum_univ_succ]⟩
private theorem exists_1005 (h8 : ¬ 8 ∣ 1005) : SumSevenCubes 1005 :=
  ⟨![10, 1, 1, 1, 1, 1, 0], by simp [Fin.sum_univ_succ]⟩
private theorem exists_1006 (h8 : ¬ 8 ∣ 1006) : SumSevenCubes 1006 :=
  ⟨![10, 1, 1, 1, 1, 1, 1], by simp [Fin.sum_univ_succ]⟩
private theorem exists_1007 (h8 : ¬ 8 ∣ 1007) : SumSevenCubes 1007 :=
  ⟨![9, 6, 3, 3, 2, 0, 0], by simp [Fin.sum_univ_succ]⟩
private theorem exists_1008 (h8 : ¬ 8 ∣ 1008) : SumSevenCubes 1008 :=
  absurd (by decide) h8
private theorem exists_1009 (h8 : ¬ 8 ∣ 1009) : SumSevenCubes 1009 :=
  ⟨![10, 2, 1, 0, 0, 0, 0], by simp [Fin.sum_univ_succ]⟩
private theorem exists_1010 (h8 : ¬ 8 ∣ 1010) : SumSevenCubes 1010 :=
  ⟨![10, 2, 1, 1, 0, 0, 0], by simp [Fin.sum_univ_succ]⟩
private theorem exists_1011 (h8 : ¬ 8 ∣ 1011) : SumSevenCubes 1011 :=
  ⟨![10, 2, 1, 1, 1, 0, 0], by simp [Fin.sum_univ_succ]⟩
private theorem exists_1012 (h8 : ¬ 8 ∣ 1012) : SumSevenCubes 1012 :=
  ⟨![10, 2, 1, 1, 1, 1, 0], by simp [Fin.sum_univ_succ]⟩
private theorem exists_1013 (h8 : ¬ 8 ∣ 1013) : SumSevenCubes 1013 :=
  ⟨![10, 2, 1, 1, 1, 1, 1], by simp [Fin.sum_univ_succ]⟩
private theorem exists_1014 (h8 : ¬ 8 ∣ 1014) : SumSevenCubes 1014 :=
  ⟨![9, 5, 5, 3, 2, 0, 0], by simp [Fin.sum_univ_succ]⟩
private theorem exists_1015 (h8 : ¬ 8 ∣ 1015) : SumSevenCubes 1015 :=
  ⟨![9, 6, 3, 3, 2, 2, 0], by simp [Fin.sum_univ_succ]⟩
private theorem exists_1016 (h8 : ¬ 8 ∣ 1016) : SumSevenCubes 1016 :=
  absurd (by decide) h8
private theorem exists_1017 (h8 : ¬ 8 ∣ 1017) : SumSevenCubes 1017 :=
  ⟨![10, 2, 2, 1, 0, 0, 0], by simp [Fin.sum_univ_succ]⟩
private theorem exists_1018 (h8 : ¬ 8 ∣ 1018) : SumSevenCubes 1018 :=
  ⟨![10, 2, 2, 1, 1, 0, 0], by simp [Fin.sum_univ_succ]⟩
private theorem exists_1019 (h8 : ¬ 8 ∣ 1019) : SumSevenCubes 1019 :=
  ⟨![10, 2, 2, 1, 1, 1, 0], by simp [Fin.sum_univ_succ]⟩
private theorem exists_1020 (h8 : ¬ 8 ∣ 1020) : SumSevenCubes 1020 :=
  ⟨![10, 2, 2, 1, 1, 1, 1], by simp [Fin.sum_univ_succ]⟩
private theorem exists_1021 (h8 : ¬ 8 ∣ 1021) : SumSevenCubes 1021 :=
  ⟨![8, 6, 5, 5, 3, 2, 2], by simp [Fin.sum_univ_succ]⟩
private theorem exists_1022 (h8 : ¬ 8 ∣ 1022) : SumSevenCubes 1022 :=
  ⟨![9, 5, 5, 3, 2, 2, 0], by simp [Fin.sum_univ_succ]⟩
private theorem exists_1023 (h8 : ¬ 8 ∣ 1023) : SumSevenCubes 1023 :=
  ⟨![9, 6, 3, 3, 2, 2, 2], by simp [Fin.sum_univ_succ]⟩
private theorem exists_1024 (h8 : ¬ 8 ∣ 1024) : SumSevenCubes 1024 :=
  absurd (by decide) h8
private theorem exists_1025 (h8 : ¬ 8 ∣ 1025) : SumSevenCubes 1025 :=
  ⟨![10, 2, 2, 2, 1, 0, 0], by simp [Fin.sum_univ_succ]⟩
private theorem exists_1026 (h8 : ¬ 8 ∣ 1026) : SumSevenCubes 1026 :=
  ⟨![10, 2, 2, 2, 1, 1, 0], by simp [Fin.sum_univ_succ]⟩
private theorem exists_1027 (h8 : ¬ 8 ∣ 1027) : SumSevenCubes 1027 :=
  ⟨![10, 3, 0, 0, 0, 0, 0], by simp [Fin.sum_univ_succ]⟩
private theorem exists_1028 (h8 : ¬ 8 ∣ 1028) : SumSevenCubes 1028 :=
  ⟨![10, 3, 1, 0, 0, 0, 0], by simp [Fin.sum_univ_succ]⟩
private theorem exists_1029 (h8 : ¬ 8 ∣ 1029) : SumSevenCubes 1029 :=
  ⟨![10, 3, 1, 1, 0, 0, 0], by simp [Fin.sum_univ_succ]⟩
private theorem exists_1030 (h8 : ¬ 8 ∣ 1030) : SumSevenCubes 1030 :=
  ⟨![10, 3, 1, 1, 1, 0, 0], by simp [Fin.sum_univ_succ]⟩
private theorem exists_1031 (h8 : ¬ 8 ∣ 1031) : SumSevenCubes 1031 :=
  ⟨![10, 3, 1, 1, 1, 1, 0], by simp [Fin.sum_univ_succ]⟩
private theorem exists_1032 (h8 : ¬ 8 ∣ 1032) : SumSevenCubes 1032 :=
  absurd (by decide) h8
private theorem exists_1033 (h8 : ¬ 8 ∣ 1033) : SumSevenCubes 1033 :=
  ⟨![10, 2, 2, 2, 2, 1, 0], by simp [Fin.sum_univ_succ]⟩
private theorem exists_1034 (h8 : ¬ 8 ∣ 1034) : SumSevenCubes 1034 :=
  ⟨![10, 2, 2, 2, 2, 1, 1], by simp [Fin.sum_univ_succ]⟩
private theorem exists_1035 (h8 : ¬ 8 ∣ 1035) : SumSevenCubes 1035 :=
  ⟨![10, 3, 2, 0, 0, 0, 0], by simp [Fin.sum_univ_succ]⟩
private theorem exists_1036 (h8 : ¬ 8 ∣ 1036) : SumSevenCubes 1036 :=
  ⟨![10, 3, 2, 1, 0, 0, 0], by simp [Fin.sum_univ_succ]⟩
private theorem exists_1037 (h8 : ¬ 8 ∣ 1037) : SumSevenCubes 1037 :=
  ⟨![10, 3, 2, 1, 1, 0, 0], by simp [Fin.sum_univ_succ]⟩
private theorem exists_1038 (h8 : ¬ 8 ∣ 1038) : SumSevenCubes 1038 :=
  ⟨![10, 3, 2, 1, 1, 1, 0], by simp [Fin.sum_univ_succ]⟩
private theorem exists_1039 (h8 : ¬ 8 ∣ 1039) : SumSevenCubes 1039 :=
  ⟨![10, 3, 2, 1, 1, 1, 1], by simp [Fin.sum_univ_succ]⟩
private theorem exists_1040 (h8 : ¬ 8 ∣ 1040) : SumSevenCubes 1040 :=
  absurd (by decide) h8
private theorem exists_1041 (h8 : ¬ 8 ∣ 1041) : SumSevenCubes 1041 :=
  ⟨![10, 2, 2, 2, 2, 2, 1], by simp [Fin.sum_univ_succ]⟩
private theorem exists_1042 (h8 : ¬ 8 ∣ 1042) : SumSevenCubes 1042 :=
  ⟨![9, 6, 3, 3, 3, 2, 2], by simp [Fin.sum_univ_succ]⟩
private theorem exists_1043 (h8 : ¬ 8 ∣ 1043) : SumSevenCubes 1043 :=
  ⟨![10, 3, 2, 2, 0, 0, 0], by simp [Fin.sum_univ_succ]⟩
private theorem exists_1044 (h8 : ¬ 8 ∣ 1044) : SumSevenCubes 1044 :=
  ⟨![10, 3, 2, 2, 1, 0, 0], by simp [Fin.sum_univ_succ]⟩
private theorem exists_1045 (h8 : ¬ 8 ∣ 1045) : SumSevenCubes 1045 :=
  ⟨![10, 3, 2, 2, 1, 1, 0], by simp [Fin.sum_univ_succ]⟩
private theorem exists_1046 (h8 : ¬ 8 ∣ 1046) : SumSevenCubes 1046 :=
  ⟨![10, 3, 2, 2, 1, 1, 1], by simp [Fin.sum_univ_succ]⟩
private theorem exists_1047 (h8 : ¬ 8 ∣ 1047) : SumSevenCubes 1047 :=
  ⟨![9, 5, 4, 4, 4, 1, 0], by simp [Fin.sum_univ_succ]⟩
private theorem exists_1048 (h8 : ¬ 8 ∣ 1048) : SumSevenCubes 1048 :=
  absurd (by decide) h8
private theorem exists_1049 (h8 : ¬ 8 ∣ 1049) : SumSevenCubes 1049 :=
  ⟨![9, 5, 5, 3, 3, 2, 2], by simp [Fin.sum_univ_succ]⟩
private theorem exists_1050 (h8 : ¬ 8 ∣ 1050) : SumSevenCubes 1050 :=
  ⟨![9, 4, 4, 4, 4, 4, 1], by simp [Fin.sum_univ_succ]⟩
private theorem exists_1051 (h8 : ¬ 8 ∣ 1051) : SumSevenCubes 1051 :=
  ⟨![10, 3, 2, 2, 2, 0, 0], by simp [Fin.sum_univ_succ]⟩
private theorem exists_1052 (h8 : ¬ 8 ∣ 1052) : SumSevenCubes 1052 :=
  ⟨![10, 3, 2, 2, 2, 1, 0], by simp [Fin.sum_univ_succ]⟩
private theorem exists_1053 (h8 : ¬ 8 ∣ 1053) : SumSevenCubes 1053 :=
  ⟨![10, 3, 2, 2, 2, 1, 1], by simp [Fin.sum_univ_succ]⟩
private theorem exists_1054 (h8 : ¬ 8 ∣ 1054) : SumSevenCubes 1054 :=
  ⟨![10, 3, 3, 0, 0, 0, 0], by simp [Fin.sum_univ_succ]⟩

private theorem block_905_929 (n : ℕ) (hlo : 905 ≤ n) (hhi : n ≤ 929) (h0 : ¬ 8 ∣ n) :
    SumSevenCubes n := by
  interval_cases n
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
  · exact exists_926 h0
  · exact exists_927 h0
  · exact exists_928 h0
  · exact exists_929 h0
private theorem block_930_954 (n : ℕ) (hlo : 930 ≤ n) (hhi : n ≤ 954) (h0 : ¬ 8 ∣ n) :
    SumSevenCubes n := by
  interval_cases n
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
  · exact exists_951 h0
  · exact exists_952 h0
  · exact exists_953 h0
  · exact exists_954 h0
private theorem block_955_979 (n : ℕ) (hlo : 955 ≤ n) (hhi : n ≤ 979) (h0 : ¬ 8 ∣ n) :
    SumSevenCubes n := by
  interval_cases n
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
  · exact exists_976 h0
  · exact exists_977 h0
  · exact exists_978 h0
  · exact exists_979 h0
private theorem block_980_1004 (n : ℕ) (hlo : 980 ≤ n) (hhi : n ≤ 1004) (h0 : ¬ 8 ∣ n) :
    SumSevenCubes n := by
  interval_cases n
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
  · exact exists_1001 h0
  · exact exists_1002 h0
  · exact exists_1003 h0
  · exact exists_1004 h0
private theorem block_1005_1029 (n : ℕ) (hlo : 1005 ≤ n) (hhi : n ≤ 1029) (h0 : ¬ 8 ∣ n) :
    SumSevenCubes n := by
  interval_cases n
  · exact exists_1005 h0
  · exact exists_1006 h0
  · exact exists_1007 h0
  · exact exists_1008 h0
  · exact exists_1009 h0
  · exact exists_1010 h0
  · exact exists_1011 h0
  · exact exists_1012 h0
  · exact exists_1013 h0
  · exact exists_1014 h0
  · exact exists_1015 h0
  · exact exists_1016 h0
  · exact exists_1017 h0
  · exact exists_1018 h0
  · exact exists_1019 h0
  · exact exists_1020 h0
  · exact exists_1021 h0
  · exact exists_1022 h0
  · exact exists_1023 h0
  · exact exists_1024 h0
  · exact exists_1025 h0
  · exact exists_1026 h0
  · exact exists_1027 h0
  · exact exists_1028 h0
  · exact exists_1029 h0
private theorem block_1030_1054 (n : ℕ) (hlo : 1030 ≤ n) (hhi : n ≤ 1054) (h0 : ¬ 8 ∣ n) :
    SumSevenCubes n := by
  interval_cases n
  · exact exists_1030 h0
  · exact exists_1031 h0
  · exact exists_1032 h0
  · exact exists_1033 h0
  · exact exists_1034 h0
  · exact exists_1035 h0
  · exact exists_1036 h0
  · exact exists_1037 h0
  · exact exists_1038 h0
  · exact exists_1039 h0
  · exact exists_1040 h0
  · exact exists_1041 h0
  · exact exists_1042 h0
  · exact exists_1043 h0
  · exact exists_1044 h0
  · exact exists_1045 h0
  · exact exists_1046 h0
  · exact exists_1047 h0
  · exact exists_1048 h0
  · exact exists_1049 h0
  · exact exists_1050 h0
  · exact exists_1051 h0
  · exact exists_1052 h0
  · exact exists_1053 h0
  · exact exists_1054 h0

private theorem of_range (n : ℕ) (hlo : 905 ≤ n) (hN : n ≤ 1054) (h0 : ¬ 8 ∣ n) :
    SumSevenCubes n := by
  rcases Nat.lt_or_ge n 930 with h930 | h930
  · exact block_905_929 n hlo (Nat.lt_succ_iff.mp h930) h0
  rcases Nat.lt_or_ge n 955 with h955 | h955
  · exact block_930_954 n h930 (Nat.lt_succ_iff.mp h955) h0
  rcases Nat.lt_or_ge n 980 with h980 | h980
  · exact block_955_979 n h955 (Nat.lt_succ_iff.mp h980) h0
  rcases Nat.lt_or_ge n 1005 with h1005 | h1005
  · exact block_980_1004 n h980 (Nat.lt_succ_iff.mp h1005) h0
  rcases Nat.lt_or_ge n 1030 with h1030 | h1030
  · exact block_1005_1029 n h1005 (Nat.lt_succ_iff.mp h1030) h0
  exact block_1030_1054 n h1030 hN h0

def H1 : Prop := ∀ n : ℕ, 904 < n → n ≤ 1054 → ¬ 8 ∣ n → SumSevenCubes n

def H2 : Prop := ∀ n : ℕ, 1054 < n → ¬ 8 ∣ n → SumSevenCubes n

theorem H1_holds : H1 := by
  intro n hlo hhi h0
  have hl : 905 ≤ n := by omega
  exact of_range n hl hhi h0

theorem main : H1 → H2 → OMA.R_oeis_a018888_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 n hlo a0
  by_cases hle : n ≤ 1054
  · exact h1 n hlo hle a0
  · exact h2 n (by omega) a0

end OMA.R_oeis_a018888_R1_H2_R1_H2_R1_H2_R1_H2_R1

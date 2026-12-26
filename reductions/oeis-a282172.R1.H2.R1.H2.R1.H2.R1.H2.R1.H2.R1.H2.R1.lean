import OMAReductions.R_oeis_a282172_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
import Mathlib

/-! Threshold split for H2 of oeis-a282172.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1 at n = 1050 (cases in [901, 1050]). -/

namespace OMA.R_oeis_a282172_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

open OMA.S_oeis_a282172

private theorem exists_901 (ho : Odd 901) : ∃ a b c d e : ℕ, 901 = tet a + tet b + tet c + tet d + tet e :=
  ⟨0, 0, 1, 7, 16, by norm_num [tet]⟩
private theorem exists_902 (ho : Odd 902) : ∃ a b c d e : ℕ, 902 = tet a + tet b + tet c + tet d + tet e :=
  absurd ho (by decide)
private theorem exists_903 (ho : Odd 903) : ∃ a b c d e : ℕ, 903 = tet a + tet b + tet c + tet d + tet e :=
  ⟨0, 0, 7, 12, 13, by norm_num [tet]⟩
private theorem exists_904 (ho : Odd 904) : ∃ a b c d e : ℕ, 904 = tet a + tet b + tet c + tet d + tet e :=
  absurd ho (by decide)
private theorem exists_905 (ho : Odd 905) : ∃ a b c d e : ℕ, 905 = tet a + tet b + tet c + tet d + tet e :=
  ⟨0, 1, 2, 7, 16, by norm_num [tet]⟩
private theorem exists_906 (ho : Odd 906) : ∃ a b c d e : ℕ, 906 = tet a + tet b + tet c + tet d + tet e :=
  absurd ho (by decide)
private theorem exists_907 (ho : Odd 907) : ∃ a b c d e : ℕ, 907 = tet a + tet b + tet c + tet d + tet e :=
  ⟨0, 0, 5, 6, 16, by norm_num [tet]⟩
private theorem exists_908 (ho : Odd 908) : ∃ a b c d e : ℕ, 908 = tet a + tet b + tet c + tet d + tet e :=
  absurd ho (by decide)
private theorem exists_909 (ho : Odd 909) : ∃ a b c d e : ℕ, 909 = tet a + tet b + tet c + tet d + tet e :=
  ⟨0, 7, 7, 11, 13, by norm_num [tet]⟩
private theorem exists_910 (ho : Odd 910) : ∃ a b c d e : ℕ, 910 = tet a + tet b + tet c + tet d + tet e :=
  absurd ho (by decide)
private theorem exists_911 (ho : Odd 911) : ∃ a b c d e : ℕ, 911 = tet a + tet b + tet c + tet d + tet e :=
  ⟨0, 0, 1, 13, 13, by norm_num [tet]⟩
private theorem exists_912 (ho : Odd 912) : ∃ a b c d e : ℕ, 912 = tet a + tet b + tet c + tet d + tet e :=
  absurd ho (by decide)
private theorem exists_913 (ho : Odd 913) : ∃ a b c d e : ℕ, 913 = tet a + tet b + tet c + tet d + tet e :=
  ⟨0, 3, 7, 12, 13, by norm_num [tet]⟩
private theorem exists_914 (ho : Odd 914) : ∃ a b c d e : ℕ, 914 = tet a + tet b + tet c + tet d + tet e :=
  absurd ho (by decide)
private theorem exists_915 (ho : Odd 915) : ∃ a b c d e : ℕ, 915 = tet a + tet b + tet c + tet d + tet e :=
  ⟨0, 1, 2, 13, 13, by norm_num [tet]⟩
private theorem exists_916 (ho : Odd 916) : ∃ a b c d e : ℕ, 916 = tet a + tet b + tet c + tet d + tet e :=
  absurd ho (by decide)
private theorem exists_917 (ho : Odd 917) : ∃ a b c d e : ℕ, 917 = tet a + tet b + tet c + tet d + tet e :=
  ⟨0, 3, 5, 6, 16, by norm_num [tet]⟩
private theorem exists_918 (ho : Odd 918) : ∃ a b c d e : ℕ, 918 = tet a + tet b + tet c + tet d + tet e :=
  absurd ho (by decide)
private theorem exists_919 (ho : Odd 919) : ∃ a b c d e : ℕ, 919 = tet a + tet b + tet c + tet d + tet e :=
  ⟨0, 5, 7, 8, 15, by norm_num [tet]⟩
private theorem exists_920 (ho : Odd 920) : ∃ a b c d e : ℕ, 920 = tet a + tet b + tet c + tet d + tet e :=
  absurd ho (by decide)
private theorem exists_921 (ho : Odd 921) : ∃ a b c d e : ℕ, 921 = tet a + tet b + tet c + tet d + tet e :=
  ⟨0, 1, 3, 13, 13, by norm_num [tet]⟩
private theorem exists_922 (ho : Odd 922) : ∃ a b c d e : ℕ, 922 = tet a + tet b + tet c + tet d + tet e :=
  absurd ho (by decide)
private theorem exists_923 (ho : Odd 923) : ∃ a b c d e : ℕ, 923 = tet a + tet b + tet c + tet d + tet e :=
  ⟨0, 4, 7, 12, 13, by norm_num [tet]⟩
private theorem exists_924 (ho : Odd 924) : ∃ a b c d e : ℕ, 924 = tet a + tet b + tet c + tet d + tet e :=
  absurd ho (by decide)
private theorem exists_925 (ho : Odd 925) : ∃ a b c d e : ℕ, 925 = tet a + tet b + tet c + tet d + tet e :=
  ⟨0, 0, 1, 12, 14, by norm_num [tet]⟩
private theorem exists_926 (ho : Odd 926) : ∃ a b c d e : ℕ, 926 = tet a + tet b + tet c + tet d + tet e :=
  absurd ho (by decide)
private theorem exists_927 (ho : Odd 927) : ∃ a b c d e : ℕ, 927 = tet a + tet b + tet c + tet d + tet e :=
  ⟨0, 4, 5, 6, 16, by norm_num [tet]⟩
private theorem exists_928 (ho : Odd 928) : ∃ a b c d e : ℕ, 928 = tet a + tet b + tet c + tet d + tet e :=
  absurd ho (by decide)
private theorem exists_929 (ho : Odd 929) : ∃ a b c d e : ℕ, 929 = tet a + tet b + tet c + tet d + tet e :=
  ⟨0, 0, 7, 9, 15, by norm_num [tet]⟩
private theorem exists_930 (ho : Odd 930) : ∃ a b c d e : ℕ, 930 = tet a + tet b + tet c + tet d + tet e :=
  absurd ho (by decide)
private theorem exists_931 (ho : Odd 931) : ∃ a b c d e : ℕ, 931 = tet a + tet b + tet c + tet d + tet e :=
  ⟨0, 1, 4, 13, 13, by norm_num [tet]⟩
private theorem exists_932 (ho : Odd 932) : ∃ a b c d e : ℕ, 932 = tet a + tet b + tet c + tet d + tet e :=
  absurd ho (by decide)
private theorem exists_933 (ho : Odd 933) : ∃ a b c d e : ℕ, 933 = tet a + tet b + tet c + tet d + tet e :=
  ⟨0, 2, 7, 9, 15, by norm_num [tet]⟩
private theorem exists_934 (ho : Odd 934) : ∃ a b c d e : ℕ, 934 = tet a + tet b + tet c + tet d + tet e :=
  absurd ho (by decide)
private theorem exists_935 (ho : Odd 935) : ∃ a b c d e : ℕ, 935 = tet a + tet b + tet c + tet d + tet e :=
  ⟨0, 0, 5, 7, 16, by norm_num [tet]⟩
private theorem exists_936 (ho : Odd 936) : ∃ a b c d e : ℕ, 936 = tet a + tet b + tet c + tet d + tet e :=
  absurd ho (by decide)
private theorem exists_937 (ho : Odd 937) : ∃ a b c d e : ℕ, 937 = tet a + tet b + tet c + tet d + tet e :=
  ⟨0, 0, 1, 8, 16, by norm_num [tet]⟩
private theorem exists_938 (ho : Odd 938) : ∃ a b c d e : ℕ, 938 = tet a + tet b + tet c + tet d + tet e :=
  absurd ho (by decide)
private theorem exists_939 (ho : Odd 939) : ∃ a b c d e : ℕ, 939 = tet a + tet b + tet c + tet d + tet e :=
  ⟨0, 0, 8, 12, 13, by norm_num [tet]⟩
private theorem exists_940 (ho : Odd 940) : ∃ a b c d e : ℕ, 940 = tet a + tet b + tet c + tet d + tet e :=
  absurd ho (by decide)
private theorem exists_941 (ho : Odd 941) : ∃ a b c d e : ℕ, 941 = tet a + tet b + tet c + tet d + tet e :=
  ⟨0, 1, 2, 8, 16, by norm_num [tet]⟩
private theorem exists_942 (ho : Odd 942) : ∃ a b c d e : ℕ, 942 = tet a + tet b + tet c + tet d + tet e :=
  absurd ho (by decide)
private theorem exists_943 (ho : Odd 943) : ∃ a b c d e : ℕ, 943 = tet a + tet b + tet c + tet d + tet e :=
  ⟨0, 2, 8, 12, 13, by norm_num [tet]⟩
private theorem exists_944 (ho : Odd 944) : ∃ a b c d e : ℕ, 944 = tet a + tet b + tet c + tet d + tet e :=
  absurd ho (by decide)
private theorem exists_945 (ho : Odd 945) : ∃ a b c d e : ℕ, 945 = tet a + tet b + tet c + tet d + tet e :=
  ⟨0, 0, 5, 13, 13, by norm_num [tet]⟩
private theorem exists_946 (ho : Odd 946) : ∃ a b c d e : ℕ, 946 = tet a + tet b + tet c + tet d + tet e :=
  absurd ho (by decide)
private theorem exists_947 (ho : Odd 947) : ∃ a b c d e : ℕ, 947 = tet a + tet b + tet c + tet d + tet e :=
  ⟨0, 1, 3, 8, 16, by norm_num [tet]⟩
private theorem exists_948 (ho : Odd 948) : ∃ a b c d e : ℕ, 948 = tet a + tet b + tet c + tet d + tet e :=
  absurd ho (by decide)
private theorem exists_949 (ho : Odd 949) : ∃ a b c d e : ℕ, 949 = tet a + tet b + tet c + tet d + tet e :=
  ⟨0, 1, 10, 12, 12, by norm_num [tet]⟩
private theorem exists_950 (ho : Odd 950) : ∃ a b c d e : ℕ, 950 = tet a + tet b + tet c + tet d + tet e :=
  absurd ho (by decide)
private theorem exists_951 (ho : Odd 951) : ∃ a b c d e : ℕ, 951 = tet a + tet b + tet c + tet d + tet e :=
  ⟨0, 6, 10, 10, 13, by norm_num [tet]⟩
private theorem exists_952 (ho : Odd 952) : ∃ a b c d e : ℕ, 952 = tet a + tet b + tet c + tet d + tet e :=
  absurd ho (by decide)
private theorem exists_953 (ho : Odd 953) : ∃ a b c d e : ℕ, 953 = tet a + tet b + tet c + tet d + tet e :=
  ⟨1, 2, 10, 12, 12, by norm_num [tet]⟩
private theorem exists_954 (ho : Odd 954) : ∃ a b c d e : ℕ, 954 = tet a + tet b + tet c + tet d + tet e :=
  absurd ho (by decide)
private theorem exists_955 (ho : Odd 955) : ∃ a b c d e : ℕ, 955 = tet a + tet b + tet c + tet d + tet e :=
  ⟨0, 3, 5, 13, 13, by norm_num [tet]⟩
private theorem exists_956 (ho : Odd 956) : ∃ a b c d e : ℕ, 956 = tet a + tet b + tet c + tet d + tet e :=
  absurd ho (by decide)
private theorem exists_957 (ho : Odd 957) : ∃ a b c d e : ℕ, 957 = tet a + tet b + tet c + tet d + tet e :=
  ⟨0, 1, 4, 8, 16, by norm_num [tet]⟩
private theorem exists_958 (ho : Odd 958) : ∃ a b c d e : ℕ, 958 = tet a + tet b + tet c + tet d + tet e :=
  absurd ho (by decide)
private theorem exists_959 (ho : Odd 959) : ∃ a b c d e : ℕ, 959 = tet a + tet b + tet c + tet d + tet e :=
  ⟨0, 0, 5, 12, 14, by norm_num [tet]⟩
private theorem exists_960 (ho : Odd 960) : ∃ a b c d e : ℕ, 960 = tet a + tet b + tet c + tet d + tet e :=
  absurd ho (by decide)
private theorem exists_961 (ho : Odd 961) : ∃ a b c d e : ℕ, 961 = tet a + tet b + tet c + tet d + tet e :=
  ⟨0, 0, 10, 11, 13, by norm_num [tet]⟩
private theorem exists_962 (ho : Odd 962) : ∃ a b c d e : ℕ, 962 = tet a + tet b + tet c + tet d + tet e :=
  absurd ho (by decide)
private theorem exists_963 (ho : Odd 963) : ∃ a b c d e : ℕ, 963 = tet a + tet b + tet c + tet d + tet e :=
  ⟨0, 2, 5, 12, 14, by norm_num [tet]⟩
private theorem exists_964 (ho : Odd 964) : ∃ a b c d e : ℕ, 964 = tet a + tet b + tet c + tet d + tet e :=
  absurd ho (by decide)
private theorem exists_965 (ho : Odd 965) : ∃ a b c d e : ℕ, 965 = tet a + tet b + tet c + tet d + tet e :=
  ⟨0, 0, 8, 9, 15, by norm_num [tet]⟩
private theorem exists_966 (ho : Odd 966) : ∃ a b c d e : ℕ, 966 = tet a + tet b + tet c + tet d + tet e :=
  absurd ho (by decide)
private theorem exists_967 (ho : Odd 967) : ∃ a b c d e : ℕ, 967 = tet a + tet b + tet c + tet d + tet e :=
  ⟨0, 0, 1, 11, 15, by norm_num [tet]⟩
private theorem exists_968 (ho : Odd 968) : ∃ a b c d e : ℕ, 968 = tet a + tet b + tet c + tet d + tet e :=
  absurd ho (by decide)
private theorem exists_969 (ho : Odd 969) : ∃ a b c d e : ℕ, 969 = tet a + tet b + tet c + tet d + tet e :=
  ⟨0, 0, 0, 0, 17, by norm_num [tet]⟩
private theorem exists_970 (ho : Odd 970) : ∃ a b c d e : ℕ, 970 = tet a + tet b + tet c + tet d + tet e :=
  absurd ho (by decide)
private theorem exists_971 (ho : Odd 971) : ∃ a b c d e : ℕ, 971 = tet a + tet b + tet c + tet d + tet e :=
  ⟨0, 0, 1, 1, 17, by norm_num [tet]⟩
private theorem exists_972 (ho : Odd 972) : ∃ a b c d e : ℕ, 972 = tet a + tet b + tet c + tet d + tet e :=
  absurd ho (by decide)
private theorem exists_973 (ho : Odd 973) : ∃ a b c d e : ℕ, 973 = tet a + tet b + tet c + tet d + tet e :=
  ⟨0, 0, 0, 2, 17, by norm_num [tet]⟩
private theorem exists_974 (ho : Odd 974) : ∃ a b c d e : ℕ, 974 = tet a + tet b + tet c + tet d + tet e :=
  absurd ho (by decide)
private theorem exists_975 (ho : Odd 975) : ∃ a b c d e : ℕ, 975 = tet a + tet b + tet c + tet d + tet e :=
  ⟨0, 1, 1, 2, 17, by norm_num [tet]⟩
private theorem exists_976 (ho : Odd 976) : ∃ a b c d e : ℕ, 976 = tet a + tet b + tet c + tet d + tet e :=
  absurd ho (by decide)
private theorem exists_977 (ho : Odd 977) : ∃ a b c d e : ℕ, 977 = tet a + tet b + tet c + tet d + tet e :=
  ⟨0, 0, 2, 2, 17, by norm_num [tet]⟩
private theorem exists_978 (ho : Odd 978) : ∃ a b c d e : ℕ, 978 = tet a + tet b + tet c + tet d + tet e :=
  absurd ho (by decide)
private theorem exists_979 (ho : Odd 979) : ∃ a b c d e : ℕ, 979 = tet a + tet b + tet c + tet d + tet e :=
  ⟨0, 0, 0, 3, 17, by norm_num [tet]⟩
private theorem exists_980 (ho : Odd 980) : ∃ a b c d e : ℕ, 980 = tet a + tet b + tet c + tet d + tet e :=
  absurd ho (by decide)
private theorem exists_981 (ho : Odd 981) : ∃ a b c d e : ℕ, 981 = tet a + tet b + tet c + tet d + tet e :=
  ⟨0, 0, 0, 9, 16, by norm_num [tet]⟩
private theorem exists_982 (ho : Odd 982) : ∃ a b c d e : ℕ, 982 = tet a + tet b + tet c + tet d + tet e :=
  absurd ho (by decide)
private theorem exists_983 (ho : Odd 983) : ∃ a b c d e : ℕ, 983 = tet a + tet b + tet c + tet d + tet e :=
  ⟨0, 0, 2, 3, 17, by norm_num [tet]⟩
private theorem exists_984 (ho : Odd 984) : ∃ a b c d e : ℕ, 984 = tet a + tet b + tet c + tet d + tet e :=
  absurd ho (by decide)
private theorem exists_985 (ho : Odd 985) : ∃ a b c d e : ℕ, 985 = tet a + tet b + tet c + tet d + tet e :=
  ⟨0, 0, 2, 9, 16, by norm_num [tet]⟩
private theorem exists_986 (ho : Odd 986) : ∃ a b c d e : ℕ, 986 = tet a + tet b + tet c + tet d + tet e :=
  absurd ho (by decide)
private theorem exists_987 (ho : Odd 987) : ∃ a b c d e : ℕ, 987 = tet a + tet b + tet c + tet d + tet e :=
  ⟨0, 1, 4, 11, 15, by norm_num [tet]⟩
private theorem exists_988 (ho : Odd 988) : ∃ a b c d e : ℕ, 988 = tet a + tet b + tet c + tet d + tet e :=
  absurd ho (by decide)
private theorem exists_989 (ho : Odd 989) : ∃ a b c d e : ℕ, 989 = tet a + tet b + tet c + tet d + tet e :=
  ⟨0, 0, 0, 4, 17, by norm_num [tet]⟩
private theorem exists_990 (ho : Odd 990) : ∃ a b c d e : ℕ, 990 = tet a + tet b + tet c + tet d + tet e :=
  absurd ho (by decide)
private theorem exists_991 (ho : Odd 991) : ∃ a b c d e : ℕ, 991 = tet a + tet b + tet c + tet d + tet e :=
  ⟨0, 0, 3, 9, 16, by norm_num [tet]⟩
private theorem exists_992 (ho : Odd 992) : ∃ a b c d e : ℕ, 992 = tet a + tet b + tet c + tet d + tet e :=
  absurd ho (by decide)
private theorem exists_993 (ho : Odd 993) : ∃ a b c d e : ℕ, 993 = tet a + tet b + tet c + tet d + tet e :=
  ⟨0, 0, 2, 4, 17, by norm_num [tet]⟩
private theorem exists_994 (ho : Odd 994) : ∃ a b c d e : ℕ, 994 = tet a + tet b + tet c + tet d + tet e :=
  absurd ho (by decide)
private theorem exists_995 (ho : Odd 995) : ∃ a b c d e : ℕ, 995 = tet a + tet b + tet c + tet d + tet e :=
  ⟨0, 1, 7, 13, 13, by norm_num [tet]⟩
private theorem exists_996 (ho : Odd 996) : ∃ a b c d e : ℕ, 996 = tet a + tet b + tet c + tet d + tet e :=
  absurd ho (by decide)
private theorem exists_997 (ho : Odd 997) : ∃ a b c d e : ℕ, 997 = tet a + tet b + tet c + tet d + tet e :=
  ⟨0, 2, 2, 4, 17, by norm_num [tet]⟩
private theorem exists_998 (ho : Odd 998) : ∃ a b c d e : ℕ, 998 = tet a + tet b + tet c + tet d + tet e :=
  absurd ho (by decide)
private theorem exists_999 (ho : Odd 999) : ∃ a b c d e : ℕ, 999 = tet a + tet b + tet c + tet d + tet e :=
  ⟨0, 0, 3, 4, 17, by norm_num [tet]⟩
private theorem exists_1000 (ho : Odd 1000) : ∃ a b c d e : ℕ, 1000 = tet a + tet b + tet c + tet d + tet e :=
  absurd ho (by decide)
private theorem exists_1001 (ho : Odd 1001) : ∃ a b c d e : ℕ, 1001 = tet a + tet b + tet c + tet d + tet e :=
  ⟨0, 0, 4, 9, 16, by norm_num [tet]⟩
private theorem exists_1002 (ho : Odd 1002) : ∃ a b c d e : ℕ, 1002 = tet a + tet b + tet c + tet d + tet e :=
  absurd ho (by decide)
private theorem exists_1003 (ho : Odd 1003) : ∃ a b c d e : ℕ, 1003 = tet a + tet b + tet c + tet d + tet e :=
  ⟨0, 2, 3, 4, 17, by norm_num [tet]⟩
private theorem exists_1004 (ho : Odd 1004) : ∃ a b c d e : ℕ, 1004 = tet a + tet b + tet c + tet d + tet e :=
  absurd ho (by decide)
private theorem exists_1005 (ho : Odd 1005) : ∃ a b c d e : ℕ, 1005 = tet a + tet b + tet c + tet d + tet e :=
  ⟨0, 0, 1, 5, 17, by norm_num [tet]⟩
private theorem exists_1006 (ho : Odd 1006) : ∃ a b c d e : ℕ, 1006 = tet a + tet b + tet c + tet d + tet e :=
  absurd ho (by decide)
private theorem exists_1007 (ho : Odd 1007) : ∃ a b c d e : ℕ, 1007 = tet a + tet b + tet c + tet d + tet e :=
  ⟨1, 1, 1, 5, 17, by norm_num [tet]⟩
private theorem exists_1008 (ho : Odd 1008) : ∃ a b c d e : ℕ, 1008 = tet a + tet b + tet c + tet d + tet e :=
  absurd ho (by decide)
private theorem exists_1009 (ho : Odd 1009) : ∃ a b c d e : ℕ, 1009 = tet a + tet b + tet c + tet d + tet e :=
  ⟨0, 0, 4, 4, 17, by norm_num [tet]⟩
private theorem exists_1010 (ho : Odd 1010) : ∃ a b c d e : ℕ, 1010 = tet a + tet b + tet c + tet d + tet e :=
  absurd ho (by decide)
private theorem exists_1011 (ho : Odd 1011) : ∃ a b c d e : ℕ, 1011 = tet a + tet b + tet c + tet d + tet e :=
  ⟨0, 0, 9, 11, 14, by norm_num [tet]⟩
private theorem exists_1012 (ho : Odd 1012) : ∃ a b c d e : ℕ, 1012 = tet a + tet b + tet c + tet d + tet e :=
  absurd ho (by decide)
private theorem exists_1013 (ho : Odd 1013) : ∃ a b c d e : ℕ, 1013 = tet a + tet b + tet c + tet d + tet e :=
  ⟨0, 2, 4, 4, 17, by norm_num [tet]⟩
private theorem exists_1014 (ho : Odd 1014) : ∃ a b c d e : ℕ, 1014 = tet a + tet b + tet c + tet d + tet e :=
  absurd ho (by decide)
private theorem exists_1015 (ho : Odd 1015) : ∃ a b c d e : ℕ, 1015 = tet a + tet b + tet c + tet d + tet e :=
  ⟨0, 0, 0, 13, 14, by norm_num [tet]⟩
private theorem exists_1016 (ho : Odd 1016) : ∃ a b c d e : ℕ, 1016 = tet a + tet b + tet c + tet d + tet e :=
  absurd ho (by decide)
private theorem exists_1017 (ho : Odd 1017) : ∃ a b c d e : ℕ, 1017 = tet a + tet b + tet c + tet d + tet e :=
  ⟨0, 1, 1, 13, 14, by norm_num [tet]⟩
private theorem exists_1018 (ho : Odd 1018) : ∃ a b c d e : ℕ, 1018 = tet a + tet b + tet c + tet d + tet e :=
  absurd ho (by decide)
private theorem exists_1019 (ho : Odd 1019) : ∃ a b c d e : ℕ, 1019 = tet a + tet b + tet c + tet d + tet e :=
  ⟨0, 0, 2, 13, 14, by norm_num [tet]⟩
private theorem exists_1020 (ho : Odd 1020) : ∃ a b c d e : ℕ, 1020 = tet a + tet b + tet c + tet d + tet e :=
  absurd ho (by decide)
private theorem exists_1021 (ho : Odd 1021) : ∃ a b c d e : ℕ, 1021 = tet a + tet b + tet c + tet d + tet e :=
  ⟨0, 1, 7, 8, 16, by norm_num [tet]⟩
private theorem exists_1022 (ho : Odd 1022) : ∃ a b c d e : ℕ, 1022 = tet a + tet b + tet c + tet d + tet e :=
  absurd ho (by decide)
private theorem exists_1023 (ho : Odd 1023) : ∃ a b c d e : ℕ, 1023 = tet a + tet b + tet c + tet d + tet e :=
  ⟨0, 1, 6, 11, 15, by norm_num [tet]⟩
private theorem exists_1024 (ho : Odd 1024) : ∃ a b c d e : ℕ, 1024 = tet a + tet b + tet c + tet d + tet e :=
  absurd ho (by decide)
private theorem exists_1025 (ho : Odd 1025) : ∃ a b c d e : ℕ, 1025 = tet a + tet b + tet c + tet d + tet e :=
  ⟨0, 0, 0, 6, 17, by norm_num [tet]⟩
private theorem exists_1026 (ho : Odd 1026) : ∃ a b c d e : ℕ, 1026 = tet a + tet b + tet c + tet d + tet e :=
  absurd ho (by decide)
private theorem exists_1027 (ho : Odd 1027) : ∃ a b c d e : ℕ, 1027 = tet a + tet b + tet c + tet d + tet e :=
  ⟨0, 0, 11, 11, 13, by norm_num [tet]⟩
private theorem exists_1028 (ho : Odd 1028) : ∃ a b c d e : ℕ, 1028 = tet a + tet b + tet c + tet d + tet e :=
  absurd ho (by decide)
private theorem exists_1029 (ho : Odd 1029) : ∃ a b c d e : ℕ, 1029 = tet a + tet b + tet c + tet d + tet e :=
  ⟨0, 0, 2, 6, 17, by norm_num [tet]⟩
private theorem exists_1030 (ho : Odd 1030) : ∃ a b c d e : ℕ, 1030 = tet a + tet b + tet c + tet d + tet e :=
  absurd ho (by decide)
private theorem exists_1031 (ho : Odd 1031) : ∃ a b c d e : ℕ, 1031 = tet a + tet b + tet c + tet d + tet e :=
  ⟨0, 1, 8, 13, 13, by norm_num [tet]⟩
private theorem exists_1032 (ho : Odd 1032) : ∃ a b c d e : ℕ, 1032 = tet a + tet b + tet c + tet d + tet e :=
  absurd ho (by decide)
private theorem exists_1033 (ho : Odd 1033) : ∃ a b c d e : ℕ, 1033 = tet a + tet b + tet c + tet d + tet e :=
  ⟨0, 2, 2, 6, 17, by norm_num [tet]⟩
private theorem exists_1034 (ho : Odd 1034) : ∃ a b c d e : ℕ, 1034 = tet a + tet b + tet c + tet d + tet e :=
  absurd ho (by decide)
private theorem exists_1035 (ho : Odd 1035) : ∃ a b c d e : ℕ, 1035 = tet a + tet b + tet c + tet d + tet e :=
  ⟨0, 0, 3, 6, 17, by norm_num [tet]⟩
private theorem exists_1036 (ho : Odd 1036) : ∃ a b c d e : ℕ, 1036 = tet a + tet b + tet c + tet d + tet e :=
  absurd ho (by decide)
private theorem exists_1037 (ho : Odd 1037) : ∃ a b c d e : ℕ, 1037 = tet a + tet b + tet c + tet d + tet e :=
  ⟨0, 0, 1, 10, 16, by norm_num [tet]⟩
private theorem exists_1038 (ho : Odd 1038) : ∃ a b c d e : ℕ, 1038 = tet a + tet b + tet c + tet d + tet e :=
  absurd ho (by decide)
private theorem exists_1039 (ho : Odd 1039) : ∃ a b c d e : ℕ, 1039 = tet a + tet b + tet c + tet d + tet e :=
  ⟨0, 0, 5, 5, 17, by norm_num [tet]⟩
private theorem exists_1040 (ho : Odd 1040) : ∃ a b c d e : ℕ, 1040 = tet a + tet b + tet c + tet d + tet e :=
  absurd ho (by decide)
private theorem exists_1041 (ho : Odd 1041) : ∃ a b c d e : ℕ, 1041 = tet a + tet b + tet c + tet d + tet e :=
  ⟨0, 1, 2, 10, 16, by norm_num [tet]⟩
private theorem exists_1042 (ho : Odd 1042) : ∃ a b c d e : ℕ, 1042 = tet a + tet b + tet c + tet d + tet e :=
  absurd ho (by decide)
private theorem exists_1043 (ho : Odd 1043) : ∃ a b c d e : ℕ, 1043 = tet a + tet b + tet c + tet d + tet e :=
  ⟨0, 2, 5, 5, 17, by norm_num [tet]⟩
private theorem exists_1044 (ho : Odd 1044) : ∃ a b c d e : ℕ, 1044 = tet a + tet b + tet c + tet d + tet e :=
  absurd ho (by decide)
private theorem exists_1045 (ho : Odd 1045) : ∃ a b c d e : ℕ, 1045 = tet a + tet b + tet c + tet d + tet e :=
  ⟨0, 0, 1, 12, 15, by norm_num [tet]⟩
private theorem exists_1046 (ho : Odd 1046) : ∃ a b c d e : ℕ, 1046 = tet a + tet b + tet c + tet d + tet e :=
  absurd ho (by decide)
private theorem exists_1047 (ho : Odd 1047) : ∃ a b c d e : ℕ, 1047 = tet a + tet b + tet c + tet d + tet e :=
  ⟨0, 1, 3, 10, 16, by norm_num [tet]⟩
private theorem exists_1048 (ho : Odd 1048) : ∃ a b c d e : ℕ, 1048 = tet a + tet b + tet c + tet d + tet e :=
  absurd ho (by decide)
private theorem exists_1049 (ho : Odd 1049) : ∃ a b c d e : ℕ, 1049 = tet a + tet b + tet c + tet d + tet e :=
  ⟨0, 1, 2, 12, 15, by norm_num [tet]⟩
private theorem exists_1050 (ho : Odd 1050) : ∃ a b c d e : ℕ, 1050 = tet a + tet b + tet c + tet d + tet e :=
  absurd ho (by decide)

private theorem block_901_925 (n : ℕ) (hlo : 901 ≤ n) (hhi : n ≤ 925) (h0 : Odd n) :
    ∃ a b c d e : ℕ, n = tet a + tet b + tet c + tet d + tet e := by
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
    ∃ a b c d e : ℕ, n = tet a + tet b + tet c + tet d + tet e := by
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
private theorem block_951_975 (n : ℕ) (hlo : 951 ≤ n) (hhi : n ≤ 975) (h0 : Odd n) :
    ∃ a b c d e : ℕ, n = tet a + tet b + tet c + tet d + tet e := by
  interval_cases n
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
private theorem block_976_1000 (n : ℕ) (hlo : 976 ≤ n) (hhi : n ≤ 1000) (h0 : Odd n) :
    ∃ a b c d e : ℕ, n = tet a + tet b + tet c + tet d + tet e := by
  interval_cases n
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
private theorem block_1001_1025 (n : ℕ) (hlo : 1001 ≤ n) (hhi : n ≤ 1025) (h0 : Odd n) :
    ∃ a b c d e : ℕ, n = tet a + tet b + tet c + tet d + tet e := by
  interval_cases n
  · exact exists_1001 h0
  · exact exists_1002 h0
  · exact exists_1003 h0
  · exact exists_1004 h0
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
private theorem block_1026_1050 (n : ℕ) (hlo : 1026 ≤ n) (hhi : n ≤ 1050) (h0 : Odd n) :
    ∃ a b c d e : ℕ, n = tet a + tet b + tet c + tet d + tet e := by
  interval_cases n
  · exact exists_1026 h0
  · exact exists_1027 h0
  · exact exists_1028 h0
  · exact exists_1029 h0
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

private theorem of_range (n : ℕ) (hlo : 901 ≤ n) (hN : n ≤ 1050) (h0 : Odd n) :
    ∃ a b c d e : ℕ, n = tet a + tet b + tet c + tet d + tet e := by
  rcases Nat.lt_or_ge n 926 with h926 | h926
  · exact block_901_925 n hlo (Nat.lt_succ_iff.mp h926) h0
  rcases Nat.lt_or_ge n 951 with h951 | h951
  · exact block_926_950 n h926 (Nat.lt_succ_iff.mp h951) h0
  rcases Nat.lt_or_ge n 976 with h976 | h976
  · exact block_951_975 n h951 (Nat.lt_succ_iff.mp h976) h0
  rcases Nat.lt_or_ge n 1001 with h1001 | h1001
  · exact block_976_1000 n h976 (Nat.lt_succ_iff.mp h1001) h0
  rcases Nat.lt_or_ge n 1026 with h1026 | h1026
  · exact block_1001_1025 n h1001 (Nat.lt_succ_iff.mp h1026) h0
  exact block_1026_1050 n h1026 hN h0

def H1 : Prop := ∀ n : ℕ, 900 < n → n ≤ 1050 → Odd n → ∃ a b c d e : ℕ, n = tet a + tet b + tet c + tet d + tet e

def H2 : Prop := ∀ n : ℕ, 1050 < n → Odd n → ∃ a b c d e : ℕ, n = tet a + tet b + tet c + tet d + tet e

theorem H1_holds : H1 := by
  intro n hlo hhi h0
  have hl : 901 ≤ n := by omega
  exact of_range n hl hhi h0

theorem main : H1 → H2 → OMA.R_oeis_a282172_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 n hlo a0
  by_cases hle : n ≤ 1050
  · exact h1 n hlo hle a0
  · exact h2 n (by omega) a0

end OMA.R_oeis_a282172_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

import OMAReductions.R_oeis_a306513_R1_H2_R2_H1_R1_H2_R1_H2_R1_H2_R1
import Mathlib

/-! Threshold split for H2 of oeis-a306513.R1.H2.R2.H1.R1.H2.R1.H2.R1.H2.R1 at n = 1100 (cases in [951, 1100]). -/

namespace OMA.R_oeis_a306513_R1_H2_R2_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1

private theorem exists_951 (ho : Odd 951) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 951 + 2 :=
  ⟨3, 1901, by norm_num, by norm_num, by norm_num⟩
private theorem exists_952 (ho : Odd 952) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 952 + 2 :=
  absurd ho (by decide)
private theorem exists_953 (ho : Odd 953) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 953 + 2 :=
  ⟨7, 1901, by norm_num, by norm_num, by norm_num⟩
private theorem exists_954 (ho : Odd 954) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 954 + 2 :=
  absurd ho (by decide)
private theorem exists_955 (ho : Odd 955) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 955 + 2 :=
  ⟨5, 1907, by norm_num, by norm_num, by norm_num⟩
private theorem exists_956 (ho : Odd 956) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 956 + 2 :=
  absurd ho (by decide)
private theorem exists_957 (ho : Odd 957) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 957 + 2 :=
  ⟨3, 1913, by norm_num, by norm_num, by norm_num⟩
private theorem exists_958 (ho : Odd 958) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 958 + 2 :=
  absurd ho (by decide)
private theorem exists_959 (ho : Odd 959) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 959 + 2 :=
  ⟨7, 1913, by norm_num, by norm_num, by norm_num⟩
private theorem exists_960 (ho : Odd 960) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 960 + 2 :=
  absurd ho (by decide)
private theorem exists_961 (ho : Odd 961) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 961 + 2 :=
  ⟨11, 1913, by norm_num, by norm_num, by norm_num⟩
private theorem exists_962 (ho : Odd 962) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 962 + 2 :=
  absurd ho (by decide)
private theorem exists_963 (ho : Odd 963) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 963 + 2 :=
  ⟨61, 1867, by norm_num, by norm_num, by norm_num⟩
private theorem exists_964 (ho : Odd 964) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 964 + 2 :=
  absurd ho (by decide)
private theorem exists_965 (ho : Odd 965) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 965 + 2 :=
  ⟨19, 1913, by norm_num, by norm_num, by norm_num⟩
private theorem exists_966 (ho : Odd 966) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 966 + 2 :=
  absurd ho (by decide)
private theorem exists_967 (ho : Odd 967) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 967 + 2 :=
  ⟨3, 1933, by norm_num, by norm_num, by norm_num⟩
private theorem exists_968 (ho : Odd 968) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 968 + 2 :=
  absurd ho (by decide)
private theorem exists_969 (ho : Odd 969) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 969 + 2 :=
  ⟨7, 1933, by norm_num, by norm_num, by norm_num⟩
private theorem exists_970 (ho : Odd 970) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 970 + 2 :=
  absurd ho (by decide)
private theorem exists_971 (ho : Odd 971) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 971 + 2 :=
  ⟨11, 1933, by norm_num, by norm_num, by norm_num⟩
private theorem exists_972 (ho : Odd 972) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 972 + 2 :=
  absurd ho (by decide)
private theorem exists_973 (ho : Odd 973) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 973 + 2 :=
  ⟨17, 1931, by norm_num, by norm_num, by norm_num⟩
private theorem exists_974 (ho : Odd 974) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 974 + 2 :=
  absurd ho (by decide)
private theorem exists_975 (ho : Odd 975) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 975 + 2 :=
  ⟨3, 1949, by norm_num, by norm_num, by norm_num⟩
private theorem exists_976 (ho : Odd 976) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 976 + 2 :=
  absurd ho (by decide)
private theorem exists_977 (ho : Odd 977) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 977 + 2 :=
  ⟨5, 1951, by norm_num, by norm_num, by norm_num⟩
private theorem exists_978 (ho : Odd 978) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 978 + 2 :=
  absurd ho (by decide)
private theorem exists_979 (ho : Odd 979) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 979 + 2 :=
  ⟨11, 1949, by norm_num, by norm_num, by norm_num⟩
private theorem exists_980 (ho : Odd 980) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 980 + 2 :=
  absurd ho (by decide)
private theorem exists_981 (ho : Odd 981) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 981 + 2 :=
  ⟨13, 1951, by norm_num, by norm_num, by norm_num⟩
private theorem exists_982 (ho : Odd 982) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 982 + 2 :=
  absurd ho (by decide)
private theorem exists_983 (ho : Odd 983) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 983 + 2 :=
  ⟨17, 1951, by norm_num, by norm_num, by norm_num⟩
private theorem exists_984 (ho : Odd 984) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 984 + 2 :=
  absurd ho (by decide)
private theorem exists_985 (ho : Odd 985) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 985 + 2 :=
  ⟨23, 1949, by norm_num, by norm_num, by norm_num⟩
private theorem exists_986 (ho : Odd 986) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 986 + 2 :=
  absurd ho (by decide)
private theorem exists_987 (ho : Odd 987) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 987 + 2 :=
  ⟨3, 1973, by norm_num, by norm_num, by norm_num⟩
private theorem exists_988 (ho : Odd 988) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 988 + 2 :=
  absurd ho (by decide)
private theorem exists_989 (ho : Odd 989) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 989 + 2 :=
  ⟨7, 1973, by norm_num, by norm_num, by norm_num⟩
private theorem exists_990 (ho : Odd 990) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 990 + 2 :=
  absurd ho (by decide)
private theorem exists_991 (ho : Odd 991) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 991 + 2 :=
  ⟨5, 1979, by norm_num, by norm_num, by norm_num⟩
private theorem exists_992 (ho : Odd 992) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 992 + 2 :=
  absurd ho (by decide)
private theorem exists_993 (ho : Odd 993) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 993 + 2 :=
  ⟨37, 1951, by norm_num, by norm_num, by norm_num⟩
private theorem exists_994 (ho : Odd 994) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 994 + 2 :=
  absurd ho (by decide)
private theorem exists_995 (ho : Odd 995) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 995 + 2 :=
  ⟨5, 1987, by norm_num, by norm_num, by norm_num⟩
private theorem exists_996 (ho : Odd 996) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 996 + 2 :=
  absurd ho (by decide)
private theorem exists_997 (ho : Odd 997) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 997 + 2 :=
  ⟨3, 1993, by norm_num, by norm_num, by norm_num⟩
private theorem exists_998 (ho : Odd 998) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 998 + 2 :=
  absurd ho (by decide)
private theorem exists_999 (ho : Odd 999) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 999 + 2 :=
  ⟨3, 1997, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1000 (ho : Odd 1000) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 1000 + 2 :=
  absurd ho (by decide)
private theorem exists_1001 (ho : Odd 1001) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 1001 + 2 :=
  ⟨5, 1999, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1002 (ho : Odd 1002) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 1002 + 2 :=
  absurd ho (by decide)
private theorem exists_1003 (ho : Odd 1003) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 1003 + 2 :=
  ⟨5, 2003, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1004 (ho : Odd 1004) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 1004 + 2 :=
  absurd ho (by decide)
private theorem exists_1005 (ho : Odd 1005) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 1005 + 2 :=
  ⟨13, 1999, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1006 (ho : Odd 1006) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 1006 + 2 :=
  absurd ho (by decide)
private theorem exists_1007 (ho : Odd 1007) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 1007 + 2 :=
  ⟨5, 2011, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1008 (ho : Odd 1008) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 1008 + 2 :=
  absurd ho (by decide)
private theorem exists_1009 (ho : Odd 1009) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 1009 + 2 :=
  ⟨3, 2017, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1010 (ho : Odd 1010) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 1010 + 2 :=
  absurd ho (by decide)
private theorem exists_1011 (ho : Odd 1011) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 1011 + 2 :=
  ⟨7, 2017, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1012 (ho : Odd 1012) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 1012 + 2 :=
  absurd ho (by decide)
private theorem exists_1013 (ho : Odd 1013) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 1013 + 2 :=
  ⟨11, 2017, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1014 (ho : Odd 1014) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 1014 + 2 :=
  absurd ho (by decide)
private theorem exists_1015 (ho : Odd 1015) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 1015 + 2 :=
  ⟨3, 2029, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1016 (ho : Odd 1016) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 1016 + 2 :=
  absurd ho (by decide)
private theorem exists_1017 (ho : Odd 1017) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 1017 + 2 :=
  ⟨7, 2029, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1018 (ho : Odd 1018) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 1018 + 2 :=
  absurd ho (by decide)
private theorem exists_1019 (ho : Odd 1019) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 1019 + 2 :=
  ⟨11, 2029, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1020 (ho : Odd 1020) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 1020 + 2 :=
  absurd ho (by decide)
private theorem exists_1021 (ho : Odd 1021) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 1021 + 2 :=
  ⟨5, 2039, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1022 (ho : Odd 1022) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 1022 + 2 :=
  absurd ho (by decide)
private theorem exists_1023 (ho : Odd 1023) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 1023 + 2 :=
  ⟨19, 2029, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1024 (ho : Odd 1024) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 1024 + 2 :=
  absurd ho (by decide)
private theorem exists_1025 (ho : Odd 1025) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 1025 + 2 :=
  ⟨13, 2039, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1026 (ho : Odd 1026) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 1026 + 2 :=
  absurd ho (by decide)
private theorem exists_1027 (ho : Odd 1027) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 1027 + 2 :=
  ⟨3, 2053, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1028 (ho : Odd 1028) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 1028 + 2 :=
  absurd ho (by decide)
private theorem exists_1029 (ho : Odd 1029) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 1029 + 2 :=
  ⟨7, 2053, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1030 (ho : Odd 1030) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 1030 + 2 :=
  absurd ho (by decide)
private theorem exists_1031 (ho : Odd 1031) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 1031 + 2 :=
  ⟨11, 2053, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1032 (ho : Odd 1032) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 1032 + 2 :=
  absurd ho (by decide)
private theorem exists_1033 (ho : Odd 1033) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 1033 + 2 :=
  ⟨5, 2063, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1034 (ho : Odd 1034) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 1034 + 2 :=
  absurd ho (by decide)
private theorem exists_1035 (ho : Odd 1035) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 1035 + 2 :=
  ⟨3, 2069, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1036 (ho : Odd 1036) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 1036 + 2 :=
  absurd ho (by decide)
private theorem exists_1037 (ho : Odd 1037) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 1037 + 2 :=
  ⟨7, 2069, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1038 (ho : Odd 1038) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 1038 + 2 :=
  absurd ho (by decide)
private theorem exists_1039 (ho : Odd 1039) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 1039 + 2 :=
  ⟨11, 2069, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1040 (ho : Odd 1040) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 1040 + 2 :=
  absurd ho (by decide)
private theorem exists_1041 (ho : Odd 1041) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 1041 + 2 :=
  ⟨3, 2081, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1042 (ho : Odd 1042) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 1042 + 2 :=
  absurd ho (by decide)
private theorem exists_1043 (ho : Odd 1043) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 1043 + 2 :=
  ⟨5, 2083, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1044 (ho : Odd 1044) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 1044 + 2 :=
  absurd ho (by decide)
private theorem exists_1045 (ho : Odd 1045) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 1045 + 2 :=
  ⟨3, 2089, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1046 (ho : Odd 1046) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 1046 + 2 :=
  absurd ho (by decide)
private theorem exists_1047 (ho : Odd 1047) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 1047 + 2 :=
  ⟨7, 2089, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1048 (ho : Odd 1048) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 1048 + 2 :=
  absurd ho (by decide)
private theorem exists_1049 (ho : Odd 1049) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 1049 + 2 :=
  ⟨11, 2089, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1050 (ho : Odd 1050) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 1050 + 2 :=
  absurd ho (by decide)
private theorem exists_1051 (ho : Odd 1051) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 1051 + 2 :=
  ⟨5, 2099, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1052 (ho : Odd 1052) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 1052 + 2 :=
  absurd ho (by decide)
private theorem exists_1053 (ho : Odd 1053) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 1053 + 2 :=
  ⟨19, 2089, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1054 (ho : Odd 1054) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 1054 + 2 :=
  absurd ho (by decide)
private theorem exists_1055 (ho : Odd 1055) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 1055 + 2 :=
  ⟨13, 2099, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1056 (ho : Odd 1056) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 1056 + 2 :=
  absurd ho (by decide)
private theorem exists_1057 (ho : Odd 1057) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 1057 + 2 :=
  ⟨3, 2113, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1058 (ho : Odd 1058) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 1058 + 2 :=
  absurd ho (by decide)
private theorem exists_1059 (ho : Odd 1059) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 1059 + 2 :=
  ⟨7, 2113, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1060 (ho : Odd 1060) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 1060 + 2 :=
  absurd ho (by decide)
private theorem exists_1061 (ho : Odd 1061) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 1061 + 2 :=
  ⟨11, 2113, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1062 (ho : Odd 1062) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 1062 + 2 :=
  absurd ho (by decide)
private theorem exists_1063 (ho : Odd 1063) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 1063 + 2 :=
  ⟨17, 2111, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1064 (ho : Odd 1064) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 1064 + 2 :=
  absurd ho (by decide)
private theorem exists_1065 (ho : Odd 1065) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 1065 + 2 :=
  ⟨3, 2129, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1066 (ho : Odd 1066) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 1066 + 2 :=
  absurd ho (by decide)
private theorem exists_1067 (ho : Odd 1067) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 1067 + 2 :=
  ⟨5, 2131, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1068 (ho : Odd 1068) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 1068 + 2 :=
  absurd ho (by decide)
private theorem exists_1069 (ho : Odd 1069) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 1069 + 2 :=
  ⟨3, 2137, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1070 (ho : Odd 1070) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 1070 + 2 :=
  absurd ho (by decide)
private theorem exists_1071 (ho : Odd 1071) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 1071 + 2 :=
  ⟨3, 2141, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1072 (ho : Odd 1072) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 1072 + 2 :=
  absurd ho (by decide)
private theorem exists_1073 (ho : Odd 1073) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 1073 + 2 :=
  ⟨5, 2143, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1074 (ho : Odd 1074) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 1074 + 2 :=
  absurd ho (by decide)
private theorem exists_1075 (ho : Odd 1075) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 1075 + 2 :=
  ⟨11, 2141, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1076 (ho : Odd 1076) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 1076 + 2 :=
  absurd ho (by decide)
private theorem exists_1077 (ho : Odd 1077) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 1077 + 2 :=
  ⟨3, 2153, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1078 (ho : Odd 1078) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 1078 + 2 :=
  absurd ho (by decide)
private theorem exists_1079 (ho : Odd 1079) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 1079 + 2 :=
  ⟨7, 2153, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1080 (ho : Odd 1080) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 1080 + 2 :=
  absurd ho (by decide)
private theorem exists_1081 (ho : Odd 1081) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 1081 + 2 :=
  ⟨3, 2161, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1082 (ho : Odd 1082) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 1082 + 2 :=
  absurd ho (by decide)
private theorem exists_1083 (ho : Odd 1083) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 1083 + 2 :=
  ⟨7, 2161, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1084 (ho : Odd 1084) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 1084 + 2 :=
  absurd ho (by decide)
private theorem exists_1085 (ho : Odd 1085) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 1085 + 2 :=
  ⟨11, 2161, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1086 (ho : Odd 1086) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 1086 + 2 :=
  absurd ho (by decide)
private theorem exists_1087 (ho : Odd 1087) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 1087 + 2 :=
  ⟨23, 2153, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1088 (ho : Odd 1088) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 1088 + 2 :=
  absurd ho (by decide)
private theorem exists_1089 (ho : Odd 1089) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 1089 + 2 :=
  ⟨19, 2161, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1090 (ho : Odd 1090) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 1090 + 2 :=
  absurd ho (by decide)
private theorem exists_1091 (ho : Odd 1091) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 1091 + 2 :=
  ⟨5, 2179, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1092 (ho : Odd 1092) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 1092 + 2 :=
  absurd ho (by decide)
private theorem exists_1093 (ho : Odd 1093) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 1093 + 2 :=
  ⟨47, 2141, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1094 (ho : Odd 1094) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 1094 + 2 :=
  absurd ho (by decide)
private theorem exists_1095 (ho : Odd 1095) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 1095 + 2 :=
  ⟨13, 2179, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1096 (ho : Odd 1096) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 1096 + 2 :=
  absurd ho (by decide)
private theorem exists_1097 (ho : Odd 1097) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 1097 + 2 :=
  ⟨17, 2179, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1098 (ho : Odd 1098) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 1098 + 2 :=
  absurd ho (by decide)
private theorem exists_1099 (ho : Odd 1099) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 1099 + 2 :=
  ⟨47, 2153, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1100 (ho : Odd 1100) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 1100 + 2 :=
  absurd ho (by decide)

private theorem block_951_975 (n : ℕ) (hlo : 951 ≤ n) (hhi : n ≤ 975) (h0 : Odd n) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * n + 2 := by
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
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * n + 2 := by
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
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * n + 2 := by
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
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * n + 2 := by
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
private theorem block_1051_1075 (n : ℕ) (hlo : 1051 ≤ n) (hhi : n ≤ 1075) (h0 : Odd n) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * n + 2 := by
  interval_cases n
  · exact exists_1051 h0
  · exact exists_1052 h0
  · exact exists_1053 h0
  · exact exists_1054 h0
  · exact exists_1055 h0
  · exact exists_1056 h0
  · exact exists_1057 h0
  · exact exists_1058 h0
  · exact exists_1059 h0
  · exact exists_1060 h0
  · exact exists_1061 h0
  · exact exists_1062 h0
  · exact exists_1063 h0
  · exact exists_1064 h0
  · exact exists_1065 h0
  · exact exists_1066 h0
  · exact exists_1067 h0
  · exact exists_1068 h0
  · exact exists_1069 h0
  · exact exists_1070 h0
  · exact exists_1071 h0
  · exact exists_1072 h0
  · exact exists_1073 h0
  · exact exists_1074 h0
  · exact exists_1075 h0
private theorem block_1076_1100 (n : ℕ) (hlo : 1076 ≤ n) (hhi : n ≤ 1100) (h0 : Odd n) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * n + 2 := by
  interval_cases n
  · exact exists_1076 h0
  · exact exists_1077 h0
  · exact exists_1078 h0
  · exact exists_1079 h0
  · exact exists_1080 h0
  · exact exists_1081 h0
  · exact exists_1082 h0
  · exact exists_1083 h0
  · exact exists_1084 h0
  · exact exists_1085 h0
  · exact exists_1086 h0
  · exact exists_1087 h0
  · exact exists_1088 h0
  · exact exists_1089 h0
  · exact exists_1090 h0
  · exact exists_1091 h0
  · exact exists_1092 h0
  · exact exists_1093 h0
  · exact exists_1094 h0
  · exact exists_1095 h0
  · exact exists_1096 h0
  · exact exists_1097 h0
  · exact exists_1098 h0
  · exact exists_1099 h0
  · exact exists_1100 h0

private theorem of_range (n : ℕ) (hlo : 951 ≤ n) (hN : n ≤ 1100) (h0 : Odd n) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * n + 2 := by
  rcases Nat.lt_or_ge n 976 with h976 | h976
  · exact block_951_975 n hlo (Nat.lt_succ_iff.mp h976) h0
  rcases Nat.lt_or_ge n 1001 with h1001 | h1001
  · exact block_976_1000 n h976 (Nat.lt_succ_iff.mp h1001) h0
  rcases Nat.lt_or_ge n 1026 with h1026 | h1026
  · exact block_1001_1025 n h1001 (Nat.lt_succ_iff.mp h1026) h0
  rcases Nat.lt_or_ge n 1051 with h1051 | h1051
  · exact block_1026_1050 n h1026 (Nat.lt_succ_iff.mp h1051) h0
  rcases Nat.lt_or_ge n 1076 with h1076 | h1076
  · exact block_1051_1075 n h1051 (Nat.lt_succ_iff.mp h1076) h0
  exact block_1076_1100 n h1076 hN h0

def H1 : Prop := ∀ n : ℕ, 950 < n → n ≤ 1100 → Odd n → ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * n + 2

def H2 : Prop := ∀ n : ℕ, 1100 < n → Odd n → ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * n + 2

theorem H1_holds : H1 := by
  intro n hlo hhi h0
  have hl : 951 ≤ n := by omega
  exact of_range n hl hhi h0

theorem main : H1 → H2 → OMA.R_oeis_a306513_R1_H2_R2_H1_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 n hlo a0
  by_cases hle : n ≤ 1100
  · exact h1 n hlo hle a0
  · exact h2 n (by omega) a0

end OMA.R_oeis_a306513_R1_H2_R2_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1

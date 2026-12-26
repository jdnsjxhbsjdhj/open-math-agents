import OMAReductions.R_oeis_a132399_R2_H1_R1_H2_R1_H2_R1_H2_R1
import Mathlib

/-! Threshold split for H2 of oeis-a132399.R2.H1.R1.H2.R1.H2.R1.H2.R1 at n = 1116 (cases in [967, 1116]). -/

open OMA.S_oeis_a132399

namespace OMA.R_oeis_a132399_R2_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1

private theorem exists_967 (he : Even 967) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 967 :=
  by rcases he with ⟨j, hj⟩; omega
private theorem exists_968 (he : Even 968) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 968 :=
  ⟨967, 1, Or.inr (by norm_num), by norm_num [T]⟩
private theorem exists_969 (he : Even 969) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 969 :=
  by rcases he with ⟨j, hj⟩; omega
private theorem exists_970 (he : Even 970) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 970 :=
  ⟨967, 2, Or.inr (by norm_num), by norm_num [T]⟩
private theorem exists_971 (he : Even 971) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 971 :=
  by rcases he with ⟨j, hj⟩; omega
private theorem exists_972 (he : Even 972) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 972 :=
  ⟨971, 1, Or.inr (by norm_num), by norm_num [T]⟩
private theorem exists_973 (he : Even 973) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 973 :=
  by rcases he with ⟨j, hj⟩; omega
private theorem exists_974 (he : Even 974) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 974 :=
  ⟨971, 2, Or.inr (by norm_num), by norm_num [T]⟩
private theorem exists_975 (he : Even 975) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 975 :=
  by rcases he with ⟨j, hj⟩; omega
private theorem exists_976 (he : Even 976) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 976 :=
  ⟨823, 17, Or.inr (by norm_num), by norm_num [T]⟩
private theorem exists_977 (he : Even 977) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 977 :=
  by rcases he with ⟨j, hj⟩; omega
private theorem exists_978 (he : Even 978) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 978 :=
  ⟨977, 1, Or.inr (by norm_num), by norm_num [T]⟩
private theorem exists_979 (he : Even 979) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 979 :=
  by rcases he with ⟨j, hj⟩; omega
private theorem exists_980 (he : Even 980) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 980 :=
  ⟨977, 2, Or.inr (by norm_num), by norm_num [T]⟩
private theorem exists_981 (he : Even 981) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 981 :=
  by rcases he with ⟨j, hj⟩; omega
private theorem exists_982 (he : Even 982) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 982 :=
  ⟨967, 5, Or.inr (by norm_num), by norm_num [T]⟩
private theorem exists_983 (he : Even 983) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 983 :=
  by rcases he with ⟨j, hj⟩; omega
private theorem exists_984 (he : Even 984) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 984 :=
  ⟨983, 1, Or.inr (by norm_num), by norm_num [T]⟩
private theorem exists_985 (he : Even 985) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 985 :=
  by rcases he with ⟨j, hj⟩; omega
private theorem exists_986 (he : Even 986) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 986 :=
  ⟨983, 2, Or.inr (by norm_num), by norm_num [T]⟩
private theorem exists_987 (he : Even 987) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 987 :=
  by rcases he with ⟨j, hj⟩; omega
private theorem exists_988 (he : Even 988) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 988 :=
  ⟨967, 6, Or.inr (by norm_num), by norm_num [T]⟩
private theorem exists_989 (he : Even 989) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 989 :=
  by rcases he with ⟨j, hj⟩; omega
private theorem exists_990 (he : Even 990) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 990 :=
  ⟨0, 44, Or.inl rfl, by norm_num [T]⟩
private theorem exists_991 (he : Even 991) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 991 :=
  by rcases he with ⟨j, hj⟩; omega
private theorem exists_992 (he : Even 992) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 992 :=
  ⟨991, 1, Or.inr (by norm_num), by norm_num [T]⟩
private theorem exists_993 (he : Even 993) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 993 :=
  by rcases he with ⟨j, hj⟩; omega
private theorem exists_994 (he : Even 994) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 994 :=
  ⟨991, 2, Or.inr (by norm_num), by norm_num [T]⟩
private theorem exists_995 (he : Even 995) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 995 :=
  by rcases he with ⟨j, hj⟩; omega
private theorem exists_996 (he : Even 996) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 996 :=
  ⟨941, 10, Or.inr (by norm_num), by norm_num [T]⟩
private theorem exists_997 (he : Even 997) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 997 :=
  by rcases he with ⟨j, hj⟩; omega
private theorem exists_998 (he : Even 998) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 998 :=
  ⟨997, 1, Or.inr (by norm_num), by norm_num [T]⟩
private theorem exists_999 (he : Even 999) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 999 :=
  by rcases he with ⟨j, hj⟩; omega
private theorem exists_1000 (he : Even 1000) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 1000 :=
  ⟨997, 2, Or.inr (by norm_num), by norm_num [T]⟩
private theorem exists_1001 (he : Even 1001) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 1001 :=
  by rcases he with ⟨j, hj⟩; omega
private theorem exists_1002 (he : Even 1002) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 1002 :=
  ⟨947, 10, Or.inr (by norm_num), by norm_num [T]⟩
private theorem exists_1003 (he : Even 1003) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 1003 :=
  by rcases he with ⟨j, hj⟩; omega
private theorem exists_1004 (he : Even 1004) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 1004 :=
  ⟨983, 6, Or.inr (by norm_num), by norm_num [T]⟩
private theorem exists_1005 (he : Even 1005) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 1005 :=
  by rcases he with ⟨j, hj⟩; omega
private theorem exists_1006 (he : Even 1006) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 1006 :=
  ⟨991, 5, Or.inr (by norm_num), by norm_num [T]⟩
private theorem exists_1007 (he : Even 1007) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 1007 :=
  by rcases he with ⟨j, hj⟩; omega
private theorem exists_1008 (he : Even 1008) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 1008 :=
  ⟨953, 10, Or.inr (by norm_num), by norm_num [T]⟩
private theorem exists_1009 (he : Even 1009) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 1009 :=
  by rcases he with ⟨j, hj⟩; omega
private theorem exists_1010 (he : Even 1010) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 1010 :=
  ⟨1009, 1, Or.inr (by norm_num), by norm_num [T]⟩
private theorem exists_1011 (he : Even 1011) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 1011 :=
  by rcases he with ⟨j, hj⟩; omega
private theorem exists_1012 (he : Even 1012) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 1012 :=
  ⟨1009, 2, Or.inr (by norm_num), by norm_num [T]⟩
private theorem exists_1013 (he : Even 1013) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 1013 :=
  by rcases he with ⟨j, hj⟩; omega
private theorem exists_1014 (he : Even 1014) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 1014 :=
  ⟨1013, 1, Or.inr (by norm_num), by norm_num [T]⟩
private theorem exists_1015 (he : Even 1015) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 1015 :=
  by rcases he with ⟨j, hj⟩; omega
private theorem exists_1016 (he : Even 1016) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 1016 :=
  ⟨1013, 2, Or.inr (by norm_num), by norm_num [T]⟩
private theorem exists_1017 (he : Even 1017) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 1017 :=
  by rcases he with ⟨j, hj⟩; omega
private theorem exists_1018 (he : Even 1018) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 1018 :=
  ⟨997, 6, Or.inr (by norm_num), by norm_num [T]⟩
private theorem exists_1019 (he : Even 1019) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 1019 :=
  by rcases he with ⟨j, hj⟩; omega
private theorem exists_1020 (he : Even 1020) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 1020 :=
  ⟨1019, 1, Or.inr (by norm_num), by norm_num [T]⟩
private theorem exists_1021 (he : Even 1021) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 1021 :=
  by rcases he with ⟨j, hj⟩; omega
private theorem exists_1022 (he : Even 1022) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 1022 :=
  ⟨1021, 1, Or.inr (by norm_num), by norm_num [T]⟩
private theorem exists_1023 (he : Even 1023) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 1023 :=
  by rcases he with ⟨j, hj⟩; omega
private theorem exists_1024 (he : Even 1024) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 1024 :=
  ⟨1021, 2, Or.inr (by norm_num), by norm_num [T]⟩
private theorem exists_1025 (he : Even 1025) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 1025 :=
  by rcases he with ⟨j, hj⟩; omega
private theorem exists_1026 (he : Even 1026) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 1026 :=
  ⟨971, 10, Or.inr (by norm_num), by norm_num [T]⟩
private theorem exists_1027 (he : Even 1027) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 1027 :=
  by rcases he with ⟨j, hj⟩; omega
private theorem exists_1028 (he : Even 1028) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 1028 :=
  ⟨1013, 5, Or.inr (by norm_num), by norm_num [T]⟩
private theorem exists_1029 (he : Even 1029) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 1029 :=
  by rcases he with ⟨j, hj⟩; omega
private theorem exists_1030 (he : Even 1030) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 1030 :=
  ⟨1009, 6, Or.inr (by norm_num), by norm_num [T]⟩
private theorem exists_1031 (he : Even 1031) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 1031 :=
  by rcases he with ⟨j, hj⟩; omega
private theorem exists_1032 (he : Even 1032) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 1032 :=
  ⟨1031, 1, Or.inr (by norm_num), by norm_num [T]⟩
private theorem exists_1033 (he : Even 1033) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 1033 :=
  by rcases he with ⟨j, hj⟩; omega
private theorem exists_1034 (he : Even 1034) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 1034 :=
  ⟨1033, 1, Or.inr (by norm_num), by norm_num [T]⟩
private theorem exists_1035 (he : Even 1035) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 1035 :=
  by rcases he with ⟨j, hj⟩; omega
private theorem exists_1036 (he : Even 1036) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 1036 :=
  ⟨1033, 2, Or.inr (by norm_num), by norm_num [T]⟩
private theorem exists_1037 (he : Even 1037) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 1037 :=
  by rcases he with ⟨j, hj⟩; omega
private theorem exists_1038 (he : Even 1038) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 1038 :=
  ⟨983, 10, Or.inr (by norm_num), by norm_num [T]⟩
private theorem exists_1039 (he : Even 1039) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 1039 :=
  by rcases he with ⟨j, hj⟩; omega
private theorem exists_1040 (he : Even 1040) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 1040 :=
  ⟨1039, 1, Or.inr (by norm_num), by norm_num [T]⟩
private theorem exists_1041 (he : Even 1041) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 1041 :=
  by rcases he with ⟨j, hj⟩; omega
private theorem exists_1042 (he : Even 1042) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 1042 :=
  ⟨1039, 2, Or.inr (by norm_num), by norm_num [T]⟩
private theorem exists_1043 (he : Even 1043) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 1043 :=
  by rcases he with ⟨j, hj⟩; omega
private theorem exists_1044 (he : Even 1044) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 1044 :=
  ⟨953, 13, Or.inr (by norm_num), by norm_num [T]⟩
private theorem exists_1045 (he : Even 1045) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 1045 :=
  by rcases he with ⟨j, hj⟩; omega
private theorem exists_1046 (he : Even 1046) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 1046 :=
  ⟨1031, 5, Or.inr (by norm_num), by norm_num [T]⟩
private theorem exists_1047 (he : Even 1047) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 1047 :=
  by rcases he with ⟨j, hj⟩; omega
private theorem exists_1048 (he : Even 1048) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 1048 :=
  ⟨1033, 5, Or.inr (by norm_num), by norm_num [T]⟩
private theorem exists_1049 (he : Even 1049) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 1049 :=
  by rcases he with ⟨j, hj⟩; omega
private theorem exists_1050 (he : Even 1050) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 1050 :=
  ⟨1049, 1, Or.inr (by norm_num), by norm_num [T]⟩
private theorem exists_1051 (he : Even 1051) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 1051 :=
  by rcases he with ⟨j, hj⟩; omega
private theorem exists_1052 (he : Even 1052) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 1052 :=
  ⟨1051, 1, Or.inr (by norm_num), by norm_num [T]⟩
private theorem exists_1053 (he : Even 1053) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 1053 :=
  by rcases he with ⟨j, hj⟩; omega
private theorem exists_1054 (he : Even 1054) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 1054 :=
  ⟨1051, 2, Or.inr (by norm_num), by norm_num [T]⟩
private theorem exists_1055 (he : Even 1055) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 1055 :=
  by rcases he with ⟨j, hj⟩; omega
private theorem exists_1056 (he : Even 1056) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 1056 :=
  ⟨461, 34, Or.inr (by norm_num), by norm_num [T]⟩
private theorem exists_1057 (he : Even 1057) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 1057 :=
  by rcases he with ⟨j, hj⟩; omega
private theorem exists_1058 (he : Even 1058) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 1058 :=
  ⟨1013, 9, Or.inr (by norm_num), by norm_num [T]⟩
private theorem exists_1059 (he : Even 1059) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 1059 :=
  by rcases he with ⟨j, hj⟩; omega
private theorem exists_1060 (he : Even 1060) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 1060 :=
  ⟨1039, 6, Or.inr (by norm_num), by norm_num [T]⟩
private theorem exists_1061 (he : Even 1061) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 1061 :=
  by rcases he with ⟨j, hj⟩; omega
private theorem exists_1062 (he : Even 1062) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 1062 :=
  ⟨1061, 1, Or.inr (by norm_num), by norm_num [T]⟩
private theorem exists_1063 (he : Even 1063) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 1063 :=
  by rcases he with ⟨j, hj⟩; omega
private theorem exists_1064 (he : Even 1064) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 1064 :=
  ⟨1063, 1, Or.inr (by norm_num), by norm_num [T]⟩
private theorem exists_1065 (he : Even 1065) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 1065 :=
  by rcases he with ⟨j, hj⟩; omega
private theorem exists_1066 (he : Even 1066) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 1066 :=
  ⟨1063, 2, Or.inr (by norm_num), by norm_num [T]⟩
private theorem exists_1067 (he : Even 1067) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 1067 :=
  by rcases he with ⟨j, hj⟩; omega
private theorem exists_1068 (he : Even 1068) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 1068 :=
  ⟨1013, 10, Or.inr (by norm_num), by norm_num [T]⟩
private theorem exists_1069 (he : Even 1069) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 1069 :=
  by rcases he with ⟨j, hj⟩; omega
private theorem exists_1070 (he : Even 1070) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 1070 :=
  ⟨1069, 1, Or.inr (by norm_num), by norm_num [T]⟩
private theorem exists_1071 (he : Even 1071) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 1071 :=
  by rcases he with ⟨j, hj⟩; omega
private theorem exists_1072 (he : Even 1072) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 1072 :=
  ⟨1069, 2, Or.inr (by norm_num), by norm_num [T]⟩
private theorem exists_1073 (he : Even 1073) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 1073 :=
  by rcases he with ⟨j, hj⟩; omega
private theorem exists_1074 (he : Even 1074) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 1074 :=
  ⟨1019, 10, Or.inr (by norm_num), by norm_num [T]⟩
private theorem exists_1075 (he : Even 1075) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 1075 :=
  by rcases he with ⟨j, hj⟩; omega
private theorem exists_1076 (he : Even 1076) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 1076 :=
  ⟨1061, 5, Or.inr (by norm_num), by norm_num [T]⟩
private theorem exists_1077 (he : Even 1077) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 1077 :=
  by rcases he with ⟨j, hj⟩; omega
private theorem exists_1078 (he : Even 1078) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 1078 :=
  ⟨1063, 5, Or.inr (by norm_num), by norm_num [T]⟩
private theorem exists_1079 (he : Even 1079) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 1079 :=
  by rcases he with ⟨j, hj⟩; omega
private theorem exists_1080 (he : Even 1080) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 1080 :=
  ⟨827, 22, Or.inr (by norm_num), by norm_num [T]⟩
private theorem exists_1081 (he : Even 1081) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 1081 :=
  by rcases he with ⟨j, hj⟩; omega
private theorem exists_1082 (he : Even 1082) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 1082 :=
  ⟨1061, 6, Or.inr (by norm_num), by norm_num [T]⟩
private theorem exists_1083 (he : Even 1083) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 1083 :=
  by rcases he with ⟨j, hj⟩; omega
private theorem exists_1084 (he : Even 1084) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 1084 :=
  ⟨1069, 5, Or.inr (by norm_num), by norm_num [T]⟩
private theorem exists_1085 (he : Even 1085) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 1085 :=
  by rcases he with ⟨j, hj⟩; omega
private theorem exists_1086 (he : Even 1086) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 1086 :=
  ⟨1031, 10, Or.inr (by norm_num), by norm_num [T]⟩
private theorem exists_1087 (he : Even 1087) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 1087 :=
  by rcases he with ⟨j, hj⟩; omega
private theorem exists_1088 (he : Even 1088) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 1088 :=
  ⟨1087, 1, Or.inr (by norm_num), by norm_num [T]⟩
private theorem exists_1089 (he : Even 1089) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 1089 :=
  by rcases he with ⟨j, hj⟩; omega
private theorem exists_1090 (he : Even 1090) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 1090 :=
  ⟨1087, 2, Or.inr (by norm_num), by norm_num [T]⟩
private theorem exists_1091 (he : Even 1091) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 1091 :=
  by rcases he with ⟨j, hj⟩; omega
private theorem exists_1092 (he : Even 1092) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 1092 :=
  ⟨1091, 1, Or.inr (by norm_num), by norm_num [T]⟩
private theorem exists_1093 (he : Even 1093) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 1093 :=
  by rcases he with ⟨j, hj⟩; omega
private theorem exists_1094 (he : Even 1094) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 1094 :=
  ⟨1093, 1, Or.inr (by norm_num), by norm_num [T]⟩
private theorem exists_1095 (he : Even 1095) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 1095 :=
  by rcases he with ⟨j, hj⟩; omega
private theorem exists_1096 (he : Even 1096) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 1096 :=
  ⟨1093, 2, Or.inr (by norm_num), by norm_num [T]⟩
private theorem exists_1097 (he : Even 1097) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 1097 :=
  by rcases he with ⟨j, hj⟩; omega
private theorem exists_1098 (he : Even 1098) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 1098 :=
  ⟨1097, 1, Or.inr (by norm_num), by norm_num [T]⟩
private theorem exists_1099 (he : Even 1099) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 1099 :=
  by rcases he with ⟨j, hj⟩; omega
private theorem exists_1100 (he : Even 1100) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 1100 :=
  ⟨1097, 2, Or.inr (by norm_num), by norm_num [T]⟩
private theorem exists_1101 (he : Even 1101) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 1101 :=
  by rcases he with ⟨j, hj⟩; omega
private theorem exists_1102 (he : Even 1102) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 1102 :=
  ⟨1087, 5, Or.inr (by norm_num), by norm_num [T]⟩
private theorem exists_1103 (he : Even 1103) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 1103 :=
  by rcases he with ⟨j, hj⟩; omega
private theorem exists_1104 (he : Even 1104) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 1104 :=
  ⟨1103, 1, Or.inr (by norm_num), by norm_num [T]⟩
private theorem exists_1105 (he : Even 1105) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 1105 :=
  by rcases he with ⟨j, hj⟩; omega
private theorem exists_1106 (he : Even 1106) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 1106 :=
  ⟨1103, 2, Or.inr (by norm_num), by norm_num [T]⟩
private theorem exists_1107 (he : Even 1107) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 1107 :=
  by rcases he with ⟨j, hj⟩; omega
private theorem exists_1108 (he : Even 1108) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 1108 :=
  ⟨1093, 5, Or.inr (by norm_num), by norm_num [T]⟩
private theorem exists_1109 (he : Even 1109) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 1109 :=
  by rcases he with ⟨j, hj⟩; omega
private theorem exists_1110 (he : Even 1110) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 1110 :=
  ⟨1109, 1, Or.inr (by norm_num), by norm_num [T]⟩
private theorem exists_1111 (he : Even 1111) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 1111 :=
  by rcases he with ⟨j, hj⟩; omega
private theorem exists_1112 (he : Even 1112) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 1112 :=
  ⟨1109, 2, Or.inr (by norm_num), by norm_num [T]⟩
private theorem exists_1113 (he : Even 1113) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 1113 :=
  by rcases he with ⟨j, hj⟩; omega
private theorem exists_1114 (he : Even 1114) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 1114 :=
  ⟨1093, 6, Or.inr (by norm_num), by norm_num [T]⟩
private theorem exists_1115 (he : Even 1115) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 1115 :=
  by rcases he with ⟨j, hj⟩; omega
private theorem exists_1116 (he : Even 1116) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 1116 :=
  ⟨1061, 10, Or.inr (by norm_num), by norm_num [T]⟩

private theorem block_967_991 (n : ℕ) (hlo : 967 ≤ n) (hhi : n ≤ 991) (h0 : Even n) :
    ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = n := by
  interval_cases n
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
private theorem block_992_1016 (n : ℕ) (hlo : 992 ≤ n) (hhi : n ≤ 1016) (h0 : Even n) :
    ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = n := by
  interval_cases n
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
private theorem block_1017_1041 (n : ℕ) (hlo : 1017 ≤ n) (hhi : n ≤ 1041) (h0 : Even n) :
    ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = n := by
  interval_cases n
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
private theorem block_1042_1066 (n : ℕ) (hlo : 1042 ≤ n) (hhi : n ≤ 1066) (h0 : Even n) :
    ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = n := by
  interval_cases n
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
private theorem block_1067_1091 (n : ℕ) (hlo : 1067 ≤ n) (hhi : n ≤ 1091) (h0 : Even n) :
    ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = n := by
  interval_cases n
  · exact exists_1067 h0
  · exact exists_1068 h0
  · exact exists_1069 h0
  · exact exists_1070 h0
  · exact exists_1071 h0
  · exact exists_1072 h0
  · exact exists_1073 h0
  · exact exists_1074 h0
  · exact exists_1075 h0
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
private theorem block_1092_1116 (n : ℕ) (hlo : 1092 ≤ n) (hhi : n ≤ 1116) (h0 : Even n) :
    ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = n := by
  interval_cases n
  · exact exists_1092 h0
  · exact exists_1093 h0
  · exact exists_1094 h0
  · exact exists_1095 h0
  · exact exists_1096 h0
  · exact exists_1097 h0
  · exact exists_1098 h0
  · exact exists_1099 h0
  · exact exists_1100 h0
  · exact exists_1101 h0
  · exact exists_1102 h0
  · exact exists_1103 h0
  · exact exists_1104 h0
  · exact exists_1105 h0
  · exact exists_1106 h0
  · exact exists_1107 h0
  · exact exists_1108 h0
  · exact exists_1109 h0
  · exact exists_1110 h0
  · exact exists_1111 h0
  · exact exists_1112 h0
  · exact exists_1113 h0
  · exact exists_1114 h0
  · exact exists_1115 h0
  · exact exists_1116 h0

private theorem of_range (n : ℕ) (hlo : 967 ≤ n) (hN : n ≤ 1116) (h0 : Even n) :
    ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = n := by
  rcases Nat.lt_or_ge n 992 with h992 | h992
  · exact block_967_991 n hlo (Nat.lt_succ_iff.mp h992) h0
  rcases Nat.lt_or_ge n 1017 with h1017 | h1017
  · exact block_992_1016 n h992 (Nat.lt_succ_iff.mp h1017) h0
  rcases Nat.lt_or_ge n 1042 with h1042 | h1042
  · exact block_1017_1041 n h1017 (Nat.lt_succ_iff.mp h1042) h0
  rcases Nat.lt_or_ge n 1067 with h1067 | h1067
  · exact block_1042_1066 n h1042 (Nat.lt_succ_iff.mp h1067) h0
  rcases Nat.lt_or_ge n 1092 with h1092 | h1092
  · exact block_1067_1091 n h1067 (Nat.lt_succ_iff.mp h1092) h0
  exact block_1092_1116 n h1092 hN h0

def H1 : Prop := ∀ n : ℕ, 966 < n → n ≤ 1116 → Even n → ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = n

def H2 : Prop := ∀ n : ℕ, 1116 < n → Even n → ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = n

theorem H1_holds : H1 := by
  intro n hlo hhi h0
  have hl : 967 ≤ n := by omega
  exact of_range n hl hhi h0

theorem main : H1 → H2 → OMA.R_oeis_a132399_R2_H1_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 n hlo a0
  by_cases hle : n ≤ 1116
  · exact h1 n hlo hle a0
  · exact h2 n (by omega) a0

end OMA.R_oeis_a132399_R2_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1

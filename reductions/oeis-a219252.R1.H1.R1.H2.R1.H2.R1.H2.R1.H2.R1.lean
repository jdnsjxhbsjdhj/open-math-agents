import OMAReductions.R_oeis_a219252_R1_H1_R1_H2_R1_H2_R1_H2_R1
import Mathlib

/-! Threshold split for H2 of oeis-a219252.R1.H1.R1.H2.R1.H2.R1.H2.R1 at m = 1150 (cases in [1001, 1150]). -/

namespace OMA.R_oeis_a219252_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1

private theorem exists_1001 (ho : Odd 1001) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 1001 = p + 4 * q :=
  ⟨877, 31, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1002 (ho : Odd 1002) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 1002 = p + 4 * q :=
  absurd ho (by decide)
private theorem exists_1003 (ho : Odd 1003) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 1003 = p + 4 * q :=
  ⟨991, 3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1004 (ho : Odd 1004) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 1004 = p + 4 * q :=
  absurd ho (by decide)
private theorem exists_1005 (ho : Odd 1005) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 1005 = p + 4 * q :=
  ⟨997, 2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1006 (ho : Odd 1006) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 1006 = p + 4 * q :=
  absurd ho (by decide)
private theorem exists_1007 (ho : Odd 1007) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 1007 = p + 4 * q :=
  ⟨883, 31, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1008 (ho : Odd 1008) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 1008 = p + 4 * q :=
  absurd ho (by decide)
private theorem exists_1009 (ho : Odd 1009) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 1009 = p + 4 * q :=
  ⟨997, 3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1010 (ho : Odd 1010) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 1010 = p + 4 * q :=
  absurd ho (by decide)
private theorem exists_1011 (ho : Odd 1011) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 1011 = p + 4 * q :=
  ⟨991, 5, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1012 (ho : Odd 1012) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 1012 = p + 4 * q :=
  absurd ho (by decide)
private theorem exists_1013 (ho : Odd 1013) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 1013 = p + 4 * q :=
  ⟨937, 19, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1014 (ho : Odd 1014) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 1014 = p + 4 * q :=
  absurd ho (by decide)
private theorem exists_1015 (ho : Odd 1015) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 1015 = p + 4 * q :=
  ⟨971, 11, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1016 (ho : Odd 1016) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 1016 = p + 4 * q :=
  absurd ho (by decide)
private theorem exists_1017 (ho : Odd 1017) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 1017 = p + 4 * q :=
  ⟨1009, 2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1018 (ho : Odd 1018) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 1018 = p + 4 * q :=
  absurd ho (by decide)
private theorem exists_1019 (ho : Odd 1019) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 1019 = p + 4 * q :=
  ⟨991, 7, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1020 (ho : Odd 1020) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 1020 = p + 4 * q :=
  absurd ho (by decide)
private theorem exists_1021 (ho : Odd 1021) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 1021 = p + 4 * q :=
  ⟨1013, 2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1022 (ho : Odd 1022) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 1022 = p + 4 * q :=
  absurd ho (by decide)
private theorem exists_1023 (ho : Odd 1023) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 1023 = p + 4 * q :=
  ⟨971, 13, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1024 (ho : Odd 1024) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 1024 = p + 4 * q :=
  absurd ho (by decide)
private theorem exists_1025 (ho : Odd 1025) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 1025 = p + 4 * q :=
  ⟨1013, 3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1026 (ho : Odd 1026) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 1026 = p + 4 * q :=
  absurd ho (by decide)
private theorem exists_1027 (ho : Odd 1027) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 1027 = p + 4 * q :=
  ⟨1019, 2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1028 (ho : Odd 1028) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 1028 = p + 4 * q :=
  absurd ho (by decide)
private theorem exists_1029 (ho : Odd 1029) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 1029 = p + 4 * q :=
  ⟨1021, 2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1030 (ho : Odd 1030) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 1030 = p + 4 * q :=
  absurd ho (by decide)
private theorem exists_1031 (ho : Odd 1031) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 1031 = p + 4 * q :=
  ⟨1019, 3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1032 (ho : Odd 1032) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 1032 = p + 4 * q :=
  absurd ho (by decide)
private theorem exists_1033 (ho : Odd 1033) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 1033 = p + 4 * q :=
  ⟨1021, 3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1034 (ho : Odd 1034) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 1034 = p + 4 * q :=
  absurd ho (by decide)
private theorem exists_1035 (ho : Odd 1035) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 1035 = p + 4 * q :=
  ⟨991, 11, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1036 (ho : Odd 1036) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 1036 = p + 4 * q :=
  absurd ho (by decide)
private theorem exists_1037 (ho : Odd 1037) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 1037 = p + 4 * q :=
  ⟨1009, 7, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1038 (ho : Odd 1038) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 1038 = p + 4 * q :=
  absurd ho (by decide)
private theorem exists_1039 (ho : Odd 1039) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 1039 = p + 4 * q :=
  ⟨1031, 2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1040 (ho : Odd 1040) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 1040 = p + 4 * q :=
  absurd ho (by decide)
private theorem exists_1041 (ho : Odd 1041) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 1041 = p + 4 * q :=
  ⟨1033, 2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1042 (ho : Odd 1042) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 1042 = p + 4 * q :=
  absurd ho (by decide)
private theorem exists_1043 (ho : Odd 1043) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 1043 = p + 4 * q :=
  ⟨1031, 3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1044 (ho : Odd 1044) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 1044 = p + 4 * q :=
  absurd ho (by decide)
private theorem exists_1045 (ho : Odd 1045) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 1045 = p + 4 * q :=
  ⟨1033, 3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1046 (ho : Odd 1046) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 1046 = p + 4 * q :=
  absurd ho (by decide)
private theorem exists_1047 (ho : Odd 1047) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 1047 = p + 4 * q :=
  ⟨1039, 2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1048 (ho : Odd 1048) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 1048 = p + 4 * q :=
  absurd ho (by decide)
private theorem exists_1049 (ho : Odd 1049) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 1049 = p + 4 * q :=
  ⟨1021, 7, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1050 (ho : Odd 1050) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 1050 = p + 4 * q :=
  absurd ho (by decide)
private theorem exists_1051 (ho : Odd 1051) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 1051 = p + 4 * q :=
  ⟨1039, 3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1052 (ho : Odd 1052) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 1052 = p + 4 * q :=
  absurd ho (by decide)
private theorem exists_1053 (ho : Odd 1053) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 1053 = p + 4 * q :=
  ⟨1033, 5, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1054 (ho : Odd 1054) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 1054 = p + 4 * q :=
  absurd ho (by decide)
private theorem exists_1055 (ho : Odd 1055) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 1055 = p + 4 * q :=
  ⟨907, 37, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1056 (ho : Odd 1056) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 1056 = p + 4 * q :=
  absurd ho (by decide)
private theorem exists_1057 (ho : Odd 1057) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 1057 = p + 4 * q :=
  ⟨1049, 2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1058 (ho : Odd 1058) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 1058 = p + 4 * q :=
  absurd ho (by decide)
private theorem exists_1059 (ho : Odd 1059) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 1059 = p + 4 * q :=
  ⟨1051, 2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1060 (ho : Odd 1060) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 1060 = p + 4 * q :=
  absurd ho (by decide)
private theorem exists_1061 (ho : Odd 1061) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 1061 = p + 4 * q :=
  ⟨1049, 3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1062 (ho : Odd 1062) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 1062 = p + 4 * q :=
  absurd ho (by decide)
private theorem exists_1063 (ho : Odd 1063) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 1063 = p + 4 * q :=
  ⟨1051, 3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1064 (ho : Odd 1064) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 1064 = p + 4 * q :=
  absurd ho (by decide)
private theorem exists_1065 (ho : Odd 1065) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 1065 = p + 4 * q :=
  ⟨1021, 11, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1066 (ho : Odd 1066) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 1066 = p + 4 * q :=
  absurd ho (by decide)
private theorem exists_1067 (ho : Odd 1067) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 1067 = p + 4 * q :=
  ⟨1039, 7, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1068 (ho : Odd 1068) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 1068 = p + 4 * q :=
  absurd ho (by decide)
private theorem exists_1069 (ho : Odd 1069) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 1069 = p + 4 * q :=
  ⟨1061, 2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1070 (ho : Odd 1070) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 1070 = p + 4 * q :=
  absurd ho (by decide)
private theorem exists_1071 (ho : Odd 1071) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 1071 = p + 4 * q :=
  ⟨1063, 2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1072 (ho : Odd 1072) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 1072 = p + 4 * q :=
  absurd ho (by decide)
private theorem exists_1073 (ho : Odd 1073) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 1073 = p + 4 * q :=
  ⟨1061, 3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1074 (ho : Odd 1074) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 1074 = p + 4 * q :=
  absurd ho (by decide)
private theorem exists_1075 (ho : Odd 1075) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 1075 = p + 4 * q :=
  ⟨1063, 3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1076 (ho : Odd 1076) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 1076 = p + 4 * q :=
  absurd ho (by decide)
private theorem exists_1077 (ho : Odd 1077) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 1077 = p + 4 * q :=
  ⟨1069, 2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1078 (ho : Odd 1078) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 1078 = p + 4 * q :=
  absurd ho (by decide)
private theorem exists_1079 (ho : Odd 1079) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 1079 = p + 4 * q :=
  ⟨1051, 7, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1080 (ho : Odd 1080) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 1080 = p + 4 * q :=
  absurd ho (by decide)
private theorem exists_1081 (ho : Odd 1081) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 1081 = p + 4 * q :=
  ⟨1069, 3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1082 (ho : Odd 1082) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 1082 = p + 4 * q :=
  absurd ho (by decide)
private theorem exists_1083 (ho : Odd 1083) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 1083 = p + 4 * q :=
  ⟨1063, 5, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1084 (ho : Odd 1084) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 1084 = p + 4 * q :=
  absurd ho (by decide)
private theorem exists_1085 (ho : Odd 1085) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 1085 = p + 4 * q :=
  ⟨1033, 13, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1086 (ho : Odd 1086) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 1086 = p + 4 * q :=
  absurd ho (by decide)
private theorem exists_1087 (ho : Odd 1087) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 1087 = p + 4 * q :=
  ⟨1019, 17, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1088 (ho : Odd 1088) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 1088 = p + 4 * q :=
  absurd ho (by decide)
private theorem exists_1089 (ho : Odd 1089) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 1089 = p + 4 * q :=
  ⟨1069, 5, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1090 (ho : Odd 1090) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 1090 = p + 4 * q :=
  absurd ho (by decide)
private theorem exists_1091 (ho : Odd 1091) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 1091 = p + 4 * q :=
  ⟨1063, 7, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1092 (ho : Odd 1092) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 1092 = p + 4 * q :=
  absurd ho (by decide)
private theorem exists_1093 (ho : Odd 1093) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 1093 = p + 4 * q :=
  ⟨1049, 11, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1094 (ho : Odd 1094) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 1094 = p + 4 * q :=
  absurd ho (by decide)
private theorem exists_1095 (ho : Odd 1095) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 1095 = p + 4 * q :=
  ⟨1087, 2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1096 (ho : Odd 1096) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 1096 = p + 4 * q :=
  absurd ho (by decide)
private theorem exists_1097 (ho : Odd 1097) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 1097 = p + 4 * q :=
  ⟨1069, 7, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1098 (ho : Odd 1098) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 1098 = p + 4 * q :=
  absurd ho (by decide)
private theorem exists_1099 (ho : Odd 1099) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 1099 = p + 4 * q :=
  ⟨1091, 2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1100 (ho : Odd 1100) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 1100 = p + 4 * q :=
  absurd ho (by decide)
private theorem exists_1101 (ho : Odd 1101) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 1101 = p + 4 * q :=
  ⟨1093, 2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1102 (ho : Odd 1102) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 1102 = p + 4 * q :=
  absurd ho (by decide)
private theorem exists_1103 (ho : Odd 1103) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 1103 = p + 4 * q :=
  ⟨1091, 3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1104 (ho : Odd 1104) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 1104 = p + 4 * q :=
  absurd ho (by decide)
private theorem exists_1105 (ho : Odd 1105) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 1105 = p + 4 * q :=
  ⟨1097, 2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1106 (ho : Odd 1106) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 1106 = p + 4 * q :=
  absurd ho (by decide)
private theorem exists_1107 (ho : Odd 1107) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 1107 = p + 4 * q :=
  ⟨1087, 5, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1108 (ho : Odd 1108) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 1108 = p + 4 * q :=
  absurd ho (by decide)
private theorem exists_1109 (ho : Odd 1109) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 1109 = p + 4 * q :=
  ⟨1097, 3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1110 (ho : Odd 1110) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 1110 = p + 4 * q :=
  absurd ho (by decide)
private theorem exists_1111 (ho : Odd 1111) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 1111 = p + 4 * q :=
  ⟨1103, 2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1112 (ho : Odd 1112) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 1112 = p + 4 * q :=
  absurd ho (by decide)
private theorem exists_1113 (ho : Odd 1113) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 1113 = p + 4 * q :=
  ⟨1093, 5, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1114 (ho : Odd 1114) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 1114 = p + 4 * q :=
  absurd ho (by decide)
private theorem exists_1115 (ho : Odd 1115) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 1115 = p + 4 * q :=
  ⟨1103, 3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1116 (ho : Odd 1116) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 1116 = p + 4 * q :=
  absurd ho (by decide)
private theorem exists_1117 (ho : Odd 1117) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 1117 = p + 4 * q :=
  ⟨1109, 2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1118 (ho : Odd 1118) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 1118 = p + 4 * q :=
  absurd ho (by decide)
private theorem exists_1119 (ho : Odd 1119) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 1119 = p + 4 * q :=
  ⟨1091, 7, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1120 (ho : Odd 1120) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 1120 = p + 4 * q :=
  absurd ho (by decide)
private theorem exists_1121 (ho : Odd 1121) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 1121 = p + 4 * q :=
  ⟨1109, 3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1122 (ho : Odd 1122) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 1122 = p + 4 * q :=
  absurd ho (by decide)
private theorem exists_1123 (ho : Odd 1123) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 1123 = p + 4 * q :=
  ⟨1103, 5, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1124 (ho : Odd 1124) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 1124 = p + 4 * q :=
  absurd ho (by decide)
private theorem exists_1125 (ho : Odd 1125) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 1125 = p + 4 * q :=
  ⟨1117, 2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1126 (ho : Odd 1126) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 1126 = p + 4 * q :=
  absurd ho (by decide)
private theorem exists_1127 (ho : Odd 1127) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 1127 = p + 4 * q :=
  ⟨1051, 19, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1128 (ho : Odd 1128) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 1128 = p + 4 * q :=
  absurd ho (by decide)
private theorem exists_1129 (ho : Odd 1129) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 1129 = p + 4 * q :=
  ⟨1117, 3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1130 (ho : Odd 1130) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 1130 = p + 4 * q :=
  absurd ho (by decide)
private theorem exists_1131 (ho : Odd 1131) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 1131 = p + 4 * q :=
  ⟨1123, 2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1132 (ho : Odd 1132) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 1132 = p + 4 * q :=
  absurd ho (by decide)
private theorem exists_1133 (ho : Odd 1133) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 1133 = p + 4 * q :=
  ⟨1009, 31, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1134 (ho : Odd 1134) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 1134 = p + 4 * q :=
  absurd ho (by decide)
private theorem exists_1135 (ho : Odd 1135) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 1135 = p + 4 * q :=
  ⟨1123, 3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1136 (ho : Odd 1136) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 1136 = p + 4 * q :=
  absurd ho (by decide)
private theorem exists_1137 (ho : Odd 1137) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 1137 = p + 4 * q :=
  ⟨1129, 2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1138 (ho : Odd 1138) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 1138 = p + 4 * q :=
  absurd ho (by decide)
private theorem exists_1139 (ho : Odd 1139) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 1139 = p + 4 * q :=
  ⟨1087, 13, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1140 (ho : Odd 1140) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 1140 = p + 4 * q :=
  absurd ho (by decide)
private theorem exists_1141 (ho : Odd 1141) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 1141 = p + 4 * q :=
  ⟨1129, 3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1142 (ho : Odd 1142) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 1142 = p + 4 * q :=
  absurd ho (by decide)
private theorem exists_1143 (ho : Odd 1143) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 1143 = p + 4 * q :=
  ⟨1123, 5, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1144 (ho : Odd 1144) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 1144 = p + 4 * q :=
  absurd ho (by decide)
private theorem exists_1145 (ho : Odd 1145) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 1145 = p + 4 * q :=
  ⟨1117, 7, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1146 (ho : Odd 1146) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 1146 = p + 4 * q :=
  absurd ho (by decide)
private theorem exists_1147 (ho : Odd 1147) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 1147 = p + 4 * q :=
  ⟨1103, 11, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1148 (ho : Odd 1148) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 1148 = p + 4 * q :=
  absurd ho (by decide)
private theorem exists_1149 (ho : Odd 1149) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 1149 = p + 4 * q :=
  ⟨1129, 5, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1150 (ho : Odd 1150) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 1150 = p + 4 * q :=
  absurd ho (by decide)

private theorem block_1001_1025 (m : ℕ) (hlo : 1001 ≤ m) (hhi : m ≤ 1025) (h0 : Odd m) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ m = p + 4 * q := by
  interval_cases m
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
private theorem block_1026_1050 (m : ℕ) (hlo : 1026 ≤ m) (hhi : m ≤ 1050) (h0 : Odd m) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ m = p + 4 * q := by
  interval_cases m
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
private theorem block_1051_1075 (m : ℕ) (hlo : 1051 ≤ m) (hhi : m ≤ 1075) (h0 : Odd m) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ m = p + 4 * q := by
  interval_cases m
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
private theorem block_1076_1100 (m : ℕ) (hlo : 1076 ≤ m) (hhi : m ≤ 1100) (h0 : Odd m) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ m = p + 4 * q := by
  interval_cases m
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
private theorem block_1101_1125 (m : ℕ) (hlo : 1101 ≤ m) (hhi : m ≤ 1125) (h0 : Odd m) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ m = p + 4 * q := by
  interval_cases m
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
  · exact exists_1117 h0
  · exact exists_1118 h0
  · exact exists_1119 h0
  · exact exists_1120 h0
  · exact exists_1121 h0
  · exact exists_1122 h0
  · exact exists_1123 h0
  · exact exists_1124 h0
  · exact exists_1125 h0
private theorem block_1126_1150 (m : ℕ) (hlo : 1126 ≤ m) (hhi : m ≤ 1150) (h0 : Odd m) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ m = p + 4 * q := by
  interval_cases m
  · exact exists_1126 h0
  · exact exists_1127 h0
  · exact exists_1128 h0
  · exact exists_1129 h0
  · exact exists_1130 h0
  · exact exists_1131 h0
  · exact exists_1132 h0
  · exact exists_1133 h0
  · exact exists_1134 h0
  · exact exists_1135 h0
  · exact exists_1136 h0
  · exact exists_1137 h0
  · exact exists_1138 h0
  · exact exists_1139 h0
  · exact exists_1140 h0
  · exact exists_1141 h0
  · exact exists_1142 h0
  · exact exists_1143 h0
  · exact exists_1144 h0
  · exact exists_1145 h0
  · exact exists_1146 h0
  · exact exists_1147 h0
  · exact exists_1148 h0
  · exact exists_1149 h0
  · exact exists_1150 h0

private theorem of_range (m : ℕ) (hlo : 1001 ≤ m) (hN : m ≤ 1150) (h0 : Odd m) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ m = p + 4 * q := by
  rcases Nat.lt_or_ge m 1026 with h1026 | h1026
  · exact block_1001_1025 m hlo (Nat.lt_succ_iff.mp h1026) h0
  rcases Nat.lt_or_ge m 1051 with h1051 | h1051
  · exact block_1026_1050 m h1026 (Nat.lt_succ_iff.mp h1051) h0
  rcases Nat.lt_or_ge m 1076 with h1076 | h1076
  · exact block_1051_1075 m h1051 (Nat.lt_succ_iff.mp h1076) h0
  rcases Nat.lt_or_ge m 1101 with h1101 | h1101
  · exact block_1076_1100 m h1076 (Nat.lt_succ_iff.mp h1101) h0
  rcases Nat.lt_or_ge m 1126 with h1126 | h1126
  · exact block_1101_1125 m h1101 (Nat.lt_succ_iff.mp h1126) h0
  exact block_1126_1150 m h1126 hN h0

def H1 : Prop := ∀ m : ℕ, 1000 < m → m ≤ 1150 → Odd m → ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ m = p + 4 * q

def H2 : Prop := ∀ m : ℕ, 1150 < m → Odd m → ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ m = p + 4 * q

theorem H1_holds : H1 := by
  intro m hlo hhi h0
  have hl : 1001 ≤ m := by omega
  exact of_range m hl hhi h0

theorem main : H1 → H2 → OMA.R_oeis_a219252_R1_H1_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 m hlo a0
  by_cases hle : m ≤ 1150
  · exact h1 m hlo hle a0
  · exact h2 m (by omega) a0

end OMA.R_oeis_a219252_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1

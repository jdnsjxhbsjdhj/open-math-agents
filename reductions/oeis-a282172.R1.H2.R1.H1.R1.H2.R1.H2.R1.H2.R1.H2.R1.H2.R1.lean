import OMAReductions.R_oeis_a282172_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1
import Mathlib

/-! Threshold split for H2 of oeis-a282172.R1.H2.R1.H1.R1.H2.R1.H2.R1.H2.R1.H2.R1 at n = 1200 (cases in [1051, 1200]). -/

namespace OMA.R_oeis_a282172_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

open OMA.S_oeis_a282172

private theorem exists_1051 (he : Even 1051) : ∃ a b c d e : ℕ, 1051 = tet a + tet b + tet c + tet d + tet e :=
  absurd he (by decide)
private theorem exists_1052 (he : Even 1052) : ∃ a b c d e : ℕ, 1052 = tet a + tet b + tet c + tet d + tet e :=
  ⟨0, 2, 2, 12, 15, by norm_num [tet]⟩
private theorem exists_1053 (he : Even 1053) : ∃ a b c d e : ℕ, 1053 = tet a + tet b + tet c + tet d + tet e :=
  absurd he (by decide)
private theorem exists_1054 (he : Even 1054) : ∃ a b c d e : ℕ, 1054 = tet a + tet b + tet c + tet d + tet e :=
  ⟨0, 0, 1, 7, 17, by norm_num [tet]⟩
private theorem exists_1055 (he : Even 1055) : ∃ a b c d e : ℕ, 1055 = tet a + tet b + tet c + tet d + tet e :=
  absurd he (by decide)
private theorem exists_1056 (he : Even 1056) : ∃ a b c d e : ℕ, 1056 = tet a + tet b + tet c + tet d + tet e :=
  ⟨0, 0, 4, 10, 16, by norm_num [tet]⟩
private theorem exists_1057 (he : Even 1057) : ∃ a b c d e : ℕ, 1057 = tet a + tet b + tet c + tet d + tet e :=
  absurd he (by decide)
private theorem exists_1058 (he : Even 1058) : ∃ a b c d e : ℕ, 1058 = tet a + tet b + tet c + tet d + tet e :=
  ⟨0, 1, 2, 7, 17, by norm_num [tet]⟩
private theorem exists_1059 (he : Even 1059) : ∃ a b c d e : ℕ, 1059 = tet a + tet b + tet c + tet d + tet e :=
  absurd he (by decide)
private theorem exists_1060 (he : Even 1060) : ∃ a b c d e : ℕ, 1060 = tet a + tet b + tet c + tet d + tet e :=
  ⟨0, 0, 5, 6, 17, by norm_num [tet]⟩
private theorem exists_1061 (he : Even 1061) : ∃ a b c d e : ℕ, 1061 = tet a + tet b + tet c + tet d + tet e :=
  absurd he (by decide)
private theorem exists_1062 (he : Even 1062) : ∃ a b c d e : ℕ, 1062 = tet a + tet b + tet c + tet d + tet e :=
  ⟨0, 5, 11, 11, 13, by norm_num [tet]⟩
private theorem exists_1063 (he : Even 1063) : ∃ a b c d e : ℕ, 1063 = tet a + tet b + tet c + tet d + tet e :=
  absurd he (by decide)
private theorem exists_1064 (he : Even 1064) : ∃ a b c d e : ℕ, 1064 = tet a + tet b + tet c + tet d + tet e :=
  ⟨0, 0, 4, 12, 15, by norm_num [tet]⟩
private theorem exists_1065 (he : Even 1065) : ∃ a b c d e : ℕ, 1065 = tet a + tet b + tet c + tet d + tet e :=
  absurd he (by decide)
private theorem exists_1066 (he : Even 1066) : ∃ a b c d e : ℕ, 1066 = tet a + tet b + tet c + tet d + tet e :=
  ⟨0, 0, 10, 11, 14, by norm_num [tet]⟩
private theorem exists_1067 (he : Even 1067) : ∃ a b c d e : ℕ, 1067 = tet a + tet b + tet c + tet d + tet e :=
  absurd he (by decide)
private theorem exists_1068 (he : Even 1068) : ∃ a b c d e : ℕ, 1068 = tet a + tet b + tet c + tet d + tet e :=
  ⟨0, 2, 4, 12, 15, by norm_num [tet]⟩
private theorem exists_1069 (he : Even 1069) : ∃ a b c d e : ℕ, 1069 = tet a + tet b + tet c + tet d + tet e :=
  absurd he (by decide)
private theorem exists_1070 (he : Even 1070) : ∃ a b c d e : ℕ, 1070 = tet a + tet b + tet c + tet d + tet e :=
  ⟨0, 2, 10, 11, 14, by norm_num [tet]⟩
private theorem exists_1071 (he : Even 1071) : ∃ a b c d e : ℕ, 1071 = tet a + tet b + tet c + tet d + tet e :=
  absurd he (by decide)
private theorem exists_1072 (he : Even 1072) : ∃ a b c d e : ℕ, 1072 = tet a + tet b + tet c + tet d + tet e :=
  ⟨0, 1, 5, 10, 16, by norm_num [tet]⟩
private theorem exists_1073 (he : Even 1073) : ∃ a b c d e : ℕ, 1073 = tet a + tet b + tet c + tet d + tet e :=
  absurd he (by decide)
private theorem exists_1074 (he : Even 1074) : ∃ a b c d e : ℕ, 1074 = tet a + tet b + tet c + tet d + tet e :=
  ⟨0, 1, 4, 7, 17, by norm_num [tet]⟩
private theorem exists_1075 (he : Even 1075) : ∃ a b c d e : ℕ, 1075 = tet a + tet b + tet c + tet d + tet e :=
  absurd he (by decide)
private theorem exists_1076 (he : Even 1076) : ∃ a b c d e : ℕ, 1076 = tet a + tet b + tet c + tet d + tet e :=
  ⟨0, 1, 9, 13, 13, by norm_num [tet]⟩
private theorem exists_1077 (he : Even 1077) : ∃ a b c d e : ℕ, 1077 = tet a + tet b + tet c + tet d + tet e :=
  absurd he (by decide)
private theorem exists_1078 (he : Even 1078) : ∃ a b c d e : ℕ, 1078 = tet a + tet b + tet c + tet d + tet e :=
  ⟨0, 6, 6, 11, 15, by norm_num [tet]⟩
private theorem exists_1079 (he : Even 1079) : ∃ a b c d e : ℕ, 1079 = tet a + tet b + tet c + tet d + tet e :=
  absurd he (by decide)
private theorem exists_1080 (he : Even 1080) : ∃ a b c d e : ℕ, 1080 = tet a + tet b + tet c + tet d + tet e :=
  ⟨0, 1, 5, 12, 15, by norm_num [tet]⟩
private theorem exists_1081 (he : Even 1081) : ∃ a b c d e : ℕ, 1081 = tet a + tet b + tet c + tet d + tet e :=
  absurd he (by decide)
private theorem exists_1082 (he : Even 1082) : ∃ a b c d e : ℕ, 1082 = tet a + tet b + tet c + tet d + tet e :=
  ⟨0, 1, 6, 6, 17, by norm_num [tet]⟩
private theorem exists_1083 (he : Even 1083) : ∃ a b c d e : ℕ, 1083 = tet a + tet b + tet c + tet d + tet e :=
  absurd he (by decide)
private theorem exists_1084 (he : Even 1084) : ∃ a b c d e : ℕ, 1084 = tet a + tet b + tet c + tet d + tet e :=
  ⟨0, 4, 4, 12, 15, by norm_num [tet]⟩
private theorem exists_1085 (he : Even 1085) : ∃ a b c d e : ℕ, 1085 = tet a + tet b + tet c + tet d + tet e :=
  absurd he (by decide)
private theorem exists_1086 (he : Even 1086) : ∃ a b c d e : ℕ, 1086 = tet a + tet b + tet c + tet d + tet e :=
  ⟨0, 0, 8, 11, 15, by norm_num [tet]⟩
private theorem exists_1087 (he : Even 1087) : ∃ a b c d e : ℕ, 1087 = tet a + tet b + tet c + tet d + tet e :=
  absurd he (by decide)
private theorem exists_1088 (he : Even 1088) : ∃ a b c d e : ℕ, 1088 = tet a + tet b + tet c + tet d + tet e :=
  ⟨0, 0, 5, 7, 17, by norm_num [tet]⟩
private theorem exists_1089 (he : Even 1089) : ∃ a b c d e : ℕ, 1089 = tet a + tet b + tet c + tet d + tet e :=
  absurd he (by decide)
private theorem exists_1090 (he : Even 1090) : ∃ a b c d e : ℕ, 1090 = tet a + tet b + tet c + tet d + tet e :=
  ⟨0, 0, 1, 8, 17, by norm_num [tet]⟩
private theorem exists_1091 (he : Even 1091) : ∃ a b c d e : ℕ, 1091 = tet a + tet b + tet c + tet d + tet e :=
  absurd he (by decide)
private theorem exists_1092 (he : Even 1092) : ∃ a b c d e : ℕ, 1092 = tet a + tet b + tet c + tet d + tet e :=
  ⟨0, 0, 6, 10, 16, by norm_num [tet]⟩
private theorem exists_1093 (he : Even 1093) : ∃ a b c d e : ℕ, 1093 = tet a + tet b + tet c + tet d + tet e :=
  absurd he (by decide)
private theorem exists_1094 (he : Even 1094) : ∃ a b c d e : ℕ, 1094 = tet a + tet b + tet c + tet d + tet e :=
  ⟨0, 1, 2, 8, 17, by norm_num [tet]⟩
private theorem exists_1095 (he : Even 1095) : ∃ a b c d e : ℕ, 1095 = tet a + tet b + tet c + tet d + tet e :=
  absurd he (by decide)
private theorem exists_1096 (he : Even 1096) : ∃ a b c d e : ℕ, 1096 = tet a + tet b + tet c + tet d + tet e :=
  ⟨0, 2, 6, 10, 16, by norm_num [tet]⟩
private theorem exists_1097 (he : Even 1097) : ∃ a b c d e : ℕ, 1097 = tet a + tet b + tet c + tet d + tet e :=
  absurd he (by decide)
private theorem exists_1098 (he : Even 1098) : ∃ a b c d e : ℕ, 1098 = tet a + tet b + tet c + tet d + tet e :=
  ⟨0, 3, 5, 7, 17, by norm_num [tet]⟩
private theorem exists_1099 (he : Even 1099) : ∃ a b c d e : ℕ, 1099 = tet a + tet b + tet c + tet d + tet e :=
  absurd he (by decide)
private theorem exists_1100 (he : Even 1100) : ∃ a b c d e : ℕ, 1100 = tet a + tet b + tet c + tet d + tet e :=
  ⟨0, 0, 6, 12, 15, by norm_num [tet]⟩
private theorem exists_1101 (he : Even 1101) : ∃ a b c d e : ℕ, 1101 = tet a + tet b + tet c + tet d + tet e :=
  absurd he (by decide)
private theorem exists_1102 (he : Even 1102) : ∃ a b c d e : ℕ, 1102 = tet a + tet b + tet c + tet d + tet e :=
  ⟨0, 0, 0, 11, 16, by norm_num [tet]⟩
private theorem exists_1103 (he : Even 1103) : ∃ a b c d e : ℕ, 1103 = tet a + tet b + tet c + tet d + tet e :=
  absurd he (by decide)
private theorem exists_1104 (he : Even 1104) : ∃ a b c d e : ℕ, 1104 = tet a + tet b + tet c + tet d + tet e :=
  ⟨0, 1, 1, 11, 16, by norm_num [tet]⟩
private theorem exists_1105 (he : Even 1105) : ∃ a b c d e : ℕ, 1105 = tet a + tet b + tet c + tet d + tet e :=
  absurd he (by decide)
private theorem exists_1106 (he : Even 1106) : ∃ a b c d e : ℕ, 1106 = tet a + tet b + tet c + tet d + tet e :=
  ⟨0, 0, 2, 11, 16, by norm_num [tet]⟩
private theorem exists_1107 (he : Even 1107) : ∃ a b c d e : ℕ, 1107 = tet a + tet b + tet c + tet d + tet e :=
  absurd he (by decide)
private theorem exists_1108 (he : Even 1108) : ∃ a b c d e : ℕ, 1108 = tet a + tet b + tet c + tet d + tet e :=
  ⟨0, 4, 5, 7, 17, by norm_num [tet]⟩
private theorem exists_1109 (he : Even 1109) : ∃ a b c d e : ℕ, 1109 = tet a + tet b + tet c + tet d + tet e :=
  absurd he (by decide)
private theorem exists_1110 (he : Even 1110) : ∃ a b c d e : ℕ, 1110 = tet a + tet b + tet c + tet d + tet e :=
  ⟨0, 1, 4, 8, 17, by norm_num [tet]⟩
private theorem exists_1111 (he : Even 1111) : ∃ a b c d e : ℕ, 1111 = tet a + tet b + tet c + tet d + tet e :=
  absurd he (by decide)
private theorem exists_1112 (he : Even 1112) : ∃ a b c d e : ℕ, 1112 = tet a + tet b + tet c + tet d + tet e :=
  ⟨0, 0, 3, 11, 16, by norm_num [tet]⟩
private theorem exists_1113 (he : Even 1113) : ∃ a b c d e : ℕ, 1113 = tet a + tet b + tet c + tet d + tet e :=
  absurd he (by decide)
private theorem exists_1114 (he : Even 1114) : ∃ a b c d e : ℕ, 1114 = tet a + tet b + tet c + tet d + tet e :=
  ⟨0, 5, 5, 12, 15, by norm_num [tet]⟩
private theorem exists_1115 (he : Even 1115) : ∃ a b c d e : ℕ, 1115 = tet a + tet b + tet c + tet d + tet e :=
  absurd he (by decide)
private theorem exists_1116 (he : Even 1116) : ∃ a b c d e : ℕ, 1116 = tet a + tet b + tet c + tet d + tet e :=
  ⟨0, 2, 3, 11, 16, by norm_num [tet]⟩
private theorem exists_1117 (he : Even 1117) : ∃ a b c d e : ℕ, 1117 = tet a + tet b + tet c + tet d + tet e :=
  absurd he (by decide)
private theorem exists_1118 (he : Even 1118) : ∃ a b c d e : ℕ, 1118 = tet a + tet b + tet c + tet d + tet e :=
  ⟨2, 5, 5, 12, 15, by norm_num [tet]⟩
private theorem exists_1119 (he : Even 1119) : ∃ a b c d e : ℕ, 1119 = tet a + tet b + tet c + tet d + tet e :=
  absurd he (by decide)
private theorem exists_1120 (he : Even 1120) : ∃ a b c d e : ℕ, 1120 = tet a + tet b + tet c + tet d + tet e :=
  ⟨0, 0, 0, 14, 14, by norm_num [tet]⟩
private theorem exists_1121 (he : Even 1121) : ∃ a b c d e : ℕ, 1121 = tet a + tet b + tet c + tet d + tet e :=
  absurd he (by decide)
private theorem exists_1122 (he : Even 1122) : ∃ a b c d e : ℕ, 1122 = tet a + tet b + tet c + tet d + tet e :=
  ⟨0, 0, 4, 11, 16, by norm_num [tet]⟩
private theorem exists_1123 (he : Even 1123) : ∃ a b c d e : ℕ, 1123 = tet a + tet b + tet c + tet d + tet e :=
  absurd he (by decide)
private theorem exists_1124 (he : Even 1124) : ∃ a b c d e : ℕ, 1124 = tet a + tet b + tet c + tet d + tet e :=
  ⟨0, 0, 2, 14, 14, by norm_num [tet]⟩
private theorem exists_1125 (he : Even 1125) : ∃ a b c d e : ℕ, 1125 = tet a + tet b + tet c + tet d + tet e :=
  absurd he (by decide)
private theorem exists_1126 (he : Even 1126) : ∃ a b c d e : ℕ, 1126 = tet a + tet b + tet c + tet d + tet e :=
  ⟨0, 2, 4, 11, 16, by norm_num [tet]⟩
private theorem exists_1127 (he : Even 1127) : ∃ a b c d e : ℕ, 1127 = tet a + tet b + tet c + tet d + tet e :=
  absurd he (by decide)
private theorem exists_1128 (he : Even 1128) : ∃ a b c d e : ℕ, 1128 = tet a + tet b + tet c + tet d + tet e :=
  ⟨0, 0, 7, 12, 15, by norm_num [tet]⟩
private theorem exists_1129 (he : Even 1129) : ∃ a b c d e : ℕ, 1129 = tet a + tet b + tet c + tet d + tet e :=
  absurd he (by decide)
private theorem exists_1130 (he : Even 1130) : ∃ a b c d e : ℕ, 1130 = tet a + tet b + tet c + tet d + tet e :=
  ⟨0, 0, 3, 14, 14, by norm_num [tet]⟩
private theorem exists_1131 (he : Even 1131) : ∃ a b c d e : ℕ, 1131 = tet a + tet b + tet c + tet d + tet e :=
  absurd he (by decide)
private theorem exists_1132 (he : Even 1132) : ∃ a b c d e : ℕ, 1132 = tet a + tet b + tet c + tet d + tet e :=
  ⟨0, 0, 11, 11, 14, by norm_num [tet]⟩
private theorem exists_1133 (he : Even 1133) : ∃ a b c d e : ℕ, 1133 = tet a + tet b + tet c + tet d + tet e :=
  absurd he (by decide)
private theorem exists_1134 (he : Even 1134) : ∃ a b c d e : ℕ, 1134 = tet a + tet b + tet c + tet d + tet e :=
  ⟨0, 0, 0, 9, 17, by norm_num [tet]⟩
private theorem exists_1135 (he : Even 1135) : ∃ a b c d e : ℕ, 1135 = tet a + tet b + tet c + tet d + tet e :=
  absurd he (by decide)
private theorem exists_1136 (he : Even 1136) : ∃ a b c d e : ℕ, 1136 = tet a + tet b + tet c + tet d + tet e :=
  ⟨0, 0, 1, 13, 15, by norm_num [tet]⟩
private theorem exists_1137 (he : Even 1137) : ∃ a b c d e : ℕ, 1137 = tet a + tet b + tet c + tet d + tet e :=
  absurd he (by decide)
private theorem exists_1138 (he : Even 1138) : ∃ a b c d e : ℕ, 1138 = tet a + tet b + tet c + tet d + tet e :=
  ⟨0, 0, 2, 9, 17, by norm_num [tet]⟩
private theorem exists_1139 (he : Even 1139) : ∃ a b c d e : ℕ, 1139 = tet a + tet b + tet c + tet d + tet e :=
  absurd he (by decide)
private theorem exists_1140 (he : Even 1140) : ∃ a b c d e : ℕ, 1140 = tet a + tet b + tet c + tet d + tet e :=
  ⟨0, 0, 0, 0, 18, by norm_num [tet]⟩
private theorem exists_1141 (he : Even 1141) : ∃ a b c d e : ℕ, 1141 = tet a + tet b + tet c + tet d + tet e :=
  absurd he (by decide)
private theorem exists_1142 (he : Even 1142) : ∃ a b c d e : ℕ, 1142 = tet a + tet b + tet c + tet d + tet e :=
  ⟨0, 0, 1, 1, 18, by norm_num [tet]⟩
private theorem exists_1143 (he : Even 1143) : ∃ a b c d e : ℕ, 1143 = tet a + tet b + tet c + tet d + tet e :=
  absurd he (by decide)
private theorem exists_1144 (he : Even 1144) : ∃ a b c d e : ℕ, 1144 = tet a + tet b + tet c + tet d + tet e :=
  ⟨0, 0, 0, 2, 18, by norm_num [tet]⟩
private theorem exists_1145 (he : Even 1145) : ∃ a b c d e : ℕ, 1145 = tet a + tet b + tet c + tet d + tet e :=
  absurd he (by decide)
private theorem exists_1146 (he : Even 1146) : ∃ a b c d e : ℕ, 1146 = tet a + tet b + tet c + tet d + tet e :=
  ⟨0, 0, 9, 9, 16, by norm_num [tet]⟩
private theorem exists_1147 (he : Even 1147) : ∃ a b c d e : ℕ, 1147 = tet a + tet b + tet c + tet d + tet e :=
  absurd he (by decide)
private theorem exists_1148 (he : Even 1148) : ∃ a b c d e : ℕ, 1148 = tet a + tet b + tet c + tet d + tet e :=
  ⟨0, 0, 2, 2, 18, by norm_num [tet]⟩
private theorem exists_1149 (he : Even 1149) : ∃ a b c d e : ℕ, 1149 = tet a + tet b + tet c + tet d + tet e :=
  absurd he (by decide)
private theorem exists_1150 (he : Even 1150) : ∃ a b c d e : ℕ, 1150 = tet a + tet b + tet c + tet d + tet e :=
  ⟨0, 0, 0, 3, 18, by norm_num [tet]⟩
private theorem exists_1151 (he : Even 1151) : ∃ a b c d e : ℕ, 1151 = tet a + tet b + tet c + tet d + tet e :=
  absurd he (by decide)
private theorem exists_1152 (he : Even 1152) : ∃ a b c d e : ℕ, 1152 = tet a + tet b + tet c + tet d + tet e :=
  ⟨0, 1, 1, 3, 18, by norm_num [tet]⟩
private theorem exists_1153 (he : Even 1153) : ∃ a b c d e : ℕ, 1153 = tet a + tet b + tet c + tet d + tet e :=
  absurd he (by decide)
private theorem exists_1154 (he : Even 1154) : ∃ a b c d e : ℕ, 1154 = tet a + tet b + tet c + tet d + tet e :=
  ⟨0, 0, 2, 3, 18, by norm_num [tet]⟩
private theorem exists_1155 (he : Even 1155) : ∃ a b c d e : ℕ, 1155 = tet a + tet b + tet c + tet d + tet e :=
  absurd he (by decide)
private theorem exists_1156 (he : Even 1156) : ∃ a b c d e : ℕ, 1156 = tet a + tet b + tet c + tet d + tet e :=
  ⟨0, 0, 8, 10, 16, by norm_num [tet]⟩
private theorem exists_1157 (he : Even 1157) : ∃ a b c d e : ℕ, 1157 = tet a + tet b + tet c + tet d + tet e :=
  absurd he (by decide)
private theorem exists_1158 (he : Even 1158) : ∃ a b c d e : ℕ, 1158 = tet a + tet b + tet c + tet d + tet e :=
  ⟨0, 0, 6, 11, 16, by norm_num [tet]⟩
private theorem exists_1159 (he : Even 1159) : ∃ a b c d e : ℕ, 1159 = tet a + tet b + tet c + tet d + tet e :=
  absurd he (by decide)
private theorem exists_1160 (he : Even 1160) : ∃ a b c d e : ℕ, 1160 = tet a + tet b + tet c + tet d + tet e :=
  ⟨0, 0, 0, 4, 18, by norm_num [tet]⟩
private theorem exists_1161 (he : Even 1161) : ∃ a b c d e : ℕ, 1161 = tet a + tet b + tet c + tet d + tet e :=
  absurd he (by decide)
private theorem exists_1162 (he : Even 1162) : ∃ a b c d e : ℕ, 1162 = tet a + tet b + tet c + tet d + tet e :=
  ⟨0, 1, 1, 4, 18, by norm_num [tet]⟩
private theorem exists_1163 (he : Even 1163) : ∃ a b c d e : ℕ, 1163 = tet a + tet b + tet c + tet d + tet e :=
  absurd he (by decide)
private theorem exists_1164 (he : Even 1164) : ∃ a b c d e : ℕ, 1164 = tet a + tet b + tet c + tet d + tet e :=
  ⟨0, 0, 2, 4, 18, by norm_num [tet]⟩
private theorem exists_1165 (he : Even 1165) : ∃ a b c d e : ℕ, 1165 = tet a + tet b + tet c + tet d + tet e :=
  absurd he (by decide)
private theorem exists_1166 (he : Even 1166) : ∃ a b c d e : ℕ, 1166 = tet a + tet b + tet c + tet d + tet e :=
  ⟨0, 3, 8, 10, 16, by norm_num [tet]⟩
private theorem exists_1167 (he : Even 1167) : ∃ a b c d e : ℕ, 1167 = tet a + tet b + tet c + tet d + tet e :=
  absurd he (by decide)
private theorem exists_1168 (he : Even 1168) : ∃ a b c d e : ℕ, 1168 = tet a + tet b + tet c + tet d + tet e :=
  ⟨0, 2, 2, 4, 18, by norm_num [tet]⟩
private theorem exists_1169 (he : Even 1169) : ∃ a b c d e : ℕ, 1169 = tet a + tet b + tet c + tet d + tet e :=
  absurd he (by decide)
private theorem exists_1170 (he : Even 1170) : ∃ a b c d e : ℕ, 1170 = tet a + tet b + tet c + tet d + tet e :=
  ⟨0, 0, 3, 4, 18, by norm_num [tet]⟩
private theorem exists_1171 (he : Even 1171) : ∃ a b c d e : ℕ, 1171 = tet a + tet b + tet c + tet d + tet e :=
  absurd he (by decide)
private theorem exists_1172 (he : Even 1172) : ∃ a b c d e : ℕ, 1172 = tet a + tet b + tet c + tet d + tet e :=
  ⟨0, 5, 5, 11, 16, by norm_num [tet]⟩
private theorem exists_1173 (he : Even 1173) : ∃ a b c d e : ℕ, 1173 = tet a + tet b + tet c + tet d + tet e :=
  absurd he (by decide)
private theorem exists_1174 (he : Even 1174) : ∃ a b c d e : ℕ, 1174 = tet a + tet b + tet c + tet d + tet e :=
  ⟨0, 1, 7, 8, 17, by norm_num [tet]⟩
private theorem exists_1175 (he : Even 1175) : ∃ a b c d e : ℕ, 1175 = tet a + tet b + tet c + tet d + tet e :=
  absurd he (by decide)
private theorem exists_1176 (he : Even 1176) : ∃ a b c d e : ℕ, 1176 = tet a + tet b + tet c + tet d + tet e :=
  ⟨0, 0, 1, 5, 18, by norm_num [tet]⟩
private theorem exists_1177 (he : Even 1177) : ∃ a b c d e : ℕ, 1177 = tet a + tet b + tet c + tet d + tet e :=
  absurd he (by decide)
private theorem exists_1178 (he : Even 1178) : ∃ a b c d e : ℕ, 1178 = tet a + tet b + tet c + tet d + tet e :=
  ⟨0, 4, 6, 11, 16, by norm_num [tet]⟩
private theorem exists_1179 (he : Even 1179) : ∃ a b c d e : ℕ, 1179 = tet a + tet b + tet c + tet d + tet e :=
  absurd he (by decide)
private theorem exists_1180 (he : Even 1180) : ∃ a b c d e : ℕ, 1180 = tet a + tet b + tet c + tet d + tet e :=
  ⟨0, 0, 0, 12, 16, by norm_num [tet]⟩
private theorem exists_1181 (he : Even 1181) : ∃ a b c d e : ℕ, 1181 = tet a + tet b + tet c + tet d + tet e :=
  absurd he (by decide)
private theorem exists_1182 (he : Even 1182) : ∃ a b c d e : ℕ, 1182 = tet a + tet b + tet c + tet d + tet e :=
  ⟨0, 1, 1, 12, 16, by norm_num [tet]⟩
private theorem exists_1183 (he : Even 1183) : ∃ a b c d e : ℕ, 1183 = tet a + tet b + tet c + tet d + tet e :=
  absurd he (by decide)
private theorem exists_1184 (he : Even 1184) : ∃ a b c d e : ℕ, 1184 = tet a + tet b + tet c + tet d + tet e :=
  ⟨0, 0, 2, 12, 16, by norm_num [tet]⟩
private theorem exists_1185 (he : Even 1185) : ∃ a b c d e : ℕ, 1185 = tet a + tet b + tet c + tet d + tet e :=
  absurd he (by decide)
private theorem exists_1186 (he : Even 1186) : ∃ a b c d e : ℕ, 1186 = tet a + tet b + tet c + tet d + tet e :=
  ⟨0, 0, 7, 11, 16, by norm_num [tet]⟩
private theorem exists_1187 (he : Even 1187) : ∃ a b c d e : ℕ, 1187 = tet a + tet b + tet c + tet d + tet e :=
  absurd he (by decide)
private theorem exists_1188 (he : Even 1188) : ∃ a b c d e : ℕ, 1188 = tet a + tet b + tet c + tet d + tet e :=
  ⟨0, 2, 2, 12, 16, by norm_num [tet]⟩
private theorem exists_1189 (he : Even 1189) : ∃ a b c d e : ℕ, 1189 = tet a + tet b + tet c + tet d + tet e :=
  absurd he (by decide)
private theorem exists_1190 (he : Even 1190) : ∃ a b c d e : ℕ, 1190 = tet a + tet b + tet c + tet d + tet e :=
  ⟨0, 0, 1, 10, 17, by norm_num [tet]⟩
private theorem exists_1191 (he : Even 1191) : ∃ a b c d e : ℕ, 1191 = tet a + tet b + tet c + tet d + tet e :=
  absurd he (by decide)
private theorem exists_1192 (he : Even 1192) : ∃ a b c d e : ℕ, 1192 = tet a + tet b + tet c + tet d + tet e :=
  ⟨0, 1, 6, 13, 15, by norm_num [tet]⟩
private theorem exists_1193 (he : Even 1193) : ∃ a b c d e : ℕ, 1193 = tet a + tet b + tet c + tet d + tet e :=
  absurd he (by decide)
private theorem exists_1194 (he : Even 1194) : ∃ a b c d e : ℕ, 1194 = tet a + tet b + tet c + tet d + tet e :=
  ⟨0, 1, 2, 10, 17, by norm_num [tet]⟩
private theorem exists_1195 (he : Even 1195) : ∃ a b c d e : ℕ, 1195 = tet a + tet b + tet c + tet d + tet e :=
  absurd he (by decide)
private theorem exists_1196 (he : Even 1196) : ∃ a b c d e : ℕ, 1196 = tet a + tet b + tet c + tet d + tet e :=
  ⟨0, 0, 0, 6, 18, by norm_num [tet]⟩
private theorem exists_1197 (he : Even 1197) : ∃ a b c d e : ℕ, 1197 = tet a + tet b + tet c + tet d + tet e :=
  absurd he (by decide)
private theorem exists_1198 (he : Even 1198) : ∃ a b c d e : ℕ, 1198 = tet a + tet b + tet c + tet d + tet e :=
  ⟨0, 1, 1, 6, 18, by norm_num [tet]⟩
private theorem exists_1199 (he : Even 1199) : ∃ a b c d e : ℕ, 1199 = tet a + tet b + tet c + tet d + tet e :=
  absurd he (by decide)
private theorem exists_1200 (he : Even 1200) : ∃ a b c d e : ℕ, 1200 = tet a + tet b + tet c + tet d + tet e :=
  ⟨0, 0, 2, 6, 18, by norm_num [tet]⟩

private theorem block_1051_1075 (n : ℕ) (hlo : 1051 ≤ n) (hhi : n ≤ 1075) (h0 : Even n) :
    ∃ a b c d e : ℕ, n = tet a + tet b + tet c + tet d + tet e := by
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
private theorem block_1076_1100 (n : ℕ) (hlo : 1076 ≤ n) (hhi : n ≤ 1100) (h0 : Even n) :
    ∃ a b c d e : ℕ, n = tet a + tet b + tet c + tet d + tet e := by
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
private theorem block_1101_1125 (n : ℕ) (hlo : 1101 ≤ n) (hhi : n ≤ 1125) (h0 : Even n) :
    ∃ a b c d e : ℕ, n = tet a + tet b + tet c + tet d + tet e := by
  interval_cases n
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
private theorem block_1126_1150 (n : ℕ) (hlo : 1126 ≤ n) (hhi : n ≤ 1150) (h0 : Even n) :
    ∃ a b c d e : ℕ, n = tet a + tet b + tet c + tet d + tet e := by
  interval_cases n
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
private theorem block_1151_1175 (n : ℕ) (hlo : 1151 ≤ n) (hhi : n ≤ 1175) (h0 : Even n) :
    ∃ a b c d e : ℕ, n = tet a + tet b + tet c + tet d + tet e := by
  interval_cases n
  · exact exists_1151 h0
  · exact exists_1152 h0
  · exact exists_1153 h0
  · exact exists_1154 h0
  · exact exists_1155 h0
  · exact exists_1156 h0
  · exact exists_1157 h0
  · exact exists_1158 h0
  · exact exists_1159 h0
  · exact exists_1160 h0
  · exact exists_1161 h0
  · exact exists_1162 h0
  · exact exists_1163 h0
  · exact exists_1164 h0
  · exact exists_1165 h0
  · exact exists_1166 h0
  · exact exists_1167 h0
  · exact exists_1168 h0
  · exact exists_1169 h0
  · exact exists_1170 h0
  · exact exists_1171 h0
  · exact exists_1172 h0
  · exact exists_1173 h0
  · exact exists_1174 h0
  · exact exists_1175 h0
private theorem block_1176_1200 (n : ℕ) (hlo : 1176 ≤ n) (hhi : n ≤ 1200) (h0 : Even n) :
    ∃ a b c d e : ℕ, n = tet a + tet b + tet c + tet d + tet e := by
  interval_cases n
  · exact exists_1176 h0
  · exact exists_1177 h0
  · exact exists_1178 h0
  · exact exists_1179 h0
  · exact exists_1180 h0
  · exact exists_1181 h0
  · exact exists_1182 h0
  · exact exists_1183 h0
  · exact exists_1184 h0
  · exact exists_1185 h0
  · exact exists_1186 h0
  · exact exists_1187 h0
  · exact exists_1188 h0
  · exact exists_1189 h0
  · exact exists_1190 h0
  · exact exists_1191 h0
  · exact exists_1192 h0
  · exact exists_1193 h0
  · exact exists_1194 h0
  · exact exists_1195 h0
  · exact exists_1196 h0
  · exact exists_1197 h0
  · exact exists_1198 h0
  · exact exists_1199 h0
  · exact exists_1200 h0

private theorem of_range (n : ℕ) (hlo : 1051 ≤ n) (hN : n ≤ 1200) (h0 : Even n) :
    ∃ a b c d e : ℕ, n = tet a + tet b + tet c + tet d + tet e := by
  rcases Nat.lt_or_ge n 1076 with h1076 | h1076
  · exact block_1051_1075 n hlo (Nat.lt_succ_iff.mp h1076) h0
  rcases Nat.lt_or_ge n 1101 with h1101 | h1101
  · exact block_1076_1100 n h1076 (Nat.lt_succ_iff.mp h1101) h0
  rcases Nat.lt_or_ge n 1126 with h1126 | h1126
  · exact block_1101_1125 n h1101 (Nat.lt_succ_iff.mp h1126) h0
  rcases Nat.lt_or_ge n 1151 with h1151 | h1151
  · exact block_1126_1150 n h1126 (Nat.lt_succ_iff.mp h1151) h0
  rcases Nat.lt_or_ge n 1176 with h1176 | h1176
  · exact block_1151_1175 n h1151 (Nat.lt_succ_iff.mp h1176) h0
  exact block_1176_1200 n h1176 hN h0

def H1 : Prop := ∀ n : ℕ, 1050 < n → n ≤ 1200 → Even n → ∃ a b c d e : ℕ, n = tet a + tet b + tet c + tet d + tet e

def H2 : Prop := ∀ n : ℕ, 1200 < n → Even n → ∃ a b c d e : ℕ, n = tet a + tet b + tet c + tet d + tet e

theorem H1_holds : H1 := by
  intro n hlo hhi h0
  have hl : 1051 ≤ n := by omega
  exact of_range n hl hhi h0

theorem main : H1 → H2 → OMA.R_oeis_a282172_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 n hlo a0
  by_cases hle : n ≤ 1200
  · exact h1 n hlo hle a0
  · exact h2 n (by omega) a0

end OMA.R_oeis_a282172_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

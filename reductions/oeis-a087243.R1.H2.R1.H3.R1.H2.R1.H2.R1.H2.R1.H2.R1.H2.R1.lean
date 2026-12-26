import OMAReductions.R_oeis_a087243_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1
import Mathlib

/-! Threshold split for H2 of oeis-a087243.R1.H2.R1.H3.R1.H2.R1.H2.R1.H2.R1.H2.R1 at k = 1216 (cases in [1067, 1216]). -/

namespace OMA.R_oeis_a087243_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

private theorem exists_1067 (_h0 : ¬ (6 * 1067 + 7).Prime) : ∃ a : ℕ, (6 * a + 1).Prime ∧ (6 * (a + 1067) + 5).Prime :=
  ⟨7, by norm_num, by norm_num⟩
private theorem exists_1068 (_h0 : ¬ (6 * 1068 + 7).Prime) : ∃ a : ℕ, (6 * a + 1).Prime ∧ (6 * (a + 1068) + 5).Prime :=
  ⟨6, by norm_num, by norm_num⟩
private theorem exists_1069 (_h0 : ¬ (6 * 1069 + 7).Prime) : ∃ a : ℕ, (6 * a + 1).Prime ∧ (6 * (a + 1069) + 5).Prime :=
  ⟨5, by norm_num, by norm_num⟩
private theorem exists_1070 (_h0 : ¬ (6 * 1070 + 7).Prime) : ∃ a : ℕ, (6 * a + 1).Prime ∧ (6 * (a + 1070) + 5).Prime :=
  ⟨11, by norm_num, by norm_num⟩
private theorem exists_1071 (_h0 : ¬ (6 * 1071 + 7).Prime) : ∃ a : ℕ, (6 * a + 1).Prime ∧ (6 * (a + 1071) + 5).Prime :=
  ⟨3, by norm_num, by norm_num⟩
private theorem exists_1072 (_h0 : ¬ (6 * 1072 + 7).Prime) : ∃ a : ℕ, (6 * a + 1).Prime ∧ (6 * (a + 1072) + 5).Prime :=
  ⟨2, by norm_num, by norm_num⟩
private theorem exists_1073 (_h0 : ¬ (6 * 1073 + 7).Prime) : ∃ a : ℕ, (6 * a + 1).Prime ∧ (6 * (a + 1073) + 5).Prime :=
  ⟨1, by norm_num, by norm_num⟩
private theorem exists_1074 (_h0 : ¬ (6 * 1074 + 7).Prime) : ∃ a : ℕ, (6 * a + 1).Prime ∧ (6 * (a + 1074) + 5).Prime :=
  ⟨7, by norm_num, by norm_num⟩
private theorem exists_1075 (_h0 : ¬ (6 * 1075 + 7).Prime) : ∃ a : ℕ, (6 * a + 1).Prime ∧ (6 * (a + 1075) + 5).Prime :=
  ⟨3, by norm_num, by norm_num⟩
private theorem exists_1076 (_h0 : ¬ (6 * 1076 + 7).Prime) : ∃ a : ℕ, (6 * a + 1).Prime ∧ (6 * (a + 1076) + 5).Prime :=
  ⟨2, by norm_num, by norm_num⟩
private theorem exists_1077 (_h0 : ¬ (6 * 1077 + 7).Prime) : ∃ a : ℕ, (6 * a + 1).Prime ∧ (6 * (a + 1077) + 5).Prime :=
  ⟨1, by norm_num, by norm_num⟩
private theorem exists_1078 (_h0 : ¬ (6 * 1078 + 7).Prime) : ∃ a : ℕ, (6 * a + 1).Prime ∧ (6 * (a + 1078) + 5).Prime :=
  ⟨3, by norm_num, by norm_num⟩
private theorem exists_1079 (_h0 : ¬ (6 * 1079 + 7).Prime) : ∃ a : ℕ, (6 * a + 1).Prime ∧ (6 * (a + 1079) + 5).Prime :=
  ⟨2, by norm_num, by norm_num⟩
private theorem exists_1080 (_h0 : ¬ (6 * 1080 + 7).Prime) : ∃ a : ℕ, (6 * a + 1).Prime ∧ (6 * (a + 1080) + 5).Prime :=
  ⟨1, by norm_num, by norm_num⟩
private theorem exists_1081 (_h0 : ¬ (6 * 1081 + 7).Prime) : ∃ a : ℕ, (6 * a + 1).Prime ∧ (6 * (a + 1081) + 5).Prime :=
  ⟨5, by norm_num, by norm_num⟩
private theorem exists_1082 (_h0 : ¬ (6 * 1082 + 7).Prime) : ∃ a : ℕ, (6 * a + 1).Prime ∧ (6 * (a + 1082) + 5).Prime :=
  ⟨11, by norm_num, by norm_num⟩
private theorem exists_1083 (_h0 : ¬ (6 * 1083 + 7).Prime) : ∃ a : ℕ, (6 * a + 1).Prime ∧ (6 * (a + 1083) + 5).Prime :=
  ⟨3, by norm_num, by norm_num⟩
private theorem exists_1084 (_h0 : ¬ (6 * 1084 + 7).Prime) : ∃ a : ℕ, (6 * a + 1).Prime ∧ (6 * (a + 1084) + 5).Prime :=
  ⟨2, by norm_num, by norm_num⟩
private theorem exists_1085 (_h0 : ¬ (6 * 1085 + 7).Prime) : ∃ a : ℕ, (6 * a + 1).Prime ∧ (6 * (a + 1085) + 5).Prime :=
  ⟨1, by norm_num, by norm_num⟩
private theorem exists_1086 (_h0 : ¬ (6 * 1086 + 7).Prime) : ∃ a : ℕ, (6 * a + 1).Prime ∧ (6 * (a + 1086) + 5).Prime :=
  ⟨5, by norm_num, by norm_num⟩
private theorem exists_1087 (_h0 : ¬ (6 * 1087 + 7).Prime) : ∃ a : ℕ, (6 * a + 1).Prime ∧ (6 * (a + 1087) + 5).Prime :=
  ⟨6, by norm_num, by norm_num⟩
private theorem exists_1088 (_h0 : ¬ (6 * 1088 + 7).Prime) : ∃ a : ℕ, (6 * a + 1).Prime ∧ (6 * (a + 1088) + 5).Prime :=
  ⟨3, by norm_num, by norm_num⟩
private theorem exists_1089 (_h0 : ¬ (6 * 1089 + 7).Prime) : ∃ a : ℕ, (6 * a + 1).Prime ∧ (6 * (a + 1089) + 5).Prime :=
  ⟨2, by norm_num, by norm_num⟩
private theorem exists_1090 (_h0 : ¬ (6 * 1090 + 7).Prime) : ∃ a : ℕ, (6 * a + 1).Prime ∧ (6 * (a + 1090) + 5).Prime :=
  ⟨1, by norm_num, by norm_num⟩
private theorem exists_1091 (_h0 : ¬ (6 * 1091 + 7).Prime) : ∃ a : ℕ, (6 * a + 1).Prime ∧ (6 * (a + 1091) + 5).Prime :=
  ⟨2, by norm_num, by norm_num⟩
private theorem exists_1092 (_h0 : ¬ (6 * 1092 + 7).Prime) : ∃ a : ℕ, (6 * a + 1).Prime ∧ (6 * (a + 1092) + 5).Prime :=
  ⟨1, by norm_num, by norm_num⟩
private theorem exists_1093 (_h0 : ¬ (6 * 1093 + 7).Prime) : ∃ a : ℕ, (6 * a + 1).Prime ∧ (6 * (a + 1093) + 5).Prime :=
  ⟨1, by norm_num, by norm_num⟩
private theorem exists_1094 (_h0 : ¬ (6 * 1094 + 7).Prime) : ∃ a : ℕ, (6 * a + 1).Prime ∧ (6 * (a + 1094) + 5).Prime :=
  ⟨2, by norm_num, by norm_num⟩
private theorem exists_1095 (_h0 : ¬ (6 * 1095 + 7).Prime) : ∃ a : ℕ, (6 * a + 1).Prime ∧ (6 * (a + 1095) + 5).Prime :=
  ⟨1, by norm_num, by norm_num⟩
private theorem exists_1096 (_h0 : ¬ (6 * 1096 + 7).Prime) : ∃ a : ℕ, (6 * a + 1).Prime ∧ (6 * (a + 1096) + 5).Prime :=
  ⟨3, by norm_num, by norm_num⟩
private theorem exists_1097 (_h0 : ¬ (6 * 1097 + 7).Prime) : ∃ a : ℕ, (6 * a + 1).Prime ∧ (6 * (a + 1097) + 5).Prime :=
  ⟨2, by norm_num, by norm_num⟩
private theorem exists_1098 (_h0 : ¬ (6 * 1098 + 7).Prime) : ∃ a : ℕ, (6 * a + 1).Prime ∧ (6 * (a + 1098) + 5).Prime :=
  ⟨1, by norm_num, by norm_num⟩
private theorem exists_1099 (_h0 : ¬ (6 * 1099 + 7).Prime) : ∃ a : ℕ, (6 * a + 1).Prime ∧ (6 * (a + 1099) + 5).Prime :=
  ⟨10, by norm_num, by norm_num⟩
private theorem exists_1100 (_h0 : ¬ (6 * 1100 + 7).Prime) : ∃ a : ℕ, (6 * a + 1).Prime ∧ (6 * (a + 1100) + 5).Prime :=
  ⟨16, by norm_num, by norm_num⟩
private theorem exists_1101 (_h0 : ¬ (6 * 1101 + 7).Prime) : ∃ a : ℕ, (6 * a + 1).Prime ∧ (6 * (a + 1101) + 5).Prime :=
  ⟨7, by norm_num, by norm_num⟩
private theorem exists_1102 (_h0 : ¬ (6 * 1102 + 7).Prime) : ∃ a : ℕ, (6 * a + 1).Prime ∧ (6 * (a + 1102) + 5).Prime :=
  ⟨6, by norm_num, by norm_num⟩
private theorem exists_1103 (_h0 : ¬ (6 * 1103 + 7).Prime) : ∃ a : ℕ, (6 * a + 1).Prime ∧ (6 * (a + 1103) + 5).Prime :=
  ⟨5, by norm_num, by norm_num⟩
private theorem exists_1104 (_h0 : ¬ (6 * 1104 + 7).Prime) : ∃ a : ℕ, (6 * a + 1).Prime ∧ (6 * (a + 1104) + 5).Prime :=
  ⟨5, by norm_num, by norm_num⟩
private theorem exists_1105 (_h0 : ¬ (6 * 1105 + 7).Prime) : ∃ a : ℕ, (6 * a + 1).Prime ∧ (6 * (a + 1105) + 5).Prime :=
  ⟨3, by norm_num, by norm_num⟩
private theorem exists_1106 (_h0 : ¬ (6 * 1106 + 7).Prime) : ∃ a : ℕ, (6 * a + 1).Prime ∧ (6 * (a + 1106) + 5).Prime :=
  ⟨2, by norm_num, by norm_num⟩
private theorem exists_1107 (_h0 : ¬ (6 * 1107 + 7).Prime) : ∃ a : ℕ, (6 * a + 1).Prime ∧ (6 * (a + 1107) + 5).Prime :=
  ⟨1, by norm_num, by norm_num⟩
private theorem exists_1108 (_h0 : ¬ (6 * 1108 + 7).Prime) : ∃ a : ℕ, (6 * a + 1).Prime ∧ (6 * (a + 1108) + 5).Prime :=
  ⟨1, by norm_num, by norm_num⟩
private theorem exists_1109 (_h0 : ¬ (6 * 1109 + 7).Prime) : ∃ a : ℕ, (6 * a + 1).Prime ∧ (6 * (a + 1109) + 5).Prime :=
  ⟨5, by norm_num, by norm_num⟩
private theorem exists_1110 (_h0 : ¬ (6 * 1110 + 7).Prime) : ∃ a : ℕ, (6 * a + 1).Prime ∧ (6 * (a + 1110) + 5).Prime :=
  ⟨6, by norm_num, by norm_num⟩
private theorem exists_1111 (_h0 : ¬ (6 * 1111 + 7).Prime) : ∃ a : ℕ, (6 * a + 1).Prime ∧ (6 * (a + 1111) + 5).Prime :=
  ⟨3, by norm_num, by norm_num⟩
private theorem exists_1112 (_h0 : ¬ (6 * 1112 + 7).Prime) : ∃ a : ℕ, (6 * a + 1).Prime ∧ (6 * (a + 1112) + 5).Prime :=
  ⟨2, by norm_num, by norm_num⟩
private theorem exists_1113 (_h0 : ¬ (6 * 1113 + 7).Prime) : ∃ a : ℕ, (6 * a + 1).Prime ∧ (6 * (a + 1113) + 5).Prime :=
  ⟨1, by norm_num, by norm_num⟩
private theorem exists_1114 (_h0 : ¬ (6 * 1114 + 7).Prime) : ∃ a : ℕ, (6 * a + 1).Prime ∧ (6 * (a + 1114) + 5).Prime :=
  ⟨2, by norm_num, by norm_num⟩
private theorem exists_1115 (_h0 : ¬ (6 * 1115 + 7).Prime) : ∃ a : ℕ, (6 * a + 1).Prime ∧ (6 * (a + 1115) + 5).Prime :=
  ⟨1, by norm_num, by norm_num⟩
private theorem exists_1116 (_h0 : ¬ (6 * 1116 + 7).Prime) : ∃ a : ℕ, (6 * a + 1).Prime ∧ (6 * (a + 1116) + 5).Prime :=
  ⟨3, by norm_num, by norm_num⟩
private theorem exists_1117 (_h0 : ¬ (6 * 1117 + 7).Prime) : ∃ a : ℕ, (6 * a + 1).Prime ∧ (6 * (a + 1117) + 5).Prime :=
  ⟨2, by norm_num, by norm_num⟩
private theorem exists_1118 (_h0 : ¬ (6 * 1118 + 7).Prime) : ∃ a : ℕ, (6 * a + 1).Prime ∧ (6 * (a + 1118) + 5).Prime :=
  ⟨1, by norm_num, by norm_num⟩
private theorem exists_1119 (_h0 : ¬ (6 * 1119 + 7).Prime) : ∃ a : ℕ, (6 * a + 1).Prime ∧ (6 * (a + 1119) + 5).Prime :=
  ⟨3, by norm_num, by norm_num⟩
private theorem exists_1120 (_h0 : ¬ (6 * 1120 + 7).Prime) : ∃ a : ℕ, (6 * a + 1).Prime ∧ (6 * (a + 1120) + 5).Prime :=
  ⟨2, by norm_num, by norm_num⟩
private theorem exists_1121 (_h0 : ¬ (6 * 1121 + 7).Prime) : ∃ a : ℕ, (6 * a + 1).Prime ∧ (6 * (a + 1121) + 5).Prime :=
  ⟨1, by norm_num, by norm_num⟩
private theorem exists_1122 (_h0 : ¬ (6 * 1122 + 7).Prime) : ∃ a : ℕ, (6 * a + 1).Prime ∧ (6 * (a + 1122) + 5).Prime :=
  ⟨7, by norm_num, by norm_num⟩
private theorem exists_1123 (_h0 : ¬ (6 * 1123 + 7).Prime) : ∃ a : ℕ, (6 * a + 1).Prime ∧ (6 * (a + 1123) + 5).Prime :=
  ⟨3, by norm_num, by norm_num⟩
private theorem exists_1124 (_h0 : ¬ (6 * 1124 + 7).Prime) : ∃ a : ℕ, (6 * a + 1).Prime ∧ (6 * (a + 1124) + 5).Prime :=
  ⟨2, by norm_num, by norm_num⟩
private theorem exists_1125 (_h0 : ¬ (6 * 1125 + 7).Prime) : ∃ a : ℕ, (6 * a + 1).Prime ∧ (6 * (a + 1125) + 5).Prime :=
  ⟨1, by norm_num, by norm_num⟩
private theorem exists_1126 (_h0 : ¬ (6 * 1126 + 7).Prime) : ∃ a : ℕ, (6 * a + 1).Prime ∧ (6 * (a + 1126) + 5).Prime :=
  ⟨3, by norm_num, by norm_num⟩
private theorem exists_1127 (_h0 : ¬ (6 * 1127 + 7).Prime) : ∃ a : ℕ, (6 * a + 1).Prime ∧ (6 * (a + 1127) + 5).Prime :=
  ⟨2, by norm_num, by norm_num⟩
private theorem exists_1128 (_h0 : ¬ (6 * 1128 + 7).Prime) : ∃ a : ℕ, (6 * a + 1).Prime ∧ (6 * (a + 1128) + 5).Prime :=
  ⟨1, by norm_num, by norm_num⟩
private theorem exists_1129 (_h0 : ¬ (6 * 1129 + 7).Prime) : ∃ a : ℕ, (6 * a + 1).Prime ∧ (6 * (a + 1129) + 5).Prime :=
  ⟨2, by norm_num, by norm_num⟩
private theorem exists_1130 (_h0 : ¬ (6 * 1130 + 7).Prime) : ∃ a : ℕ, (6 * a + 1).Prime ∧ (6 * (a + 1130) + 5).Prime :=
  ⟨1, by norm_num, by norm_num⟩
private theorem exists_1131 (_h0 : ¬ (6 * 1131 + 7).Prime) : ∃ a : ℕ, (6 * a + 1).Prime ∧ (6 * (a + 1131) + 5).Prime :=
  ⟨2, by norm_num, by norm_num⟩
private theorem exists_1132 (_h0 : ¬ (6 * 1132 + 7).Prime) : ∃ a : ℕ, (6 * a + 1).Prime ∧ (6 * (a + 1132) + 5).Prime :=
  ⟨1, by norm_num, by norm_num⟩
private theorem exists_1133 (_h0 : ¬ (6 * 1133 + 7).Prime) : ∃ a : ℕ, (6 * a + 1).Prime ∧ (6 * (a + 1133) + 5).Prime :=
  ⟨5, by norm_num, by norm_num⟩
private theorem exists_1134 (_h0 : ¬ (6 * 1134 + 7).Prime) : ∃ a : ℕ, (6 * a + 1).Prime ∧ (6 * (a + 1134) + 5).Prime :=
  ⟨3, by norm_num, by norm_num⟩
private theorem exists_1135 (_h0 : ¬ (6 * 1135 + 7).Prime) : ∃ a : ℕ, (6 * a + 1).Prime ∧ (6 * (a + 1135) + 5).Prime :=
  ⟨2, by norm_num, by norm_num⟩
private theorem exists_1136 (_h0 : ¬ (6 * 1136 + 7).Prime) : ∃ a : ℕ, (6 * a + 1).Prime ∧ (6 * (a + 1136) + 5).Prime :=
  ⟨1, by norm_num, by norm_num⟩
private theorem exists_1137 (_h0 : ¬ (6 * 1137 + 7).Prime) : ∃ a : ℕ, (6 * a + 1).Prime ∧ (6 * (a + 1137) + 5).Prime :=
  ⟨1, by norm_num, by norm_num⟩
private theorem exists_1138 (_h0 : ¬ (6 * 1138 + 7).Prime) : ∃ a : ℕ, (6 * a + 1).Prime ∧ (6 * (a + 1138) + 5).Prime :=
  ⟨5, by norm_num, by norm_num⟩
private theorem exists_1139 (_h0 : ¬ (6 * 1139 + 7).Prime) : ∃ a : ℕ, (6 * a + 1).Prime ∧ (6 * (a + 1139) + 5).Prime :=
  ⟨3, by norm_num, by norm_num⟩
private theorem exists_1140 (_h0 : ¬ (6 * 1140 + 7).Prime) : ∃ a : ℕ, (6 * a + 1).Prime ∧ (6 * (a + 1140) + 5).Prime :=
  ⟨2, by norm_num, by norm_num⟩
private theorem exists_1141 (_h0 : ¬ (6 * 1141 + 7).Prime) : ∃ a : ℕ, (6 * a + 1).Prime ∧ (6 * (a + 1141) + 5).Prime :=
  ⟨1, by norm_num, by norm_num⟩
private theorem exists_1142 (_h0 : ¬ (6 * 1142 + 7).Prime) : ∃ a : ℕ, (6 * a + 1).Prime ∧ (6 * (a + 1142) + 5).Prime :=
  ⟨1, by norm_num, by norm_num⟩
private theorem exists_1143 (_h0 : ¬ (6 * 1143 + 7).Prime) : ∃ a : ℕ, (6 * a + 1).Prime ∧ (6 * (a + 1143) + 5).Prime :=
  ⟨1, by norm_num, by norm_num⟩
private theorem exists_1144 (_h0 : ¬ (6 * 1144 + 7).Prime) : ∃ a : ℕ, (6 * a + 1).Prime ∧ (6 * (a + 1144) + 5).Prime :=
  ⟨5, by norm_num, by norm_num⟩
private theorem exists_1145 (_h0 : ¬ (6 * 1145 + 7).Prime) : ∃ a : ℕ, (6 * a + 1).Prime ∧ (6 * (a + 1145) + 5).Prime :=
  ⟨6, by norm_num, by norm_num⟩
private theorem exists_1146 (_h0 : ¬ (6 * 1146 + 7).Prime) : ∃ a : ℕ, (6 * a + 1).Prime ∧ (6 * (a + 1146) + 5).Prime :=
  ⟨3, by norm_num, by norm_num⟩
private theorem exists_1147 (_h0 : ¬ (6 * 1147 + 7).Prime) : ∃ a : ℕ, (6 * a + 1).Prime ∧ (6 * (a + 1147) + 5).Prime :=
  ⟨2, by norm_num, by norm_num⟩
private theorem exists_1148 (_h0 : ¬ (6 * 1148 + 7).Prime) : ∃ a : ℕ, (6 * a + 1).Prime ∧ (6 * (a + 1148) + 5).Prime :=
  ⟨1, by norm_num, by norm_num⟩
private theorem exists_1149 (_h0 : ¬ (6 * 1149 + 7).Prime) : ∃ a : ℕ, (6 * a + 1).Prime ∧ (6 * (a + 1149) + 5).Prime :=
  ⟨2, by norm_num, by norm_num⟩
private theorem exists_1150 (_h0 : ¬ (6 * 1150 + 7).Prime) : ∃ a : ℕ, (6 * a + 1).Prime ∧ (6 * (a + 1150) + 5).Prime :=
  ⟨1, by norm_num, by norm_num⟩
private theorem exists_1151 (_h0 : ¬ (6 * 1151 + 7).Prime) : ∃ a : ℕ, (6 * a + 1).Prime ∧ (6 * (a + 1151) + 5).Prime :=
  ⟨1, by norm_num, by norm_num⟩
private theorem exists_1152 (_h0 : ¬ (6 * 1152 + 7).Prime) : ∃ a : ℕ, (6 * a + 1).Prime ∧ (6 * (a + 1152) + 5).Prime :=
  ⟨5, by norm_num, by norm_num⟩
private theorem exists_1153 (_h0 : ¬ (6 * 1153 + 7).Prime) : ∃ a : ℕ, (6 * a + 1).Prime ∧ (6 * (a + 1153) + 5).Prime :=
  ⟨6, by norm_num, by norm_num⟩
private theorem exists_1154 (_h0 : ¬ (6 * 1154 + 7).Prime) : ∃ a : ℕ, (6 * a + 1).Prime ∧ (6 * (a + 1154) + 5).Prime :=
  ⟨3, by norm_num, by norm_num⟩
private theorem exists_1155 (_h0 : ¬ (6 * 1155 + 7).Prime) : ∃ a : ℕ, (6 * a + 1).Prime ∧ (6 * (a + 1155) + 5).Prime :=
  ⟨2, by norm_num, by norm_num⟩
private theorem exists_1156 (_h0 : ¬ (6 * 1156 + 7).Prime) : ∃ a : ℕ, (6 * a + 1).Prime ∧ (6 * (a + 1156) + 5).Prime :=
  ⟨1, by norm_num, by norm_num⟩
private theorem exists_1157 (_h0 : ¬ (6 * 1157 + 7).Prime) : ∃ a : ℕ, (6 * a + 1).Prime ∧ (6 * (a + 1157) + 5).Prime :=
  ⟨2, by norm_num, by norm_num⟩
private theorem exists_1158 (_h0 : ¬ (6 * 1158 + 7).Prime) : ∃ a : ℕ, (6 * a + 1).Prime ∧ (6 * (a + 1158) + 5).Prime :=
  ⟨1, by norm_num, by norm_num⟩
private theorem exists_1159 (_h0 : ¬ (6 * 1159 + 7).Prime) : ∃ a : ℕ, (6 * a + 1).Prime ∧ (6 * (a + 1159) + 5).Prime :=
  ⟨2, by norm_num, by norm_num⟩
private theorem exists_1160 (_h0 : ¬ (6 * 1160 + 7).Prime) : ∃ a : ℕ, (6 * a + 1).Prime ∧ (6 * (a + 1160) + 5).Prime :=
  ⟨1, by norm_num, by norm_num⟩
private theorem exists_1161 (_h0 : ¬ (6 * 1161 + 7).Prime) : ∃ a : ℕ, (6 * a + 1).Prime ∧ (6 * (a + 1161) + 5).Prime :=
  ⟨1, by norm_num, by norm_num⟩
private theorem exists_1162 (_h0 : ¬ (6 * 1162 + 7).Prime) : ∃ a : ℕ, (6 * a + 1).Prime ∧ (6 * (a + 1162) + 5).Prime :=
  ⟨1, by norm_num, by norm_num⟩
private theorem exists_1163 (_h0 : ¬ (6 * 1163 + 7).Prime) : ∃ a : ℕ, (6 * a + 1).Prime ∧ (6 * (a + 1163) + 5).Prime :=
  ⟨3, by norm_num, by norm_num⟩
private theorem exists_1164 (_h0 : ¬ (6 * 1164 + 7).Prime) : ∃ a : ℕ, (6 * a + 1).Prime ∧ (6 * (a + 1164) + 5).Prime :=
  ⟨2, by norm_num, by norm_num⟩
private theorem exists_1165 (_h0 : ¬ (6 * 1165 + 7).Prime) : ∃ a : ℕ, (6 * a + 1).Prime ∧ (6 * (a + 1165) + 5).Prime :=
  ⟨1, by norm_num, by norm_num⟩
private theorem exists_1166 (_h0 : ¬ (6 * 1166 + 7).Prime) : ∃ a : ℕ, (6 * a + 1).Prime ∧ (6 * (a + 1166) + 5).Prime :=
  ⟨2, by norm_num, by norm_num⟩
private theorem exists_1167 (_h0 : ¬ (6 * 1167 + 7).Prime) : ∃ a : ℕ, (6 * a + 1).Prime ∧ (6 * (a + 1167) + 5).Prime :=
  ⟨1, by norm_num, by norm_num⟩
private theorem exists_1168 (_h0 : ¬ (6 * 1168 + 7).Prime) : ∃ a : ℕ, (6 * a + 1).Prime ∧ (6 * (a + 1168) + 5).Prime :=
  ⟨1, by norm_num, by norm_num⟩
private theorem exists_1169 (_h0 : ¬ (6 * 1169 + 7).Prime) : ∃ a : ℕ, (6 * a + 1).Prime ∧ (6 * (a + 1169) + 5).Prime :=
  ⟨10, by norm_num, by norm_num⟩
private theorem exists_1170 (_h0 : ¬ (6 * 1170 + 7).Prime) : ∃ a : ℕ, (6 * a + 1).Prime ∧ (6 * (a + 1170) + 5).Prime :=
  ⟨3, by norm_num, by norm_num⟩
private theorem exists_1171 (_h0 : ¬ (6 * 1171 + 7).Prime) : ∃ a : ℕ, (6 * a + 1).Prime ∧ (6 * (a + 1171) + 5).Prime :=
  ⟨2, by norm_num, by norm_num⟩
private theorem exists_1172 (_h0 : ¬ (6 * 1172 + 7).Prime) : ∃ a : ℕ, (6 * a + 1).Prime ∧ (6 * (a + 1172) + 5).Prime :=
  ⟨1, by norm_num, by norm_num⟩
private theorem exists_1173 (_h0 : ¬ (6 * 1173 + 7).Prime) : ∃ a : ℕ, (6 * a + 1).Prime ∧ (6 * (a + 1173) + 5).Prime :=
  ⟨6, by norm_num, by norm_num⟩
private theorem exists_1174 (_h0 : ¬ (6 * 1174 + 7).Prime) : ∃ a : ℕ, (6 * a + 1).Prime ∧ (6 * (a + 1174) + 5).Prime :=
  ⟨5, by norm_num, by norm_num⟩
private theorem exists_1175 (_h0 : ¬ (6 * 1175 + 7).Prime) : ∃ a : ℕ, (6 * a + 1).Prime ∧ (6 * (a + 1175) + 5).Prime :=
  ⟨11, by norm_num, by norm_num⟩
private theorem exists_1176 (_h0 : ¬ (6 * 1176 + 7).Prime) : ∃ a : ℕ, (6 * a + 1).Prime ∧ (6 * (a + 1176) + 5).Prime :=
  ⟨3, by norm_num, by norm_num⟩
private theorem exists_1177 (_h0 : ¬ (6 * 1177 + 7).Prime) : ∃ a : ℕ, (6 * a + 1).Prime ∧ (6 * (a + 1177) + 5).Prime :=
  ⟨2, by norm_num, by norm_num⟩
private theorem exists_1178 (_h0 : ¬ (6 * 1178 + 7).Prime) : ∃ a : ℕ, (6 * a + 1).Prime ∧ (6 * (a + 1178) + 5).Prime :=
  ⟨1, by norm_num, by norm_num⟩
private theorem exists_1179 (_h0 : ¬ (6 * 1179 + 7).Prime) : ∃ a : ℕ, (6 * a + 1).Prime ∧ (6 * (a + 1179) + 5).Prime :=
  ⟨5, by norm_num, by norm_num⟩
private theorem exists_1180 (_h0 : ¬ (6 * 1180 + 7).Prime) : ∃ a : ℕ, (6 * a + 1).Prime ∧ (6 * (a + 1180) + 5).Prime :=
  ⟨3, by norm_num, by norm_num⟩
private theorem exists_1181 (_h0 : ¬ (6 * 1181 + 7).Prime) : ∃ a : ℕ, (6 * a + 1).Prime ∧ (6 * (a + 1181) + 5).Prime :=
  ⟨2, by norm_num, by norm_num⟩
private theorem exists_1182 (_h0 : ¬ (6 * 1182 + 7).Prime) : ∃ a : ℕ, (6 * a + 1).Prime ∧ (6 * (a + 1182) + 5).Prime :=
  ⟨1, by norm_num, by norm_num⟩
private theorem exists_1183 (_h0 : ¬ (6 * 1183 + 7).Prime) : ∃ a : ℕ, (6 * a + 1).Prime ∧ (6 * (a + 1183) + 5).Prime :=
  ⟨1, by norm_num, by norm_num⟩
private theorem exists_1184 (_h0 : ¬ (6 * 1184 + 7).Prime) : ∃ a : ℕ, (6 * a + 1).Prime ∧ (6 * (a + 1184) + 5).Prime :=
  ⟨2, by norm_num, by norm_num⟩
private theorem exists_1185 (_h0 : ¬ (6 * 1185 + 7).Prime) : ∃ a : ℕ, (6 * a + 1).Prime ∧ (6 * (a + 1185) + 5).Prime :=
  ⟨1, by norm_num, by norm_num⟩
private theorem exists_1186 (_h0 : ¬ (6 * 1186 + 7).Prime) : ∃ a : ℕ, (6 * a + 1).Prime ∧ (6 * (a + 1186) + 5).Prime :=
  ⟨1, by norm_num, by norm_num⟩
private theorem exists_1187 (_h0 : ¬ (6 * 1187 + 7).Prime) : ∃ a : ℕ, (6 * a + 1).Prime ∧ (6 * (a + 1187) + 5).Prime :=
  ⟨10, by norm_num, by norm_num⟩
private theorem exists_1188 (_h0 : ¬ (6 * 1188 + 7).Prime) : ∃ a : ℕ, (6 * a + 1).Prime ∧ (6 * (a + 1188) + 5).Prime :=
  ⟨3, by norm_num, by norm_num⟩
private theorem exists_1189 (_h0 : ¬ (6 * 1189 + 7).Prime) : ∃ a : ℕ, (6 * a + 1).Prime ∧ (6 * (a + 1189) + 5).Prime :=
  ⟨2, by norm_num, by norm_num⟩
private theorem exists_1190 (_h0 : ¬ (6 * 1190 + 7).Prime) : ∃ a : ℕ, (6 * a + 1).Prime ∧ (6 * (a + 1190) + 5).Prime :=
  ⟨1, by norm_num, by norm_num⟩
private theorem exists_1191 (_h0 : ¬ (6 * 1191 + 7).Prime) : ∃ a : ℕ, (6 * a + 1).Prime ∧ (6 * (a + 1191) + 5).Prime :=
  ⟨6, by norm_num, by norm_num⟩
private theorem exists_1192 (_h0 : ¬ (6 * 1192 + 7).Prime) : ∃ a : ℕ, (6 * a + 1).Prime ∧ (6 * (a + 1192) + 5).Prime :=
  ⟨5, by norm_num, by norm_num⟩
private theorem exists_1193 (_h0 : ¬ (6 * 1193 + 7).Prime) : ∃ a : ℕ, (6 * a + 1).Prime ∧ (6 * (a + 1193) + 5).Prime :=
  ⟨5, by norm_num, by norm_num⟩
private theorem exists_1194 (_h0 : ¬ (6 * 1194 + 7).Prime) : ∃ a : ℕ, (6 * a + 1).Prime ∧ (6 * (a + 1194) + 5).Prime :=
  ⟨3, by norm_num, by norm_num⟩
private theorem exists_1195 (_h0 : ¬ (6 * 1195 + 7).Prime) : ∃ a : ℕ, (6 * a + 1).Prime ∧ (6 * (a + 1195) + 5).Prime :=
  ⟨2, by norm_num, by norm_num⟩
private theorem exists_1196 (_h0 : ¬ (6 * 1196 + 7).Prime) : ∃ a : ℕ, (6 * a + 1).Prime ∧ (6 * (a + 1196) + 5).Prime :=
  ⟨1, by norm_num, by norm_num⟩
private theorem exists_1197 (_h0 : ¬ (6 * 1197 + 7).Prime) : ∃ a : ℕ, (6 * a + 1).Prime ∧ (6 * (a + 1197) + 5).Prime :=
  ⟨1, by norm_num, by norm_num⟩
private theorem exists_1198 (_h0 : ¬ (6 * 1198 + 7).Prime) : ∃ a : ℕ, (6 * a + 1).Prime ∧ (6 * (a + 1198) + 5).Prime :=
  ⟨3, by norm_num, by norm_num⟩
private theorem exists_1199 (_h0 : ¬ (6 * 1199 + 7).Prime) : ∃ a : ℕ, (6 * a + 1).Prime ∧ (6 * (a + 1199) + 5).Prime :=
  ⟨2, by norm_num, by norm_num⟩
private theorem exists_1200 (_h0 : ¬ (6 * 1200 + 7).Prime) : ∃ a : ℕ, (6 * a + 1).Prime ∧ (6 * (a + 1200) + 5).Prime :=
  ⟨1, by norm_num, by norm_num⟩
private theorem exists_1201 (_h0 : ¬ (6 * 1201 + 7).Prime) : ∃ a : ℕ, (6 * a + 1).Prime ∧ (6 * (a + 1201) + 5).Prime :=
  ⟨3, by norm_num, by norm_num⟩
private theorem exists_1202 (_h0 : ¬ (6 * 1202 + 7).Prime) : ∃ a : ℕ, (6 * a + 1).Prime ∧ (6 * (a + 1202) + 5).Prime :=
  ⟨2, by norm_num, by norm_num⟩
private theorem exists_1203 (_h0 : ¬ (6 * 1203 + 7).Prime) : ∃ a : ℕ, (6 * a + 1).Prime ∧ (6 * (a + 1203) + 5).Prime :=
  ⟨1, by norm_num, by norm_num⟩
private theorem exists_1204 (_h0 : ¬ (6 * 1204 + 7).Prime) : ∃ a : ℕ, (6 * a + 1).Prime ∧ (6 * (a + 1204) + 5).Prime :=
  ⟨3, by norm_num, by norm_num⟩
private theorem exists_1205 (_h0 : ¬ (6 * 1205 + 7).Prime) : ∃ a : ℕ, (6 * a + 1).Prime ∧ (6 * (a + 1205) + 5).Prime :=
  ⟨2, by norm_num, by norm_num⟩
private theorem exists_1206 (_h0 : ¬ (6 * 1206 + 7).Prime) : ∃ a : ℕ, (6 * a + 1).Prime ∧ (6 * (a + 1206) + 5).Prime :=
  ⟨1, by norm_num, by norm_num⟩
private theorem exists_1207 (_h0 : ¬ (6 * 1207 + 7).Prime) : ∃ a : ℕ, (6 * a + 1).Prime ∧ (6 * (a + 1207) + 5).Prime :=
  ⟨1, by norm_num, by norm_num⟩
private theorem exists_1208 (_h0 : ¬ (6 * 1208 + 7).Prime) : ∃ a : ℕ, (6 * a + 1).Prime ∧ (6 * (a + 1208) + 5).Prime :=
  ⟨5, by norm_num, by norm_num⟩
private theorem exists_1209 (_h0 : ¬ (6 * 1209 + 7).Prime) : ∃ a : ℕ, (6 * a + 1).Prime ∧ (6 * (a + 1209) + 5).Prime :=
  ⟨12, by norm_num, by norm_num⟩
private theorem exists_1210 (_h0 : ¬ (6 * 1210 + 7).Prime) : ∃ a : ℕ, (6 * a + 1).Prime ∧ (6 * (a + 1210) + 5).Prime :=
  ⟨3, by norm_num, by norm_num⟩
private theorem exists_1211 (_h0 : ¬ (6 * 1211 + 7).Prime) : ∃ a : ℕ, (6 * a + 1).Prime ∧ (6 * (a + 1211) + 5).Prime :=
  ⟨2, by norm_num, by norm_num⟩
private theorem exists_1212 (_h0 : ¬ (6 * 1212 + 7).Prime) : ∃ a : ℕ, (6 * a + 1).Prime ∧ (6 * (a + 1212) + 5).Prime :=
  ⟨1, by norm_num, by norm_num⟩
private theorem exists_1213 (_h0 : ¬ (6 * 1213 + 7).Prime) : ∃ a : ℕ, (6 * a + 1).Prime ∧ (6 * (a + 1213) + 5).Prime :=
  ⟨11, by norm_num, by norm_num⟩
private theorem exists_1214 (_h0 : ¬ (6 * 1214 + 7).Prime) : ∃ a : ℕ, (6 * a + 1).Prime ∧ (6 * (a + 1214) + 5).Prime :=
  ⟨3, by norm_num, by norm_num⟩
private theorem exists_1215 (_h0 : ¬ (6 * 1215 + 7).Prime) : ∃ a : ℕ, (6 * a + 1).Prime ∧ (6 * (a + 1215) + 5).Prime :=
  ⟨2, by norm_num, by norm_num⟩
private theorem exists_1216 (_h0 : ¬ (6 * 1216 + 7).Prime) : ∃ a : ℕ, (6 * a + 1).Prime ∧ (6 * (a + 1216) + 5).Prime :=
  ⟨1, by norm_num, by norm_num⟩

private theorem block_1067_1091 (k : ℕ) (hlo : 1067 ≤ k) (hhi : k ≤ 1091) (h0 : ¬ (6 * k + 7).Prime) :
    ∃ a : ℕ, (6 * a + 1).Prime ∧ (6 * (a + k) + 5).Prime := by
  interval_cases k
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
private theorem block_1092_1116 (k : ℕ) (hlo : 1092 ≤ k) (hhi : k ≤ 1116) (h0 : ¬ (6 * k + 7).Prime) :
    ∃ a : ℕ, (6 * a + 1).Prime ∧ (6 * (a + k) + 5).Prime := by
  interval_cases k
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
private theorem block_1117_1141 (k : ℕ) (hlo : 1117 ≤ k) (hhi : k ≤ 1141) (h0 : ¬ (6 * k + 7).Prime) :
    ∃ a : ℕ, (6 * a + 1).Prime ∧ (6 * (a + k) + 5).Prime := by
  interval_cases k
  · exact exists_1117 h0
  · exact exists_1118 h0
  · exact exists_1119 h0
  · exact exists_1120 h0
  · exact exists_1121 h0
  · exact exists_1122 h0
  · exact exists_1123 h0
  · exact exists_1124 h0
  · exact exists_1125 h0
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
private theorem block_1142_1166 (k : ℕ) (hlo : 1142 ≤ k) (hhi : k ≤ 1166) (h0 : ¬ (6 * k + 7).Prime) :
    ∃ a : ℕ, (6 * a + 1).Prime ∧ (6 * (a + k) + 5).Prime := by
  interval_cases k
  · exact exists_1142 h0
  · exact exists_1143 h0
  · exact exists_1144 h0
  · exact exists_1145 h0
  · exact exists_1146 h0
  · exact exists_1147 h0
  · exact exists_1148 h0
  · exact exists_1149 h0
  · exact exists_1150 h0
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
private theorem block_1167_1191 (k : ℕ) (hlo : 1167 ≤ k) (hhi : k ≤ 1191) (h0 : ¬ (6 * k + 7).Prime) :
    ∃ a : ℕ, (6 * a + 1).Prime ∧ (6 * (a + k) + 5).Prime := by
  interval_cases k
  · exact exists_1167 h0
  · exact exists_1168 h0
  · exact exists_1169 h0
  · exact exists_1170 h0
  · exact exists_1171 h0
  · exact exists_1172 h0
  · exact exists_1173 h0
  · exact exists_1174 h0
  · exact exists_1175 h0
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
private theorem block_1192_1216 (k : ℕ) (hlo : 1192 ≤ k) (hhi : k ≤ 1216) (h0 : ¬ (6 * k + 7).Prime) :
    ∃ a : ℕ, (6 * a + 1).Prime ∧ (6 * (a + k) + 5).Prime := by
  interval_cases k
  · exact exists_1192 h0
  · exact exists_1193 h0
  · exact exists_1194 h0
  · exact exists_1195 h0
  · exact exists_1196 h0
  · exact exists_1197 h0
  · exact exists_1198 h0
  · exact exists_1199 h0
  · exact exists_1200 h0
  · exact exists_1201 h0
  · exact exists_1202 h0
  · exact exists_1203 h0
  · exact exists_1204 h0
  · exact exists_1205 h0
  · exact exists_1206 h0
  · exact exists_1207 h0
  · exact exists_1208 h0
  · exact exists_1209 h0
  · exact exists_1210 h0
  · exact exists_1211 h0
  · exact exists_1212 h0
  · exact exists_1213 h0
  · exact exists_1214 h0
  · exact exists_1215 h0
  · exact exists_1216 h0

private theorem of_range (k : ℕ) (hlo : 1067 ≤ k) (hN : k ≤ 1216) (h0 : ¬ (6 * k + 7).Prime) :
    ∃ a : ℕ, (6 * a + 1).Prime ∧ (6 * (a + k) + 5).Prime := by
  rcases Nat.lt_or_ge k 1092 with h1092 | h1092
  · exact block_1067_1091 k hlo (Nat.lt_succ_iff.mp h1092) h0
  rcases Nat.lt_or_ge k 1117 with h1117 | h1117
  · exact block_1092_1116 k h1092 (Nat.lt_succ_iff.mp h1117) h0
  rcases Nat.lt_or_ge k 1142 with h1142 | h1142
  · exact block_1117_1141 k h1117 (Nat.lt_succ_iff.mp h1142) h0
  rcases Nat.lt_or_ge k 1167 with h1167 | h1167
  · exact block_1142_1166 k h1142 (Nat.lt_succ_iff.mp h1167) h0
  rcases Nat.lt_or_ge k 1192 with h1192 | h1192
  · exact block_1167_1191 k h1167 (Nat.lt_succ_iff.mp h1192) h0
  exact block_1192_1216 k h1192 hN h0

def H1 : Prop := ∀ k : ℕ, 1066 < k → k ≤ 1216 → ¬ (6 * k + 7).Prime → ∃ a : ℕ, (6 * a + 1).Prime ∧ (6 * (a + k) + 5).Prime

def H2 : Prop := ∀ k : ℕ, 1216 < k → ¬ (6 * k + 7).Prime → ∃ a : ℕ, (6 * a + 1).Prime ∧ (6 * (a + k) + 5).Prime

theorem H1_holds : H1 := by
  intro k hlo hhi h0
  have hl : 1067 ≤ k := by omega
  exact of_range k hl hhi h0

theorem main : H1 → H2 → OMA.R_oeis_a087243_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 k hlo a0
  by_cases hle : k ≤ 1216
  · exact h1 k hlo hle a0
  · exact h2 k (by omega) a0

end OMA.R_oeis_a087243_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

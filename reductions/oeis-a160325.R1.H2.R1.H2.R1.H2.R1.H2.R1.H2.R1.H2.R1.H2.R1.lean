import OMAReductions.R_oeis_a160325_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
import Mathlib

/-! Threshold split for H2 of oeis-a160325.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1 at n = 1250 (cases in [1101, 1250]). -/

namespace OMA.R_oeis_a160325_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

private theorem exists_1101 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 1101 :=
  ⟨0, 5, 26, by norm_num⟩
private theorem exists_1102 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 1102 :=
  ⟨1, 5, 26, by norm_num⟩
private theorem exists_1103 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 1103 :=
  ⟨7, 16, 6, by norm_num⟩
private theorem exists_1104 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 1104 :=
  ⟨2, 5, 26, by norm_num⟩
private theorem exists_1105 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 1105 :=
  ⟨6, 1, 27, by norm_num⟩
private theorem exists_1106 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 1106 :=
  ⟨0, 9, 23, by norm_num⟩
private theorem exists_1107 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 1107 :=
  ⟨1, 9, 23, by norm_num⟩
private theorem exists_1108 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 1108 :=
  ⟨0, 8, 24, by norm_num⟩
private theorem exists_1109 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 1109 :=
  ⟨1, 8, 24, by norm_num⟩
private theorem exists_1110 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 1110 :=
  ⟨0, 15, 12, by norm_num⟩
private theorem exists_1111 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 1111 :=
  ⟨1, 15, 12, by norm_num⟩
private theorem exists_1112 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 1112 :=
  ⟨3, 9, 23, by norm_num⟩
private theorem exists_1113 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 1113 :=
  ⟨2, 15, 12, by norm_num⟩
private theorem exists_1114 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 1114 :=
  ⟨0, 14, 15, by norm_num⟩
private theorem exists_1115 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 1115 :=
  ⟨0, 10, 22, by norm_num⟩
private theorem exists_1116 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 1116 :=
  ⟨0, 3, 27, by norm_num⟩
private theorem exists_1117 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 1117 :=
  ⟨1, 3, 27, by norm_num⟩
private theorem exists_1118 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 1118 :=
  ⟨2, 10, 22, by norm_num⟩
private theorem exists_1119 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 1119 :=
  ⟨2, 3, 27, by norm_num⟩
private theorem exists_1120 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 1120 :=
  ⟨3, 14, 15, by norm_num⟩
private theorem exists_1121 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 1121 :=
  ⟨0, 7, 25, by norm_num⟩
private theorem exists_1122 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 1122 :=
  ⟨1, 7, 25, by norm_num⟩
private theorem exists_1123 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 1123 :=
  ⟨5, 8, 24, by norm_num⟩
private theorem exists_1124 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 1124 :=
  ⟨2, 7, 25, by norm_num⟩
private theorem exists_1125 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 1125 :=
  ⟨4, 10, 22, by norm_num⟩
private theorem exists_1126 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 1126 :=
  ⟨4, 3, 27, by norm_num⟩
private theorem exists_1127 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 1127 :=
  ⟨3, 7, 25, by norm_num⟩
private theorem exists_1128 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 1128 :=
  ⟨13, 3, 26, by norm_num⟩
private theorem exists_1129 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 1129 :=
  ⟨5, 14, 15, by norm_num⟩
private theorem exists_1130 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 1130 :=
  ⟨5, 10, 22, by norm_num⟩
private theorem exists_1131 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 1131 :=
  ⟨4, 7, 25, by norm_num⟩
private theorem exists_1132 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 1132 :=
  ⟨8, 2, 27, by norm_num⟩
private theorem exists_1133 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 1133 :=
  ⟨20, 13, 13, by norm_num⟩
private theorem exists_1134 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 1134 :=
  ⟨7, 9, 23, by norm_num⟩
private theorem exists_1135 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 1135 :=
  ⟨0, 11, 21, by norm_num⟩
private theorem exists_1136 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 1136 :=
  ⟨1, 11, 21, by norm_num⟩
private theorem exists_1137 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 1137 :=
  ⟨6, 3, 27, by norm_num⟩
private theorem exists_1138 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 1138 :=
  ⟨2, 11, 21, by norm_num⟩
private theorem exists_1139 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 1139 :=
  ⟨9, 16, 7, by norm_num⟩
private theorem exists_1140 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 1140 :=
  ⟨11, 11, 20, by norm_num⟩
private theorem exists_1141 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 1141 :=
  ⟨0, 16, 9, by norm_num⟩
private theorem exists_1142 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 1142 :=
  ⟨1, 16, 9, by norm_num⟩
private theorem exists_1143 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 1143 :=
  ⟨7, 10, 22, by norm_num⟩
private theorem exists_1144 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 1144 :=
  ⟨0, 4, 27, by norm_num⟩
private theorem exists_1145 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 1145 :=
  ⟨0, 6, 26, by norm_num⟩
private theorem exists_1146 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 1146 :=
  ⟨1, 6, 26, by norm_num⟩
private theorem exists_1147 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 1147 :=
  ⟨0, 15, 13, by norm_num⟩
private theorem exists_1148 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 1148 :=
  ⟨1, 15, 13, by norm_num⟩
private theorem exists_1149 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 1149 :=
  ⟨7, 7, 25, by norm_num⟩
private theorem exists_1150 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 1150 :=
  ⟨2, 15, 13, by norm_num⟩
private theorem exists_1151 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 1151 :=
  ⟨3, 6, 26, by norm_num⟩
private theorem exists_1152 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 1152 :=
  ⟨8, 3, 27, by norm_num⟩
private theorem exists_1153 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 1153 :=
  ⟨0, 13, 18, by norm_num⟩
private theorem exists_1154 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 1154 :=
  ⟨1, 13, 18, by norm_num⟩
private theorem exists_1155 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 1155 :=
  ⟨4, 6, 26, by norm_num⟩
private theorem exists_1156 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 1156 :=
  ⟨0, 17, 0, by norm_num⟩
private theorem exists_1157 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 1157 :=
  ⟨0, 17, 1, by norm_num⟩
private theorem exists_1158 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 1158 :=
  ⟨1, 17, 1, by norm_num⟩
private theorem exists_1159 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 1159 :=
  ⟨2, 17, 0, by norm_num⟩
private theorem exists_1160 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 1160 :=
  ⟨0, 14, 16, by norm_num⟩
private theorem exists_1161 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 1161 :=
  ⟨0, 17, 2, by norm_num⟩
private theorem exists_1162 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 1162 :=
  ⟨0, 0, 28, by norm_num⟩
private theorem exists_1163 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 1163 :=
  ⟨1, 0, 28, by norm_num⟩
private theorem exists_1164 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 1164 :=
  ⟨2, 17, 2, by norm_num⟩
private theorem exists_1165 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 1165 :=
  ⟨2, 0, 28, by norm_num⟩
private theorem exists_1166 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 1166 :=
  ⟨0, 1, 28, by norm_num⟩
private theorem exists_1167 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 1167 :=
  ⟨1, 1, 28, by norm_num⟩
private theorem exists_1168 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 1168 :=
  ⟨0, 17, 3, by norm_num⟩
private theorem exists_1169 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 1169 :=
  ⟨0, 16, 10, by norm_num⟩
private theorem exists_1170 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 1170 :=
  ⟨1, 16, 10, by norm_num⟩
private theorem exists_1171 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 1171 :=
  ⟨2, 17, 3, by norm_num⟩
private theorem exists_1172 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 1172 :=
  ⟨2, 16, 10, by norm_num⟩
private theorem exists_1173 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 1173 :=
  ⟨7, 6, 26, by norm_num⟩
private theorem exists_1174 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 1174 :=
  ⟨3, 17, 3, by norm_num⟩
private theorem exists_1175 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 1175 :=
  ⟨3, 16, 10, by norm_num⟩
private theorem exists_1176 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 1176 :=
  ⟨0, 9, 24, by norm_num⟩
private theorem exists_1177 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 1177 :=
  ⟨1, 9, 24, by norm_num⟩
private theorem exists_1178 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 1178 :=
  ⟨0, 2, 28, by norm_num⟩
private theorem exists_1179 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 1179 :=
  ⟨1, 2, 28, by norm_num⟩
private theorem exists_1180 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 1180 :=
  ⟨0, 5, 27, by norm_num⟩
private theorem exists_1181 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 1181 :=
  ⟨0, 8, 25, by norm_num⟩
private theorem exists_1182 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 1182 :=
  ⟨0, 10, 23, by norm_num⟩
private theorem exists_1183 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 1183 :=
  ⟨1, 10, 23, by norm_num⟩
private theorem exists_1184 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 1184 :=
  ⟨2, 8, 25, by norm_num⟩
private theorem exists_1185 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 1185 :=
  ⟨2, 10, 23, by norm_num⟩
private theorem exists_1186 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 1186 :=
  ⟨3, 5, 27, by norm_num⟩
private theorem exists_1187 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 1187 :=
  ⟨0, 15, 14, by norm_num⟩
private theorem exists_1188 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 1188 :=
  ⟨1, 15, 14, by norm_num⟩
private theorem exists_1189 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 1189 :=
  ⟨6, 17, 3, by norm_num⟩
private theorem exists_1190 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 1190 :=
  ⟨2, 15, 14, by norm_num⟩
private theorem exists_1191 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 1191 :=
  ⟨0, 17, 5, by norm_num⟩
private theorem exists_1192 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 1192 :=
  ⟨1, 17, 5, by norm_num⟩
private theorem exists_1193 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 1193 :=
  ⟨3, 15, 14, by norm_num⟩
private theorem exists_1194 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 1194 :=
  ⟨2, 17, 5, by norm_num⟩
private theorem exists_1195 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 1195 :=
  ⟨5, 5, 27, by norm_num⟩
private theorem exists_1196 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 1196 :=
  ⟨5, 8, 25, by norm_num⟩
private theorem exists_1197 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 1197 :=
  ⟨0, 7, 26, by norm_num⟩
private theorem exists_1198 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 1198 :=
  ⟨0, 3, 28, by norm_num⟩
private theorem exists_1199 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 1199 :=
  ⟨0, 11, 22, by norm_num⟩
private theorem exists_1200 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 1200 :=
  ⟨0, 16, 11, by norm_num⟩
private theorem exists_1201 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 1201 :=
  ⟨1, 16, 11, by norm_num⟩
private theorem exists_1202 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 1202 :=
  ⟨2, 11, 22, by norm_num⟩
private theorem exists_1203 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 1203 :=
  ⟨2, 16, 11, by norm_num⟩
private theorem exists_1204 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 1204 :=
  ⟨3, 3, 28, by norm_num⟩
private theorem exists_1205 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 1205 :=
  ⟨3, 11, 22, by norm_num⟩
private theorem exists_1206 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 1206 :=
  ⟨3, 16, 11, by norm_num⟩
private theorem exists_1207 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 1207 :=
  ⟨0, 17, 6, by norm_num⟩
private theorem exists_1208 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 1208 :=
  ⟨0, 13, 19, by norm_num⟩
private theorem exists_1209 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 1209 :=
  ⟨0, 14, 17, by norm_num⟩
private theorem exists_1210 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 1210 :=
  ⟨1, 14, 17, by norm_num⟩
private theorem exists_1211 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 1211 :=
  ⟨2, 13, 19, by norm_num⟩
private theorem exists_1212 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 1212 :=
  ⟨2, 14, 17, by norm_num⟩
private theorem exists_1213 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 1213 :=
  ⟨3, 17, 6, by norm_num⟩
private theorem exists_1214 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 1214 :=
  ⟨3, 13, 19, by norm_num⟩
private theorem exists_1215 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 1215 :=
  ⟨3, 14, 17, by norm_num⟩
private theorem exists_1216 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 1216 :=
  ⟨8, 5, 27, by norm_num⟩
private theorem exists_1217 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 1217 :=
  ⟨4, 17, 6, by norm_num⟩
private theorem exists_1218 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 1218 :=
  ⟨4, 13, 19, by norm_num⟩
private theorem exists_1219 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 1219 :=
  ⟨4, 14, 17, by norm_num⟩
private theorem exists_1220 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 1220 :=
  ⟨6, 11, 22, by norm_num⟩
private theorem exists_1221 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 1221 :=
  ⟨6, 16, 11, by norm_num⟩
private theorem exists_1222 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 1222 :=
  ⟨5, 17, 6, by norm_num⟩
private theorem exists_1223 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 1223 :=
  ⟨5, 13, 19, by norm_num⟩
private theorem exists_1224 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 1224 :=
  ⟨0, 6, 27, by norm_num⟩
private theorem exists_1225 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 1225 :=
  ⟨1, 6, 27, by norm_num⟩
private theorem exists_1226 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 1226 :=
  ⟨0, 4, 28, by norm_num⟩
private theorem exists_1227 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 1227 :=
  ⟨0, 12, 21, by norm_num⟩
private theorem exists_1228 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 1228 :=
  ⟨1, 12, 21, by norm_num⟩
private theorem exists_1229 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 1229 :=
  ⟨2, 4, 28, by norm_num⟩
private theorem exists_1230 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 1230 :=
  ⟨0, 15, 15, by norm_num⟩
private theorem exists_1231 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 1231 :=
  ⟨1, 15, 15, by norm_num⟩
private theorem exists_1232 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 1232 :=
  ⟨3, 4, 28, by norm_num⟩
private theorem exists_1233 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 1233 :=
  ⟨2, 15, 15, by norm_num⟩
private theorem exists_1234 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 1234 :=
  ⟨0, 16, 12, by norm_num⟩
private theorem exists_1235 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 1235 :=
  ⟨1, 16, 12, by norm_num⟩
private theorem exists_1236 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 1236 :=
  ⟨3, 15, 15, by norm_num⟩
private theorem exists_1237 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 1237 :=
  ⟨2, 16, 12, by norm_num⟩
private theorem exists_1238 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 1238 :=
  ⟨12, 14, 16, by norm_num⟩
private theorem exists_1239 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 1239 :=
  ⟨5, 6, 27, by norm_num⟩
private theorem exists_1240 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 1240 :=
  ⟨3, 16, 12, by norm_num⟩
private theorem exists_1241 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 1241 :=
  ⟨5, 4, 28, by norm_num⟩
private theorem exists_1242 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 1242 :=
  ⟨5, 12, 21, by norm_num⟩
private theorem exists_1243 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 1243 :=
  ⟨8, 17, 6, by norm_num⟩
private theorem exists_1244 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 1244 :=
  ⟨4, 16, 12, by norm_num⟩
private theorem exists_1245 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 1245 :=
  ⟨5, 15, 15, by norm_num⟩
private theorem exists_1246 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 1246 :=
  ⟨10, 17, 5, by norm_num⟩
private theorem exists_1247 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 1247 :=
  ⟨0, 0, 29, by norm_num⟩
private theorem exists_1248 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 1248 :=
  ⟨0, 17, 8, by norm_num⟩
private theorem exists_1249 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 1249 :=
  ⟨0, 9, 25, by norm_num⟩
private theorem exists_1250 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 1250 :=
  ⟨1, 9, 25, by norm_num⟩

private theorem block_1101_1125 (n : ℕ) (hlo : 1101 ≤ n) (hhi : n ≤ 1125) :
    ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = n := by
  interval_cases n
  · exact exists_1101
  · exact exists_1102
  · exact exists_1103
  · exact exists_1104
  · exact exists_1105
  · exact exists_1106
  · exact exists_1107
  · exact exists_1108
  · exact exists_1109
  · exact exists_1110
  · exact exists_1111
  · exact exists_1112
  · exact exists_1113
  · exact exists_1114
  · exact exists_1115
  · exact exists_1116
  · exact exists_1117
  · exact exists_1118
  · exact exists_1119
  · exact exists_1120
  · exact exists_1121
  · exact exists_1122
  · exact exists_1123
  · exact exists_1124
  · exact exists_1125
private theorem block_1126_1150 (n : ℕ) (hlo : 1126 ≤ n) (hhi : n ≤ 1150) :
    ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = n := by
  interval_cases n
  · exact exists_1126
  · exact exists_1127
  · exact exists_1128
  · exact exists_1129
  · exact exists_1130
  · exact exists_1131
  · exact exists_1132
  · exact exists_1133
  · exact exists_1134
  · exact exists_1135
  · exact exists_1136
  · exact exists_1137
  · exact exists_1138
  · exact exists_1139
  · exact exists_1140
  · exact exists_1141
  · exact exists_1142
  · exact exists_1143
  · exact exists_1144
  · exact exists_1145
  · exact exists_1146
  · exact exists_1147
  · exact exists_1148
  · exact exists_1149
  · exact exists_1150
private theorem block_1151_1175 (n : ℕ) (hlo : 1151 ≤ n) (hhi : n ≤ 1175) :
    ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = n := by
  interval_cases n
  · exact exists_1151
  · exact exists_1152
  · exact exists_1153
  · exact exists_1154
  · exact exists_1155
  · exact exists_1156
  · exact exists_1157
  · exact exists_1158
  · exact exists_1159
  · exact exists_1160
  · exact exists_1161
  · exact exists_1162
  · exact exists_1163
  · exact exists_1164
  · exact exists_1165
  · exact exists_1166
  · exact exists_1167
  · exact exists_1168
  · exact exists_1169
  · exact exists_1170
  · exact exists_1171
  · exact exists_1172
  · exact exists_1173
  · exact exists_1174
  · exact exists_1175
private theorem block_1176_1200 (n : ℕ) (hlo : 1176 ≤ n) (hhi : n ≤ 1200) :
    ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = n := by
  interval_cases n
  · exact exists_1176
  · exact exists_1177
  · exact exists_1178
  · exact exists_1179
  · exact exists_1180
  · exact exists_1181
  · exact exists_1182
  · exact exists_1183
  · exact exists_1184
  · exact exists_1185
  · exact exists_1186
  · exact exists_1187
  · exact exists_1188
  · exact exists_1189
  · exact exists_1190
  · exact exists_1191
  · exact exists_1192
  · exact exists_1193
  · exact exists_1194
  · exact exists_1195
  · exact exists_1196
  · exact exists_1197
  · exact exists_1198
  · exact exists_1199
  · exact exists_1200
private theorem block_1201_1225 (n : ℕ) (hlo : 1201 ≤ n) (hhi : n ≤ 1225) :
    ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = n := by
  interval_cases n
  · exact exists_1201
  · exact exists_1202
  · exact exists_1203
  · exact exists_1204
  · exact exists_1205
  · exact exists_1206
  · exact exists_1207
  · exact exists_1208
  · exact exists_1209
  · exact exists_1210
  · exact exists_1211
  · exact exists_1212
  · exact exists_1213
  · exact exists_1214
  · exact exists_1215
  · exact exists_1216
  · exact exists_1217
  · exact exists_1218
  · exact exists_1219
  · exact exists_1220
  · exact exists_1221
  · exact exists_1222
  · exact exists_1223
  · exact exists_1224
  · exact exists_1225
private theorem block_1226_1250 (n : ℕ) (hlo : 1226 ≤ n) (hhi : n ≤ 1250) :
    ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = n := by
  interval_cases n
  · exact exists_1226
  · exact exists_1227
  · exact exists_1228
  · exact exists_1229
  · exact exists_1230
  · exact exists_1231
  · exact exists_1232
  · exact exists_1233
  · exact exists_1234
  · exact exists_1235
  · exact exists_1236
  · exact exists_1237
  · exact exists_1238
  · exact exists_1239
  · exact exists_1240
  · exact exists_1241
  · exact exists_1242
  · exact exists_1243
  · exact exists_1244
  · exact exists_1245
  · exact exists_1246
  · exact exists_1247
  · exact exists_1248
  · exact exists_1249
  · exact exists_1250

private theorem of_range (n : ℕ) (hlo : 1101 ≤ n) (hN : n ≤ 1250) :
    ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = n := by
  rcases Nat.lt_or_ge n 1126 with h1126 | h1126
  · exact block_1101_1125 n hlo (Nat.lt_succ_iff.mp h1126)
  rcases Nat.lt_or_ge n 1151 with h1151 | h1151
  · exact block_1126_1150 n h1126 (Nat.lt_succ_iff.mp h1151)
  rcases Nat.lt_or_ge n 1176 with h1176 | h1176
  · exact block_1151_1175 n h1151 (Nat.lt_succ_iff.mp h1176)
  rcases Nat.lt_or_ge n 1201 with h1201 | h1201
  · exact block_1176_1200 n h1176 (Nat.lt_succ_iff.mp h1201)
  rcases Nat.lt_or_ge n 1226 with h1226 | h1226
  · exact block_1201_1225 n h1201 (Nat.lt_succ_iff.mp h1226)
  exact block_1226_1250 n h1226 hN

def H1 : Prop := ∀ n : ℕ, 1100 < n → n ≤ 1250 → ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = n

def H2 : Prop := ∀ n : ℕ, 1250 < n → ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = n

theorem H1_holds : H1 := by
  intro n hlo hhi
  have hl : 1101 ≤ n := by omega
  exact of_range n hl hhi

theorem main : H1 → H2 → OMA.R_oeis_a160325_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 n hlo
  by_cases hle : n ≤ 1250
  · exact h1 n hlo hle
  · exact h2 n (by omega)

end OMA.R_oeis_a160325_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

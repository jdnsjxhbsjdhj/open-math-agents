import OMAReductions.R_oeis_a111252_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
import Mathlib

/-! Threshold split for H2 of oeis-a111252.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1 at k = 1250 (cases in [1101, 1250]). -/

namespace OMA.R_oeis_a111252_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

private theorem exists_1101 (hm : 1101 % 3 = 2) (hp : (2 * 1101 + 1).Prime) : ∃ p : ℕ, p.Prime ∧ 1101 ^ 2 < p ∧ p < (1101 + 1) ^ 2 :=
  by exact absurd hm (by decide)
private theorem exists_1102 (hm : 1102 % 3 = 2) (hp : (2 * 1102 + 1).Prime) : ∃ p : ℕ, p.Prime ∧ 1102 ^ 2 < p ∧ p < (1102 + 1) ^ 2 :=
  by exact absurd hm (by decide)
private theorem exists_1103 (hm : 1103 % 3 = 2) (hp : (2 * 1103 + 1).Prime) : ∃ p : ℕ, p.Prime ∧ 1103 ^ 2 < p ∧ p < (1103 + 1) ^ 2 :=
  ⟨1216619, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1104 (hm : 1104 % 3 = 2) (hp : (2 * 1104 + 1).Prime) : ∃ p : ℕ, p.Prime ∧ 1104 ^ 2 < p ∧ p < (1104 + 1) ^ 2 :=
  by exact absurd hm (by decide)
private theorem exists_1105 (hm : 1105 % 3 = 2) (hp : (2 * 1105 + 1).Prime) : ∃ p : ℕ, p.Prime ∧ 1105 ^ 2 < p ∧ p < (1105 + 1) ^ 2 :=
  by exact absurd hm (by decide)
private theorem exists_1106 (hm : 1106 % 3 = 2) (hp : (2 * 1106 + 1).Prime) : ∃ p : ℕ, p.Prime ∧ 1106 ^ 2 < p ∧ p < (1106 + 1) ^ 2 :=
  ⟨1223237, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1107 (hm : 1107 % 3 = 2) (hp : (2 * 1107 + 1).Prime) : ∃ p : ℕ, p.Prime ∧ 1107 ^ 2 < p ∧ p < (1107 + 1) ^ 2 :=
  by exact absurd hm (by decide)
private theorem exists_1108 (hm : 1108 % 3 = 2) (hp : (2 * 1108 + 1).Prime) : ∃ p : ℕ, p.Prime ∧ 1108 ^ 2 < p ∧ p < (1108 + 1) ^ 2 :=
  by exact absurd hm (by decide)
private theorem exists_1109 (hm : 1109 % 3 = 2) (hp : (2 * 1109 + 1).Prime) : ∃ p : ℕ, p.Prime ∧ 1109 ^ 2 < p ∧ p < (1109 + 1) ^ 2 :=
  by exact absurd hp (by norm_num)
private theorem exists_1110 (hm : 1110 % 3 = 2) (hp : (2 * 1110 + 1).Prime) : ∃ p : ℕ, p.Prime ∧ 1110 ^ 2 < p ∧ p < (1110 + 1) ^ 2 :=
  by exact absurd hm (by decide)
private theorem exists_1111 (hm : 1111 % 3 = 2) (hp : (2 * 1111 + 1).Prime) : ∃ p : ℕ, p.Prime ∧ 1111 ^ 2 < p ∧ p < (1111 + 1) ^ 2 :=
  by exact absurd hm (by decide)
private theorem exists_1112 (hm : 1112 % 3 = 2) (hp : (2 * 1112 + 1).Prime) : ∃ p : ℕ, p.Prime ∧ 1112 ^ 2 < p ∧ p < (1112 + 1) ^ 2 :=
  by exact absurd hp (by norm_num)
private theorem exists_1113 (hm : 1113 % 3 = 2) (hp : (2 * 1113 + 1).Prime) : ∃ p : ℕ, p.Prime ∧ 1113 ^ 2 < p ∧ p < (1113 + 1) ^ 2 :=
  by exact absurd hm (by decide)
private theorem exists_1114 (hm : 1114 % 3 = 2) (hp : (2 * 1114 + 1).Prime) : ∃ p : ℕ, p.Prime ∧ 1114 ^ 2 < p ∧ p < (1114 + 1) ^ 2 :=
  by exact absurd hm (by decide)
private theorem exists_1115 (hm : 1115 % 3 = 2) (hp : (2 * 1115 + 1).Prime) : ∃ p : ℕ, p.Prime ∧ 1115 ^ 2 < p ∧ p < (1115 + 1) ^ 2 :=
  by exact absurd hp (by norm_num)
private theorem exists_1116 (hm : 1116 % 3 = 2) (hp : (2 * 1116 + 1).Prime) : ∃ p : ℕ, p.Prime ∧ 1116 ^ 2 < p ∧ p < (1116 + 1) ^ 2 :=
  by exact absurd hm (by decide)
private theorem exists_1117 (hm : 1117 % 3 = 2) (hp : (2 * 1117 + 1).Prime) : ∃ p : ℕ, p.Prime ∧ 1117 ^ 2 < p ∧ p < (1117 + 1) ^ 2 :=
  by exact absurd hm (by decide)
private theorem exists_1118 (hm : 1118 % 3 = 2) (hp : (2 * 1118 + 1).Prime) : ∃ p : ℕ, p.Prime ∧ 1118 ^ 2 < p ∧ p < (1118 + 1) ^ 2 :=
  ⟨1249939, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1119 (hm : 1119 % 3 = 2) (hp : (2 * 1119 + 1).Prime) : ∃ p : ℕ, p.Prime ∧ 1119 ^ 2 < p ∧ p < (1119 + 1) ^ 2 :=
  by exact absurd hm (by decide)
private theorem exists_1120 (hm : 1120 % 3 = 2) (hp : (2 * 1120 + 1).Prime) : ∃ p : ℕ, p.Prime ∧ 1120 ^ 2 < p ∧ p < (1120 + 1) ^ 2 :=
  by exact absurd hm (by decide)
private theorem exists_1121 (hm : 1121 % 3 = 2) (hp : (2 * 1121 + 1).Prime) : ∃ p : ℕ, p.Prime ∧ 1121 ^ 2 < p ∧ p < (1121 + 1) ^ 2 :=
  ⟨1256659, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1122 (hm : 1122 % 3 = 2) (hp : (2 * 1122 + 1).Prime) : ∃ p : ℕ, p.Prime ∧ 1122 ^ 2 < p ∧ p < (1122 + 1) ^ 2 :=
  by exact absurd hm (by decide)
private theorem exists_1123 (hm : 1123 % 3 = 2) (hp : (2 * 1123 + 1).Prime) : ∃ p : ℕ, p.Prime ∧ 1123 ^ 2 < p ∧ p < (1123 + 1) ^ 2 :=
  by exact absurd hm (by decide)
private theorem exists_1124 (hm : 1124 % 3 = 2) (hp : (2 * 1124 + 1).Prime) : ∃ p : ℕ, p.Prime ∧ 1124 ^ 2 < p ∧ p < (1124 + 1) ^ 2 :=
  by exact absurd hp (by norm_num)
private theorem exists_1125 (hm : 1125 % 3 = 2) (hp : (2 * 1125 + 1).Prime) : ∃ p : ℕ, p.Prime ∧ 1125 ^ 2 < p ∧ p < (1125 + 1) ^ 2 :=
  by exact absurd hm (by decide)
private theorem exists_1126 (hm : 1126 % 3 = 2) (hp : (2 * 1126 + 1).Prime) : ∃ p : ℕ, p.Prime ∧ 1126 ^ 2 < p ∧ p < (1126 + 1) ^ 2 :=
  by exact absurd hm (by decide)
private theorem exists_1127 (hm : 1127 % 3 = 2) (hp : (2 * 1127 + 1).Prime) : ∃ p : ℕ, p.Prime ∧ 1127 ^ 2 < p ∧ p < (1127 + 1) ^ 2 :=
  by exact absurd hp (by norm_num)
private theorem exists_1128 (hm : 1128 % 3 = 2) (hp : (2 * 1128 + 1).Prime) : ∃ p : ℕ, p.Prime ∧ 1128 ^ 2 < p ∧ p < (1128 + 1) ^ 2 :=
  by exact absurd hm (by decide)
private theorem exists_1129 (hm : 1129 % 3 = 2) (hp : (2 * 1129 + 1).Prime) : ∃ p : ℕ, p.Prime ∧ 1129 ^ 2 < p ∧ p < (1129 + 1) ^ 2 :=
  by exact absurd hm (by decide)
private theorem exists_1130 (hm : 1130 % 3 = 2) (hp : (2 * 1130 + 1).Prime) : ∃ p : ℕ, p.Prime ∧ 1130 ^ 2 < p ∧ p < (1130 + 1) ^ 2 :=
  by exact absurd hp (by norm_num)
private theorem exists_1131 (hm : 1131 % 3 = 2) (hp : (2 * 1131 + 1).Prime) : ∃ p : ℕ, p.Prime ∧ 1131 ^ 2 < p ∧ p < (1131 + 1) ^ 2 :=
  by exact absurd hm (by decide)
private theorem exists_1132 (hm : 1132 % 3 = 2) (hp : (2 * 1132 + 1).Prime) : ∃ p : ℕ, p.Prime ∧ 1132 ^ 2 < p ∧ p < (1132 + 1) ^ 2 :=
  by exact absurd hm (by decide)
private theorem exists_1133 (hm : 1133 % 3 = 2) (hp : (2 * 1133 + 1).Prime) : ∃ p : ℕ, p.Prime ∧ 1133 ^ 2 < p ∧ p < (1133 + 1) ^ 2 :=
  ⟨1283701, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1134 (hm : 1134 % 3 = 2) (hp : (2 * 1134 + 1).Prime) : ∃ p : ℕ, p.Prime ∧ 1134 ^ 2 < p ∧ p < (1134 + 1) ^ 2 :=
  by exact absurd hm (by decide)
private theorem exists_1135 (hm : 1135 % 3 = 2) (hp : (2 * 1135 + 1).Prime) : ∃ p : ℕ, p.Prime ∧ 1135 ^ 2 < p ∧ p < (1135 + 1) ^ 2 :=
  by exact absurd hm (by decide)
private theorem exists_1136 (hm : 1136 % 3 = 2) (hp : (2 * 1136 + 1).Prime) : ∃ p : ℕ, p.Prime ∧ 1136 ^ 2 < p ∧ p < (1136 + 1) ^ 2 :=
  ⟨1290503, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1137 (hm : 1137 % 3 = 2) (hp : (2 * 1137 + 1).Prime) : ∃ p : ℕ, p.Prime ∧ 1137 ^ 2 < p ∧ p < (1137 + 1) ^ 2 :=
  by exact absurd hm (by decide)
private theorem exists_1138 (hm : 1138 % 3 = 2) (hp : (2 * 1138 + 1).Prime) : ∃ p : ℕ, p.Prime ∧ 1138 ^ 2 < p ∧ p < (1138 + 1) ^ 2 :=
  by exact absurd hm (by decide)
private theorem exists_1139 (hm : 1139 % 3 = 2) (hp : (2 * 1139 + 1).Prime) : ∃ p : ℕ, p.Prime ∧ 1139 ^ 2 < p ∧ p < (1139 + 1) ^ 2 :=
  by exact absurd hp (by norm_num)
private theorem exists_1140 (hm : 1140 % 3 = 2) (hp : (2 * 1140 + 1).Prime) : ∃ p : ℕ, p.Prime ∧ 1140 ^ 2 < p ∧ p < (1140 + 1) ^ 2 :=
  by exact absurd hm (by decide)
private theorem exists_1141 (hm : 1141 % 3 = 2) (hp : (2 * 1141 + 1).Prime) : ∃ p : ℕ, p.Prime ∧ 1141 ^ 2 < p ∧ p < (1141 + 1) ^ 2 :=
  by exact absurd hm (by decide)
private theorem exists_1142 (hm : 1142 % 3 = 2) (hp : (2 * 1142 + 1).Prime) : ∃ p : ℕ, p.Prime ∧ 1142 ^ 2 < p ∧ p < (1142 + 1) ^ 2 :=
  by exact absurd hp (by norm_num)
private theorem exists_1143 (hm : 1143 % 3 = 2) (hp : (2 * 1143 + 1).Prime) : ∃ p : ℕ, p.Prime ∧ 1143 ^ 2 < p ∧ p < (1143 + 1) ^ 2 :=
  by exact absurd hm (by decide)
private theorem exists_1144 (hm : 1144 % 3 = 2) (hp : (2 * 1144 + 1).Prime) : ∃ p : ℕ, p.Prime ∧ 1144 ^ 2 < p ∧ p < (1144 + 1) ^ 2 :=
  by exact absurd hm (by decide)
private theorem exists_1145 (hm : 1145 % 3 = 2) (hp : (2 * 1145 + 1).Prime) : ∃ p : ℕ, p.Prime ∧ 1145 ^ 2 < p ∧ p < (1145 + 1) ^ 2 :=
  by exact absurd hp (by norm_num)
private theorem exists_1146 (hm : 1146 % 3 = 2) (hp : (2 * 1146 + 1).Prime) : ∃ p : ℕ, p.Prime ∧ 1146 ^ 2 < p ∧ p < (1146 + 1) ^ 2 :=
  by exact absurd hm (by decide)
private theorem exists_1147 (hm : 1147 % 3 = 2) (hp : (2 * 1147 + 1).Prime) : ∃ p : ℕ, p.Prime ∧ 1147 ^ 2 < p ∧ p < (1147 + 1) ^ 2 :=
  by exact absurd hm (by decide)
private theorem exists_1148 (hm : 1148 % 3 = 2) (hp : (2 * 1148 + 1).Prime) : ∃ p : ℕ, p.Prime ∧ 1148 ^ 2 < p ∧ p < (1148 + 1) ^ 2 :=
  ⟨1317917, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1149 (hm : 1149 % 3 = 2) (hp : (2 * 1149 + 1).Prime) : ∃ p : ℕ, p.Prime ∧ 1149 ^ 2 < p ∧ p < (1149 + 1) ^ 2 :=
  by exact absurd hm (by decide)
private theorem exists_1150 (hm : 1150 % 3 = 2) (hp : (2 * 1150 + 1).Prime) : ∃ p : ℕ, p.Prime ∧ 1150 ^ 2 < p ∧ p < (1150 + 1) ^ 2 :=
  by exact absurd hm (by decide)
private theorem exists_1151 (hm : 1151 % 3 = 2) (hp : (2 * 1151 + 1).Prime) : ∃ p : ℕ, p.Prime ∧ 1151 ^ 2 < p ∧ p < (1151 + 1) ^ 2 :=
  by exact absurd hp (by norm_num)
private theorem exists_1152 (hm : 1152 % 3 = 2) (hp : (2 * 1152 + 1).Prime) : ∃ p : ℕ, p.Prime ∧ 1152 ^ 2 < p ∧ p < (1152 + 1) ^ 2 :=
  by exact absurd hm (by decide)
private theorem exists_1153 (hm : 1153 % 3 = 2) (hp : (2 * 1153 + 1).Prime) : ∃ p : ℕ, p.Prime ∧ 1153 ^ 2 < p ∧ p < (1153 + 1) ^ 2 :=
  by exact absurd hm (by decide)
private theorem exists_1154 (hm : 1154 % 3 = 2) (hp : (2 * 1154 + 1).Prime) : ∃ p : ℕ, p.Prime ∧ 1154 ^ 2 < p ∧ p < (1154 + 1) ^ 2 :=
  ⟨1331719, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1155 (hm : 1155 % 3 = 2) (hp : (2 * 1155 + 1).Prime) : ∃ p : ℕ, p.Prime ∧ 1155 ^ 2 < p ∧ p < (1155 + 1) ^ 2 :=
  by exact absurd hm (by decide)
private theorem exists_1156 (hm : 1156 % 3 = 2) (hp : (2 * 1156 + 1).Prime) : ∃ p : ℕ, p.Prime ∧ 1156 ^ 2 < p ∧ p < (1156 + 1) ^ 2 :=
  by exact absurd hm (by decide)
private theorem exists_1157 (hm : 1157 % 3 = 2) (hp : (2 * 1157 + 1).Prime) : ∃ p : ℕ, p.Prime ∧ 1157 ^ 2 < p ∧ p < (1157 + 1) ^ 2 :=
  by exact absurd hp (by norm_num)
private theorem exists_1158 (hm : 1158 % 3 = 2) (hp : (2 * 1158 + 1).Prime) : ∃ p : ℕ, p.Prime ∧ 1158 ^ 2 < p ∧ p < (1158 + 1) ^ 2 :=
  by exact absurd hm (by decide)
private theorem exists_1159 (hm : 1159 % 3 = 2) (hp : (2 * 1159 + 1).Prime) : ∃ p : ℕ, p.Prime ∧ 1159 ^ 2 < p ∧ p < (1159 + 1) ^ 2 :=
  by exact absurd hm (by decide)
private theorem exists_1160 (hm : 1160 % 3 = 2) (hp : (2 * 1160 + 1).Prime) : ∃ p : ℕ, p.Prime ∧ 1160 ^ 2 < p ∧ p < (1160 + 1) ^ 2 :=
  by exact absurd hp (by norm_num)
private theorem exists_1161 (hm : 1161 % 3 = 2) (hp : (2 * 1161 + 1).Prime) : ∃ p : ℕ, p.Prime ∧ 1161 ^ 2 < p ∧ p < (1161 + 1) ^ 2 :=
  by exact absurd hm (by decide)
private theorem exists_1162 (hm : 1162 % 3 = 2) (hp : (2 * 1162 + 1).Prime) : ∃ p : ℕ, p.Prime ∧ 1162 ^ 2 < p ∧ p < (1162 + 1) ^ 2 :=
  by exact absurd hm (by decide)
private theorem exists_1163 (hm : 1163 % 3 = 2) (hp : (2 * 1163 + 1).Prime) : ∃ p : ℕ, p.Prime ∧ 1163 ^ 2 < p ∧ p < (1163 + 1) ^ 2 :=
  by exact absurd hp (by norm_num)
private theorem exists_1164 (hm : 1164 % 3 = 2) (hp : (2 * 1164 + 1).Prime) : ∃ p : ℕ, p.Prime ∧ 1164 ^ 2 < p ∧ p < (1164 + 1) ^ 2 :=
  by exact absurd hm (by decide)
private theorem exists_1165 (hm : 1165 % 3 = 2) (hp : (2 * 1165 + 1).Prime) : ∃ p : ℕ, p.Prime ∧ 1165 ^ 2 < p ∧ p < (1165 + 1) ^ 2 :=
  by exact absurd hm (by decide)
private theorem exists_1166 (hm : 1166 % 3 = 2) (hp : (2 * 1166 + 1).Prime) : ∃ p : ℕ, p.Prime ∧ 1166 ^ 2 < p ∧ p < (1166 + 1) ^ 2 :=
  ⟨1359563, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1167 (hm : 1167 % 3 = 2) (hp : (2 * 1167 + 1).Prime) : ∃ p : ℕ, p.Prime ∧ 1167 ^ 2 < p ∧ p < (1167 + 1) ^ 2 :=
  by exact absurd hm (by decide)
private theorem exists_1168 (hm : 1168 % 3 = 2) (hp : (2 * 1168 + 1).Prime) : ∃ p : ℕ, p.Prime ∧ 1168 ^ 2 < p ∧ p < (1168 + 1) ^ 2 :=
  by exact absurd hm (by decide)
private theorem exists_1169 (hm : 1169 % 3 = 2) (hp : (2 * 1169 + 1).Prime) : ∃ p : ℕ, p.Prime ∧ 1169 ^ 2 < p ∧ p < (1169 + 1) ^ 2 :=
  ⟨1366577, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1170 (hm : 1170 % 3 = 2) (hp : (2 * 1170 + 1).Prime) : ∃ p : ℕ, p.Prime ∧ 1170 ^ 2 < p ∧ p < (1170 + 1) ^ 2 :=
  by exact absurd hm (by decide)
private theorem exists_1171 (hm : 1171 % 3 = 2) (hp : (2 * 1171 + 1).Prime) : ∃ p : ℕ, p.Prime ∧ 1171 ^ 2 < p ∧ p < (1171 + 1) ^ 2 :=
  by exact absurd hm (by decide)
private theorem exists_1172 (hm : 1172 % 3 = 2) (hp : (2 * 1172 + 1).Prime) : ∃ p : ℕ, p.Prime ∧ 1172 ^ 2 < p ∧ p < (1172 + 1) ^ 2 :=
  by exact absurd hp (by norm_num)
private theorem exists_1173 (hm : 1173 % 3 = 2) (hp : (2 * 1173 + 1).Prime) : ∃ p : ℕ, p.Prime ∧ 1173 ^ 2 < p ∧ p < (1173 + 1) ^ 2 :=
  by exact absurd hm (by decide)
private theorem exists_1174 (hm : 1174 % 3 = 2) (hp : (2 * 1174 + 1).Prime) : ∃ p : ℕ, p.Prime ∧ 1174 ^ 2 < p ∧ p < (1174 + 1) ^ 2 :=
  by exact absurd hm (by decide)
private theorem exists_1175 (hm : 1175 % 3 = 2) (hp : (2 * 1175 + 1).Prime) : ∃ p : ℕ, p.Prime ∧ 1175 ^ 2 < p ∧ p < (1175 + 1) ^ 2 :=
  ⟨1380629, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1176 (hm : 1176 % 3 = 2) (hp : (2 * 1176 + 1).Prime) : ∃ p : ℕ, p.Prime ∧ 1176 ^ 2 < p ∧ p < (1176 + 1) ^ 2 :=
  by exact absurd hm (by decide)
private theorem exists_1177 (hm : 1177 % 3 = 2) (hp : (2 * 1177 + 1).Prime) : ∃ p : ℕ, p.Prime ∧ 1177 ^ 2 < p ∧ p < (1177 + 1) ^ 2 :=
  by exact absurd hm (by decide)
private theorem exists_1178 (hm : 1178 % 3 = 2) (hp : (2 * 1178 + 1).Prime) : ∃ p : ℕ, p.Prime ∧ 1178 ^ 2 < p ∧ p < (1178 + 1) ^ 2 :=
  ⟨1387691, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1179 (hm : 1179 % 3 = 2) (hp : (2 * 1179 + 1).Prime) : ∃ p : ℕ, p.Prime ∧ 1179 ^ 2 < p ∧ p < (1179 + 1) ^ 2 :=
  by exact absurd hm (by decide)
private theorem exists_1180 (hm : 1180 % 3 = 2) (hp : (2 * 1180 + 1).Prime) : ∃ p : ℕ, p.Prime ∧ 1180 ^ 2 < p ∧ p < (1180 + 1) ^ 2 :=
  by exact absurd hm (by decide)
private theorem exists_1181 (hm : 1181 % 3 = 2) (hp : (2 * 1181 + 1).Prime) : ∃ p : ℕ, p.Prime ∧ 1181 ^ 2 < p ∧ p < (1181 + 1) ^ 2 :=
  by exact absurd hp (by norm_num)
private theorem exists_1182 (hm : 1182 % 3 = 2) (hp : (2 * 1182 + 1).Prime) : ∃ p : ℕ, p.Prime ∧ 1182 ^ 2 < p ∧ p < (1182 + 1) ^ 2 :=
  by exact absurd hm (by decide)
private theorem exists_1183 (hm : 1183 % 3 = 2) (hp : (2 * 1183 + 1).Prime) : ∃ p : ℕ, p.Prime ∧ 1183 ^ 2 < p ∧ p < (1183 + 1) ^ 2 :=
  by exact absurd hm (by decide)
private theorem exists_1184 (hm : 1184 % 3 = 2) (hp : (2 * 1184 + 1).Prime) : ∃ p : ℕ, p.Prime ∧ 1184 ^ 2 < p ∧ p < (1184 + 1) ^ 2 :=
  by exact absurd hp (by norm_num)
private theorem exists_1185 (hm : 1185 % 3 = 2) (hp : (2 * 1185 + 1).Prime) : ∃ p : ℕ, p.Prime ∧ 1185 ^ 2 < p ∧ p < (1185 + 1) ^ 2 :=
  by exact absurd hm (by decide)
private theorem exists_1186 (hm : 1186 % 3 = 2) (hp : (2 * 1186 + 1).Prime) : ∃ p : ℕ, p.Prime ∧ 1186 ^ 2 < p ∧ p < (1186 + 1) ^ 2 :=
  by exact absurd hm (by decide)
private theorem exists_1187 (hm : 1187 % 3 = 2) (hp : (2 * 1187 + 1).Prime) : ∃ p : ℕ, p.Prime ∧ 1187 ^ 2 < p ∧ p < (1187 + 1) ^ 2 :=
  by exact absurd hp (by norm_num)
private theorem exists_1188 (hm : 1188 % 3 = 2) (hp : (2 * 1188 + 1).Prime) : ∃ p : ℕ, p.Prime ∧ 1188 ^ 2 < p ∧ p < (1188 + 1) ^ 2 :=
  by exact absurd hm (by decide)
private theorem exists_1189 (hm : 1189 % 3 = 2) (hp : (2 * 1189 + 1).Prime) : ∃ p : ℕ, p.Prime ∧ 1189 ^ 2 < p ∧ p < (1189 + 1) ^ 2 :=
  by exact absurd hm (by decide)
private theorem exists_1190 (hm : 1190 % 3 = 2) (hp : (2 * 1190 + 1).Prime) : ∃ p : ℕ, p.Prime ∧ 1190 ^ 2 < p ∧ p < (1190 + 1) ^ 2 :=
  ⟨1416109, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1191 (hm : 1191 % 3 = 2) (hp : (2 * 1191 + 1).Prime) : ∃ p : ℕ, p.Prime ∧ 1191 ^ 2 < p ∧ p < (1191 + 1) ^ 2 :=
  by exact absurd hm (by decide)
private theorem exists_1192 (hm : 1192 % 3 = 2) (hp : (2 * 1192 + 1).Prime) : ∃ p : ℕ, p.Prime ∧ 1192 ^ 2 < p ∧ p < (1192 + 1) ^ 2 :=
  by exact absurd hm (by decide)
private theorem exists_1193 (hm : 1193 % 3 = 2) (hp : (2 * 1193 + 1).Prime) : ∃ p : ℕ, p.Prime ∧ 1193 ^ 2 < p ∧ p < (1193 + 1) ^ 2 :=
  by exact absurd hp (by norm_num)
private theorem exists_1194 (hm : 1194 % 3 = 2) (hp : (2 * 1194 + 1).Prime) : ∃ p : ℕ, p.Prime ∧ 1194 ^ 2 < p ∧ p < (1194 + 1) ^ 2 :=
  by exact absurd hm (by decide)
private theorem exists_1195 (hm : 1195 % 3 = 2) (hp : (2 * 1195 + 1).Prime) : ∃ p : ℕ, p.Prime ∧ 1195 ^ 2 < p ∧ p < (1195 + 1) ^ 2 :=
  by exact absurd hm (by decide)
private theorem exists_1196 (hm : 1196 % 3 = 2) (hp : (2 * 1196 + 1).Prime) : ∃ p : ℕ, p.Prime ∧ 1196 ^ 2 < p ∧ p < (1196 + 1) ^ 2 :=
  ⟨1430419, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1197 (hm : 1197 % 3 = 2) (hp : (2 * 1197 + 1).Prime) : ∃ p : ℕ, p.Prime ∧ 1197 ^ 2 < p ∧ p < (1197 + 1) ^ 2 :=
  by exact absurd hm (by decide)
private theorem exists_1198 (hm : 1198 % 3 = 2) (hp : (2 * 1198 + 1).Prime) : ∃ p : ℕ, p.Prime ∧ 1198 ^ 2 < p ∧ p < (1198 + 1) ^ 2 :=
  by exact absurd hm (by decide)
private theorem exists_1199 (hm : 1199 % 3 = 2) (hp : (2 * 1199 + 1).Prime) : ∃ p : ℕ, p.Prime ∧ 1199 ^ 2 < p ∧ p < (1199 + 1) ^ 2 :=
  ⟨1437607, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1200 (hm : 1200 % 3 = 2) (hp : (2 * 1200 + 1).Prime) : ∃ p : ℕ, p.Prime ∧ 1200 ^ 2 < p ∧ p < (1200 + 1) ^ 2 :=
  by exact absurd hm (by decide)
private theorem exists_1201 (hm : 1201 % 3 = 2) (hp : (2 * 1201 + 1).Prime) : ∃ p : ℕ, p.Prime ∧ 1201 ^ 2 < p ∧ p < (1201 + 1) ^ 2 :=
  by exact absurd hm (by decide)
private theorem exists_1202 (hm : 1202 % 3 = 2) (hp : (2 * 1202 + 1).Prime) : ∃ p : ℕ, p.Prime ∧ 1202 ^ 2 < p ∧ p < (1202 + 1) ^ 2 :=
  by exact absurd hp (by norm_num)
private theorem exists_1203 (hm : 1203 % 3 = 2) (hp : (2 * 1203 + 1).Prime) : ∃ p : ℕ, p.Prime ∧ 1203 ^ 2 < p ∧ p < (1203 + 1) ^ 2 :=
  by exact absurd hm (by decide)
private theorem exists_1204 (hm : 1204 % 3 = 2) (hp : (2 * 1204 + 1).Prime) : ∃ p : ℕ, p.Prime ∧ 1204 ^ 2 < p ∧ p < (1204 + 1) ^ 2 :=
  by exact absurd hm (by decide)
private theorem exists_1205 (hm : 1205 % 3 = 2) (hp : (2 * 1205 + 1).Prime) : ∃ p : ℕ, p.Prime ∧ 1205 ^ 2 < p ∧ p < (1205 + 1) ^ 2 :=
  ⟨1452047, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1206 (hm : 1206 % 3 = 2) (hp : (2 * 1206 + 1).Prime) : ∃ p : ℕ, p.Prime ∧ 1206 ^ 2 < p ∧ p < (1206 + 1) ^ 2 :=
  by exact absurd hm (by decide)
private theorem exists_1207 (hm : 1207 % 3 = 2) (hp : (2 * 1207 + 1).Prime) : ∃ p : ℕ, p.Prime ∧ 1207 ^ 2 < p ∧ p < (1207 + 1) ^ 2 :=
  by exact absurd hm (by decide)
private theorem exists_1208 (hm : 1208 % 3 = 2) (hp : (2 * 1208 + 1).Prime) : ∃ p : ℕ, p.Prime ∧ 1208 ^ 2 < p ∧ p < (1208 + 1) ^ 2 :=
  ⟨1459277, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1209 (hm : 1209 % 3 = 2) (hp : (2 * 1209 + 1).Prime) : ∃ p : ℕ, p.Prime ∧ 1209 ^ 2 < p ∧ p < (1209 + 1) ^ 2 :=
  by exact absurd hm (by decide)
private theorem exists_1210 (hm : 1210 % 3 = 2) (hp : (2 * 1210 + 1).Prime) : ∃ p : ℕ, p.Prime ∧ 1210 ^ 2 < p ∧ p < (1210 + 1) ^ 2 :=
  by exact absurd hm (by decide)
private theorem exists_1211 (hm : 1211 % 3 = 2) (hp : (2 * 1211 + 1).Prime) : ∃ p : ℕ, p.Prime ∧ 1211 ^ 2 < p ∧ p < (1211 + 1) ^ 2 :=
  ⟨1466533, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1212 (hm : 1212 % 3 = 2) (hp : (2 * 1212 + 1).Prime) : ∃ p : ℕ, p.Prime ∧ 1212 ^ 2 < p ∧ p < (1212 + 1) ^ 2 :=
  by exact absurd hm (by decide)
private theorem exists_1213 (hm : 1213 % 3 = 2) (hp : (2 * 1213 + 1).Prime) : ∃ p : ℕ, p.Prime ∧ 1213 ^ 2 < p ∧ p < (1213 + 1) ^ 2 :=
  by exact absurd hm (by decide)
private theorem exists_1214 (hm : 1214 % 3 = 2) (hp : (2 * 1214 + 1).Prime) : ∃ p : ℕ, p.Prime ∧ 1214 ^ 2 < p ∧ p < (1214 + 1) ^ 2 :=
  by exact absurd hp (by norm_num)
private theorem exists_1215 (hm : 1215 % 3 = 2) (hp : (2 * 1215 + 1).Prime) : ∃ p : ℕ, p.Prime ∧ 1215 ^ 2 < p ∧ p < (1215 + 1) ^ 2 :=
  by exact absurd hm (by decide)
private theorem exists_1216 (hm : 1216 % 3 = 2) (hp : (2 * 1216 + 1).Prime) : ∃ p : ℕ, p.Prime ∧ 1216 ^ 2 < p ∧ p < (1216 + 1) ^ 2 :=
  by exact absurd hm (by decide)
private theorem exists_1217 (hm : 1217 % 3 = 2) (hp : (2 * 1217 + 1).Prime) : ∃ p : ℕ, p.Prime ∧ 1217 ^ 2 < p ∧ p < (1217 + 1) ^ 2 :=
  by exact absurd hp (by norm_num)
private theorem exists_1218 (hm : 1218 % 3 = 2) (hp : (2 * 1218 + 1).Prime) : ∃ p : ℕ, p.Prime ∧ 1218 ^ 2 < p ∧ p < (1218 + 1) ^ 2 :=
  by exact absurd hm (by decide)
private theorem exists_1219 (hm : 1219 % 3 = 2) (hp : (2 * 1219 + 1).Prime) : ∃ p : ℕ, p.Prime ∧ 1219 ^ 2 < p ∧ p < (1219 + 1) ^ 2 :=
  by exact absurd hm (by decide)
private theorem exists_1220 (hm : 1220 % 3 = 2) (hp : (2 * 1220 + 1).Prime) : ∃ p : ℕ, p.Prime ∧ 1220 ^ 2 < p ∧ p < (1220 + 1) ^ 2 :=
  ⟨1488413, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1221 (hm : 1221 % 3 = 2) (hp : (2 * 1221 + 1).Prime) : ∃ p : ℕ, p.Prime ∧ 1221 ^ 2 < p ∧ p < (1221 + 1) ^ 2 :=
  by exact absurd hm (by decide)
private theorem exists_1222 (hm : 1222 % 3 = 2) (hp : (2 * 1222 + 1).Prime) : ∃ p : ℕ, p.Prime ∧ 1222 ^ 2 < p ∧ p < (1222 + 1) ^ 2 :=
  by exact absurd hm (by decide)
private theorem exists_1223 (hm : 1223 % 3 = 2) (hp : (2 * 1223 + 1).Prime) : ∃ p : ℕ, p.Prime ∧ 1223 ^ 2 < p ∧ p < (1223 + 1) ^ 2 :=
  ⟨1495751, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1224 (hm : 1224 % 3 = 2) (hp : (2 * 1224 + 1).Prime) : ∃ p : ℕ, p.Prime ∧ 1224 ^ 2 < p ∧ p < (1224 + 1) ^ 2 :=
  by exact absurd hm (by decide)
private theorem exists_1225 (hm : 1225 % 3 = 2) (hp : (2 * 1225 + 1).Prime) : ∃ p : ℕ, p.Prime ∧ 1225 ^ 2 < p ∧ p < (1225 + 1) ^ 2 :=
  by exact absurd hm (by decide)
private theorem exists_1226 (hm : 1226 % 3 = 2) (hp : (2 * 1226 + 1).Prime) : ∃ p : ℕ, p.Prime ∧ 1226 ^ 2 < p ∧ p < (1226 + 1) ^ 2 :=
  by exact absurd hp (by norm_num)
private theorem exists_1227 (hm : 1227 % 3 = 2) (hp : (2 * 1227 + 1).Prime) : ∃ p : ℕ, p.Prime ∧ 1227 ^ 2 < p ∧ p < (1227 + 1) ^ 2 :=
  by exact absurd hm (by decide)
private theorem exists_1228 (hm : 1228 % 3 = 2) (hp : (2 * 1228 + 1).Prime) : ∃ p : ℕ, p.Prime ∧ 1228 ^ 2 < p ∧ p < (1228 + 1) ^ 2 :=
  by exact absurd hm (by decide)
private theorem exists_1229 (hm : 1229 % 3 = 2) (hp : (2 * 1229 + 1).Prime) : ∃ p : ℕ, p.Prime ∧ 1229 ^ 2 < p ∧ p < (1229 + 1) ^ 2 :=
  ⟨1510469, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1230 (hm : 1230 % 3 = 2) (hp : (2 * 1230 + 1).Prime) : ∃ p : ℕ, p.Prime ∧ 1230 ^ 2 < p ∧ p < (1230 + 1) ^ 2 :=
  by exact absurd hm (by decide)
private theorem exists_1231 (hm : 1231 % 3 = 2) (hp : (2 * 1231 + 1).Prime) : ∃ p : ℕ, p.Prime ∧ 1231 ^ 2 < p ∧ p < (1231 + 1) ^ 2 :=
  by exact absurd hm (by decide)
private theorem exists_1232 (hm : 1232 % 3 = 2) (hp : (2 * 1232 + 1).Prime) : ∃ p : ℕ, p.Prime ∧ 1232 ^ 2 < p ∧ p < (1232 + 1) ^ 2 :=
  by exact absurd hp (by norm_num)
private theorem exists_1233 (hm : 1233 % 3 = 2) (hp : (2 * 1233 + 1).Prime) : ∃ p : ℕ, p.Prime ∧ 1233 ^ 2 < p ∧ p < (1233 + 1) ^ 2 :=
  by exact absurd hm (by decide)
private theorem exists_1234 (hm : 1234 % 3 = 2) (hp : (2 * 1234 + 1).Prime) : ∃ p : ℕ, p.Prime ∧ 1234 ^ 2 < p ∧ p < (1234 + 1) ^ 2 :=
  by exact absurd hm (by decide)
private theorem exists_1235 (hm : 1235 % 3 = 2) (hp : (2 * 1235 + 1).Prime) : ∃ p : ℕ, p.Prime ∧ 1235 ^ 2 < p ∧ p < (1235 + 1) ^ 2 :=
  by exact absurd hp (by norm_num)
private theorem exists_1236 (hm : 1236 % 3 = 2) (hp : (2 * 1236 + 1).Prime) : ∃ p : ℕ, p.Prime ∧ 1236 ^ 2 < p ∧ p < (1236 + 1) ^ 2 :=
  by exact absurd hm (by decide)
private theorem exists_1237 (hm : 1237 % 3 = 2) (hp : (2 * 1237 + 1).Prime) : ∃ p : ℕ, p.Prime ∧ 1237 ^ 2 < p ∧ p < (1237 + 1) ^ 2 :=
  by exact absurd hm (by decide)
private theorem exists_1238 (hm : 1238 % 3 = 2) (hp : (2 * 1238 + 1).Prime) : ∃ p : ℕ, p.Prime ∧ 1238 ^ 2 < p ∧ p < (1238 + 1) ^ 2 :=
  ⟨1532647, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1239 (hm : 1239 % 3 = 2) (hp : (2 * 1239 + 1).Prime) : ∃ p : ℕ, p.Prime ∧ 1239 ^ 2 < p ∧ p < (1239 + 1) ^ 2 :=
  by exact absurd hm (by decide)
private theorem exists_1240 (hm : 1240 % 3 = 2) (hp : (2 * 1240 + 1).Prime) : ∃ p : ℕ, p.Prime ∧ 1240 ^ 2 < p ∧ p < (1240 + 1) ^ 2 :=
  by exact absurd hm (by decide)
private theorem exists_1241 (hm : 1241 % 3 = 2) (hp : (2 * 1241 + 1).Prime) : ∃ p : ℕ, p.Prime ∧ 1241 ^ 2 < p ∧ p < (1241 + 1) ^ 2 :=
  by exact absurd hp (by norm_num)
private theorem exists_1242 (hm : 1242 % 3 = 2) (hp : (2 * 1242 + 1).Prime) : ∃ p : ℕ, p.Prime ∧ 1242 ^ 2 < p ∧ p < (1242 + 1) ^ 2 :=
  by exact absurd hm (by decide)
private theorem exists_1243 (hm : 1243 % 3 = 2) (hp : (2 * 1243 + 1).Prime) : ∃ p : ℕ, p.Prime ∧ 1243 ^ 2 < p ∧ p < (1243 + 1) ^ 2 :=
  by exact absurd hm (by decide)
private theorem exists_1244 (hm : 1244 % 3 = 2) (hp : (2 * 1244 + 1).Prime) : ∃ p : ℕ, p.Prime ∧ 1244 ^ 2 < p ∧ p < (1244 + 1) ^ 2 :=
  by exact absurd hp (by norm_num)
private theorem exists_1245 (hm : 1245 % 3 = 2) (hp : (2 * 1245 + 1).Prime) : ∃ p : ℕ, p.Prime ∧ 1245 ^ 2 < p ∧ p < (1245 + 1) ^ 2 :=
  by exact absurd hm (by decide)
private theorem exists_1246 (hm : 1246 % 3 = 2) (hp : (2 * 1246 + 1).Prime) : ∃ p : ℕ, p.Prime ∧ 1246 ^ 2 < p ∧ p < (1246 + 1) ^ 2 :=
  by exact absurd hm (by decide)
private theorem exists_1247 (hm : 1247 % 3 = 2) (hp : (2 * 1247 + 1).Prime) : ∃ p : ℕ, p.Prime ∧ 1247 ^ 2 < p ∧ p < (1247 + 1) ^ 2 :=
  by exact absurd hp (by norm_num)
private theorem exists_1248 (hm : 1248 % 3 = 2) (hp : (2 * 1248 + 1).Prime) : ∃ p : ℕ, p.Prime ∧ 1248 ^ 2 < p ∧ p < (1248 + 1) ^ 2 :=
  by exact absurd hm (by decide)
private theorem exists_1249 (hm : 1249 % 3 = 2) (hp : (2 * 1249 + 1).Prime) : ∃ p : ℕ, p.Prime ∧ 1249 ^ 2 < p ∧ p < (1249 + 1) ^ 2 :=
  by exact absurd hm (by decide)
private theorem exists_1250 (hm : 1250 % 3 = 2) (hp : (2 * 1250 + 1).Prime) : ∃ p : ℕ, p.Prime ∧ 1250 ^ 2 < p ∧ p < (1250 + 1) ^ 2 :=
  by exact absurd hp (by norm_num)

private theorem block_1101_1125 (k : ℕ) (hlo : 1101 ≤ k) (hhi : k ≤ 1125) (h0 : k % 3 = 2) (h1 : (2 * k + 1).Prime) :
    ∃ p : ℕ, p.Prime ∧ k ^ 2 < p ∧ p < (k + 1) ^ 2 := by
  interval_cases k
  · exact exists_1101 h0 h1
  · exact exists_1102 h0 h1
  · exact exists_1103 h0 h1
  · exact exists_1104 h0 h1
  · exact exists_1105 h0 h1
  · exact exists_1106 h0 h1
  · exact exists_1107 h0 h1
  · exact exists_1108 h0 h1
  · exact exists_1109 h0 h1
  · exact exists_1110 h0 h1
  · exact exists_1111 h0 h1
  · exact exists_1112 h0 h1
  · exact exists_1113 h0 h1
  · exact exists_1114 h0 h1
  · exact exists_1115 h0 h1
  · exact exists_1116 h0 h1
  · exact exists_1117 h0 h1
  · exact exists_1118 h0 h1
  · exact exists_1119 h0 h1
  · exact exists_1120 h0 h1
  · exact exists_1121 h0 h1
  · exact exists_1122 h0 h1
  · exact exists_1123 h0 h1
  · exact exists_1124 h0 h1
  · exact exists_1125 h0 h1
private theorem block_1126_1150 (k : ℕ) (hlo : 1126 ≤ k) (hhi : k ≤ 1150) (h0 : k % 3 = 2) (h1 : (2 * k + 1).Prime) :
    ∃ p : ℕ, p.Prime ∧ k ^ 2 < p ∧ p < (k + 1) ^ 2 := by
  interval_cases k
  · exact exists_1126 h0 h1
  · exact exists_1127 h0 h1
  · exact exists_1128 h0 h1
  · exact exists_1129 h0 h1
  · exact exists_1130 h0 h1
  · exact exists_1131 h0 h1
  · exact exists_1132 h0 h1
  · exact exists_1133 h0 h1
  · exact exists_1134 h0 h1
  · exact exists_1135 h0 h1
  · exact exists_1136 h0 h1
  · exact exists_1137 h0 h1
  · exact exists_1138 h0 h1
  · exact exists_1139 h0 h1
  · exact exists_1140 h0 h1
  · exact exists_1141 h0 h1
  · exact exists_1142 h0 h1
  · exact exists_1143 h0 h1
  · exact exists_1144 h0 h1
  · exact exists_1145 h0 h1
  · exact exists_1146 h0 h1
  · exact exists_1147 h0 h1
  · exact exists_1148 h0 h1
  · exact exists_1149 h0 h1
  · exact exists_1150 h0 h1
private theorem block_1151_1175 (k : ℕ) (hlo : 1151 ≤ k) (hhi : k ≤ 1175) (h0 : k % 3 = 2) (h1 : (2 * k + 1).Prime) :
    ∃ p : ℕ, p.Prime ∧ k ^ 2 < p ∧ p < (k + 1) ^ 2 := by
  interval_cases k
  · exact exists_1151 h0 h1
  · exact exists_1152 h0 h1
  · exact exists_1153 h0 h1
  · exact exists_1154 h0 h1
  · exact exists_1155 h0 h1
  · exact exists_1156 h0 h1
  · exact exists_1157 h0 h1
  · exact exists_1158 h0 h1
  · exact exists_1159 h0 h1
  · exact exists_1160 h0 h1
  · exact exists_1161 h0 h1
  · exact exists_1162 h0 h1
  · exact exists_1163 h0 h1
  · exact exists_1164 h0 h1
  · exact exists_1165 h0 h1
  · exact exists_1166 h0 h1
  · exact exists_1167 h0 h1
  · exact exists_1168 h0 h1
  · exact exists_1169 h0 h1
  · exact exists_1170 h0 h1
  · exact exists_1171 h0 h1
  · exact exists_1172 h0 h1
  · exact exists_1173 h0 h1
  · exact exists_1174 h0 h1
  · exact exists_1175 h0 h1
private theorem block_1176_1200 (k : ℕ) (hlo : 1176 ≤ k) (hhi : k ≤ 1200) (h0 : k % 3 = 2) (h1 : (2 * k + 1).Prime) :
    ∃ p : ℕ, p.Prime ∧ k ^ 2 < p ∧ p < (k + 1) ^ 2 := by
  interval_cases k
  · exact exists_1176 h0 h1
  · exact exists_1177 h0 h1
  · exact exists_1178 h0 h1
  · exact exists_1179 h0 h1
  · exact exists_1180 h0 h1
  · exact exists_1181 h0 h1
  · exact exists_1182 h0 h1
  · exact exists_1183 h0 h1
  · exact exists_1184 h0 h1
  · exact exists_1185 h0 h1
  · exact exists_1186 h0 h1
  · exact exists_1187 h0 h1
  · exact exists_1188 h0 h1
  · exact exists_1189 h0 h1
  · exact exists_1190 h0 h1
  · exact exists_1191 h0 h1
  · exact exists_1192 h0 h1
  · exact exists_1193 h0 h1
  · exact exists_1194 h0 h1
  · exact exists_1195 h0 h1
  · exact exists_1196 h0 h1
  · exact exists_1197 h0 h1
  · exact exists_1198 h0 h1
  · exact exists_1199 h0 h1
  · exact exists_1200 h0 h1
private theorem block_1201_1225 (k : ℕ) (hlo : 1201 ≤ k) (hhi : k ≤ 1225) (h0 : k % 3 = 2) (h1 : (2 * k + 1).Prime) :
    ∃ p : ℕ, p.Prime ∧ k ^ 2 < p ∧ p < (k + 1) ^ 2 := by
  interval_cases k
  · exact exists_1201 h0 h1
  · exact exists_1202 h0 h1
  · exact exists_1203 h0 h1
  · exact exists_1204 h0 h1
  · exact exists_1205 h0 h1
  · exact exists_1206 h0 h1
  · exact exists_1207 h0 h1
  · exact exists_1208 h0 h1
  · exact exists_1209 h0 h1
  · exact exists_1210 h0 h1
  · exact exists_1211 h0 h1
  · exact exists_1212 h0 h1
  · exact exists_1213 h0 h1
  · exact exists_1214 h0 h1
  · exact exists_1215 h0 h1
  · exact exists_1216 h0 h1
  · exact exists_1217 h0 h1
  · exact exists_1218 h0 h1
  · exact exists_1219 h0 h1
  · exact exists_1220 h0 h1
  · exact exists_1221 h0 h1
  · exact exists_1222 h0 h1
  · exact exists_1223 h0 h1
  · exact exists_1224 h0 h1
  · exact exists_1225 h0 h1
private theorem block_1226_1250 (k : ℕ) (hlo : 1226 ≤ k) (hhi : k ≤ 1250) (h0 : k % 3 = 2) (h1 : (2 * k + 1).Prime) :
    ∃ p : ℕ, p.Prime ∧ k ^ 2 < p ∧ p < (k + 1) ^ 2 := by
  interval_cases k
  · exact exists_1226 h0 h1
  · exact exists_1227 h0 h1
  · exact exists_1228 h0 h1
  · exact exists_1229 h0 h1
  · exact exists_1230 h0 h1
  · exact exists_1231 h0 h1
  · exact exists_1232 h0 h1
  · exact exists_1233 h0 h1
  · exact exists_1234 h0 h1
  · exact exists_1235 h0 h1
  · exact exists_1236 h0 h1
  · exact exists_1237 h0 h1
  · exact exists_1238 h0 h1
  · exact exists_1239 h0 h1
  · exact exists_1240 h0 h1
  · exact exists_1241 h0 h1
  · exact exists_1242 h0 h1
  · exact exists_1243 h0 h1
  · exact exists_1244 h0 h1
  · exact exists_1245 h0 h1
  · exact exists_1246 h0 h1
  · exact exists_1247 h0 h1
  · exact exists_1248 h0 h1
  · exact exists_1249 h0 h1
  · exact exists_1250 h0 h1

private theorem of_range (k : ℕ) (hlo : 1101 ≤ k) (hN : k ≤ 1250) (h0 : k % 3 = 2) (h1 : (2 * k + 1).Prime) :
    ∃ p : ℕ, p.Prime ∧ k ^ 2 < p ∧ p < (k + 1) ^ 2 := by
  rcases Nat.lt_or_ge k 1126 with h1126 | h1126
  · exact block_1101_1125 k hlo (Nat.lt_succ_iff.mp h1126) h0 h1
  rcases Nat.lt_or_ge k 1151 with h1151 | h1151
  · exact block_1126_1150 k h1126 (Nat.lt_succ_iff.mp h1151) h0 h1
  rcases Nat.lt_or_ge k 1176 with h1176 | h1176
  · exact block_1151_1175 k h1151 (Nat.lt_succ_iff.mp h1176) h0 h1
  rcases Nat.lt_or_ge k 1201 with h1201 | h1201
  · exact block_1176_1200 k h1176 (Nat.lt_succ_iff.mp h1201) h0 h1
  rcases Nat.lt_or_ge k 1226 with h1226 | h1226
  · exact block_1201_1225 k h1201 (Nat.lt_succ_iff.mp h1226) h0 h1
  exact block_1226_1250 k h1226 hN h0 h1

def H1 : Prop := ∀ k : ℕ, 1100 < k → k ≤ 1250 → k % 3 = 2 → (2 * k + 1).Prime → ∃ p : ℕ, p.Prime ∧ k ^ 2 < p ∧ p < (k + 1) ^ 2

def H2 : Prop := ∀ k : ℕ, 1250 < k → k % 3 = 2 → (2 * k + 1).Prime → ∃ p : ℕ, p.Prime ∧ k ^ 2 < p ∧ p < (k + 1) ^ 2

theorem H1_holds : H1 := by
  intro k hlo hhi h0 h1
  have hl : 1101 ≤ k := by omega
  exact of_range k hl hhi h0 h1

theorem main : H1 → H2 → OMA.R_oeis_a111252_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 k hlo a0 a1
  by_cases hle : k ≤ 1250
  · exact h1 k hlo hle a0 a1
  · exact h2 k (by omega) a0 a1

end OMA.R_oeis_a111252_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

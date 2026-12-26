import OMAReductions.R_oeis_a064915_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1
import Mathlib

/-! Threshold split for H2 of oeis-a064915.R1.H2.R1.H1.R1.H2.R1.H2.R1.H2.R1 at m = 1250 (cases in [1101, 1250]). -/

namespace OMA.R_oeis_a064915_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1

private theorem exists_1101 (hd : (¬ 3 ∣ 1101)) : ∃ q : ℕ, q.Prime ∧ (2 * 1101 - q * 9).Prime :=
  absurd hd (by norm_num)
private theorem exists_1102 (hd : (¬ 3 ∣ 1102)) : ∃ q : ℕ, q.Prime ∧ (2 * 1102 - q * 9).Prime :=
  ⟨7, by norm_num, by norm_num⟩
private theorem exists_1103 (hd : (¬ 3 ∣ 1103)) : ∃ q : ℕ, q.Prime ∧ (2 * 1103 - q * 9).Prime :=
  ⟨3, by norm_num, by norm_num⟩
private theorem exists_1104 (hd : (¬ 3 ∣ 1104)) : ∃ q : ℕ, q.Prime ∧ (2 * 1104 - q * 9).Prime :=
  absurd hd (by norm_num)
private theorem exists_1105 (hd : (¬ 3 ∣ 1105)) : ∃ q : ℕ, q.Prime ∧ (2 * 1105 - q * 9).Prime :=
  ⟨11, by norm_num, by norm_num⟩
private theorem exists_1106 (hd : (¬ 3 ∣ 1106)) : ∃ q : ℕ, q.Prime ∧ (2 * 1106 - q * 9).Prime :=
  ⟨11, by norm_num, by norm_num⟩
private theorem exists_1107 (hd : (¬ 3 ∣ 1107)) : ∃ q : ℕ, q.Prime ∧ (2 * 1107 - q * 9).Prime :=
  absurd hd (by norm_num)
private theorem exists_1108 (hd : (¬ 3 ∣ 1108)) : ∃ q : ℕ, q.Prime ∧ (2 * 1108 - q * 9).Prime :=
  ⟨7, by norm_num, by norm_num⟩
private theorem exists_1109 (hd : (¬ 3 ∣ 1109)) : ∃ q : ℕ, q.Prime ∧ (2 * 1109 - q * 9).Prime :=
  ⟨23, by norm_num, by norm_num⟩
private theorem exists_1110 (hd : (¬ 3 ∣ 1110)) : ∃ q : ℕ, q.Prime ∧ (2 * 1110 - q * 9).Prime :=
  absurd hd (by norm_num)
private theorem exists_1111 (hd : (¬ 3 ∣ 1111)) : ∃ q : ℕ, q.Prime ∧ (2 * 1111 - q * 9).Prime :=
  ⟨17, by norm_num, by norm_num⟩
private theorem exists_1112 (hd : (¬ 3 ∣ 1112)) : ∃ q : ℕ, q.Prime ∧ (2 * 1112 - q * 9).Prime :=
  ⟨5, by norm_num, by norm_num⟩
private theorem exists_1113 (hd : (¬ 3 ∣ 1113)) : ∃ q : ℕ, q.Prime ∧ (2 * 1113 - q * 9).Prime :=
  absurd hd (by norm_num)
private theorem exists_1114 (hd : (¬ 3 ∣ 1114)) : ∃ q : ℕ, q.Prime ∧ (2 * 1114 - q * 9).Prime :=
  ⟨11, by norm_num, by norm_num⟩
private theorem exists_1115 (hd : (¬ 3 ∣ 1115)) : ∃ q : ℕ, q.Prime ∧ (2 * 1115 - q * 9).Prime :=
  ⟨3, by norm_num, by norm_num⟩
private theorem exists_1116 (hd : (¬ 3 ∣ 1116)) : ∃ q : ℕ, q.Prime ∧ (2 * 1116 - q * 9).Prime :=
  absurd hd (by norm_num)
private theorem exists_1117 (hd : (¬ 3 ∣ 1117)) : ∃ q : ℕ, q.Prime ∧ (2 * 1117 - q * 9).Prime :=
  ⟨3, by norm_num, by norm_num⟩
private theorem exists_1118 (hd : (¬ 3 ∣ 1118)) : ∃ q : ℕ, q.Prime ∧ (2 * 1118 - q * 9).Prime :=
  ⟨11, by norm_num, by norm_num⟩
private theorem exists_1119 (hd : (¬ 3 ∣ 1119)) : ∃ q : ℕ, q.Prime ∧ (2 * 1119 - q * 9).Prime :=
  absurd hd (by norm_num)
private theorem exists_1120 (hd : (¬ 3 ∣ 1120)) : ∃ q : ℕ, q.Prime ∧ (2 * 1120 - q * 9).Prime :=
  ⟨3, by norm_num, by norm_num⟩
private theorem exists_1121 (hd : (¬ 3 ∣ 1121)) : ∃ q : ℕ, q.Prime ∧ (2 * 1121 - q * 9).Prime :=
  ⟨7, by norm_num, by norm_num⟩
private theorem exists_1122 (hd : (¬ 3 ∣ 1122)) : ∃ q : ℕ, q.Prime ∧ (2 * 1122 - q * 9).Prime :=
  absurd hd (by norm_num)
private theorem exists_1123 (hd : (¬ 3 ∣ 1123)) : ∃ q : ℕ, q.Prime ∧ (2 * 1123 - q * 9).Prime :=
  ⟨13, by norm_num, by norm_num⟩
private theorem exists_1124 (hd : (¬ 3 ∣ 1124)) : ∃ q : ℕ, q.Prime ∧ (2 * 1124 - q * 9).Prime :=
  ⟨3, by norm_num, by norm_num⟩
private theorem exists_1125 (hd : (¬ 3 ∣ 1125)) : ∃ q : ℕ, q.Prime ∧ (2 * 1125 - q * 9).Prime :=
  absurd hd (by norm_num)
private theorem exists_1126 (hd : (¬ 3 ∣ 1126)) : ∃ q : ℕ, q.Prime ∧ (2 * 1126 - q * 9).Prime :=
  ⟨5, by norm_num, by norm_num⟩
private theorem exists_1127 (hd : (¬ 3 ∣ 1127)) : ∃ q : ℕ, q.Prime ∧ (2 * 1127 - q * 9).Prime :=
  ⟨13, by norm_num, by norm_num⟩
private theorem exists_1128 (hd : (¬ 3 ∣ 1128)) : ∃ q : ℕ, q.Prime ∧ (2 * 1128 - q * 9).Prime :=
  absurd hd (by norm_num)
private theorem exists_1129 (hd : (¬ 3 ∣ 1129)) : ∃ q : ℕ, q.Prime ∧ (2 * 1129 - q * 9).Prime :=
  ⟨5, by norm_num, by norm_num⟩
private theorem exists_1130 (hd : (¬ 3 ∣ 1130)) : ∃ q : ℕ, q.Prime ∧ (2 * 1130 - q * 9).Prime :=
  ⟨11, by norm_num, by norm_num⟩
private theorem exists_1131 (hd : (¬ 3 ∣ 1131)) : ∃ q : ℕ, q.Prime ∧ (2 * 1131 - q * 9).Prime :=
  absurd hd (by norm_num)
private theorem exists_1132 (hd : (¬ 3 ∣ 1132)) : ∃ q : ℕ, q.Prime ∧ (2 * 1132 - q * 9).Prime :=
  ⟨3, by norm_num, by norm_num⟩
private theorem exists_1133 (hd : (¬ 3 ∣ 1133)) : ∃ q : ℕ, q.Prime ∧ (2 * 1133 - q * 9).Prime :=
  ⟨3, by norm_num, by norm_num⟩
private theorem exists_1134 (hd : (¬ 3 ∣ 1134)) : ∃ q : ℕ, q.Prime ∧ (2 * 1134 - q * 9).Prime :=
  absurd hd (by norm_num)
private theorem exists_1135 (hd : (¬ 3 ∣ 1135)) : ∃ q : ℕ, q.Prime ∧ (2 * 1135 - q * 9).Prime :=
  ⟨3, by norm_num, by norm_num⟩
private theorem exists_1136 (hd : (¬ 3 ∣ 1136)) : ∃ q : ℕ, q.Prime ∧ (2 * 1136 - q * 9).Prime :=
  ⟨29, by norm_num, by norm_num⟩
private theorem exists_1137 (hd : (¬ 3 ∣ 1137)) : ∃ q : ℕ, q.Prime ∧ (2 * 1137 - q * 9).Prime :=
  absurd hd (by norm_num)
private theorem exists_1138 (hd : (¬ 3 ∣ 1138)) : ∃ q : ℕ, q.Prime ∧ (2 * 1138 - q * 9).Prime :=
  ⟨7, by norm_num, by norm_num⟩
private theorem exists_1139 (hd : (¬ 3 ∣ 1139)) : ∃ q : ℕ, q.Prime ∧ (2 * 1139 - q * 9).Prime :=
  ⟨3, by norm_num, by norm_num⟩
private theorem exists_1140 (hd : (¬ 3 ∣ 1140)) : ∃ q : ℕ, q.Prime ∧ (2 * 1140 - q * 9).Prime :=
  absurd hd (by norm_num)
private theorem exists_1141 (hd : (¬ 3 ∣ 1141)) : ∃ q : ℕ, q.Prime ∧ (2 * 1141 - q * 9).Prime :=
  ⟨5, by norm_num, by norm_num⟩
private theorem exists_1142 (hd : (¬ 3 ∣ 1142)) : ∃ q : ℕ, q.Prime ∧ (2 * 1142 - q * 9).Prime :=
  ⟨5, by norm_num, by norm_num⟩
private theorem exists_1143 (hd : (¬ 3 ∣ 1143)) : ∃ q : ℕ, q.Prime ∧ (2 * 1143 - q * 9).Prime :=
  absurd hd (by norm_num)
private theorem exists_1144 (hd : (¬ 3 ∣ 1144)) : ∃ q : ℕ, q.Prime ∧ (2 * 1144 - q * 9).Prime :=
  ⟨5, by norm_num, by norm_num⟩
private theorem exists_1145 (hd : (¬ 3 ∣ 1145)) : ∃ q : ℕ, q.Prime ∧ (2 * 1145 - q * 9).Prime :=
  ⟨17, by norm_num, by norm_num⟩
private theorem exists_1146 (hd : (¬ 3 ∣ 1146)) : ∃ q : ℕ, q.Prime ∧ (2 * 1146 - q * 9).Prime :=
  absurd hd (by norm_num)
private theorem exists_1147 (hd : (¬ 3 ∣ 1147)) : ∃ q : ℕ, q.Prime ∧ (2 * 1147 - q * 9).Prime :=
  ⟨3, by norm_num, by norm_num⟩
private theorem exists_1148 (hd : (¬ 3 ∣ 1148)) : ∃ q : ℕ, q.Prime ∧ (2 * 1148 - q * 9).Prime :=
  ⟨3, by norm_num, by norm_num⟩
private theorem exists_1149 (hd : (¬ 3 ∣ 1149)) : ∃ q : ℕ, q.Prime ∧ (2 * 1149 - q * 9).Prime :=
  absurd hd (by norm_num)
private theorem exists_1150 (hd : (¬ 3 ∣ 1150)) : ∃ q : ℕ, q.Prime ∧ (2 * 1150 - q * 9).Prime :=
  ⟨3, by norm_num, by norm_num⟩
private theorem exists_1151 (hd : (¬ 3 ∣ 1151)) : ∃ q : ℕ, q.Prime ∧ (2 * 1151 - q * 9).Prime :=
  ⟨7, by norm_num, by norm_num⟩
private theorem exists_1152 (hd : (¬ 3 ∣ 1152)) : ∃ q : ℕ, q.Prime ∧ (2 * 1152 - q * 9).Prime :=
  absurd hd (by norm_num)
private theorem exists_1153 (hd : (¬ 3 ∣ 1153)) : ∃ q : ℕ, q.Prime ∧ (2 * 1153 - q * 9).Prime :=
  ⟨7, by norm_num, by norm_num⟩
private theorem exists_1154 (hd : (¬ 3 ∣ 1154)) : ∃ q : ℕ, q.Prime ∧ (2 * 1154 - q * 9).Prime :=
  ⟨3, by norm_num, by norm_num⟩
private theorem exists_1155 (hd : (¬ 3 ∣ 1155)) : ∃ q : ℕ, q.Prime ∧ (2 * 1155 - q * 9).Prime :=
  absurd hd (by norm_num)
private theorem exists_1156 (hd : (¬ 3 ∣ 1156)) : ∃ q : ℕ, q.Prime ∧ (2 * 1156 - q * 9).Prime :=
  ⟨5, by norm_num, by norm_num⟩
private theorem exists_1157 (hd : (¬ 3 ∣ 1157)) : ∃ q : ℕ, q.Prime ∧ (2 * 1157 - q * 9).Prime :=
  ⟨3, by norm_num, by norm_num⟩
private theorem exists_1158 (hd : (¬ 3 ∣ 1158)) : ∃ q : ℕ, q.Prime ∧ (2 * 1158 - q * 9).Prime :=
  absurd hd (by norm_num)
private theorem exists_1159 (hd : (¬ 3 ∣ 1159)) : ∃ q : ℕ, q.Prime ∧ (2 * 1159 - q * 9).Prime :=
  ⟨5, by norm_num, by norm_num⟩
private theorem exists_1160 (hd : (¬ 3 ∣ 1160)) : ∃ q : ℕ, q.Prime ∧ (2 * 1160 - q * 9).Prime :=
  ⟨3, by norm_num, by norm_num⟩
private theorem exists_1161 (hd : (¬ 3 ∣ 1161)) : ∃ q : ℕ, q.Prime ∧ (2 * 1161 - q * 9).Prime :=
  absurd hd (by norm_num)
private theorem exists_1162 (hd : (¬ 3 ∣ 1162)) : ∃ q : ℕ, q.Prime ∧ (2 * 1162 - q * 9).Prime :=
  ⟨3, by norm_num, by norm_num⟩
private theorem exists_1163 (hd : (¬ 3 ∣ 1163)) : ∃ q : ℕ, q.Prime ∧ (2 * 1163 - q * 9).Prime :=
  ⟨5, by norm_num, by norm_num⟩
private theorem exists_1164 (hd : (¬ 3 ∣ 1164)) : ∃ q : ℕ, q.Prime ∧ (2 * 1164 - q * 9).Prime :=
  absurd hd (by norm_num)
private theorem exists_1165 (hd : (¬ 3 ∣ 1165)) : ∃ q : ℕ, q.Prime ∧ (2 * 1165 - q * 9).Prime :=
  ⟨7, by norm_num, by norm_num⟩
private theorem exists_1166 (hd : (¬ 3 ∣ 1166)) : ∃ q : ℕ, q.Prime ∧ (2 * 1166 - q * 9).Prime :=
  ⟨5, by norm_num, by norm_num⟩
private theorem exists_1167 (hd : (¬ 3 ∣ 1167)) : ∃ q : ℕ, q.Prime ∧ (2 * 1167 - q * 9).Prime :=
  absurd hd (by norm_num)
private theorem exists_1168 (hd : (¬ 3 ∣ 1168)) : ∃ q : ℕ, q.Prime ∧ (2 * 1168 - q * 9).Prime :=
  ⟨3, by norm_num, by norm_num⟩
private theorem exists_1169 (hd : (¬ 3 ∣ 1169)) : ∃ q : ℕ, q.Prime ∧ (2 * 1169 - q * 9).Prime :=
  ⟨3, by norm_num, by norm_num⟩
private theorem exists_1170 (hd : (¬ 3 ∣ 1170)) : ∃ q : ℕ, q.Prime ∧ (2 * 1170 - q * 9).Prime :=
  absurd hd (by norm_num)
private theorem exists_1171 (hd : (¬ 3 ∣ 1171)) : ∃ q : ℕ, q.Prime ∧ (2 * 1171 - q * 9).Prime :=
  ⟨5, by norm_num, by norm_num⟩
private theorem exists_1172 (hd : (¬ 3 ∣ 1172)) : ∃ q : ℕ, q.Prime ∧ (2 * 1172 - q * 9).Prime :=
  ⟨7, by norm_num, by norm_num⟩
private theorem exists_1173 (hd : (¬ 3 ∣ 1173)) : ∃ q : ℕ, q.Prime ∧ (2 * 1173 - q * 9).Prime :=
  absurd hd (by norm_num)
private theorem exists_1174 (hd : (¬ 3 ∣ 1174)) : ∃ q : ℕ, q.Prime ∧ (2 * 1174 - q * 9).Prime :=
  ⟨23, by norm_num, by norm_num⟩
private theorem exists_1175 (hd : (¬ 3 ∣ 1175)) : ∃ q : ℕ, q.Prime ∧ (2 * 1175 - q * 9).Prime :=
  ⟨7, by norm_num, by norm_num⟩
private theorem exists_1176 (hd : (¬ 3 ∣ 1176)) : ∃ q : ℕ, q.Prime ∧ (2 * 1176 - q * 9).Prime :=
  absurd hd (by norm_num)
private theorem exists_1177 (hd : (¬ 3 ∣ 1177)) : ∃ q : ℕ, q.Prime ∧ (2 * 1177 - q * 9).Prime :=
  ⟨5, by norm_num, by norm_num⟩
private theorem exists_1178 (hd : (¬ 3 ∣ 1178)) : ∃ q : ℕ, q.Prime ∧ (2 * 1178 - q * 9).Prime :=
  ⟨5, by norm_num, by norm_num⟩
private theorem exists_1179 (hd : (¬ 3 ∣ 1179)) : ∃ q : ℕ, q.Prime ∧ (2 * 1179 - q * 9).Prime :=
  absurd hd (by norm_num)
private theorem exists_1180 (hd : (¬ 3 ∣ 1180)) : ∃ q : ℕ, q.Prime ∧ (2 * 1180 - q * 9).Prime :=
  ⟨3, by norm_num, by norm_num⟩
private theorem exists_1181 (hd : (¬ 3 ∣ 1181)) : ∃ q : ℕ, q.Prime ∧ (2 * 1181 - q * 9).Prime :=
  ⟨31, by norm_num, by norm_num⟩
private theorem exists_1182 (hd : (¬ 3 ∣ 1182)) : ∃ q : ℕ, q.Prime ∧ (2 * 1182 - q * 9).Prime :=
  absurd hd (by norm_num)
private theorem exists_1183 (hd : (¬ 3 ∣ 1183)) : ∃ q : ℕ, q.Prime ∧ (2 * 1183 - q * 9).Prime :=
  ⟨3, by norm_num, by norm_num⟩
private theorem exists_1184 (hd : (¬ 3 ∣ 1184)) : ∃ q : ℕ, q.Prime ∧ (2 * 1184 - q * 9).Prime :=
  ⟨3, by norm_num, by norm_num⟩
private theorem exists_1185 (hd : (¬ 3 ∣ 1185)) : ∃ q : ℕ, q.Prime ∧ (2 * 1185 - q * 9).Prime :=
  absurd hd (by norm_num)
private theorem exists_1186 (hd : (¬ 3 ∣ 1186)) : ∃ q : ℕ, q.Prime ∧ (2 * 1186 - q * 9).Prime :=
  ⟨7, by norm_num, by norm_num⟩
private theorem exists_1187 (hd : (¬ 3 ∣ 1187)) : ∃ q : ℕ, q.Prime ∧ (2 * 1187 - q * 9).Prime :=
  ⟨3, by norm_num, by norm_num⟩
private theorem exists_1188 (hd : (¬ 3 ∣ 1188)) : ∃ q : ℕ, q.Prime ∧ (2 * 1188 - q * 9).Prime :=
  absurd hd (by norm_num)
private theorem exists_1189 (hd : (¬ 3 ∣ 1189)) : ∃ q : ℕ, q.Prime ∧ (2 * 1189 - q * 9).Prime :=
  ⟨3, by norm_num, by norm_num⟩
private theorem exists_1190 (hd : (¬ 3 ∣ 1190)) : ∃ q : ℕ, q.Prime ∧ (2 * 1190 - q * 9).Prime :=
  ⟨11, by norm_num, by norm_num⟩
private theorem exists_1191 (hd : (¬ 3 ∣ 1191)) : ∃ q : ℕ, q.Prime ∧ (2 * 1191 - q * 9).Prime :=
  absurd hd (by norm_num)
private theorem exists_1192 (hd : (¬ 3 ∣ 1192)) : ∃ q : ℕ, q.Prime ∧ (2 * 1192 - q * 9).Prime :=
  ⟨3, by norm_num, by norm_num⟩
private theorem exists_1193 (hd : (¬ 3 ∣ 1193)) : ∃ q : ℕ, q.Prime ∧ (2 * 1193 - q * 9).Prime :=
  ⟨5, by norm_num, by norm_num⟩
private theorem exists_1194 (hd : (¬ 3 ∣ 1194)) : ∃ q : ℕ, q.Prime ∧ (2 * 1194 - q * 9).Prime :=
  absurd hd (by norm_num)
private theorem exists_1195 (hd : (¬ 3 ∣ 1195)) : ∃ q : ℕ, q.Prime ∧ (2 * 1195 - q * 9).Prime :=
  ⟨13, by norm_num, by norm_num⟩
private theorem exists_1196 (hd : (¬ 3 ∣ 1196)) : ∃ q : ℕ, q.Prime ∧ (2 * 1196 - q * 9).Prime :=
  ⟨5, by norm_num, by norm_num⟩
private theorem exists_1197 (hd : (¬ 3 ∣ 1197)) : ∃ q : ℕ, q.Prime ∧ (2 * 1197 - q * 9).Prime :=
  absurd hd (by norm_num)
private theorem exists_1198 (hd : (¬ 3 ∣ 1198)) : ∃ q : ℕ, q.Prime ∧ (2 * 1198 - q * 9).Prime :=
  ⟨5, by norm_num, by norm_num⟩
private theorem exists_1199 (hd : (¬ 3 ∣ 1199)) : ∃ q : ℕ, q.Prime ∧ (2 * 1199 - q * 9).Prime :=
  ⟨3, by norm_num, by norm_num⟩
private theorem exists_1200 (hd : (¬ 3 ∣ 1200)) : ∃ q : ℕ, q.Prime ∧ (2 * 1200 - q * 9).Prime :=
  absurd hd (by norm_num)
private theorem exists_1201 (hd : (¬ 3 ∣ 1201)) : ∃ q : ℕ, q.Prime ∧ (2 * 1201 - q * 9).Prime :=
  ⟨5, by norm_num, by norm_num⟩
private theorem exists_1202 (hd : (¬ 3 ∣ 1202)) : ∃ q : ℕ, q.Prime ∧ (2 * 1202 - q * 9).Prime :=
  ⟨3, by norm_num, by norm_num⟩
private theorem exists_1203 (hd : (¬ 3 ∣ 1203)) : ∃ q : ℕ, q.Prime ∧ (2 * 1203 - q * 9).Prime :=
  absurd hd (by norm_num)
private theorem exists_1204 (hd : (¬ 3 ∣ 1204)) : ∃ q : ℕ, q.Prime ∧ (2 * 1204 - q * 9).Prime :=
  ⟨3, by norm_num, by norm_num⟩
private theorem exists_1205 (hd : (¬ 3 ∣ 1205)) : ∃ q : ℕ, q.Prime ∧ (2 * 1205 - q * 9).Prime :=
  ⟨3, by norm_num, by norm_num⟩
private theorem exists_1206 (hd : (¬ 3 ∣ 1206)) : ∃ q : ℕ, q.Prime ∧ (2 * 1206 - q * 9).Prime :=
  absurd hd (by norm_num)
private theorem exists_1207 (hd : (¬ 3 ∣ 1207)) : ∃ q : ℕ, q.Prime ∧ (2 * 1207 - q * 9).Prime :=
  ⟨7, by norm_num, by norm_num⟩
private theorem exists_1208 (hd : (¬ 3 ∣ 1208)) : ∃ q : ℕ, q.Prime ∧ (2 * 1208 - q * 9).Prime :=
  ⟨3, by norm_num, by norm_num⟩
private theorem exists_1209 (hd : (¬ 3 ∣ 1209)) : ∃ q : ℕ, q.Prime ∧ (2 * 1209 - q * 9).Prime :=
  absurd hd (by norm_num)
private theorem exists_1210 (hd : (¬ 3 ∣ 1210)) : ∃ q : ℕ, q.Prime ∧ (2 * 1210 - q * 9).Prime :=
  ⟨3, by norm_num, by norm_num⟩
private theorem exists_1211 (hd : (¬ 3 ∣ 1211)) : ∃ q : ℕ, q.Prime ∧ (2 * 1211 - q * 9).Prime :=
  ⟨5, by norm_num, by norm_num⟩
private theorem exists_1212 (hd : (¬ 3 ∣ 1212)) : ∃ q : ℕ, q.Prime ∧ (2 * 1212 - q * 9).Prime :=
  absurd hd (by norm_num)
private theorem exists_1213 (hd : (¬ 3 ∣ 1213)) : ∃ q : ℕ, q.Prime ∧ (2 * 1213 - q * 9).Prime :=
  ⟨3, by norm_num, by norm_num⟩
private theorem exists_1214 (hd : (¬ 3 ∣ 1214)) : ∃ q : ℕ, q.Prime ∧ (2 * 1214 - q * 9).Prime :=
  ⟨5, by norm_num, by norm_num⟩
private theorem exists_1215 (hd : (¬ 3 ∣ 1215)) : ∃ q : ℕ, q.Prime ∧ (2 * 1215 - q * 9).Prime :=
  absurd hd (by norm_num)
private theorem exists_1216 (hd : (¬ 3 ∣ 1216)) : ∃ q : ℕ, q.Prime ∧ (2 * 1216 - q * 9).Prime :=
  ⟨11, by norm_num, by norm_num⟩
private theorem exists_1217 (hd : (¬ 3 ∣ 1217)) : ∃ q : ℕ, q.Prime ∧ (2 * 1217 - q * 9).Prime :=
  ⟨5, by norm_num, by norm_num⟩
private theorem exists_1218 (hd : (¬ 3 ∣ 1218)) : ∃ q : ℕ, q.Prime ∧ (2 * 1218 - q * 9).Prime :=
  absurd hd (by norm_num)
private theorem exists_1219 (hd : (¬ 3 ∣ 1219)) : ∃ q : ℕ, q.Prime ∧ (2 * 1219 - q * 9).Prime :=
  ⟨3, by norm_num, by norm_num⟩
private theorem exists_1220 (hd : (¬ 3 ∣ 1220)) : ∃ q : ℕ, q.Prime ∧ (2 * 1220 - q * 9).Prime :=
  ⟨7, by norm_num, by norm_num⟩
private theorem exists_1221 (hd : (¬ 3 ∣ 1221)) : ∃ q : ℕ, q.Prime ∧ (2 * 1221 - q * 9).Prime :=
  absurd hd (by norm_num)
private theorem exists_1222 (hd : (¬ 3 ∣ 1222)) : ∃ q : ℕ, q.Prime ∧ (2 * 1222 - q * 9).Prime :=
  ⟨3, by norm_num, by norm_num⟩
private theorem exists_1223 (hd : (¬ 3 ∣ 1223)) : ∃ q : ℕ, q.Prime ∧ (2 * 1223 - q * 9).Prime :=
  ⟨7, by norm_num, by norm_num⟩
private theorem exists_1224 (hd : (¬ 3 ∣ 1224)) : ∃ q : ℕ, q.Prime ∧ (2 * 1224 - q * 9).Prime :=
  absurd hd (by norm_num)
private theorem exists_1225 (hd : (¬ 3 ∣ 1225)) : ∃ q : ℕ, q.Prime ∧ (2 * 1225 - q * 9).Prime :=
  ⟨3, by norm_num, by norm_num⟩
private theorem exists_1226 (hd : (¬ 3 ∣ 1226)) : ∃ q : ℕ, q.Prime ∧ (2 * 1226 - q * 9).Prime :=
  ⟨7, by norm_num, by norm_num⟩
private theorem exists_1227 (hd : (¬ 3 ∣ 1227)) : ∃ q : ℕ, q.Prime ∧ (2 * 1227 - q * 9).Prime :=
  absurd hd (by norm_num)
private theorem exists_1228 (hd : (¬ 3 ∣ 1228)) : ∃ q : ℕ, q.Prime ∧ (2 * 1228 - q * 9).Prime :=
  ⟨5, by norm_num, by norm_num⟩
private theorem exists_1229 (hd : (¬ 3 ∣ 1229)) : ∃ q : ℕ, q.Prime ∧ (2 * 1229 - q * 9).Prime :=
  ⟨13, by norm_num, by norm_num⟩
private theorem exists_1230 (hd : (¬ 3 ∣ 1230)) : ∃ q : ℕ, q.Prime ∧ (2 * 1230 - q * 9).Prime :=
  absurd hd (by norm_num)
private theorem exists_1231 (hd : (¬ 3 ∣ 1231)) : ∃ q : ℕ, q.Prime ∧ (2 * 1231 - q * 9).Prime :=
  ⟨5, by norm_num, by norm_num⟩
private theorem exists_1232 (hd : (¬ 3 ∣ 1232)) : ∃ q : ℕ, q.Prime ∧ (2 * 1232 - q * 9).Prime :=
  ⟨3, by norm_num, by norm_num⟩
private theorem exists_1233 (hd : (¬ 3 ∣ 1233)) : ∃ q : ℕ, q.Prime ∧ (2 * 1233 - q * 9).Prime :=
  absurd hd (by norm_num)
private theorem exists_1234 (hd : (¬ 3 ∣ 1234)) : ∃ q : ℕ, q.Prime ∧ (2 * 1234 - q * 9).Prime :=
  ⟨3, by norm_num, by norm_num⟩
private theorem exists_1235 (hd : (¬ 3 ∣ 1235)) : ∃ q : ℕ, q.Prime ∧ (2 * 1235 - q * 9).Prime :=
  ⟨11, by norm_num, by norm_num⟩
private theorem exists_1236 (hd : (¬ 3 ∣ 1236)) : ∃ q : ℕ, q.Prime ∧ (2 * 1236 - q * 9).Prime :=
  absurd hd (by norm_num)
private theorem exists_1237 (hd : (¬ 3 ∣ 1237)) : ∃ q : ℕ, q.Prime ∧ (2 * 1237 - q * 9).Prime :=
  ⟨3, by norm_num, by norm_num⟩
private theorem exists_1238 (hd : (¬ 3 ∣ 1238)) : ∃ q : ℕ, q.Prime ∧ (2 * 1238 - q * 9).Prime :=
  ⟨11, by norm_num, by norm_num⟩
private theorem exists_1239 (hd : (¬ 3 ∣ 1239)) : ∃ q : ℕ, q.Prime ∧ (2 * 1239 - q * 9).Prime :=
  absurd hd (by norm_num)
private theorem exists_1240 (hd : (¬ 3 ∣ 1240)) : ∃ q : ℕ, q.Prime ∧ (2 * 1240 - q * 9).Prime :=
  ⟨7, by norm_num, by norm_num⟩
private theorem exists_1241 (hd : (¬ 3 ∣ 1241)) : ∃ q : ℕ, q.Prime ∧ (2 * 1241 - q * 9).Prime :=
  ⟨5, by norm_num, by norm_num⟩
private theorem exists_1242 (hd : (¬ 3 ∣ 1242)) : ∃ q : ℕ, q.Prime ∧ (2 * 1242 - q * 9).Prime :=
  absurd hd (by norm_num)
private theorem exists_1243 (hd : (¬ 3 ∣ 1243)) : ∃ q : ℕ, q.Prime ∧ (2 * 1243 - q * 9).Prime :=
  ⟨3, by norm_num, by norm_num⟩
private theorem exists_1244 (hd : (¬ 3 ∣ 1244)) : ∃ q : ℕ, q.Prime ∧ (2 * 1244 - q * 9).Prime :=
  ⟨11, by norm_num, by norm_num⟩
private theorem exists_1245 (hd : (¬ 3 ∣ 1245)) : ∃ q : ℕ, q.Prime ∧ (2 * 1245 - q * 9).Prime :=
  absurd hd (by norm_num)
private theorem exists_1246 (hd : (¬ 3 ∣ 1246)) : ∃ q : ℕ, q.Prime ∧ (2 * 1246 - q * 9).Prime :=
  ⟨5, by norm_num, by norm_num⟩
private theorem exists_1247 (hd : (¬ 3 ∣ 1247)) : ∃ q : ℕ, q.Prime ∧ (2 * 1247 - q * 9).Prime :=
  ⟨3, by norm_num, by norm_num⟩
private theorem exists_1248 (hd : (¬ 3 ∣ 1248)) : ∃ q : ℕ, q.Prime ∧ (2 * 1248 - q * 9).Prime :=
  absurd hd (by norm_num)
private theorem exists_1249 (hd : (¬ 3 ∣ 1249)) : ∃ q : ℕ, q.Prime ∧ (2 * 1249 - q * 9).Prime :=
  ⟨11, by norm_num, by norm_num⟩
private theorem exists_1250 (hd : (¬ 3 ∣ 1250)) : ∃ q : ℕ, q.Prime ∧ (2 * 1250 - q * 9).Prime :=
  ⟨3, by norm_num, by norm_num⟩

private theorem block_1101_1125 (m : ℕ) (hlo : 1101 ≤ m) (hhi : m ≤ 1125) (h0 : (¬ 3 ∣ m)) :
    ∃ q : ℕ, q.Prime ∧ (2 * m - q * 9).Prime := by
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
private theorem block_1126_1150 (m : ℕ) (hlo : 1126 ≤ m) (hhi : m ≤ 1150) (h0 : (¬ 3 ∣ m)) :
    ∃ q : ℕ, q.Prime ∧ (2 * m - q * 9).Prime := by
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
private theorem block_1151_1175 (m : ℕ) (hlo : 1151 ≤ m) (hhi : m ≤ 1175) (h0 : (¬ 3 ∣ m)) :
    ∃ q : ℕ, q.Prime ∧ (2 * m - q * 9).Prime := by
  interval_cases m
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
private theorem block_1176_1200 (m : ℕ) (hlo : 1176 ≤ m) (hhi : m ≤ 1200) (h0 : (¬ 3 ∣ m)) :
    ∃ q : ℕ, q.Prime ∧ (2 * m - q * 9).Prime := by
  interval_cases m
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
private theorem block_1201_1225 (m : ℕ) (hlo : 1201 ≤ m) (hhi : m ≤ 1225) (h0 : (¬ 3 ∣ m)) :
    ∃ q : ℕ, q.Prime ∧ (2 * m - q * 9).Prime := by
  interval_cases m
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
  · exact exists_1217 h0
  · exact exists_1218 h0
  · exact exists_1219 h0
  · exact exists_1220 h0
  · exact exists_1221 h0
  · exact exists_1222 h0
  · exact exists_1223 h0
  · exact exists_1224 h0
  · exact exists_1225 h0
private theorem block_1226_1250 (m : ℕ) (hlo : 1226 ≤ m) (hhi : m ≤ 1250) (h0 : (¬ 3 ∣ m)) :
    ∃ q : ℕ, q.Prime ∧ (2 * m - q * 9).Prime := by
  interval_cases m
  · exact exists_1226 h0
  · exact exists_1227 h0
  · exact exists_1228 h0
  · exact exists_1229 h0
  · exact exists_1230 h0
  · exact exists_1231 h0
  · exact exists_1232 h0
  · exact exists_1233 h0
  · exact exists_1234 h0
  · exact exists_1235 h0
  · exact exists_1236 h0
  · exact exists_1237 h0
  · exact exists_1238 h0
  · exact exists_1239 h0
  · exact exists_1240 h0
  · exact exists_1241 h0
  · exact exists_1242 h0
  · exact exists_1243 h0
  · exact exists_1244 h0
  · exact exists_1245 h0
  · exact exists_1246 h0
  · exact exists_1247 h0
  · exact exists_1248 h0
  · exact exists_1249 h0
  · exact exists_1250 h0

private theorem of_range (m : ℕ) (hlo : 1101 ≤ m) (hN : m ≤ 1250) (h0 : (¬ 3 ∣ m)) :
    ∃ q : ℕ, q.Prime ∧ (2 * m - q * 9).Prime := by
  rcases Nat.lt_or_ge m 1126 with h1126 | h1126
  · exact block_1101_1125 m hlo (Nat.lt_succ_iff.mp h1126) h0
  rcases Nat.lt_or_ge m 1151 with h1151 | h1151
  · exact block_1126_1150 m h1126 (Nat.lt_succ_iff.mp h1151) h0
  rcases Nat.lt_or_ge m 1176 with h1176 | h1176
  · exact block_1151_1175 m h1151 (Nat.lt_succ_iff.mp h1176) h0
  rcases Nat.lt_or_ge m 1201 with h1201 | h1201
  · exact block_1176_1200 m h1176 (Nat.lt_succ_iff.mp h1201) h0
  rcases Nat.lt_or_ge m 1226 with h1226 | h1226
  · exact block_1201_1225 m h1201 (Nat.lt_succ_iff.mp h1226) h0
  exact block_1226_1250 m h1226 hN h0

def H1 : Prop := ∀ m : ℕ, 1100 < m → m ≤ 1250 → (¬ 3 ∣ m) → ∃ q : ℕ, q.Prime ∧ (2 * m - q * 9).Prime

def H2 : Prop := ∀ m : ℕ, 1250 < m → (¬ 3 ∣ m) → ∃ q : ℕ, q.Prime ∧ (2 * m - q * 9).Prime

theorem H1_holds : H1 := by
  intro m hlo hhi h0
  have hl : 1101 ≤ m := by omega
  exact of_range m hl hhi h0

theorem main : H1 → H2 → OMA.R_oeis_a064915_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 m hlo a0
  by_cases hle : m ≤ 1250
  · exact h1 m hlo hle a0
  · exact h2 m (by omega) a0

end OMA.R_oeis_a064915_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1

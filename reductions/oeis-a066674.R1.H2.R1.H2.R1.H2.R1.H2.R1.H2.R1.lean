import OMAReductions.R_oeis_a066674_R1_H2_R1_H2_R1_H2_R1_H2_R1
import Mathlib

/-! Threshold split for H2 of oeis-a066674.R1.H2.R1.H2.R1.H2.R1.H2.R1 at p = 1250 (cases in [1101, 1250]). -/

namespace OMA.R_oeis_a066674_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

private theorem exists_1101 (hp : Nat.Prime 1101) (h3 : 1101 % 3 = 2) : ∃ q : ℕ, q.Prime ∧ q % 1101 = 1 ∧ q < 1101 ^ 2 :=
  by exact absurd hp (by norm_num)
private theorem exists_1102 (hp : Nat.Prime 1102) (h3 : 1102 % 3 = 2) : ∃ q : ℕ, q.Prime ∧ q % 1102 = 1 ∧ q < 1102 ^ 2 :=
  by exact absurd hp (by norm_num)
private theorem exists_1103 (hp : Nat.Prime 1103) (h3 : 1103 % 3 = 2) : ∃ q : ℕ, q.Prime ∧ q % 1103 = 1 ∧ q < 1103 ^ 2 :=
  ⟨2207, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1104 (hp : Nat.Prime 1104) (h3 : 1104 % 3 = 2) : ∃ q : ℕ, q.Prime ∧ q % 1104 = 1 ∧ q < 1104 ^ 2 :=
  by exact absurd hp (by norm_num)
private theorem exists_1105 (hp : Nat.Prime 1105) (h3 : 1105 % 3 = 2) : ∃ q : ℕ, q.Prime ∧ q % 1105 = 1 ∧ q < 1105 ^ 2 :=
  by exact absurd hp (by norm_num)
private theorem exists_1106 (hp : Nat.Prime 1106) (h3 : 1106 % 3 = 2) : ∃ q : ℕ, q.Prime ∧ q % 1106 = 1 ∧ q < 1106 ^ 2 :=
  by exact absurd hp (by norm_num)
private theorem exists_1107 (hp : Nat.Prime 1107) (h3 : 1107 % 3 = 2) : ∃ q : ℕ, q.Prime ∧ q % 1107 = 1 ∧ q < 1107 ^ 2 :=
  by exact absurd hp (by norm_num)
private theorem exists_1108 (hp : Nat.Prime 1108) (h3 : 1108 % 3 = 2) : ∃ q : ℕ, q.Prime ∧ q % 1108 = 1 ∧ q < 1108 ^ 2 :=
  by exact absurd hp (by norm_num)
private theorem exists_1109 (hp : Nat.Prime 1109) (h3 : 1109 % 3 = 2) : ∃ q : ℕ, q.Prime ∧ q % 1109 = 1 ∧ q < 1109 ^ 2 :=
  ⟨13309, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1110 (hp : Nat.Prime 1110) (h3 : 1110 % 3 = 2) : ∃ q : ℕ, q.Prime ∧ q % 1110 = 1 ∧ q < 1110 ^ 2 :=
  by exact absurd hp (by norm_num)
private theorem exists_1111 (hp : Nat.Prime 1111) (h3 : 1111 % 3 = 2) : ∃ q : ℕ, q.Prime ∧ q % 1111 = 1 ∧ q < 1111 ^ 2 :=
  by exact absurd hp (by norm_num)
private theorem exists_1112 (hp : Nat.Prime 1112) (h3 : 1112 % 3 = 2) : ∃ q : ℕ, q.Prime ∧ q % 1112 = 1 ∧ q < 1112 ^ 2 :=
  by exact absurd hp (by norm_num)
private theorem exists_1113 (hp : Nat.Prime 1113) (h3 : 1113 % 3 = 2) : ∃ q : ℕ, q.Prime ∧ q % 1113 = 1 ∧ q < 1113 ^ 2 :=
  by exact absurd hp (by norm_num)
private theorem exists_1114 (hp : Nat.Prime 1114) (h3 : 1114 % 3 = 2) : ∃ q : ℕ, q.Prime ∧ q % 1114 = 1 ∧ q < 1114 ^ 2 :=
  by exact absurd hp (by norm_num)
private theorem exists_1115 (hp : Nat.Prime 1115) (h3 : 1115 % 3 = 2) : ∃ q : ℕ, q.Prime ∧ q % 1115 = 1 ∧ q < 1115 ^ 2 :=
  by exact absurd hp (by norm_num)
private theorem exists_1116 (hp : Nat.Prime 1116) (h3 : 1116 % 3 = 2) : ∃ q : ℕ, q.Prime ∧ q % 1116 = 1 ∧ q < 1116 ^ 2 :=
  by exact absurd hp (by norm_num)
private theorem exists_1117 (hp : Nat.Prime 1117) (h3 : 1117 % 3 = 2) : ∃ q : ℕ, q.Prime ∧ q % 1117 = 1 ∧ q < 1117 ^ 2 :=
  by exact absurd h3 (by norm_num)
private theorem exists_1118 (hp : Nat.Prime 1118) (h3 : 1118 % 3 = 2) : ∃ q : ℕ, q.Prime ∧ q % 1118 = 1 ∧ q < 1118 ^ 2 :=
  by exact absurd hp (by norm_num)
private theorem exists_1119 (hp : Nat.Prime 1119) (h3 : 1119 % 3 = 2) : ∃ q : ℕ, q.Prime ∧ q % 1119 = 1 ∧ q < 1119 ^ 2 :=
  by exact absurd hp (by norm_num)
private theorem exists_1120 (hp : Nat.Prime 1120) (h3 : 1120 % 3 = 2) : ∃ q : ℕ, q.Prime ∧ q % 1120 = 1 ∧ q < 1120 ^ 2 :=
  by exact absurd hp (by norm_num)
private theorem exists_1121 (hp : Nat.Prime 1121) (h3 : 1121 % 3 = 2) : ∃ q : ℕ, q.Prime ∧ q % 1121 = 1 ∧ q < 1121 ^ 2 :=
  by exact absurd hp (by norm_num)
private theorem exists_1122 (hp : Nat.Prime 1122) (h3 : 1122 % 3 = 2) : ∃ q : ℕ, q.Prime ∧ q % 1122 = 1 ∧ q < 1122 ^ 2 :=
  by exact absurd hp (by norm_num)
private theorem exists_1123 (hp : Nat.Prime 1123) (h3 : 1123 % 3 = 2) : ∃ q : ℕ, q.Prime ∧ q % 1123 = 1 ∧ q < 1123 ^ 2 :=
  by exact absurd h3 (by norm_num)
private theorem exists_1124 (hp : Nat.Prime 1124) (h3 : 1124 % 3 = 2) : ∃ q : ℕ, q.Prime ∧ q % 1124 = 1 ∧ q < 1124 ^ 2 :=
  by exact absurd hp (by norm_num)
private theorem exists_1125 (hp : Nat.Prime 1125) (h3 : 1125 % 3 = 2) : ∃ q : ℕ, q.Prime ∧ q % 1125 = 1 ∧ q < 1125 ^ 2 :=
  by exact absurd hp (by norm_num)
private theorem exists_1126 (hp : Nat.Prime 1126) (h3 : 1126 % 3 = 2) : ∃ q : ℕ, q.Prime ∧ q % 1126 = 1 ∧ q < 1126 ^ 2 :=
  by exact absurd hp (by norm_num)
private theorem exists_1127 (hp : Nat.Prime 1127) (h3 : 1127 % 3 = 2) : ∃ q : ℕ, q.Prime ∧ q % 1127 = 1 ∧ q < 1127 ^ 2 :=
  by exact absurd hp (by norm_num)
private theorem exists_1128 (hp : Nat.Prime 1128) (h3 : 1128 % 3 = 2) : ∃ q : ℕ, q.Prime ∧ q % 1128 = 1 ∧ q < 1128 ^ 2 :=
  by exact absurd hp (by norm_num)
private theorem exists_1129 (hp : Nat.Prime 1129) (h3 : 1129 % 3 = 2) : ∃ q : ℕ, q.Prime ∧ q % 1129 = 1 ∧ q < 1129 ^ 2 :=
  by exact absurd h3 (by norm_num)
private theorem exists_1130 (hp : Nat.Prime 1130) (h3 : 1130 % 3 = 2) : ∃ q : ℕ, q.Prime ∧ q % 1130 = 1 ∧ q < 1130 ^ 2 :=
  by exact absurd hp (by norm_num)
private theorem exists_1131 (hp : Nat.Prime 1131) (h3 : 1131 % 3 = 2) : ∃ q : ℕ, q.Prime ∧ q % 1131 = 1 ∧ q < 1131 ^ 2 :=
  by exact absurd hp (by norm_num)
private theorem exists_1132 (hp : Nat.Prime 1132) (h3 : 1132 % 3 = 2) : ∃ q : ℕ, q.Prime ∧ q % 1132 = 1 ∧ q < 1132 ^ 2 :=
  by exact absurd hp (by norm_num)
private theorem exists_1133 (hp : Nat.Prime 1133) (h3 : 1133 % 3 = 2) : ∃ q : ℕ, q.Prime ∧ q % 1133 = 1 ∧ q < 1133 ^ 2 :=
  by exact absurd hp (by norm_num)
private theorem exists_1134 (hp : Nat.Prime 1134) (h3 : 1134 % 3 = 2) : ∃ q : ℕ, q.Prime ∧ q % 1134 = 1 ∧ q < 1134 ^ 2 :=
  by exact absurd hp (by norm_num)
private theorem exists_1135 (hp : Nat.Prime 1135) (h3 : 1135 % 3 = 2) : ∃ q : ℕ, q.Prime ∧ q % 1135 = 1 ∧ q < 1135 ^ 2 :=
  by exact absurd hp (by norm_num)
private theorem exists_1136 (hp : Nat.Prime 1136) (h3 : 1136 % 3 = 2) : ∃ q : ℕ, q.Prime ∧ q % 1136 = 1 ∧ q < 1136 ^ 2 :=
  by exact absurd hp (by norm_num)
private theorem exists_1137 (hp : Nat.Prime 1137) (h3 : 1137 % 3 = 2) : ∃ q : ℕ, q.Prime ∧ q % 1137 = 1 ∧ q < 1137 ^ 2 :=
  by exact absurd hp (by norm_num)
private theorem exists_1138 (hp : Nat.Prime 1138) (h3 : 1138 % 3 = 2) : ∃ q : ℕ, q.Prime ∧ q % 1138 = 1 ∧ q < 1138 ^ 2 :=
  by exact absurd hp (by norm_num)
private theorem exists_1139 (hp : Nat.Prime 1139) (h3 : 1139 % 3 = 2) : ∃ q : ℕ, q.Prime ∧ q % 1139 = 1 ∧ q < 1139 ^ 2 :=
  by exact absurd hp (by norm_num)
private theorem exists_1140 (hp : Nat.Prime 1140) (h3 : 1140 % 3 = 2) : ∃ q : ℕ, q.Prime ∧ q % 1140 = 1 ∧ q < 1140 ^ 2 :=
  by exact absurd hp (by norm_num)
private theorem exists_1141 (hp : Nat.Prime 1141) (h3 : 1141 % 3 = 2) : ∃ q : ℕ, q.Prime ∧ q % 1141 = 1 ∧ q < 1141 ^ 2 :=
  by exact absurd hp (by norm_num)
private theorem exists_1142 (hp : Nat.Prime 1142) (h3 : 1142 % 3 = 2) : ∃ q : ℕ, q.Prime ∧ q % 1142 = 1 ∧ q < 1142 ^ 2 :=
  by exact absurd hp (by norm_num)
private theorem exists_1143 (hp : Nat.Prime 1143) (h3 : 1143 % 3 = 2) : ∃ q : ℕ, q.Prime ∧ q % 1143 = 1 ∧ q < 1143 ^ 2 :=
  by exact absurd hp (by norm_num)
private theorem exists_1144 (hp : Nat.Prime 1144) (h3 : 1144 % 3 = 2) : ∃ q : ℕ, q.Prime ∧ q % 1144 = 1 ∧ q < 1144 ^ 2 :=
  by exact absurd hp (by norm_num)
private theorem exists_1145 (hp : Nat.Prime 1145) (h3 : 1145 % 3 = 2) : ∃ q : ℕ, q.Prime ∧ q % 1145 = 1 ∧ q < 1145 ^ 2 :=
  by exact absurd hp (by norm_num)
private theorem exists_1146 (hp : Nat.Prime 1146) (h3 : 1146 % 3 = 2) : ∃ q : ℕ, q.Prime ∧ q % 1146 = 1 ∧ q < 1146 ^ 2 :=
  by exact absurd hp (by norm_num)
private theorem exists_1147 (hp : Nat.Prime 1147) (h3 : 1147 % 3 = 2) : ∃ q : ℕ, q.Prime ∧ q % 1147 = 1 ∧ q < 1147 ^ 2 :=
  by exact absurd hp (by norm_num)
private theorem exists_1148 (hp : Nat.Prime 1148) (h3 : 1148 % 3 = 2) : ∃ q : ℕ, q.Prime ∧ q % 1148 = 1 ∧ q < 1148 ^ 2 :=
  by exact absurd hp (by norm_num)
private theorem exists_1149 (hp : Nat.Prime 1149) (h3 : 1149 % 3 = 2) : ∃ q : ℕ, q.Prime ∧ q % 1149 = 1 ∧ q < 1149 ^ 2 :=
  by exact absurd hp (by norm_num)
private theorem exists_1150 (hp : Nat.Prime 1150) (h3 : 1150 % 3 = 2) : ∃ q : ℕ, q.Prime ∧ q % 1150 = 1 ∧ q < 1150 ^ 2 :=
  by exact absurd hp (by norm_num)
private theorem exists_1151 (hp : Nat.Prime 1151) (h3 : 1151 % 3 = 2) : ∃ q : ℕ, q.Prime ∧ q % 1151 = 1 ∧ q < 1151 ^ 2 :=
  ⟨6907, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1152 (hp : Nat.Prime 1152) (h3 : 1152 % 3 = 2) : ∃ q : ℕ, q.Prime ∧ q % 1152 = 1 ∧ q < 1152 ^ 2 :=
  by exact absurd hp (by norm_num)
private theorem exists_1153 (hp : Nat.Prime 1153) (h3 : 1153 % 3 = 2) : ∃ q : ℕ, q.Prime ∧ q % 1153 = 1 ∧ q < 1153 ^ 2 :=
  by exact absurd h3 (by norm_num)
private theorem exists_1154 (hp : Nat.Prime 1154) (h3 : 1154 % 3 = 2) : ∃ q : ℕ, q.Prime ∧ q % 1154 = 1 ∧ q < 1154 ^ 2 :=
  by exact absurd hp (by norm_num)
private theorem exists_1155 (hp : Nat.Prime 1155) (h3 : 1155 % 3 = 2) : ∃ q : ℕ, q.Prime ∧ q % 1155 = 1 ∧ q < 1155 ^ 2 :=
  by exact absurd hp (by norm_num)
private theorem exists_1156 (hp : Nat.Prime 1156) (h3 : 1156 % 3 = 2) : ∃ q : ℕ, q.Prime ∧ q % 1156 = 1 ∧ q < 1156 ^ 2 :=
  by exact absurd hp (by norm_num)
private theorem exists_1157 (hp : Nat.Prime 1157) (h3 : 1157 % 3 = 2) : ∃ q : ℕ, q.Prime ∧ q % 1157 = 1 ∧ q < 1157 ^ 2 :=
  by exact absurd hp (by norm_num)
private theorem exists_1158 (hp : Nat.Prime 1158) (h3 : 1158 % 3 = 2) : ∃ q : ℕ, q.Prime ∧ q % 1158 = 1 ∧ q < 1158 ^ 2 :=
  by exact absurd hp (by norm_num)
private theorem exists_1159 (hp : Nat.Prime 1159) (h3 : 1159 % 3 = 2) : ∃ q : ℕ, q.Prime ∧ q % 1159 = 1 ∧ q < 1159 ^ 2 :=
  by exact absurd hp (by norm_num)
private theorem exists_1160 (hp : Nat.Prime 1160) (h3 : 1160 % 3 = 2) : ∃ q : ℕ, q.Prime ∧ q % 1160 = 1 ∧ q < 1160 ^ 2 :=
  by exact absurd hp (by norm_num)
private theorem exists_1161 (hp : Nat.Prime 1161) (h3 : 1161 % 3 = 2) : ∃ q : ℕ, q.Prime ∧ q % 1161 = 1 ∧ q < 1161 ^ 2 :=
  by exact absurd hp (by norm_num)
private theorem exists_1162 (hp : Nat.Prime 1162) (h3 : 1162 % 3 = 2) : ∃ q : ℕ, q.Prime ∧ q % 1162 = 1 ∧ q < 1162 ^ 2 :=
  by exact absurd hp (by norm_num)
private theorem exists_1163 (hp : Nat.Prime 1163) (h3 : 1163 % 3 = 2) : ∃ q : ℕ, q.Prime ∧ q % 1163 = 1 ∧ q < 1163 ^ 2 :=
  ⟨37217, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1164 (hp : Nat.Prime 1164) (h3 : 1164 % 3 = 2) : ∃ q : ℕ, q.Prime ∧ q % 1164 = 1 ∧ q < 1164 ^ 2 :=
  by exact absurd hp (by norm_num)
private theorem exists_1165 (hp : Nat.Prime 1165) (h3 : 1165 % 3 = 2) : ∃ q : ℕ, q.Prime ∧ q % 1165 = 1 ∧ q < 1165 ^ 2 :=
  by exact absurd hp (by norm_num)
private theorem exists_1166 (hp : Nat.Prime 1166) (h3 : 1166 % 3 = 2) : ∃ q : ℕ, q.Prime ∧ q % 1166 = 1 ∧ q < 1166 ^ 2 :=
  by exact absurd hp (by norm_num)
private theorem exists_1167 (hp : Nat.Prime 1167) (h3 : 1167 % 3 = 2) : ∃ q : ℕ, q.Prime ∧ q % 1167 = 1 ∧ q < 1167 ^ 2 :=
  by exact absurd hp (by norm_num)
private theorem exists_1168 (hp : Nat.Prime 1168) (h3 : 1168 % 3 = 2) : ∃ q : ℕ, q.Prime ∧ q % 1168 = 1 ∧ q < 1168 ^ 2 :=
  by exact absurd hp (by norm_num)
private theorem exists_1169 (hp : Nat.Prime 1169) (h3 : 1169 % 3 = 2) : ∃ q : ℕ, q.Prime ∧ q % 1169 = 1 ∧ q < 1169 ^ 2 :=
  by exact absurd hp (by norm_num)
private theorem exists_1170 (hp : Nat.Prime 1170) (h3 : 1170 % 3 = 2) : ∃ q : ℕ, q.Prime ∧ q % 1170 = 1 ∧ q < 1170 ^ 2 :=
  by exact absurd hp (by norm_num)
private theorem exists_1171 (hp : Nat.Prime 1171) (h3 : 1171 % 3 = 2) : ∃ q : ℕ, q.Prime ∧ q % 1171 = 1 ∧ q < 1171 ^ 2 :=
  by exact absurd h3 (by norm_num)
private theorem exists_1172 (hp : Nat.Prime 1172) (h3 : 1172 % 3 = 2) : ∃ q : ℕ, q.Prime ∧ q % 1172 = 1 ∧ q < 1172 ^ 2 :=
  by exact absurd hp (by norm_num)
private theorem exists_1173 (hp : Nat.Prime 1173) (h3 : 1173 % 3 = 2) : ∃ q : ℕ, q.Prime ∧ q % 1173 = 1 ∧ q < 1173 ^ 2 :=
  by exact absurd hp (by norm_num)
private theorem exists_1174 (hp : Nat.Prime 1174) (h3 : 1174 % 3 = 2) : ∃ q : ℕ, q.Prime ∧ q % 1174 = 1 ∧ q < 1174 ^ 2 :=
  by exact absurd hp (by norm_num)
private theorem exists_1175 (hp : Nat.Prime 1175) (h3 : 1175 % 3 = 2) : ∃ q : ℕ, q.Prime ∧ q % 1175 = 1 ∧ q < 1175 ^ 2 :=
  by exact absurd hp (by norm_num)
private theorem exists_1176 (hp : Nat.Prime 1176) (h3 : 1176 % 3 = 2) : ∃ q : ℕ, q.Prime ∧ q % 1176 = 1 ∧ q < 1176 ^ 2 :=
  by exact absurd hp (by norm_num)
private theorem exists_1177 (hp : Nat.Prime 1177) (h3 : 1177 % 3 = 2) : ∃ q : ℕ, q.Prime ∧ q % 1177 = 1 ∧ q < 1177 ^ 2 :=
  by exact absurd hp (by norm_num)
private theorem exists_1178 (hp : Nat.Prime 1178) (h3 : 1178 % 3 = 2) : ∃ q : ℕ, q.Prime ∧ q % 1178 = 1 ∧ q < 1178 ^ 2 :=
  by exact absurd hp (by norm_num)
private theorem exists_1179 (hp : Nat.Prime 1179) (h3 : 1179 % 3 = 2) : ∃ q : ℕ, q.Prime ∧ q % 1179 = 1 ∧ q < 1179 ^ 2 :=
  by exact absurd hp (by norm_num)
private theorem exists_1180 (hp : Nat.Prime 1180) (h3 : 1180 % 3 = 2) : ∃ q : ℕ, q.Prime ∧ q % 1180 = 1 ∧ q < 1180 ^ 2 :=
  by exact absurd hp (by norm_num)
private theorem exists_1181 (hp : Nat.Prime 1181) (h3 : 1181 % 3 = 2) : ∃ q : ℕ, q.Prime ∧ q % 1181 = 1 ∧ q < 1181 ^ 2 :=
  ⟨14173, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1182 (hp : Nat.Prime 1182) (h3 : 1182 % 3 = 2) : ∃ q : ℕ, q.Prime ∧ q % 1182 = 1 ∧ q < 1182 ^ 2 :=
  by exact absurd hp (by norm_num)
private theorem exists_1183 (hp : Nat.Prime 1183) (h3 : 1183 % 3 = 2) : ∃ q : ℕ, q.Prime ∧ q % 1183 = 1 ∧ q < 1183 ^ 2 :=
  by exact absurd hp (by norm_num)
private theorem exists_1184 (hp : Nat.Prime 1184) (h3 : 1184 % 3 = 2) : ∃ q : ℕ, q.Prime ∧ q % 1184 = 1 ∧ q < 1184 ^ 2 :=
  by exact absurd hp (by norm_num)
private theorem exists_1185 (hp : Nat.Prime 1185) (h3 : 1185 % 3 = 2) : ∃ q : ℕ, q.Prime ∧ q % 1185 = 1 ∧ q < 1185 ^ 2 :=
  by exact absurd hp (by norm_num)
private theorem exists_1186 (hp : Nat.Prime 1186) (h3 : 1186 % 3 = 2) : ∃ q : ℕ, q.Prime ∧ q % 1186 = 1 ∧ q < 1186 ^ 2 :=
  by exact absurd hp (by norm_num)
private theorem exists_1187 (hp : Nat.Prime 1187) (h3 : 1187 % 3 = 2) : ∃ q : ℕ, q.Prime ∧ q % 1187 = 1 ∧ q < 1187 ^ 2 :=
  ⟨9497, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1188 (hp : Nat.Prime 1188) (h3 : 1188 % 3 = 2) : ∃ q : ℕ, q.Prime ∧ q % 1188 = 1 ∧ q < 1188 ^ 2 :=
  by exact absurd hp (by norm_num)
private theorem exists_1189 (hp : Nat.Prime 1189) (h3 : 1189 % 3 = 2) : ∃ q : ℕ, q.Prime ∧ q % 1189 = 1 ∧ q < 1189 ^ 2 :=
  by exact absurd hp (by norm_num)
private theorem exists_1190 (hp : Nat.Prime 1190) (h3 : 1190 % 3 = 2) : ∃ q : ℕ, q.Prime ∧ q % 1190 = 1 ∧ q < 1190 ^ 2 :=
  by exact absurd hp (by norm_num)
private theorem exists_1191 (hp : Nat.Prime 1191) (h3 : 1191 % 3 = 2) : ∃ q : ℕ, q.Prime ∧ q % 1191 = 1 ∧ q < 1191 ^ 2 :=
  by exact absurd hp (by norm_num)
private theorem exists_1192 (hp : Nat.Prime 1192) (h3 : 1192 % 3 = 2) : ∃ q : ℕ, q.Prime ∧ q % 1192 = 1 ∧ q < 1192 ^ 2 :=
  by exact absurd hp (by norm_num)
private theorem exists_1193 (hp : Nat.Prime 1193) (h3 : 1193 % 3 = 2) : ∃ q : ℕ, q.Prime ∧ q % 1193 = 1 ∧ q < 1193 ^ 2 :=
  ⟨7159, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1194 (hp : Nat.Prime 1194) (h3 : 1194 % 3 = 2) : ∃ q : ℕ, q.Prime ∧ q % 1194 = 1 ∧ q < 1194 ^ 2 :=
  by exact absurd hp (by norm_num)
private theorem exists_1195 (hp : Nat.Prime 1195) (h3 : 1195 % 3 = 2) : ∃ q : ℕ, q.Prime ∧ q % 1195 = 1 ∧ q < 1195 ^ 2 :=
  by exact absurd hp (by norm_num)
private theorem exists_1196 (hp : Nat.Prime 1196) (h3 : 1196 % 3 = 2) : ∃ q : ℕ, q.Prime ∧ q % 1196 = 1 ∧ q < 1196 ^ 2 :=
  by exact absurd hp (by norm_num)
private theorem exists_1197 (hp : Nat.Prime 1197) (h3 : 1197 % 3 = 2) : ∃ q : ℕ, q.Prime ∧ q % 1197 = 1 ∧ q < 1197 ^ 2 :=
  by exact absurd hp (by norm_num)
private theorem exists_1198 (hp : Nat.Prime 1198) (h3 : 1198 % 3 = 2) : ∃ q : ℕ, q.Prime ∧ q % 1198 = 1 ∧ q < 1198 ^ 2 :=
  by exact absurd hp (by norm_num)
private theorem exists_1199 (hp : Nat.Prime 1199) (h3 : 1199 % 3 = 2) : ∃ q : ℕ, q.Prime ∧ q % 1199 = 1 ∧ q < 1199 ^ 2 :=
  by exact absurd hp (by norm_num)
private theorem exists_1200 (hp : Nat.Prime 1200) (h3 : 1200 % 3 = 2) : ∃ q : ℕ, q.Prime ∧ q % 1200 = 1 ∧ q < 1200 ^ 2 :=
  by exact absurd hp (by norm_num)
private theorem exists_1201 (hp : Nat.Prime 1201) (h3 : 1201 % 3 = 2) : ∃ q : ℕ, q.Prime ∧ q % 1201 = 1 ∧ q < 1201 ^ 2 :=
  by exact absurd h3 (by norm_num)
private theorem exists_1202 (hp : Nat.Prime 1202) (h3 : 1202 % 3 = 2) : ∃ q : ℕ, q.Prime ∧ q % 1202 = 1 ∧ q < 1202 ^ 2 :=
  by exact absurd hp (by norm_num)
private theorem exists_1203 (hp : Nat.Prime 1203) (h3 : 1203 % 3 = 2) : ∃ q : ℕ, q.Prime ∧ q % 1203 = 1 ∧ q < 1203 ^ 2 :=
  by exact absurd hp (by norm_num)
private theorem exists_1204 (hp : Nat.Prime 1204) (h3 : 1204 % 3 = 2) : ∃ q : ℕ, q.Prime ∧ q % 1204 = 1 ∧ q < 1204 ^ 2 :=
  by exact absurd hp (by norm_num)
private theorem exists_1205 (hp : Nat.Prime 1205) (h3 : 1205 % 3 = 2) : ∃ q : ℕ, q.Prime ∧ q % 1205 = 1 ∧ q < 1205 ^ 2 :=
  by exact absurd hp (by norm_num)
private theorem exists_1206 (hp : Nat.Prime 1206) (h3 : 1206 % 3 = 2) : ∃ q : ℕ, q.Prime ∧ q % 1206 = 1 ∧ q < 1206 ^ 2 :=
  by exact absurd hp (by norm_num)
private theorem exists_1207 (hp : Nat.Prime 1207) (h3 : 1207 % 3 = 2) : ∃ q : ℕ, q.Prime ∧ q % 1207 = 1 ∧ q < 1207 ^ 2 :=
  by exact absurd hp (by norm_num)
private theorem exists_1208 (hp : Nat.Prime 1208) (h3 : 1208 % 3 = 2) : ∃ q : ℕ, q.Prime ∧ q % 1208 = 1 ∧ q < 1208 ^ 2 :=
  by exact absurd hp (by norm_num)
private theorem exists_1209 (hp : Nat.Prime 1209) (h3 : 1209 % 3 = 2) : ∃ q : ℕ, q.Prime ∧ q % 1209 = 1 ∧ q < 1209 ^ 2 :=
  by exact absurd hp (by norm_num)
private theorem exists_1210 (hp : Nat.Prime 1210) (h3 : 1210 % 3 = 2) : ∃ q : ℕ, q.Prime ∧ q % 1210 = 1 ∧ q < 1210 ^ 2 :=
  by exact absurd hp (by norm_num)
private theorem exists_1211 (hp : Nat.Prime 1211) (h3 : 1211 % 3 = 2) : ∃ q : ℕ, q.Prime ∧ q % 1211 = 1 ∧ q < 1211 ^ 2 :=
  by exact absurd hp (by norm_num)
private theorem exists_1212 (hp : Nat.Prime 1212) (h3 : 1212 % 3 = 2) : ∃ q : ℕ, q.Prime ∧ q % 1212 = 1 ∧ q < 1212 ^ 2 :=
  by exact absurd hp (by norm_num)
private theorem exists_1213 (hp : Nat.Prime 1213) (h3 : 1213 % 3 = 2) : ∃ q : ℕ, q.Prime ∧ q % 1213 = 1 ∧ q < 1213 ^ 2 :=
  by exact absurd h3 (by norm_num)
private theorem exists_1214 (hp : Nat.Prime 1214) (h3 : 1214 % 3 = 2) : ∃ q : ℕ, q.Prime ∧ q % 1214 = 1 ∧ q < 1214 ^ 2 :=
  by exact absurd hp (by norm_num)
private theorem exists_1215 (hp : Nat.Prime 1215) (h3 : 1215 % 3 = 2) : ∃ q : ℕ, q.Prime ∧ q % 1215 = 1 ∧ q < 1215 ^ 2 :=
  by exact absurd hp (by norm_num)
private theorem exists_1216 (hp : Nat.Prime 1216) (h3 : 1216 % 3 = 2) : ∃ q : ℕ, q.Prime ∧ q % 1216 = 1 ∧ q < 1216 ^ 2 :=
  by exact absurd hp (by norm_num)
private theorem exists_1217 (hp : Nat.Prime 1217) (h3 : 1217 % 3 = 2) : ∃ q : ℕ, q.Prime ∧ q % 1217 = 1 ∧ q < 1217 ^ 2 :=
  ⟨29209, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1218 (hp : Nat.Prime 1218) (h3 : 1218 % 3 = 2) : ∃ q : ℕ, q.Prime ∧ q % 1218 = 1 ∧ q < 1218 ^ 2 :=
  by exact absurd hp (by norm_num)
private theorem exists_1219 (hp : Nat.Prime 1219) (h3 : 1219 % 3 = 2) : ∃ q : ℕ, q.Prime ∧ q % 1219 = 1 ∧ q < 1219 ^ 2 :=
  by exact absurd hp (by norm_num)
private theorem exists_1220 (hp : Nat.Prime 1220) (h3 : 1220 % 3 = 2) : ∃ q : ℕ, q.Prime ∧ q % 1220 = 1 ∧ q < 1220 ^ 2 :=
  by exact absurd hp (by norm_num)
private theorem exists_1221 (hp : Nat.Prime 1221) (h3 : 1221 % 3 = 2) : ∃ q : ℕ, q.Prime ∧ q % 1221 = 1 ∧ q < 1221 ^ 2 :=
  by exact absurd hp (by norm_num)
private theorem exists_1222 (hp : Nat.Prime 1222) (h3 : 1222 % 3 = 2) : ∃ q : ℕ, q.Prime ∧ q % 1222 = 1 ∧ q < 1222 ^ 2 :=
  by exact absurd hp (by norm_num)
private theorem exists_1223 (hp : Nat.Prime 1223) (h3 : 1223 % 3 = 2) : ∃ q : ℕ, q.Prime ∧ q % 1223 = 1 ∧ q < 1223 ^ 2 :=
  ⟨2447, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1224 (hp : Nat.Prime 1224) (h3 : 1224 % 3 = 2) : ∃ q : ℕ, q.Prime ∧ q % 1224 = 1 ∧ q < 1224 ^ 2 :=
  by exact absurd hp (by norm_num)
private theorem exists_1225 (hp : Nat.Prime 1225) (h3 : 1225 % 3 = 2) : ∃ q : ℕ, q.Prime ∧ q % 1225 = 1 ∧ q < 1225 ^ 2 :=
  by exact absurd hp (by norm_num)
private theorem exists_1226 (hp : Nat.Prime 1226) (h3 : 1226 % 3 = 2) : ∃ q : ℕ, q.Prime ∧ q % 1226 = 1 ∧ q < 1226 ^ 2 :=
  by exact absurd hp (by norm_num)
private theorem exists_1227 (hp : Nat.Prime 1227) (h3 : 1227 % 3 = 2) : ∃ q : ℕ, q.Prime ∧ q % 1227 = 1 ∧ q < 1227 ^ 2 :=
  by exact absurd hp (by norm_num)
private theorem exists_1228 (hp : Nat.Prime 1228) (h3 : 1228 % 3 = 2) : ∃ q : ℕ, q.Prime ∧ q % 1228 = 1 ∧ q < 1228 ^ 2 :=
  by exact absurd hp (by norm_num)
private theorem exists_1229 (hp : Nat.Prime 1229) (h3 : 1229 % 3 = 2) : ∃ q : ℕ, q.Prime ∧ q % 1229 = 1 ∧ q < 1229 ^ 2 :=
  ⟨2459, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1230 (hp : Nat.Prime 1230) (h3 : 1230 % 3 = 2) : ∃ q : ℕ, q.Prime ∧ q % 1230 = 1 ∧ q < 1230 ^ 2 :=
  by exact absurd hp (by norm_num)
private theorem exists_1231 (hp : Nat.Prime 1231) (h3 : 1231 % 3 = 2) : ∃ q : ℕ, q.Prime ∧ q % 1231 = 1 ∧ q < 1231 ^ 2 :=
  by exact absurd h3 (by norm_num)
private theorem exists_1232 (hp : Nat.Prime 1232) (h3 : 1232 % 3 = 2) : ∃ q : ℕ, q.Prime ∧ q % 1232 = 1 ∧ q < 1232 ^ 2 :=
  by exact absurd hp (by norm_num)
private theorem exists_1233 (hp : Nat.Prime 1233) (h3 : 1233 % 3 = 2) : ∃ q : ℕ, q.Prime ∧ q % 1233 = 1 ∧ q < 1233 ^ 2 :=
  by exact absurd hp (by norm_num)
private theorem exists_1234 (hp : Nat.Prime 1234) (h3 : 1234 % 3 = 2) : ∃ q : ℕ, q.Prime ∧ q % 1234 = 1 ∧ q < 1234 ^ 2 :=
  by exact absurd hp (by norm_num)
private theorem exists_1235 (hp : Nat.Prime 1235) (h3 : 1235 % 3 = 2) : ∃ q : ℕ, q.Prime ∧ q % 1235 = 1 ∧ q < 1235 ^ 2 :=
  by exact absurd hp (by norm_num)
private theorem exists_1236 (hp : Nat.Prime 1236) (h3 : 1236 % 3 = 2) : ∃ q : ℕ, q.Prime ∧ q % 1236 = 1 ∧ q < 1236 ^ 2 :=
  by exact absurd hp (by norm_num)
private theorem exists_1237 (hp : Nat.Prime 1237) (h3 : 1237 % 3 = 2) : ∃ q : ℕ, q.Prime ∧ q % 1237 = 1 ∧ q < 1237 ^ 2 :=
  by exact absurd h3 (by norm_num)
private theorem exists_1238 (hp : Nat.Prime 1238) (h3 : 1238 % 3 = 2) : ∃ q : ℕ, q.Prime ∧ q % 1238 = 1 ∧ q < 1238 ^ 2 :=
  by exact absurd hp (by norm_num)
private theorem exists_1239 (hp : Nat.Prime 1239) (h3 : 1239 % 3 = 2) : ∃ q : ℕ, q.Prime ∧ q % 1239 = 1 ∧ q < 1239 ^ 2 :=
  by exact absurd hp (by norm_num)
private theorem exists_1240 (hp : Nat.Prime 1240) (h3 : 1240 % 3 = 2) : ∃ q : ℕ, q.Prime ∧ q % 1240 = 1 ∧ q < 1240 ^ 2 :=
  by exact absurd hp (by norm_num)
private theorem exists_1241 (hp : Nat.Prime 1241) (h3 : 1241 % 3 = 2) : ∃ q : ℕ, q.Prime ∧ q % 1241 = 1 ∧ q < 1241 ^ 2 :=
  by exact absurd hp (by norm_num)
private theorem exists_1242 (hp : Nat.Prime 1242) (h3 : 1242 % 3 = 2) : ∃ q : ℕ, q.Prime ∧ q % 1242 = 1 ∧ q < 1242 ^ 2 :=
  by exact absurd hp (by norm_num)
private theorem exists_1243 (hp : Nat.Prime 1243) (h3 : 1243 % 3 = 2) : ∃ q : ℕ, q.Prime ∧ q % 1243 = 1 ∧ q < 1243 ^ 2 :=
  by exact absurd hp (by norm_num)
private theorem exists_1244 (hp : Nat.Prime 1244) (h3 : 1244 % 3 = 2) : ∃ q : ℕ, q.Prime ∧ q % 1244 = 1 ∧ q < 1244 ^ 2 :=
  by exact absurd hp (by norm_num)
private theorem exists_1245 (hp : Nat.Prime 1245) (h3 : 1245 % 3 = 2) : ∃ q : ℕ, q.Prime ∧ q % 1245 = 1 ∧ q < 1245 ^ 2 :=
  by exact absurd hp (by norm_num)
private theorem exists_1246 (hp : Nat.Prime 1246) (h3 : 1246 % 3 = 2) : ∃ q : ℕ, q.Prime ∧ q % 1246 = 1 ∧ q < 1246 ^ 2 :=
  by exact absurd hp (by norm_num)
private theorem exists_1247 (hp : Nat.Prime 1247) (h3 : 1247 % 3 = 2) : ∃ q : ℕ, q.Prime ∧ q % 1247 = 1 ∧ q < 1247 ^ 2 :=
  by exact absurd hp (by norm_num)
private theorem exists_1248 (hp : Nat.Prime 1248) (h3 : 1248 % 3 = 2) : ∃ q : ℕ, q.Prime ∧ q % 1248 = 1 ∧ q < 1248 ^ 2 :=
  by exact absurd hp (by norm_num)
private theorem exists_1249 (hp : Nat.Prime 1249) (h3 : 1249 % 3 = 2) : ∃ q : ℕ, q.Prime ∧ q % 1249 = 1 ∧ q < 1249 ^ 2 :=
  by exact absurd h3 (by norm_num)
private theorem exists_1250 (hp : Nat.Prime 1250) (h3 : 1250 % 3 = 2) : ∃ q : ℕ, q.Prime ∧ q % 1250 = 1 ∧ q < 1250 ^ 2 :=
  by exact absurd hp (by norm_num)

private theorem block_1101_1125 (p : ℕ) (hlo : 1101 ≤ p) (hhi : p ≤ 1125) (h0 : p.Prime) (h1 : p % 3 = 2) :
    ∃ q : ℕ, q.Prime ∧ q % p = 1 ∧ q < p ^ 2 := by
  interval_cases p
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
private theorem block_1126_1150 (p : ℕ) (hlo : 1126 ≤ p) (hhi : p ≤ 1150) (h0 : p.Prime) (h1 : p % 3 = 2) :
    ∃ q : ℕ, q.Prime ∧ q % p = 1 ∧ q < p ^ 2 := by
  interval_cases p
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
private theorem block_1151_1175 (p : ℕ) (hlo : 1151 ≤ p) (hhi : p ≤ 1175) (h0 : p.Prime) (h1 : p % 3 = 2) :
    ∃ q : ℕ, q.Prime ∧ q % p = 1 ∧ q < p ^ 2 := by
  interval_cases p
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
private theorem block_1176_1200 (p : ℕ) (hlo : 1176 ≤ p) (hhi : p ≤ 1200) (h0 : p.Prime) (h1 : p % 3 = 2) :
    ∃ q : ℕ, q.Prime ∧ q % p = 1 ∧ q < p ^ 2 := by
  interval_cases p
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
private theorem block_1201_1225 (p : ℕ) (hlo : 1201 ≤ p) (hhi : p ≤ 1225) (h0 : p.Prime) (h1 : p % 3 = 2) :
    ∃ q : ℕ, q.Prime ∧ q % p = 1 ∧ q < p ^ 2 := by
  interval_cases p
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
private theorem block_1226_1250 (p : ℕ) (hlo : 1226 ≤ p) (hhi : p ≤ 1250) (h0 : p.Prime) (h1 : p % 3 = 2) :
    ∃ q : ℕ, q.Prime ∧ q % p = 1 ∧ q < p ^ 2 := by
  interval_cases p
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

private theorem of_range (p : ℕ) (hlo : 1101 ≤ p) (hN : p ≤ 1250) (h0 : p.Prime) (h1 : p % 3 = 2) :
    ∃ q : ℕ, q.Prime ∧ q % p = 1 ∧ q < p ^ 2 := by
  rcases Nat.lt_or_ge p 1126 with h1126 | h1126
  · exact block_1101_1125 p hlo (Nat.lt_succ_iff.mp h1126) h0 h1
  rcases Nat.lt_or_ge p 1151 with h1151 | h1151
  · exact block_1126_1150 p h1126 (Nat.lt_succ_iff.mp h1151) h0 h1
  rcases Nat.lt_or_ge p 1176 with h1176 | h1176
  · exact block_1151_1175 p h1151 (Nat.lt_succ_iff.mp h1176) h0 h1
  rcases Nat.lt_or_ge p 1201 with h1201 | h1201
  · exact block_1176_1200 p h1176 (Nat.lt_succ_iff.mp h1201) h0 h1
  rcases Nat.lt_or_ge p 1226 with h1226 | h1226
  · exact block_1201_1225 p h1201 (Nat.lt_succ_iff.mp h1226) h0 h1
  exact block_1226_1250 p h1226 hN h0 h1

def H1 : Prop := ∀ p : ℕ, 1100 < p → p ≤ 1250 → p.Prime → p % 3 = 2 → ∃ q : ℕ, q.Prime ∧ q % p = 1 ∧ q < p ^ 2

def H2 : Prop := ∀ p : ℕ, 1250 < p → p.Prime → p % 3 = 2 → ∃ q : ℕ, q.Prime ∧ q % p = 1 ∧ q < p ^ 2

theorem H1_holds : H1 := by
  intro p hlo hhi h0 h1
  have hl : 1101 ≤ p := by omega
  exact of_range p hl hhi h0 h1

theorem main : H1 → H2 → OMA.R_oeis_a066674_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 p hlo a0 a1
  by_cases hle : p ≤ 1250
  · exact h1 p hlo hle a0 a1
  · exact h2 p (by omega) a0 a1

end OMA.R_oeis_a066674_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

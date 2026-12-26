import OMAReductions.R_oeis_a132399_R2_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1
import Mathlib

/-! Threshold split for H2 of oeis-a132399.R2.H1.R1.H2.R1.H2.R1.H2.R1.H2.R1 at n = 1266 (cases in [1117, 1266]). -/

open OMA.S_oeis_a132399

namespace OMA.R_oeis_a132399_R2_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

private theorem exists_1117 (he : Even 1117) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 1117 :=
  by rcases he with ⟨j, hj⟩; omega
private theorem exists_1118 (he : Even 1118) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 1118 :=
  ⟨1117, 1, Or.inr (by norm_num), by norm_num [T]⟩
private theorem exists_1119 (he : Even 1119) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 1119 :=
  by rcases he with ⟨j, hj⟩; omega
private theorem exists_1120 (he : Even 1120) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 1120 :=
  ⟨1117, 2, Or.inr (by norm_num), by norm_num [T]⟩
private theorem exists_1121 (he : Even 1121) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 1121 :=
  by rcases he with ⟨j, hj⟩; omega
private theorem exists_1122 (he : Even 1122) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 1122 :=
  ⟨1031, 13, Or.inr (by norm_num), by norm_num [T]⟩
private theorem exists_1123 (he : Even 1123) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 1123 :=
  by rcases he with ⟨j, hj⟩; omega
private theorem exists_1124 (he : Even 1124) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 1124 :=
  ⟨1123, 1, Or.inr (by norm_num), by norm_num [T]⟩
private theorem exists_1125 (he : Even 1125) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 1125 :=
  by rcases he with ⟨j, hj⟩; omega
private theorem exists_1126 (he : Even 1126) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 1126 :=
  ⟨1123, 2, Or.inr (by norm_num), by norm_num [T]⟩
private theorem exists_1127 (he : Even 1127) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 1127 :=
  by rcases he with ⟨j, hj⟩; omega
private theorem exists_1128 (he : Even 1128) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 1128 :=
  ⟨47, 46, Or.inr (by norm_num), by norm_num [T]⟩
private theorem exists_1129 (he : Even 1129) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 1129 :=
  by rcases he with ⟨j, hj⟩; omega
private theorem exists_1130 (he : Even 1130) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 1130 :=
  ⟨1129, 1, Or.inr (by norm_num), by norm_num [T]⟩
private theorem exists_1131 (he : Even 1131) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 1131 :=
  by rcases he with ⟨j, hj⟩; omega
private theorem exists_1132 (he : Even 1132) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 1132 :=
  ⟨1129, 2, Or.inr (by norm_num), by norm_num [T]⟩
private theorem exists_1133 (he : Even 1133) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 1133 :=
  by rcases he with ⟨j, hj⟩; omega
private theorem exists_1134 (he : Even 1134) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 1134 :=
  ⟨881, 22, Or.inr (by norm_num), by norm_num [T]⟩
private theorem exists_1135 (he : Even 1135) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 1135 :=
  by rcases he with ⟨j, hj⟩; omega
private theorem exists_1136 (he : Even 1136) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 1136 :=
  ⟨1091, 9, Or.inr (by norm_num), by norm_num [T]⟩
private theorem exists_1137 (he : Even 1137) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 1137 :=
  by rcases he with ⟨j, hj⟩; omega
private theorem exists_1138 (he : Even 1138) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 1138 :=
  ⟨1123, 5, Or.inr (by norm_num), by norm_num [T]⟩
private theorem exists_1139 (he : Even 1139) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 1139 :=
  by rcases he with ⟨j, hj⟩; omega
private theorem exists_1140 (he : Even 1140) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 1140 :=
  ⟨1049, 13, Or.inr (by norm_num), by norm_num [T]⟩
private theorem exists_1141 (he : Even 1141) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 1141 :=
  by rcases he with ⟨j, hj⟩; omega
private theorem exists_1142 (he : Even 1142) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 1142 :=
  ⟨1097, 9, Or.inr (by norm_num), by norm_num [T]⟩
private theorem exists_1143 (he : Even 1143) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 1143 :=
  by rcases he with ⟨j, hj⟩; omega
private theorem exists_1144 (he : Even 1144) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 1144 :=
  ⟨1129, 5, Or.inr (by norm_num), by norm_num [T]⟩
private theorem exists_1145 (he : Even 1145) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 1145 :=
  by rcases he with ⟨j, hj⟩; omega
private theorem exists_1146 (he : Even 1146) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 1146 :=
  ⟨1091, 10, Or.inr (by norm_num), by norm_num [T]⟩
private theorem exists_1147 (he : Even 1147) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 1147 :=
  by rcases he with ⟨j, hj⟩; omega
private theorem exists_1148 (he : Even 1148) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 1148 :=
  ⟨1103, 9, Or.inr (by norm_num), by norm_num [T]⟩
private theorem exists_1149 (he : Even 1149) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 1149 :=
  by rcases he with ⟨j, hj⟩; omega
private theorem exists_1150 (he : Even 1150) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 1150 :=
  ⟨1129, 6, Or.inr (by norm_num), by norm_num [T]⟩
private theorem exists_1151 (he : Even 1151) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 1151 :=
  by rcases he with ⟨j, hj⟩; omega
private theorem exists_1152 (he : Even 1152) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 1152 :=
  ⟨1151, 1, Or.inr (by norm_num), by norm_num [T]⟩
private theorem exists_1153 (he : Even 1153) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 1153 :=
  by rcases he with ⟨j, hj⟩; omega
private theorem exists_1154 (he : Even 1154) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 1154 :=
  ⟨1153, 1, Or.inr (by norm_num), by norm_num [T]⟩
private theorem exists_1155 (he : Even 1155) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 1155 :=
  by rcases he with ⟨j, hj⟩; omega
private theorem exists_1156 (he : Even 1156) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 1156 :=
  ⟨1153, 2, Or.inr (by norm_num), by norm_num [T]⟩
private theorem exists_1157 (he : Even 1157) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 1157 :=
  by rcases he with ⟨j, hj⟩; omega
private theorem exists_1158 (he : Even 1158) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 1158 :=
  ⟨1103, 10, Or.inr (by norm_num), by norm_num [T]⟩
private theorem exists_1159 (he : Even 1159) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 1159 :=
  by rcases he with ⟨j, hj⟩; omega
private theorem exists_1160 (he : Even 1160) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 1160 :=
  ⟨1069, 13, Or.inr (by norm_num), by norm_num [T]⟩
private theorem exists_1161 (he : Even 1161) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 1161 :=
  by rcases he with ⟨j, hj⟩; omega
private theorem exists_1162 (he : Even 1162) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 1162 :=
  ⟨1117, 9, Or.inr (by norm_num), by norm_num [T]⟩
private theorem exists_1163 (he : Even 1163) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 1163 :=
  by rcases he with ⟨j, hj⟩; omega
private theorem exists_1164 (he : Even 1164) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 1164 :=
  ⟨1163, 1, Or.inr (by norm_num), by norm_num [T]⟩
private theorem exists_1165 (he : Even 1165) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 1165 :=
  by rcases he with ⟨j, hj⟩; omega
private theorem exists_1166 (he : Even 1166) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 1166 :=
  ⟨1163, 2, Or.inr (by norm_num), by norm_num [T]⟩
private theorem exists_1167 (he : Even 1167) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 1167 :=
  by rcases he with ⟨j, hj⟩; omega
private theorem exists_1168 (he : Even 1168) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 1168 :=
  ⟨1153, 5, Or.inr (by norm_num), by norm_num [T]⟩
private theorem exists_1169 (he : Even 1169) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 1169 :=
  by rcases he with ⟨j, hj⟩; omega
private theorem exists_1170 (he : Even 1170) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 1170 :=
  ⟨467, 37, Or.inr (by norm_num), by norm_num [T]⟩
private theorem exists_1171 (he : Even 1171) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 1171 :=
  by rcases he with ⟨j, hj⟩; omega
private theorem exists_1172 (he : Even 1172) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 1172 :=
  ⟨1171, 1, Or.inr (by norm_num), by norm_num [T]⟩
private theorem exists_1173 (he : Even 1173) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 1173 :=
  by rcases he with ⟨j, hj⟩; omega
private theorem exists_1174 (he : Even 1174) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 1174 :=
  ⟨1171, 2, Or.inr (by norm_num), by norm_num [T]⟩
private theorem exists_1175 (he : Even 1175) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 1175 :=
  by rcases he with ⟨j, hj⟩; omega
private theorem exists_1176 (he : Even 1176) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 1176 :=
  ⟨0, 48, Or.inl rfl, by norm_num [T]⟩
private theorem exists_1177 (he : Even 1177) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 1177 :=
  by rcases he with ⟨j, hj⟩; omega
private theorem exists_1178 (he : Even 1178) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 1178 :=
  ⟨1163, 5, Or.inr (by norm_num), by norm_num [T]⟩
private theorem exists_1179 (he : Even 1179) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 1179 :=
  by rcases he with ⟨j, hj⟩; omega
private theorem exists_1180 (he : Even 1180) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 1180 :=
  ⟨1009, 18, Or.inr (by norm_num), by norm_num [T]⟩
private theorem exists_1181 (he : Even 1181) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 1181 :=
  by rcases he with ⟨j, hj⟩; omega
private theorem exists_1182 (he : Even 1182) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 1182 :=
  ⟨1181, 1, Or.inr (by norm_num), by norm_num [T]⟩
private theorem exists_1183 (he : Even 1183) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 1183 :=
  by rcases he with ⟨j, hj⟩; omega
private theorem exists_1184 (he : Even 1184) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 1184 :=
  ⟨1181, 2, Or.inr (by norm_num), by norm_num [T]⟩
private theorem exists_1185 (he : Even 1185) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 1185 :=
  by rcases he with ⟨j, hj⟩; omega
private theorem exists_1186 (he : Even 1186) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 1186 :=
  ⟨1171, 5, Or.inr (by norm_num), by norm_num [T]⟩
private theorem exists_1187 (he : Even 1187) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 1187 :=
  by rcases he with ⟨j, hj⟩; omega
private theorem exists_1188 (he : Even 1188) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 1188 :=
  ⟨1187, 1, Or.inr (by norm_num), by norm_num [T]⟩
private theorem exists_1189 (he : Even 1189) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 1189 :=
  by rcases he with ⟨j, hj⟩; omega
private theorem exists_1190 (he : Even 1190) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 1190 :=
  ⟨1187, 2, Or.inr (by norm_num), by norm_num [T]⟩
private theorem exists_1191 (he : Even 1191) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 1191 :=
  by rcases he with ⟨j, hj⟩; omega
private theorem exists_1192 (he : Even 1192) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 1192 :=
  ⟨1171, 6, Or.inr (by norm_num), by norm_num [T]⟩
private theorem exists_1193 (he : Even 1193) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 1193 :=
  by rcases he with ⟨j, hj⟩; omega
private theorem exists_1194 (he : Even 1194) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 1194 :=
  ⟨1193, 1, Or.inr (by norm_num), by norm_num [T]⟩
private theorem exists_1195 (he : Even 1195) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 1195 :=
  by rcases he with ⟨j, hj⟩; omega
private theorem exists_1196 (he : Even 1196) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 1196 :=
  ⟨1193, 2, Or.inr (by norm_num), by norm_num [T]⟩
private theorem exists_1197 (he : Even 1197) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 1197 :=
  by rcases he with ⟨j, hj⟩; omega
private theorem exists_1198 (he : Even 1198) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 1198 :=
  ⟨1153, 9, Or.inr (by norm_num), by norm_num [T]⟩
private theorem exists_1199 (he : Even 1199) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 1199 :=
  by rcases he with ⟨j, hj⟩; omega
private theorem exists_1200 (he : Even 1200) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 1200 :=
  ⟨1109, 13, Or.inr (by norm_num), by norm_num [T]⟩
private theorem exists_1201 (he : Even 1201) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 1201 :=
  by rcases he with ⟨j, hj⟩; omega
private theorem exists_1202 (he : Even 1202) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 1202 :=
  ⟨1201, 1, Or.inr (by norm_num), by norm_num [T]⟩
private theorem exists_1203 (he : Even 1203) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 1203 :=
  by rcases he with ⟨j, hj⟩; omega
private theorem exists_1204 (he : Even 1204) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 1204 :=
  ⟨1201, 2, Or.inr (by norm_num), by norm_num [T]⟩
private theorem exists_1205 (he : Even 1205) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 1205 :=
  by rcases he with ⟨j, hj⟩; omega
private theorem exists_1206 (he : Even 1206) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 1206 :=
  ⟨1151, 10, Or.inr (by norm_num), by norm_num [T]⟩
private theorem exists_1207 (he : Even 1207) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 1207 :=
  by rcases he with ⟨j, hj⟩; omega
private theorem exists_1208 (he : Even 1208) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 1208 :=
  ⟨1193, 5, Or.inr (by norm_num), by norm_num [T]⟩
private theorem exists_1209 (he : Even 1209) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 1209 :=
  by rcases he with ⟨j, hj⟩; omega
private theorem exists_1210 (he : Even 1210) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 1210 :=
  ⟨1039, 18, Or.inr (by norm_num), by norm_num [T]⟩
private theorem exists_1211 (he : Even 1211) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 1211 :=
  by rcases he with ⟨j, hj⟩; omega
private theorem exists_1212 (he : Even 1212) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 1212 :=
  ⟨887, 25, Or.inr (by norm_num), by norm_num [T]⟩
private theorem exists_1213 (he : Even 1213) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 1213 :=
  by rcases he with ⟨j, hj⟩; omega
private theorem exists_1214 (he : Even 1214) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 1214 :=
  ⟨1213, 1, Or.inr (by norm_num), by norm_num [T]⟩
private theorem exists_1215 (he : Even 1215) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 1215 :=
  by rcases he with ⟨j, hj⟩; omega
private theorem exists_1216 (he : Even 1216) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 1216 :=
  ⟨1213, 2, Or.inr (by norm_num), by norm_num [T]⟩
private theorem exists_1217 (he : Even 1217) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 1217 :=
  by rcases he with ⟨j, hj⟩; omega
private theorem exists_1218 (he : Even 1218) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 1218 :=
  ⟨1217, 1, Or.inr (by norm_num), by norm_num [T]⟩
private theorem exists_1219 (he : Even 1219) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 1219 :=
  by rcases he with ⟨j, hj⟩; omega
private theorem exists_1220 (he : Even 1220) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 1220 :=
  ⟨1217, 2, Or.inr (by norm_num), by norm_num [T]⟩
private theorem exists_1221 (he : Even 1221) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 1221 :=
  by rcases he with ⟨j, hj⟩; omega
private theorem exists_1222 (he : Even 1222) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 1222 :=
  ⟨1201, 6, Or.inr (by norm_num), by norm_num [T]⟩
private theorem exists_1223 (he : Even 1223) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 1223 :=
  by rcases he with ⟨j, hj⟩; omega
private theorem exists_1224 (he : Even 1224) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 1224 :=
  ⟨1223, 1, Or.inr (by norm_num), by norm_num [T]⟩
private theorem exists_1225 (he : Even 1225) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 1225 :=
  by rcases he with ⟨j, hj⟩; omega
private theorem exists_1226 (he : Even 1226) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 1226 :=
  ⟨1223, 2, Or.inr (by norm_num), by norm_num [T]⟩
private theorem exists_1227 (he : Even 1227) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 1227 :=
  by rcases he with ⟨j, hj⟩; omega
private theorem exists_1228 (he : Even 1228) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 1228 :=
  ⟨1213, 5, Or.inr (by norm_num), by norm_num [T]⟩
private theorem exists_1229 (he : Even 1229) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 1229 :=
  by rcases he with ⟨j, hj⟩; omega
private theorem exists_1230 (he : Even 1230) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 1230 :=
  ⟨1229, 1, Or.inr (by norm_num), by norm_num [T]⟩
private theorem exists_1231 (he : Even 1231) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 1231 :=
  by rcases he with ⟨j, hj⟩; omega
private theorem exists_1232 (he : Even 1232) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 1232 :=
  ⟨1231, 1, Or.inr (by norm_num), by norm_num [T]⟩
private theorem exists_1233 (he : Even 1233) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 1233 :=
  by rcases he with ⟨j, hj⟩; omega
private theorem exists_1234 (he : Even 1234) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 1234 :=
  ⟨1231, 2, Or.inr (by norm_num), by norm_num [T]⟩
private theorem exists_1235 (he : Even 1235) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 1235 :=
  by rcases he with ⟨j, hj⟩; omega
private theorem exists_1236 (he : Even 1236) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 1236 :=
  ⟨1181, 10, Or.inr (by norm_num), by norm_num [T]⟩
private theorem exists_1237 (he : Even 1237) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 1237 :=
  by rcases he with ⟨j, hj⟩; omega
private theorem exists_1238 (he : Even 1238) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 1238 :=
  ⟨1237, 1, Or.inr (by norm_num), by norm_num [T]⟩
private theorem exists_1239 (he : Even 1239) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 1239 :=
  by rcases he with ⟨j, hj⟩; omega
private theorem exists_1240 (he : Even 1240) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 1240 :=
  ⟨1237, 2, Or.inr (by norm_num), by norm_num [T]⟩
private theorem exists_1241 (he : Even 1241) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 1241 :=
  by rcases he with ⟨j, hj⟩; omega
private theorem exists_1242 (he : Even 1242) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 1242 :=
  ⟨1187, 10, Or.inr (by norm_num), by norm_num [T]⟩
private theorem exists_1243 (he : Even 1243) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 1243 :=
  by rcases he with ⟨j, hj⟩; omega
private theorem exists_1244 (he : Even 1244) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 1244 :=
  ⟨1229, 5, Or.inr (by norm_num), by norm_num [T]⟩
private theorem exists_1245 (he : Even 1245) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 1245 :=
  by rcases he with ⟨j, hj⟩; omega
private theorem exists_1246 (he : Even 1246) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 1246 :=
  ⟨1231, 5, Or.inr (by norm_num), by norm_num [T]⟩
private theorem exists_1247 (he : Even 1247) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 1247 :=
  by rcases he with ⟨j, hj⟩; omega
private theorem exists_1248 (he : Even 1248) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 1248 :=
  ⟨1193, 10, Or.inr (by norm_num), by norm_num [T]⟩
private theorem exists_1249 (he : Even 1249) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 1249 :=
  by rcases he with ⟨j, hj⟩; omega
private theorem exists_1250 (he : Even 1250) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 1250 :=
  ⟨1249, 1, Or.inr (by norm_num), by norm_num [T]⟩
private theorem exists_1251 (he : Even 1251) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 1251 :=
  by rcases he with ⟨j, hj⟩; omega
private theorem exists_1252 (he : Even 1252) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 1252 :=
  ⟨1249, 2, Or.inr (by norm_num), by norm_num [T]⟩
private theorem exists_1253 (he : Even 1253) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 1253 :=
  by rcases he with ⟨j, hj⟩; omega
private theorem exists_1254 (he : Even 1254) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 1254 :=
  ⟨1163, 13, Or.inr (by norm_num), by norm_num [T]⟩
private theorem exists_1255 (he : Even 1255) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 1255 :=
  by rcases he with ⟨j, hj⟩; omega
private theorem exists_1256 (he : Even 1256) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 1256 :=
  ⟨1201, 10, Or.inr (by norm_num), by norm_num [T]⟩
private theorem exists_1257 (he : Even 1257) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 1257 :=
  by rcases he with ⟨j, hj⟩; omega
private theorem exists_1258 (he : Even 1258) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 1258 :=
  ⟨1237, 6, Or.inr (by norm_num), by norm_num [T]⟩
private theorem exists_1259 (he : Even 1259) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 1259 :=
  by rcases he with ⟨j, hj⟩; omega
private theorem exists_1260 (he : Even 1260) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 1260 :=
  ⟨1259, 1, Or.inr (by norm_num), by norm_num [T]⟩
private theorem exists_1261 (he : Even 1261) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 1261 :=
  by rcases he with ⟨j, hj⟩; omega
private theorem exists_1262 (he : Even 1262) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 1262 :=
  ⟨1259, 2, Or.inr (by norm_num), by norm_num [T]⟩
private theorem exists_1263 (he : Even 1263) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 1263 :=
  by rcases he with ⟨j, hj⟩; omega
private theorem exists_1264 (he : Even 1264) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 1264 :=
  ⟨1249, 5, Or.inr (by norm_num), by norm_num [T]⟩
private theorem exists_1265 (he : Even 1265) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 1265 :=
  by rcases he with ⟨j, hj⟩; omega
private theorem exists_1266 (he : Even 1266) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 1266 :=
  ⟨1013, 22, Or.inr (by norm_num), by norm_num [T]⟩

private theorem block_1117_1141 (n : ℕ) (hlo : 1117 ≤ n) (hhi : n ≤ 1141) (h0 : Even n) :
    ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = n := by
  interval_cases n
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
private theorem block_1142_1166 (n : ℕ) (hlo : 1142 ≤ n) (hhi : n ≤ 1166) (h0 : Even n) :
    ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = n := by
  interval_cases n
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
private theorem block_1167_1191 (n : ℕ) (hlo : 1167 ≤ n) (hhi : n ≤ 1191) (h0 : Even n) :
    ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = n := by
  interval_cases n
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
private theorem block_1192_1216 (n : ℕ) (hlo : 1192 ≤ n) (hhi : n ≤ 1216) (h0 : Even n) :
    ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = n := by
  interval_cases n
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
private theorem block_1217_1241 (n : ℕ) (hlo : 1217 ≤ n) (hhi : n ≤ 1241) (h0 : Even n) :
    ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = n := by
  interval_cases n
  · exact exists_1217 h0
  · exact exists_1218 h0
  · exact exists_1219 h0
  · exact exists_1220 h0
  · exact exists_1221 h0
  · exact exists_1222 h0
  · exact exists_1223 h0
  · exact exists_1224 h0
  · exact exists_1225 h0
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
private theorem block_1242_1266 (n : ℕ) (hlo : 1242 ≤ n) (hhi : n ≤ 1266) (h0 : Even n) :
    ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = n := by
  interval_cases n
  · exact exists_1242 h0
  · exact exists_1243 h0
  · exact exists_1244 h0
  · exact exists_1245 h0
  · exact exists_1246 h0
  · exact exists_1247 h0
  · exact exists_1248 h0
  · exact exists_1249 h0
  · exact exists_1250 h0
  · exact exists_1251 h0
  · exact exists_1252 h0
  · exact exists_1253 h0
  · exact exists_1254 h0
  · exact exists_1255 h0
  · exact exists_1256 h0
  · exact exists_1257 h0
  · exact exists_1258 h0
  · exact exists_1259 h0
  · exact exists_1260 h0
  · exact exists_1261 h0
  · exact exists_1262 h0
  · exact exists_1263 h0
  · exact exists_1264 h0
  · exact exists_1265 h0
  · exact exists_1266 h0

private theorem of_range (n : ℕ) (hlo : 1117 ≤ n) (hN : n ≤ 1266) (h0 : Even n) :
    ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = n := by
  rcases Nat.lt_or_ge n 1142 with h1142 | h1142
  · exact block_1117_1141 n hlo (Nat.lt_succ_iff.mp h1142) h0
  rcases Nat.lt_or_ge n 1167 with h1167 | h1167
  · exact block_1142_1166 n h1142 (Nat.lt_succ_iff.mp h1167) h0
  rcases Nat.lt_or_ge n 1192 with h1192 | h1192
  · exact block_1167_1191 n h1167 (Nat.lt_succ_iff.mp h1192) h0
  rcases Nat.lt_or_ge n 1217 with h1217 | h1217
  · exact block_1192_1216 n h1192 (Nat.lt_succ_iff.mp h1217) h0
  rcases Nat.lt_or_ge n 1242 with h1242 | h1242
  · exact block_1217_1241 n h1217 (Nat.lt_succ_iff.mp h1242) h0
  exact block_1242_1266 n h1242 hN h0

def H1 : Prop := ∀ n : ℕ, 1116 < n → n ≤ 1266 → Even n → ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = n

def H2 : Prop := ∀ n : ℕ, 1266 < n → Even n → ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = n

theorem H1_holds : H1 := by
  intro n hlo hhi h0
  have hl : 1117 ≤ n := by omega
  exact of_range n hl hhi h0

theorem main : H1 → H2 → OMA.R_oeis_a132399_R2_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 n hlo a0
  by_cases hle : n ≤ 1266
  · exact h1 n hlo hle a0
  · exact h2 n (by omega) a0

end OMA.R_oeis_a132399_R2_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

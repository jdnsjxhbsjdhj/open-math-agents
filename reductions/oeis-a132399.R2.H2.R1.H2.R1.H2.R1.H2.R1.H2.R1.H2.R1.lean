import OMAReductions.R_oeis_a132399_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
import Mathlib

/-! Threshold split for H2 of oeis-a132399.R2.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1 at n = 1266 (cases in [1117, 1266]). -/

open OMA.S_oeis_a132399

namespace OMA.R_oeis_a132399_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

private theorem exists_1117 (ho : Odd 1117) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 1117 :=
  ⟨1117, 0, Or.inr (by norm_num), by norm_num [T]⟩
private theorem exists_1118 (ho : Odd 1118) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 1118 :=
  by rcases ho with ⟨j, hj⟩; omega
private theorem exists_1119 (ho : Odd 1119) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 1119 :=
  ⟨1109, 4, Or.inr (by norm_num), by norm_num [T]⟩
private theorem exists_1120 (ho : Odd 1120) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 1120 :=
  by rcases ho with ⟨j, hj⟩; omega
private theorem exists_1121 (ho : Odd 1121) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 1121 :=
  ⟨1093, 7, Or.inr (by norm_num), by norm_num [T]⟩
private theorem exists_1122 (ho : Odd 1122) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 1122 :=
  by rcases ho with ⟨j, hj⟩; omega
private theorem exists_1123 (ho : Odd 1123) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 1123 :=
  ⟨1123, 0, Or.inr (by norm_num), by norm_num [T]⟩
private theorem exists_1124 (ho : Odd 1124) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 1124 :=
  by rcases ho with ⟨j, hj⟩; omega
private theorem exists_1125 (ho : Odd 1125) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 1125 :=
  ⟨1097, 7, Or.inr (by norm_num), by norm_num [T]⟩
private theorem exists_1126 (ho : Odd 1126) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 1126 :=
  by rcases ho with ⟨j, hj⟩; omega
private theorem exists_1127 (ho : Odd 1127) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 1127 :=
  ⟨1117, 4, Or.inr (by norm_num), by norm_num [T]⟩
private theorem exists_1128 (ho : Odd 1128) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 1128 :=
  by rcases ho with ⟨j, hj⟩; omega
private theorem exists_1129 (ho : Odd 1129) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 1129 :=
  ⟨1129, 0, Or.inr (by norm_num), by norm_num [T]⟩
private theorem exists_1130 (ho : Odd 1130) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 1130 :=
  by rcases ho with ⟨j, hj⟩; omega
private theorem exists_1131 (ho : Odd 1131) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 1131 :=
  ⟨1103, 7, Or.inr (by norm_num), by norm_num [T]⟩
private theorem exists_1132 (ho : Odd 1132) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 1132 :=
  by rcases ho with ⟨j, hj⟩; omega
private theorem exists_1133 (ho : Odd 1133) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 1133 :=
  ⟨1123, 4, Or.inr (by norm_num), by norm_num [T]⟩
private theorem exists_1134 (ho : Odd 1134) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 1134 :=
  by rcases ho with ⟨j, hj⟩; omega
private theorem exists_1135 (ho : Odd 1135) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 1135 :=
  ⟨1129, 3, Or.inr (by norm_num), by norm_num [T]⟩
private theorem exists_1136 (ho : Odd 1136) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 1136 :=
  by rcases ho with ⟨j, hj⟩; omega
private theorem exists_1137 (ho : Odd 1137) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 1137 :=
  ⟨1109, 7, Or.inr (by norm_num), by norm_num [T]⟩
private theorem exists_1138 (ho : Odd 1138) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 1138 :=
  by rcases ho with ⟨j, hj⟩; omega
private theorem exists_1139 (ho : Odd 1139) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 1139 :=
  ⟨1129, 4, Or.inr (by norm_num), by norm_num [T]⟩
private theorem exists_1140 (ho : Odd 1140) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 1140 :=
  by rcases ho with ⟨j, hj⟩; omega
private theorem exists_1141 (ho : Odd 1141) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 1141 :=
  ⟨1063, 12, Or.inr (by norm_num), by norm_num [T]⟩
private theorem exists_1142 (ho : Odd 1142) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 1142 :=
  by rcases ho with ⟨j, hj⟩; omega
private theorem exists_1143 (ho : Odd 1143) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 1143 :=
  ⟨953, 19, Or.inr (by norm_num), by norm_num [T]⟩
private theorem exists_1144 (ho : Odd 1144) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 1144 :=
  by rcases ho with ⟨j, hj⟩; omega
private theorem exists_1145 (ho : Odd 1145) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 1145 :=
  ⟨1117, 7, Or.inr (by norm_num), by norm_num [T]⟩
private theorem exists_1146 (ho : Odd 1146) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 1146 :=
  by rcases ho with ⟨j, hj⟩; omega
private theorem exists_1147 (ho : Odd 1147) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 1147 :=
  ⟨1069, 12, Or.inr (by norm_num), by norm_num [T]⟩
private theorem exists_1148 (ho : Odd 1148) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 1148 :=
  by rcases ho with ⟨j, hj⟩; omega
private theorem exists_1149 (ho : Odd 1149) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 1149 :=
  ⟨1013, 16, Or.inr (by norm_num), by norm_num [T]⟩
private theorem exists_1150 (ho : Odd 1150) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 1150 :=
  by rcases ho with ⟨j, hj⟩; omega
private theorem exists_1151 (ho : Odd 1151) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 1151 :=
  ⟨1151, 0, Or.inr (by norm_num), by norm_num [T]⟩
private theorem exists_1152 (ho : Odd 1152) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 1152 :=
  by rcases ho with ⟨j, hj⟩; omega
private theorem exists_1153 (ho : Odd 1153) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 1153 :=
  ⟨1153, 0, Or.inr (by norm_num), by norm_num [T]⟩
private theorem exists_1154 (ho : Odd 1154) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 1154 :=
  by rcases ho with ⟨j, hj⟩; omega
private theorem exists_1155 (ho : Odd 1155) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 1155 :=
  ⟨1019, 16, Or.inr (by norm_num), by norm_num [T]⟩
private theorem exists_1156 (ho : Odd 1156) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 1156 :=
  by rcases ho with ⟨j, hj⟩; omega
private theorem exists_1157 (ho : Odd 1157) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 1157 :=
  ⟨1151, 3, Or.inr (by norm_num), by norm_num [T]⟩
private theorem exists_1158 (ho : Odd 1158) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 1158 :=
  by rcases ho with ⟨j, hj⟩; omega
private theorem exists_1159 (ho : Odd 1159) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 1159 :=
  ⟨1153, 3, Or.inr (by norm_num), by norm_num [T]⟩
private theorem exists_1160 (ho : Odd 1160) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 1160 :=
  by rcases ho with ⟨j, hj⟩; omega
private theorem exists_1161 (ho : Odd 1161) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 1161 :=
  ⟨1151, 4, Or.inr (by norm_num), by norm_num [T]⟩
private theorem exists_1162 (ho : Odd 1162) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 1162 :=
  by rcases ho with ⟨j, hj⟩; omega
private theorem exists_1163 (ho : Odd 1163) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 1163 :=
  ⟨1163, 0, Or.inr (by norm_num), by norm_num [T]⟩
private theorem exists_1164 (ho : Odd 1164) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 1164 :=
  by rcases ho with ⟨j, hj⟩; omega
private theorem exists_1165 (ho : Odd 1165) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 1165 :=
  ⟨1129, 8, Or.inr (by norm_num), by norm_num [T]⟩
private theorem exists_1166 (ho : Odd 1166) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 1166 :=
  by rcases ho with ⟨j, hj⟩; omega
private theorem exists_1167 (ho : Odd 1167) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 1167 :=
  ⟨1031, 16, Or.inr (by norm_num), by norm_num [T]⟩
private theorem exists_1168 (ho : Odd 1168) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 1168 :=
  by rcases ho with ⟨j, hj⟩; omega
private theorem exists_1169 (ho : Odd 1169) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 1169 :=
  ⟨1163, 3, Or.inr (by norm_num), by norm_num [T]⟩
private theorem exists_1170 (ho : Odd 1170) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 1170 :=
  by rcases ho with ⟨j, hj⟩; omega
private theorem exists_1171 (ho : Odd 1171) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 1171 :=
  ⟨1171, 0, Or.inr (by norm_num), by norm_num [T]⟩
private theorem exists_1172 (ho : Odd 1172) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 1172 :=
  by rcases ho with ⟨j, hj⟩; omega
private theorem exists_1173 (ho : Odd 1173) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 1173 :=
  ⟨1163, 4, Or.inr (by norm_num), by norm_num [T]⟩
private theorem exists_1174 (ho : Odd 1174) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 1174 :=
  by rcases ho with ⟨j, hj⟩; omega
private theorem exists_1175 (ho : Odd 1175) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 1175 :=
  ⟨1109, 11, Or.inr (by norm_num), by norm_num [T]⟩
private theorem exists_1176 (ho : Odd 1176) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 1176 :=
  by rcases ho with ⟨j, hj⟩; omega
private theorem exists_1177 (ho : Odd 1177) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 1177 :=
  ⟨1171, 3, Or.inr (by norm_num), by norm_num [T]⟩
private theorem exists_1178 (ho : Odd 1178) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 1178 :=
  by rcases ho with ⟨j, hj⟩; omega
private theorem exists_1179 (ho : Odd 1179) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 1179 :=
  ⟨1151, 7, Or.inr (by norm_num), by norm_num [T]⟩
private theorem exists_1180 (ho : Odd 1180) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 1180 :=
  by rcases ho with ⟨j, hj⟩; omega
private theorem exists_1181 (ho : Odd 1181) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 1181 :=
  ⟨1181, 0, Or.inr (by norm_num), by norm_num [T]⟩
private theorem exists_1182 (ho : Odd 1182) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 1182 :=
  by rcases ho with ⟨j, hj⟩; omega
private theorem exists_1183 (ho : Odd 1183) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 1183 :=
  ⟨1117, 11, Or.inr (by norm_num), by norm_num [T]⟩
private theorem exists_1184 (ho : Odd 1184) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 1184 :=
  by rcases ho with ⟨j, hj⟩; omega
private theorem exists_1185 (ho : Odd 1185) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 1185 :=
  ⟨1049, 16, Or.inr (by norm_num), by norm_num [T]⟩
private theorem exists_1186 (ho : Odd 1186) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 1186 :=
  by rcases ho with ⟨j, hj⟩; omega
private theorem exists_1187 (ho : Odd 1187) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 1187 :=
  ⟨1187, 0, Or.inr (by norm_num), by norm_num [T]⟩
private theorem exists_1188 (ho : Odd 1188) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 1188 :=
  by rcases ho with ⟨j, hj⟩; omega
private theorem exists_1189 (ho : Odd 1189) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 1189 :=
  ⟨1153, 8, Or.inr (by norm_num), by norm_num [T]⟩
private theorem exists_1190 (ho : Odd 1190) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 1190 :=
  by rcases ho with ⟨j, hj⟩; omega
private theorem exists_1191 (ho : Odd 1191) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 1191 :=
  ⟨1181, 4, Or.inr (by norm_num), by norm_num [T]⟩
private theorem exists_1192 (ho : Odd 1192) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 1192 :=
  by rcases ho with ⟨j, hj⟩; omega
private theorem exists_1193 (ho : Odd 1193) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 1193 :=
  ⟨1193, 0, Or.inr (by norm_num), by norm_num [T]⟩
private theorem exists_1194 (ho : Odd 1194) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 1194 :=
  by rcases ho with ⟨j, hj⟩; omega
private theorem exists_1195 (ho : Odd 1195) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 1195 :=
  ⟨1129, 11, Or.inr (by norm_num), by norm_num [T]⟩
private theorem exists_1196 (ho : Odd 1196) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 1196 :=
  by rcases ho with ⟨j, hj⟩; omega
private theorem exists_1197 (ho : Odd 1197) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 1197 :=
  ⟨1187, 4, Or.inr (by norm_num), by norm_num [T]⟩
private theorem exists_1198 (ho : Odd 1198) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 1198 :=
  by rcases ho with ⟨j, hj⟩; omega
private theorem exists_1199 (ho : Odd 1199) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 1199 :=
  ⟨1193, 3, Or.inr (by norm_num), by norm_num [T]⟩
private theorem exists_1200 (ho : Odd 1200) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 1200 :=
  by rcases ho with ⟨j, hj⟩; omega
private theorem exists_1201 (ho : Odd 1201) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 1201 :=
  ⟨1201, 0, Or.inr (by norm_num), by norm_num [T]⟩
private theorem exists_1202 (ho : Odd 1202) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 1202 :=
  by rcases ho with ⟨j, hj⟩; omega
private theorem exists_1203 (ho : Odd 1203) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 1203 :=
  ⟨1193, 4, Or.inr (by norm_num), by norm_num [T]⟩
private theorem exists_1204 (ho : Odd 1204) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 1204 :=
  by rcases ho with ⟨j, hj⟩; omega
private theorem exists_1205 (ho : Odd 1205) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 1205 :=
  ⟨1069, 16, Or.inr (by norm_num), by norm_num [T]⟩
private theorem exists_1206 (ho : Odd 1206) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 1206 :=
  by rcases ho with ⟨j, hj⟩; omega
private theorem exists_1207 (ho : Odd 1207) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 1207 :=
  ⟨1201, 3, Or.inr (by norm_num), by norm_num [T]⟩
private theorem exists_1208 (ho : Odd 1208) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 1208 :=
  by rcases ho with ⟨j, hj⟩; omega
private theorem exists_1209 (ho : Odd 1209) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 1209 :=
  ⟨1181, 7, Or.inr (by norm_num), by norm_num [T]⟩
private theorem exists_1210 (ho : Odd 1210) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 1210 :=
  by rcases ho with ⟨j, hj⟩; omega
private theorem exists_1211 (ho : Odd 1211) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 1211 :=
  ⟨1201, 4, Or.inr (by norm_num), by norm_num [T]⟩
private theorem exists_1212 (ho : Odd 1212) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 1212 :=
  by rcases ho with ⟨j, hj⟩; omega
private theorem exists_1213 (ho : Odd 1213) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 1213 :=
  ⟨1213, 0, Or.inr (by norm_num), by norm_num [T]⟩
private theorem exists_1214 (ho : Odd 1214) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 1214 :=
  by rcases ho with ⟨j, hj⟩; omega
private theorem exists_1215 (ho : Odd 1215) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 1215 :=
  ⟨1187, 7, Or.inr (by norm_num), by norm_num [T]⟩
private theorem exists_1216 (ho : Odd 1216) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 1216 :=
  by rcases ho with ⟨j, hj⟩; omega
private theorem exists_1217 (ho : Odd 1217) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 1217 :=
  ⟨1217, 0, Or.inr (by norm_num), by norm_num [T]⟩
private theorem exists_1218 (ho : Odd 1218) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 1218 :=
  by rcases ho with ⟨j, hj⟩; omega
private theorem exists_1219 (ho : Odd 1219) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 1219 :=
  ⟨1213, 3, Or.inr (by norm_num), by norm_num [T]⟩
private theorem exists_1220 (ho : Odd 1220) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 1220 :=
  by rcases ho with ⟨j, hj⟩; omega
private theorem exists_1221 (ho : Odd 1221) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 1221 :=
  ⟨1193, 7, Or.inr (by norm_num), by norm_num [T]⟩
private theorem exists_1222 (ho : Odd 1222) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 1222 :=
  by rcases ho with ⟨j, hj⟩; omega
private theorem exists_1223 (ho : Odd 1223) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 1223 :=
  ⟨1223, 0, Or.inr (by norm_num), by norm_num [T]⟩
private theorem exists_1224 (ho : Odd 1224) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 1224 :=
  by rcases ho with ⟨j, hj⟩; omega
private theorem exists_1225 (ho : Odd 1225) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 1225 :=
  ⟨97, 47, Or.inr (by norm_num), by norm_num [T]⟩
private theorem exists_1226 (ho : Odd 1226) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 1226 :=
  by rcases ho with ⟨j, hj⟩; omega
private theorem exists_1227 (ho : Odd 1227) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 1227 :=
  ⟨1217, 4, Or.inr (by norm_num), by norm_num [T]⟩
private theorem exists_1228 (ho : Odd 1228) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 1228 :=
  by rcases ho with ⟨j, hj⟩; omega
private theorem exists_1229 (ho : Odd 1229) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 1229 :=
  ⟨1229, 0, Or.inr (by norm_num), by norm_num [T]⟩
private theorem exists_1230 (ho : Odd 1230) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 1230 :=
  by rcases ho with ⟨j, hj⟩; omega
private theorem exists_1231 (ho : Odd 1231) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 1231 :=
  ⟨1231, 0, Or.inr (by norm_num), by norm_num [T]⟩
private theorem exists_1232 (ho : Odd 1232) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 1232 :=
  by rcases ho with ⟨j, hj⟩; omega
private theorem exists_1233 (ho : Odd 1233) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 1233 :=
  ⟨1223, 4, Or.inr (by norm_num), by norm_num [T]⟩
private theorem exists_1234 (ho : Odd 1234) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 1234 :=
  by rcases ho with ⟨j, hj⟩; omega
private theorem exists_1235 (ho : Odd 1235) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 1235 :=
  ⟨1229, 3, Or.inr (by norm_num), by norm_num [T]⟩
private theorem exists_1236 (ho : Odd 1236) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 1236 :=
  by rcases ho with ⟨j, hj⟩; omega
private theorem exists_1237 (ho : Odd 1237) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 1237 :=
  ⟨1237, 0, Or.inr (by norm_num), by norm_num [T]⟩
private theorem exists_1238 (ho : Odd 1238) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 1238 :=
  by rcases ho with ⟨j, hj⟩; omega
private theorem exists_1239 (ho : Odd 1239) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 1239 :=
  ⟨1229, 4, Or.inr (by norm_num), by norm_num [T]⟩
private theorem exists_1240 (ho : Odd 1240) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 1240 :=
  by rcases ho with ⟨j, hj⟩; omega
private theorem exists_1241 (ho : Odd 1241) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 1241 :=
  ⟨1231, 4, Or.inr (by norm_num), by norm_num [T]⟩
private theorem exists_1242 (ho : Odd 1242) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 1242 :=
  by rcases ho with ⟨j, hj⟩; omega
private theorem exists_1243 (ho : Odd 1243) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 1243 :=
  ⟨1237, 3, Or.inr (by norm_num), by norm_num [T]⟩
private theorem exists_1244 (ho : Odd 1244) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 1244 :=
  by rcases ho with ⟨j, hj⟩; omega
private theorem exists_1245 (ho : Odd 1245) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 1245 :=
  ⟨1217, 7, Or.inr (by norm_num), by norm_num [T]⟩
private theorem exists_1246 (ho : Odd 1246) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 1246 :=
  by rcases ho with ⟨j, hj⟩; omega
private theorem exists_1247 (ho : Odd 1247) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 1247 :=
  ⟨1237, 4, Or.inr (by norm_num), by norm_num [T]⟩
private theorem exists_1248 (ho : Odd 1248) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 1248 :=
  by rcases ho with ⟨j, hj⟩; omega
private theorem exists_1249 (ho : Odd 1249) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 1249 :=
  ⟨1249, 0, Or.inr (by norm_num), by norm_num [T]⟩
private theorem exists_1250 (ho : Odd 1250) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 1250 :=
  by rcases ho with ⟨j, hj⟩; omega
private theorem exists_1251 (ho : Odd 1251) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 1251 :=
  ⟨1223, 7, Or.inr (by norm_num), by norm_num [T]⟩
private theorem exists_1252 (ho : Odd 1252) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 1252 :=
  by rcases ho with ⟨j, hj⟩; omega
private theorem exists_1253 (ho : Odd 1253) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 1253 :=
  ⟨1217, 8, Or.inr (by norm_num), by norm_num [T]⟩
private theorem exists_1254 (ho : Odd 1254) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 1254 :=
  by rcases ho with ⟨j, hj⟩; omega
private theorem exists_1255 (ho : Odd 1255) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 1255 :=
  ⟨1249, 3, Or.inr (by norm_num), by norm_num [T]⟩
private theorem exists_1256 (ho : Odd 1256) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 1256 :=
  by rcases ho with ⟨j, hj⟩; omega
private theorem exists_1257 (ho : Odd 1257) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 1257 :=
  ⟨1229, 7, Or.inr (by norm_num), by norm_num [T]⟩
private theorem exists_1258 (ho : Odd 1258) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 1258 :=
  by rcases ho with ⟨j, hj⟩; omega
private theorem exists_1259 (ho : Odd 1259) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 1259 :=
  ⟨1259, 0, Or.inr (by norm_num), by norm_num [T]⟩
private theorem exists_1260 (ho : Odd 1260) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 1260 :=
  by rcases ho with ⟨j, hj⟩; omega
private theorem exists_1261 (ho : Odd 1261) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 1261 :=
  ⟨1051, 20, Or.inr (by norm_num), by norm_num [T]⟩
private theorem exists_1262 (ho : Odd 1262) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 1262 :=
  by rcases ho with ⟨j, hj⟩; omega
private theorem exists_1263 (ho : Odd 1263) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 1263 :=
  ⟨857, 28, Or.inr (by norm_num), by norm_num [T]⟩
private theorem exists_1264 (ho : Odd 1264) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 1264 :=
  by rcases ho with ⟨j, hj⟩; omega
private theorem exists_1265 (ho : Odd 1265) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 1265 :=
  ⟨1259, 3, Or.inr (by norm_num), by norm_num [T]⟩
private theorem exists_1266 (ho : Odd 1266) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 1266 :=
  by rcases ho with ⟨j, hj⟩; omega

private theorem block_1117_1141 (n : ℕ) (hlo : 1117 ≤ n) (hhi : n ≤ 1141) (h0 : Odd n) :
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
private theorem block_1142_1166 (n : ℕ) (hlo : 1142 ≤ n) (hhi : n ≤ 1166) (h0 : Odd n) :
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
private theorem block_1167_1191 (n : ℕ) (hlo : 1167 ≤ n) (hhi : n ≤ 1191) (h0 : Odd n) :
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
private theorem block_1192_1216 (n : ℕ) (hlo : 1192 ≤ n) (hhi : n ≤ 1216) (h0 : Odd n) :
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
private theorem block_1217_1241 (n : ℕ) (hlo : 1217 ≤ n) (hhi : n ≤ 1241) (h0 : Odd n) :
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
private theorem block_1242_1266 (n : ℕ) (hlo : 1242 ≤ n) (hhi : n ≤ 1266) (h0 : Odd n) :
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

private theorem of_range (n : ℕ) (hlo : 1117 ≤ n) (hN : n ≤ 1266) (h0 : Odd n) :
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

def H1 : Prop := ∀ n : ℕ, 1116 < n → n ≤ 1266 → Odd n → ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = n

def H2 : Prop := ∀ n : ℕ, 1266 < n → Odd n → ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = n

theorem H1_holds : H1 := by
  intro n hlo hhi h0
  have hl : 1117 ≤ n := by omega
  exact of_range n hl hhi h0

theorem main : H1 → H2 → OMA.R_oeis_a132399_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 n hlo a0
  by_cases hle : n ≤ 1266
  · exact h1 n hlo hle a0
  · exact h2 n (by omega) a0

end OMA.R_oeis_a132399_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

import OMAReductions.R_oeis_a219252_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1
import Mathlib

/-! Threshold split for H2 of oeis-a219252.R1.H1.R1.H2.R1.H2.R1.H2.R1.H2.R1 at m = 1300 (cases in [1151, 1300]). -/

namespace OMA.R_oeis_a219252_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

private theorem exists_1151 (ho : Odd 1151) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 1151 = p + 4 * q :=
  ⟨1123, 7, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1152 (ho : Odd 1152) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 1152 = p + 4 * q :=
  absurd ho (by decide)
private theorem exists_1153 (ho : Odd 1153) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 1153 = p + 4 * q :=
  ⟨1109, 11, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1154 (ho : Odd 1154) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 1154 = p + 4 * q :=
  absurd ho (by decide)
private theorem exists_1155 (ho : Odd 1155) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 1155 = p + 4 * q :=
  ⟨1103, 13, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1156 (ho : Odd 1156) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 1156 = p + 4 * q :=
  absurd ho (by decide)
private theorem exists_1157 (ho : Odd 1157) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 1157 = p + 4 * q :=
  ⟨1129, 7, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1158 (ho : Odd 1158) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 1158 = p + 4 * q :=
  absurd ho (by decide)
private theorem exists_1159 (ho : Odd 1159) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 1159 = p + 4 * q :=
  ⟨1151, 2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1160 (ho : Odd 1160) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 1160 = p + 4 * q :=
  absurd ho (by decide)
private theorem exists_1161 (ho : Odd 1161) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 1161 = p + 4 * q :=
  ⟨1153, 2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1162 (ho : Odd 1162) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 1162 = p + 4 * q :=
  absurd ho (by decide)
private theorem exists_1163 (ho : Odd 1163) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 1163 = p + 4 * q :=
  ⟨1151, 3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1164 (ho : Odd 1164) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 1164 = p + 4 * q :=
  absurd ho (by decide)
private theorem exists_1165 (ho : Odd 1165) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 1165 = p + 4 * q :=
  ⟨1153, 3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1166 (ho : Odd 1166) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 1166 = p + 4 * q :=
  absurd ho (by decide)
private theorem exists_1167 (ho : Odd 1167) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 1167 = p + 4 * q :=
  ⟨1123, 11, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1168 (ho : Odd 1168) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 1168 = p + 4 * q :=
  absurd ho (by decide)
private theorem exists_1169 (ho : Odd 1169) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 1169 = p + 4 * q :=
  ⟨1117, 13, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1170 (ho : Odd 1170) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 1170 = p + 4 * q :=
  absurd ho (by decide)
private theorem exists_1171 (ho : Odd 1171) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 1171 = p + 4 * q :=
  ⟨1163, 2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1172 (ho : Odd 1172) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 1172 = p + 4 * q :=
  absurd ho (by decide)
private theorem exists_1173 (ho : Odd 1173) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 1173 = p + 4 * q :=
  ⟨1153, 5, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1174 (ho : Odd 1174) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 1174 = p + 4 * q :=
  absurd ho (by decide)
private theorem exists_1175 (ho : Odd 1175) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 1175 = p + 4 * q :=
  ⟨1163, 3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1176 (ho : Odd 1176) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 1176 = p + 4 * q :=
  absurd ho (by decide)
private theorem exists_1177 (ho : Odd 1177) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 1177 = p + 4 * q :=
  ⟨1109, 17, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1178 (ho : Odd 1178) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 1178 = p + 4 * q :=
  absurd ho (by decide)
private theorem exists_1179 (ho : Odd 1179) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 1179 = p + 4 * q :=
  ⟨1171, 2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1180 (ho : Odd 1180) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 1180 = p + 4 * q :=
  absurd ho (by decide)
private theorem exists_1181 (ho : Odd 1181) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 1181 = p + 4 * q :=
  ⟨1153, 7, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1182 (ho : Odd 1182) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 1182 = p + 4 * q :=
  absurd ho (by decide)
private theorem exists_1183 (ho : Odd 1183) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 1183 = p + 4 * q :=
  ⟨1171, 3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1184 (ho : Odd 1184) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 1184 = p + 4 * q :=
  absurd ho (by decide)
private theorem exists_1185 (ho : Odd 1185) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 1185 = p + 4 * q :=
  ⟨1117, 17, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1186 (ho : Odd 1186) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 1186 = p + 4 * q :=
  absurd ho (by decide)
private theorem exists_1187 (ho : Odd 1187) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 1187 = p + 4 * q :=
  ⟨1063, 31, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1188 (ho : Odd 1188) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 1188 = p + 4 * q :=
  absurd ho (by decide)
private theorem exists_1189 (ho : Odd 1189) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 1189 = p + 4 * q :=
  ⟨1181, 2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1190 (ho : Odd 1190) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 1190 = p + 4 * q :=
  absurd ho (by decide)
private theorem exists_1191 (ho : Odd 1191) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 1191 = p + 4 * q :=
  ⟨1171, 5, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1192 (ho : Odd 1192) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 1192 = p + 4 * q :=
  absurd ho (by decide)
private theorem exists_1193 (ho : Odd 1193) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 1193 = p + 4 * q :=
  ⟨1181, 3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1194 (ho : Odd 1194) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 1194 = p + 4 * q :=
  absurd ho (by decide)
private theorem exists_1195 (ho : Odd 1195) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 1195 = p + 4 * q :=
  ⟨1187, 2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1196 (ho : Odd 1196) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 1196 = p + 4 * q :=
  absurd ho (by decide)
private theorem exists_1197 (ho : Odd 1197) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 1197 = p + 4 * q :=
  ⟨1153, 11, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1198 (ho : Odd 1198) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 1198 = p + 4 * q :=
  absurd ho (by decide)
private theorem exists_1199 (ho : Odd 1199) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 1199 = p + 4 * q :=
  ⟨1187, 3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1200 (ho : Odd 1200) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 1200 = p + 4 * q :=
  absurd ho (by decide)
private theorem exists_1201 (ho : Odd 1201) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 1201 = p + 4 * q :=
  ⟨1193, 2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1202 (ho : Odd 1202) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 1202 = p + 4 * q :=
  absurd ho (by decide)
private theorem exists_1203 (ho : Odd 1203) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 1203 = p + 4 * q :=
  ⟨1151, 13, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1204 (ho : Odd 1204) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 1204 = p + 4 * q :=
  absurd ho (by decide)
private theorem exists_1205 (ho : Odd 1205) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 1205 = p + 4 * q :=
  ⟨1193, 3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1206 (ho : Odd 1206) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 1206 = p + 4 * q :=
  absurd ho (by decide)
private theorem exists_1207 (ho : Odd 1207) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 1207 = p + 4 * q :=
  ⟨1187, 5, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1208 (ho : Odd 1208) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 1208 = p + 4 * q :=
  absurd ho (by decide)
private theorem exists_1209 (ho : Odd 1209) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 1209 = p + 4 * q :=
  ⟨1201, 2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1210 (ho : Odd 1210) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 1210 = p + 4 * q :=
  absurd ho (by decide)
private theorem exists_1211 (ho : Odd 1211) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 1211 = p + 4 * q :=
  ⟨1087, 31, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1212 (ho : Odd 1212) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 1212 = p + 4 * q :=
  absurd ho (by decide)
private theorem exists_1213 (ho : Odd 1213) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 1213 = p + 4 * q :=
  ⟨1201, 3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1214 (ho : Odd 1214) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 1214 = p + 4 * q :=
  absurd ho (by decide)
private theorem exists_1215 (ho : Odd 1215) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 1215 = p + 4 * q :=
  ⟨1187, 7, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1216 (ho : Odd 1216) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 1216 = p + 4 * q :=
  absurd ho (by decide)
private theorem exists_1217 (ho : Odd 1217) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 1217 = p + 4 * q :=
  ⟨1093, 31, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1218 (ho : Odd 1218) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 1218 = p + 4 * q :=
  absurd ho (by decide)
private theorem exists_1219 (ho : Odd 1219) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 1219 = p + 4 * q :=
  ⟨1151, 17, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1220 (ho : Odd 1220) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 1220 = p + 4 * q :=
  absurd ho (by decide)
private theorem exists_1221 (ho : Odd 1221) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 1221 = p + 4 * q :=
  ⟨1213, 2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1222 (ho : Odd 1222) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 1222 = p + 4 * q :=
  absurd ho (by decide)
private theorem exists_1223 (ho : Odd 1223) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 1223 = p + 4 * q :=
  ⟨1171, 13, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1224 (ho : Odd 1224) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 1224 = p + 4 * q :=
  absurd ho (by decide)
private theorem exists_1225 (ho : Odd 1225) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 1225 = p + 4 * q :=
  ⟨1217, 2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1226 (ho : Odd 1226) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 1226 = p + 4 * q :=
  absurd ho (by decide)
private theorem exists_1227 (ho : Odd 1227) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 1227 = p + 4 * q :=
  ⟨1151, 19, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1228 (ho : Odd 1228) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 1228 = p + 4 * q :=
  absurd ho (by decide)
private theorem exists_1229 (ho : Odd 1229) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 1229 = p + 4 * q :=
  ⟨1217, 3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1230 (ho : Odd 1230) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 1230 = p + 4 * q :=
  absurd ho (by decide)
private theorem exists_1231 (ho : Odd 1231) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 1231 = p + 4 * q :=
  ⟨1223, 2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1232 (ho : Odd 1232) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 1232 = p + 4 * q :=
  absurd ho (by decide)
private theorem exists_1233 (ho : Odd 1233) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 1233 = p + 4 * q :=
  ⟨1213, 5, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1234 (ho : Odd 1234) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 1234 = p + 4 * q :=
  absurd ho (by decide)
private theorem exists_1235 (ho : Odd 1235) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 1235 = p + 4 * q :=
  ⟨1223, 3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1236 (ho : Odd 1236) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 1236 = p + 4 * q :=
  absurd ho (by decide)
private theorem exists_1237 (ho : Odd 1237) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 1237 = p + 4 * q :=
  ⟨1229, 2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1238 (ho : Odd 1238) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 1238 = p + 4 * q :=
  absurd ho (by decide)
private theorem exists_1239 (ho : Odd 1239) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 1239 = p + 4 * q :=
  ⟨1231, 2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1240 (ho : Odd 1240) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 1240 = p + 4 * q :=
  absurd ho (by decide)
private theorem exists_1241 (ho : Odd 1241) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 1241 = p + 4 * q :=
  ⟨1229, 3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1242 (ho : Odd 1242) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 1242 = p + 4 * q :=
  absurd ho (by decide)
private theorem exists_1243 (ho : Odd 1243) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 1243 = p + 4 * q :=
  ⟨1231, 3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1244 (ho : Odd 1244) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 1244 = p + 4 * q :=
  absurd ho (by decide)
private theorem exists_1245 (ho : Odd 1245) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 1245 = p + 4 * q :=
  ⟨1237, 2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1246 (ho : Odd 1246) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 1246 = p + 4 * q :=
  absurd ho (by decide)
private theorem exists_1247 (ho : Odd 1247) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 1247 = p + 4 * q :=
  ⟨1171, 19, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1248 (ho : Odd 1248) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 1248 = p + 4 * q :=
  absurd ho (by decide)
private theorem exists_1249 (ho : Odd 1249) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 1249 = p + 4 * q :=
  ⟨1237, 3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1250 (ho : Odd 1250) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 1250 = p + 4 * q :=
  absurd ho (by decide)
private theorem exists_1251 (ho : Odd 1251) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 1251 = p + 4 * q :=
  ⟨1231, 5, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1252 (ho : Odd 1252) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 1252 = p + 4 * q :=
  absurd ho (by decide)
private theorem exists_1253 (ho : Odd 1253) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 1253 = p + 4 * q :=
  ⟨1201, 13, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1254 (ho : Odd 1254) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 1254 = p + 4 * q :=
  absurd ho (by decide)
private theorem exists_1255 (ho : Odd 1255) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 1255 = p + 4 * q :=
  ⟨1187, 17, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1256 (ho : Odd 1256) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 1256 = p + 4 * q :=
  absurd ho (by decide)
private theorem exists_1257 (ho : Odd 1257) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 1257 = p + 4 * q :=
  ⟨1249, 2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1258 (ho : Odd 1258) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 1258 = p + 4 * q :=
  absurd ho (by decide)
private theorem exists_1259 (ho : Odd 1259) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 1259 = p + 4 * q :=
  ⟨1231, 7, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1260 (ho : Odd 1260) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 1260 = p + 4 * q :=
  absurd ho (by decide)
private theorem exists_1261 (ho : Odd 1261) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 1261 = p + 4 * q :=
  ⟨1249, 3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1262 (ho : Odd 1262) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 1262 = p + 4 * q :=
  absurd ho (by decide)
private theorem exists_1263 (ho : Odd 1263) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 1263 = p + 4 * q :=
  ⟨1187, 19, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1264 (ho : Odd 1264) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 1264 = p + 4 * q :=
  absurd ho (by decide)
private theorem exists_1265 (ho : Odd 1265) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 1265 = p + 4 * q :=
  ⟨1237, 7, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1266 (ho : Odd 1266) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 1266 = p + 4 * q :=
  absurd ho (by decide)
private theorem exists_1267 (ho : Odd 1267) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 1267 = p + 4 * q :=
  ⟨1259, 2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1268 (ho : Odd 1268) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 1268 = p + 4 * q :=
  absurd ho (by decide)
private theorem exists_1269 (ho : Odd 1269) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 1269 = p + 4 * q :=
  ⟨1249, 5, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1270 (ho : Odd 1270) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 1270 = p + 4 * q :=
  absurd ho (by decide)
private theorem exists_1271 (ho : Odd 1271) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 1271 = p + 4 * q :=
  ⟨1259, 3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1272 (ho : Odd 1272) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 1272 = p + 4 * q :=
  absurd ho (by decide)
private theorem exists_1273 (ho : Odd 1273) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 1273 = p + 4 * q :=
  ⟨1229, 11, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1274 (ho : Odd 1274) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 1274 = p + 4 * q :=
  absurd ho (by decide)
private theorem exists_1275 (ho : Odd 1275) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 1275 = p + 4 * q :=
  ⟨1231, 11, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1276 (ho : Odd 1276) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 1276 = p + 4 * q :=
  absurd ho (by decide)
private theorem exists_1277 (ho : Odd 1277) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 1277 = p + 4 * q :=
  ⟨1249, 7, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1278 (ho : Odd 1278) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 1278 = p + 4 * q :=
  absurd ho (by decide)
private theorem exists_1279 (ho : Odd 1279) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 1279 = p + 4 * q :=
  ⟨1259, 5, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1280 (ho : Odd 1280) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 1280 = p + 4 * q :=
  absurd ho (by decide)
private theorem exists_1281 (ho : Odd 1281) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 1281 = p + 4 * q :=
  ⟨1237, 11, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1282 (ho : Odd 1282) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 1282 = p + 4 * q :=
  absurd ho (by decide)
private theorem exists_1283 (ho : Odd 1283) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 1283 = p + 4 * q :=
  ⟨1231, 13, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1284 (ho : Odd 1284) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 1284 = p + 4 * q :=
  absurd ho (by decide)
private theorem exists_1285 (ho : Odd 1285) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 1285 = p + 4 * q :=
  ⟨1277, 2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1286 (ho : Odd 1286) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 1286 = p + 4 * q :=
  absurd ho (by decide)
private theorem exists_1287 (ho : Odd 1287) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 1287 = p + 4 * q :=
  ⟨1279, 2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1288 (ho : Odd 1288) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 1288 = p + 4 * q :=
  absurd ho (by decide)
private theorem exists_1289 (ho : Odd 1289) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 1289 = p + 4 * q :=
  ⟨1277, 3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1290 (ho : Odd 1290) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 1290 = p + 4 * q :=
  absurd ho (by decide)
private theorem exists_1291 (ho : Odd 1291) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 1291 = p + 4 * q :=
  ⟨1283, 2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1292 (ho : Odd 1292) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 1292 = p + 4 * q :=
  absurd ho (by decide)
private theorem exists_1293 (ho : Odd 1293) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 1293 = p + 4 * q :=
  ⟨1249, 11, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1294 (ho : Odd 1294) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 1294 = p + 4 * q :=
  absurd ho (by decide)
private theorem exists_1295 (ho : Odd 1295) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 1295 = p + 4 * q :=
  ⟨1283, 3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1296 (ho : Odd 1296) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 1296 = p + 4 * q :=
  absurd ho (by decide)
private theorem exists_1297 (ho : Odd 1297) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 1297 = p + 4 * q :=
  ⟨1289, 2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1298 (ho : Odd 1298) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 1298 = p + 4 * q :=
  absurd ho (by decide)
private theorem exists_1299 (ho : Odd 1299) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 1299 = p + 4 * q :=
  ⟨1291, 2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1300 (ho : Odd 1300) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 1300 = p + 4 * q :=
  absurd ho (by decide)

private theorem block_1151_1175 (m : ℕ) (hlo : 1151 ≤ m) (hhi : m ≤ 1175) (h0 : Odd m) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ m = p + 4 * q := by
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
private theorem block_1176_1200 (m : ℕ) (hlo : 1176 ≤ m) (hhi : m ≤ 1200) (h0 : Odd m) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ m = p + 4 * q := by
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
private theorem block_1201_1225 (m : ℕ) (hlo : 1201 ≤ m) (hhi : m ≤ 1225) (h0 : Odd m) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ m = p + 4 * q := by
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
private theorem block_1226_1250 (m : ℕ) (hlo : 1226 ≤ m) (hhi : m ≤ 1250) (h0 : Odd m) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ m = p + 4 * q := by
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
private theorem block_1251_1275 (m : ℕ) (hlo : 1251 ≤ m) (hhi : m ≤ 1275) (h0 : Odd m) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ m = p + 4 * q := by
  interval_cases m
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
  · exact exists_1267 h0
  · exact exists_1268 h0
  · exact exists_1269 h0
  · exact exists_1270 h0
  · exact exists_1271 h0
  · exact exists_1272 h0
  · exact exists_1273 h0
  · exact exists_1274 h0
  · exact exists_1275 h0
private theorem block_1276_1300 (m : ℕ) (hlo : 1276 ≤ m) (hhi : m ≤ 1300) (h0 : Odd m) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ m = p + 4 * q := by
  interval_cases m
  · exact exists_1276 h0
  · exact exists_1277 h0
  · exact exists_1278 h0
  · exact exists_1279 h0
  · exact exists_1280 h0
  · exact exists_1281 h0
  · exact exists_1282 h0
  · exact exists_1283 h0
  · exact exists_1284 h0
  · exact exists_1285 h0
  · exact exists_1286 h0
  · exact exists_1287 h0
  · exact exists_1288 h0
  · exact exists_1289 h0
  · exact exists_1290 h0
  · exact exists_1291 h0
  · exact exists_1292 h0
  · exact exists_1293 h0
  · exact exists_1294 h0
  · exact exists_1295 h0
  · exact exists_1296 h0
  · exact exists_1297 h0
  · exact exists_1298 h0
  · exact exists_1299 h0
  · exact exists_1300 h0

private theorem of_range (m : ℕ) (hlo : 1151 ≤ m) (hN : m ≤ 1300) (h0 : Odd m) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ m = p + 4 * q := by
  rcases Nat.lt_or_ge m 1176 with h1176 | h1176
  · exact block_1151_1175 m hlo (Nat.lt_succ_iff.mp h1176) h0
  rcases Nat.lt_or_ge m 1201 with h1201 | h1201
  · exact block_1176_1200 m h1176 (Nat.lt_succ_iff.mp h1201) h0
  rcases Nat.lt_or_ge m 1226 with h1226 | h1226
  · exact block_1201_1225 m h1201 (Nat.lt_succ_iff.mp h1226) h0
  rcases Nat.lt_or_ge m 1251 with h1251 | h1251
  · exact block_1226_1250 m h1226 (Nat.lt_succ_iff.mp h1251) h0
  rcases Nat.lt_or_ge m 1276 with h1276 | h1276
  · exact block_1251_1275 m h1251 (Nat.lt_succ_iff.mp h1276) h0
  exact block_1276_1300 m h1276 hN h0

def H1 : Prop := ∀ m : ℕ, 1150 < m → m ≤ 1300 → Odd m → ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ m = p + 4 * q

def H2 : Prop := ∀ m : ℕ, 1300 < m → Odd m → ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ m = p + 4 * q

theorem H1_holds : H1 := by
  intro m hlo hhi h0
  have hl : 1151 ≤ m := by omega
  exact of_range m hl hhi h0

theorem main : H1 → H2 → OMA.R_oeis_a219252_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 m hlo a0
  by_cases hle : m ≤ 1300
  · exact h1 m hlo hle a0
  · exact h2 m (by omega) a0

end OMA.R_oeis_a219252_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

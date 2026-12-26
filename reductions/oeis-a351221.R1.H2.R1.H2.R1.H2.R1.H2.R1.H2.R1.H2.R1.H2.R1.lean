import OMAReductions.R_oeis_a351221_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
import Mathlib

/-! Threshold split for H2 of oeis-a351221.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1 at n = 1350 (cases in [1201, 1350]). -/

namespace OMA.R_oeis_a351221_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

private theorem exists_1201 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 1201 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨1, 2, 8, 25, by norm_num, by norm_num⟩
private theorem exists_1202 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 1202 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨2, 6, 7, 173, by norm_num, by norm_num⟩
private theorem exists_1203 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 1203 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨11, 22, 1075, 27848, by norm_num, by norm_num⟩
private theorem exists_1204 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 1204 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨2, 3, 27, 238, by norm_num, by norm_num⟩
private theorem exists_1205 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 1205 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨3, 7, 91, 85, by norm_num, by norm_num⟩
private theorem exists_1206 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 1206 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨8, 19, 59, 16398, by norm_num, by norm_num⟩
private theorem exists_1207 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 1207 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨2, 3, 7, 276, by norm_num, by norm_num⟩
private theorem exists_1208 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 1208 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨1, 2, 10, 12, by norm_num, by norm_num⟩
private theorem exists_1209 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 1209 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨11, 33, 791, 18853, by norm_num, by norm_num⟩
private theorem exists_1210 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 1210 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨3, 5, 46, 877, by norm_num, by norm_num⟩
private theorem exists_1211 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 1211 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨11, 27, 481, 40579, by norm_num, by norm_num⟩
private theorem exists_1212 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 1212 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨2, 4, 31, 209, by norm_num, by norm_num⟩
private theorem exists_1213 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 1213 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨1, 0, 9, 22, by norm_num, by norm_num⟩
private theorem exists_1214 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 1214 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨1, 0, 5, 33, by norm_num, by norm_num⟩
private theorem exists_1215 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 1215 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨1, 1, 5, 33, by norm_num, by norm_num⟩
private theorem exists_1216 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 1216 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨1, 3, 7, 12, by norm_num, by norm_num⟩
private theorem exists_1217 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 1217 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨1, 2, 4, 33, by norm_num, by norm_num⟩
private theorem exists_1218 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 1218 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨7, 7, 514, 2717, by norm_num, by norm_num⟩
private theorem exists_1219 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 1219 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨6, 19, 59, 3102, by norm_num, by norm_num⟩
private theorem exists_1220 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 1220 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨1, 0, 4, 34, by norm_num, by norm_num⟩
private theorem exists_1221 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 1221 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨1, 1, 4, 34, by norm_num, by norm_num⟩
private theorem exists_1222 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 1222 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨4, 6, 111, 1895, by norm_num, by norm_num⟩
private theorem exists_1223 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 1223 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨6, 6, 287, 5777, by norm_num, by norm_num⟩
private theorem exists_1224 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 1224 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨8, 10, 575, 11391, by norm_num, by norm_num⟩
private theorem exists_1225 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 1225 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨1, 0, 0, 35, by norm_num, by norm_num⟩
private theorem exists_1226 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 1226 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨1, 0, 1, 35, by norm_num, by norm_num⟩
private theorem exists_1227 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 1227 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨1, 1, 1, 35, by norm_num, by norm_num⟩
private theorem exists_1228 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 1228 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨1, 2, 2, 34, by norm_num, by norm_num⟩
private theorem exists_1229 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 1229 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨2, 6, 31, 47, by norm_num, by norm_num⟩
private theorem exists_1230 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 1230 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨17, 15, 2261, 134608, by norm_num, by norm_num⟩
private theorem exists_1231 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 1231 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨10, 1, 995, 15682, by norm_num, by norm_num⟩
private theorem exists_1232 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 1232 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨2, 6, 31, 49, by norm_num, by norm_num⟩
private theorem exists_1233 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 1233 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨1, 0, 2, 35, by norm_num, by norm_num⟩
private theorem exists_1234 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 1234 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨1, 1, 2, 35, by norm_num, by norm_num⟩
private theorem exists_1235 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 1235 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨2, 4, 39, 125, by norm_num, by norm_num⟩
private theorem exists_1236 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 1236 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨6, 16, 335, 1815, by norm_num, by norm_num⟩
private theorem exists_1237 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 1237 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨14, 1, 1763, 61922, by norm_num, by norm_num⟩
private theorem exists_1238 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 1238 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨3, 1, 1, 950, by norm_num, by norm_num⟩
private theorem exists_1239 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 1239 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨4, 5, 55, 2212, by norm_num, by norm_num⟩
private theorem exists_1240 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 1240 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨1, 0, 6, 32, by norm_num, by norm_num⟩
private theorem exists_1241 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 1241 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨1, 0, 8, 27, by norm_num, by norm_num⟩
private theorem exists_1242 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 1242 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨1, 1, 8, 27, by norm_num, by norm_num⟩
private theorem exists_1243 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 1243 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨1, 0, 7, 30, by norm_num, by norm_num⟩
private theorem exists_1244 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 1244 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨1, 1, 7, 30, by norm_num, by norm_num⟩
private theorem exists_1245 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 1245 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨1, 3, 8, 2, by norm_num, by norm_num⟩
private theorem exists_1246 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 1246 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨3, 0, 5, 953, by norm_num, by norm_num⟩
private theorem exists_1247 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 1247 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨1, 2, 3, 34, by norm_num, by norm_num⟩
private theorem exists_1248 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 1248 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨1, 2, 7, 29, by norm_num, by norm_num⟩
private theorem exists_1249 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 1249 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨3, 2, 92, 363, by norm_num, by norm_num⟩
private theorem exists_1250 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 1250 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨1, 3, 8, 3, by norm_num, by norm_num⟩
private theorem exists_1251 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 1251 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨2, 4, 7, 275, by norm_num, by norm_num⟩
private theorem exists_1252 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 1252 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨1, 0, 3, 35, by norm_num, by norm_num⟩
private theorem exists_1253 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 1253 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨1, 1, 3, 35, by norm_num, by norm_num⟩
private theorem exists_1254 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 1254 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨1, 3, 5, 20, by norm_num, by norm_num⟩
private theorem exists_1255 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 1255 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨15, 36, 2267, 21626, by norm_num, by norm_num⟩
private theorem exists_1256 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 1256 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨1, 0, 10, 16, by norm_num, by norm_num⟩
private theorem exists_1257 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 1257 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨1, 1, 10, 16, by norm_num, by norm_num⟩
private theorem exists_1258 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 1258 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨1, 0, 9, 23, by norm_num, by norm_num⟩
private theorem exists_1259 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 1259 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨1, 1, 9, 23, by norm_num, by norm_num⟩
private theorem exists_1260 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 1260 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨1, 2, 10, 14, by norm_num, by norm_num⟩
private theorem exists_1261 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 1261 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨3, 2, 61, 832, by norm_num, by norm_num⟩
private theorem exists_1262 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 1262 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨3, 2, 85, 553, by norm_num, by norm_num⟩
private theorem exists_1263 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 1263 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨3, 8, 23, 804, by norm_num, by norm_num⟩
private theorem exists_1264 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 1264 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨3, 8, 71, 549, by norm_num, by norm_num⟩
private theorem exists_1265 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 1265 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨3, 0, 74, 719, by norm_num, by norm_num⟩
private theorem exists_1266 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 1266 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨1, 3, 2, 23, by norm_num, by norm_num⟩
private theorem exists_1267 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 1267 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨14, 46, 383, 3073, by norm_num, by norm_num⟩
private theorem exists_1268 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 1268 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨1, 3, 7, 14, by norm_num, by norm_num⟩
private theorem exists_1269 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 1269 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨1, 3, 6, 18, by norm_num, by norm_num⟩
private theorem exists_1270 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 1270 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨2, 2, 15, 279, by norm_num, by norm_num⟩
private theorem exists_1271 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 1271 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨2, 5, 39, 80, by norm_num, by norm_num⟩
private theorem exists_1272 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 1272 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨13, 28, 1639, 35425, by norm_num, by norm_num⟩
private theorem exists_1273 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 1273 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨2, 5, 11, 254, by norm_num, by norm_num⟩
private theorem exists_1274 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 1274 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨6, 14, 143, 6999, by norm_num, by norm_num⟩
private theorem exists_1275 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 1275 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨6, 16, 119, 6405, by norm_num, by norm_num⟩
private theorem exists_1276 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 1276 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨7, 22, 131, 5873, by norm_num, by norm_num⟩
private theorem exists_1277 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 1277 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨1, 2, 9, 22, by norm_num, by norm_num⟩
private theorem exists_1278 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 1278 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨1, 2, 5, 33, by norm_num, by norm_num⟩
private theorem exists_1279 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 1279 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨3, 4, 91, 418, by norm_num, by norm_num⟩
private theorem exists_1280 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 1280 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨4, 8, 15, 2231, by norm_num, by norm_num⟩
private theorem exists_1281 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 1281 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨1, 0, 5, 34, by norm_num, by norm_num⟩
private theorem exists_1282 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 1282 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨1, 1, 5, 34, by norm_num, by norm_num⟩
private theorem exists_1283 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 1283 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨3, 1, 25, 959, by norm_num, by norm_num⟩
private theorem exists_1284 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 1284 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨1, 2, 4, 34, by norm_num, by norm_num⟩
private theorem exists_1285 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 1285 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨1, 3, 3, 23, by norm_num, by norm_num⟩
private theorem exists_1286 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 1286 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨6, 12, 287, 5777, by norm_num, by norm_num⟩
private theorem exists_1287 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 1287 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨10, 12, 1031, 13715, by norm_num, by norm_num⟩
private theorem exists_1288 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 1288 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨5, 15, 199, 924, by norm_num, by norm_num⟩
private theorem exists_1289 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 1289 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨1, 0, 4, 35, by norm_num, by norm_num⟩
private theorem exists_1290 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 1290 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨1, 1, 4, 35, by norm_num, by norm_num⟩
private theorem exists_1291 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 1291 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨9, 28, 487, 9418, by norm_num, by norm_num⟩
private theorem exists_1292 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 1292 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨2, 5, 39, 88, by norm_num, by norm_num⟩
private theorem exists_1293 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 1293 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨3, 3, 98, 26, by norm_num, by norm_num⟩
private theorem exists_1294 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 1294 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨12, 32, 151, 52789, by norm_num, by norm_num⟩
private theorem exists_1295 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 1295 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨1, 3, 5, 21, by norm_num, by norm_num⟩
private theorem exists_1296 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 1296 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨1, 0, 0, 36, by norm_num, by norm_num⟩
private theorem exists_1297 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 1297 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨1, 0, 1, 36, by norm_num, by norm_num⟩
private theorem exists_1298 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 1298 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨1, 1, 1, 36, by norm_num, by norm_num⟩
private theorem exists_1299 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 1299 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨6, 4, 79, 7753, by norm_num, by norm_num⟩
private theorem exists_1300 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 1300 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨6, 0, 191, 7327, by norm_num, by norm_num⟩
private theorem exists_1301 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 1301 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨3, 7, 94, 14, by norm_num, by norm_num⟩
private theorem exists_1302 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 1302 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨12, 1, 1571, 3234, by norm_num, by norm_num⟩
private theorem exists_1303 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 1303 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨3, 5, 61, 841, by norm_num, by norm_num⟩
private theorem exists_1304 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 1304 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨1, 0, 2, 36, by norm_num, by norm_num⟩
private theorem exists_1305 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 1305 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨1, 0, 6, 33, by norm_num, by norm_num⟩
private theorem exists_1306 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 1306 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨1, 1, 6, 33, by norm_num, by norm_num⟩
private theorem exists_1307 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 1307 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨1, 2, 7, 30, by norm_num, by norm_num⟩
private theorem exists_1308 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 1308 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨3, 8, 67, 625, by norm_num, by norm_num⟩
private theorem exists_1309 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 1309 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨4, 13, 59, 574, by norm_num, by norm_num⟩
private theorem exists_1310 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 1310 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨3, 6, 5, 953, by norm_num, by norm_num⟩
private theorem exists_1311 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 1311 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨6, 13, 251, 6366, by norm_num, by norm_num⟩
private theorem exists_1312 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 1312 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨2, 0, 39, 157, by norm_num, by norm_num⟩
private theorem exists_1313 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 1313 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨1, 3, 2, 24, by norm_num, by norm_num⟩
private theorem exists_1314 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 1314 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨3, 5, 98, 33, by norm_num, by norm_num⟩
private theorem exists_1315 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 1315 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨2, 5, 39, 96, by norm_num, by norm_num⟩
private theorem exists_1316 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 1316 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨1, 2, 3, 35, by norm_num, by norm_num⟩
private theorem exists_1317 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 1317 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨9, 23, 364, 22442, by norm_num, by norm_num⟩
private theorem exists_1318 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 1318 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨3, 4, 13, 977, by norm_num, by norm_num⟩
private theorem exists_1319 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 1319 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨9, 14, 107, 26310, by norm_num, by norm_num⟩
private theorem exists_1320 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 1320 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨1, 2, 10, 16, by norm_num, by norm_num⟩
private theorem exists_1321 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 1321 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨11, 4, 1316, 7817, by norm_num, by norm_num⟩
private theorem exists_1322 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 1322 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨1, 2, 9, 23, by norm_num, by norm_num⟩
private theorem exists_1323 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 1323 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨1, 0, 3, 36, by norm_num, by norm_num⟩
private theorem exists_1324 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 1324 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨1, 0, 10, 18, by norm_num, by norm_num⟩
private theorem exists_1325 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 1325 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨1, 1, 10, 18, by norm_num, by norm_num⟩
private theorem exists_1326 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 1326 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨6, 14, 71, 7347, by norm_num, by norm_num⟩
private theorem exists_1327 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 1327 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨2, 3, 27, 254, by norm_num, by norm_num⟩
private theorem exists_1328 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 1328 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨1, 3, 7, 16, by norm_num, by norm_num⟩
private theorem exists_1329 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 1329 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨3, 6, 74, 719, by norm_num, by norm_num⟩
private theorem exists_1330 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 1330 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨6, 15, 131, 6958, by norm_num, by norm_num⟩
private theorem exists_1331 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 1331 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨1, 0, 11, 0, by norm_num, by norm_num⟩
private theorem exists_1332 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 1332 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨1, 0, 11, 1, by norm_num, by norm_num⟩
private theorem exists_1333 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 1333 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨1, 1, 11, 1, by norm_num, by norm_num⟩
private theorem exists_1334 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 1334 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨3, 2, 13, 985, by norm_num, by norm_num⟩
private theorem exists_1335 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 1335 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨1, 0, 11, 2, by norm_num, by norm_num⟩
private theorem exists_1336 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 1336 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨1, 1, 11, 2, by norm_num, by norm_num⟩
private theorem exists_1337 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 1337 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨7, 7, 90, 12508, by norm_num, by norm_num⟩
private theorem exists_1338 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 1338 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨1, 3, 5, 22, by norm_num, by norm_num⟩
private theorem exists_1339 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 1339 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨3, 9, 41, 613, by norm_num, by norm_num⟩
private theorem exists_1340 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 1340 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨1, 0, 11, 3, by norm_num, by norm_num⟩
private theorem exists_1341 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 1341 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨1, 1, 11, 3, by norm_num, by norm_num⟩
private theorem exists_1342 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 1342 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨2, 0, 39, 163, by norm_num, by norm_num⟩
private theorem exists_1343 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 1343 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨2, 2, 39, 163, by norm_num, by norm_num⟩
private theorem exists_1344 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 1344 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨15, 26, 2399, 34545, by norm_num, by norm_num⟩
private theorem exists_1345 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 1345 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨1, 2, 5, 34, by norm_num, by norm_num⟩
private theorem exists_1346 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 1346 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨3, 7, 86, 477, by norm_num, by norm_num⟩
private theorem exists_1347 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 1347 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨1, 0, 11, 4, by norm_num, by norm_num⟩
private theorem exists_1348 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 1348 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨1, 1, 11, 4, by norm_num, by norm_num⟩
private theorem exists_1349 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 1349 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨2, 3, 7, 292, by norm_num, by norm_num⟩
private theorem exists_1350 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 1350 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨1, 0, 5, 35, by norm_num, by norm_num⟩

private theorem block_1201_1225 (n : ℕ) (hlo : 1201 ≤ n) (hhi : n ≤ 1225) :
    ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * n = x ^ 6 + y ^ 3 + z ^ 2 := by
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
    ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * n = x ^ 6 + y ^ 3 + z ^ 2 := by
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
private theorem block_1251_1275 (n : ℕ) (hlo : 1251 ≤ n) (hhi : n ≤ 1275) :
    ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * n = x ^ 6 + y ^ 3 + z ^ 2 := by
  interval_cases n
  · exact exists_1251
  · exact exists_1252
  · exact exists_1253
  · exact exists_1254
  · exact exists_1255
  · exact exists_1256
  · exact exists_1257
  · exact exists_1258
  · exact exists_1259
  · exact exists_1260
  · exact exists_1261
  · exact exists_1262
  · exact exists_1263
  · exact exists_1264
  · exact exists_1265
  · exact exists_1266
  · exact exists_1267
  · exact exists_1268
  · exact exists_1269
  · exact exists_1270
  · exact exists_1271
  · exact exists_1272
  · exact exists_1273
  · exact exists_1274
  · exact exists_1275
private theorem block_1276_1300 (n : ℕ) (hlo : 1276 ≤ n) (hhi : n ≤ 1300) :
    ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * n = x ^ 6 + y ^ 3 + z ^ 2 := by
  interval_cases n
  · exact exists_1276
  · exact exists_1277
  · exact exists_1278
  · exact exists_1279
  · exact exists_1280
  · exact exists_1281
  · exact exists_1282
  · exact exists_1283
  · exact exists_1284
  · exact exists_1285
  · exact exists_1286
  · exact exists_1287
  · exact exists_1288
  · exact exists_1289
  · exact exists_1290
  · exact exists_1291
  · exact exists_1292
  · exact exists_1293
  · exact exists_1294
  · exact exists_1295
  · exact exists_1296
  · exact exists_1297
  · exact exists_1298
  · exact exists_1299
  · exact exists_1300
private theorem block_1301_1325 (n : ℕ) (hlo : 1301 ≤ n) (hhi : n ≤ 1325) :
    ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * n = x ^ 6 + y ^ 3 + z ^ 2 := by
  interval_cases n
  · exact exists_1301
  · exact exists_1302
  · exact exists_1303
  · exact exists_1304
  · exact exists_1305
  · exact exists_1306
  · exact exists_1307
  · exact exists_1308
  · exact exists_1309
  · exact exists_1310
  · exact exists_1311
  · exact exists_1312
  · exact exists_1313
  · exact exists_1314
  · exact exists_1315
  · exact exists_1316
  · exact exists_1317
  · exact exists_1318
  · exact exists_1319
  · exact exists_1320
  · exact exists_1321
  · exact exists_1322
  · exact exists_1323
  · exact exists_1324
  · exact exists_1325
private theorem block_1326_1350 (n : ℕ) (hlo : 1326 ≤ n) (hhi : n ≤ 1350) :
    ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * n = x ^ 6 + y ^ 3 + z ^ 2 := by
  interval_cases n
  · exact exists_1326
  · exact exists_1327
  · exact exists_1328
  · exact exists_1329
  · exact exists_1330
  · exact exists_1331
  · exact exists_1332
  · exact exists_1333
  · exact exists_1334
  · exact exists_1335
  · exact exists_1336
  · exact exists_1337
  · exact exists_1338
  · exact exists_1339
  · exact exists_1340
  · exact exists_1341
  · exact exists_1342
  · exact exists_1343
  · exact exists_1344
  · exact exists_1345
  · exact exists_1346
  · exact exists_1347
  · exact exists_1348
  · exact exists_1349
  · exact exists_1350

private theorem of_range (n : ℕ) (hlo : 1201 ≤ n) (hN : n ≤ 1350) :
    ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * n = x ^ 6 + y ^ 3 + z ^ 2 := by
  rcases Nat.lt_or_ge n 1226 with h1226 | h1226
  · exact block_1201_1225 n hlo (Nat.lt_succ_iff.mp h1226)
  rcases Nat.lt_or_ge n 1251 with h1251 | h1251
  · exact block_1226_1250 n h1226 (Nat.lt_succ_iff.mp h1251)
  rcases Nat.lt_or_ge n 1276 with h1276 | h1276
  · exact block_1251_1275 n h1251 (Nat.lt_succ_iff.mp h1276)
  rcases Nat.lt_or_ge n 1301 with h1301 | h1301
  · exact block_1276_1300 n h1276 (Nat.lt_succ_iff.mp h1301)
  rcases Nat.lt_or_ge n 1326 with h1326 | h1326
  · exact block_1301_1325 n h1301 (Nat.lt_succ_iff.mp h1326)
  exact block_1326_1350 n h1326 hN

def H1 : Prop := ∀ n : ℕ, 1200 < n → n ≤ 1350 → ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * n = x ^ 6 + y ^ 3 + z ^ 2

def H2 : Prop := ∀ n : ℕ, 1350 < n → ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * n = x ^ 6 + y ^ 3 + z ^ 2

theorem H1_holds : H1 := by
  intro n hlo hhi
  have hl : 1201 ≤ n := by omega
  exact of_range n hl hhi

theorem main : H1 → H2 → OMA.R_oeis_a351221_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 n hlo
  by_cases hle : n ≤ 1350
  · exact h1 n hlo hle
  · exact h2 n (by omega)

end OMA.R_oeis_a351221_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

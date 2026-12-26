import OMAReductions.R_oeis_a275656_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
import Mathlib

/-! Threshold split for H2 of oeis-a275656.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1 at n = 1400 (cases in [1251, 1400]). -/

namespace OMA.R_oeis_a275656_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

private theorem exists_1251 (h0 : 0 < 1251) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 1251 :=
  ⟨0, 0, 5, 35, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1252 (h0 : 0 < 1252) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 1252 :=
  ⟨0, 1, 5, 35, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1253 (h0 : 0 < 1253) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 1253 :=
  ⟨0, 0, 24, 26, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1254 (h0 : 0 < 1254) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 1254 :=
  ⟨0, 1, 24, 26, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1255 (h0 : 0 < 1255) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 1255 :=
  ⟨0, 2, 5, 35, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1256 (h0 : 0 < 1256) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 1256 :=
  ⟨1, 0, 12, 26, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1257 (h0 : 0 < 1257) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 1257 :=
  ⟨0, 0, 10, 34, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1258 (h0 : 0 < 1258) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 1258 :=
  ⟨0, 1, 10, 34, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1259 (h0 : 0 < 1259) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 1259 :=
  ⟨0, 0, 13, 33, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1260 (h0 : 0 < 1260) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 1260 :=
  ⟨0, 1, 13, 33, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1261 (h0 : 0 < 1261) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 1261 :=
  ⟨0, 2, 10, 34, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1262 (h0 : 0 < 1262) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 1262 :=
  ⟨0, 0, 6, 35, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1263 (h0 : 0 < 1263) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 1263 :=
  ⟨0, 1, 6, 35, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1264 (h0 : 0 < 1264) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 1264 :=
  ⟨1, 1, 5, 34, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1265 (h0 : 0 < 1265) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 1265 :=
  ⟨1, 0, 3, 35, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1266 (h0 : 0 < 1266) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 1266 :=
  ⟨0, 2, 6, 35, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1267 (h0 : 0 < 1267) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 1267 :=
  ⟨0, 4, 5, 35, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1268 (h0 : 0 < 1268) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 1268 :=
  ⟨0, 3, 13, 33, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1269 (h0 : 0 < 1269) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 1269 :=
  ⟨0, 0, 22, 28, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1270 (h0 : 0 < 1270) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 1270 :=
  ⟨0, 1, 22, 28, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1271 (h0 : 0 < 1271) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 1271 :=
  ⟨0, 3, 6, 35, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1272 (h0 : 0 < 1272) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 1272 :=
  ⟨1, 0, 11, 28, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1273 (h0 : 0 < 1273) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 1273 :=
  ⟨0, 2, 22, 28, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1274 (h0 : 0 < 1274) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 1274 :=
  ⟨0, 6, 9, 34, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1275 (h0 : 0 < 1275) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 1275 :=
  ⟨0, 0, 7, 35, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1276 (h0 : 0 < 1276) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 1276 :=
  ⟨0, 1, 7, 35, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1277 (h0 : 0 < 1277) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 1277 :=
  ⟨1, 6, 10, 27, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1278 (h0 : 0 < 1278) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 1278 :=
  ⟨0, 0, 11, 34, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1279 (h0 : 0 < 1279) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 1279 :=
  ⟨0, 1, 11, 34, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1280 (h0 : 0 < 1280) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 1280 :=
  ⟨3, 1, 3, 24, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1281 (h0 : 0 < 1281) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 1281 :=
  ⟨0, 0, 16, 32, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1282 (h0 : 0 < 1282) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 1282 :=
  ⟨0, 1, 16, 32, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1283 (h0 : 0 < 1283) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 1283 :=
  ⟨0, 0, 21, 29, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1284 (h0 : 0 < 1284) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 1284 :=
  ⟨0, 1, 21, 29, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1285 (h0 : 0 < 1285) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 1285 :=
  ⟨0, 2, 16, 32, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1286 (h0 : 0 < 1286) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 1286 :=
  ⟨0, 0, 14, 33, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1287 (h0 : 0 < 1287) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 1287 :=
  ⟨0, 1, 14, 33, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1288 (h0 : 0 < 1288) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 1288 :=
  ⟨1, 1, 8, 32, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1289 (h0 : 0 < 1289) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 1289 :=
  ⟨0, 6, 24, 26, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1290 (h0 : 0 < 1290) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 1290 :=
  ⟨0, 0, 8, 35, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1291 (h0 : 0 < 1291) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 1291 :=
  ⟨0, 1, 8, 35, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1292 (h0 : 0 < 1292) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 1292 :=
  ⟨0, 3, 21, 29, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1293 (h0 : 0 < 1293) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 1293 :=
  ⟨0, 6, 10, 34, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1294 (h0 : 0 < 1294) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 1294 :=
  ⟨0, 2, 8, 35, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1295 (h0 : 0 < 1295) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 1295 :=
  ⟨0, 3, 14, 33, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1296 (h0 : 0 < 1296) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 1296 :=
  ⟨1, 3, 5, 34, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1297 (h0 : 0 < 1297) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 1297 :=
  ⟨0, 0, 0, 36, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1298 (h0 : 0 < 1298) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 1298 :=
  ⟨0, 0, 1, 36, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1299 (h0 : 0 < 1299) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 1299 :=
  ⟨0, 1, 1, 36, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1300 (h0 : 0 < 1300) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 1300 :=
  ⟨0, 5, 7, 35, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1301 (h0 : 0 < 1301) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 1301 :=
  ⟨0, 0, 2, 36, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1302 (h0 : 0 < 1302) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 1302 :=
  ⟨0, 0, 25, 26, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1303 (h0 : 0 < 1303) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 1303 :=
  ⟨0, 1, 25, 26, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1304 (h0 : 0 < 1304) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 1304 :=
  ⟨1, 0, 1, 36, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1305 (h0 : 0 < 1305) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 1305 :=
  ⟨0, 2, 2, 36, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1306 (h0 : 0 < 1306) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 1306 :=
  ⟨0, 0, 3, 36, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1307 (h0 : 0 < 1307) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 1307 :=
  ⟨0, 0, 9, 35, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1308 (h0 : 0 < 1308) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 1308 :=
  ⟨0, 1, 9, 35, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1309 (h0 : 0 < 1309) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 1309 :=
  ⟨1, 0, 12, 27, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1310 (h0 : 0 < 1310) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 1310 :=
  ⟨0, 2, 3, 36, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1311 (h0 : 0 < 1311) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 1311 :=
  ⟨0, 2, 9, 35, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1312 (h0 : 0 < 1312) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 1312 :=
  ⟨2, 0, 0, 36, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1313 (h0 : 0 < 1313) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 1313 :=
  ⟨0, 0, 4, 36, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1314 (h0 : 0 < 1314) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 1314 :=
  ⟨0, 0, 17, 32, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1315 (h0 : 0 < 1315) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 1315 :=
  ⟨0, 0, 15, 33, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1316 (h0 : 0 < 1316) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 1316 :=
  ⟨0, 1, 15, 33, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1317 (h0 : 0 < 1317) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 1317 :=
  ⟨0, 2, 4, 36, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1318 (h0 : 0 < 1318) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 1318 :=
  ⟨0, 2, 17, 32, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1319 (h0 : 0 < 1319) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 1319 :=
  ⟨0, 2, 15, 33, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1320 (h0 : 0 < 1320) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 1320 :=
  ⟨1, 1, 2, 36, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1321 (h0 : 0 < 1321) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 1321 :=
  ⟨0, 8, 10, 34, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1322 (h0 : 0 < 1322) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 1322 :=
  ⟨0, 0, 5, 36, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1323 (h0 : 0 < 1323) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 1323 :=
  ⟨0, 0, 19, 31, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1324 (h0 : 0 < 1324) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 1324 :=
  ⟨0, 1, 19, 31, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1325 (h0 : 0 < 1325) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 1325 :=
  ⟨0, 10, 18, 30, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1326 (h0 : 0 < 1326) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 1326 :=
  ⟨0, 0, 10, 35, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1327 (h0 : 0 < 1327) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 1327 :=
  ⟨0, 1, 10, 35, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1328 (h0 : 0 < 1328) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 1328 :=
  ⟨1, 5, 9, 30, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1329 (h0 : 0 < 1329) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 1329 :=
  ⟨0, 4, 4, 36, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1330 (h0 : 0 < 1330) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 1330 :=
  ⟨0, 2, 10, 35, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1331 (h0 : 0 < 1331) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 1331 :=
  ⟨0, 3, 5, 36, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1332 (h0 : 0 < 1332) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 1332 :=
  ⟨0, 3, 19, 31, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1333 (h0 : 0 < 1333) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 1333 :=
  ⟨0, 0, 6, 36, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1334 (h0 : 0 < 1334) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 1334 :=
  ⟨0, 1, 6, 36, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1335 (h0 : 0 < 1335) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 1335 :=
  ⟨0, 3, 10, 35, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1336 (h0 : 0 < 1336) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 1336 :=
  ⟨1, 0, 3, 36, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1337 (h0 : 0 < 1337) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 1337 :=
  ⟨0, 2, 6, 36, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1338 (h0 : 0 < 1338) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 1338 :=
  ⟨0, 4, 5, 36, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1339 (h0 : 0 < 1339) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 1339 :=
  ⟨0, 4, 19, 31, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1340 (h0 : 0 < 1340) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 1340 :=
  ⟨0, 5, 15, 33, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1341 (h0 : 0 < 1341) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 1341 :=
  ⟨1, 3, 13, 25, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1342 (h0 : 0 < 1342) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 1342 :=
  ⟨0, 0, 21, 30, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1343 (h0 : 0 < 1343) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 1343 :=
  ⟨0, 1, 21, 30, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1344 (h0 : 0 < 1344) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 1344 :=
  ⟨2, 1, 1, 36, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1345 (h0 : 0 < 1345) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 1345 :=
  ⟨0, 8, 16, 32, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1346 (h0 : 0 < 1346) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 1346 :=
  ⟨0, 0, 7, 36, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1347 (h0 : 0 < 1347) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 1347 :=
  ⟨0, 0, 11, 35, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1348 (h0 : 0 < 1348) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 1348 :=
  ⟨0, 1, 11, 35, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1349 (h0 : 0 < 1349) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 1349 :=
  ⟨0, 0, 18, 32, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1350 (h0 : 0 < 1350) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 1350 :=
  ⟨0, 1, 18, 32, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1351 (h0 : 0 < 1351) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 1351 :=
  ⟨0, 2, 11, 35, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1352 (h0 : 0 < 1352) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 1352 :=
  ⟨1, 0, 9, 32, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1353 (h0 : 0 < 1353) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 1353 :=
  ⟨0, 0, 14, 34, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1354 (h0 : 0 < 1354) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 1354 :=
  ⟨0, 1, 14, 34, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1355 (h0 : 0 < 1355) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 1355 :=
  ⟨0, 0, 25, 27, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1356 (h0 : 0 < 1356) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 1356 :=
  ⟨0, 1, 25, 27, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1357 (h0 : 0 < 1357) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 1357 :=
  ⟨0, 2, 14, 34, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1358 (h0 : 0 < 1358) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 1358 :=
  ⟨0, 3, 18, 32, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1359 (h0 : 0 < 1359) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 1359 :=
  ⟨0, 2, 25, 27, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1360 (h0 : 0 < 1360) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 1360 :=
  ⟨1, 1, 7, 34, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1361 (h0 : 0 < 1361) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 1361 :=
  ⟨0, 0, 8, 36, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1362 (h0 : 0 < 1362) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 1362 :=
  ⟨0, 0, 20, 31, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1363 (h0 : 0 < 1363) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 1363 :=
  ⟨0, 1, 20, 31, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1364 (h0 : 0 < 1364) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 1364 :=
  ⟨0, 3, 25, 27, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1365 (h0 : 0 < 1365) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 1365 :=
  ⟨0, 2, 8, 36, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1366 (h0 : 0 < 1366) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 1366 :=
  ⟨0, 2, 20, 31, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1367 (h0 : 0 < 1367) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 1367 :=
  ⟨0, 5, 21, 30, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1368 (h0 : 0 < 1368) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 1368 :=
  ⟨1, 1, 4, 36, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1369 (h0 : 0 < 1369) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 1369 :=
  ⟨0, 4, 14, 34, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1370 (h0 : 0 < 1370) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 1370 :=
  ⟨0, 0, 0, 37, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1371 (h0 : 0 < 1371) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 1371 :=
  ⟨0, 0, 1, 37, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1372 (h0 : 0 < 1372) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 1372 :=
  ⟨0, 1, 1, 37, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1373 (h0 : 0 < 1373) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 1373 :=
  ⟨1, 0, 0, 37, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1374 (h0 : 0 < 1374) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 1374 :=
  ⟨0, 0, 2, 37, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1375 (h0 : 0 < 1375) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 1375 :=
  ⟨0, 1, 2, 37, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1376 (h0 : 0 < 1376) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 1376 :=
  ⟨2, 0, 2, 36, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1377 (h0 : 0 < 1377) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 1377 :=
  ⟨0, 4, 8, 36, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1378 (h0 : 0 < 1378) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 1378 :=
  ⟨0, 0, 9, 36, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1379 (h0 : 0 < 1379) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 1379 :=
  ⟨0, 0, 3, 37, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1380 (h0 : 0 < 1380) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 1380 :=
  ⟨0, 1, 3, 37, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1381 (h0 : 0 < 1381) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 1381 :=
  ⟨0, 10, 16, 32, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1382 (h0 : 0 < 1382) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 1382 :=
  ⟨0, 0, 15, 34, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1383 (h0 : 0 < 1383) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 1383 :=
  ⟨0, 1, 15, 34, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1384 (h0 : 0 < 1384) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 1384 :=
  ⟨1, 5, 8, 32, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1385 (h0 : 0 < 1385) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 1385 :=
  ⟨0, 0, 22, 30, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1386 (h0 : 0 < 1386) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 1386 :=
  ⟨0, 0, 4, 37, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1387 (h0 : 0 < 1387) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 1387 :=
  ⟨0, 1, 4, 37, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1388 (h0 : 0 < 1388) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 1388 :=
  ⟨0, 3, 3, 37, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1389 (h0 : 0 < 1389) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 1389 :=
  ⟨0, 2, 22, 30, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1390 (h0 : 0 < 1390) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 1390 :=
  ⟨0, 2, 4, 37, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1391 (h0 : 0 < 1391) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 1391 :=
  ⟨0, 3, 15, 34, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1392 (h0 : 0 < 1392) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 1392 :=
  ⟨1, 1, 11, 30, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1393 (h0 : 0 < 1393) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 1393 :=
  ⟨1, 1, 2, 37, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1394 (h0 : 0 < 1394) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 1394 :=
  ⟨0, 3, 22, 30, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1395 (h0 : 0 < 1395) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 1395 :=
  ⟨0, 0, 5, 37, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1396 (h0 : 0 < 1396) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 1396 :=
  ⟨0, 1, 5, 37, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1397 (h0 : 0 < 1397) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 1397 :=
  ⟨0, 0, 10, 36, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1398 (h0 : 0 < 1398) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 1398 :=
  ⟨0, 1, 10, 36, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1399 (h0 : 0 < 1399) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 1399 :=
  ⟨0, 2, 5, 37, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1400 (h0 : 0 < 1400) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 1400 :=
  ⟨1, 0, 5, 36, by norm_num, by norm_num, by norm_num⟩

private theorem block_1251_1275 (n : ℕ) (hlo : 1251 ≤ n) (hhi : n ≤ 1275) (h0 : 0 < n) :
    ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = n := by
  interval_cases n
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
private theorem block_1276_1300 (n : ℕ) (hlo : 1276 ≤ n) (hhi : n ≤ 1300) (h0 : 0 < n) :
    ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = n := by
  interval_cases n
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
private theorem block_1301_1325 (n : ℕ) (hlo : 1301 ≤ n) (hhi : n ≤ 1325) (h0 : 0 < n) :
    ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = n := by
  interval_cases n
  · exact exists_1301 h0
  · exact exists_1302 h0
  · exact exists_1303 h0
  · exact exists_1304 h0
  · exact exists_1305 h0
  · exact exists_1306 h0
  · exact exists_1307 h0
  · exact exists_1308 h0
  · exact exists_1309 h0
  · exact exists_1310 h0
  · exact exists_1311 h0
  · exact exists_1312 h0
  · exact exists_1313 h0
  · exact exists_1314 h0
  · exact exists_1315 h0
  · exact exists_1316 h0
  · exact exists_1317 h0
  · exact exists_1318 h0
  · exact exists_1319 h0
  · exact exists_1320 h0
  · exact exists_1321 h0
  · exact exists_1322 h0
  · exact exists_1323 h0
  · exact exists_1324 h0
  · exact exists_1325 h0
private theorem block_1326_1350 (n : ℕ) (hlo : 1326 ≤ n) (hhi : n ≤ 1350) (h0 : 0 < n) :
    ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = n := by
  interval_cases n
  · exact exists_1326 h0
  · exact exists_1327 h0
  · exact exists_1328 h0
  · exact exists_1329 h0
  · exact exists_1330 h0
  · exact exists_1331 h0
  · exact exists_1332 h0
  · exact exists_1333 h0
  · exact exists_1334 h0
  · exact exists_1335 h0
  · exact exists_1336 h0
  · exact exists_1337 h0
  · exact exists_1338 h0
  · exact exists_1339 h0
  · exact exists_1340 h0
  · exact exists_1341 h0
  · exact exists_1342 h0
  · exact exists_1343 h0
  · exact exists_1344 h0
  · exact exists_1345 h0
  · exact exists_1346 h0
  · exact exists_1347 h0
  · exact exists_1348 h0
  · exact exists_1349 h0
  · exact exists_1350 h0
private theorem block_1351_1375 (n : ℕ) (hlo : 1351 ≤ n) (hhi : n ≤ 1375) (h0 : 0 < n) :
    ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = n := by
  interval_cases n
  · exact exists_1351 h0
  · exact exists_1352 h0
  · exact exists_1353 h0
  · exact exists_1354 h0
  · exact exists_1355 h0
  · exact exists_1356 h0
  · exact exists_1357 h0
  · exact exists_1358 h0
  · exact exists_1359 h0
  · exact exists_1360 h0
  · exact exists_1361 h0
  · exact exists_1362 h0
  · exact exists_1363 h0
  · exact exists_1364 h0
  · exact exists_1365 h0
  · exact exists_1366 h0
  · exact exists_1367 h0
  · exact exists_1368 h0
  · exact exists_1369 h0
  · exact exists_1370 h0
  · exact exists_1371 h0
  · exact exists_1372 h0
  · exact exists_1373 h0
  · exact exists_1374 h0
  · exact exists_1375 h0
private theorem block_1376_1400 (n : ℕ) (hlo : 1376 ≤ n) (hhi : n ≤ 1400) (h0 : 0 < n) :
    ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = n := by
  interval_cases n
  · exact exists_1376 h0
  · exact exists_1377 h0
  · exact exists_1378 h0
  · exact exists_1379 h0
  · exact exists_1380 h0
  · exact exists_1381 h0
  · exact exists_1382 h0
  · exact exists_1383 h0
  · exact exists_1384 h0
  · exact exists_1385 h0
  · exact exists_1386 h0
  · exact exists_1387 h0
  · exact exists_1388 h0
  · exact exists_1389 h0
  · exact exists_1390 h0
  · exact exists_1391 h0
  · exact exists_1392 h0
  · exact exists_1393 h0
  · exact exists_1394 h0
  · exact exists_1395 h0
  · exact exists_1396 h0
  · exact exists_1397 h0
  · exact exists_1398 h0
  · exact exists_1399 h0
  · exact exists_1400 h0

private theorem of_range (n : ℕ) (hlo : 1251 ≤ n) (hN : n ≤ 1400) (h0 : 0 < n) :
    ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = n := by
  rcases Nat.lt_or_ge n 1276 with h1276 | h1276
  · exact block_1251_1275 n hlo (Nat.lt_succ_iff.mp h1276) h0
  rcases Nat.lt_or_ge n 1301 with h1301 | h1301
  · exact block_1276_1300 n h1276 (Nat.lt_succ_iff.mp h1301) h0
  rcases Nat.lt_or_ge n 1326 with h1326 | h1326
  · exact block_1301_1325 n h1301 (Nat.lt_succ_iff.mp h1326) h0
  rcases Nat.lt_or_ge n 1351 with h1351 | h1351
  · exact block_1326_1350 n h1326 (Nat.lt_succ_iff.mp h1351) h0
  rcases Nat.lt_or_ge n 1376 with h1376 | h1376
  · exact block_1351_1375 n h1351 (Nat.lt_succ_iff.mp h1376) h0
  exact block_1376_1400 n h1376 hN h0

def H1 : Prop := ∀ n : ℕ, 1250 < n → n ≤ 1400 → 0 < n → ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = n

def H2 : Prop := ∀ n : ℕ, 1400 < n → 0 < n → ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = n

theorem H1_holds : H1 := by
  intro n hlo hhi h0
  have hl : 1251 ≤ n := by omega
  exact of_range n hl hhi h0

theorem main : H1 → H2 → OMA.R_oeis_a275656_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 n hlo a0
  by_cases hle : n ≤ 1400
  · exact h1 n hlo hle a0
  · exact h2 n (by omega) a0

end OMA.R_oeis_a275656_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

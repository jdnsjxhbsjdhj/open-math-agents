import OMAReductions.R_oeis_a160325_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
import Mathlib

/-! Threshold split for H2 of oeis-a160325.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1 at n = 1400 (cases in [1251, 1400]). -/

namespace OMA.R_oeis_a160325_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

private theorem exists_1251 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 1251 :=
  ⟨0, 1, 29, by norm_num⟩
private theorem exists_1252 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 1252 :=
  ⟨0, 10, 24, by norm_num⟩
private theorem exists_1253 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 1253 :=
  ⟨1, 10, 24, by norm_num⟩
private theorem exists_1254 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 1254 :=
  ⟨2, 1, 29, by norm_num⟩
private theorem exists_1255 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 1255 :=
  ⟨2, 10, 24, by norm_num⟩
private theorem exists_1256 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 1256 :=
  ⟨12, 2, 28, by norm_num⟩
private theorem exists_1257 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 1257 :=
  ⟨0, 8, 26, by norm_num⟩
private theorem exists_1258 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 1258 :=
  ⟨1, 8, 26, by norm_num⟩
private theorem exists_1259 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 1259 :=
  ⟨4, 9, 25, by norm_num⟩
private theorem exists_1260 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 1260 :=
  ⟨2, 8, 26, by norm_num⟩
private theorem exists_1261 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 1261 :=
  ⟨0, 14, 18, by norm_num⟩
private theorem exists_1262 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 1262 :=
  ⟨0, 5, 28, by norm_num⟩
private theorem exists_1263 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 1263 :=
  ⟨0, 2, 29, by norm_num⟩
private theorem exists_1264 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 1264 :=
  ⟨1, 2, 29, by norm_num⟩
private theorem exists_1265 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 1265 :=
  ⟨2, 5, 28, by norm_num⟩
private theorem exists_1266 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 1266 :=
  ⟨0, 11, 23, by norm_num⟩
private theorem exists_1267 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 1267 :=
  ⟨1, 11, 23, by norm_num⟩
private theorem exists_1268 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 1268 :=
  ⟨3, 5, 28, by norm_num⟩
private theorem exists_1269 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 1269 :=
  ⟨2, 11, 23, by norm_num⟩
private theorem exists_1270 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 1270 :=
  ⟨6, 9, 25, by norm_num⟩
private theorem exists_1271 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 1271 :=
  ⟨0, 16, 13, by norm_num⟩
private theorem exists_1272 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 1272 :=
  ⟨1, 16, 13, by norm_num⟩
private theorem exists_1273 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 1273 :=
  ⟨0, 17, 9, by norm_num⟩
private theorem exists_1274 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 1274 :=
  ⟨1, 17, 9, by norm_num⟩
private theorem exists_1275 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 1275 :=
  ⟨7, 0, 29, by norm_num⟩
private theorem exists_1276 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 1276 :=
  ⟨0, 7, 27, by norm_num⟩
private theorem exists_1277 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 1277 :=
  ⟨1, 7, 27, by norm_num⟩
private theorem exists_1278 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 1278 :=
  ⟨5, 2, 29, by norm_num⟩
private theorem exists_1279 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 1279 :=
  ⟨2, 7, 27, by norm_num⟩
private theorem exists_1280 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 1280 :=
  ⟨7, 10, 24, by norm_num⟩
private theorem exists_1281 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 1281 :=
  ⟨4, 16, 13, by norm_num⟩
private theorem exists_1282 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 1282 :=
  ⟨3, 7, 27, by norm_num⟩
private theorem exists_1283 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 1283 :=
  ⟨0, 3, 29, by norm_num⟩
private theorem exists_1284 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 1284 :=
  ⟨1, 3, 29, by norm_num⟩
private theorem exists_1285 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 1285 :=
  ⟨7, 8, 26, by norm_num⟩
private theorem exists_1286 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 1286 :=
  ⟨2, 3, 29, by norm_num⟩
private theorem exists_1287 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 1287 :=
  ⟨6, 11, 23, by norm_num⟩
private theorem exists_1288 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 1288 :=
  ⟨5, 17, 9, by norm_num⟩
private theorem exists_1289 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 1289 :=
  ⟨3, 3, 29, by norm_num⟩
private theorem exists_1290 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 1290 :=
  ⟨7, 5, 28, by norm_num⟩
private theorem exists_1291 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 1291 :=
  ⟨0, 12, 22, by norm_num⟩
private theorem exists_1292 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 1292 :=
  ⟨1, 12, 22, by norm_num⟩
private theorem exists_1293 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 1293 :=
  ⟨4, 3, 29, by norm_num⟩
private theorem exists_1294 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 1294 :=
  ⟨2, 12, 22, by norm_num⟩
private theorem exists_1295 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 1295 :=
  ⟨25, 15, 7, by norm_num⟩
private theorem exists_1296 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 1296 :=
  ⟨0, 18, 0, by norm_num⟩
private theorem exists_1297 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 1297 :=
  ⟨0, 18, 1, by norm_num⟩
private theorem exists_1298 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 1298 :=
  ⟨1, 18, 1, by norm_num⟩
private theorem exists_1299 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 1299 :=
  ⟨2, 18, 0, by norm_num⟩
private theorem exists_1300 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 1300 :=
  ⟨2, 18, 1, by norm_num⟩
private theorem exists_1301 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 1301 :=
  ⟨0, 17, 10, by norm_num⟩
private theorem exists_1302 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 1302 :=
  ⟨1, 17, 10, by norm_num⟩
private theorem exists_1303 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 1303 :=
  ⟨3, 18, 1, by norm_num⟩
private theorem exists_1304 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 1304 :=
  ⟨2, 17, 10, by norm_num⟩
private theorem exists_1305 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 1305 :=
  ⟨12, 12, 21, by norm_num⟩
private theorem exists_1306 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 1306 :=
  ⟨0, 6, 28, by norm_num⟩
private theorem exists_1307 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 1307 :=
  ⟨1, 6, 28, by norm_num⟩
private theorem exists_1308 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 1308 :=
  ⟨0, 18, 3, by norm_num⟩
private theorem exists_1309 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 1309 :=
  ⟨1, 18, 3, by norm_num⟩
private theorem exists_1310 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 1310 :=
  ⟨17, 17, 1, by norm_num⟩
private theorem exists_1311 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 1311 :=
  ⟨0, 4, 29, by norm_num⟩
private theorem exists_1312 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 1312 :=
  ⟨1, 4, 29, by norm_num⟩
private theorem exists_1313 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 1313 :=
  ⟨11, 0, 29, by norm_num⟩
private theorem exists_1314 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 1314 :=
  ⟨2, 4, 29, by norm_num⟩
private theorem exists_1315 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 1315 :=
  ⟨11, 9, 25, by norm_num⟩
private theorem exists_1316 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 1316 :=
  ⟨0, 14, 19, by norm_num⟩
private theorem exists_1317 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 1317 :=
  ⟨1, 14, 19, by norm_num⟩
private theorem exists_1318 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 1318 :=
  ⟨0, 18, 4, by norm_num⟩
private theorem exists_1319 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 1319 :=
  ⟨1, 18, 4, by norm_num⟩
private theorem exists_1320 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 1320 :=
  ⟨15, 16, 11, by norm_num⟩
private theorem exists_1321 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 1321 :=
  ⟨2, 18, 4, by norm_num⟩
private theorem exists_1322 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 1322 :=
  ⟨3, 14, 19, by norm_num⟩
private theorem exists_1323 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 1323 :=
  ⟨5, 18, 3, by norm_num⟩
private theorem exists_1324 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 1324 :=
  ⟨3, 18, 4, by norm_num⟩
private theorem exists_1325 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 1325 :=
  ⟨0, 9, 26, by norm_num⟩
private theorem exists_1326 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 1326 :=
  ⟨1, 9, 26, by norm_num⟩
private theorem exists_1327 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 1327 :=
  ⟨0, 13, 21, by norm_num⟩
private theorem exists_1328 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 1328 :=
  ⟨1, 13, 21, by norm_num⟩
private theorem exists_1329 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 1329 :=
  ⟨6, 18, 3, by norm_num⟩
private theorem exists_1330 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 1330 :=
  ⟨2, 13, 21, by norm_num⟩
private theorem exists_1331 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 1331 :=
  ⟨0, 18, 5, by norm_num⟩
private theorem exists_1332 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 1332 :=
  ⟨0, 17, 11, by norm_num⟩
private theorem exists_1333 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 1333 :=
  ⟨1, 17, 11, by norm_num⟩
private theorem exists_1334 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 1334 :=
  ⟨2, 18, 5, by norm_num⟩
private theorem exists_1335 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 1335 :=
  ⟨0, 0, 30, by norm_num⟩
private theorem exists_1336 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 1336 :=
  ⟨0, 8, 27, by norm_num⟩
private theorem exists_1337 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 1337 :=
  ⟨1, 8, 27, by norm_num⟩
private theorem exists_1338 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 1338 :=
  ⟨2, 0, 30, by norm_num⟩
private theorem exists_1339 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 1339 :=
  ⟨0, 1, 30, by norm_num⟩
private theorem exists_1340 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 1340 :=
  ⟨1, 1, 30, by norm_num⟩
private theorem exists_1341 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 1341 :=
  ⟨3, 0, 30, by norm_num⟩
private theorem exists_1342 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 1342 :=
  ⟨2, 1, 30, by norm_num⟩
private theorem exists_1343 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 1343 :=
  ⟨13, 10, 24, by norm_num⟩
private theorem exists_1344 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 1344 :=
  ⟨7, 14, 19, by norm_num⟩
private theorem exists_1345 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 1345 :=
  ⟨3, 1, 30, by norm_num⟩
private theorem exists_1346 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 1346 :=
  ⟨4, 8, 27, by norm_num⟩
private theorem exists_1347 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 1347 :=
  ⟨0, 5, 29, by norm_num⟩
private theorem exists_1348 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 1348 :=
  ⟨1, 5, 29, by norm_num⟩
private theorem exists_1349 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 1349 :=
  ⟨4, 1, 30, by norm_num⟩
private theorem exists_1350 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 1350 :=
  ⟨2, 5, 29, by norm_num⟩
private theorem exists_1351 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 1351 :=
  ⟨0, 2, 30, by norm_num⟩
private theorem exists_1352 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 1352 :=
  ⟨1, 2, 30, by norm_num⟩
private theorem exists_1353 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 1353 :=
  ⟨3, 5, 29, by norm_num⟩
private theorem exists_1354 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 1354 :=
  ⟨0, 16, 15, by norm_num⟩
private theorem exists_1355 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 1355 :=
  ⟨1, 16, 15, by norm_num⟩
private theorem exists_1356 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 1356 :=
  ⟨6, 0, 30, by norm_num⟩
private theorem exists_1357 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 1357 :=
  ⟨2, 16, 15, by norm_num⟩
private theorem exists_1358 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 1358 :=
  ⟨0, 7, 28, by norm_num⟩
private theorem exists_1359 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 1359 :=
  ⟨1, 7, 28, by norm_num⟩
private theorem exists_1360 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 1360 :=
  ⟨3, 16, 15, by norm_num⟩
private theorem exists_1361 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 1361 :=
  ⟨2, 7, 28, by norm_num⟩
private theorem exists_1362 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 1362 :=
  ⟨5, 5, 29, by norm_num⟩
private theorem exists_1363 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 1363 :=
  ⟨7, 0, 30, by norm_num⟩
private theorem exists_1364 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 1364 :=
  ⟨3, 7, 28, by norm_num⟩
private theorem exists_1365 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 1365 :=
  ⟨24, 4, 26, by norm_num⟩
private theorem exists_1366 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 1366 :=
  ⟨0, 17, 12, by norm_num⟩
private theorem exists_1367 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 1367 :=
  ⟨1, 17, 12, by norm_num⟩
private theorem exists_1368 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 1368 :=
  ⟨4, 7, 28, by norm_num⟩
private theorem exists_1369 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 1369 :=
  ⟨2, 17, 12, by norm_num⟩
private theorem exists_1370 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 1370 :=
  ⟨9, 9, 26, by norm_num⟩
private theorem exists_1371 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 1371 :=
  ⟨0, 3, 30, by norm_num⟩
private theorem exists_1372 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 1372 :=
  ⟨1, 3, 30, by norm_num⟩
private theorem exists_1373 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 1373 :=
  ⟨5, 7, 28, by norm_num⟩
private theorem exists_1374 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 1374 :=
  ⟨0, 14, 20, by norm_num⟩
private theorem exists_1375 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 1375 :=
  ⟨1, 14, 20, by norm_num⟩
private theorem exists_1376 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 1376 :=
  ⟨4, 17, 12, by norm_num⟩
private theorem exists_1377 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 1377 :=
  ⟨0, 15, 18, by norm_num⟩
private theorem exists_1378 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 1378 :=
  ⟨1, 15, 18, by norm_num⟩
private theorem exists_1379 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 1379 :=
  ⟨6, 7, 28, by norm_num⟩
private theorem exists_1380 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 1380 :=
  ⟨2, 15, 18, by norm_num⟩
private theorem exists_1381 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 1381 :=
  ⟨4, 3, 30, by norm_num⟩
private theorem exists_1382 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 1382 :=
  ⟨7, 16, 15, by norm_num⟩
private theorem exists_1383 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 1383 :=
  ⟨3, 15, 18, by norm_num⟩
private theorem exists_1384 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 1384 :=
  ⟨4, 14, 20, by norm_num⟩
private theorem exists_1385 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 1385 :=
  ⟨16, 9, 25, by norm_num⟩
private theorem exists_1386 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 1386 :=
  ⟨5, 3, 30, by norm_num⟩
private theorem exists_1387 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 1387 :=
  ⟨4, 15, 18, by norm_num⟩
private theorem exists_1388 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 1388 :=
  ⟨0, 18, 8, by norm_num⟩
private theorem exists_1389 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 1389 :=
  ⟨1, 18, 8, by norm_num⟩
private theorem exists_1390 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 1390 :=
  ⟨8, 16, 15, by norm_num⟩
private theorem exists_1391 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 1391 :=
  ⟨0, 6, 29, by norm_num⟩
private theorem exists_1392 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 1392 :=
  ⟨1, 6, 29, by norm_num⟩
private theorem exists_1393 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 1393 :=
  ⟨11, 13, 21, by norm_num⟩
private theorem exists_1394 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 1394 :=
  ⟨2, 6, 29, by norm_num⟩
private theorem exists_1395 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 1395 :=
  ⟨6, 14, 20, by norm_num⟩
private theorem exists_1396 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 1396 :=
  ⟨9, 2, 30, by norm_num⟩
private theorem exists_1397 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 1397 :=
  ⟨3, 6, 29, by norm_num⟩
private theorem exists_1398 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 1398 :=
  ⟨4, 18, 8, by norm_num⟩
private theorem exists_1399 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 1399 :=
  ⟨0, 4, 30, by norm_num⟩
private theorem exists_1400 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 1400 :=
  ⟨0, 16, 16, by norm_num⟩

private theorem block_1251_1275 (n : ℕ) (hlo : 1251 ≤ n) (hhi : n ≤ 1275) :
    ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = n := by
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
    ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = n := by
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
    ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = n := by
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
    ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = n := by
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
private theorem block_1351_1375 (n : ℕ) (hlo : 1351 ≤ n) (hhi : n ≤ 1375) :
    ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = n := by
  interval_cases n
  · exact exists_1351
  · exact exists_1352
  · exact exists_1353
  · exact exists_1354
  · exact exists_1355
  · exact exists_1356
  · exact exists_1357
  · exact exists_1358
  · exact exists_1359
  · exact exists_1360
  · exact exists_1361
  · exact exists_1362
  · exact exists_1363
  · exact exists_1364
  · exact exists_1365
  · exact exists_1366
  · exact exists_1367
  · exact exists_1368
  · exact exists_1369
  · exact exists_1370
  · exact exists_1371
  · exact exists_1372
  · exact exists_1373
  · exact exists_1374
  · exact exists_1375
private theorem block_1376_1400 (n : ℕ) (hlo : 1376 ≤ n) (hhi : n ≤ 1400) :
    ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = n := by
  interval_cases n
  · exact exists_1376
  · exact exists_1377
  · exact exists_1378
  · exact exists_1379
  · exact exists_1380
  · exact exists_1381
  · exact exists_1382
  · exact exists_1383
  · exact exists_1384
  · exact exists_1385
  · exact exists_1386
  · exact exists_1387
  · exact exists_1388
  · exact exists_1389
  · exact exists_1390
  · exact exists_1391
  · exact exists_1392
  · exact exists_1393
  · exact exists_1394
  · exact exists_1395
  · exact exists_1396
  · exact exists_1397
  · exact exists_1398
  · exact exists_1399
  · exact exists_1400

private theorem of_range (n : ℕ) (hlo : 1251 ≤ n) (hN : n ≤ 1400) :
    ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = n := by
  rcases Nat.lt_or_ge n 1276 with h1276 | h1276
  · exact block_1251_1275 n hlo (Nat.lt_succ_iff.mp h1276)
  rcases Nat.lt_or_ge n 1301 with h1301 | h1301
  · exact block_1276_1300 n h1276 (Nat.lt_succ_iff.mp h1301)
  rcases Nat.lt_or_ge n 1326 with h1326 | h1326
  · exact block_1301_1325 n h1301 (Nat.lt_succ_iff.mp h1326)
  rcases Nat.lt_or_ge n 1351 with h1351 | h1351
  · exact block_1326_1350 n h1326 (Nat.lt_succ_iff.mp h1351)
  rcases Nat.lt_or_ge n 1376 with h1376 | h1376
  · exact block_1351_1375 n h1351 (Nat.lt_succ_iff.mp h1376)
  exact block_1376_1400 n h1376 hN

def H1 : Prop := ∀ n : ℕ, 1250 < n → n ≤ 1400 → ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = n

def H2 : Prop := ∀ n : ℕ, 1400 < n → ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = n

theorem H1_holds : H1 := by
  intro n hlo hhi
  have hl : 1251 ≤ n := by omega
  exact of_range n hl hhi

theorem main : H1 → H2 → OMA.R_oeis_a160325_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 n hlo
  by_cases hle : n ≤ 1400
  · exact h1 n hlo hle
  · exact h2 n (by omega)

end OMA.R_oeis_a160325_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

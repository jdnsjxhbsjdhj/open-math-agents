import OMAReductions.R_oeis_a306513_R1_H2_R2_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
import Mathlib

/-! Threshold split for H2 of oeis-a306513.R1.H2.R2.H1.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1 at n = 1400 (cases in [1251, 1400]). -/

namespace OMA.R_oeis_a306513_R1_H2_R2_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

private theorem exists_1251 (ho : Odd 1251) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 1251 + 2 :=
  ⟨31, 2473, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1252 (ho : Odd 1252) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 1252 + 2 :=
  absurd ho (by decide)
private theorem exists_1253 (ho : Odd 1253) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 1253 + 2 :=
  ⟨5, 2503, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1254 (ho : Odd 1254) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 1254 + 2 :=
  absurd ho (by decide)
private theorem exists_1255 (ho : Odd 1255) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 1255 + 2 :=
  ⟨53, 2459, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1256 (ho : Odd 1256) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 1256 + 2 :=
  absurd ho (by decide)
private theorem exists_1257 (ho : Odd 1257) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 1257 + 2 :=
  ⟨13, 2503, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1258 (ho : Odd 1258) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 1258 + 2 :=
  absurd ho (by decide)
private theorem exists_1259 (ho : Odd 1259) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 1259 + 2 :=
  ⟨17, 2503, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1260 (ho : Odd 1260) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 1260 + 2 :=
  absurd ho (by decide)
private theorem exists_1261 (ho : Odd 1261) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 1261 + 2 :=
  ⟨3, 2521, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1262 (ho : Odd 1262) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 1262 + 2 :=
  absurd ho (by decide)
private theorem exists_1263 (ho : Odd 1263) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 1263 + 2 :=
  ⟨7, 2521, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1264 (ho : Odd 1264) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 1264 + 2 :=
  absurd ho (by decide)
private theorem exists_1265 (ho : Odd 1265) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 1265 + 2 :=
  ⟨11, 2521, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1266 (ho : Odd 1266) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 1266 + 2 :=
  absurd ho (by decide)
private theorem exists_1267 (ho : Odd 1267) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 1267 + 2 :=
  ⟨5, 2531, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1268 (ho : Odd 1268) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 1268 + 2 :=
  absurd ho (by decide)
private theorem exists_1269 (ho : Odd 1269) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 1269 + 2 :=
  ⟨19, 2521, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1270 (ho : Odd 1270) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 1270 + 2 :=
  absurd ho (by decide)
private theorem exists_1271 (ho : Odd 1271) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 1271 + 2 :=
  ⟨5, 2539, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1272 (ho : Odd 1272) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 1272 + 2 :=
  absurd ho (by decide)
private theorem exists_1273 (ho : Odd 1273) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 1273 + 2 :=
  ⟨5, 2543, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1274 (ho : Odd 1274) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 1274 + 2 :=
  absurd ho (by decide)
private theorem exists_1275 (ho : Odd 1275) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 1275 + 2 :=
  ⟨3, 2549, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1276 (ho : Odd 1276) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 1276 + 2 :=
  absurd ho (by decide)
private theorem exists_1277 (ho : Odd 1277) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 1277 + 2 :=
  ⟨5, 2551, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1278 (ho : Odd 1278) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 1278 + 2 :=
  absurd ho (by decide)
private theorem exists_1279 (ho : Odd 1279) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 1279 + 2 :=
  ⟨3, 2557, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1280 (ho : Odd 1280) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 1280 + 2 :=
  absurd ho (by decide)
private theorem exists_1281 (ho : Odd 1281) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 1281 + 2 :=
  ⟨7, 2557, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1282 (ho : Odd 1282) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 1282 + 2 :=
  absurd ho (by decide)
private theorem exists_1283 (ho : Odd 1283) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 1283 + 2 :=
  ⟨11, 2557, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1284 (ho : Odd 1284) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 1284 + 2 :=
  absurd ho (by decide)
private theorem exists_1285 (ho : Odd 1285) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 1285 + 2 :=
  ⟨23, 2549, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1286 (ho : Odd 1286) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 1286 + 2 :=
  absurd ho (by decide)
private theorem exists_1287 (ho : Odd 1287) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 1287 + 2 :=
  ⟨19, 2557, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1288 (ho : Odd 1288) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 1288 + 2 :=
  absurd ho (by decide)
private theorem exists_1289 (ho : Odd 1289) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 1289 + 2 :=
  ⟨23, 2557, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1290 (ho : Odd 1290) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 1290 + 2 :=
  absurd ho (by decide)
private theorem exists_1291 (ho : Odd 1291) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 1291 + 2 :=
  ⟨5, 2579, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1292 (ho : Odd 1292) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 1292 + 2 :=
  absurd ho (by decide)
private theorem exists_1293 (ho : Odd 1293) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 1293 + 2 :=
  ⟨31, 2557, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1294 (ho : Odd 1294) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 1294 + 2 :=
  absurd ho (by decide)
private theorem exists_1295 (ho : Odd 1295) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 1295 + 2 :=
  ⟨13, 2579, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1296 (ho : Odd 1296) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 1296 + 2 :=
  absurd ho (by decide)
private theorem exists_1297 (ho : Odd 1297) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 1297 + 2 :=
  ⟨3, 2593, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1298 (ho : Odd 1298) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 1298 + 2 :=
  absurd ho (by decide)
private theorem exists_1299 (ho : Odd 1299) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 1299 + 2 :=
  ⟨7, 2593, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1300 (ho : Odd 1300) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 1300 + 2 :=
  absurd ho (by decide)
private theorem exists_1301 (ho : Odd 1301) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 1301 + 2 :=
  ⟨11, 2593, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1302 (ho : Odd 1302) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 1302 + 2 :=
  absurd ho (by decide)
private theorem exists_1303 (ho : Odd 1303) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 1303 + 2 :=
  ⟨17, 2591, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1304 (ho : Odd 1304) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 1304 + 2 :=
  absurd ho (by decide)
private theorem exists_1305 (ho : Odd 1305) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 1305 + 2 :=
  ⟨3, 2609, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1306 (ho : Odd 1306) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 1306 + 2 :=
  absurd ho (by decide)
private theorem exists_1307 (ho : Odd 1307) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 1307 + 2 :=
  ⟨7, 2609, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1308 (ho : Odd 1308) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 1308 + 2 :=
  absurd ho (by decide)
private theorem exists_1309 (ho : Odd 1309) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 1309 + 2 :=
  ⟨3, 2617, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1310 (ho : Odd 1310) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 1310 + 2 :=
  absurd ho (by decide)
private theorem exists_1311 (ho : Odd 1311) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 1311 + 2 :=
  ⟨3, 2621, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1312 (ho : Odd 1312) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 1312 + 2 :=
  absurd ho (by decide)
private theorem exists_1313 (ho : Odd 1313) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 1313 + 2 :=
  ⟨7, 2621, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1314 (ho : Odd 1314) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 1314 + 2 :=
  absurd ho (by decide)
private theorem exists_1315 (ho : Odd 1315) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 1315 + 2 :=
  ⟨11, 2621, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1316 (ho : Odd 1316) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 1316 + 2 :=
  absurd ho (by decide)
private theorem exists_1317 (ho : Odd 1317) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 1317 + 2 :=
  ⟨3, 2633, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1318 (ho : Odd 1318) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 1318 + 2 :=
  absurd ho (by decide)
private theorem exists_1319 (ho : Odd 1319) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 1319 + 2 :=
  ⟨7, 2633, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1320 (ho : Odd 1320) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 1320 + 2 :=
  absurd ho (by decide)
private theorem exists_1321 (ho : Odd 1321) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 1321 + 2 :=
  ⟨11, 2633, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1322 (ho : Odd 1322) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 1322 + 2 :=
  absurd ho (by decide)
private theorem exists_1323 (ho : Odd 1323) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 1323 + 2 :=
  ⟨31, 2617, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1324 (ho : Odd 1324) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 1324 + 2 :=
  absurd ho (by decide)
private theorem exists_1325 (ho : Odd 1325) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 1325 + 2 :=
  ⟨5, 2647, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1326 (ho : Odd 1326) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 1326 + 2 :=
  absurd ho (by decide)
private theorem exists_1327 (ho : Odd 1327) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 1327 + 2 :=
  ⟨23, 2633, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1328 (ho : Odd 1328) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 1328 + 2 :=
  absurd ho (by decide)
private theorem exists_1329 (ho : Odd 1329) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 1329 + 2 :=
  ⟨3, 2657, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1330 (ho : Odd 1330) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 1330 + 2 :=
  absurd ho (by decide)
private theorem exists_1331 (ho : Odd 1331) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 1331 + 2 :=
  ⟨5, 2659, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1332 (ho : Odd 1332) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 1332 + 2 :=
  absurd ho (by decide)
private theorem exists_1333 (ho : Odd 1333) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 1333 + 2 :=
  ⟨5, 2663, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1334 (ho : Odd 1334) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 1334 + 2 :=
  absurd ho (by decide)
private theorem exists_1335 (ho : Odd 1335) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 1335 + 2 :=
  ⟨13, 2659, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1336 (ho : Odd 1336) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 1336 + 2 :=
  absurd ho (by decide)
private theorem exists_1337 (ho : Odd 1337) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 1337 + 2 :=
  ⟨5, 2671, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1338 (ho : Odd 1338) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 1338 + 2 :=
  absurd ho (by decide)
private theorem exists_1339 (ho : Odd 1339) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 1339 + 2 :=
  ⟨3, 2677, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1340 (ho : Odd 1340) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 1340 + 2 :=
  absurd ho (by decide)
private theorem exists_1341 (ho : Odd 1341) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 1341 + 2 :=
  ⟨7, 2677, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1342 (ho : Odd 1342) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 1342 + 2 :=
  absurd ho (by decide)
private theorem exists_1343 (ho : Odd 1343) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 1343 + 2 :=
  ⟨5, 2683, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1344 (ho : Odd 1344) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 1344 + 2 :=
  absurd ho (by decide)
private theorem exists_1345 (ho : Odd 1345) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 1345 + 2 :=
  ⟨3, 2689, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1346 (ho : Odd 1346) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 1346 + 2 :=
  absurd ho (by decide)
private theorem exists_1347 (ho : Odd 1347) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 1347 + 2 :=
  ⟨3, 2693, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1348 (ho : Odd 1348) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 1348 + 2 :=
  absurd ho (by decide)
private theorem exists_1349 (ho : Odd 1349) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 1349 + 2 :=
  ⟨7, 2693, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1350 (ho : Odd 1350) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 1350 + 2 :=
  absurd ho (by decide)
private theorem exists_1351 (ho : Odd 1351) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 1351 + 2 :=
  ⟨5, 2699, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1352 (ho : Odd 1352) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 1352 + 2 :=
  absurd ho (by decide)
private theorem exists_1353 (ho : Odd 1353) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 1353 + 2 :=
  ⟨19, 2689, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1354 (ho : Odd 1354) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 1354 + 2 :=
  absurd ho (by decide)
private theorem exists_1355 (ho : Odd 1355) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 1355 + 2 :=
  ⟨5, 2707, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1356 (ho : Odd 1356) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 1356 + 2 :=
  absurd ho (by decide)
private theorem exists_1357 (ho : Odd 1357) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 1357 + 2 :=
  ⟨3, 2713, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1358 (ho : Odd 1358) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 1358 + 2 :=
  absurd ho (by decide)
private theorem exists_1359 (ho : Odd 1359) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 1359 + 2 :=
  ⟨7, 2713, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1360 (ho : Odd 1360) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 1360 + 2 :=
  absurd ho (by decide)
private theorem exists_1361 (ho : Odd 1361) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 1361 + 2 :=
  ⟨5, 2719, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1362 (ho : Odd 1362) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 1362 + 2 :=
  absurd ho (by decide)
private theorem exists_1363 (ho : Odd 1363) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 1363 + 2 :=
  ⟨17, 2711, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1364 (ho : Odd 1364) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 1364 + 2 :=
  absurd ho (by decide)
private theorem exists_1365 (ho : Odd 1365) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 1365 + 2 :=
  ⟨3, 2729, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1366 (ho : Odd 1366) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 1366 + 2 :=
  absurd ho (by decide)
private theorem exists_1367 (ho : Odd 1367) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 1367 + 2 :=
  ⟨5, 2731, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1368 (ho : Odd 1368) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 1368 + 2 :=
  absurd ho (by decide)
private theorem exists_1369 (ho : Odd 1369) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 1369 + 2 :=
  ⟨11, 2729, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1370 (ho : Odd 1370) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 1370 + 2 :=
  absurd ho (by decide)
private theorem exists_1371 (ho : Odd 1371) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 1371 + 2 :=
  ⟨3, 2741, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1372 (ho : Odd 1372) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 1372 + 2 :=
  absurd ho (by decide)
private theorem exists_1373 (ho : Odd 1373) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 1373 + 2 :=
  ⟨7, 2741, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1374 (ho : Odd 1374) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 1374 + 2 :=
  absurd ho (by decide)
private theorem exists_1375 (ho : Odd 1375) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 1375 + 2 :=
  ⟨3, 2749, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1376 (ho : Odd 1376) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 1376 + 2 :=
  absurd ho (by decide)
private theorem exists_1377 (ho : Odd 1377) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 1377 + 2 :=
  ⟨3, 2753, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1378 (ho : Odd 1378) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 1378 + 2 :=
  absurd ho (by decide)
private theorem exists_1379 (ho : Odd 1379) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 1379 + 2 :=
  ⟨7, 2753, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1380 (ho : Odd 1380) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 1380 + 2 :=
  absurd ho (by decide)
private theorem exists_1381 (ho : Odd 1381) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 1381 + 2 :=
  ⟨11, 2753, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1382 (ho : Odd 1382) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 1382 + 2 :=
  absurd ho (by decide)
private theorem exists_1383 (ho : Odd 1383) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 1383 + 2 :=
  ⟨19, 2749, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1384 (ho : Odd 1384) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 1384 + 2 :=
  absurd ho (by decide)
private theorem exists_1385 (ho : Odd 1385) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 1385 + 2 :=
  ⟨5, 2767, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1386 (ho : Odd 1386) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 1386 + 2 :=
  absurd ho (by decide)
private theorem exists_1387 (ho : Odd 1387) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 1387 + 2 :=
  ⟨23, 2753, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1388 (ho : Odd 1388) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 1388 + 2 :=
  absurd ho (by decide)
private theorem exists_1389 (ho : Odd 1389) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 1389 + 2 :=
  ⟨3, 2777, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1390 (ho : Odd 1390) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 1390 + 2 :=
  absurd ho (by decide)
private theorem exists_1391 (ho : Odd 1391) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 1391 + 2 :=
  ⟨7, 2777, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1392 (ho : Odd 1392) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 1392 + 2 :=
  absurd ho (by decide)
private theorem exists_1393 (ho : Odd 1393) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 1393 + 2 :=
  ⟨11, 2777, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1394 (ho : Odd 1394) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 1394 + 2 :=
  absurd ho (by decide)
private theorem exists_1395 (ho : Odd 1395) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 1395 + 2 :=
  ⟨3, 2789, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1396 (ho : Odd 1396) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 1396 + 2 :=
  absurd ho (by decide)
private theorem exists_1397 (ho : Odd 1397) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 1397 + 2 :=
  ⟨5, 2791, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1398 (ho : Odd 1398) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 1398 + 2 :=
  absurd ho (by decide)
private theorem exists_1399 (ho : Odd 1399) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 1399 + 2 :=
  ⟨3, 2797, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1400 (ho : Odd 1400) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 1400 + 2 :=
  absurd ho (by decide)

private theorem block_1251_1275 (n : ℕ) (hlo : 1251 ≤ n) (hhi : n ≤ 1275) (h0 : Odd n) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * n + 2 := by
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
private theorem block_1276_1300 (n : ℕ) (hlo : 1276 ≤ n) (hhi : n ≤ 1300) (h0 : Odd n) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * n + 2 := by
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
private theorem block_1301_1325 (n : ℕ) (hlo : 1301 ≤ n) (hhi : n ≤ 1325) (h0 : Odd n) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * n + 2 := by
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
private theorem block_1326_1350 (n : ℕ) (hlo : 1326 ≤ n) (hhi : n ≤ 1350) (h0 : Odd n) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * n + 2 := by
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
private theorem block_1351_1375 (n : ℕ) (hlo : 1351 ≤ n) (hhi : n ≤ 1375) (h0 : Odd n) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * n + 2 := by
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
private theorem block_1376_1400 (n : ℕ) (hlo : 1376 ≤ n) (hhi : n ≤ 1400) (h0 : Odd n) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * n + 2 := by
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

private theorem of_range (n : ℕ) (hlo : 1251 ≤ n) (hN : n ≤ 1400) (h0 : Odd n) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * n + 2 := by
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

def H1 : Prop := ∀ n : ℕ, 1250 < n → n ≤ 1400 → Odd n → ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * n + 2

def H2 : Prop := ∀ n : ℕ, 1400 < n → Odd n → ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * n + 2

theorem H1_holds : H1 := by
  intro n hlo hhi h0
  have hl : 1251 ≤ n := by omega
  exact of_range n hl hhi h0

theorem main : H1 → H2 → OMA.R_oeis_a306513_R1_H2_R2_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 n hlo a0
  by_cases hle : n ≤ 1400
  · exact h1 n hlo hle a0
  · exact h2 n (by omega) a0

end OMA.R_oeis_a306513_R1_H2_R2_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

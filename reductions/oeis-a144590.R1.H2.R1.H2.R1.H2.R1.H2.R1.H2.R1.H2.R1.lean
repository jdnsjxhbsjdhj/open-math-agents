import OMAReductions.R_oeis_a144590_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
import Mathlib

/-! Threshold split for H2 of oeis-a144590.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1 at p = 1450 (cases in [1301, 1450]). -/

namespace OMA.R_oeis_a144590_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

private theorem exists_1301 (hp : Nat.Prime 1301) (h1 : ¬ (1301 - 2).Prime) (h2 : ¬ (1301 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 1301 :=
  ⟨1289, 3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1302 (hp : Nat.Prime 1302) (h1 : ¬ (1302 - 2).Prime) (h2 : ¬ (1302 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 1302 :=
  by exact absurd hp (by norm_num)
private theorem exists_1303 (hp : Nat.Prime 1303) (h1 : ¬ (1303 - 2).Prime) (h2 : ¬ (1303 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 1303 :=
  by exact absurd (by norm_num : Nat.Prime 1301) h1
private theorem exists_1304 (hp : Nat.Prime 1304) (h1 : ¬ (1304 - 2).Prime) (h2 : ¬ (1304 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 1304 :=
  by exact absurd hp (by norm_num)
private theorem exists_1305 (hp : Nat.Prime 1305) (h1 : ¬ (1305 - 2).Prime) (h2 : ¬ (1305 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 1305 :=
  by exact absurd hp (by norm_num)
private theorem exists_1306 (hp : Nat.Prime 1306) (h1 : ¬ (1306 - 2).Prime) (h2 : ¬ (1306 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 1306 :=
  by exact absurd hp (by norm_num)
private theorem exists_1307 (hp : Nat.Prime 1307) (h1 : ¬ (1307 - 2).Prime) (h2 : ¬ (1307 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 1307 :=
  by exact absurd (by norm_num : Nat.Prime 1301) h2
private theorem exists_1308 (hp : Nat.Prime 1308) (h1 : ¬ (1308 - 2).Prime) (h2 : ¬ (1308 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 1308 :=
  by exact absurd hp (by norm_num)
private theorem exists_1309 (hp : Nat.Prime 1309) (h1 : ¬ (1309 - 2).Prime) (h2 : ¬ (1309 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 1309 :=
  by exact absurd hp (by norm_num)
private theorem exists_1310 (hp : Nat.Prime 1310) (h1 : ¬ (1310 - 2).Prime) (h2 : ¬ (1310 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 1310 :=
  by exact absurd hp (by norm_num)
private theorem exists_1311 (hp : Nat.Prime 1311) (h1 : ¬ (1311 - 2).Prime) (h2 : ¬ (1311 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 1311 :=
  by exact absurd hp (by norm_num)
private theorem exists_1312 (hp : Nat.Prime 1312) (h1 : ¬ (1312 - 2).Prime) (h2 : ¬ (1312 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 1312 :=
  by exact absurd hp (by norm_num)
private theorem exists_1313 (hp : Nat.Prime 1313) (h1 : ¬ (1313 - 2).Prime) (h2 : ¬ (1313 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 1313 :=
  by exact absurd hp (by norm_num)
private theorem exists_1314 (hp : Nat.Prime 1314) (h1 : ¬ (1314 - 2).Prime) (h2 : ¬ (1314 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 1314 :=
  by exact absurd hp (by norm_num)
private theorem exists_1315 (hp : Nat.Prime 1315) (h1 : ¬ (1315 - 2).Prime) (h2 : ¬ (1315 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 1315 :=
  by exact absurd hp (by norm_num)
private theorem exists_1316 (hp : Nat.Prime 1316) (h1 : ¬ (1316 - 2).Prime) (h2 : ¬ (1316 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 1316 :=
  by exact absurd hp (by norm_num)
private theorem exists_1317 (hp : Nat.Prime 1317) (h1 : ¬ (1317 - 2).Prime) (h2 : ¬ (1317 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 1317 :=
  by exact absurd hp (by norm_num)
private theorem exists_1318 (hp : Nat.Prime 1318) (h1 : ¬ (1318 - 2).Prime) (h2 : ¬ (1318 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 1318 :=
  by exact absurd hp (by norm_num)
private theorem exists_1319 (hp : Nat.Prime 1319) (h1 : ¬ (1319 - 2).Prime) (h2 : ¬ (1319 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 1319 :=
  ⟨1307, 3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1320 (hp : Nat.Prime 1320) (h1 : ¬ (1320 - 2).Prime) (h2 : ¬ (1320 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 1320 :=
  by exact absurd hp (by norm_num)
private theorem exists_1321 (hp : Nat.Prime 1321) (h1 : ¬ (1321 - 2).Prime) (h2 : ¬ (1321 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 1321 :=
  by exact absurd (by norm_num : Nat.Prime 1319) h1
private theorem exists_1322 (hp : Nat.Prime 1322) (h1 : ¬ (1322 - 2).Prime) (h2 : ¬ (1322 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 1322 :=
  by exact absurd hp (by norm_num)
private theorem exists_1323 (hp : Nat.Prime 1323) (h1 : ¬ (1323 - 2).Prime) (h2 : ¬ (1323 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 1323 :=
  by exact absurd hp (by norm_num)
private theorem exists_1324 (hp : Nat.Prime 1324) (h1 : ¬ (1324 - 2).Prime) (h2 : ¬ (1324 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 1324 :=
  by exact absurd hp (by norm_num)
private theorem exists_1325 (hp : Nat.Prime 1325) (h1 : ¬ (1325 - 2).Prime) (h2 : ¬ (1325 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 1325 :=
  by exact absurd hp (by norm_num)
private theorem exists_1326 (hp : Nat.Prime 1326) (h1 : ¬ (1326 - 2).Prime) (h2 : ¬ (1326 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 1326 :=
  by exact absurd hp (by norm_num)
private theorem exists_1327 (hp : Nat.Prime 1327) (h1 : ¬ (1327 - 2).Prime) (h2 : ¬ (1327 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 1327 :=
  by exact absurd (by norm_num : Nat.Prime 1321) h2
private theorem exists_1328 (hp : Nat.Prime 1328) (h1 : ¬ (1328 - 2).Prime) (h2 : ¬ (1328 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 1328 :=
  by exact absurd hp (by norm_num)
private theorem exists_1329 (hp : Nat.Prime 1329) (h1 : ¬ (1329 - 2).Prime) (h2 : ¬ (1329 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 1329 :=
  by exact absurd hp (by norm_num)
private theorem exists_1330 (hp : Nat.Prime 1330) (h1 : ¬ (1330 - 2).Prime) (h2 : ¬ (1330 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 1330 :=
  by exact absurd hp (by norm_num)
private theorem exists_1331 (hp : Nat.Prime 1331) (h1 : ¬ (1331 - 2).Prime) (h2 : ¬ (1331 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 1331 :=
  by exact absurd hp (by norm_num)
private theorem exists_1332 (hp : Nat.Prime 1332) (h1 : ¬ (1332 - 2).Prime) (h2 : ¬ (1332 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 1332 :=
  by exact absurd hp (by norm_num)
private theorem exists_1333 (hp : Nat.Prime 1333) (h1 : ¬ (1333 - 2).Prime) (h2 : ¬ (1333 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 1333 :=
  by exact absurd hp (by norm_num)
private theorem exists_1334 (hp : Nat.Prime 1334) (h1 : ¬ (1334 - 2).Prime) (h2 : ¬ (1334 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 1334 :=
  by exact absurd hp (by norm_num)
private theorem exists_1335 (hp : Nat.Prime 1335) (h1 : ¬ (1335 - 2).Prime) (h2 : ¬ (1335 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 1335 :=
  by exact absurd hp (by norm_num)
private theorem exists_1336 (hp : Nat.Prime 1336) (h1 : ¬ (1336 - 2).Prime) (h2 : ¬ (1336 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 1336 :=
  by exact absurd hp (by norm_num)
private theorem exists_1337 (hp : Nat.Prime 1337) (h1 : ¬ (1337 - 2).Prime) (h2 : ¬ (1337 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 1337 :=
  by exact absurd hp (by norm_num)
private theorem exists_1338 (hp : Nat.Prime 1338) (h1 : ¬ (1338 - 2).Prime) (h2 : ¬ (1338 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 1338 :=
  by exact absurd hp (by norm_num)
private theorem exists_1339 (hp : Nat.Prime 1339) (h1 : ¬ (1339 - 2).Prime) (h2 : ¬ (1339 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 1339 :=
  by exact absurd hp (by norm_num)
private theorem exists_1340 (hp : Nat.Prime 1340) (h1 : ¬ (1340 - 2).Prime) (h2 : ¬ (1340 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 1340 :=
  by exact absurd hp (by norm_num)
private theorem exists_1341 (hp : Nat.Prime 1341) (h1 : ¬ (1341 - 2).Prime) (h2 : ¬ (1341 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 1341 :=
  by exact absurd hp (by norm_num)
private theorem exists_1342 (hp : Nat.Prime 1342) (h1 : ¬ (1342 - 2).Prime) (h2 : ¬ (1342 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 1342 :=
  by exact absurd hp (by norm_num)
private theorem exists_1343 (hp : Nat.Prime 1343) (h1 : ¬ (1343 - 2).Prime) (h2 : ¬ (1343 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 1343 :=
  by exact absurd hp (by norm_num)
private theorem exists_1344 (hp : Nat.Prime 1344) (h1 : ¬ (1344 - 2).Prime) (h2 : ¬ (1344 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 1344 :=
  by exact absurd hp (by norm_num)
private theorem exists_1345 (hp : Nat.Prime 1345) (h1 : ¬ (1345 - 2).Prime) (h2 : ¬ (1345 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 1345 :=
  by exact absurd hp (by norm_num)
private theorem exists_1346 (hp : Nat.Prime 1346) (h1 : ¬ (1346 - 2).Prime) (h2 : ¬ (1346 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 1346 :=
  by exact absurd hp (by norm_num)
private theorem exists_1347 (hp : Nat.Prime 1347) (h1 : ¬ (1347 - 2).Prime) (h2 : ¬ (1347 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 1347 :=
  by exact absurd hp (by norm_num)
private theorem exists_1348 (hp : Nat.Prime 1348) (h1 : ¬ (1348 - 2).Prime) (h2 : ¬ (1348 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 1348 :=
  by exact absurd hp (by norm_num)
private theorem exists_1349 (hp : Nat.Prime 1349) (h1 : ¬ (1349 - 2).Prime) (h2 : ¬ (1349 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 1349 :=
  by exact absurd hp (by norm_num)
private theorem exists_1350 (hp : Nat.Prime 1350) (h1 : ¬ (1350 - 2).Prime) (h2 : ¬ (1350 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 1350 :=
  by exact absurd hp (by norm_num)
private theorem exists_1351 (hp : Nat.Prime 1351) (h1 : ¬ (1351 - 2).Prime) (h2 : ¬ (1351 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 1351 :=
  by exact absurd hp (by norm_num)
private theorem exists_1352 (hp : Nat.Prime 1352) (h1 : ¬ (1352 - 2).Prime) (h2 : ¬ (1352 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 1352 :=
  by exact absurd hp (by norm_num)
private theorem exists_1353 (hp : Nat.Prime 1353) (h1 : ¬ (1353 - 2).Prime) (h2 : ¬ (1353 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 1353 :=
  by exact absurd hp (by norm_num)
private theorem exists_1354 (hp : Nat.Prime 1354) (h1 : ¬ (1354 - 2).Prime) (h2 : ¬ (1354 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 1354 :=
  by exact absurd hp (by norm_num)
private theorem exists_1355 (hp : Nat.Prime 1355) (h1 : ¬ (1355 - 2).Prime) (h2 : ¬ (1355 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 1355 :=
  by exact absurd hp (by norm_num)
private theorem exists_1356 (hp : Nat.Prime 1356) (h1 : ¬ (1356 - 2).Prime) (h2 : ¬ (1356 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 1356 :=
  by exact absurd hp (by norm_num)
private theorem exists_1357 (hp : Nat.Prime 1357) (h1 : ¬ (1357 - 2).Prime) (h2 : ¬ (1357 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 1357 :=
  by exact absurd hp (by norm_num)
private theorem exists_1358 (hp : Nat.Prime 1358) (h1 : ¬ (1358 - 2).Prime) (h2 : ¬ (1358 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 1358 :=
  by exact absurd hp (by norm_num)
private theorem exists_1359 (hp : Nat.Prime 1359) (h1 : ¬ (1359 - 2).Prime) (h2 : ¬ (1359 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 1359 :=
  by exact absurd hp (by norm_num)
private theorem exists_1360 (hp : Nat.Prime 1360) (h1 : ¬ (1360 - 2).Prime) (h2 : ¬ (1360 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 1360 :=
  by exact absurd hp (by norm_num)
private theorem exists_1361 (hp : Nat.Prime 1361) (h1 : ¬ (1361 - 2).Prime) (h2 : ¬ (1361 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 1361 :=
  ⟨1319, 6, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1362 (hp : Nat.Prime 1362) (h1 : ¬ (1362 - 2).Prime) (h2 : ¬ (1362 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 1362 :=
  by exact absurd hp (by norm_num)
private theorem exists_1363 (hp : Nat.Prime 1363) (h1 : ¬ (1363 - 2).Prime) (h2 : ¬ (1363 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 1363 :=
  by exact absurd hp (by norm_num)
private theorem exists_1364 (hp : Nat.Prime 1364) (h1 : ¬ (1364 - 2).Prime) (h2 : ¬ (1364 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 1364 :=
  by exact absurd hp (by norm_num)
private theorem exists_1365 (hp : Nat.Prime 1365) (h1 : ¬ (1365 - 2).Prime) (h2 : ¬ (1365 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 1365 :=
  by exact absurd hp (by norm_num)
private theorem exists_1366 (hp : Nat.Prime 1366) (h1 : ¬ (1366 - 2).Prime) (h2 : ¬ (1366 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 1366 :=
  by exact absurd hp (by norm_num)
private theorem exists_1367 (hp : Nat.Prime 1367) (h1 : ¬ (1367 - 2).Prime) (h2 : ¬ (1367 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 1367 :=
  by exact absurd (by norm_num : Nat.Prime 1361) h2
private theorem exists_1368 (hp : Nat.Prime 1368) (h1 : ¬ (1368 - 2).Prime) (h2 : ¬ (1368 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 1368 :=
  by exact absurd hp (by norm_num)
private theorem exists_1369 (hp : Nat.Prime 1369) (h1 : ¬ (1369 - 2).Prime) (h2 : ¬ (1369 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 1369 :=
  by exact absurd hp (by norm_num)
private theorem exists_1370 (hp : Nat.Prime 1370) (h1 : ¬ (1370 - 2).Prime) (h2 : ¬ (1370 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 1370 :=
  by exact absurd hp (by norm_num)
private theorem exists_1371 (hp : Nat.Prime 1371) (h1 : ¬ (1371 - 2).Prime) (h2 : ¬ (1371 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 1371 :=
  by exact absurd hp (by norm_num)
private theorem exists_1372 (hp : Nat.Prime 1372) (h1 : ¬ (1372 - 2).Prime) (h2 : ¬ (1372 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 1372 :=
  by exact absurd hp (by norm_num)
private theorem exists_1373 (hp : Nat.Prime 1373) (h1 : ¬ (1373 - 2).Prime) (h2 : ¬ (1373 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 1373 :=
  by exact absurd (by norm_num : Nat.Prime 1367) h2
private theorem exists_1374 (hp : Nat.Prime 1374) (h1 : ¬ (1374 - 2).Prime) (h2 : ¬ (1374 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 1374 :=
  by exact absurd hp (by norm_num)
private theorem exists_1375 (hp : Nat.Prime 1375) (h1 : ¬ (1375 - 2).Prime) (h2 : ¬ (1375 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 1375 :=
  by exact absurd hp (by norm_num)
private theorem exists_1376 (hp : Nat.Prime 1376) (h1 : ¬ (1376 - 2).Prime) (h2 : ¬ (1376 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 1376 :=
  by exact absurd hp (by norm_num)
private theorem exists_1377 (hp : Nat.Prime 1377) (h1 : ¬ (1377 - 2).Prime) (h2 : ¬ (1377 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 1377 :=
  by exact absurd hp (by norm_num)
private theorem exists_1378 (hp : Nat.Prime 1378) (h1 : ¬ (1378 - 2).Prime) (h2 : ¬ (1378 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 1378 :=
  by exact absurd hp (by norm_num)
private theorem exists_1379 (hp : Nat.Prime 1379) (h1 : ¬ (1379 - 2).Prime) (h2 : ¬ (1379 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 1379 :=
  by exact absurd hp (by norm_num)
private theorem exists_1380 (hp : Nat.Prime 1380) (h1 : ¬ (1380 - 2).Prime) (h2 : ¬ (1380 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 1380 :=
  by exact absurd hp (by norm_num)
private theorem exists_1381 (hp : Nat.Prime 1381) (h1 : ¬ (1381 - 2).Prime) (h2 : ¬ (1381 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 1381 :=
  ⟨1361, 4, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1382 (hp : Nat.Prime 1382) (h1 : ¬ (1382 - 2).Prime) (h2 : ¬ (1382 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 1382 :=
  by exact absurd hp (by norm_num)
private theorem exists_1383 (hp : Nat.Prime 1383) (h1 : ¬ (1383 - 2).Prime) (h2 : ¬ (1383 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 1383 :=
  by exact absurd hp (by norm_num)
private theorem exists_1384 (hp : Nat.Prime 1384) (h1 : ¬ (1384 - 2).Prime) (h2 : ¬ (1384 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 1384 :=
  by exact absurd hp (by norm_num)
private theorem exists_1385 (hp : Nat.Prime 1385) (h1 : ¬ (1385 - 2).Prime) (h2 : ¬ (1385 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 1385 :=
  by exact absurd hp (by norm_num)
private theorem exists_1386 (hp : Nat.Prime 1386) (h1 : ¬ (1386 - 2).Prime) (h2 : ¬ (1386 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 1386 :=
  by exact absurd hp (by norm_num)
private theorem exists_1387 (hp : Nat.Prime 1387) (h1 : ¬ (1387 - 2).Prime) (h2 : ¬ (1387 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 1387 :=
  by exact absurd hp (by norm_num)
private theorem exists_1388 (hp : Nat.Prime 1388) (h1 : ¬ (1388 - 2).Prime) (h2 : ¬ (1388 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 1388 :=
  by exact absurd hp (by norm_num)
private theorem exists_1389 (hp : Nat.Prime 1389) (h1 : ¬ (1389 - 2).Prime) (h2 : ¬ (1389 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 1389 :=
  by exact absurd hp (by norm_num)
private theorem exists_1390 (hp : Nat.Prime 1390) (h1 : ¬ (1390 - 2).Prime) (h2 : ¬ (1390 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 1390 :=
  by exact absurd hp (by norm_num)
private theorem exists_1391 (hp : Nat.Prime 1391) (h1 : ¬ (1391 - 2).Prime) (h2 : ¬ (1391 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 1391 :=
  by exact absurd hp (by norm_num)
private theorem exists_1392 (hp : Nat.Prime 1392) (h1 : ¬ (1392 - 2).Prime) (h2 : ¬ (1392 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 1392 :=
  by exact absurd hp (by norm_num)
private theorem exists_1393 (hp : Nat.Prime 1393) (h1 : ¬ (1393 - 2).Prime) (h2 : ¬ (1393 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 1393 :=
  by exact absurd hp (by norm_num)
private theorem exists_1394 (hp : Nat.Prime 1394) (h1 : ¬ (1394 - 2).Prime) (h2 : ¬ (1394 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 1394 :=
  by exact absurd hp (by norm_num)
private theorem exists_1395 (hp : Nat.Prime 1395) (h1 : ¬ (1395 - 2).Prime) (h2 : ¬ (1395 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 1395 :=
  by exact absurd hp (by norm_num)
private theorem exists_1396 (hp : Nat.Prime 1396) (h1 : ¬ (1396 - 2).Prime) (h2 : ¬ (1396 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 1396 :=
  by exact absurd hp (by norm_num)
private theorem exists_1397 (hp : Nat.Prime 1397) (h1 : ¬ (1397 - 2).Prime) (h2 : ¬ (1397 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 1397 :=
  by exact absurd hp (by norm_num)
private theorem exists_1398 (hp : Nat.Prime 1398) (h1 : ¬ (1398 - 2).Prime) (h2 : ¬ (1398 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 1398 :=
  by exact absurd hp (by norm_num)
private theorem exists_1399 (hp : Nat.Prime 1399) (h1 : ¬ (1399 - 2).Prime) (h2 : ¬ (1399 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 1399 :=
  ⟨1327, 8, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1400 (hp : Nat.Prime 1400) (h1 : ¬ (1400 - 2).Prime) (h2 : ¬ (1400 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 1400 :=
  by exact absurd hp (by norm_num)
private theorem exists_1401 (hp : Nat.Prime 1401) (h1 : ¬ (1401 - 2).Prime) (h2 : ¬ (1401 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 1401 :=
  by exact absurd hp (by norm_num)
private theorem exists_1402 (hp : Nat.Prime 1402) (h1 : ¬ (1402 - 2).Prime) (h2 : ¬ (1402 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 1402 :=
  by exact absurd hp (by norm_num)
private theorem exists_1403 (hp : Nat.Prime 1403) (h1 : ¬ (1403 - 2).Prime) (h2 : ¬ (1403 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 1403 :=
  by exact absurd hp (by norm_num)
private theorem exists_1404 (hp : Nat.Prime 1404) (h1 : ¬ (1404 - 2).Prime) (h2 : ¬ (1404 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 1404 :=
  by exact absurd hp (by norm_num)
private theorem exists_1405 (hp : Nat.Prime 1405) (h1 : ¬ (1405 - 2).Prime) (h2 : ¬ (1405 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 1405 :=
  by exact absurd hp (by norm_num)
private theorem exists_1406 (hp : Nat.Prime 1406) (h1 : ¬ (1406 - 2).Prime) (h2 : ¬ (1406 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 1406 :=
  by exact absurd hp (by norm_num)
private theorem exists_1407 (hp : Nat.Prime 1407) (h1 : ¬ (1407 - 2).Prime) (h2 : ¬ (1407 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 1407 :=
  by exact absurd hp (by norm_num)
private theorem exists_1408 (hp : Nat.Prime 1408) (h1 : ¬ (1408 - 2).Prime) (h2 : ¬ (1408 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 1408 :=
  by exact absurd hp (by norm_num)
private theorem exists_1409 (hp : Nat.Prime 1409) (h1 : ¬ (1409 - 2).Prime) (h2 : ¬ (1409 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 1409 :=
  ⟨1367, 6, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1410 (hp : Nat.Prime 1410) (h1 : ¬ (1410 - 2).Prime) (h2 : ¬ (1410 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 1410 :=
  by exact absurd hp (by norm_num)
private theorem exists_1411 (hp : Nat.Prime 1411) (h1 : ¬ (1411 - 2).Prime) (h2 : ¬ (1411 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 1411 :=
  by exact absurd hp (by norm_num)
private theorem exists_1412 (hp : Nat.Prime 1412) (h1 : ¬ (1412 - 2).Prime) (h2 : ¬ (1412 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 1412 :=
  by exact absurd hp (by norm_num)
private theorem exists_1413 (hp : Nat.Prime 1413) (h1 : ¬ (1413 - 2).Prime) (h2 : ¬ (1413 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 1413 :=
  by exact absurd hp (by norm_num)
private theorem exists_1414 (hp : Nat.Prime 1414) (h1 : ¬ (1414 - 2).Prime) (h2 : ¬ (1414 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 1414 :=
  by exact absurd hp (by norm_num)
private theorem exists_1415 (hp : Nat.Prime 1415) (h1 : ¬ (1415 - 2).Prime) (h2 : ¬ (1415 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 1415 :=
  by exact absurd hp (by norm_num)
private theorem exists_1416 (hp : Nat.Prime 1416) (h1 : ¬ (1416 - 2).Prime) (h2 : ¬ (1416 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 1416 :=
  by exact absurd hp (by norm_num)
private theorem exists_1417 (hp : Nat.Prime 1417) (h1 : ¬ (1417 - 2).Prime) (h2 : ¬ (1417 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 1417 :=
  by exact absurd hp (by norm_num)
private theorem exists_1418 (hp : Nat.Prime 1418) (h1 : ¬ (1418 - 2).Prime) (h2 : ¬ (1418 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 1418 :=
  by exact absurd hp (by norm_num)
private theorem exists_1419 (hp : Nat.Prime 1419) (h1 : ¬ (1419 - 2).Prime) (h2 : ¬ (1419 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 1419 :=
  by exact absurd hp (by norm_num)
private theorem exists_1420 (hp : Nat.Prime 1420) (h1 : ¬ (1420 - 2).Prime) (h2 : ¬ (1420 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 1420 :=
  by exact absurd hp (by norm_num)
private theorem exists_1421 (hp : Nat.Prime 1421) (h1 : ¬ (1421 - 2).Prime) (h2 : ¬ (1421 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 1421 :=
  by exact absurd hp (by norm_num)
private theorem exists_1422 (hp : Nat.Prime 1422) (h1 : ¬ (1422 - 2).Prime) (h2 : ¬ (1422 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 1422 :=
  by exact absurd hp (by norm_num)
private theorem exists_1423 (hp : Nat.Prime 1423) (h1 : ¬ (1423 - 2).Prime) (h2 : ¬ (1423 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 1423 :=
  ⟨1381, 6, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1424 (hp : Nat.Prime 1424) (h1 : ¬ (1424 - 2).Prime) (h2 : ¬ (1424 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 1424 :=
  by exact absurd hp (by norm_num)
private theorem exists_1425 (hp : Nat.Prime 1425) (h1 : ¬ (1425 - 2).Prime) (h2 : ¬ (1425 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 1425 :=
  by exact absurd hp (by norm_num)
private theorem exists_1426 (hp : Nat.Prime 1426) (h1 : ¬ (1426 - 2).Prime) (h2 : ¬ (1426 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 1426 :=
  by exact absurd hp (by norm_num)
private theorem exists_1427 (hp : Nat.Prime 1427) (h1 : ¬ (1427 - 2).Prime) (h2 : ¬ (1427 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 1427 :=
  ⟨1217, 14, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1428 (hp : Nat.Prime 1428) (h1 : ¬ (1428 - 2).Prime) (h2 : ¬ (1428 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 1428 :=
  by exact absurd hp (by norm_num)
private theorem exists_1429 (hp : Nat.Prime 1429) (h1 : ¬ (1429 - 2).Prime) (h2 : ¬ (1429 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 1429 :=
  by exact absurd (by norm_num : Nat.Prime 1427) h1
private theorem exists_1430 (hp : Nat.Prime 1430) (h1 : ¬ (1430 - 2).Prime) (h2 : ¬ (1430 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 1430 :=
  by exact absurd hp (by norm_num)
private theorem exists_1431 (hp : Nat.Prime 1431) (h1 : ¬ (1431 - 2).Prime) (h2 : ¬ (1431 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 1431 :=
  by exact absurd hp (by norm_num)
private theorem exists_1432 (hp : Nat.Prime 1432) (h1 : ¬ (1432 - 2).Prime) (h2 : ¬ (1432 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 1432 :=
  by exact absurd hp (by norm_num)
private theorem exists_1433 (hp : Nat.Prime 1433) (h1 : ¬ (1433 - 2).Prime) (h2 : ¬ (1433 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 1433 :=
  by exact absurd (by norm_num : Nat.Prime 1427) h2
private theorem exists_1434 (hp : Nat.Prime 1434) (h1 : ¬ (1434 - 2).Prime) (h2 : ¬ (1434 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 1434 :=
  by exact absurd hp (by norm_num)
private theorem exists_1435 (hp : Nat.Prime 1435) (h1 : ¬ (1435 - 2).Prime) (h2 : ¬ (1435 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 1435 :=
  by exact absurd hp (by norm_num)
private theorem exists_1436 (hp : Nat.Prime 1436) (h1 : ¬ (1436 - 2).Prime) (h2 : ¬ (1436 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 1436 :=
  by exact absurd hp (by norm_num)
private theorem exists_1437 (hp : Nat.Prime 1437) (h1 : ¬ (1437 - 2).Prime) (h2 : ¬ (1437 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 1437 :=
  by exact absurd hp (by norm_num)
private theorem exists_1438 (hp : Nat.Prime 1438) (h1 : ¬ (1438 - 2).Prime) (h2 : ¬ (1438 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 1438 :=
  by exact absurd hp (by norm_num)
private theorem exists_1439 (hp : Nat.Prime 1439) (h1 : ¬ (1439 - 2).Prime) (h2 : ¬ (1439 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 1439 :=
  by exact absurd (by norm_num : Nat.Prime 1433) h2
private theorem exists_1440 (hp : Nat.Prime 1440) (h1 : ¬ (1440 - 2).Prime) (h2 : ¬ (1440 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 1440 :=
  by exact absurd hp (by norm_num)
private theorem exists_1441 (hp : Nat.Prime 1441) (h1 : ¬ (1441 - 2).Prime) (h2 : ¬ (1441 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 1441 :=
  by exact absurd hp (by norm_num)
private theorem exists_1442 (hp : Nat.Prime 1442) (h1 : ¬ (1442 - 2).Prime) (h2 : ¬ (1442 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 1442 :=
  by exact absurd hp (by norm_num)
private theorem exists_1443 (hp : Nat.Prime 1443) (h1 : ¬ (1443 - 2).Prime) (h2 : ¬ (1443 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 1443 :=
  by exact absurd hp (by norm_num)
private theorem exists_1444 (hp : Nat.Prime 1444) (h1 : ¬ (1444 - 2).Prime) (h2 : ¬ (1444 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 1444 :=
  by exact absurd hp (by norm_num)
private theorem exists_1445 (hp : Nat.Prime 1445) (h1 : ¬ (1445 - 2).Prime) (h2 : ¬ (1445 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 1445 :=
  by exact absurd hp (by norm_num)
private theorem exists_1446 (hp : Nat.Prime 1446) (h1 : ¬ (1446 - 2).Prime) (h2 : ¬ (1446 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 1446 :=
  by exact absurd hp (by norm_num)
private theorem exists_1447 (hp : Nat.Prime 1447) (h1 : ¬ (1447 - 2).Prime) (h2 : ¬ (1447 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 1447 :=
  ⟨1427, 4, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1448 (hp : Nat.Prime 1448) (h1 : ¬ (1448 - 2).Prime) (h2 : ¬ (1448 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 1448 :=
  by exact absurd hp (by norm_num)
private theorem exists_1449 (hp : Nat.Prime 1449) (h1 : ¬ (1449 - 2).Prime) (h2 : ¬ (1449 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 1449 :=
  by exact absurd hp (by norm_num)
private theorem exists_1450 (hp : Nat.Prime 1450) (h1 : ¬ (1450 - 2).Prime) (h2 : ¬ (1450 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 1450 :=
  by exact absurd hp (by norm_num)

private theorem block_1301_1325 (p : ℕ) (hlo : 1301 ≤ p) (hhi : p ≤ 1325) (h0 : p.Prime) (h1 : ¬ (p - 2).Prime) (h2 : ¬ (p - 6).Prime) :
    ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = p := by
  interval_cases p
  · exact exists_1301 h0 h1 h2
  · exact exists_1302 h0 h1 h2
  · exact exists_1303 h0 h1 h2
  · exact exists_1304 h0 h1 h2
  · exact exists_1305 h0 h1 h2
  · exact exists_1306 h0 h1 h2
  · exact exists_1307 h0 h1 h2
  · exact exists_1308 h0 h1 h2
  · exact exists_1309 h0 h1 h2
  · exact exists_1310 h0 h1 h2
  · exact exists_1311 h0 h1 h2
  · exact exists_1312 h0 h1 h2
  · exact exists_1313 h0 h1 h2
  · exact exists_1314 h0 h1 h2
  · exact exists_1315 h0 h1 h2
  · exact exists_1316 h0 h1 h2
  · exact exists_1317 h0 h1 h2
  · exact exists_1318 h0 h1 h2
  · exact exists_1319 h0 h1 h2
  · exact exists_1320 h0 h1 h2
  · exact exists_1321 h0 h1 h2
  · exact exists_1322 h0 h1 h2
  · exact exists_1323 h0 h1 h2
  · exact exists_1324 h0 h1 h2
  · exact exists_1325 h0 h1 h2
private theorem block_1326_1350 (p : ℕ) (hlo : 1326 ≤ p) (hhi : p ≤ 1350) (h0 : p.Prime) (h1 : ¬ (p - 2).Prime) (h2 : ¬ (p - 6).Prime) :
    ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = p := by
  interval_cases p
  · exact exists_1326 h0 h1 h2
  · exact exists_1327 h0 h1 h2
  · exact exists_1328 h0 h1 h2
  · exact exists_1329 h0 h1 h2
  · exact exists_1330 h0 h1 h2
  · exact exists_1331 h0 h1 h2
  · exact exists_1332 h0 h1 h2
  · exact exists_1333 h0 h1 h2
  · exact exists_1334 h0 h1 h2
  · exact exists_1335 h0 h1 h2
  · exact exists_1336 h0 h1 h2
  · exact exists_1337 h0 h1 h2
  · exact exists_1338 h0 h1 h2
  · exact exists_1339 h0 h1 h2
  · exact exists_1340 h0 h1 h2
  · exact exists_1341 h0 h1 h2
  · exact exists_1342 h0 h1 h2
  · exact exists_1343 h0 h1 h2
  · exact exists_1344 h0 h1 h2
  · exact exists_1345 h0 h1 h2
  · exact exists_1346 h0 h1 h2
  · exact exists_1347 h0 h1 h2
  · exact exists_1348 h0 h1 h2
  · exact exists_1349 h0 h1 h2
  · exact exists_1350 h0 h1 h2
private theorem block_1351_1375 (p : ℕ) (hlo : 1351 ≤ p) (hhi : p ≤ 1375) (h0 : p.Prime) (h1 : ¬ (p - 2).Prime) (h2 : ¬ (p - 6).Prime) :
    ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = p := by
  interval_cases p
  · exact exists_1351 h0 h1 h2
  · exact exists_1352 h0 h1 h2
  · exact exists_1353 h0 h1 h2
  · exact exists_1354 h0 h1 h2
  · exact exists_1355 h0 h1 h2
  · exact exists_1356 h0 h1 h2
  · exact exists_1357 h0 h1 h2
  · exact exists_1358 h0 h1 h2
  · exact exists_1359 h0 h1 h2
  · exact exists_1360 h0 h1 h2
  · exact exists_1361 h0 h1 h2
  · exact exists_1362 h0 h1 h2
  · exact exists_1363 h0 h1 h2
  · exact exists_1364 h0 h1 h2
  · exact exists_1365 h0 h1 h2
  · exact exists_1366 h0 h1 h2
  · exact exists_1367 h0 h1 h2
  · exact exists_1368 h0 h1 h2
  · exact exists_1369 h0 h1 h2
  · exact exists_1370 h0 h1 h2
  · exact exists_1371 h0 h1 h2
  · exact exists_1372 h0 h1 h2
  · exact exists_1373 h0 h1 h2
  · exact exists_1374 h0 h1 h2
  · exact exists_1375 h0 h1 h2
private theorem block_1376_1400 (p : ℕ) (hlo : 1376 ≤ p) (hhi : p ≤ 1400) (h0 : p.Prime) (h1 : ¬ (p - 2).Prime) (h2 : ¬ (p - 6).Prime) :
    ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = p := by
  interval_cases p
  · exact exists_1376 h0 h1 h2
  · exact exists_1377 h0 h1 h2
  · exact exists_1378 h0 h1 h2
  · exact exists_1379 h0 h1 h2
  · exact exists_1380 h0 h1 h2
  · exact exists_1381 h0 h1 h2
  · exact exists_1382 h0 h1 h2
  · exact exists_1383 h0 h1 h2
  · exact exists_1384 h0 h1 h2
  · exact exists_1385 h0 h1 h2
  · exact exists_1386 h0 h1 h2
  · exact exists_1387 h0 h1 h2
  · exact exists_1388 h0 h1 h2
  · exact exists_1389 h0 h1 h2
  · exact exists_1390 h0 h1 h2
  · exact exists_1391 h0 h1 h2
  · exact exists_1392 h0 h1 h2
  · exact exists_1393 h0 h1 h2
  · exact exists_1394 h0 h1 h2
  · exact exists_1395 h0 h1 h2
  · exact exists_1396 h0 h1 h2
  · exact exists_1397 h0 h1 h2
  · exact exists_1398 h0 h1 h2
  · exact exists_1399 h0 h1 h2
  · exact exists_1400 h0 h1 h2
private theorem block_1401_1425 (p : ℕ) (hlo : 1401 ≤ p) (hhi : p ≤ 1425) (h0 : p.Prime) (h1 : ¬ (p - 2).Prime) (h2 : ¬ (p - 6).Prime) :
    ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = p := by
  interval_cases p
  · exact exists_1401 h0 h1 h2
  · exact exists_1402 h0 h1 h2
  · exact exists_1403 h0 h1 h2
  · exact exists_1404 h0 h1 h2
  · exact exists_1405 h0 h1 h2
  · exact exists_1406 h0 h1 h2
  · exact exists_1407 h0 h1 h2
  · exact exists_1408 h0 h1 h2
  · exact exists_1409 h0 h1 h2
  · exact exists_1410 h0 h1 h2
  · exact exists_1411 h0 h1 h2
  · exact exists_1412 h0 h1 h2
  · exact exists_1413 h0 h1 h2
  · exact exists_1414 h0 h1 h2
  · exact exists_1415 h0 h1 h2
  · exact exists_1416 h0 h1 h2
  · exact exists_1417 h0 h1 h2
  · exact exists_1418 h0 h1 h2
  · exact exists_1419 h0 h1 h2
  · exact exists_1420 h0 h1 h2
  · exact exists_1421 h0 h1 h2
  · exact exists_1422 h0 h1 h2
  · exact exists_1423 h0 h1 h2
  · exact exists_1424 h0 h1 h2
  · exact exists_1425 h0 h1 h2
private theorem block_1426_1450 (p : ℕ) (hlo : 1426 ≤ p) (hhi : p ≤ 1450) (h0 : p.Prime) (h1 : ¬ (p - 2).Prime) (h2 : ¬ (p - 6).Prime) :
    ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = p := by
  interval_cases p
  · exact exists_1426 h0 h1 h2
  · exact exists_1427 h0 h1 h2
  · exact exists_1428 h0 h1 h2
  · exact exists_1429 h0 h1 h2
  · exact exists_1430 h0 h1 h2
  · exact exists_1431 h0 h1 h2
  · exact exists_1432 h0 h1 h2
  · exact exists_1433 h0 h1 h2
  · exact exists_1434 h0 h1 h2
  · exact exists_1435 h0 h1 h2
  · exact exists_1436 h0 h1 h2
  · exact exists_1437 h0 h1 h2
  · exact exists_1438 h0 h1 h2
  · exact exists_1439 h0 h1 h2
  · exact exists_1440 h0 h1 h2
  · exact exists_1441 h0 h1 h2
  · exact exists_1442 h0 h1 h2
  · exact exists_1443 h0 h1 h2
  · exact exists_1444 h0 h1 h2
  · exact exists_1445 h0 h1 h2
  · exact exists_1446 h0 h1 h2
  · exact exists_1447 h0 h1 h2
  · exact exists_1448 h0 h1 h2
  · exact exists_1449 h0 h1 h2
  · exact exists_1450 h0 h1 h2

private theorem of_range (p : ℕ) (hlo : 1301 ≤ p) (hN : p ≤ 1450) (h0 : p.Prime) (h1 : ¬ (p - 2).Prime) (h2 : ¬ (p - 6).Prime) :
    ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = p := by
  rcases Nat.lt_or_ge p 1326 with h1326 | h1326
  · exact block_1301_1325 p hlo (Nat.lt_succ_iff.mp h1326) h0 h1 h2
  rcases Nat.lt_or_ge p 1351 with h1351 | h1351
  · exact block_1326_1350 p h1326 (Nat.lt_succ_iff.mp h1351) h0 h1 h2
  rcases Nat.lt_or_ge p 1376 with h1376 | h1376
  · exact block_1351_1375 p h1351 (Nat.lt_succ_iff.mp h1376) h0 h1 h2
  rcases Nat.lt_or_ge p 1401 with h1401 | h1401
  · exact block_1376_1400 p h1376 (Nat.lt_succ_iff.mp h1401) h0 h1 h2
  rcases Nat.lt_or_ge p 1426 with h1426 | h1426
  · exact block_1401_1425 p h1401 (Nat.lt_succ_iff.mp h1426) h0 h1 h2
  exact block_1426_1450 p h1426 hN h0 h1 h2

def H1 : Prop := ∀ p : ℕ, 1300 < p → p ≤ 1450 → p.Prime → ¬ (p - 2).Prime → ¬ (p - 6).Prime → ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = p

def H2 : Prop := ∀ p : ℕ, 1450 < p → p.Prime → ¬ (p - 2).Prime → ¬ (p - 6).Prime → ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = p

theorem H1_holds : H1 := by
  intro p hlo hhi h0 h1 h2
  have hl : 1301 ≤ p := by omega
  exact of_range p hl hhi h0 h1 h2

theorem main : H1 → H2 → OMA.R_oeis_a144590_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 p hlo a0 a1 a2
  by_cases hle : p ≤ 1450
  · exact h1 p hlo hle a0 a1 a2
  · exact h2 p (by omega) a0 a1 a2

end OMA.R_oeis_a144590_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

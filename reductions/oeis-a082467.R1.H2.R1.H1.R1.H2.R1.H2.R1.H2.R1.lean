import OMAReductions.R_oeis_a082467_R1_H2_R1_H1_R1_H2_R1_H2_R1
import Mathlib

/-! Threshold split for H2 of oeis-a082467.R1.H2.R1.H1.R1.H2.R1.H2.R1 at n = 1473 (cases in [1324, 1473]). -/

namespace OMA.R_oeis_a082467_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1

private theorem exists_1324 (h1 : ¬ Nat.Prime 1324) (h2 : ¬ Nat.Prime (2 * 1324 - 3)) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 2 * 1324 :=
  ⟨31, 2617, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1325 (h1 : ¬ Nat.Prime 1325) (h2 : ¬ Nat.Prime (2 * 1325 - 3)) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 2 * 1325 :=
  ⟨3, 2647, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1326 (h1 : ¬ Nat.Prime 1326) (h2 : ¬ Nat.Prime (2 * 1326 - 3)) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 2 * 1326 :=
  ⟨5, 2647, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1327 (h1 : ¬ Nat.Prime 1327) (h2 : ¬ Nat.Prime (2 * 1327 - 3)) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 2 * 1327 :=
  ⟨7, 2647, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1328 (h1 : ¬ Nat.Prime 1328) (h2 : ¬ Nat.Prime (2 * 1328 - 3)) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 2 * 1328 :=
  ⟨23, 2633, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1329 (h1 : ¬ Nat.Prime 1329) (h2 : ¬ Nat.Prime (2 * 1329 - 3)) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 2 * 1329 :=
  ⟨11, 2647, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1330 (h1 : ¬ Nat.Prime 1330) (h2 : ¬ Nat.Prime (2 * 1330 - 3)) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 2 * 1330 :=
  ⟨3, 2657, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1331 (h1 : ¬ Nat.Prime 1331) (h2 : ¬ Nat.Prime (2 * 1331 - 3)) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 2 * 1331 :=
  ⟨3, 2659, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1332 (h1 : ¬ Nat.Prime 1332) (h2 : ¬ Nat.Prime (2 * 1332 - 3)) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 2 * 1332 :=
  ⟨5, 2659, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1333 (h1 : ¬ Nat.Prime 1333) (h2 : ¬ Nat.Prime (2 * 1333 - 3)) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 2 * 1333 :=
  ⟨3, 2663, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1334 (h1 : ¬ Nat.Prime 1334) (h2 : ¬ Nat.Prime (2 * 1334 - 3)) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 2 * 1334 :=
  ⟨5, 2663, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1335 (h1 : ¬ Nat.Prime 1335) (h2 : ¬ Nat.Prime (2 * 1335 - 3)) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 2 * 1335 :=
  ⟨7, 2663, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1336 (h1 : ¬ Nat.Prime 1336) (h2 : ¬ Nat.Prime (2 * 1336 - 3)) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 2 * 1336 :=
  ⟨13, 2659, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1337 (h1 : ¬ Nat.Prime 1337) (h2 : ¬ Nat.Prime (2 * 1337 - 3)) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 2 * 1337 :=
  ⟨3, 2671, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1338 (h1 : ¬ Nat.Prime 1338) (h2 : ¬ Nat.Prime (2 * 1338 - 3)) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 2 * 1338 :=
  ⟨5, 2671, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1339 (h1 : ¬ Nat.Prime 1339) (h2 : ¬ Nat.Prime (2 * 1339 - 3)) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 2 * 1339 :=
  ⟨7, 2671, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1340 (h1 : ¬ Nat.Prime 1340) (h2 : ¬ Nat.Prime (2 * 1340 - 3)) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 2 * 1340 :=
  ⟨3, 2677, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1341 (h1 : ¬ Nat.Prime 1341) (h2 : ¬ Nat.Prime (2 * 1341 - 3)) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 2 * 1341 :=
  ⟨5, 2677, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1342 (h1 : ¬ Nat.Prime 1342) (h2 : ¬ Nat.Prime (2 * 1342 - 3)) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 2 * 1342 :=
  ⟨7, 2677, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1343 (h1 : ¬ Nat.Prime 1343) (h2 : ¬ Nat.Prime (2 * 1343 - 3)) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 2 * 1343 :=
  ⟨3, 2683, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1344 (h1 : ¬ Nat.Prime 1344) (h2 : ¬ Nat.Prime (2 * 1344 - 3)) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 2 * 1344 :=
  ⟨5, 2683, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1345 (h1 : ¬ Nat.Prime 1345) (h2 : ¬ Nat.Prime (2 * 1345 - 3)) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 2 * 1345 :=
  ⟨3, 2687, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1346 (h1 : ¬ Nat.Prime 1346) (h2 : ¬ Nat.Prime (2 * 1346 - 3)) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 2 * 1346 :=
  ⟨3, 2689, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1347 (h1 : ¬ Nat.Prime 1347) (h2 : ¬ Nat.Prime (2 * 1347 - 3)) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 2 * 1347 :=
  ⟨5, 2689, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1348 (h1 : ¬ Nat.Prime 1348) (h2 : ¬ Nat.Prime (2 * 1348 - 3)) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 2 * 1348 :=
  ⟨3, 2693, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1349 (h1 : ¬ Nat.Prime 1349) (h2 : ¬ Nat.Prime (2 * 1349 - 3)) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 2 * 1349 :=
  ⟨5, 2693, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1350 (h1 : ¬ Nat.Prime 1350) (h2 : ¬ Nat.Prime (2 * 1350 - 3)) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 2 * 1350 :=
  ⟨7, 2693, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1351 (h1 : ¬ Nat.Prime 1351) (h2 : ¬ Nat.Prime (2 * 1351 - 3)) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 2 * 1351 :=
  ⟨3, 2699, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1352 (h1 : ¬ Nat.Prime 1352) (h2 : ¬ Nat.Prime (2 * 1352 - 3)) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 2 * 1352 :=
  ⟨5, 2699, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1353 (h1 : ¬ Nat.Prime 1353) (h2 : ¬ Nat.Prime (2 * 1353 - 3)) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 2 * 1353 :=
  ⟨7, 2699, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1354 (h1 : ¬ Nat.Prime 1354) (h2 : ¬ Nat.Prime (2 * 1354 - 3)) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 2 * 1354 :=
  ⟨19, 2689, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1355 (h1 : ¬ Nat.Prime 1355) (h2 : ¬ Nat.Prime (2 * 1355 - 3)) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 2 * 1355 :=
  ⟨3, 2707, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1356 (h1 : ¬ Nat.Prime 1356) (h2 : ¬ Nat.Prime (2 * 1356 - 3)) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 2 * 1356 :=
  ⟨5, 2707, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1357 (h1 : ¬ Nat.Prime 1357) (h2 : ¬ Nat.Prime (2 * 1357 - 3)) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 2 * 1357 :=
  ⟨3, 2711, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1358 (h1 : ¬ Nat.Prime 1358) (h2 : ¬ Nat.Prime (2 * 1358 - 3)) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 2 * 1358 :=
  ⟨3, 2713, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1359 (h1 : ¬ Nat.Prime 1359) (h2 : ¬ Nat.Prime (2 * 1359 - 3)) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 2 * 1359 :=
  ⟨5, 2713, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1360 (h1 : ¬ Nat.Prime 1360) (h2 : ¬ Nat.Prime (2 * 1360 - 3)) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 2 * 1360 :=
  ⟨7, 2713, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1361 (h1 : ¬ Nat.Prime 1361) (h2 : ¬ Nat.Prime (2 * 1361 - 3)) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 2 * 1361 :=
  ⟨3, 2719, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1362 (h1 : ¬ Nat.Prime 1362) (h2 : ¬ Nat.Prime (2 * 1362 - 3)) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 2 * 1362 :=
  ⟨5, 2719, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1363 (h1 : ¬ Nat.Prime 1363) (h2 : ¬ Nat.Prime (2 * 1363 - 3)) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 2 * 1363 :=
  ⟨7, 2719, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1364 (h1 : ¬ Nat.Prime 1364) (h2 : ¬ Nat.Prime (2 * 1364 - 3)) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 2 * 1364 :=
  ⟨17, 2711, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1365 (h1 : ¬ Nat.Prime 1365) (h2 : ¬ Nat.Prime (2 * 1365 - 3)) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 2 * 1365 :=
  ⟨11, 2719, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1366 (h1 : ¬ Nat.Prime 1366) (h2 : ¬ Nat.Prime (2 * 1366 - 3)) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 2 * 1366 :=
  ⟨3, 2729, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1367 (h1 : ¬ Nat.Prime 1367) (h2 : ¬ Nat.Prime (2 * 1367 - 3)) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 2 * 1367 :=
  ⟨3, 2731, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1368 (h1 : ¬ Nat.Prime 1368) (h2 : ¬ Nat.Prime (2 * 1368 - 3)) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 2 * 1368 :=
  ⟨5, 2731, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1369 (h1 : ¬ Nat.Prime 1369) (h2 : ¬ Nat.Prime (2 * 1369 - 3)) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 2 * 1369 :=
  ⟨7, 2731, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1370 (h1 : ¬ Nat.Prime 1370) (h2 : ¬ Nat.Prime (2 * 1370 - 3)) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 2 * 1370 :=
  ⟨11, 2729, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1371 (h1 : ¬ Nat.Prime 1371) (h2 : ¬ Nat.Prime (2 * 1371 - 3)) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 2 * 1371 :=
  ⟨11, 2731, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1372 (h1 : ¬ Nat.Prime 1372) (h2 : ¬ Nat.Prime (2 * 1372 - 3)) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 2 * 1372 :=
  ⟨3, 2741, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1373 (h1 : ¬ Nat.Prime 1373) (h2 : ¬ Nat.Prime (2 * 1373 - 3)) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 2 * 1373 :=
  ⟨5, 2741, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1374 (h1 : ¬ Nat.Prime 1374) (h2 : ¬ Nat.Prime (2 * 1374 - 3)) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 2 * 1374 :=
  ⟨7, 2741, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1375 (h1 : ¬ Nat.Prime 1375) (h2 : ¬ Nat.Prime (2 * 1375 - 3)) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 2 * 1375 :=
  ⟨19, 2731, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1376 (h1 : ¬ Nat.Prime 1376) (h2 : ¬ Nat.Prime (2 * 1376 - 3)) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 2 * 1376 :=
  ⟨3, 2749, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1377 (h1 : ¬ Nat.Prime 1377) (h2 : ¬ Nat.Prime (2 * 1377 - 3)) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 2 * 1377 :=
  ⟨5, 2749, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1378 (h1 : ¬ Nat.Prime 1378) (h2 : ¬ Nat.Prime (2 * 1378 - 3)) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 2 * 1378 :=
  ⟨3, 2753, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1379 (h1 : ¬ Nat.Prime 1379) (h2 : ¬ Nat.Prime (2 * 1379 - 3)) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 2 * 1379 :=
  ⟨5, 2753, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1380 (h1 : ¬ Nat.Prime 1380) (h2 : ¬ Nat.Prime (2 * 1380 - 3)) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 2 * 1380 :=
  ⟨7, 2753, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1381 (h1 : ¬ Nat.Prime 1381) (h2 : ¬ Nat.Prime (2 * 1381 - 3)) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 2 * 1381 :=
  ⟨13, 2749, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1382 (h1 : ¬ Nat.Prime 1382) (h2 : ¬ Nat.Prime (2 * 1382 - 3)) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 2 * 1382 :=
  ⟨11, 2753, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1383 (h1 : ¬ Nat.Prime 1383) (h2 : ¬ Nat.Prime (2 * 1383 - 3)) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 2 * 1383 :=
  ⟨13, 2753, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1384 (h1 : ¬ Nat.Prime 1384) (h2 : ¬ Nat.Prime (2 * 1384 - 3)) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 2 * 1384 :=
  ⟨19, 2749, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1385 (h1 : ¬ Nat.Prime 1385) (h2 : ¬ Nat.Prime (2 * 1385 - 3)) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 2 * 1385 :=
  ⟨3, 2767, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1386 (h1 : ¬ Nat.Prime 1386) (h2 : ¬ Nat.Prime (2 * 1386 - 3)) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 2 * 1386 :=
  ⟨5, 2767, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1387 (h1 : ¬ Nat.Prime 1387) (h2 : ¬ Nat.Prime (2 * 1387 - 3)) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 2 * 1387 :=
  ⟨7, 2767, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1388 (h1 : ¬ Nat.Prime 1388) (h2 : ¬ Nat.Prime (2 * 1388 - 3)) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 2 * 1388 :=
  ⟨23, 2753, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1389 (h1 : ¬ Nat.Prime 1389) (h2 : ¬ Nat.Prime (2 * 1389 - 3)) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 2 * 1389 :=
  ⟨11, 2767, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1390 (h1 : ¬ Nat.Prime 1390) (h2 : ¬ Nat.Prime (2 * 1390 - 3)) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 2 * 1390 :=
  ⟨3, 2777, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1391 (h1 : ¬ Nat.Prime 1391) (h2 : ¬ Nat.Prime (2 * 1391 - 3)) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 2 * 1391 :=
  ⟨5, 2777, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1392 (h1 : ¬ Nat.Prime 1392) (h2 : ¬ Nat.Prime (2 * 1392 - 3)) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 2 * 1392 :=
  ⟨7, 2777, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1393 (h1 : ¬ Nat.Prime 1393) (h2 : ¬ Nat.Prime (2 * 1393 - 3)) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 2 * 1393 :=
  ⟨19, 2767, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1394 (h1 : ¬ Nat.Prime 1394) (h2 : ¬ Nat.Prime (2 * 1394 - 3)) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 2 * 1394 :=
  ⟨11, 2777, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1395 (h1 : ¬ Nat.Prime 1395) (h2 : ¬ Nat.Prime (2 * 1395 - 3)) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 2 * 1395 :=
  ⟨13, 2777, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1396 (h1 : ¬ Nat.Prime 1396) (h2 : ¬ Nat.Prime (2 * 1396 - 3)) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 2 * 1396 :=
  ⟨3, 2789, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1397 (h1 : ¬ Nat.Prime 1397) (h2 : ¬ Nat.Prime (2 * 1397 - 3)) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 2 * 1397 :=
  ⟨3, 2791, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1398 (h1 : ¬ Nat.Prime 1398) (h2 : ¬ Nat.Prime (2 * 1398 - 3)) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 2 * 1398 :=
  ⟨5, 2791, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1399 (h1 : ¬ Nat.Prime 1399) (h2 : ¬ Nat.Prime (2 * 1399 - 3)) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 2 * 1399 :=
  ⟨7, 2791, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1400 (h1 : ¬ Nat.Prime 1400) (h2 : ¬ Nat.Prime (2 * 1400 - 3)) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 2 * 1400 :=
  ⟨3, 2797, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1401 (h1 : ¬ Nat.Prime 1401) (h2 : ¬ Nat.Prime (2 * 1401 - 3)) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 2 * 1401 :=
  ⟨5, 2797, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1402 (h1 : ¬ Nat.Prime 1402) (h2 : ¬ Nat.Prime (2 * 1402 - 3)) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 2 * 1402 :=
  ⟨3, 2801, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1403 (h1 : ¬ Nat.Prime 1403) (h2 : ¬ Nat.Prime (2 * 1403 - 3)) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 2 * 1403 :=
  ⟨3, 2803, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1404 (h1 : ¬ Nat.Prime 1404) (h2 : ¬ Nat.Prime (2 * 1404 - 3)) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 2 * 1404 :=
  ⟨5, 2803, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1405 (h1 : ¬ Nat.Prime 1405) (h2 : ¬ Nat.Prime (2 * 1405 - 3)) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 2 * 1405 :=
  ⟨7, 2803, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1406 (h1 : ¬ Nat.Prime 1406) (h2 : ¬ Nat.Prime (2 * 1406 - 3)) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 2 * 1406 :=
  ⟨11, 2801, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1407 (h1 : ¬ Nat.Prime 1407) (h2 : ¬ Nat.Prime (2 * 1407 - 3)) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 2 * 1407 :=
  ⟨11, 2803, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1408 (h1 : ¬ Nat.Prime 1408) (h2 : ¬ Nat.Prime (2 * 1408 - 3)) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 2 * 1408 :=
  ⟨13, 2803, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1409 (h1 : ¬ Nat.Prime 1409) (h2 : ¬ Nat.Prime (2 * 1409 - 3)) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 2 * 1409 :=
  ⟨17, 2801, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1410 (h1 : ¬ Nat.Prime 1410) (h2 : ¬ Nat.Prime (2 * 1410 - 3)) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 2 * 1410 :=
  ⟨17, 2803, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1411 (h1 : ¬ Nat.Prime 1411) (h2 : ¬ Nat.Prime (2 * 1411 - 3)) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 2 * 1411 :=
  ⟨3, 2819, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1412 (h1 : ¬ Nat.Prime 1412) (h2 : ¬ Nat.Prime (2 * 1412 - 3)) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 2 * 1412 :=
  ⟨5, 2819, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1413 (h1 : ¬ Nat.Prime 1413) (h2 : ¬ Nat.Prime (2 * 1413 - 3)) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 2 * 1413 :=
  ⟨7, 2819, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1414 (h1 : ¬ Nat.Prime 1414) (h2 : ¬ Nat.Prime (2 * 1414 - 3)) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 2 * 1414 :=
  ⟨31, 2797, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1415 (h1 : ¬ Nat.Prime 1415) (h2 : ¬ Nat.Prime (2 * 1415 - 3)) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 2 * 1415 :=
  ⟨11, 2819, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1416 (h1 : ¬ Nat.Prime 1416) (h2 : ¬ Nat.Prime (2 * 1416 - 3)) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 2 * 1416 :=
  ⟨13, 2819, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1417 (h1 : ¬ Nat.Prime 1417) (h2 : ¬ Nat.Prime (2 * 1417 - 3)) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 2 * 1417 :=
  ⟨31, 2803, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1418 (h1 : ¬ Nat.Prime 1418) (h2 : ¬ Nat.Prime (2 * 1418 - 3)) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 2 * 1418 :=
  ⟨3, 2833, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1419 (h1 : ¬ Nat.Prime 1419) (h2 : ¬ Nat.Prime (2 * 1419 - 3)) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 2 * 1419 :=
  ⟨5, 2833, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1420 (h1 : ¬ Nat.Prime 1420) (h2 : ¬ Nat.Prime (2 * 1420 - 3)) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 2 * 1420 :=
  ⟨3, 2837, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1421 (h1 : ¬ Nat.Prime 1421) (h2 : ¬ Nat.Prime (2 * 1421 - 3)) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 2 * 1421 :=
  ⟨5, 2837, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1422 (h1 : ¬ Nat.Prime 1422) (h2 : ¬ Nat.Prime (2 * 1422 - 3)) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 2 * 1422 :=
  ⟨7, 2837, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1423 (h1 : ¬ Nat.Prime 1423) (h2 : ¬ Nat.Prime (2 * 1423 - 3)) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 2 * 1423 :=
  ⟨3, 2843, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1424 (h1 : ¬ Nat.Prime 1424) (h2 : ¬ Nat.Prime (2 * 1424 - 3)) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 2 * 1424 :=
  ⟨5, 2843, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1425 (h1 : ¬ Nat.Prime 1425) (h2 : ¬ Nat.Prime (2 * 1425 - 3)) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 2 * 1425 :=
  ⟨7, 2843, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1426 (h1 : ¬ Nat.Prime 1426) (h2 : ¬ Nat.Prime (2 * 1426 - 3)) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 2 * 1426 :=
  ⟨19, 2833, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1427 (h1 : ¬ Nat.Prime 1427) (h2 : ¬ Nat.Prime (2 * 1427 - 3)) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 2 * 1427 :=
  ⟨3, 2851, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1428 (h1 : ¬ Nat.Prime 1428) (h2 : ¬ Nat.Prime (2 * 1428 - 3)) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 2 * 1428 :=
  ⟨5, 2851, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1429 (h1 : ¬ Nat.Prime 1429) (h2 : ¬ Nat.Prime (2 * 1429 - 3)) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 2 * 1429 :=
  ⟨7, 2851, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1430 (h1 : ¬ Nat.Prime 1430) (h2 : ¬ Nat.Prime (2 * 1430 - 3)) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 2 * 1430 :=
  ⟨3, 2857, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1431 (h1 : ¬ Nat.Prime 1431) (h2 : ¬ Nat.Prime (2 * 1431 - 3)) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 2 * 1431 :=
  ⟨5, 2857, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1432 (h1 : ¬ Nat.Prime 1432) (h2 : ¬ Nat.Prime (2 * 1432 - 3)) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 2 * 1432 :=
  ⟨3, 2861, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1433 (h1 : ¬ Nat.Prime 1433) (h2 : ¬ Nat.Prime (2 * 1433 - 3)) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 2 * 1433 :=
  ⟨5, 2861, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1434 (h1 : ¬ Nat.Prime 1434) (h2 : ¬ Nat.Prime (2 * 1434 - 3)) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 2 * 1434 :=
  ⟨7, 2861, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1435 (h1 : ¬ Nat.Prime 1435) (h2 : ¬ Nat.Prime (2 * 1435 - 3)) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 2 * 1435 :=
  ⟨13, 2857, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1436 (h1 : ¬ Nat.Prime 1436) (h2 : ¬ Nat.Prime (2 * 1436 - 3)) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 2 * 1436 :=
  ⟨11, 2861, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1437 (h1 : ¬ Nat.Prime 1437) (h2 : ¬ Nat.Prime (2 * 1437 - 3)) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 2 * 1437 :=
  ⟨13, 2861, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1438 (h1 : ¬ Nat.Prime 1438) (h2 : ¬ Nat.Prime (2 * 1438 - 3)) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 2 * 1438 :=
  ⟨19, 2857, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1439 (h1 : ¬ Nat.Prime 1439) (h2 : ¬ Nat.Prime (2 * 1439 - 3)) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 2 * 1439 :=
  ⟨17, 2861, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1440 (h1 : ¬ Nat.Prime 1440) (h2 : ¬ Nat.Prime (2 * 1440 - 3)) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 2 * 1440 :=
  ⟨19, 2861, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1441 (h1 : ¬ Nat.Prime 1441) (h2 : ¬ Nat.Prime (2 * 1441 - 3)) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 2 * 1441 :=
  ⟨3, 2879, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1442 (h1 : ¬ Nat.Prime 1442) (h2 : ¬ Nat.Prime (2 * 1442 - 3)) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 2 * 1442 :=
  ⟨5, 2879, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1443 (h1 : ¬ Nat.Prime 1443) (h2 : ¬ Nat.Prime (2 * 1443 - 3)) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 2 * 1443 :=
  ⟨7, 2879, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1444 (h1 : ¬ Nat.Prime 1444) (h2 : ¬ Nat.Prime (2 * 1444 - 3)) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 2 * 1444 :=
  ⟨31, 2857, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1445 (h1 : ¬ Nat.Prime 1445) (h2 : ¬ Nat.Prime (2 * 1445 - 3)) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 2 * 1445 :=
  ⟨3, 2887, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1446 (h1 : ¬ Nat.Prime 1446) (h2 : ¬ Nat.Prime (2 * 1446 - 3)) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 2 * 1446 :=
  ⟨5, 2887, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1447 (h1 : ¬ Nat.Prime 1447) (h2 : ¬ Nat.Prime (2 * 1447 - 3)) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 2 * 1447 :=
  ⟨7, 2887, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1448 (h1 : ¬ Nat.Prime 1448) (h2 : ¬ Nat.Prime (2 * 1448 - 3)) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 2 * 1448 :=
  ⟨17, 2879, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1449 (h1 : ¬ Nat.Prime 1449) (h2 : ¬ Nat.Prime (2 * 1449 - 3)) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 2 * 1449 :=
  ⟨11, 2887, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1450 (h1 : ¬ Nat.Prime 1450) (h2 : ¬ Nat.Prime (2 * 1450 - 3)) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 2 * 1450 :=
  ⟨3, 2897, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1451 (h1 : ¬ Nat.Prime 1451) (h2 : ¬ Nat.Prime (2 * 1451 - 3)) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 2 * 1451 :=
  ⟨5, 2897, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1452 (h1 : ¬ Nat.Prime 1452) (h2 : ¬ Nat.Prime (2 * 1452 - 3)) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 2 * 1452 :=
  ⟨7, 2897, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1453 (h1 : ¬ Nat.Prime 1453) (h2 : ¬ Nat.Prime (2 * 1453 - 3)) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 2 * 1453 :=
  ⟨3, 2903, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1454 (h1 : ¬ Nat.Prime 1454) (h2 : ¬ Nat.Prime (2 * 1454 - 3)) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 2 * 1454 :=
  ⟨5, 2903, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1455 (h1 : ¬ Nat.Prime 1455) (h2 : ¬ Nat.Prime (2 * 1455 - 3)) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 2 * 1455 :=
  ⟨7, 2903, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1456 (h1 : ¬ Nat.Prime 1456) (h2 : ¬ Nat.Prime (2 * 1456 - 3)) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 2 * 1456 :=
  ⟨3, 2909, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1457 (h1 : ¬ Nat.Prime 1457) (h2 : ¬ Nat.Prime (2 * 1457 - 3)) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 2 * 1457 :=
  ⟨5, 2909, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1458 (h1 : ¬ Nat.Prime 1458) (h2 : ¬ Nat.Prime (2 * 1458 - 3)) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 2 * 1458 :=
  ⟨7, 2909, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1459 (h1 : ¬ Nat.Prime 1459) (h2 : ¬ Nat.Prime (2 * 1459 - 3)) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 2 * 1459 :=
  ⟨31, 2887, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1460 (h1 : ¬ Nat.Prime 1460) (h2 : ¬ Nat.Prime (2 * 1460 - 3)) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 2 * 1460 :=
  ⟨3, 2917, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1461 (h1 : ¬ Nat.Prime 1461) (h2 : ¬ Nat.Prime (2 * 1461 - 3)) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 2 * 1461 :=
  ⟨5, 2917, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1462 (h1 : ¬ Nat.Prime 1462) (h2 : ¬ Nat.Prime (2 * 1462 - 3)) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 2 * 1462 :=
  ⟨7, 2917, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1463 (h1 : ¬ Nat.Prime 1463) (h2 : ¬ Nat.Prime (2 * 1463 - 3)) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 2 * 1463 :=
  ⟨17, 2909, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1464 (h1 : ¬ Nat.Prime 1464) (h2 : ¬ Nat.Prime (2 * 1464 - 3)) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 2 * 1464 :=
  ⟨11, 2917, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1465 (h1 : ¬ Nat.Prime 1465) (h2 : ¬ Nat.Prime (2 * 1465 - 3)) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 2 * 1465 :=
  ⟨3, 2927, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1466 (h1 : ¬ Nat.Prime 1466) (h2 : ¬ Nat.Prime (2 * 1466 - 3)) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 2 * 1466 :=
  ⟨5, 2927, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1467 (h1 : ¬ Nat.Prime 1467) (h2 : ¬ Nat.Prime (2 * 1467 - 3)) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 2 * 1467 :=
  ⟨7, 2927, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1468 (h1 : ¬ Nat.Prime 1468) (h2 : ¬ Nat.Prime (2 * 1468 - 3)) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 2 * 1468 :=
  ⟨19, 2917, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1469 (h1 : ¬ Nat.Prime 1469) (h2 : ¬ Nat.Prime (2 * 1469 - 3)) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 2 * 1469 :=
  ⟨11, 2927, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1470 (h1 : ¬ Nat.Prime 1470) (h2 : ¬ Nat.Prime (2 * 1470 - 3)) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 2 * 1470 :=
  ⟨13, 2927, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1471 (h1 : ¬ Nat.Prime 1471) (h2 : ¬ Nat.Prime (2 * 1471 - 3)) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 2 * 1471 :=
  ⟨3, 2939, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1472 (h1 : ¬ Nat.Prime 1472) (h2 : ¬ Nat.Prime (2 * 1472 - 3)) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 2 * 1472 :=
  ⟨5, 2939, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1473 (h1 : ¬ Nat.Prime 1473) (h2 : ¬ Nat.Prime (2 * 1473 - 3)) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 2 * 1473 :=
  ⟨7, 2939, by norm_num, by norm_num, by norm_num⟩

private theorem block_1324_1348 (n : ℕ) (hlo : 1324 ≤ n) (hhi : n ≤ 1348) (h0 : ¬ Nat.Prime n) (h1 : ¬ Nat.Prime (2 * n - 3)) :
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 2 * n := by
  interval_cases n
  · exact exists_1324 h0 h1
  · exact exists_1325 h0 h1
  · exact exists_1326 h0 h1
  · exact exists_1327 h0 h1
  · exact exists_1328 h0 h1
  · exact exists_1329 h0 h1
  · exact exists_1330 h0 h1
  · exact exists_1331 h0 h1
  · exact exists_1332 h0 h1
  · exact exists_1333 h0 h1
  · exact exists_1334 h0 h1
  · exact exists_1335 h0 h1
  · exact exists_1336 h0 h1
  · exact exists_1337 h0 h1
  · exact exists_1338 h0 h1
  · exact exists_1339 h0 h1
  · exact exists_1340 h0 h1
  · exact exists_1341 h0 h1
  · exact exists_1342 h0 h1
  · exact exists_1343 h0 h1
  · exact exists_1344 h0 h1
  · exact exists_1345 h0 h1
  · exact exists_1346 h0 h1
  · exact exists_1347 h0 h1
  · exact exists_1348 h0 h1
private theorem block_1349_1373 (n : ℕ) (hlo : 1349 ≤ n) (hhi : n ≤ 1373) (h0 : ¬ Nat.Prime n) (h1 : ¬ Nat.Prime (2 * n - 3)) :
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 2 * n := by
  interval_cases n
  · exact exists_1349 h0 h1
  · exact exists_1350 h0 h1
  · exact exists_1351 h0 h1
  · exact exists_1352 h0 h1
  · exact exists_1353 h0 h1
  · exact exists_1354 h0 h1
  · exact exists_1355 h0 h1
  · exact exists_1356 h0 h1
  · exact exists_1357 h0 h1
  · exact exists_1358 h0 h1
  · exact exists_1359 h0 h1
  · exact exists_1360 h0 h1
  · exact exists_1361 h0 h1
  · exact exists_1362 h0 h1
  · exact exists_1363 h0 h1
  · exact exists_1364 h0 h1
  · exact exists_1365 h0 h1
  · exact exists_1366 h0 h1
  · exact exists_1367 h0 h1
  · exact exists_1368 h0 h1
  · exact exists_1369 h0 h1
  · exact exists_1370 h0 h1
  · exact exists_1371 h0 h1
  · exact exists_1372 h0 h1
  · exact exists_1373 h0 h1
private theorem block_1374_1398 (n : ℕ) (hlo : 1374 ≤ n) (hhi : n ≤ 1398) (h0 : ¬ Nat.Prime n) (h1 : ¬ Nat.Prime (2 * n - 3)) :
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 2 * n := by
  interval_cases n
  · exact exists_1374 h0 h1
  · exact exists_1375 h0 h1
  · exact exists_1376 h0 h1
  · exact exists_1377 h0 h1
  · exact exists_1378 h0 h1
  · exact exists_1379 h0 h1
  · exact exists_1380 h0 h1
  · exact exists_1381 h0 h1
  · exact exists_1382 h0 h1
  · exact exists_1383 h0 h1
  · exact exists_1384 h0 h1
  · exact exists_1385 h0 h1
  · exact exists_1386 h0 h1
  · exact exists_1387 h0 h1
  · exact exists_1388 h0 h1
  · exact exists_1389 h0 h1
  · exact exists_1390 h0 h1
  · exact exists_1391 h0 h1
  · exact exists_1392 h0 h1
  · exact exists_1393 h0 h1
  · exact exists_1394 h0 h1
  · exact exists_1395 h0 h1
  · exact exists_1396 h0 h1
  · exact exists_1397 h0 h1
  · exact exists_1398 h0 h1
private theorem block_1399_1423 (n : ℕ) (hlo : 1399 ≤ n) (hhi : n ≤ 1423) (h0 : ¬ Nat.Prime n) (h1 : ¬ Nat.Prime (2 * n - 3)) :
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 2 * n := by
  interval_cases n
  · exact exists_1399 h0 h1
  · exact exists_1400 h0 h1
  · exact exists_1401 h0 h1
  · exact exists_1402 h0 h1
  · exact exists_1403 h0 h1
  · exact exists_1404 h0 h1
  · exact exists_1405 h0 h1
  · exact exists_1406 h0 h1
  · exact exists_1407 h0 h1
  · exact exists_1408 h0 h1
  · exact exists_1409 h0 h1
  · exact exists_1410 h0 h1
  · exact exists_1411 h0 h1
  · exact exists_1412 h0 h1
  · exact exists_1413 h0 h1
  · exact exists_1414 h0 h1
  · exact exists_1415 h0 h1
  · exact exists_1416 h0 h1
  · exact exists_1417 h0 h1
  · exact exists_1418 h0 h1
  · exact exists_1419 h0 h1
  · exact exists_1420 h0 h1
  · exact exists_1421 h0 h1
  · exact exists_1422 h0 h1
  · exact exists_1423 h0 h1
private theorem block_1424_1448 (n : ℕ) (hlo : 1424 ≤ n) (hhi : n ≤ 1448) (h0 : ¬ Nat.Prime n) (h1 : ¬ Nat.Prime (2 * n - 3)) :
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 2 * n := by
  interval_cases n
  · exact exists_1424 h0 h1
  · exact exists_1425 h0 h1
  · exact exists_1426 h0 h1
  · exact exists_1427 h0 h1
  · exact exists_1428 h0 h1
  · exact exists_1429 h0 h1
  · exact exists_1430 h0 h1
  · exact exists_1431 h0 h1
  · exact exists_1432 h0 h1
  · exact exists_1433 h0 h1
  · exact exists_1434 h0 h1
  · exact exists_1435 h0 h1
  · exact exists_1436 h0 h1
  · exact exists_1437 h0 h1
  · exact exists_1438 h0 h1
  · exact exists_1439 h0 h1
  · exact exists_1440 h0 h1
  · exact exists_1441 h0 h1
  · exact exists_1442 h0 h1
  · exact exists_1443 h0 h1
  · exact exists_1444 h0 h1
  · exact exists_1445 h0 h1
  · exact exists_1446 h0 h1
  · exact exists_1447 h0 h1
  · exact exists_1448 h0 h1
private theorem block_1449_1473 (n : ℕ) (hlo : 1449 ≤ n) (hhi : n ≤ 1473) (h0 : ¬ Nat.Prime n) (h1 : ¬ Nat.Prime (2 * n - 3)) :
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 2 * n := by
  interval_cases n
  · exact exists_1449 h0 h1
  · exact exists_1450 h0 h1
  · exact exists_1451 h0 h1
  · exact exists_1452 h0 h1
  · exact exists_1453 h0 h1
  · exact exists_1454 h0 h1
  · exact exists_1455 h0 h1
  · exact exists_1456 h0 h1
  · exact exists_1457 h0 h1
  · exact exists_1458 h0 h1
  · exact exists_1459 h0 h1
  · exact exists_1460 h0 h1
  · exact exists_1461 h0 h1
  · exact exists_1462 h0 h1
  · exact exists_1463 h0 h1
  · exact exists_1464 h0 h1
  · exact exists_1465 h0 h1
  · exact exists_1466 h0 h1
  · exact exists_1467 h0 h1
  · exact exists_1468 h0 h1
  · exact exists_1469 h0 h1
  · exact exists_1470 h0 h1
  · exact exists_1471 h0 h1
  · exact exists_1472 h0 h1
  · exact exists_1473 h0 h1

private theorem of_range (n : ℕ) (hlo : 1324 ≤ n) (hN : n ≤ 1473) (h0 : ¬ Nat.Prime n) (h1 : ¬ Nat.Prime (2 * n - 3)) :
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 2 * n := by
  rcases Nat.lt_or_ge n 1349 with h1349 | h1349
  · exact block_1324_1348 n hlo (Nat.lt_succ_iff.mp h1349) h0 h1
  rcases Nat.lt_or_ge n 1374 with h1374 | h1374
  · exact block_1349_1373 n h1349 (Nat.lt_succ_iff.mp h1374) h0 h1
  rcases Nat.lt_or_ge n 1399 with h1399 | h1399
  · exact block_1374_1398 n h1374 (Nat.lt_succ_iff.mp h1399) h0 h1
  rcases Nat.lt_or_ge n 1424 with h1424 | h1424
  · exact block_1399_1423 n h1399 (Nat.lt_succ_iff.mp h1424) h0 h1
  rcases Nat.lt_or_ge n 1449 with h1449 | h1449
  · exact block_1424_1448 n h1424 (Nat.lt_succ_iff.mp h1449) h0 h1
  exact block_1449_1473 n h1449 hN h0 h1

def H1 : Prop := ∀ n : ℕ, 1323 < n → n ≤ 1473 → ¬ Nat.Prime n → ¬ Nat.Prime (2 * n - 3) → ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 2 * n

def H2 : Prop := ∀ n : ℕ, 1473 < n → ¬ Nat.Prime n → ¬ Nat.Prime (2 * n - 3) → ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 2 * n

theorem H1_holds : H1 := by
  intro n hlo hhi h0 h1
  have hl : 1324 ≤ n := by omega
  exact of_range n hl hhi h0 h1

theorem main : H1 → H2 → OMA.R_oeis_a082467_R1_H2_R1_H1_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 n hlo a0 a1
  by_cases hle : n ≤ 1473
  · exact h1 n hlo hle a0 a1
  · exact h2 n (by omega) a0 a1

end OMA.R_oeis_a082467_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1

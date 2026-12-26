import OMAReductions.R_oeis_a353313_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1
import Mathlib

/-! Threshold split for H2 of oeis-a353313.R1.H3.R1.H1.R1.H2.R1.H2.R1.H2.R1 at n = 1469 (cases in [1320, 1469]). -/

namespace OMA.R_oeis_a353313_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1

open OMA.S_oeis_a353313

private lemma step_trans {k1 k2 x y z : ℕ} (h1 : step^[k1] x = y) (h2 : step^[k2] y = z) :
    step^[k1 + k2] x = z := by
  rw [add_comm, Function.iterate_add_apply, h1, h2]

private lemma mk_cycle {n t p y : ℕ} (hp : 0 < p) (h3 : 3 ∣ y)
    (ht : step^[t] n = y) (hper : step^[p] y = y) :
    ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] n ∧ step^[p] (step^[t] n) = step^[t] n :=
  ⟨t, p, hp, ht ▸ h3, by rw [ht, hper]⟩

private theorem exists_1320 (hr : 1320 % 27 = 5) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1320 ∧ step^[p] (step^[t] 1320) = step^[t] 1320 :=
  absurd hr (by decide)
private theorem exists_1321 (hr : 1321 % 27 = 5) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1321 ∧ step^[p] (step^[t] 1321) = step^[t] 1321 :=
  absurd hr (by decide)
private theorem exists_1322 (hr : 1322 % 27 = 5) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1322 ∧ step^[p] (step^[t] 1322) = step^[t] 1322 :=
  absurd hr (by decide)
private theorem exists_1323 (hr : 1323 % 27 = 5) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1323 ∧ step^[p] (step^[t] 1323) = step^[t] 1323 :=
  absurd hr (by decide)
private theorem exists_1324 (hr : 1324 % 27 = 5) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1324 ∧ step^[p] (step^[t] 1324) = step^[t] 1324 :=
  absurd hr (by decide)
private theorem exists_1325 (hr : 1325 % 27 = 5) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1325 ∧ step^[p] (step^[t] 1325) = step^[t] 1325 :=
  absurd hr (by decide)
private theorem exists_1326 (hr : 1326 % 27 = 5) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1326 ∧ step^[p] (step^[t] 1326) = step^[t] 1326 :=
  absurd hr (by decide)
private theorem exists_1327 (hr : 1327 % 27 = 5) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1327 ∧ step^[p] (step^[t] 1327) = step^[t] 1327 :=
  absurd hr (by decide)
private theorem exists_1328 (hr : 1328 % 27 = 5) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1328 ∧ step^[p] (step^[t] 1328) = step^[t] 1328 :=
  mk_cycle (by omega) (by decide) (step_trans (step_trans (step_trans (by decide : step^[15] 1328 = 4549) (by decide : step^[15] 4549 = 622)) (step_trans (by decide : step^[15] 622 = 18) (by decide : step^[15] 18 = 3685))) (by decide : step^[1] 3685 = 6144)) (step_trans (step_trans (step_trans (by decide : step^[15] 6144 = 104960) (by decide : step^[15] 104960 = 1785900)) (step_trans (by decide : step^[15] 1785900 = 48710) (by decide : step^[15] 48710 = 165775))) (step_trans (step_trans (by decide : step^[15] 165775 = 4519) (by decide : step^[15] 4519 = 5)) (by decide : step^[13] 5 = 6144)))
private theorem exists_1329 (hr : 1329 % 27 = 5) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1329 ∧ step^[p] (step^[t] 1329) = step^[t] 1329 :=
  absurd hr (by decide)
private theorem exists_1330 (hr : 1330 % 27 = 5) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1330 ∧ step^[p] (step^[t] 1330) = step^[t] 1330 :=
  absurd hr (by decide)
private theorem exists_1331 (hr : 1331 % 27 = 5) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1331 ∧ step^[p] (step^[t] 1331) = step^[t] 1331 :=
  absurd hr (by decide)
private theorem exists_1332 (hr : 1332 % 27 = 5) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1332 ∧ step^[p] (step^[t] 1332) = step^[t] 1332 :=
  absurd hr (by decide)
private theorem exists_1333 (hr : 1333 % 27 = 5) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1333 ∧ step^[p] (step^[t] 1333) = step^[t] 1333 :=
  absurd hr (by decide)
private theorem exists_1334 (hr : 1334 % 27 = 5) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1334 ∧ step^[p] (step^[t] 1334) = step^[t] 1334 :=
  absurd hr (by decide)
private theorem exists_1335 (hr : 1335 % 27 = 5) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1335 ∧ step^[p] (step^[t] 1335) = step^[t] 1335 :=
  absurd hr (by decide)
private theorem exists_1336 (hr : 1336 % 27 = 5) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1336 ∧ step^[p] (step^[t] 1336) = step^[t] 1336 :=
  absurd hr (by decide)
private theorem exists_1337 (hr : 1337 % 27 = 5) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1337 ∧ step^[p] (step^[t] 1337) = step^[t] 1337 :=
  absurd hr (by decide)
private theorem exists_1338 (hr : 1338 % 27 = 5) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1338 ∧ step^[p] (step^[t] 1338) = step^[t] 1338 :=
  absurd hr (by decide)
private theorem exists_1339 (hr : 1339 % 27 = 5) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1339 ∧ step^[p] (step^[t] 1339) = step^[t] 1339 :=
  absurd hr (by decide)
private theorem exists_1340 (hr : 1340 % 27 = 5) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1340 ∧ step^[p] (step^[t] 1340) = step^[t] 1340 :=
  absurd hr (by decide)
private theorem exists_1341 (hr : 1341 % 27 = 5) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1341 ∧ step^[p] (step^[t] 1341) = step^[t] 1341 :=
  absurd hr (by decide)
private theorem exists_1342 (hr : 1342 % 27 = 5) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1342 ∧ step^[p] (step^[t] 1342) = step^[t] 1342 :=
  absurd hr (by decide)
private theorem exists_1343 (hr : 1343 % 27 = 5) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1343 ∧ step^[p] (step^[t] 1343) = step^[t] 1343 :=
  absurd hr (by decide)
private theorem exists_1344 (hr : 1344 % 27 = 5) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1344 ∧ step^[p] (step^[t] 1344) = step^[t] 1344 :=
  absurd hr (by decide)
private theorem exists_1345 (hr : 1345 % 27 = 5) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1345 ∧ step^[p] (step^[t] 1345) = step^[t] 1345 :=
  absurd hr (by decide)
private theorem exists_1346 (hr : 1346 % 27 = 5) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1346 ∧ step^[p] (step^[t] 1346) = step^[t] 1346 :=
  absurd hr (by decide)
private theorem exists_1347 (hr : 1347 % 27 = 5) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1347 ∧ step^[p] (step^[t] 1347) = step^[t] 1347 :=
  absurd hr (by decide)
private theorem exists_1348 (hr : 1348 % 27 = 5) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1348 ∧ step^[p] (step^[t] 1348) = step^[t] 1348 :=
  absurd hr (by decide)
private theorem exists_1349 (hr : 1349 % 27 = 5) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1349 ∧ step^[p] (step^[t] 1349) = step^[t] 1349 :=
  absurd hr (by decide)
private theorem exists_1350 (hr : 1350 % 27 = 5) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1350 ∧ step^[p] (step^[t] 1350) = step^[t] 1350 :=
  absurd hr (by decide)
private theorem exists_1351 (hr : 1351 % 27 = 5) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1351 ∧ step^[p] (step^[t] 1351) = step^[t] 1351 :=
  absurd hr (by decide)
private theorem exists_1352 (hr : 1352 % 27 = 5) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1352 ∧ step^[p] (step^[t] 1352) = step^[t] 1352 :=
  absurd hr (by decide)
private theorem exists_1353 (hr : 1353 % 27 = 5) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1353 ∧ step^[p] (step^[t] 1353) = step^[t] 1353 :=
  absurd hr (by decide)
private theorem exists_1354 (hr : 1354 % 27 = 5) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1354 ∧ step^[p] (step^[t] 1354) = step^[t] 1354 :=
  absurd hr (by decide)
private theorem exists_1355 (hr : 1355 % 27 = 5) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1355 ∧ step^[p] (step^[t] 1355) = step^[t] 1355 :=
  mk_cycle (by omega) (by decide) (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 1355 = 23159) (by decide : step^[15] 23159 = 78850)) (step_trans (by decide : step^[15] 78850 = 268333) (by decide : step^[15] 268333 = 913160))) (step_trans (step_trans (by decide : step^[15] 913160 = 621494) (by decide : step^[15] 621494 = 84659)) (step_trans (by decide : step^[15] 84659 = 11534) (by decide : step^[15] 11534 = 196340)))) (step_trans (step_trans (by decide : step^[15] 196340 = 668159) (by decide : step^[15] 668159 = 3644)) (by decide : step^[5] 3644 = 75))) (by decide : step^[3] 75 = 75)
private theorem exists_1356 (hr : 1356 % 27 = 5) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1356 ∧ step^[p] (step^[t] 1356) = step^[t] 1356 :=
  absurd hr (by decide)
private theorem exists_1357 (hr : 1357 % 27 = 5) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1357 ∧ step^[p] (step^[t] 1357) = step^[t] 1357 :=
  absurd hr (by decide)
private theorem exists_1358 (hr : 1358 % 27 = 5) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1358 ∧ step^[p] (step^[t] 1358) = step^[t] 1358 :=
  absurd hr (by decide)
private theorem exists_1359 (hr : 1359 % 27 = 5) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1359 ∧ step^[p] (step^[t] 1359) = step^[t] 1359 :=
  absurd hr (by decide)
private theorem exists_1360 (hr : 1360 % 27 = 5) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1360 ∧ step^[p] (step^[t] 1360) = step^[t] 1360 :=
  absurd hr (by decide)
private theorem exists_1361 (hr : 1361 % 27 = 5) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1361 ∧ step^[p] (step^[t] 1361) = step^[t] 1361 :=
  absurd hr (by decide)
private theorem exists_1362 (hr : 1362 % 27 = 5) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1362 ∧ step^[p] (step^[t] 1362) = step^[t] 1362 :=
  absurd hr (by decide)
private theorem exists_1363 (hr : 1363 % 27 = 5) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1363 ∧ step^[p] (step^[t] 1363) = step^[t] 1363 :=
  absurd hr (by decide)
private theorem exists_1364 (hr : 1364 % 27 = 5) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1364 ∧ step^[p] (step^[t] 1364) = step^[t] 1364 :=
  absurd hr (by decide)
private theorem exists_1365 (hr : 1365 % 27 = 5) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1365 ∧ step^[p] (step^[t] 1365) = step^[t] 1365 :=
  absurd hr (by decide)
private theorem exists_1366 (hr : 1366 % 27 = 5) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1366 ∧ step^[p] (step^[t] 1366) = step^[t] 1366 :=
  absurd hr (by decide)
private theorem exists_1367 (hr : 1367 % 27 = 5) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1367 ∧ step^[p] (step^[t] 1367) = step^[t] 1367 :=
  absurd hr (by decide)
private theorem exists_1368 (hr : 1368 % 27 = 5) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1368 ∧ step^[p] (step^[t] 1368) = step^[t] 1368 :=
  absurd hr (by decide)
private theorem exists_1369 (hr : 1369 % 27 = 5) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1369 ∧ step^[p] (step^[t] 1369) = step^[t] 1369 :=
  absurd hr (by decide)
private theorem exists_1370 (hr : 1370 % 27 = 5) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1370 ∧ step^[p] (step^[t] 1370) = step^[t] 1370 :=
  absurd hr (by decide)
private theorem exists_1371 (hr : 1371 % 27 = 5) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1371 ∧ step^[p] (step^[t] 1371) = step^[t] 1371 :=
  absurd hr (by decide)
private theorem exists_1372 (hr : 1372 % 27 = 5) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1372 ∧ step^[p] (step^[t] 1372) = step^[t] 1372 :=
  absurd hr (by decide)
private theorem exists_1373 (hr : 1373 % 27 = 5) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1373 ∧ step^[p] (step^[t] 1373) = step^[t] 1373 :=
  absurd hr (by decide)
private theorem exists_1374 (hr : 1374 % 27 = 5) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1374 ∧ step^[p] (step^[t] 1374) = step^[t] 1374 :=
  absurd hr (by decide)
private theorem exists_1375 (hr : 1375 % 27 = 5) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1375 ∧ step^[p] (step^[t] 1375) = step^[t] 1375 :=
  absurd hr (by decide)
private theorem exists_1376 (hr : 1376 % 27 = 5) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1376 ∧ step^[p] (step^[t] 1376) = step^[t] 1376 :=
  absurd hr (by decide)
private theorem exists_1377 (hr : 1377 % 27 = 5) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1377 ∧ step^[p] (step^[t] 1377) = step^[t] 1377 :=
  absurd hr (by decide)
private theorem exists_1378 (hr : 1378 % 27 = 5) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1378 ∧ step^[p] (step^[t] 1378) = step^[t] 1378 :=
  absurd hr (by decide)
private theorem exists_1379 (hr : 1379 % 27 = 5) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1379 ∧ step^[p] (step^[t] 1379) = step^[t] 1379 :=
  absurd hr (by decide)
private theorem exists_1380 (hr : 1380 % 27 = 5) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1380 ∧ step^[p] (step^[t] 1380) = step^[t] 1380 :=
  absurd hr (by decide)
private theorem exists_1381 (hr : 1381 % 27 = 5) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1381 ∧ step^[p] (step^[t] 1381) = step^[t] 1381 :=
  absurd hr (by decide)
private theorem exists_1382 (hr : 1382 % 27 = 5) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1382 ∧ step^[p] (step^[t] 1382) = step^[t] 1382 :=
  mk_cycle (by omega) (by decide) (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 1382 = 2945769) (by decide : step^[15] 2945769 = 250605834)) (step_trans (by decide : step^[15] 250605834 = 170558134) (by decide : step^[15] 170558134 = 116079034))) (step_trans (step_trans (by decide : step^[15] 116079034 = 79001450) (by decide : step^[15] 79001450 = 268835335)) (step_trans (by decide : step^[15] 268835335 = 182964815) (by decide : step^[15] 182964815 = 4980915)))) (step_trans (step_trans (step_trans (by decide : step^[15] 4980915 = 3389973) (by decide : step^[15] 3389973 = 288395544)) (step_trans (by decide : step^[15] 288395544 = 196277180) (by decide : step^[15] 196277180 = 667914769))) (step_trans (step_trans (by decide : step^[15] 667914769 = 2272857894) (by decide : step^[15] 2272857894 = 2474994)) (step_trans (by decide : step^[15] 2474994 = 336909) (by decide : step^[15] 336909 = 1146516))))) (step_trans (step_trans (step_trans (by decide : step^[15] 1146516 = 3901549) (by decide : step^[15] 3901549 = 13276700)) (step_trans (by decide : step^[15] 13276700 = 1807195) (by decide : step^[15] 1807195 = 49201))) (step_trans (by decide : step^[15] 49201 = 270) (by decide : step^[15] 270 = 6144)))) (step_trans (step_trans (step_trans (by decide : step^[15] 6144 = 104960) (by decide : step^[15] 104960 = 1785900)) (step_trans (by decide : step^[15] 1785900 = 48710) (by decide : step^[15] 48710 = 165775))) (step_trans (step_trans (by decide : step^[15] 165775 = 4519) (by decide : step^[15] 4519 = 5)) (by decide : step^[13] 5 = 6144)))
private theorem exists_1383 (hr : 1383 % 27 = 5) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1383 ∧ step^[p] (step^[t] 1383) = step^[t] 1383 :=
  absurd hr (by decide)
private theorem exists_1384 (hr : 1384 % 27 = 5) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1384 ∧ step^[p] (step^[t] 1384) = step^[t] 1384 :=
  absurd hr (by decide)
private theorem exists_1385 (hr : 1385 % 27 = 5) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1385 ∧ step^[p] (step^[t] 1385) = step^[t] 1385 :=
  absurd hr (by decide)
private theorem exists_1386 (hr : 1386 % 27 = 5) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1386 ∧ step^[p] (step^[t] 1386) = step^[t] 1386 :=
  absurd hr (by decide)
private theorem exists_1387 (hr : 1387 % 27 = 5) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1387 ∧ step^[p] (step^[t] 1387) = step^[t] 1387 :=
  absurd hr (by decide)
private theorem exists_1388 (hr : 1388 % 27 = 5) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1388 ∧ step^[p] (step^[t] 1388) = step^[t] 1388 :=
  absurd hr (by decide)
private theorem exists_1389 (hr : 1389 % 27 = 5) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1389 ∧ step^[p] (step^[t] 1389) = step^[t] 1389 :=
  absurd hr (by decide)
private theorem exists_1390 (hr : 1390 % 27 = 5) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1390 ∧ step^[p] (step^[t] 1390) = step^[t] 1390 :=
  absurd hr (by decide)
private theorem exists_1391 (hr : 1391 % 27 = 5) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1391 ∧ step^[p] (step^[t] 1391) = step^[t] 1391 :=
  absurd hr (by decide)
private theorem exists_1392 (hr : 1392 % 27 = 5) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1392 ∧ step^[p] (step^[t] 1392) = step^[t] 1392 :=
  absurd hr (by decide)
private theorem exists_1393 (hr : 1393 % 27 = 5) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1393 ∧ step^[p] (step^[t] 1393) = step^[t] 1393 :=
  absurd hr (by decide)
private theorem exists_1394 (hr : 1394 % 27 = 5) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1394 ∧ step^[p] (step^[t] 1394) = step^[t] 1394 :=
  absurd hr (by decide)
private theorem exists_1395 (hr : 1395 % 27 = 5) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1395 ∧ step^[p] (step^[t] 1395) = step^[t] 1395 :=
  absurd hr (by decide)
private theorem exists_1396 (hr : 1396 % 27 = 5) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1396 ∧ step^[p] (step^[t] 1396) = step^[t] 1396 :=
  absurd hr (by decide)
private theorem exists_1397 (hr : 1397 % 27 = 5) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1397 ∧ step^[p] (step^[t] 1397) = step^[t] 1397 :=
  absurd hr (by decide)
private theorem exists_1398 (hr : 1398 % 27 = 5) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1398 ∧ step^[p] (step^[t] 1398) = step^[t] 1398 :=
  absurd hr (by decide)
private theorem exists_1399 (hr : 1399 % 27 = 5) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1399 ∧ step^[p] (step^[t] 1399) = step^[t] 1399 :=
  absurd hr (by decide)
private theorem exists_1400 (hr : 1400 % 27 = 5) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1400 ∧ step^[p] (step^[t] 1400) = step^[t] 1400 :=
  absurd hr (by decide)
private theorem exists_1401 (hr : 1401 % 27 = 5) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1401 ∧ step^[p] (step^[t] 1401) = step^[t] 1401 :=
  absurd hr (by decide)
private theorem exists_1402 (hr : 1402 % 27 = 5) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1402 ∧ step^[p] (step^[t] 1402) = step^[t] 1402 :=
  absurd hr (by decide)
private theorem exists_1403 (hr : 1403 % 27 = 5) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1403 ∧ step^[p] (step^[t] 1403) = step^[t] 1403 :=
  absurd hr (by decide)
private theorem exists_1404 (hr : 1404 % 27 = 5) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1404 ∧ step^[p] (step^[t] 1404) = step^[t] 1404 :=
  absurd hr (by decide)
private theorem exists_1405 (hr : 1405 % 27 = 5) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1405 ∧ step^[p] (step^[t] 1405) = step^[t] 1405 :=
  absurd hr (by decide)
private theorem exists_1406 (hr : 1406 % 27 = 5) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1406 ∧ step^[p] (step^[t] 1406) = step^[t] 1406 :=
  absurd hr (by decide)
private theorem exists_1407 (hr : 1407 % 27 = 5) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1407 ∧ step^[p] (step^[t] 1407) = step^[t] 1407 :=
  absurd hr (by decide)
private theorem exists_1408 (hr : 1408 % 27 = 5) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1408 ∧ step^[p] (step^[t] 1408) = step^[t] 1408 :=
  absurd hr (by decide)
private theorem exists_1409 (hr : 1409 % 27 = 5) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1409 ∧ step^[p] (step^[t] 1409) = step^[t] 1409 :=
  mk_cycle (by omega) (by decide) (by decide : step^[8] 1409 = 135) (step_trans (step_trans (step_trans (by decide : step^[15] 135 = 3685) (by decide : step^[15] 3685 = 62975)) (step_trans (by decide : step^[15] 62975 = 1071539) (by decide : step^[15] 1071539 = 29225))) (step_trans (step_trans (by decide : step^[15] 29225 = 497325) (by decide : step^[15] 497325 = 2710)) (by decide : step^[13] 2710 = 135)))
private theorem exists_1410 (hr : 1410 % 27 = 5) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1410 ∧ step^[p] (step^[t] 1410) = step^[t] 1410 :=
  absurd hr (by decide)
private theorem exists_1411 (hr : 1411 % 27 = 5) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1411 ∧ step^[p] (step^[t] 1411) = step^[t] 1411 :=
  absurd hr (by decide)
private theorem exists_1412 (hr : 1412 % 27 = 5) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1412 ∧ step^[p] (step^[t] 1412) = step^[t] 1412 :=
  absurd hr (by decide)
private theorem exists_1413 (hr : 1413 % 27 = 5) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1413 ∧ step^[p] (step^[t] 1413) = step^[t] 1413 :=
  absurd hr (by decide)
private theorem exists_1414 (hr : 1414 % 27 = 5) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1414 ∧ step^[p] (step^[t] 1414) = step^[t] 1414 :=
  absurd hr (by decide)
private theorem exists_1415 (hr : 1415 % 27 = 5) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1415 ∧ step^[p] (step^[t] 1415) = step^[t] 1415 :=
  absurd hr (by decide)
private theorem exists_1416 (hr : 1416 % 27 = 5) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1416 ∧ step^[p] (step^[t] 1416) = step^[t] 1416 :=
  absurd hr (by decide)
private theorem exists_1417 (hr : 1417 % 27 = 5) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1417 ∧ step^[p] (step^[t] 1417) = step^[t] 1417 :=
  absurd hr (by decide)
private theorem exists_1418 (hr : 1418 % 27 = 5) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1418 ∧ step^[p] (step^[t] 1418) = step^[t] 1418 :=
  absurd hr (by decide)
private theorem exists_1419 (hr : 1419 % 27 = 5) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1419 ∧ step^[p] (step^[t] 1419) = step^[t] 1419 :=
  absurd hr (by decide)
private theorem exists_1420 (hr : 1420 % 27 = 5) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1420 ∧ step^[p] (step^[t] 1420) = step^[t] 1420 :=
  absurd hr (by decide)
private theorem exists_1421 (hr : 1421 % 27 = 5) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1421 ∧ step^[p] (step^[t] 1421) = step^[t] 1421 :=
  absurd hr (by decide)
private theorem exists_1422 (hr : 1422 % 27 = 5) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1422 ∧ step^[p] (step^[t] 1422) = step^[t] 1422 :=
  absurd hr (by decide)
private theorem exists_1423 (hr : 1423 % 27 = 5) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1423 ∧ step^[p] (step^[t] 1423) = step^[t] 1423 :=
  absurd hr (by decide)
private theorem exists_1424 (hr : 1424 % 27 = 5) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1424 ∧ step^[p] (step^[t] 1424) = step^[t] 1424 :=
  absurd hr (by decide)
private theorem exists_1425 (hr : 1425 % 27 = 5) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1425 ∧ step^[p] (step^[t] 1425) = step^[t] 1425 :=
  absurd hr (by decide)
private theorem exists_1426 (hr : 1426 % 27 = 5) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1426 ∧ step^[p] (step^[t] 1426) = step^[t] 1426 :=
  absurd hr (by decide)
private theorem exists_1427 (hr : 1427 % 27 = 5) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1427 ∧ step^[p] (step^[t] 1427) = step^[t] 1427 :=
  absurd hr (by decide)
private theorem exists_1428 (hr : 1428 % 27 = 5) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1428 ∧ step^[p] (step^[t] 1428) = step^[t] 1428 :=
  absurd hr (by decide)
private theorem exists_1429 (hr : 1429 % 27 = 5) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1429 ∧ step^[p] (step^[t] 1429) = step^[t] 1429 :=
  absurd hr (by decide)
private theorem exists_1430 (hr : 1430 % 27 = 5) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1430 ∧ step^[p] (step^[t] 1430) = step^[t] 1430 :=
  absurd hr (by decide)
private theorem exists_1431 (hr : 1431 % 27 = 5) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1431 ∧ step^[p] (step^[t] 1431) = step^[t] 1431 :=
  absurd hr (by decide)
private theorem exists_1432 (hr : 1432 % 27 = 5) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1432 ∧ step^[p] (step^[t] 1432) = step^[t] 1432 :=
  absurd hr (by decide)
private theorem exists_1433 (hr : 1433 % 27 = 5) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1433 ∧ step^[p] (step^[t] 1433) = step^[t] 1433 :=
  absurd hr (by decide)
private theorem exists_1434 (hr : 1434 % 27 = 5) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1434 ∧ step^[p] (step^[t] 1434) = step^[t] 1434 :=
  absurd hr (by decide)
private theorem exists_1435 (hr : 1435 % 27 = 5) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1435 ∧ step^[p] (step^[t] 1435) = step^[t] 1435 :=
  absurd hr (by decide)
private theorem exists_1436 (hr : 1436 % 27 = 5) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1436 ∧ step^[p] (step^[t] 1436) = step^[t] 1436 :=
  mk_cycle (by omega) (by decide) (step_trans (step_trans (by decide : step^[15] 1436 = 4919) (by decide : step^[15] 4919 = 670)) (step_trans (by decide : step^[15] 670 = 95) (by decide : step^[7] 95 = 144))) (by decide : step^[6] 144 = 144)
private theorem exists_1437 (hr : 1437 % 27 = 5) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1437 ∧ step^[p] (step^[t] 1437) = step^[t] 1437 :=
  absurd hr (by decide)
private theorem exists_1438 (hr : 1438 % 27 = 5) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1438 ∧ step^[p] (step^[t] 1438) = step^[t] 1438 :=
  absurd hr (by decide)
private theorem exists_1439 (hr : 1439 % 27 = 5) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1439 ∧ step^[p] (step^[t] 1439) = step^[t] 1439 :=
  absurd hr (by decide)
private theorem exists_1440 (hr : 1440 % 27 = 5) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1440 ∧ step^[p] (step^[t] 1440) = step^[t] 1440 :=
  absurd hr (by decide)
private theorem exists_1441 (hr : 1441 % 27 = 5) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1441 ∧ step^[p] (step^[t] 1441) = step^[t] 1441 :=
  absurd hr (by decide)
private theorem exists_1442 (hr : 1442 % 27 = 5) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1442 ∧ step^[p] (step^[t] 1442) = step^[t] 1442 :=
  absurd hr (by decide)
private theorem exists_1443 (hr : 1443 % 27 = 5) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1443 ∧ step^[p] (step^[t] 1443) = step^[t] 1443 :=
  absurd hr (by decide)
private theorem exists_1444 (hr : 1444 % 27 = 5) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1444 ∧ step^[p] (step^[t] 1444) = step^[t] 1444 :=
  absurd hr (by decide)
private theorem exists_1445 (hr : 1445 % 27 = 5) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1445 ∧ step^[p] (step^[t] 1445) = step^[t] 1445 :=
  absurd hr (by decide)
private theorem exists_1446 (hr : 1446 % 27 = 5) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1446 ∧ step^[p] (step^[t] 1446) = step^[t] 1446 :=
  absurd hr (by decide)
private theorem exists_1447 (hr : 1447 % 27 = 5) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1447 ∧ step^[p] (step^[t] 1447) = step^[t] 1447 :=
  absurd hr (by decide)
private theorem exists_1448 (hr : 1448 % 27 = 5) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1448 ∧ step^[p] (step^[t] 1448) = step^[t] 1448 :=
  absurd hr (by decide)
private theorem exists_1449 (hr : 1449 % 27 = 5) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1449 ∧ step^[p] (step^[t] 1449) = step^[t] 1449 :=
  absurd hr (by decide)
private theorem exists_1450 (hr : 1450 % 27 = 5) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1450 ∧ step^[p] (step^[t] 1450) = step^[t] 1450 :=
  absurd hr (by decide)
private theorem exists_1451 (hr : 1451 % 27 = 5) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1451 ∧ step^[p] (step^[t] 1451) = step^[t] 1451 :=
  absurd hr (by decide)
private theorem exists_1452 (hr : 1452 % 27 = 5) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1452 ∧ step^[p] (step^[t] 1452) = step^[t] 1452 :=
  absurd hr (by decide)
private theorem exists_1453 (hr : 1453 % 27 = 5) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1453 ∧ step^[p] (step^[t] 1453) = step^[t] 1453 :=
  absurd hr (by decide)
private theorem exists_1454 (hr : 1454 % 27 = 5) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1454 ∧ step^[p] (step^[t] 1454) = step^[t] 1454 :=
  absurd hr (by decide)
private theorem exists_1455 (hr : 1455 % 27 = 5) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1455 ∧ step^[p] (step^[t] 1455) = step^[t] 1455 :=
  absurd hr (by decide)
private theorem exists_1456 (hr : 1456 % 27 = 5) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1456 ∧ step^[p] (step^[t] 1456) = step^[t] 1456 :=
  absurd hr (by decide)
private theorem exists_1457 (hr : 1457 % 27 = 5) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1457 ∧ step^[p] (step^[t] 1457) = step^[t] 1457 :=
  absurd hr (by decide)
private theorem exists_1458 (hr : 1458 % 27 = 5) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1458 ∧ step^[p] (step^[t] 1458) = step^[t] 1458 :=
  absurd hr (by decide)
private theorem exists_1459 (hr : 1459 % 27 = 5) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1459 ∧ step^[p] (step^[t] 1459) = step^[t] 1459 :=
  absurd hr (by decide)
private theorem exists_1460 (hr : 1460 % 27 = 5) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1460 ∧ step^[p] (step^[t] 1460) = step^[t] 1460 :=
  absurd hr (by decide)
private theorem exists_1461 (hr : 1461 % 27 = 5) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1461 ∧ step^[p] (step^[t] 1461) = step^[t] 1461 :=
  absurd hr (by decide)
private theorem exists_1462 (hr : 1462 % 27 = 5) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1462 ∧ step^[p] (step^[t] 1462) = step^[t] 1462 :=
  absurd hr (by decide)
private theorem exists_1463 (hr : 1463 % 27 = 5) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1463 ∧ step^[p] (step^[t] 1463) = step^[t] 1463 :=
  mk_cycle (by omega) (by decide) (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 1463 = 5000) (by decide : step^[15] 5000 = 17029)) (step_trans (by decide : step^[15] 17029 = 1448994) (by decide : step^[15] 1448994 = 986210))) (step_trans (step_trans (by decide : step^[15] 986210 = 671208) (by decide : step^[15] 671208 = 18284)) (step_trans (by decide : step^[15] 18284 = 12450) (by decide : step^[15] 12450 = 212044)))) (step_trans (step_trans (by decide : step^[15] 212044 = 144320) (by decide : step^[15] 144320 = 3930)) (by decide : step^[8] 3930 = 75))) (by decide : step^[3] 75 = 75)
private theorem exists_1464 (hr : 1464 % 27 = 5) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1464 ∧ step^[p] (step^[t] 1464) = step^[t] 1464 :=
  absurd hr (by decide)
private theorem exists_1465 (hr : 1465 % 27 = 5) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1465 ∧ step^[p] (step^[t] 1465) = step^[t] 1465 :=
  absurd hr (by decide)
private theorem exists_1466 (hr : 1466 % 27 = 5) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1466 ∧ step^[p] (step^[t] 1466) = step^[t] 1466 :=
  absurd hr (by decide)
private theorem exists_1467 (hr : 1467 % 27 = 5) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1467 ∧ step^[p] (step^[t] 1467) = step^[t] 1467 :=
  absurd hr (by decide)
private theorem exists_1468 (hr : 1468 % 27 = 5) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1468 ∧ step^[p] (step^[t] 1468) = step^[t] 1468 :=
  absurd hr (by decide)
private theorem exists_1469 (hr : 1469 % 27 = 5) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1469 ∧ step^[p] (step^[t] 1469) = step^[t] 1469 :=
  absurd hr (by decide)

private theorem block_1320_1344 (n : ℕ) (hlo : 1320 ≤ n) (hhi : n ≤ 1344) (h0 : n % 27 = 5) :
    ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] n ∧ step^[p] (step^[t] n) = step^[t] n := by
  interval_cases n
  · exact exists_1320 h0
  · exact exists_1321 h0
  · exact exists_1322 h0
  · exact exists_1323 h0
  · exact exists_1324 h0
  · exact exists_1325 h0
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
private theorem block_1345_1369 (n : ℕ) (hlo : 1345 ≤ n) (hhi : n ≤ 1369) (h0 : n % 27 = 5) :
    ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] n ∧ step^[p] (step^[t] n) = step^[t] n := by
  interval_cases n
  · exact exists_1345 h0
  · exact exists_1346 h0
  · exact exists_1347 h0
  · exact exists_1348 h0
  · exact exists_1349 h0
  · exact exists_1350 h0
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
private theorem block_1370_1394 (n : ℕ) (hlo : 1370 ≤ n) (hhi : n ≤ 1394) (h0 : n % 27 = 5) :
    ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] n ∧ step^[p] (step^[t] n) = step^[t] n := by
  interval_cases n
  · exact exists_1370 h0
  · exact exists_1371 h0
  · exact exists_1372 h0
  · exact exists_1373 h0
  · exact exists_1374 h0
  · exact exists_1375 h0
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
private theorem block_1395_1419 (n : ℕ) (hlo : 1395 ≤ n) (hhi : n ≤ 1419) (h0 : n % 27 = 5) :
    ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] n ∧ step^[p] (step^[t] n) = step^[t] n := by
  interval_cases n
  · exact exists_1395 h0
  · exact exists_1396 h0
  · exact exists_1397 h0
  · exact exists_1398 h0
  · exact exists_1399 h0
  · exact exists_1400 h0
  · exact exists_1401 h0
  · exact exists_1402 h0
  · exact exists_1403 h0
  · exact exists_1404 h0
  · exact exists_1405 h0
  · exact exists_1406 h0
  · exact exists_1407 h0
  · exact exists_1408 h0
  · exact exists_1409 h0
  · exact exists_1410 h0
  · exact exists_1411 h0
  · exact exists_1412 h0
  · exact exists_1413 h0
  · exact exists_1414 h0
  · exact exists_1415 h0
  · exact exists_1416 h0
  · exact exists_1417 h0
  · exact exists_1418 h0
  · exact exists_1419 h0
private theorem block_1420_1444 (n : ℕ) (hlo : 1420 ≤ n) (hhi : n ≤ 1444) (h0 : n % 27 = 5) :
    ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] n ∧ step^[p] (step^[t] n) = step^[t] n := by
  interval_cases n
  · exact exists_1420 h0
  · exact exists_1421 h0
  · exact exists_1422 h0
  · exact exists_1423 h0
  · exact exists_1424 h0
  · exact exists_1425 h0
  · exact exists_1426 h0
  · exact exists_1427 h0
  · exact exists_1428 h0
  · exact exists_1429 h0
  · exact exists_1430 h0
  · exact exists_1431 h0
  · exact exists_1432 h0
  · exact exists_1433 h0
  · exact exists_1434 h0
  · exact exists_1435 h0
  · exact exists_1436 h0
  · exact exists_1437 h0
  · exact exists_1438 h0
  · exact exists_1439 h0
  · exact exists_1440 h0
  · exact exists_1441 h0
  · exact exists_1442 h0
  · exact exists_1443 h0
  · exact exists_1444 h0
private theorem block_1445_1469 (n : ℕ) (hlo : 1445 ≤ n) (hhi : n ≤ 1469) (h0 : n % 27 = 5) :
    ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] n ∧ step^[p] (step^[t] n) = step^[t] n := by
  interval_cases n
  · exact exists_1445 h0
  · exact exists_1446 h0
  · exact exists_1447 h0
  · exact exists_1448 h0
  · exact exists_1449 h0
  · exact exists_1450 h0
  · exact exists_1451 h0
  · exact exists_1452 h0
  · exact exists_1453 h0
  · exact exists_1454 h0
  · exact exists_1455 h0
  · exact exists_1456 h0
  · exact exists_1457 h0
  · exact exists_1458 h0
  · exact exists_1459 h0
  · exact exists_1460 h0
  · exact exists_1461 h0
  · exact exists_1462 h0
  · exact exists_1463 h0
  · exact exists_1464 h0
  · exact exists_1465 h0
  · exact exists_1466 h0
  · exact exists_1467 h0
  · exact exists_1468 h0
  · exact exists_1469 h0

private theorem of_range (n : ℕ) (hlo : 1320 ≤ n) (hN : n ≤ 1469) (h0 : n % 27 = 5) :
    ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] n ∧ step^[p] (step^[t] n) = step^[t] n := by
  rcases Nat.lt_or_ge n 1345 with h1345 | h1345
  · exact block_1320_1344 n hlo (Nat.lt_succ_iff.mp h1345) h0
  rcases Nat.lt_or_ge n 1370 with h1370 | h1370
  · exact block_1345_1369 n h1345 (Nat.lt_succ_iff.mp h1370) h0
  rcases Nat.lt_or_ge n 1395 with h1395 | h1395
  · exact block_1370_1394 n h1370 (Nat.lt_succ_iff.mp h1395) h0
  rcases Nat.lt_or_ge n 1420 with h1420 | h1420
  · exact block_1395_1419 n h1395 (Nat.lt_succ_iff.mp h1420) h0
  rcases Nat.lt_or_ge n 1445 with h1445 | h1445
  · exact block_1420_1444 n h1420 (Nat.lt_succ_iff.mp h1445) h0
  exact block_1445_1469 n h1445 hN h0

def H1 : Prop := ∀ n : ℕ, 1319 < n → n ≤ 1469 → n % 27 = 5 → ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] n ∧ step^[p] (step^[t] n) = step^[t] n

def H2 : Prop := ∀ n : ℕ, 1469 < n → n % 27 = 5 → ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] n ∧ step^[p] (step^[t] n) = step^[t] n

theorem H1_holds : H1 := by
  intro n hlo hhi h0
  have hl : 1320 ≤ n := by omega
  exact of_range n hl hhi h0

theorem main : H1 → H2 → OMA.R_oeis_a353313_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 n hlo a0
  by_cases hle : n ≤ 1469
  · exact h1 n hlo hle a0
  · exact h2 n (by omega) a0

end OMA.R_oeis_a353313_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1

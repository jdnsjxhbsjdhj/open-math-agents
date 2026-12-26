import OMAReductions.R_oeis_a303702_R1_H2_R1_H2_R1_H2_R1
import Mathlib

/-! Threshold split for H2 of oeis-a303702.R1.H2.R1.H2.R1.H2.R1 at n = 1471 (cases in [1322, 1471]). -/

namespace OMA.R_oeis_a303702_R1_H2_R1_H2_R1_H2_R1_H2_R1

private theorem exists_1322 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 1322 :=
  ⟨2633, 1, 2, by norm_num, by norm_num⟩
private theorem exists_1323 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 1323 :=
  ⟨2617, 1, 3, by norm_num, by norm_num⟩
private theorem exists_1324 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 1324 :=
  ⟨2617, 2, 3, by norm_num, by norm_num⟩
private theorem exists_1325 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 1325 :=
  ⟨2647, 1, 0, by norm_num, by norm_num⟩
private theorem exists_1326 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 1326 :=
  ⟨2647, 1, 1, by norm_num, by norm_num⟩
private theorem exists_1327 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 1327 :=
  ⟨2647, 2, 1, by norm_num, by norm_num⟩
private theorem exists_1328 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 1328 :=
  ⟨2411, 1, 5, by norm_num, by norm_num⟩
private theorem exists_1329 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 1329 :=
  ⟨2647, 1, 2, by norm_num, by norm_num⟩
private theorem exists_1330 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 1330 :=
  ⟨2657, 1, 0, by norm_num, by norm_num⟩
private theorem exists_1331 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 1331 :=
  ⟨2659, 1, 0, by norm_num, by norm_num⟩
private theorem exists_1332 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 1332 :=
  ⟨2659, 1, 1, by norm_num, by norm_num⟩
private theorem exists_1333 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 1333 :=
  ⟨2663, 1, 0, by norm_num, by norm_num⟩
private theorem exists_1334 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 1334 :=
  ⟨2663, 1, 1, by norm_num, by norm_num⟩
private theorem exists_1335 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 1335 :=
  ⟨2659, 1, 2, by norm_num, by norm_num⟩
private theorem exists_1336 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 1336 :=
  ⟨2659, 2, 2, by norm_num, by norm_num⟩
private theorem exists_1337 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 1337 :=
  ⟨2671, 1, 0, by norm_num, by norm_num⟩
private theorem exists_1338 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 1338 :=
  ⟨2671, 1, 1, by norm_num, by norm_num⟩
private theorem exists_1339 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 1339 :=
  ⟨2671, 2, 1, by norm_num, by norm_num⟩
private theorem exists_1340 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 1340 :=
  ⟨2677, 1, 0, by norm_num, by norm_num⟩
private theorem exists_1341 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 1341 :=
  ⟨2677, 1, 1, by norm_num, by norm_num⟩
private theorem exists_1342 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 1342 :=
  ⟨2677, 2, 1, by norm_num, by norm_num⟩
private theorem exists_1343 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 1343 :=
  ⟨2683, 1, 0, by norm_num, by norm_num⟩
private theorem exists_1344 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 1344 :=
  ⟨2683, 1, 1, by norm_num, by norm_num⟩
private theorem exists_1345 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 1345 :=
  ⟨2687, 1, 0, by norm_num, by norm_num⟩
private theorem exists_1346 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 1346 :=
  ⟨2689, 1, 0, by norm_num, by norm_num⟩
private theorem exists_1347 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 1347 :=
  ⟨2689, 1, 1, by norm_num, by norm_num⟩
private theorem exists_1348 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 1348 :=
  ⟨2693, 1, 0, by norm_num, by norm_num⟩
private theorem exists_1349 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 1349 :=
  ⟨2693, 1, 1, by norm_num, by norm_num⟩
private theorem exists_1350 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 1350 :=
  ⟨2689, 1, 2, by norm_num, by norm_num⟩
private theorem exists_1351 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 1351 :=
  ⟨2699, 1, 0, by norm_num, by norm_num⟩
private theorem exists_1352 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 1352 :=
  ⟨2699, 1, 1, by norm_num, by norm_num⟩
private theorem exists_1353 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 1353 :=
  ⟨2677, 1, 3, by norm_num, by norm_num⟩
private theorem exists_1354 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 1354 :=
  ⟨2677, 2, 3, by norm_num, by norm_num⟩
private theorem exists_1355 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 1355 :=
  ⟨2707, 1, 0, by norm_num, by norm_num⟩
private theorem exists_1356 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 1356 :=
  ⟨2707, 1, 1, by norm_num, by norm_num⟩
private theorem exists_1357 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 1357 :=
  ⟨2711, 1, 0, by norm_num, by norm_num⟩
private theorem exists_1358 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 1358 :=
  ⟨2713, 1, 0, by norm_num, by norm_num⟩
private theorem exists_1359 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 1359 :=
  ⟨2713, 1, 1, by norm_num, by norm_num⟩
private theorem exists_1360 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 1360 :=
  ⟨2713, 2, 1, by norm_num, by norm_num⟩
private theorem exists_1361 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 1361 :=
  ⟨2719, 1, 0, by norm_num, by norm_num⟩
private theorem exists_1362 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 1362 :=
  ⟨2719, 1, 1, by norm_num, by norm_num⟩
private theorem exists_1363 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 1363 :=
  ⟨2719, 2, 1, by norm_num, by norm_num⟩
private theorem exists_1364 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 1364 :=
  ⟨2699, 1, 3, by norm_num, by norm_num⟩
private theorem exists_1365 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 1365 :=
  ⟨2719, 1, 2, by norm_num, by norm_num⟩
private theorem exists_1366 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 1366 :=
  ⟨2729, 1, 0, by norm_num, by norm_num⟩
private theorem exists_1367 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 1367 :=
  ⟨2731, 1, 0, by norm_num, by norm_num⟩
private theorem exists_1368 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 1368 :=
  ⟨2731, 1, 1, by norm_num, by norm_num⟩
private theorem exists_1369 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 1369 :=
  ⟨2731, 2, 1, by norm_num, by norm_num⟩
private theorem exists_1370 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 1370 :=
  ⟨2729, 1, 2, by norm_num, by norm_num⟩
private theorem exists_1371 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 1371 :=
  ⟨2731, 1, 2, by norm_num, by norm_num⟩
private theorem exists_1372 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 1372 :=
  ⟨2741, 1, 0, by norm_num, by norm_num⟩
private theorem exists_1373 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 1373 :=
  ⟨2741, 1, 1, by norm_num, by norm_num⟩
private theorem exists_1374 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 1374 :=
  ⟨2719, 1, 3, by norm_num, by norm_num⟩
private theorem exists_1375 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 1375 :=
  ⟨2719, 2, 3, by norm_num, by norm_num⟩
private theorem exists_1376 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 1376 :=
  ⟨2749, 1, 0, by norm_num, by norm_num⟩
private theorem exists_1377 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 1377 :=
  ⟨2749, 1, 1, by norm_num, by norm_num⟩
private theorem exists_1378 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 1378 :=
  ⟨2753, 1, 0, by norm_num, by norm_num⟩
private theorem exists_1379 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 1379 :=
  ⟨2753, 1, 1, by norm_num, by norm_num⟩
private theorem exists_1380 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 1380 :=
  ⟨2749, 1, 2, by norm_num, by norm_num⟩
private theorem exists_1381 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 1381 :=
  ⟨2749, 2, 2, by norm_num, by norm_num⟩
private theorem exists_1382 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 1382 :=
  ⟨2753, 1, 2, by norm_num, by norm_num⟩
private theorem exists_1383 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 1383 :=
  ⟨2683, 1, 4, by norm_num, by norm_num⟩
private theorem exists_1384 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 1384 :=
  ⟨2683, 2, 4, by norm_num, by norm_num⟩
private theorem exists_1385 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 1385 :=
  ⟨2767, 1, 0, by norm_num, by norm_num⟩
private theorem exists_1386 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 1386 :=
  ⟨2767, 1, 1, by norm_num, by norm_num⟩
private theorem exists_1387 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 1387 :=
  ⟨2767, 2, 1, by norm_num, by norm_num⟩
private theorem exists_1388 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 1388 :=
  ⟨2693, 1, 4, by norm_num, by norm_num⟩
private theorem exists_1389 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 1389 :=
  ⟨2767, 1, 2, by norm_num, by norm_num⟩
private theorem exists_1390 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 1390 :=
  ⟨2777, 1, 0, by norm_num, by norm_num⟩
private theorem exists_1391 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 1391 :=
  ⟨2777, 1, 1, by norm_num, by norm_num⟩
private theorem exists_1392 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 1392 :=
  ⟨2539, 1, 5, by norm_num, by norm_num⟩
private theorem exists_1393 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 1393 :=
  ⟨2539, 2, 5, by norm_num, by norm_num⟩
private theorem exists_1394 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 1394 :=
  ⟨2777, 1, 2, by norm_num, by norm_num⟩
private theorem exists_1395 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 1395 :=
  ⟨2707, 1, 4, by norm_num, by norm_num⟩
private theorem exists_1396 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 1396 :=
  ⟨2789, 1, 0, by norm_num, by norm_num⟩
private theorem exists_1397 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 1397 :=
  ⟨2791, 1, 0, by norm_num, by norm_num⟩
private theorem exists_1398 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 1398 :=
  ⟨2791, 1, 1, by norm_num, by norm_num⟩
private theorem exists_1399 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 1399 :=
  ⟨2791, 2, 1, by norm_num, by norm_num⟩
private theorem exists_1400 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 1400 :=
  ⟨2797, 1, 0, by norm_num, by norm_num⟩
private theorem exists_1401 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 1401 :=
  ⟨2797, 1, 1, by norm_num, by norm_num⟩
private theorem exists_1402 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 1402 :=
  ⟨2801, 1, 0, by norm_num, by norm_num⟩
private theorem exists_1403 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 1403 :=
  ⟨2803, 1, 0, by norm_num, by norm_num⟩
private theorem exists_1404 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 1404 :=
  ⟨2803, 1, 1, by norm_num, by norm_num⟩
private theorem exists_1405 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 1405 :=
  ⟨2803, 2, 1, by norm_num, by norm_num⟩
private theorem exists_1406 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 1406 :=
  ⟨2801, 1, 2, by norm_num, by norm_num⟩
private theorem exists_1407 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 1407 :=
  ⟨2803, 1, 2, by norm_num, by norm_num⟩
private theorem exists_1408 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 1408 :=
  ⟨2803, 2, 2, by norm_num, by norm_num⟩
private theorem exists_1409 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 1409 :=
  ⟨2789, 1, 3, by norm_num, by norm_num⟩
private theorem exists_1410 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 1410 :=
  ⟨2791, 1, 3, by norm_num, by norm_num⟩
private theorem exists_1411 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 1411 :=
  ⟨2819, 1, 0, by norm_num, by norm_num⟩
private theorem exists_1412 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 1412 :=
  ⟨2819, 1, 1, by norm_num, by norm_num⟩
private theorem exists_1413 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 1413 :=
  ⟨2797, 1, 3, by norm_num, by norm_num⟩
private theorem exists_1414 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 1414 :=
  ⟨2797, 2, 3, by norm_num, by norm_num⟩
private theorem exists_1415 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 1415 :=
  ⟨2819, 1, 2, by norm_num, by norm_num⟩
private theorem exists_1416 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 1416 :=
  ⟨2803, 1, 3, by norm_num, by norm_num⟩
private theorem exists_1417 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 1417 :=
  ⟨2803, 2, 3, by norm_num, by norm_num⟩
private theorem exists_1418 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 1418 :=
  ⟨2833, 1, 0, by norm_num, by norm_num⟩
private theorem exists_1419 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 1419 :=
  ⟨2833, 1, 1, by norm_num, by norm_num⟩
private theorem exists_1420 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 1420 :=
  ⟨2837, 1, 0, by norm_num, by norm_num⟩
private theorem exists_1421 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 1421 :=
  ⟨2837, 1, 1, by norm_num, by norm_num⟩
private theorem exists_1422 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 1422 :=
  ⟨2833, 1, 2, by norm_num, by norm_num⟩
private theorem exists_1423 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 1423 :=
  ⟨2843, 1, 0, by norm_num, by norm_num⟩
private theorem exists_1424 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 1424 :=
  ⟨2843, 1, 1, by norm_num, by norm_num⟩
private theorem exists_1425 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 1425 :=
  ⟨2767, 1, 4, by norm_num, by norm_num⟩
private theorem exists_1426 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 1426 :=
  ⟨2767, 2, 4, by norm_num, by norm_num⟩
private theorem exists_1427 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 1427 :=
  ⟨2851, 1, 0, by norm_num, by norm_num⟩
private theorem exists_1428 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 1428 :=
  ⟨2851, 1, 1, by norm_num, by norm_num⟩
private theorem exists_1429 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 1429 :=
  ⟨2851, 2, 1, by norm_num, by norm_num⟩
private theorem exists_1430 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 1430 :=
  ⟨2857, 1, 0, by norm_num, by norm_num⟩
private theorem exists_1431 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 1431 :=
  ⟨2857, 1, 1, by norm_num, by norm_num⟩
private theorem exists_1432 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 1432 :=
  ⟨2861, 1, 0, by norm_num, by norm_num⟩
private theorem exists_1433 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 1433 :=
  ⟨2861, 1, 1, by norm_num, by norm_num⟩
private theorem exists_1434 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 1434 :=
  ⟨2857, 1, 2, by norm_num, by norm_num⟩
private theorem exists_1435 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 1435 :=
  ⟨2857, 2, 2, by norm_num, by norm_num⟩
private theorem exists_1436 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 1436 :=
  ⟨2861, 1, 2, by norm_num, by norm_num⟩
private theorem exists_1437 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 1437 :=
  ⟨2791, 1, 4, by norm_num, by norm_num⟩
private theorem exists_1438 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 1438 :=
  ⟨2791, 2, 4, by norm_num, by norm_num⟩
private theorem exists_1439 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 1439 :=
  ⟨2633, 1, 5, by norm_num, by norm_num⟩
private theorem exists_1440 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 1440 :=
  ⟨2851, 1, 3, by norm_num, by norm_num⟩
private theorem exists_1441 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 1441 :=
  ⟨2879, 1, 0, by norm_num, by norm_num⟩
private theorem exists_1442 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 1442 :=
  ⟨2879, 1, 1, by norm_num, by norm_num⟩
private theorem exists_1443 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 1443 :=
  ⟨2857, 1, 3, by norm_num, by norm_num⟩
private theorem exists_1444 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 1444 :=
  ⟨2857, 2, 3, by norm_num, by norm_num⟩
private theorem exists_1445 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 1445 :=
  ⟨2887, 1, 0, by norm_num, by norm_num⟩
private theorem exists_1446 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 1446 :=
  ⟨2887, 1, 1, by norm_num, by norm_num⟩
private theorem exists_1447 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 1447 :=
  ⟨2887, 2, 1, by norm_num, by norm_num⟩
private theorem exists_1448 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 1448 :=
  ⟨2887, 3, 0, by norm_num, by norm_num⟩
private theorem exists_1449 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 1449 :=
  ⟨2887, 1, 2, by norm_num, by norm_num⟩
private theorem exists_1450 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 1450 :=
  ⟨2897, 1, 0, by norm_num, by norm_num⟩
private theorem exists_1451 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 1451 :=
  ⟨2897, 1, 1, by norm_num, by norm_num⟩
private theorem exists_1452 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 1452 :=
  ⟨2659, 1, 5, by norm_num, by norm_num⟩
private theorem exists_1453 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 1453 :=
  ⟨2903, 1, 0, by norm_num, by norm_num⟩
private theorem exists_1454 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 1454 :=
  ⟨2903, 1, 1, by norm_num, by norm_num⟩
private theorem exists_1455 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 1455 :=
  ⟨2179, 1, 6, by norm_num, by norm_num⟩
private theorem exists_1456 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 1456 :=
  ⟨2909, 1, 0, by norm_num, by norm_num⟩
private theorem exists_1457 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 1457 :=
  ⟨2909, 1, 1, by norm_num, by norm_num⟩
private theorem exists_1458 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 1458 :=
  ⟨2887, 1, 3, by norm_num, by norm_num⟩
private theorem exists_1459 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 1459 :=
  ⟨2887, 2, 3, by norm_num, by norm_num⟩
private theorem exists_1460 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 1460 :=
  ⟨2917, 1, 0, by norm_num, by norm_num⟩
private theorem exists_1461 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 1461 :=
  ⟨2917, 1, 1, by norm_num, by norm_num⟩
private theorem exists_1462 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 1462 :=
  ⟨2917, 2, 1, by norm_num, by norm_num⟩
private theorem exists_1463 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 1463 :=
  ⟨2897, 1, 3, by norm_num, by norm_num⟩
private theorem exists_1464 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 1464 :=
  ⟨2917, 1, 2, by norm_num, by norm_num⟩
private theorem exists_1465 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 1465 :=
  ⟨2927, 1, 0, by norm_num, by norm_num⟩
private theorem exists_1466 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 1466 :=
  ⟨2927, 1, 1, by norm_num, by norm_num⟩
private theorem exists_1467 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 1467 :=
  ⟨2851, 1, 4, by norm_num, by norm_num⟩
private theorem exists_1468 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 1468 :=
  ⟨2851, 2, 4, by norm_num, by norm_num⟩
private theorem exists_1469 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 1469 :=
  ⟨2927, 1, 2, by norm_num, by norm_num⟩
private theorem exists_1470 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 1470 :=
  ⟨2857, 1, 4, by norm_num, by norm_num⟩
private theorem exists_1471 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 1471 :=
  ⟨2939, 1, 0, by norm_num, by norm_num⟩

private theorem block_1322_1346 (n : ℕ) (hlo : 1322 ≤ n) (hhi : n ≤ 1346) (h0 : 1 < n) :
    ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * n := by
  interval_cases n
  · exact exists_1322
  · exact exists_1323
  · exact exists_1324
  · exact exists_1325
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
private theorem block_1347_1371 (n : ℕ) (hlo : 1347 ≤ n) (hhi : n ≤ 1371) (h0 : 1 < n) :
    ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * n := by
  interval_cases n
  · exact exists_1347
  · exact exists_1348
  · exact exists_1349
  · exact exists_1350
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
private theorem block_1372_1396 (n : ℕ) (hlo : 1372 ≤ n) (hhi : n ≤ 1396) (h0 : 1 < n) :
    ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * n := by
  interval_cases n
  · exact exists_1372
  · exact exists_1373
  · exact exists_1374
  · exact exists_1375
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
private theorem block_1397_1421 (n : ℕ) (hlo : 1397 ≤ n) (hhi : n ≤ 1421) (h0 : 1 < n) :
    ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * n := by
  interval_cases n
  · exact exists_1397
  · exact exists_1398
  · exact exists_1399
  · exact exists_1400
  · exact exists_1401
  · exact exists_1402
  · exact exists_1403
  · exact exists_1404
  · exact exists_1405
  · exact exists_1406
  · exact exists_1407
  · exact exists_1408
  · exact exists_1409
  · exact exists_1410
  · exact exists_1411
  · exact exists_1412
  · exact exists_1413
  · exact exists_1414
  · exact exists_1415
  · exact exists_1416
  · exact exists_1417
  · exact exists_1418
  · exact exists_1419
  · exact exists_1420
  · exact exists_1421
private theorem block_1422_1446 (n : ℕ) (hlo : 1422 ≤ n) (hhi : n ≤ 1446) (h0 : 1 < n) :
    ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * n := by
  interval_cases n
  · exact exists_1422
  · exact exists_1423
  · exact exists_1424
  · exact exists_1425
  · exact exists_1426
  · exact exists_1427
  · exact exists_1428
  · exact exists_1429
  · exact exists_1430
  · exact exists_1431
  · exact exists_1432
  · exact exists_1433
  · exact exists_1434
  · exact exists_1435
  · exact exists_1436
  · exact exists_1437
  · exact exists_1438
  · exact exists_1439
  · exact exists_1440
  · exact exists_1441
  · exact exists_1442
  · exact exists_1443
  · exact exists_1444
  · exact exists_1445
  · exact exists_1446
private theorem block_1447_1471 (n : ℕ) (hlo : 1447 ≤ n) (hhi : n ≤ 1471) (h0 : 1 < n) :
    ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * n := by
  interval_cases n
  · exact exists_1447
  · exact exists_1448
  · exact exists_1449
  · exact exists_1450
  · exact exists_1451
  · exact exists_1452
  · exact exists_1453
  · exact exists_1454
  · exact exists_1455
  · exact exists_1456
  · exact exists_1457
  · exact exists_1458
  · exact exists_1459
  · exact exists_1460
  · exact exists_1461
  · exact exists_1462
  · exact exists_1463
  · exact exists_1464
  · exact exists_1465
  · exact exists_1466
  · exact exists_1467
  · exact exists_1468
  · exact exists_1469
  · exact exists_1470
  · exact exists_1471

private theorem of_range (n : ℕ) (hlo : 1322 ≤ n) (hN : n ≤ 1471) (h0 : 1 < n) :
    ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * n := by
  rcases Nat.lt_or_ge n 1347 with h1347 | h1347
  · exact block_1322_1346 n hlo (Nat.lt_succ_iff.mp h1347) h0
  rcases Nat.lt_or_ge n 1372 with h1372 | h1372
  · exact block_1347_1371 n h1347 (Nat.lt_succ_iff.mp h1372) h0
  rcases Nat.lt_or_ge n 1397 with h1397 | h1397
  · exact block_1372_1396 n h1372 (Nat.lt_succ_iff.mp h1397) h0
  rcases Nat.lt_or_ge n 1422 with h1422 | h1422
  · exact block_1397_1421 n h1397 (Nat.lt_succ_iff.mp h1422) h0
  rcases Nat.lt_or_ge n 1447 with h1447 | h1447
  · exact block_1422_1446 n h1422 (Nat.lt_succ_iff.mp h1447) h0
  exact block_1447_1471 n h1447 hN h0

def H1 : Prop := ∀ n : ℕ, 1321 < n → n ≤ 1471 → 1 < n → ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * n

def H2 : Prop := ∀ n : ℕ, 1471 < n → 1 < n → ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * n

theorem H1_holds : H1 := by
  intro n hlo hhi h0
  have hl : 1322 ≤ n := by omega
  exact of_range n hl hhi h0

theorem main : H1 → H2 → OMA.R_oeis_a303702_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 n hlo a0
  by_cases hle : n ≤ 1471
  · exact h1 n hlo hle a0
  · exact h2 n (by omega) a0

end OMA.R_oeis_a303702_R1_H2_R1_H2_R1_H2_R1_H2_R1

import OMAReductions.R_oeis_a185145_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
import Mathlib

/-! Threshold split for H2 of oeis-a185145.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1 at n = 1486 (cases in [1337, 1486]). -/

namespace OMA.R_oeis_a185145_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

private theorem exists_1337 (h1n : 1 ≤ 1337) : ∃ s : ℕ, (s - 1).Prime ∧ (s + 1).Prime ∧ (1337 * s - 1).Prime ∧ (1337 * s + 1).Prime := by
  exact ⟨810, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1338 (h1n : 1 ≤ 1338) : ∃ s : ℕ, (s - 1).Prime ∧ (s + 1).Prime ∧ (1338 * s - 1).Prime ∧ (1338 * s + 1).Prime := by
  exact ⟨1320, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1339 (h1n : 1 ≤ 1339) : ∃ s : ℕ, (s - 1).Prime ∧ (s + 1).Prime ∧ (1339 * s - 1).Prime ∧ (1339 * s + 1).Prime := by
  exact ⟨12, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1340 (h1n : 1 ≤ 1340) : ∃ s : ℕ, (s - 1).Prime ∧ (s + 1).Prime ∧ (1340 * s - 1).Prime ∧ (1340 * s + 1).Prime := by
  exact ⟨882, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1341 (h1n : 1 ≤ 1341) : ∃ s : ℕ, (s - 1).Prime ∧ (s + 1).Prime ∧ (1341 * s - 1).Prime ∧ (1341 * s + 1).Prime := by
  exact ⟨1092, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1342 (h1n : 1 ≤ 1342) : ∃ s : ℕ, (s - 1).Prime ∧ (s + 1).Prime ∧ (1342 * s - 1).Prime ∧ (1342 * s + 1).Prime := by
  exact ⟨180, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1343 (h1n : 1 ≤ 1343) : ∃ s : ℕ, (s - 1).Prime ∧ (s + 1).Prime ∧ (1343 * s - 1).Prime ∧ (1343 * s + 1).Prime := by
  exact ⟨150, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1344 (h1n : 1 ≤ 1344) : ∃ s : ℕ, (s - 1).Prime ∧ (s + 1).Prime ∧ (1344 * s - 1).Prime ∧ (1344 * s + 1).Prime := by
  exact ⟨102, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1345 (h1n : 1 ≤ 1345) : ∃ s : ℕ, (s - 1).Prime ∧ (s + 1).Prime ∧ (1345 * s - 1).Prime ∧ (1345 * s + 1).Prime := by
  exact ⟨12, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1346 (h1n : 1 ≤ 1346) : ∃ s : ℕ, (s - 1).Prime ∧ (s + 1).Prime ∧ (1346 * s - 1).Prime ∧ (1346 * s + 1).Prime := by
  exact ⟨42, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1347 (h1n : 1 ≤ 1347) : ∃ s : ℕ, (s - 1).Prime ∧ (s + 1).Prime ∧ (1347 * s - 1).Prime ∧ (1347 * s + 1).Prime := by
  exact ⟨11550, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1348 (h1n : 1 ≤ 1348) : ∃ s : ℕ, (s - 1).Prime ∧ (s + 1).Prime ∧ (1348 * s - 1).Prime ∧ (1348 * s + 1).Prime := by
  exact ⟨6, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1349 (h1n : 1 ≤ 1349) : ∃ s : ℕ, (s - 1).Prime ∧ (s + 1).Prime ∧ (1349 * s - 1).Prime ∧ (1349 * s + 1).Prime := by
  exact ⟨12, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1350 (h1n : 1 ≤ 1350) : ∃ s : ℕ, (s - 1).Prime ∧ (s + 1).Prime ∧ (1350 * s - 1).Prime ∧ (1350 * s + 1).Prime := by
  exact ⟨138, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1351 (h1n : 1 ≤ 1351) : ∃ s : ℕ, (s - 1).Prime ∧ (s + 1).Prime ∧ (1351 * s - 1).Prime ∧ (1351 * s + 1).Prime := by
  exact ⟨30, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1352 (h1n : 1 ≤ 1352) : ∃ s : ℕ, (s - 1).Prime ∧ (s + 1).Prime ∧ (1352 * s - 1).Prime ∧ (1352 * s + 1).Prime := by
  exact ⟨570, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1353 (h1n : 1 ≤ 1353) : ∃ s : ℕ, (s - 1).Prime ∧ (s + 1).Prime ∧ (1353 * s - 1).Prime ∧ (1353 * s + 1).Prime := by
  exact ⟨2550, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1354 (h1n : 1 ≤ 1354) : ∃ s : ℕ, (s - 1).Prime ∧ (s + 1).Prime ∧ (1354 * s - 1).Prime ∧ (1354 * s + 1).Prime := by
  exact ⟨18, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1355 (h1n : 1 ≤ 1355) : ∃ s : ℕ, (s - 1).Prime ∧ (s + 1).Prime ∧ (1355 * s - 1).Prime ∧ (1355 * s + 1).Prime := by
  exact ⟨42, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1356 (h1n : 1 ≤ 1356) : ∃ s : ℕ, (s - 1).Prime ∧ (s + 1).Prime ∧ (1356 * s - 1).Prime ∧ (1356 * s + 1).Prime := by
  exact ⟨138, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1357 (h1n : 1 ≤ 1357) : ∃ s : ℕ, (s - 1).Prime ∧ (s + 1).Prime ∧ (1357 * s - 1).Prime ∧ (1357 * s + 1).Prime := by
  exact ⟨1050, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1358 (h1n : 1 ≤ 1358) : ∃ s : ℕ, (s - 1).Prime ∧ (s + 1).Prime ∧ (1358 * s - 1).Prime ∧ (1358 * s + 1).Prime := by
  exact ⟨1620, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1359 (h1n : 1 ≤ 1359) : ∃ s : ℕ, (s - 1).Prime ∧ (s + 1).Prime ∧ (1359 * s - 1).Prime ∧ (1359 * s + 1).Prime := by
  exact ⟨72, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1360 (h1n : 1 ≤ 1360) : ∃ s : ℕ, (s - 1).Prime ∧ (s + 1).Prime ∧ (1360 * s - 1).Prime ∧ (1360 * s + 1).Prime := by
  exact ⟨282, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1361 (h1n : 1 ≤ 1361) : ∃ s : ℕ, (s - 1).Prime ∧ (s + 1).Prime ∧ (1361 * s - 1).Prime ∧ (1361 * s + 1).Prime := by
  exact ⟨108, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1362 (h1n : 1 ≤ 1362) : ∃ s : ℕ, (s - 1).Prime ∧ (s + 1).Prime ∧ (1362 * s - 1).Prime ∧ (1362 * s + 1).Prime := by
  exact ⟨150, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1363 (h1n : 1 ≤ 1363) : ∃ s : ℕ, (s - 1).Prime ∧ (s + 1).Prime ∧ (1363 * s - 1).Prime ∧ (1363 * s + 1).Prime := by
  exact ⟨3390, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1364 (h1n : 1 ≤ 1364) : ∃ s : ℕ, (s - 1).Prime ∧ (s + 1).Prime ∧ (1364 * s - 1).Prime ∧ (1364 * s + 1).Prime := by
  exact ⟨150, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1365 (h1n : 1 ≤ 1365) : ∃ s : ℕ, (s - 1).Prime ∧ (s + 1).Prime ∧ (1365 * s - 1).Prime ∧ (1365 * s + 1).Prime := by
  exact ⟨42, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1366 (h1n : 1 ≤ 1366) : ∃ s : ℕ, (s - 1).Prime ∧ (s + 1).Prime ∧ (1366 * s - 1).Prime ∧ (1366 * s + 1).Prime := by
  exact ⟨348, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1367 (h1n : 1 ≤ 1367) : ∃ s : ℕ, (s - 1).Prime ∧ (s + 1).Prime ∧ (1367 * s - 1).Prime ∧ (1367 * s + 1).Prime := by
  exact ⟨1290, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1368 (h1n : 1 ≤ 1368) : ∃ s : ℕ, (s - 1).Prime ∧ (s + 1).Prime ∧ (1368 * s - 1).Prime ∧ (1368 * s + 1).Prime := by
  exact ⟨11070, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1369 (h1n : 1 ≤ 1369) : ∃ s : ℕ, (s - 1).Prime ∧ (s + 1).Prime ∧ (1369 * s - 1).Prime ∧ (1369 * s + 1).Prime := by
  exact ⟨60, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1370 (h1n : 1 ≤ 1370) : ∃ s : ℕ, (s - 1).Prime ∧ (s + 1).Prime ∧ (1370 * s - 1).Prime ∧ (1370 * s + 1).Prime := by
  exact ⟨6, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1371 (h1n : 1 ≤ 1371) : ∃ s : ℕ, (s - 1).Prime ∧ (s + 1).Prime ∧ (1371 * s - 1).Prime ∧ (1371 * s + 1).Prime := by
  exact ⟨12, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1372 (h1n : 1 ≤ 1372) : ∃ s : ℕ, (s - 1).Prime ∧ (s + 1).Prime ∧ (1372 * s - 1).Prime ∧ (1372 * s + 1).Prime := by
  exact ⟨6, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1373 (h1n : 1 ≤ 1373) : ∃ s : ℕ, (s - 1).Prime ∧ (s + 1).Prime ∧ (1373 * s - 1).Prime ∧ (1373 * s + 1).Prime := by
  exact ⟨150, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1374 (h1n : 1 ≤ 1374) : ∃ s : ℕ, (s - 1).Prime ∧ (s + 1).Prime ∧ (1374 * s - 1).Prime ∧ (1374 * s + 1).Prime := by
  exact ⟨72, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1375 (h1n : 1 ≤ 1375) : ∃ s : ℕ, (s - 1).Prime ∧ (s + 1).Prime ∧ (1375 * s - 1).Prime ∧ (1375 * s + 1).Prime := by
  exact ⟨150, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1376 (h1n : 1 ≤ 1376) : ∃ s : ℕ, (s - 1).Prime ∧ (s + 1).Prime ∧ (1376 * s - 1).Prime ∧ (1376 * s + 1).Prime := by
  exact ⟨42, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1377 (h1n : 1 ≤ 1377) : ∃ s : ℕ, (s - 1).Prime ∧ (s + 1).Prime ∧ (1377 * s - 1).Prime ∧ (1377 * s + 1).Prime := by
  exact ⟨660, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1378 (h1n : 1 ≤ 1378) : ∃ s : ℕ, (s - 1).Prime ∧ (s + 1).Prime ∧ (1378 * s - 1).Prime ∧ (1378 * s + 1).Prime := by
  exact ⟨240, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1379 (h1n : 1 ≤ 1379) : ∃ s : ℕ, (s - 1).Prime ∧ (s + 1).Prime ∧ (1379 * s - 1).Prime ∧ (1379 * s + 1).Prime := by
  exact ⟨108, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1380 (h1n : 1 ≤ 1380) : ∃ s : ℕ, (s - 1).Prime ∧ (s + 1).Prime ∧ (1380 * s - 1).Prime ∧ (1380 * s + 1).Prime := by
  exact ⟨4, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1381 (h1n : 1 ≤ 1381) : ∃ s : ℕ, (s - 1).Prime ∧ (s + 1).Prime ∧ (1381 * s - 1).Prime ∧ (1381 * s + 1).Prime := by
  exact ⟨138, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1382 (h1n : 1 ≤ 1382) : ∃ s : ℕ, (s - 1).Prime ∧ (s + 1).Prime ∧ (1382 * s - 1).Prime ∧ (1382 * s + 1).Prime := by
  exact ⟨6, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1383 (h1n : 1 ≤ 1383) : ∃ s : ℕ, (s - 1).Prime ∧ (s + 1).Prime ∧ (1383 * s - 1).Prime ∧ (1383 * s + 1).Prime := by
  exact ⟨4050, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1384 (h1n : 1 ≤ 1384) : ∃ s : ℕ, (s - 1).Prime ∧ (s + 1).Prime ∧ (1384 * s - 1).Prime ∧ (1384 * s + 1).Prime := by
  exact ⟨30, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1385 (h1n : 1 ≤ 1385) : ∃ s : ℕ, (s - 1).Prime ∧ (s + 1).Prime ∧ (1385 * s - 1).Prime ∧ (1385 * s + 1).Prime := by
  exact ⟨42, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1386 (h1n : 1 ≤ 1386) : ∃ s : ℕ, (s - 1).Prime ∧ (s + 1).Prime ∧ (1386 * s - 1).Prime ∧ (1386 * s + 1).Prime := by
  exact ⟨12, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1387 (h1n : 1 ≤ 1387) : ∃ s : ℕ, (s - 1).Prime ∧ (s + 1).Prime ∧ (1387 * s - 1).Prime ∧ (1387 * s + 1).Prime := by
  exact ⟨30, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1388 (h1n : 1 ≤ 1388) : ∃ s : ℕ, (s - 1).Prime ∧ (s + 1).Prime ∧ (1388 * s - 1).Prime ∧ (1388 * s + 1).Prime := by
  exact ⟨2730, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1389 (h1n : 1 ≤ 1389) : ∃ s : ℕ, (s - 1).Prime ∧ (s + 1).Prime ∧ (1389 * s - 1).Prime ∧ (1389 * s + 1).Prime := by
  exact ⟨60, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1390 (h1n : 1 ≤ 1390) : ∃ s : ℕ, (s - 1).Prime ∧ (s + 1).Prime ∧ (1390 * s - 1).Prime ∧ (1390 * s + 1).Prime := by
  exact ⟨60, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1391 (h1n : 1 ≤ 1391) : ∃ s : ℕ, (s - 1).Prime ∧ (s + 1).Prime ∧ (1391 * s - 1).Prime ∧ (1391 * s + 1).Prime := by
  exact ⟨12, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1392 (h1n : 1 ≤ 1392) : ∃ s : ℕ, (s - 1).Prime ∧ (s + 1).Prime ∧ (1392 * s - 1).Prime ∧ (1392 * s + 1).Prime := by
  exact ⟨30, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1393 (h1n : 1 ≤ 1393) : ∃ s : ℕ, (s - 1).Prime ∧ (s + 1).Prime ∧ (1393 * s - 1).Prime ∧ (1393 * s + 1).Prime := by
  exact ⟨180, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1394 (h1n : 1 ≤ 1394) : ∃ s : ℕ, (s - 1).Prime ∧ (s + 1).Prime ∧ (1394 * s - 1).Prime ∧ (1394 * s + 1).Prime := by
  exact ⟨60, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1395 (h1n : 1 ≤ 1395) : ∃ s : ℕ, (s - 1).Prime ∧ (s + 1).Prime ∧ (1395 * s - 1).Prime ∧ (1395 * s + 1).Prime := by
  exact ⟨30, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1396 (h1n : 1 ≤ 1396) : ∃ s : ℕ, (s - 1).Prime ∧ (s + 1).Prime ∧ (1396 * s - 1).Prime ∧ (1396 * s + 1).Prime := by
  exact ⟨108, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1397 (h1n : 1 ≤ 1397) : ∃ s : ℕ, (s - 1).Prime ∧ (s + 1).Prime ∧ (1397 * s - 1).Prime ∧ (1397 * s + 1).Prime := by
  exact ⟨1620, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1398 (h1n : 1 ≤ 1398) : ∃ s : ℕ, (s - 1).Prime ∧ (s + 1).Prime ∧ (1398 * s - 1).Prime ∧ (1398 * s + 1).Prime := by
  exact ⟨6, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1399 (h1n : 1 ≤ 1399) : ∃ s : ℕ, (s - 1).Prime ∧ (s + 1).Prime ∧ (1399 * s - 1).Prime ∧ (1399 * s + 1).Prime := by
  exact ⟨102, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1400 (h1n : 1 ≤ 1400) : ∃ s : ℕ, (s - 1).Prime ∧ (s + 1).Prime ∧ (1400 * s - 1).Prime ∧ (1400 * s + 1).Prime := by
  exact ⟨72, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1401 (h1n : 1 ≤ 1401) : ∃ s : ℕ, (s - 1).Prime ∧ (s + 1).Prime ∧ (1401 * s - 1).Prime ∧ (1401 * s + 1).Prime := by
  exact ⟨60, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1402 (h1n : 1 ≤ 1402) : ∃ s : ℕ, (s - 1).Prime ∧ (s + 1).Prime ∧ (1402 * s - 1).Prime ∧ (1402 * s + 1).Prime := by
  exact ⟨5280, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1403 (h1n : 1 ≤ 1403) : ∃ s : ℕ, (s - 1).Prime ∧ (s + 1).Prime ∧ (1403 * s - 1).Prime ∧ (1403 * s + 1).Prime := by
  exact ⟨60, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1404 (h1n : 1 ≤ 1404) : ∃ s : ℕ, (s - 1).Prime ∧ (s + 1).Prime ∧ (1404 * s - 1).Prime ∧ (1404 * s + 1).Prime := by
  exact ⟨150, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1405 (h1n : 1 ≤ 1405) : ∃ s : ℕ, (s - 1).Prime ∧ (s + 1).Prime ∧ (1405 * s - 1).Prime ∧ (1405 * s + 1).Prime := by
  exact ⟨6, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1406 (h1n : 1 ≤ 1406) : ∃ s : ℕ, (s - 1).Prime ∧ (s + 1).Prime ∧ (1406 * s - 1).Prime ∧ (1406 * s + 1).Prime := by
  exact ⟨18, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1407 (h1n : 1 ≤ 1407) : ∃ s : ℕ, (s - 1).Prime ∧ (s + 1).Prime ∧ (1407 * s - 1).Prime ∧ (1407 * s + 1).Prime := by
  exact ⟨150, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1408 (h1n : 1 ≤ 1408) : ∃ s : ℕ, (s - 1).Prime ∧ (s + 1).Prime ∧ (1408 * s - 1).Prime ∧ (1408 * s + 1).Prime := by
  exact ⟨2970, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1409 (h1n : 1 ≤ 1409) : ∃ s : ℕ, (s - 1).Prime ∧ (s + 1).Prime ∧ (1409 * s - 1).Prime ∧ (1409 * s + 1).Prime := by
  exact ⟨240, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1410 (h1n : 1 ≤ 1410) : ∃ s : ℕ, (s - 1).Prime ∧ (s + 1).Prime ∧ (1410 * s - 1).Prime ∧ (1410 * s + 1).Prime := by
  exact ⟨4, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1411 (h1n : 1 ≤ 1411) : ∃ s : ℕ, (s - 1).Prime ∧ (s + 1).Prime ∧ (1411 * s - 1).Prime ∧ (1411 * s + 1).Prime := by
  exact ⟨228, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1412 (h1n : 1 ≤ 1412) : ∃ s : ℕ, (s - 1).Prime ∧ (s + 1).Prime ∧ (1412 * s - 1).Prime ∧ (1412 * s + 1).Prime := by
  exact ⟨4800, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1413 (h1n : 1 ≤ 1413) : ∃ s : ℕ, (s - 1).Prime ∧ (s + 1).Prime ∧ (1413 * s - 1).Prime ∧ (1413 * s + 1).Prime := by
  exact ⟨4, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1414 (h1n : 1 ≤ 1414) : ∃ s : ℕ, (s - 1).Prime ∧ (s + 1).Prime ∧ (1414 * s - 1).Prime ∧ (1414 * s + 1).Prime := by
  exact ⟨432, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1415 (h1n : 1 ≤ 1415) : ∃ s : ℕ, (s - 1).Prime ∧ (s + 1).Prime ∧ (1415 * s - 1).Prime ∧ (1415 * s + 1).Prime := by
  exact ⟨12, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1416 (h1n : 1 ≤ 1416) : ∃ s : ℕ, (s - 1).Prime ∧ (s + 1).Prime ∧ (1416 * s - 1).Prime ∧ (1416 * s + 1).Prime := by
  exact ⟨42, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1417 (h1n : 1 ≤ 1417) : ∃ s : ℕ, (s - 1).Prime ∧ (s + 1).Prime ∧ (1417 * s - 1).Prime ∧ (1417 * s + 1).Prime := by
  exact ⟨420, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1418 (h1n : 1 ≤ 1418) : ∃ s : ℕ, (s - 1).Prime ∧ (s + 1).Prime ∧ (1418 * s - 1).Prime ∧ (1418 * s + 1).Prime := by
  exact ⟨2790, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1419 (h1n : 1 ≤ 1419) : ∃ s : ℕ, (s - 1).Prime ∧ (s + 1).Prime ∧ (1419 * s - 1).Prime ∧ (1419 * s + 1).Prime := by
  exact ⟨12, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1420 (h1n : 1 ≤ 1420) : ∃ s : ℕ, (s - 1).Prime ∧ (s + 1).Prime ∧ (1420 * s - 1).Prime ∧ (1420 * s + 1).Prime := by
  exact ⟨60, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1421 (h1n : 1 ≤ 1421) : ∃ s : ℕ, (s - 1).Prime ∧ (s + 1).Prime ∧ (1421 * s - 1).Prime ∧ (1421 * s + 1).Prime := by
  exact ⟨18, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1422 (h1n : 1 ≤ 1422) : ∃ s : ℕ, (s - 1).Prime ∧ (s + 1).Prime ∧ (1422 * s - 1).Prime ∧ (1422 * s + 1).Prime := by
  exact ⟨570, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1423 (h1n : 1 ≤ 1423) : ∃ s : ℕ, (s - 1).Prime ∧ (s + 1).Prime ∧ (1423 * s - 1).Prime ∧ (1423 * s + 1).Prime := by
  exact ⟨6, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1424 (h1n : 1 ≤ 1424) : ∃ s : ℕ, (s - 1).Prime ∧ (s + 1).Prime ∧ (1424 * s - 1).Prime ∧ (1424 * s + 1).Prime := by
  exact ⟨270, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1425 (h1n : 1 ≤ 1425) : ∃ s : ℕ, (s - 1).Prime ∧ (s + 1).Prime ∧ (1425 * s - 1).Prime ∧ (1425 * s + 1).Prime := by
  exact ⟨462, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1426 (h1n : 1 ≤ 1426) : ∃ s : ℕ, (s - 1).Prime ∧ (s + 1).Prime ∧ (1426 * s - 1).Prime ∧ (1426 * s + 1).Prime := by
  exact ⟨240, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1427 (h1n : 1 ≤ 1427) : ∃ s : ℕ, (s - 1).Prime ∧ (s + 1).Prime ∧ (1427 * s - 1).Prime ∧ (1427 * s + 1).Prime := by
  exact ⟨60, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1428 (h1n : 1 ≤ 1428) : ∃ s : ℕ, (s - 1).Prime ∧ (s + 1).Prime ∧ (1428 * s - 1).Prime ∧ (1428 * s + 1).Prime := by
  exact ⟨30, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1429 (h1n : 1 ≤ 1429) : ∃ s : ℕ, (s - 1).Prime ∧ (s + 1).Prime ∧ (1429 * s - 1).Prime ∧ (1429 * s + 1).Prime := by
  exact ⟨102, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1430 (h1n : 1 ≤ 1430) : ∃ s : ℕ, (s - 1).Prime ∧ (s + 1).Prime ∧ (1430 * s - 1).Prime ∧ (1430 * s + 1).Prime := by
  exact ⟨30, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1431 (h1n : 1 ≤ 1431) : ∃ s : ℕ, (s - 1).Prime ∧ (s + 1).Prime ∧ (1431 * s - 1).Prime ∧ (1431 * s + 1).Prime := by
  exact ⟨42, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1432 (h1n : 1 ≤ 1432) : ∃ s : ℕ, (s - 1).Prime ∧ (s + 1).Prime ∧ (1432 * s - 1).Prime ∧ (1432 * s + 1).Prime := by
  exact ⟨1950, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1433 (h1n : 1 ≤ 1433) : ∃ s : ℕ, (s - 1).Prime ∧ (s + 1).Prime ∧ (1433 * s - 1).Prime ∧ (1433 * s + 1).Prime := by
  exact ⟨6, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1434 (h1n : 1 ≤ 1434) : ∃ s : ℕ, (s - 1).Prime ∧ (s + 1).Prime ∧ (1434 * s - 1).Prime ∧ (1434 * s + 1).Prime := by
  exact ⟨12, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1435 (h1n : 1 ≤ 1435) : ∃ s : ℕ, (s - 1).Prime ∧ (s + 1).Prime ∧ (1435 * s - 1).Prime ∧ (1435 * s + 1).Prime := by
  exact ⟨30, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1436 (h1n : 1 ≤ 1436) : ∃ s : ℕ, (s - 1).Prime ∧ (s + 1).Prime ∧ (1436 * s - 1).Prime ∧ (1436 * s + 1).Prime := by
  exact ⟨18, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1437 (h1n : 1 ≤ 1437) : ∃ s : ℕ, (s - 1).Prime ∧ (s + 1).Prime ∧ (1437 * s - 1).Prime ∧ (1437 * s + 1).Prime := by
  exact ⟨810, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1438 (h1n : 1 ≤ 1438) : ∃ s : ℕ, (s - 1).Prime ∧ (s + 1).Prime ∧ (1438 * s - 1).Prime ∧ (1438 * s + 1).Prime := by
  exact ⟨6, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1439 (h1n : 1 ≤ 1439) : ∃ s : ℕ, (s - 1).Prime ∧ (s + 1).Prime ∧ (1439 * s - 1).Prime ∧ (1439 * s + 1).Prime := by
  exact ⟨1032, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1440 (h1n : 1 ≤ 1440) : ∃ s : ℕ, (s - 1).Prime ∧ (s + 1).Prime ∧ (1440 * s - 1).Prime ∧ (1440 * s + 1).Prime := by
  exact ⟨198, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1441 (h1n : 1 ≤ 1441) : ∃ s : ℕ, (s - 1).Prime ∧ (s + 1).Prime ∧ (1441 * s - 1).Prime ∧ (1441 * s + 1).Prime := by
  exact ⟨12, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1442 (h1n : 1 ≤ 1442) : ∃ s : ℕ, (s - 1).Prime ∧ (s + 1).Prime ∧ (1442 * s - 1).Prime ∧ (1442 * s + 1).Prime := by
  exact ⟨420, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1443 (h1n : 1 ≤ 1443) : ∃ s : ℕ, (s - 1).Prime ∧ (s + 1).Prime ∧ (1443 * s - 1).Prime ∧ (1443 * s + 1).Prime := by
  exact ⟨660, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1444 (h1n : 1 ≤ 1444) : ∃ s : ℕ, (s - 1).Prime ∧ (s + 1).Prime ∧ (1444 * s - 1).Prime ∧ (1444 * s + 1).Prime := by
  exact ⟨30, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1445 (h1n : 1 ≤ 1445) : ∃ s : ℕ, (s - 1).Prime ∧ (s + 1).Prime ∧ (1445 * s - 1).Prime ∧ (1445 * s + 1).Prime := by
  exact ⟨108, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1446 (h1n : 1 ≤ 1446) : ∃ s : ℕ, (s - 1).Prime ∧ (s + 1).Prime ∧ (1446 * s - 1).Prime ∧ (1446 * s + 1).Prime := by
  exact ⟨150, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1447 (h1n : 1 ≤ 1447) : ∃ s : ℕ, (s - 1).Prime ∧ (s + 1).Prime ∧ (1447 * s - 1).Prime ∧ (1447 * s + 1).Prime := by
  exact ⟨13680, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1448 (h1n : 1 ≤ 1448) : ∃ s : ℕ, (s - 1).Prime ∧ (s + 1).Prime ∧ (1448 * s - 1).Prime ∧ (1448 * s + 1).Prime := by
  exact ⟨150, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1449 (h1n : 1 ≤ 1449) : ∃ s : ℕ, (s - 1).Prime ∧ (s + 1).Prime ∧ (1449 * s - 1).Prime ∧ (1449 * s + 1).Prime := by
  exact ⟨12, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1450 (h1n : 1 ≤ 1450) : ∃ s : ℕ, (s - 1).Prime ∧ (s + 1).Prime ∧ (1450 * s - 1).Prime ∧ (1450 * s + 1).Prime := by
  exact ⟨42, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1451 (h1n : 1 ≤ 1451) : ∃ s : ℕ, (s - 1).Prime ∧ (s + 1).Prime ∧ (1451 * s - 1).Prime ∧ (1451 * s + 1).Prime := by
  exact ⟨72, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1452 (h1n : 1 ≤ 1452) : ∃ s : ℕ, (s - 1).Prime ∧ (s + 1).Prime ∧ (1452 * s - 1).Prime ∧ (1452 * s + 1).Prime := by
  exact ⟨60, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1453 (h1n : 1 ≤ 1453) : ∃ s : ℕ, (s - 1).Prime ∧ (s + 1).Prime ∧ (1453 * s - 1).Prime ∧ (1453 * s + 1).Prime := by
  exact ⟨60, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1454 (h1n : 1 ≤ 1454) : ∃ s : ℕ, (s - 1).Prime ∧ (s + 1).Prime ∧ (1454 * s - 1).Prime ∧ (1454 * s + 1).Prime := by
  exact ⟨810, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1455 (h1n : 1 ≤ 1455) : ∃ s : ℕ, (s - 1).Prime ∧ (s + 1).Prime ∧ (1455 * s - 1).Prime ∧ (1455 * s + 1).Prime := by
  exact ⟨30, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1456 (h1n : 1 ≤ 1456) : ∃ s : ℕ, (s - 1).Prime ∧ (s + 1).Prime ∧ (1456 * s - 1).Prime ∧ (1456 * s + 1).Prime := by
  exact ⟨42, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1457 (h1n : 1 ≤ 1457) : ∃ s : ℕ, (s - 1).Prime ∧ (s + 1).Prime ∧ (1457 * s - 1).Prime ∧ (1457 * s + 1).Prime := by
  exact ⟨150, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1458 (h1n : 1 ≤ 1458) : ∃ s : ℕ, (s - 1).Prime ∧ (s + 1).Prime ∧ (1458 * s - 1).Prime ∧ (1458 * s + 1).Prime := by
  exact ⟨2340, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1459 (h1n : 1 ≤ 1459) : ∃ s : ℕ, (s - 1).Prime ∧ (s + 1).Prime ∧ (1459 * s - 1).Prime ∧ (1459 * s + 1).Prime := by
  exact ⟨18, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1460 (h1n : 1 ≤ 1460) : ∃ s : ℕ, (s - 1).Prime ∧ (s + 1).Prime ∧ (1460 * s - 1).Prime ∧ (1460 * s + 1).Prime := by
  exact ⟨1452, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1461 (h1n : 1 ≤ 1461) : ∃ s : ℕ, (s - 1).Prime ∧ (s + 1).Prime ∧ (1461 * s - 1).Prime ∧ (1461 * s + 1).Prime := by
  exact ⟨432, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1462 (h1n : 1 ≤ 1462) : ∃ s : ℕ, (s - 1).Prime ∧ (s + 1).Prime ∧ (1462 * s - 1).Prime ∧ (1462 * s + 1).Prime := by
  exact ⟨60, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1463 (h1n : 1 ≤ 1463) : ∃ s : ℕ, (s - 1).Prime ∧ (s + 1).Prime ∧ (1463 * s - 1).Prime ∧ (1463 * s + 1).Prime := by
  exact ⟨30, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1464 (h1n : 1 ≤ 1464) : ∃ s : ℕ, (s - 1).Prime ∧ (s + 1).Prime ∧ (1464 * s - 1).Prime ∧ (1464 * s + 1).Prime := by
  exact ⟨180, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1465 (h1n : 1 ≤ 1465) : ∃ s : ℕ, (s - 1).Prime ∧ (s + 1).Prime ∧ (1465 * s - 1).Prime ∧ (1465 * s + 1).Prime := by
  exact ⟨12, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1466 (h1n : 1 ≤ 1466) : ∃ s : ℕ, (s - 1).Prime ∧ (s + 1).Prime ∧ (1466 * s - 1).Prime ∧ (1466 * s + 1).Prime := by
  exact ⟨60, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1467 (h1n : 1 ≤ 1467) : ∃ s : ℕ, (s - 1).Prime ∧ (s + 1).Prime ∧ (1467 * s - 1).Prime ∧ (1467 * s + 1).Prime := by
  exact ⟨4, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1468 (h1n : 1 ≤ 1468) : ∃ s : ℕ, (s - 1).Prime ∧ (s + 1).Prime ∧ (1468 * s - 1).Prime ∧ (1468 * s + 1).Prime := by
  exact ⟨600, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1469 (h1n : 1 ≤ 1469) : ∃ s : ℕ, (s - 1).Prime ∧ (s + 1).Prime ∧ (1469 * s - 1).Prime ∧ (1469 * s + 1).Prime := by
  exact ⟨72, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1470 (h1n : 1 ≤ 1470) : ∃ s : ℕ, (s - 1).Prime ∧ (s + 1).Prime ∧ (1470 * s - 1).Prime ∧ (1470 * s + 1).Prime := by
  exact ⟨4, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1471 (h1n : 1 ≤ 1471) : ∃ s : ℕ, (s - 1).Prime ∧ (s + 1).Prime ∧ (1471 * s - 1).Prime ∧ (1471 * s + 1).Prime := by
  exact ⟨30, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1472 (h1n : 1 ≤ 1472) : ∃ s : ℕ, (s - 1).Prime ∧ (s + 1).Prime ∧ (1472 * s - 1).Prime ∧ (1472 * s + 1).Prime := by
  exact ⟨180, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1473 (h1n : 1 ≤ 1473) : ∃ s : ℕ, (s - 1).Prime ∧ (s + 1).Prime ∧ (1473 * s - 1).Prime ∧ (1473 * s + 1).Prime := by
  exact ⟨6, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1474 (h1n : 1 ≤ 1474) : ∃ s : ℕ, (s - 1).Prime ∧ (s + 1).Prime ∧ (1474 * s - 1).Prime ∧ (1474 * s + 1).Prime := by
  exact ⟨108, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1475 (h1n : 1 ≤ 1475) : ∃ s : ℕ, (s - 1).Prime ∧ (s + 1).Prime ∧ (1475 * s - 1).Prime ∧ (1475 * s + 1).Prime := by
  exact ⟨282, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1476 (h1n : 1 ≤ 1476) : ∃ s : ℕ, (s - 1).Prime ∧ (s + 1).Prime ∧ (1476 * s - 1).Prime ∧ (1476 * s + 1).Prime := by
  exact ⟨30, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1477 (h1n : 1 ≤ 1477) : ∃ s : ℕ, (s - 1).Prime ∧ (s + 1).Prime ∧ (1477 * s - 1).Prime ∧ (1477 * s + 1).Prime := by
  exact ⟨6, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1478 (h1n : 1 ≤ 1478) : ∃ s : ℕ, (s - 1).Prime ∧ (s + 1).Prime ∧ (1478 * s - 1).Prime ∧ (1478 * s + 1).Prime := by
  exact ⟨2310, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1479 (h1n : 1 ≤ 1479) : ∃ s : ℕ, (s - 1).Prime ∧ (s + 1).Prime ∧ (1479 * s - 1).Prime ∧ (1479 * s + 1).Prime := by
  exact ⟨12, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1480 (h1n : 1 ≤ 1480) : ∃ s : ℕ, (s - 1).Prime ∧ (s + 1).Prime ∧ (1480 * s - 1).Prime ∧ (1480 * s + 1).Prime := by
  exact ⟨60, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1481 (h1n : 1 ≤ 1481) : ∃ s : ℕ, (s - 1).Prime ∧ (s + 1).Prime ∧ (1481 * s - 1).Prime ∧ (1481 * s + 1).Prime := by
  exact ⟨150, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1482 (h1n : 1 ≤ 1482) : ∃ s : ℕ, (s - 1).Prime ∧ (s + 1).Prime ∧ (1482 * s - 1).Prime ∧ (1482 * s + 1).Prime := by
  exact ⟨4020, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1483 (h1n : 1 ≤ 1483) : ∃ s : ℕ, (s - 1).Prime ∧ (s + 1).Prime ∧ (1483 * s - 1).Prime ∧ (1483 * s + 1).Prime := by
  exact ⟨2310, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1484 (h1n : 1 ≤ 1484) : ∃ s : ℕ, (s - 1).Prime ∧ (s + 1).Prime ∧ (1484 * s - 1).Prime ∧ (1484 * s + 1).Prime := by
  exact ⟨18, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1485 (h1n : 1 ≤ 1485) : ∃ s : ℕ, (s - 1).Prime ∧ (s + 1).Prime ∧ (1485 * s - 1).Prime ∧ (1485 * s + 1).Prime := by
  exact ⟨18, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1486 (h1n : 1 ≤ 1486) : ∃ s : ℕ, (s - 1).Prime ∧ (s + 1).Prime ∧ (1486 * s - 1).Prime ∧ (1486 * s + 1).Prime := by
  exact ⟨180, by norm_num, by norm_num, by norm_num, by norm_num⟩

private theorem block_1337_1361 (n : ℕ) (hlo : 1337 ≤ n) (hhi : n ≤ 1361) (h0 : 1 ≤ n) :
    ∃ s : ℕ, (s - 1).Prime ∧ (s + 1).Prime ∧ (n * s - 1).Prime ∧ (n * s + 1).Prime := by
  interval_cases n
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
private theorem block_1362_1386 (n : ℕ) (hlo : 1362 ≤ n) (hhi : n ≤ 1386) (h0 : 1 ≤ n) :
    ∃ s : ℕ, (s - 1).Prime ∧ (s + 1).Prime ∧ (n * s - 1).Prime ∧ (n * s + 1).Prime := by
  interval_cases n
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
private theorem block_1387_1411 (n : ℕ) (hlo : 1387 ≤ n) (hhi : n ≤ 1411) (h0 : 1 ≤ n) :
    ∃ s : ℕ, (s - 1).Prime ∧ (s + 1).Prime ∧ (n * s - 1).Prime ∧ (n * s + 1).Prime := by
  interval_cases n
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
private theorem block_1412_1436 (n : ℕ) (hlo : 1412 ≤ n) (hhi : n ≤ 1436) (h0 : 1 ≤ n) :
    ∃ s : ℕ, (s - 1).Prime ∧ (s + 1).Prime ∧ (n * s - 1).Prime ∧ (n * s + 1).Prime := by
  interval_cases n
  · exact exists_1412 h0
  · exact exists_1413 h0
  · exact exists_1414 h0
  · exact exists_1415 h0
  · exact exists_1416 h0
  · exact exists_1417 h0
  · exact exists_1418 h0
  · exact exists_1419 h0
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
private theorem block_1437_1461 (n : ℕ) (hlo : 1437 ≤ n) (hhi : n ≤ 1461) (h0 : 1 ≤ n) :
    ∃ s : ℕ, (s - 1).Prime ∧ (s + 1).Prime ∧ (n * s - 1).Prime ∧ (n * s + 1).Prime := by
  interval_cases n
  · exact exists_1437 h0
  · exact exists_1438 h0
  · exact exists_1439 h0
  · exact exists_1440 h0
  · exact exists_1441 h0
  · exact exists_1442 h0
  · exact exists_1443 h0
  · exact exists_1444 h0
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
private theorem block_1462_1486 (n : ℕ) (hlo : 1462 ≤ n) (hhi : n ≤ 1486) (h0 : 1 ≤ n) :
    ∃ s : ℕ, (s - 1).Prime ∧ (s + 1).Prime ∧ (n * s - 1).Prime ∧ (n * s + 1).Prime := by
  interval_cases n
  · exact exists_1462 h0
  · exact exists_1463 h0
  · exact exists_1464 h0
  · exact exists_1465 h0
  · exact exists_1466 h0
  · exact exists_1467 h0
  · exact exists_1468 h0
  · exact exists_1469 h0
  · exact exists_1470 h0
  · exact exists_1471 h0
  · exact exists_1472 h0
  · exact exists_1473 h0
  · exact exists_1474 h0
  · exact exists_1475 h0
  · exact exists_1476 h0
  · exact exists_1477 h0
  · exact exists_1478 h0
  · exact exists_1479 h0
  · exact exists_1480 h0
  · exact exists_1481 h0
  · exact exists_1482 h0
  · exact exists_1483 h0
  · exact exists_1484 h0
  · exact exists_1485 h0
  · exact exists_1486 h0

private theorem of_range (n : ℕ) (hlo : 1337 ≤ n) (hN : n ≤ 1486) (h0 : 1 ≤ n) :
    ∃ s : ℕ, (s - 1).Prime ∧ (s + 1).Prime ∧ (n * s - 1).Prime ∧ (n * s + 1).Prime := by
  rcases Nat.lt_or_ge n 1362 with h1362 | h1362
  · exact block_1337_1361 n hlo (Nat.lt_succ_iff.mp h1362) h0
  rcases Nat.lt_or_ge n 1387 with h1387 | h1387
  · exact block_1362_1386 n h1362 (Nat.lt_succ_iff.mp h1387) h0
  rcases Nat.lt_or_ge n 1412 with h1412 | h1412
  · exact block_1387_1411 n h1387 (Nat.lt_succ_iff.mp h1412) h0
  rcases Nat.lt_or_ge n 1437 with h1437 | h1437
  · exact block_1412_1436 n h1412 (Nat.lt_succ_iff.mp h1437) h0
  rcases Nat.lt_or_ge n 1462 with h1462 | h1462
  · exact block_1437_1461 n h1437 (Nat.lt_succ_iff.mp h1462) h0
  exact block_1462_1486 n h1462 hN h0

def H1 : Prop := ∀ n : ℕ, 1336 < n → n ≤ 1486 → 1 ≤ n → ∃ s : ℕ, (s - 1).Prime ∧ (s + 1).Prime ∧ (n * s - 1).Prime ∧ (n * s + 1).Prime

def H2 : Prop := ∀ n : ℕ, 1486 < n → 1 ≤ n → ∃ s : ℕ, (s - 1).Prime ∧ (s + 1).Prime ∧ (n * s - 1).Prime ∧ (n * s + 1).Prime

theorem H1_holds : H1 := by
  intro n hlo hhi h0
  have hl : 1337 ≤ n := by omega
  exact of_range n hl hhi h0

theorem main : H1 → H2 → OMA.R_oeis_a185145_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 n hlo a0
  by_cases hle : n ≤ 1486
  · exact h1 n hlo hle a0
  · exact h2 n (by omega) a0

end OMA.R_oeis_a185145_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

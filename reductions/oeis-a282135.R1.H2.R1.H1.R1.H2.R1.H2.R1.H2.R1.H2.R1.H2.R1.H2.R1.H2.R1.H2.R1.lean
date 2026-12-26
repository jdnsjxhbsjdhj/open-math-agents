import OMAReductions.R_oeis_a282135_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
import Mathlib

/-! Threshold split for H2 of oeis-a282135.R1.H2.R1.H1.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1 at k = 1501 (cases in [1352, 1501]). -/

namespace OMA.R_oeis_a282135_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

private theorem exists_1352 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 1352 :=
  ⟨3, 1348, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1353 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 1353 :=
  ⟨1, 1351, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1354 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 1354 :=
  ⟨1, 1352, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1355 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 1355 :=
  ⟨1, 1353, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1356 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 1356 :=
  ⟨2, 1353, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1357 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 1357 :=
  ⟨3, 1353, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1358 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 1358 :=
  ⟨5, 1352, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1359 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 1359 :=
  ⟨1, 1357, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1360 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 1360 :=
  ⟨2, 1357, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1361 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 1361 :=
  ⟨3, 1357, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1362 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 1362 :=
  ⟨10, 1351, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1363 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 1363 :=
  ⟨1, 1361, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1364 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 1364 :=
  ⟨2, 1361, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1365 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 1365 :=
  ⟨3, 1361, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1366 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 1366 :=
  ⟨12, 1353, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1367 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 1367 :=
  ⟨5, 1361, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1368 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 1368 :=
  ⟨6, 1361, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1369 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 1369 :=
  ⟨7, 1361, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1370 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 1370 :=
  ⟨12, 1357, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1371 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 1371 :=
  ⟨1, 1369, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1372 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 1372 :=
  ⟨2, 1369, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1373 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 1373 :=
  ⟨1, 1371, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1374 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 1374 :=
  ⟨1, 1372, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1375 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 1375 :=
  ⟨1, 1373, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1376 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 1376 :=
  ⟨2, 1373, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1377 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 1377 :=
  ⟨3, 1373, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1378 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 1378 :=
  ⟨5, 1372, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1379 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 1379 :=
  ⟨5, 1373, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1380 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 1380 :=
  ⟨1, 1378, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1381 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 1381 :=
  ⟨2, 1378, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1382 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 1382 :=
  ⟨3, 1378, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1383 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 1383 :=
  ⟨1, 1381, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1384 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 1384 :=
  ⟨1, 1382, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1385 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 1385 :=
  ⟨2, 1382, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1386 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 1386 :=
  ⟨3, 1382, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1387 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 1387 :=
  ⟨5, 1381, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1388 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 1388 :=
  ⟨5, 1382, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1389 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 1389 :=
  ⟨6, 1382, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1390 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 1390 :=
  ⟨7, 1382, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1391 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 1391 :=
  ⟨12, 1378, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1392 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 1392 :=
  ⟨10, 1381, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1393 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 1393 :=
  ⟨10, 1382, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1394 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 1394 :=
  ⟨11, 1382, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1395 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 1395 :=
  ⟨1, 1393, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1396 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 1396 :=
  ⟨1, 1394, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1397 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 1397 :=
  ⟨2, 1394, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1398 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 1398 :=
  ⟨3, 1394, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1399 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 1399 :=
  ⟨1, 1397, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1400 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 1400 :=
  ⟨2, 1397, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1401 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 1401 :=
  ⟨3, 1397, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1402 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 1402 :=
  ⟨7, 1394, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1403 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 1403 :=
  ⟨5, 1397, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1404 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 1404 :=
  ⟨6, 1397, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1405 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 1405 :=
  ⟨1, 1403, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1406 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 1406 :=
  ⟨1, 1404, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1407 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 1407 :=
  ⟨2, 1404, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1408 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 1408 :=
  ⟨3, 1404, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1409 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 1409 :=
  ⟨1, 1407, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1410 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 1410 :=
  ⟨2, 1407, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1411 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 1411 :=
  ⟨3, 1407, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1412 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 1412 :=
  ⟨7, 1404, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1413 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 1413 :=
  ⟨5, 1407, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1414 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 1414 :=
  ⟨6, 1407, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1415 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 1415 :=
  ⟨7, 1407, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1416 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 1416 :=
  ⟨11, 1404, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1417 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 1417 :=
  ⟨12, 1404, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1418 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 1418 :=
  ⟨1, 1416, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1419 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 1419 :=
  ⟨2, 1416, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1420 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 1420 :=
  ⟨1, 1418, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1421 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 1421 :=
  ⟨2, 1418, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1422 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 1422 :=
  ⟨3, 1418, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1423 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 1423 :=
  ⟨6, 1416, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1424 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 1424 :=
  ⟨1, 1422, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1425 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 1425 :=
  ⟨1, 1423, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1426 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 1426 :=
  ⟨2, 1423, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1427 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 1427 :=
  ⟨3, 1423, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1428 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 1428 :=
  ⟨5, 1422, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1429 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 1429 :=
  ⟨5, 1423, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1430 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 1430 :=
  ⟨1, 1428, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1431 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 1431 :=
  ⟨2, 1428, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1432 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 1432 :=
  ⟨3, 1428, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1433 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 1433 :=
  ⟨10, 1422, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1434 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 1434 :=
  ⟨1, 1432, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1435 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 1435 :=
  ⟨2, 1432, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1436 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 1436 :=
  ⟨1, 1434, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1437 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 1437 :=
  ⟨2, 1434, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1438 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 1438 :=
  ⟨3, 1434, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1439 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 1439 :=
  ⟨1, 1437, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1440 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 1440 :=
  ⟨2, 1437, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1441 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 1441 :=
  ⟨3, 1437, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1442 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 1442 :=
  ⟨7, 1434, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1443 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 1443 :=
  ⟨5, 1437, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1444 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 1444 :=
  ⟨6, 1437, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1445 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 1445 :=
  ⟨1, 1443, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1446 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 1446 :=
  ⟨1, 1444, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1447 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 1447 :=
  ⟨2, 1444, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1448 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 1448 :=
  ⟨1, 1446, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1449 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 1449 :=
  ⟨2, 1446, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1450 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 1450 :=
  ⟨1, 1448, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1451 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 1451 :=
  ⟨1, 1449, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1452 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 1452 :=
  ⟨2, 1449, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1453 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 1453 :=
  ⟨3, 1449, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1454 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 1454 :=
  ⟨5, 1448, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1455 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 1455 :=
  ⟨5, 1449, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1456 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 1456 :=
  ⟨6, 1449, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1457 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 1457 :=
  ⟨7, 1449, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1458 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 1458 :=
  ⟨1, 1456, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1459 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 1459 :=
  ⟨1, 1457, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1460 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 1460 :=
  ⟨1, 1458, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1461 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 1461 :=
  ⟨2, 1458, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1462 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 1462 :=
  ⟨3, 1458, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1463 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 1463 :=
  ⟨5, 1457, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1464 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 1464 :=
  ⟨5, 1458, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1465 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 1465 :=
  ⟨1, 1463, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1466 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 1466 :=
  ⟨2, 1463, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1467 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 1467 :=
  ⟨3, 1463, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1468 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 1468 :=
  ⟨10, 1457, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1469 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 1469 :=
  ⟨1, 1467, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1470 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 1470 :=
  ⟨2, 1467, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1471 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 1471 :=
  ⟨1, 1469, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1472 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 1472 :=
  ⟨2, 1469, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1473 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 1473 :=
  ⟨1, 1471, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1474 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 1474 :=
  ⟨1, 1472, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1475 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 1475 :=
  ⟨2, 1472, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1476 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 1476 :=
  ⟨1, 1474, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1477 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 1477 :=
  ⟨2, 1474, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1478 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 1478 :=
  ⟨1, 1476, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1479 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 1479 :=
  ⟨1, 1477, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1480 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 1480 :=
  ⟨2, 1477, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1481 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 1481 :=
  ⟨3, 1477, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1482 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 1482 :=
  ⟨5, 1476, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1483 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 1483 :=
  ⟨5, 1477, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1484 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 1484 :=
  ⟨6, 1477, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1485 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 1485 :=
  ⟨7, 1477, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1486 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 1486 :=
  ⟨11, 1474, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1487 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 1487 :=
  ⟨10, 1476, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1488 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 1488 :=
  ⟨10, 1477, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1489 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 1489 :=
  ⟨11, 1477, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1490 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 1490 :=
  ⟨1, 1488, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1491 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 1491 :=
  ⟨2, 1488, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1492 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 1492 :=
  ⟨3, 1488, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1493 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 1493 :=
  ⟨1, 1491, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1494 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 1494 :=
  ⟨2, 1491, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1495 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 1495 :=
  ⟨1, 1493, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1496 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 1496 :=
  ⟨1, 1494, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1497 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 1497 :=
  ⟨2, 1494, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1498 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 1498 :=
  ⟨3, 1494, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1499 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 1499 :=
  ⟨5, 1493, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1500 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 1500 :=
  ⟨5, 1494, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1501 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 1501 :=
  ⟨1, 1499, by norm_num, by norm_num, by norm_num⟩

private theorem block_1352_1376 (k : ℕ) (hlo : 1352 ≤ k) (hhi : k ≤ 1376) :
    ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = k := by
  interval_cases k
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
  · exact exists_1376
private theorem block_1377_1401 (k : ℕ) (hlo : 1377 ≤ k) (hhi : k ≤ 1401) :
    ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = k := by
  interval_cases k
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
  · exact exists_1401
private theorem block_1402_1426 (k : ℕ) (hlo : 1402 ≤ k) (hhi : k ≤ 1426) :
    ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = k := by
  interval_cases k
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
  · exact exists_1422
  · exact exists_1423
  · exact exists_1424
  · exact exists_1425
  · exact exists_1426
private theorem block_1427_1451 (k : ℕ) (hlo : 1427 ≤ k) (hhi : k ≤ 1451) :
    ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = k := by
  interval_cases k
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
  · exact exists_1447
  · exact exists_1448
  · exact exists_1449
  · exact exists_1450
  · exact exists_1451
private theorem block_1452_1476 (k : ℕ) (hlo : 1452 ≤ k) (hhi : k ≤ 1476) :
    ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = k := by
  interval_cases k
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
  · exact exists_1472
  · exact exists_1473
  · exact exists_1474
  · exact exists_1475
  · exact exists_1476
private theorem block_1477_1501 (k : ℕ) (hlo : 1477 ≤ k) (hhi : k ≤ 1501) :
    ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = k := by
  interval_cases k
  · exact exists_1477
  · exact exists_1478
  · exact exists_1479
  · exact exists_1480
  · exact exists_1481
  · exact exists_1482
  · exact exists_1483
  · exact exists_1484
  · exact exists_1485
  · exact exists_1486
  · exact exists_1487
  · exact exists_1488
  · exact exists_1489
  · exact exists_1490
  · exact exists_1491
  · exact exists_1492
  · exact exists_1493
  · exact exists_1494
  · exact exists_1495
  · exact exists_1496
  · exact exists_1497
  · exact exists_1498
  · exact exists_1499
  · exact exists_1500
  · exact exists_1501

private theorem of_range (k : ℕ) (hlo : 1352 ≤ k) (hN : k ≤ 1501) :
    ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = k := by
  rcases Nat.lt_or_ge k 1377 with h1377 | h1377
  · exact block_1352_1376 k hlo (Nat.lt_succ_iff.mp h1377)
  rcases Nat.lt_or_ge k 1402 with h1402 | h1402
  · exact block_1377_1401 k h1377 (Nat.lt_succ_iff.mp h1402)
  rcases Nat.lt_or_ge k 1427 with h1427 | h1427
  · exact block_1402_1426 k h1402 (Nat.lt_succ_iff.mp h1427)
  rcases Nat.lt_or_ge k 1452 with h1452 | h1452
  · exact block_1427_1451 k h1427 (Nat.lt_succ_iff.mp h1452)
  rcases Nat.lt_or_ge k 1477 with h1477 | h1477
  · exact block_1452_1476 k h1452 (Nat.lt_succ_iff.mp h1477)
  exact block_1477_1501 k h1477 hN

def H1 : Prop := ∀ k : ℕ, 1351 < k → k ≤ 1501 → ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = k

def H2 : Prop := ∀ k : ℕ, 1501 < k → ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = k

theorem H1_holds : H1 := by
  intro k hlo hhi
  have hl : 1352 ≤ k := by omega
  exact of_range k hl hhi

theorem main : H1 → H2 → OMA.R_oeis_a282135_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 k hlo
  by_cases hle : k ≤ 1501
  · exact h1 k hlo hle
  · exact h2 k (by omega)

end OMA.R_oeis_a282135_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

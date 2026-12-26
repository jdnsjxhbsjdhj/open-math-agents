import OMAReductions.R_oeis_a018888_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
import Mathlib

/-! Threshold split for H2 of oeis-a018888.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1 at n = 1504 (cases in [1355, 1504]). -/

namespace OMA.R_oeis_a018888_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

open OMA.S_oeis_a018888

private theorem exists_1355 (h8 : ¬ 8 ∣ 1355) : SumSevenCubes 1355 :=
  ⟨![11, 2, 2, 2, 0, 0, 0], by simp [Fin.sum_univ_succ]⟩
private theorem exists_1356 (h8 : ¬ 8 ∣ 1356) : SumSevenCubes 1356 :=
  ⟨![11, 2, 2, 2, 1, 0, 0], by simp [Fin.sum_univ_succ]⟩
private theorem exists_1357 (h8 : ¬ 8 ∣ 1357) : SumSevenCubes 1357 :=
  ⟨![11, 2, 2, 2, 1, 1, 0], by simp [Fin.sum_univ_succ]⟩
private theorem exists_1358 (h8 : ¬ 8 ∣ 1358) : SumSevenCubes 1358 :=
  ⟨![11, 3, 0, 0, 0, 0, 0], by simp [Fin.sum_univ_succ]⟩
private theorem exists_1359 (h8 : ¬ 8 ∣ 1359) : SumSevenCubes 1359 :=
  ⟨![11, 3, 1, 0, 0, 0, 0], by simp [Fin.sum_univ_succ]⟩
private theorem exists_1360 (h8 : ¬ 8 ∣ 1360) : SumSevenCubes 1360 :=
  absurd (by decide) h8
private theorem exists_1361 (h8 : ¬ 8 ∣ 1361) : SumSevenCubes 1361 :=
  ⟨![11, 3, 1, 1, 1, 0, 0], by simp [Fin.sum_univ_succ]⟩
private theorem exists_1362 (h8 : ¬ 8 ∣ 1362) : SumSevenCubes 1362 :=
  ⟨![11, 3, 1, 1, 1, 1, 0], by simp [Fin.sum_univ_succ]⟩
private theorem exists_1363 (h8 : ¬ 8 ∣ 1363) : SumSevenCubes 1363 :=
  ⟨![11, 3, 1, 1, 1, 1, 1], by simp [Fin.sum_univ_succ]⟩
private theorem exists_1364 (h8 : ¬ 8 ∣ 1364) : SumSevenCubes 1364 :=
  ⟨![11, 2, 2, 2, 2, 1, 0], by simp [Fin.sum_univ_succ]⟩
private theorem exists_1365 (h8 : ¬ 8 ∣ 1365) : SumSevenCubes 1365 :=
  ⟨![11, 2, 2, 2, 2, 1, 1], by simp [Fin.sum_univ_succ]⟩
private theorem exists_1366 (h8 : ¬ 8 ∣ 1366) : SumSevenCubes 1366 :=
  ⟨![11, 3, 2, 0, 0, 0, 0], by simp [Fin.sum_univ_succ]⟩
private theorem exists_1367 (h8 : ¬ 8 ∣ 1367) : SumSevenCubes 1367 :=
  ⟨![11, 3, 2, 1, 0, 0, 0], by simp [Fin.sum_univ_succ]⟩
private theorem exists_1368 (h8 : ¬ 8 ∣ 1368) : SumSevenCubes 1368 :=
  absurd (by decide) h8
private theorem exists_1369 (h8 : ¬ 8 ∣ 1369) : SumSevenCubes 1369 :=
  ⟨![11, 3, 2, 1, 1, 1, 0], by simp [Fin.sum_univ_succ]⟩
private theorem exists_1370 (h8 : ¬ 8 ∣ 1370) : SumSevenCubes 1370 :=
  ⟨![11, 3, 2, 1, 1, 1, 1], by simp [Fin.sum_univ_succ]⟩
private theorem exists_1371 (h8 : ¬ 8 ∣ 1371) : SumSevenCubes 1371 :=
  ⟨![11, 2, 2, 2, 2, 2, 0], by simp [Fin.sum_univ_succ]⟩
private theorem exists_1372 (h8 : ¬ 8 ∣ 1372) : SumSevenCubes 1372 :=
  ⟨![11, 2, 2, 2, 2, 2, 1], by simp [Fin.sum_univ_succ]⟩
private theorem exists_1373 (h8 : ¬ 8 ∣ 1373) : SumSevenCubes 1373 :=
  ⟨![10, 7, 3, 1, 1, 1, 0], by simp [Fin.sum_univ_succ]⟩
private theorem exists_1374 (h8 : ¬ 8 ∣ 1374) : SumSevenCubes 1374 :=
  ⟨![11, 3, 2, 2, 0, 0, 0], by simp [Fin.sum_univ_succ]⟩
private theorem exists_1375 (h8 : ¬ 8 ∣ 1375) : SumSevenCubes 1375 :=
  ⟨![11, 3, 2, 2, 1, 0, 0], by simp [Fin.sum_univ_succ]⟩
private theorem exists_1376 (h8 : ¬ 8 ∣ 1376) : SumSevenCubes 1376 :=
  absurd (by decide) h8
private theorem exists_1377 (h8 : ¬ 8 ∣ 1377) : SumSevenCubes 1377 :=
  ⟨![11, 3, 2, 2, 1, 1, 1], by simp [Fin.sum_univ_succ]⟩
private theorem exists_1378 (h8 : ¬ 8 ∣ 1378) : SumSevenCubes 1378 :=
  ⟨![10, 7, 3, 2, 0, 0, 0], by simp [Fin.sum_univ_succ]⟩
private theorem exists_1379 (h8 : ¬ 8 ∣ 1379) : SumSevenCubes 1379 :=
  ⟨![11, 2, 2, 2, 2, 2, 2], by simp [Fin.sum_univ_succ]⟩
private theorem exists_1380 (h8 : ¬ 8 ∣ 1380) : SumSevenCubes 1380 :=
  ⟨![10, 7, 3, 2, 1, 1, 0], by simp [Fin.sum_univ_succ]⟩
private theorem exists_1381 (h8 : ¬ 8 ∣ 1381) : SumSevenCubes 1381 :=
  ⟨![10, 7, 3, 2, 1, 1, 1], by simp [Fin.sum_univ_succ]⟩
private theorem exists_1382 (h8 : ¬ 8 ∣ 1382) : SumSevenCubes 1382 :=
  ⟨![11, 3, 2, 2, 2, 0, 0], by simp [Fin.sum_univ_succ]⟩
private theorem exists_1383 (h8 : ¬ 8 ∣ 1383) : SumSevenCubes 1383 :=
  ⟨![11, 3, 2, 2, 2, 1, 0], by simp [Fin.sum_univ_succ]⟩
private theorem exists_1384 (h8 : ¬ 8 ∣ 1384) : SumSevenCubes 1384 :=
  absurd (by decide) h8
private theorem exists_1385 (h8 : ¬ 8 ∣ 1385) : SumSevenCubes 1385 :=
  ⟨![11, 3, 3, 0, 0, 0, 0], by simp [Fin.sum_univ_succ]⟩
private theorem exists_1386 (h8 : ¬ 8 ∣ 1386) : SumSevenCubes 1386 :=
  ⟨![11, 3, 3, 1, 0, 0, 0], by simp [Fin.sum_univ_succ]⟩
private theorem exists_1387 (h8 : ¬ 8 ∣ 1387) : SumSevenCubes 1387 :=
  ⟨![11, 3, 3, 1, 1, 0, 0], by simp [Fin.sum_univ_succ]⟩
private theorem exists_1388 (h8 : ¬ 8 ∣ 1388) : SumSevenCubes 1388 :=
  ⟨![11, 3, 3, 1, 1, 1, 0], by simp [Fin.sum_univ_succ]⟩
private theorem exists_1389 (h8 : ¬ 8 ∣ 1389) : SumSevenCubes 1389 :=
  ⟨![11, 3, 3, 1, 1, 1, 1], by simp [Fin.sum_univ_succ]⟩
private theorem exists_1390 (h8 : ¬ 8 ∣ 1390) : SumSevenCubes 1390 :=
  ⟨![11, 3, 2, 2, 2, 2, 0], by simp [Fin.sum_univ_succ]⟩
private theorem exists_1391 (h8 : ¬ 8 ∣ 1391) : SumSevenCubes 1391 :=
  ⟨![11, 3, 2, 2, 2, 2, 1], by simp [Fin.sum_univ_succ]⟩
private theorem exists_1392 (h8 : ¬ 8 ∣ 1392) : SumSevenCubes 1392 :=
  absurd (by decide) h8
private theorem exists_1393 (h8 : ¬ 8 ∣ 1393) : SumSevenCubes 1393 :=
  ⟨![11, 3, 3, 2, 0, 0, 0], by simp [Fin.sum_univ_succ]⟩
private theorem exists_1394 (h8 : ¬ 8 ∣ 1394) : SumSevenCubes 1394 :=
  ⟨![11, 3, 3, 2, 1, 0, 0], by simp [Fin.sum_univ_succ]⟩
private theorem exists_1395 (h8 : ¬ 8 ∣ 1395) : SumSevenCubes 1395 :=
  ⟨![11, 4, 0, 0, 0, 0, 0], by simp [Fin.sum_univ_succ]⟩
private theorem exists_1396 (h8 : ¬ 8 ∣ 1396) : SumSevenCubes 1396 :=
  ⟨![11, 4, 1, 0, 0, 0, 0], by simp [Fin.sum_univ_succ]⟩
private theorem exists_1397 (h8 : ¬ 8 ∣ 1397) : SumSevenCubes 1397 :=
  ⟨![11, 4, 1, 1, 0, 0, 0], by simp [Fin.sum_univ_succ]⟩
private theorem exists_1398 (h8 : ¬ 8 ∣ 1398) : SumSevenCubes 1398 :=
  ⟨![11, 4, 1, 1, 1, 0, 0], by simp [Fin.sum_univ_succ]⟩
private theorem exists_1399 (h8 : ¬ 8 ∣ 1399) : SumSevenCubes 1399 :=
  ⟨![11, 4, 1, 1, 1, 1, 0], by simp [Fin.sum_univ_succ]⟩
private theorem exists_1400 (h8 : ¬ 8 ∣ 1400) : SumSevenCubes 1400 :=
  absurd (by decide) h8
private theorem exists_1401 (h8 : ¬ 8 ∣ 1401) : SumSevenCubes 1401 :=
  ⟨![11, 3, 3, 2, 2, 0, 0], by simp [Fin.sum_univ_succ]⟩
private theorem exists_1402 (h8 : ¬ 8 ∣ 1402) : SumSevenCubes 1402 :=
  ⟨![11, 3, 3, 2, 2, 1, 0], by simp [Fin.sum_univ_succ]⟩
private theorem exists_1403 (h8 : ¬ 8 ∣ 1403) : SumSevenCubes 1403 :=
  ⟨![11, 4, 2, 0, 0, 0, 0], by simp [Fin.sum_univ_succ]⟩
private theorem exists_1404 (h8 : ¬ 8 ∣ 1404) : SumSevenCubes 1404 :=
  ⟨![11, 4, 2, 1, 0, 0, 0], by simp [Fin.sum_univ_succ]⟩
private theorem exists_1405 (h8 : ¬ 8 ∣ 1405) : SumSevenCubes 1405 :=
  ⟨![11, 4, 2, 1, 1, 0, 0], by simp [Fin.sum_univ_succ]⟩
private theorem exists_1406 (h8 : ¬ 8 ∣ 1406) : SumSevenCubes 1406 :=
  ⟨![11, 4, 2, 1, 1, 1, 0], by simp [Fin.sum_univ_succ]⟩
private theorem exists_1407 (h8 : ¬ 8 ∣ 1407) : SumSevenCubes 1407 :=
  ⟨![11, 4, 2, 1, 1, 1, 1], by simp [Fin.sum_univ_succ]⟩
private theorem exists_1408 (h8 : ¬ 8 ∣ 1408) : SumSevenCubes 1408 :=
  absurd (by decide) h8
private theorem exists_1409 (h8 : ¬ 8 ∣ 1409) : SumSevenCubes 1409 :=
  ⟨![11, 3, 3, 2, 2, 2, 0], by simp [Fin.sum_univ_succ]⟩
private theorem exists_1410 (h8 : ¬ 8 ∣ 1410) : SumSevenCubes 1410 :=
  ⟨![11, 3, 3, 2, 2, 2, 1], by simp [Fin.sum_univ_succ]⟩
private theorem exists_1411 (h8 : ¬ 8 ∣ 1411) : SumSevenCubes 1411 :=
  ⟨![11, 4, 2, 2, 0, 0, 0], by simp [Fin.sum_univ_succ]⟩
private theorem exists_1412 (h8 : ¬ 8 ∣ 1412) : SumSevenCubes 1412 :=
  ⟨![11, 4, 2, 2, 1, 0, 0], by simp [Fin.sum_univ_succ]⟩
private theorem exists_1413 (h8 : ¬ 8 ∣ 1413) : SumSevenCubes 1413 :=
  ⟨![11, 4, 2, 2, 1, 1, 0], by simp [Fin.sum_univ_succ]⟩
private theorem exists_1414 (h8 : ¬ 8 ∣ 1414) : SumSevenCubes 1414 :=
  ⟨![11, 4, 2, 2, 1, 1, 1], by simp [Fin.sum_univ_succ]⟩
private theorem exists_1415 (h8 : ¬ 8 ∣ 1415) : SumSevenCubes 1415 :=
  ⟨![11, 3, 3, 3, 1, 1, 1], by simp [Fin.sum_univ_succ]⟩
private theorem exists_1416 (h8 : ¬ 8 ∣ 1416) : SumSevenCubes 1416 :=
  absurd (by decide) h8
private theorem exists_1417 (h8 : ¬ 8 ∣ 1417) : SumSevenCubes 1417 :=
  ⟨![11, 3, 3, 2, 2, 2, 2], by simp [Fin.sum_univ_succ]⟩
private theorem exists_1418 (h8 : ¬ 8 ∣ 1418) : SumSevenCubes 1418 :=
  ⟨![10, 7, 4, 2, 1, 1, 1], by simp [Fin.sum_univ_succ]⟩
private theorem exists_1419 (h8 : ¬ 8 ∣ 1419) : SumSevenCubes 1419 :=
  ⟨![11, 4, 2, 2, 2, 0, 0], by simp [Fin.sum_univ_succ]⟩
private theorem exists_1420 (h8 : ¬ 8 ∣ 1420) : SumSevenCubes 1420 :=
  ⟨![11, 4, 2, 2, 2, 1, 0], by simp [Fin.sum_univ_succ]⟩
private theorem exists_1421 (h8 : ¬ 8 ∣ 1421) : SumSevenCubes 1421 :=
  ⟨![11, 4, 2, 2, 2, 1, 1], by simp [Fin.sum_univ_succ]⟩
private theorem exists_1422 (h8 : ¬ 8 ∣ 1422) : SumSevenCubes 1422 :=
  ⟨![11, 4, 3, 0, 0, 0, 0], by simp [Fin.sum_univ_succ]⟩
private theorem exists_1423 (h8 : ¬ 8 ∣ 1423) : SumSevenCubes 1423 :=
  ⟨![11, 4, 3, 1, 0, 0, 0], by simp [Fin.sum_univ_succ]⟩
private theorem exists_1424 (h8 : ¬ 8 ∣ 1424) : SumSevenCubes 1424 :=
  absurd (by decide) h8
private theorem exists_1425 (h8 : ¬ 8 ∣ 1425) : SumSevenCubes 1425 :=
  ⟨![11, 4, 3, 1, 1, 1, 0], by simp [Fin.sum_univ_succ]⟩
private theorem exists_1426 (h8 : ¬ 8 ∣ 1426) : SumSevenCubes 1426 :=
  ⟨![11, 4, 3, 1, 1, 1, 1], by simp [Fin.sum_univ_succ]⟩
private theorem exists_1427 (h8 : ¬ 8 ∣ 1427) : SumSevenCubes 1427 :=
  ⟨![11, 4, 2, 2, 2, 2, 0], by simp [Fin.sum_univ_succ]⟩
private theorem exists_1428 (h8 : ¬ 8 ∣ 1428) : SumSevenCubes 1428 :=
  ⟨![11, 4, 2, 2, 2, 2, 1], by simp [Fin.sum_univ_succ]⟩
private theorem exists_1429 (h8 : ¬ 8 ∣ 1429) : SumSevenCubes 1429 :=
  ⟨![11, 3, 3, 3, 2, 2, 1], by simp [Fin.sum_univ_succ]⟩
private theorem exists_1430 (h8 : ¬ 8 ∣ 1430) : SumSevenCubes 1430 :=
  ⟨![11, 4, 3, 2, 0, 0, 0], by simp [Fin.sum_univ_succ]⟩
private theorem exists_1431 (h8 : ¬ 8 ∣ 1431) : SumSevenCubes 1431 :=
  ⟨![11, 4, 3, 2, 1, 0, 0], by simp [Fin.sum_univ_succ]⟩
private theorem exists_1432 (h8 : ¬ 8 ∣ 1432) : SumSevenCubes 1432 :=
  absurd (by decide) h8
private theorem exists_1433 (h8 : ¬ 8 ∣ 1433) : SumSevenCubes 1433 :=
  ⟨![11, 4, 3, 2, 1, 1, 1], by simp [Fin.sum_univ_succ]⟩
private theorem exists_1434 (h8 : ¬ 8 ∣ 1434) : SumSevenCubes 1434 :=
  ⟨![10, 7, 4, 3, 0, 0, 0], by simp [Fin.sum_univ_succ]⟩
private theorem exists_1435 (h8 : ¬ 8 ∣ 1435) : SumSevenCubes 1435 :=
  ⟨![11, 4, 2, 2, 2, 2, 2], by simp [Fin.sum_univ_succ]⟩
private theorem exists_1436 (h8 : ¬ 8 ∣ 1436) : SumSevenCubes 1436 :=
  ⟨![11, 3, 3, 3, 2, 2, 2], by simp [Fin.sum_univ_succ]⟩
private theorem exists_1437 (h8 : ¬ 8 ∣ 1437) : SumSevenCubes 1437 :=
  ⟨![10, 7, 4, 3, 1, 1, 1], by simp [Fin.sum_univ_succ]⟩
private theorem exists_1438 (h8 : ¬ 8 ∣ 1438) : SumSevenCubes 1438 :=
  ⟨![11, 4, 3, 2, 2, 0, 0], by simp [Fin.sum_univ_succ]⟩
private theorem exists_1439 (h8 : ¬ 8 ∣ 1439) : SumSevenCubes 1439 :=
  ⟨![11, 4, 3, 2, 2, 1, 0], by simp [Fin.sum_univ_succ]⟩
private theorem exists_1440 (h8 : ¬ 8 ∣ 1440) : SumSevenCubes 1440 :=
  absurd (by decide) h8
private theorem exists_1441 (h8 : ¬ 8 ∣ 1441) : SumSevenCubes 1441 :=
  ⟨![11, 3, 3, 3, 3, 1, 1], by simp [Fin.sum_univ_succ]⟩
private theorem exists_1442 (h8 : ¬ 8 ∣ 1442) : SumSevenCubes 1442 :=
  ⟨![10, 7, 4, 3, 2, 0, 0], by simp [Fin.sum_univ_succ]⟩
private theorem exists_1443 (h8 : ¬ 8 ∣ 1443) : SumSevenCubes 1443 :=
  ⟨![10, 7, 4, 3, 2, 1, 0], by simp [Fin.sum_univ_succ]⟩
private theorem exists_1444 (h8 : ¬ 8 ∣ 1444) : SumSevenCubes 1444 :=
  ⟨![10, 7, 4, 3, 2, 1, 1], by simp [Fin.sum_univ_succ]⟩
private theorem exists_1445 (h8 : ¬ 8 ∣ 1445) : SumSevenCubes 1445 :=
  ⟨![10, 5, 4, 4, 4, 4, 4], by simp [Fin.sum_univ_succ]⟩
private theorem exists_1446 (h8 : ¬ 8 ∣ 1446) : SumSevenCubes 1446 :=
  ⟨![11, 4, 3, 2, 2, 2, 0], by simp [Fin.sum_univ_succ]⟩
private theorem exists_1447 (h8 : ¬ 8 ∣ 1447) : SumSevenCubes 1447 :=
  ⟨![11, 4, 3, 2, 2, 2, 1], by simp [Fin.sum_univ_succ]⟩
private theorem exists_1448 (h8 : ¬ 8 ∣ 1448) : SumSevenCubes 1448 :=
  absurd (by decide) h8
private theorem exists_1449 (h8 : ¬ 8 ∣ 1449) : SumSevenCubes 1449 :=
  ⟨![11, 4, 3, 3, 0, 0, 0], by simp [Fin.sum_univ_succ]⟩
private theorem exists_1450 (h8 : ¬ 8 ∣ 1450) : SumSevenCubes 1450 :=
  ⟨![11, 4, 3, 3, 1, 0, 0], by simp [Fin.sum_univ_succ]⟩
private theorem exists_1451 (h8 : ¬ 8 ∣ 1451) : SumSevenCubes 1451 :=
  ⟨![11, 4, 3, 3, 1, 1, 0], by simp [Fin.sum_univ_succ]⟩
private theorem exists_1452 (h8 : ¬ 8 ∣ 1452) : SumSevenCubes 1452 :=
  ⟨![11, 4, 3, 3, 1, 1, 1], by simp [Fin.sum_univ_succ]⟩
private theorem exists_1453 (h8 : ¬ 8 ∣ 1453) : SumSevenCubes 1453 :=
  ⟨![9, 7, 5, 4, 4, 4, 4], by simp [Fin.sum_univ_succ]⟩
private theorem exists_1454 (h8 : ¬ 8 ∣ 1454) : SumSevenCubes 1454 :=
  ⟨![11, 4, 3, 2, 2, 2, 2], by simp [Fin.sum_univ_succ]⟩
private theorem exists_1455 (h8 : ¬ 8 ∣ 1455) : SumSevenCubes 1455 :=
  ⟨![11, 3, 3, 3, 3, 2, 2], by simp [Fin.sum_univ_succ]⟩
private theorem exists_1456 (h8 : ¬ 8 ∣ 1456) : SumSevenCubes 1456 :=
  absurd (by decide) h8
private theorem exists_1457 (h8 : ¬ 8 ∣ 1457) : SumSevenCubes 1457 :=
  ⟨![11, 5, 1, 0, 0, 0, 0], by simp [Fin.sum_univ_succ]⟩
private theorem exists_1458 (h8 : ¬ 8 ∣ 1458) : SumSevenCubes 1458 :=
  ⟨![11, 5, 1, 1, 0, 0, 0], by simp [Fin.sum_univ_succ]⟩
private theorem exists_1459 (h8 : ¬ 8 ∣ 1459) : SumSevenCubes 1459 :=
  ⟨![11, 5, 1, 1, 1, 0, 0], by simp [Fin.sum_univ_succ]⟩
private theorem exists_1460 (h8 : ¬ 8 ∣ 1460) : SumSevenCubes 1460 :=
  ⟨![11, 5, 1, 1, 1, 1, 0], by simp [Fin.sum_univ_succ]⟩
private theorem exists_1461 (h8 : ¬ 8 ∣ 1461) : SumSevenCubes 1461 :=
  ⟨![11, 5, 1, 1, 1, 1, 1], by simp [Fin.sum_univ_succ]⟩
private theorem exists_1462 (h8 : ¬ 8 ∣ 1462) : SumSevenCubes 1462 :=
  ⟨![11, 4, 4, 1, 1, 1, 0], by simp [Fin.sum_univ_succ]⟩
private theorem exists_1463 (h8 : ¬ 8 ∣ 1463) : SumSevenCubes 1463 :=
  ⟨![11, 4, 4, 1, 1, 1, 1], by simp [Fin.sum_univ_succ]⟩
private theorem exists_1464 (h8 : ¬ 8 ∣ 1464) : SumSevenCubes 1464 :=
  absurd (by decide) h8
private theorem exists_1465 (h8 : ¬ 8 ∣ 1465) : SumSevenCubes 1465 :=
  ⟨![11, 5, 2, 1, 0, 0, 0], by simp [Fin.sum_univ_succ]⟩
private theorem exists_1466 (h8 : ¬ 8 ∣ 1466) : SumSevenCubes 1466 :=
  ⟨![11, 5, 2, 1, 1, 0, 0], by simp [Fin.sum_univ_succ]⟩
private theorem exists_1467 (h8 : ¬ 8 ∣ 1467) : SumSevenCubes 1467 :=
  ⟨![11, 5, 2, 1, 1, 1, 0], by simp [Fin.sum_univ_succ]⟩
private theorem exists_1468 (h8 : ¬ 8 ∣ 1468) : SumSevenCubes 1468 :=
  ⟨![11, 5, 2, 1, 1, 1, 1], by simp [Fin.sum_univ_succ]⟩
private theorem exists_1469 (h8 : ¬ 8 ∣ 1469) : SumSevenCubes 1469 :=
  ⟨![11, 4, 4, 2, 1, 1, 0], by simp [Fin.sum_univ_succ]⟩
private theorem exists_1470 (h8 : ¬ 8 ∣ 1470) : SumSevenCubes 1470 :=
  ⟨![11, 4, 4, 2, 1, 1, 1], by simp [Fin.sum_univ_succ]⟩
private theorem exists_1471 (h8 : ¬ 8 ∣ 1471) : SumSevenCubes 1471 :=
  ⟨![10, 7, 5, 1, 1, 1, 0], by simp [Fin.sum_univ_succ]⟩
private theorem exists_1472 (h8 : ¬ 8 ∣ 1472) : SumSevenCubes 1472 :=
  absurd (by decide) h8
private theorem exists_1473 (h8 : ¬ 8 ∣ 1473) : SumSevenCubes 1473 :=
  ⟨![11, 5, 2, 2, 1, 0, 0], by simp [Fin.sum_univ_succ]⟩
private theorem exists_1474 (h8 : ¬ 8 ∣ 1474) : SumSevenCubes 1474 :=
  ⟨![11, 5, 2, 2, 1, 1, 0], by simp [Fin.sum_univ_succ]⟩
private theorem exists_1475 (h8 : ¬ 8 ∣ 1475) : SumSevenCubes 1475 :=
  ⟨![11, 5, 2, 2, 1, 1, 1], by simp [Fin.sum_univ_succ]⟩
private theorem exists_1476 (h8 : ¬ 8 ∣ 1476) : SumSevenCubes 1476 :=
  ⟨![11, 4, 4, 2, 2, 1, 0], by simp [Fin.sum_univ_succ]⟩
private theorem exists_1477 (h8 : ¬ 8 ∣ 1477) : SumSevenCubes 1477 :=
  ⟨![11, 4, 4, 2, 2, 1, 1], by simp [Fin.sum_univ_succ]⟩
private theorem exists_1478 (h8 : ¬ 8 ∣ 1478) : SumSevenCubes 1478 :=
  ⟨![11, 4, 3, 3, 3, 1, 1], by simp [Fin.sum_univ_succ]⟩
private theorem exists_1479 (h8 : ¬ 8 ∣ 1479) : SumSevenCubes 1479 :=
  ⟨![10, 7, 5, 2, 1, 1, 1], by simp [Fin.sum_univ_succ]⟩
private theorem exists_1480 (h8 : ¬ 8 ∣ 1480) : SumSevenCubes 1480 :=
  absurd (by decide) h8
private theorem exists_1481 (h8 : ¬ 8 ∣ 1481) : SumSevenCubes 1481 :=
  ⟨![11, 5, 2, 2, 2, 1, 0], by simp [Fin.sum_univ_succ]⟩
private theorem exists_1482 (h8 : ¬ 8 ∣ 1482) : SumSevenCubes 1482 :=
  ⟨![11, 5, 2, 2, 2, 1, 1], by simp [Fin.sum_univ_succ]⟩
private theorem exists_1483 (h8 : ¬ 8 ∣ 1483) : SumSevenCubes 1483 :=
  ⟨![11, 5, 3, 0, 0, 0, 0], by simp [Fin.sum_univ_succ]⟩
private theorem exists_1484 (h8 : ¬ 8 ∣ 1484) : SumSevenCubes 1484 :=
  ⟨![11, 5, 3, 1, 0, 0, 0], by simp [Fin.sum_univ_succ]⟩
private theorem exists_1485 (h8 : ¬ 8 ∣ 1485) : SumSevenCubes 1485 :=
  ⟨![11, 5, 3, 1, 1, 0, 0], by simp [Fin.sum_univ_succ]⟩
private theorem exists_1486 (h8 : ¬ 8 ∣ 1486) : SumSevenCubes 1486 :=
  ⟨![11, 5, 3, 1, 1, 1, 0], by simp [Fin.sum_univ_succ]⟩
private theorem exists_1487 (h8 : ¬ 8 ∣ 1487) : SumSevenCubes 1487 :=
  ⟨![11, 5, 3, 1, 1, 1, 1], by simp [Fin.sum_univ_succ]⟩
private theorem exists_1488 (h8 : ¬ 8 ∣ 1488) : SumSevenCubes 1488 :=
  absurd (by decide) h8
private theorem exists_1489 (h8 : ¬ 8 ∣ 1489) : SumSevenCubes 1489 :=
  ⟨![11, 5, 2, 2, 2, 2, 1], by simp [Fin.sum_univ_succ]⟩
private theorem exists_1490 (h8 : ¬ 8 ∣ 1490) : SumSevenCubes 1490 :=
  ⟨![10, 6, 5, 5, 2, 2, 2], by simp [Fin.sum_univ_succ]⟩
private theorem exists_1491 (h8 : ¬ 8 ∣ 1491) : SumSevenCubes 1491 :=
  ⟨![11, 5, 3, 2, 0, 0, 0], by simp [Fin.sum_univ_succ]⟩
private theorem exists_1492 (h8 : ¬ 8 ∣ 1492) : SumSevenCubes 1492 :=
  ⟨![11, 5, 3, 2, 1, 0, 0], by simp [Fin.sum_univ_succ]⟩
private theorem exists_1493 (h8 : ¬ 8 ∣ 1493) : SumSevenCubes 1493 :=
  ⟨![11, 5, 3, 2, 1, 1, 0], by simp [Fin.sum_univ_succ]⟩
private theorem exists_1494 (h8 : ¬ 8 ∣ 1494) : SumSevenCubes 1494 :=
  ⟨![11, 5, 3, 2, 1, 1, 1], by simp [Fin.sum_univ_succ]⟩
private theorem exists_1495 (h8 : ¬ 8 ∣ 1495) : SumSevenCubes 1495 :=
  ⟨![11, 4, 4, 3, 2, 1, 0], by simp [Fin.sum_univ_succ]⟩
private theorem exists_1496 (h8 : ¬ 8 ∣ 1496) : SumSevenCubes 1496 :=
  absurd (by decide) h8
private theorem exists_1497 (h8 : ¬ 8 ∣ 1497) : SumSevenCubes 1497 :=
  ⟨![10, 7, 5, 3, 1, 1, 0], by simp [Fin.sum_univ_succ]⟩
private theorem exists_1498 (h8 : ¬ 8 ∣ 1498) : SumSevenCubes 1498 :=
  ⟨![10, 7, 5, 3, 1, 1, 1], by simp [Fin.sum_univ_succ]⟩
private theorem exists_1499 (h8 : ¬ 8 ∣ 1499) : SumSevenCubes 1499 :=
  ⟨![11, 5, 3, 2, 2, 0, 0], by simp [Fin.sum_univ_succ]⟩
private theorem exists_1500 (h8 : ¬ 8 ∣ 1500) : SumSevenCubes 1500 :=
  ⟨![11, 5, 3, 2, 2, 1, 0], by simp [Fin.sum_univ_succ]⟩
private theorem exists_1501 (h8 : ¬ 8 ∣ 1501) : SumSevenCubes 1501 :=
  ⟨![11, 5, 3, 2, 2, 1, 1], by simp [Fin.sum_univ_succ]⟩
private theorem exists_1502 (h8 : ¬ 8 ∣ 1502) : SumSevenCubes 1502 :=
  ⟨![11, 4, 4, 3, 2, 2, 0], by simp [Fin.sum_univ_succ]⟩
private theorem exists_1503 (h8 : ¬ 8 ∣ 1503) : SumSevenCubes 1503 :=
  ⟨![11, 4, 4, 3, 2, 2, 1], by simp [Fin.sum_univ_succ]⟩
private theorem exists_1504 (h8 : ¬ 8 ∣ 1504) : SumSevenCubes 1504 :=
  absurd (by decide) h8

private theorem block_1355_1379 (n : ℕ) (hlo : 1355 ≤ n) (hhi : n ≤ 1379) (h0 : ¬ 8 ∣ n) :
    SumSevenCubes n := by
  interval_cases n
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
  · exact exists_1376 h0
  · exact exists_1377 h0
  · exact exists_1378 h0
  · exact exists_1379 h0
private theorem block_1380_1404 (n : ℕ) (hlo : 1380 ≤ n) (hhi : n ≤ 1404) (h0 : ¬ 8 ∣ n) :
    SumSevenCubes n := by
  interval_cases n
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
  · exact exists_1401 h0
  · exact exists_1402 h0
  · exact exists_1403 h0
  · exact exists_1404 h0
private theorem block_1405_1429 (n : ℕ) (hlo : 1405 ≤ n) (hhi : n ≤ 1429) (h0 : ¬ 8 ∣ n) :
    SumSevenCubes n := by
  interval_cases n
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
private theorem block_1430_1454 (n : ℕ) (hlo : 1430 ≤ n) (hhi : n ≤ 1454) (h0 : ¬ 8 ∣ n) :
    SumSevenCubes n := by
  interval_cases n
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
private theorem block_1455_1479 (n : ℕ) (hlo : 1455 ≤ n) (hhi : n ≤ 1479) (h0 : ¬ 8 ∣ n) :
    SumSevenCubes n := by
  interval_cases n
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
private theorem block_1480_1504 (n : ℕ) (hlo : 1480 ≤ n) (hhi : n ≤ 1504) (h0 : ¬ 8 ∣ n) :
    SumSevenCubes n := by
  interval_cases n
  · exact exists_1480 h0
  · exact exists_1481 h0
  · exact exists_1482 h0
  · exact exists_1483 h0
  · exact exists_1484 h0
  · exact exists_1485 h0
  · exact exists_1486 h0
  · exact exists_1487 h0
  · exact exists_1488 h0
  · exact exists_1489 h0
  · exact exists_1490 h0
  · exact exists_1491 h0
  · exact exists_1492 h0
  · exact exists_1493 h0
  · exact exists_1494 h0
  · exact exists_1495 h0
  · exact exists_1496 h0
  · exact exists_1497 h0
  · exact exists_1498 h0
  · exact exists_1499 h0
  · exact exists_1500 h0
  · exact exists_1501 h0
  · exact exists_1502 h0
  · exact exists_1503 h0
  · exact exists_1504 h0

private theorem of_range (n : ℕ) (hlo : 1355 ≤ n) (hN : n ≤ 1504) (h0 : ¬ 8 ∣ n) :
    SumSevenCubes n := by
  rcases Nat.lt_or_ge n 1380 with h1380 | h1380
  · exact block_1355_1379 n hlo (Nat.lt_succ_iff.mp h1380) h0
  rcases Nat.lt_or_ge n 1405 with h1405 | h1405
  · exact block_1380_1404 n h1380 (Nat.lt_succ_iff.mp h1405) h0
  rcases Nat.lt_or_ge n 1430 with h1430 | h1430
  · exact block_1405_1429 n h1405 (Nat.lt_succ_iff.mp h1430) h0
  rcases Nat.lt_or_ge n 1455 with h1455 | h1455
  · exact block_1430_1454 n h1430 (Nat.lt_succ_iff.mp h1455) h0
  rcases Nat.lt_or_ge n 1480 with h1480 | h1480
  · exact block_1455_1479 n h1455 (Nat.lt_succ_iff.mp h1480) h0
  exact block_1480_1504 n h1480 hN h0

def H1 : Prop := ∀ n : ℕ, 1354 < n → n ≤ 1504 → ¬ 8 ∣ n → SumSevenCubes n

def H2 : Prop := ∀ n : ℕ, 1504 < n → ¬ 8 ∣ n → SumSevenCubes n

theorem H1_holds : H1 := by
  intro n hlo hhi h0
  have hl : 1355 ≤ n := by omega
  exact of_range n hl hhi h0

theorem main : H1 → H2 → OMA.R_oeis_a018888_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 n hlo a0
  by_cases hle : n ≤ 1504
  · exact h1 n hlo hle a0
  · exact h2 n (by omega) a0

end OMA.R_oeis_a018888_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

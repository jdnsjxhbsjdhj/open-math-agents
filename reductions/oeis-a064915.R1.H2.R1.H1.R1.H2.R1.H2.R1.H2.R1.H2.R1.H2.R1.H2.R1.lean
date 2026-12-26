import OMAReductions.R_oeis_a064915_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
import Mathlib

/-! Threshold split for H2 of oeis-a064915.R1.H2.R1.H1.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1 at m = 1550 (cases in [1401, 1550]). -/

namespace OMA.R_oeis_a064915_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

private theorem exists_1401 (hd : (¬ 3 ∣ 1401)) : ∃ q : ℕ, q.Prime ∧ (2 * 1401 - q * 9).Prime :=
  absurd hd (by norm_num)
private theorem exists_1402 (hd : (¬ 3 ∣ 1402)) : ∃ q : ℕ, q.Prime ∧ (2 * 1402 - q * 9).Prime :=
  ⟨3, by norm_num, by norm_num⟩
private theorem exists_1403 (hd : (¬ 3 ∣ 1403)) : ∃ q : ℕ, q.Prime ∧ (2 * 1403 - q * 9).Prime :=
  ⟨11, by norm_num, by norm_num⟩
private theorem exists_1404 (hd : (¬ 3 ∣ 1404)) : ∃ q : ℕ, q.Prime ∧ (2 * 1404 - q * 9).Prime :=
  absurd hd (by norm_num)
private theorem exists_1405 (hd : (¬ 3 ∣ 1405)) : ∃ q : ℕ, q.Prime ∧ (2 * 1405 - q * 9).Prime :=
  ⟨11, by norm_num, by norm_num⟩
private theorem exists_1406 (hd : (¬ 3 ∣ 1406)) : ∃ q : ℕ, q.Prime ∧ (2 * 1406 - q * 9).Prime :=
  ⟨5, by norm_num, by norm_num⟩
private theorem exists_1407 (hd : (¬ 3 ∣ 1407)) : ∃ q : ℕ, q.Prime ∧ (2 * 1407 - q * 9).Prime :=
  absurd hd (by norm_num)
private theorem exists_1408 (hd : (¬ 3 ∣ 1408)) : ∃ q : ℕ, q.Prime ∧ (2 * 1408 - q * 9).Prime :=
  ⟨3, by norm_num, by norm_num⟩
private theorem exists_1409 (hd : (¬ 3 ∣ 1409)) : ∃ q : ℕ, q.Prime ∧ (2 * 1409 - q * 9).Prime :=
  ⟨3, by norm_num, by norm_num⟩
private theorem exists_1410 (hd : (¬ 3 ∣ 1410)) : ∃ q : ℕ, q.Prime ∧ (2 * 1410 - q * 9).Prime :=
  absurd hd (by norm_num)
private theorem exists_1411 (hd : (¬ 3 ∣ 1411)) : ∃ q : ℕ, q.Prime ∧ (2 * 1411 - q * 9).Prime :=
  ⟨5, by norm_num, by norm_num⟩
private theorem exists_1412 (hd : (¬ 3 ∣ 1412)) : ∃ q : ℕ, q.Prime ∧ (2 * 1412 - q * 9).Prime :=
  ⟨3, by norm_num, by norm_num⟩
private theorem exists_1413 (hd : (¬ 3 ∣ 1413)) : ∃ q : ℕ, q.Prime ∧ (2 * 1413 - q * 9).Prime :=
  absurd hd (by norm_num)
private theorem exists_1414 (hd : (¬ 3 ∣ 1414)) : ∃ q : ℕ, q.Prime ∧ (2 * 1414 - q * 9).Prime :=
  ⟨3, by norm_num, by norm_num⟩
private theorem exists_1415 (hd : (¬ 3 ∣ 1415)) : ∃ q : ℕ, q.Prime ∧ (2 * 1415 - q * 9).Prime :=
  ⟨3, by norm_num, by norm_num⟩
private theorem exists_1416 (hd : (¬ 3 ∣ 1416)) : ∃ q : ℕ, q.Prime ∧ (2 * 1416 - q * 9).Prime :=
  absurd hd (by norm_num)
private theorem exists_1417 (hd : (¬ 3 ∣ 1417)) : ∃ q : ℕ, q.Prime ∧ (2 * 1417 - q * 9).Prime :=
  ⟨5, by norm_num, by norm_num⟩
private theorem exists_1418 (hd : (¬ 3 ∣ 1418)) : ∃ q : ℕ, q.Prime ∧ (2 * 1418 - q * 9).Prime :=
  ⟨5, by norm_num, by norm_num⟩
private theorem exists_1419 (hd : (¬ 3 ∣ 1419)) : ∃ q : ℕ, q.Prime ∧ (2 * 1419 - q * 9).Prime :=
  absurd hd (by norm_num)
private theorem exists_1420 (hd : (¬ 3 ∣ 1420)) : ∃ q : ℕ, q.Prime ∧ (2 * 1420 - q * 9).Prime :=
  ⟨7, by norm_num, by norm_num⟩
private theorem exists_1421 (hd : (¬ 3 ∣ 1421)) : ∃ q : ℕ, q.Prime ∧ (2 * 1421 - q * 9).Prime :=
  ⟨5, by norm_num, by norm_num⟩
private theorem exists_1422 (hd : (¬ 3 ∣ 1422)) : ∃ q : ℕ, q.Prime ∧ (2 * 1422 - q * 9).Prime :=
  absurd hd (by norm_num)
private theorem exists_1423 (hd : (¬ 3 ∣ 1423)) : ∃ q : ℕ, q.Prime ∧ (2 * 1423 - q * 9).Prime :=
  ⟨3, by norm_num, by norm_num⟩
private theorem exists_1424 (hd : (¬ 3 ∣ 1424)) : ∃ q : ℕ, q.Prime ∧ (2 * 1424 - q * 9).Prime :=
  ⟨5, by norm_num, by norm_num⟩
private theorem exists_1425 (hd : (¬ 3 ∣ 1425)) : ∃ q : ℕ, q.Prime ∧ (2 * 1425 - q * 9).Prime :=
  absurd hd (by norm_num)
private theorem exists_1426 (hd : (¬ 3 ∣ 1426)) : ∃ q : ℕ, q.Prime ∧ (2 * 1426 - q * 9).Prime :=
  ⟨7, by norm_num, by norm_num⟩
private theorem exists_1427 (hd : (¬ 3 ∣ 1427)) : ∃ q : ℕ, q.Prime ∧ (2 * 1427 - q * 9).Prime :=
  ⟨7, by norm_num, by norm_num⟩
private theorem exists_1428 (hd : (¬ 3 ∣ 1428)) : ∃ q : ℕ, q.Prime ∧ (2 * 1428 - q * 9).Prime :=
  absurd hd (by norm_num)
private theorem exists_1429 (hd : (¬ 3 ∣ 1429)) : ∃ q : ℕ, q.Prime ∧ (2 * 1429 - q * 9).Prime :=
  ⟨13, by norm_num, by norm_num⟩
private theorem exists_1430 (hd : (¬ 3 ∣ 1430)) : ∃ q : ℕ, q.Prime ∧ (2 * 1430 - q * 9).Prime :=
  ⟨3, by norm_num, by norm_num⟩
private theorem exists_1431 (hd : (¬ 3 ∣ 1431)) : ∃ q : ℕ, q.Prime ∧ (2 * 1431 - q * 9).Prime :=
  absurd hd (by norm_num)
private theorem exists_1432 (hd : (¬ 3 ∣ 1432)) : ∃ q : ℕ, q.Prime ∧ (2 * 1432 - q * 9).Prime :=
  ⟨3, by norm_num, by norm_num⟩
private theorem exists_1433 (hd : (¬ 3 ∣ 1433)) : ∃ q : ℕ, q.Prime ∧ (2 * 1433 - q * 9).Prime :=
  ⟨7, by norm_num, by norm_num⟩
private theorem exists_1434 (hd : (¬ 3 ∣ 1434)) : ∃ q : ℕ, q.Prime ∧ (2 * 1434 - q * 9).Prime :=
  absurd hd (by norm_num)
private theorem exists_1435 (hd : (¬ 3 ∣ 1435)) : ∃ q : ℕ, q.Prime ∧ (2 * 1435 - q * 9).Prime :=
  ⟨3, by norm_num, by norm_num⟩
private theorem exists_1436 (hd : (¬ 3 ∣ 1436)) : ∃ q : ℕ, q.Prime ∧ (2 * 1436 - q * 9).Prime :=
  ⟨17, by norm_num, by norm_num⟩
private theorem exists_1437 (hd : (¬ 3 ∣ 1437)) : ∃ q : ℕ, q.Prime ∧ (2 * 1437 - q * 9).Prime :=
  absurd hd (by norm_num)
private theorem exists_1438 (hd : (¬ 3 ∣ 1438)) : ∃ q : ℕ, q.Prime ∧ (2 * 1438 - q * 9).Prime :=
  ⟨11, by norm_num, by norm_num⟩
private theorem exists_1439 (hd : (¬ 3 ∣ 1439)) : ∃ q : ℕ, q.Prime ∧ (2 * 1439 - q * 9).Prime :=
  ⟨3, by norm_num, by norm_num⟩
private theorem exists_1440 (hd : (¬ 3 ∣ 1440)) : ∃ q : ℕ, q.Prime ∧ (2 * 1440 - q * 9).Prime :=
  absurd hd (by norm_num)
private theorem exists_1441 (hd : (¬ 3 ∣ 1441)) : ∃ q : ℕ, q.Prime ∧ (2 * 1441 - q * 9).Prime :=
  ⟨5, by norm_num, by norm_num⟩
private theorem exists_1442 (hd : (¬ 3 ∣ 1442)) : ∃ q : ℕ, q.Prime ∧ (2 * 1442 - q * 9).Prime :=
  ⟨3, by norm_num, by norm_num⟩
private theorem exists_1443 (hd : (¬ 3 ∣ 1443)) : ∃ q : ℕ, q.Prime ∧ (2 * 1443 - q * 9).Prime :=
  absurd hd (by norm_num)
private theorem exists_1444 (hd : (¬ 3 ∣ 1444)) : ∃ q : ℕ, q.Prime ∧ (2 * 1444 - q * 9).Prime :=
  ⟨3, by norm_num, by norm_num⟩
private theorem exists_1445 (hd : (¬ 3 ∣ 1445)) : ∃ q : ℕ, q.Prime ∧ (2 * 1445 - q * 9).Prime :=
  ⟨11, by norm_num, by norm_num⟩
private theorem exists_1446 (hd : (¬ 3 ∣ 1446)) : ∃ q : ℕ, q.Prime ∧ (2 * 1446 - q * 9).Prime :=
  absurd hd (by norm_num)
private theorem exists_1447 (hd : (¬ 3 ∣ 1447)) : ∃ q : ℕ, q.Prime ∧ (2 * 1447 - q * 9).Prime :=
  ⟨13, by norm_num, by norm_num⟩
private theorem exists_1448 (hd : (¬ 3 ∣ 1448)) : ∃ q : ℕ, q.Prime ∧ (2 * 1448 - q * 9).Prime :=
  ⟨5, by norm_num, by norm_num⟩
private theorem exists_1449 (hd : (¬ 3 ∣ 1449)) : ∃ q : ℕ, q.Prime ∧ (2 * 1449 - q * 9).Prime :=
  absurd hd (by norm_num)
private theorem exists_1450 (hd : (¬ 3 ∣ 1450)) : ∃ q : ℕ, q.Prime ∧ (2 * 1450 - q * 9).Prime :=
  ⟨7, by norm_num, by norm_num⟩
private theorem exists_1451 (hd : (¬ 3 ∣ 1451)) : ∃ q : ℕ, q.Prime ∧ (2 * 1451 - q * 9).Prime :=
  ⟨5, by norm_num, by norm_num⟩
private theorem exists_1452 (hd : (¬ 3 ∣ 1452)) : ∃ q : ℕ, q.Prime ∧ (2 * 1452 - q * 9).Prime :=
  absurd hd (by norm_num)
private theorem exists_1453 (hd : (¬ 3 ∣ 1453)) : ∃ q : ℕ, q.Prime ∧ (2 * 1453 - q * 9).Prime :=
  ⟨3, by norm_num, by norm_num⟩
private theorem exists_1454 (hd : (¬ 3 ∣ 1454)) : ∃ q : ℕ, q.Prime ∧ (2 * 1454 - q * 9).Prime :=
  ⟨13, by norm_num, by norm_num⟩
private theorem exists_1455 (hd : (¬ 3 ∣ 1455)) : ∃ q : ℕ, q.Prime ∧ (2 * 1455 - q * 9).Prime :=
  absurd hd (by norm_num)
private theorem exists_1456 (hd : (¬ 3 ∣ 1456)) : ∃ q : ℕ, q.Prime ∧ (2 * 1456 - q * 9).Prime :=
  ⟨19, by norm_num, by norm_num⟩
private theorem exists_1457 (hd : (¬ 3 ∣ 1457)) : ∃ q : ℕ, q.Prime ∧ (2 * 1457 - q * 9).Prime :=
  ⟨3, by norm_num, by norm_num⟩
private theorem exists_1458 (hd : (¬ 3 ∣ 1458)) : ∃ q : ℕ, q.Prime ∧ (2 * 1458 - q * 9).Prime :=
  absurd hd (by norm_num)
private theorem exists_1459 (hd : (¬ 3 ∣ 1459)) : ∃ q : ℕ, q.Prime ∧ (2 * 1459 - q * 9).Prime :=
  ⟨11, by norm_num, by norm_num⟩
private theorem exists_1460 (hd : (¬ 3 ∣ 1460)) : ∃ q : ℕ, q.Prime ∧ (2 * 1460 - q * 9).Prime :=
  ⟨7, by norm_num, by norm_num⟩
private theorem exists_1461 (hd : (¬ 3 ∣ 1461)) : ∃ q : ℕ, q.Prime ∧ (2 * 1461 - q * 9).Prime :=
  absurd hd (by norm_num)
private theorem exists_1462 (hd : (¬ 3 ∣ 1462)) : ∃ q : ℕ, q.Prime ∧ (2 * 1462 - q * 9).Prime :=
  ⟨3, by norm_num, by norm_num⟩
private theorem exists_1463 (hd : (¬ 3 ∣ 1463)) : ∃ q : ℕ, q.Prime ∧ (2 * 1463 - q * 9).Prime :=
  ⟨23, by norm_num, by norm_num⟩
private theorem exists_1464 (hd : (¬ 3 ∣ 1464)) : ∃ q : ℕ, q.Prime ∧ (2 * 1464 - q * 9).Prime :=
  absurd hd (by norm_num)
private theorem exists_1465 (hd : (¬ 3 ∣ 1465)) : ∃ q : ℕ, q.Prime ∧ (2 * 1465 - q * 9).Prime :=
  ⟨3, by norm_num, by norm_num⟩
private theorem exists_1466 (hd : (¬ 3 ∣ 1466)) : ∃ q : ℕ, q.Prime ∧ (2 * 1466 - q * 9).Prime :=
  ⟨5, by norm_num, by norm_num⟩
private theorem exists_1467 (hd : (¬ 3 ∣ 1467)) : ∃ q : ℕ, q.Prime ∧ (2 * 1467 - q * 9).Prime :=
  absurd hd (by norm_num)
private theorem exists_1468 (hd : (¬ 3 ∣ 1468)) : ∃ q : ℕ, q.Prime ∧ (2 * 1468 - q * 9).Prime :=
  ⟨3, by norm_num, by norm_num⟩
private theorem exists_1469 (hd : (¬ 3 ∣ 1469)) : ∃ q : ℕ, q.Prime ∧ (2 * 1469 - q * 9).Prime :=
  ⟨19, by norm_num, by norm_num⟩
private theorem exists_1470 (hd : (¬ 3 ∣ 1470)) : ∃ q : ℕ, q.Prime ∧ (2 * 1470 - q * 9).Prime :=
  absurd hd (by norm_num)
private theorem exists_1471 (hd : (¬ 3 ∣ 1471)) : ∃ q : ℕ, q.Prime ∧ (2 * 1471 - q * 9).Prime :=
  ⟨5, by norm_num, by norm_num⟩
private theorem exists_1472 (hd : (¬ 3 ∣ 1472)) : ∃ q : ℕ, q.Prime ∧ (2 * 1472 - q * 9).Prime :=
  ⟨3, by norm_num, by norm_num⟩
private theorem exists_1473 (hd : (¬ 3 ∣ 1473)) : ∃ q : ℕ, q.Prime ∧ (2 * 1473 - q * 9).Prime :=
  absurd hd (by norm_num)
private theorem exists_1474 (hd : (¬ 3 ∣ 1474)) : ∃ q : ℕ, q.Prime ∧ (2 * 1474 - q * 9).Prime :=
  ⟨5, by norm_num, by norm_num⟩
private theorem exists_1475 (hd : (¬ 3 ∣ 1475)) : ∃ q : ℕ, q.Prime ∧ (2 * 1475 - q * 9).Prime :=
  ⟨7, by norm_num, by norm_num⟩
private theorem exists_1476 (hd : (¬ 3 ∣ 1476)) : ∃ q : ℕ, q.Prime ∧ (2 * 1476 - q * 9).Prime :=
  absurd hd (by norm_num)
private theorem exists_1477 (hd : (¬ 3 ∣ 1477)) : ∃ q : ℕ, q.Prime ∧ (2 * 1477 - q * 9).Prime :=
  ⟨3, by norm_num, by norm_num⟩
private theorem exists_1478 (hd : (¬ 3 ∣ 1478)) : ∃ q : ℕ, q.Prime ∧ (2 * 1478 - q * 9).Prime :=
  ⟨11, by norm_num, by norm_num⟩
private theorem exists_1479 (hd : (¬ 3 ∣ 1479)) : ∃ q : ℕ, q.Prime ∧ (2 * 1479 - q * 9).Prime :=
  absurd hd (by norm_num)
private theorem exists_1480 (hd : (¬ 3 ∣ 1480)) : ∃ q : ℕ, q.Prime ∧ (2 * 1480 - q * 9).Prime :=
  ⟨7, by norm_num, by norm_num⟩
private theorem exists_1481 (hd : (¬ 3 ∣ 1481)) : ∃ q : ℕ, q.Prime ∧ (2 * 1481 - q * 9).Prime :=
  ⟨5, by norm_num, by norm_num⟩
private theorem exists_1482 (hd : (¬ 3 ∣ 1482)) : ∃ q : ℕ, q.Prime ∧ (2 * 1482 - q * 9).Prime :=
  absurd hd (by norm_num)
private theorem exists_1483 (hd : (¬ 3 ∣ 1483)) : ∃ q : ℕ, q.Prime ∧ (2 * 1483 - q * 9).Prime :=
  ⟨3, by norm_num, by norm_num⟩
private theorem exists_1484 (hd : (¬ 3 ∣ 1484)) : ∃ q : ℕ, q.Prime ∧ (2 * 1484 - q * 9).Prime :=
  ⟨13, by norm_num, by norm_num⟩
private theorem exists_1485 (hd : (¬ 3 ∣ 1485)) : ∃ q : ℕ, q.Prime ∧ (2 * 1485 - q * 9).Prime :=
  absurd hd (by norm_num)
private theorem exists_1486 (hd : (¬ 3 ∣ 1486)) : ∃ q : ℕ, q.Prime ∧ (2 * 1486 - q * 9).Prime :=
  ⟨5, by norm_num, by norm_num⟩
private theorem exists_1487 (hd : (¬ 3 ∣ 1487)) : ∃ q : ℕ, q.Prime ∧ (2 * 1487 - q * 9).Prime :=
  ⟨13, by norm_num, by norm_num⟩
private theorem exists_1488 (hd : (¬ 3 ∣ 1488)) : ∃ q : ℕ, q.Prime ∧ (2 * 1488 - q * 9).Prime :=
  absurd hd (by norm_num)
private theorem exists_1489 (hd : (¬ 3 ∣ 1489)) : ∃ q : ℕ, q.Prime ∧ (2 * 1489 - q * 9).Prime :=
  ⟨11, by norm_num, by norm_num⟩
private theorem exists_1490 (hd : (¬ 3 ∣ 1490)) : ∃ q : ℕ, q.Prime ∧ (2 * 1490 - q * 9).Prime :=
  ⟨3, by norm_num, by norm_num⟩
private theorem exists_1491 (hd : (¬ 3 ∣ 1491)) : ∃ q : ℕ, q.Prime ∧ (2 * 1491 - q * 9).Prime :=
  absurd hd (by norm_num)
private theorem exists_1492 (hd : (¬ 3 ∣ 1492)) : ∃ q : ℕ, q.Prime ∧ (2 * 1492 - q * 9).Prime :=
  ⟨3, by norm_num, by norm_num⟩
private theorem exists_1493 (hd : (¬ 3 ∣ 1493)) : ∃ q : ℕ, q.Prime ∧ (2 * 1493 - q * 9).Prime :=
  ⟨11, by norm_num, by norm_num⟩
private theorem exists_1494 (hd : (¬ 3 ∣ 1494)) : ∃ q : ℕ, q.Prime ∧ (2 * 1494 - q * 9).Prime :=
  absurd hd (by norm_num)
private theorem exists_1495 (hd : (¬ 3 ∣ 1495)) : ∃ q : ℕ, q.Prime ∧ (2 * 1495 - q * 9).Prime :=
  ⟨3, by norm_num, by norm_num⟩
private theorem exists_1496 (hd : (¬ 3 ∣ 1496)) : ∃ q : ℕ, q.Prime ∧ (2 * 1496 - q * 9).Prime :=
  ⟨29, by norm_num, by norm_num⟩
private theorem exists_1497 (hd : (¬ 3 ∣ 1497)) : ∃ q : ℕ, q.Prime ∧ (2 * 1497 - q * 9).Prime :=
  absurd hd (by norm_num)
private theorem exists_1498 (hd : (¬ 3 ∣ 1498)) : ∃ q : ℕ, q.Prime ∧ (2 * 1498 - q * 9).Prime :=
  ⟨3, by norm_num, by norm_num⟩
private theorem exists_1499 (hd : (¬ 3 ∣ 1499)) : ∃ q : ℕ, q.Prime ∧ (2 * 1499 - q * 9).Prime :=
  ⟨3, by norm_num, by norm_num⟩
private theorem exists_1500 (hd : (¬ 3 ∣ 1500)) : ∃ q : ℕ, q.Prime ∧ (2 * 1500 - q * 9).Prime :=
  absurd hd (by norm_num)
private theorem exists_1501 (hd : (¬ 3 ∣ 1501)) : ∃ q : ℕ, q.Prime ∧ (2 * 1501 - q * 9).Prime :=
  ⟨5, by norm_num, by norm_num⟩
private theorem exists_1502 (hd : (¬ 3 ∣ 1502)) : ∃ q : ℕ, q.Prime ∧ (2 * 1502 - q * 9).Prime :=
  ⟨13, by norm_num, by norm_num⟩
private theorem exists_1503 (hd : (¬ 3 ∣ 1503)) : ∃ q : ℕ, q.Prime ∧ (2 * 1503 - q * 9).Prime :=
  absurd hd (by norm_num)
private theorem exists_1504 (hd : (¬ 3 ∣ 1504)) : ∃ q : ℕ, q.Prime ∧ (2 * 1504 - q * 9).Prime :=
  ⟨5, by norm_num, by norm_num⟩
private theorem exists_1505 (hd : (¬ 3 ∣ 1505)) : ∃ q : ℕ, q.Prime ∧ (2 * 1505 - q * 9).Prime :=
  ⟨17, by norm_num, by norm_num⟩
private theorem exists_1506 (hd : (¬ 3 ∣ 1506)) : ∃ q : ℕ, q.Prime ∧ (2 * 1506 - q * 9).Prime :=
  absurd hd (by norm_num)
private theorem exists_1507 (hd : (¬ 3 ∣ 1507)) : ∃ q : ℕ, q.Prime ∧ (2 * 1507 - q * 9).Prime :=
  ⟨5, by norm_num, by norm_num⟩
private theorem exists_1508 (hd : (¬ 3 ∣ 1508)) : ∃ q : ℕ, q.Prime ∧ (2 * 1508 - q * 9).Prime :=
  ⟨5, by norm_num, by norm_num⟩
private theorem exists_1509 (hd : (¬ 3 ∣ 1509)) : ∃ q : ℕ, q.Prime ∧ (2 * 1509 - q * 9).Prime :=
  absurd hd (by norm_num)
private theorem exists_1510 (hd : (¬ 3 ∣ 1510)) : ∃ q : ℕ, q.Prime ∧ (2 * 1510 - q * 9).Prime :=
  ⟨7, by norm_num, by norm_num⟩
private theorem exists_1511 (hd : (¬ 3 ∣ 1511)) : ∃ q : ℕ, q.Prime ∧ (2 * 1511 - q * 9).Prime :=
  ⟨19, by norm_num, by norm_num⟩
private theorem exists_1512 (hd : (¬ 3 ∣ 1512)) : ∃ q : ℕ, q.Prime ∧ (2 * 1512 - q * 9).Prime :=
  absurd hd (by norm_num)
private theorem exists_1513 (hd : (¬ 3 ∣ 1513)) : ∃ q : ℕ, q.Prime ∧ (2 * 1513 - q * 9).Prime :=
  ⟨3, by norm_num, by norm_num⟩
private theorem exists_1514 (hd : (¬ 3 ∣ 1514)) : ∃ q : ℕ, q.Prime ∧ (2 * 1514 - q * 9).Prime :=
  ⟨3, by norm_num, by norm_num⟩
private theorem exists_1515 (hd : (¬ 3 ∣ 1515)) : ∃ q : ℕ, q.Prime ∧ (2 * 1515 - q * 9).Prime :=
  absurd hd (by norm_num)
private theorem exists_1516 (hd : (¬ 3 ∣ 1516)) : ∃ q : ℕ, q.Prime ∧ (2 * 1516 - q * 9).Prime :=
  ⟨7, by norm_num, by norm_num⟩
private theorem exists_1517 (hd : (¬ 3 ∣ 1517)) : ∃ q : ℕ, q.Prime ∧ (2 * 1517 - q * 9).Prime :=
  ⟨7, by norm_num, by norm_num⟩
private theorem exists_1518 (hd : (¬ 3 ∣ 1518)) : ∃ q : ℕ, q.Prime ∧ (2 * 1518 - q * 9).Prime :=
  absurd hd (by norm_num)
private theorem exists_1519 (hd : (¬ 3 ∣ 1519)) : ∃ q : ℕ, q.Prime ∧ (2 * 1519 - q * 9).Prime :=
  ⟨3, by norm_num, by norm_num⟩
private theorem exists_1520 (hd : (¬ 3 ∣ 1520)) : ∃ q : ℕ, q.Prime ∧ (2 * 1520 - q * 9).Prime :=
  ⟨17, by norm_num, by norm_num⟩
private theorem exists_1521 (hd : (¬ 3 ∣ 1521)) : ∃ q : ℕ, q.Prime ∧ (2 * 1521 - q * 9).Prime :=
  absurd hd (by norm_num)
private theorem exists_1522 (hd : (¬ 3 ∣ 1522)) : ∃ q : ℕ, q.Prime ∧ (2 * 1522 - q * 9).Prime :=
  ⟨5, by norm_num, by norm_num⟩
private theorem exists_1523 (hd : (¬ 3 ∣ 1523)) : ∃ q : ℕ, q.Prime ∧ (2 * 1523 - q * 9).Prime :=
  ⟨3, by norm_num, by norm_num⟩
private theorem exists_1524 (hd : (¬ 3 ∣ 1524)) : ∃ q : ℕ, q.Prime ∧ (2 * 1524 - q * 9).Prime :=
  absurd hd (by norm_num)
private theorem exists_1525 (hd : (¬ 3 ∣ 1525)) : ∃ q : ℕ, q.Prime ∧ (2 * 1525 - q * 9).Prime :=
  ⟨3, by norm_num, by norm_num⟩
private theorem exists_1526 (hd : (¬ 3 ∣ 1526)) : ∃ q : ℕ, q.Prime ∧ (2 * 1526 - q * 9).Prime :=
  ⟨11, by norm_num, by norm_num⟩
private theorem exists_1527 (hd : (¬ 3 ∣ 1527)) : ∃ q : ℕ, q.Prime ∧ (2 * 1527 - q * 9).Prime :=
  absurd hd (by norm_num)
private theorem exists_1528 (hd : (¬ 3 ∣ 1528)) : ∃ q : ℕ, q.Prime ∧ (2 * 1528 - q * 9).Prime :=
  ⟨5, by norm_num, by norm_num⟩
private theorem exists_1529 (hd : (¬ 3 ∣ 1529)) : ∃ q : ℕ, q.Prime ∧ (2 * 1529 - q * 9).Prime :=
  ⟨19, by norm_num, by norm_num⟩
private theorem exists_1530 (hd : (¬ 3 ∣ 1530)) : ∃ q : ℕ, q.Prime ∧ (2 * 1530 - q * 9).Prime :=
  absurd hd (by norm_num)
private theorem exists_1531 (hd : (¬ 3 ∣ 1531)) : ∃ q : ℕ, q.Prime ∧ (2 * 1531 - q * 9).Prime :=
  ⟨7, by norm_num, by norm_num⟩
private theorem exists_1532 (hd : (¬ 3 ∣ 1532)) : ∃ q : ℕ, q.Prime ∧ (2 * 1532 - q * 9).Prime :=
  ⟨3, by norm_num, by norm_num⟩
private theorem exists_1533 (hd : (¬ 3 ∣ 1533)) : ∃ q : ℕ, q.Prime ∧ (2 * 1533 - q * 9).Prime :=
  absurd hd (by norm_num)
private theorem exists_1534 (hd : (¬ 3 ∣ 1534)) : ∃ q : ℕ, q.Prime ∧ (2 * 1534 - q * 9).Prime :=
  ⟨3, by norm_num, by norm_num⟩
private theorem exists_1535 (hd : (¬ 3 ∣ 1535)) : ∃ q : ℕ, q.Prime ∧ (2 * 1535 - q * 9).Prime :=
  ⟨11, by norm_num, by norm_num⟩
private theorem exists_1536 (hd : (¬ 3 ∣ 1536)) : ∃ q : ℕ, q.Prime ∧ (2 * 1536 - q * 9).Prime :=
  absurd hd (by norm_num)
private theorem exists_1537 (hd : (¬ 3 ∣ 1537)) : ∃ q : ℕ, q.Prime ∧ (2 * 1537 - q * 9).Prime :=
  ⟨7, by norm_num, by norm_num⟩
private theorem exists_1538 (hd : (¬ 3 ∣ 1538)) : ∃ q : ℕ, q.Prime ∧ (2 * 1538 - q * 9).Prime :=
  ⟨3, by norm_num, by norm_num⟩
private theorem exists_1539 (hd : (¬ 3 ∣ 1539)) : ∃ q : ℕ, q.Prime ∧ (2 * 1539 - q * 9).Prime :=
  absurd hd (by norm_num)
private theorem exists_1540 (hd : (¬ 3 ∣ 1540)) : ∃ q : ℕ, q.Prime ∧ (2 * 1540 - q * 9).Prime :=
  ⟨13, by norm_num, by norm_num⟩
private theorem exists_1541 (hd : (¬ 3 ∣ 1541)) : ∃ q : ℕ, q.Prime ∧ (2 * 1541 - q * 9).Prime :=
  ⟨5, by norm_num, by norm_num⟩
private theorem exists_1542 (hd : (¬ 3 ∣ 1542)) : ∃ q : ℕ, q.Prime ∧ (2 * 1542 - q * 9).Prime :=
  absurd hd (by norm_num)
private theorem exists_1543 (hd : (¬ 3 ∣ 1543)) : ∃ q : ℕ, q.Prime ∧ (2 * 1543 - q * 9).Prime :=
  ⟨5, by norm_num, by norm_num⟩
private theorem exists_1544 (hd : (¬ 3 ∣ 1544)) : ∃ q : ℕ, q.Prime ∧ (2 * 1544 - q * 9).Prime :=
  ⟨3, by norm_num, by norm_num⟩
private theorem exists_1545 (hd : (¬ 3 ∣ 1545)) : ∃ q : ℕ, q.Prime ∧ (2 * 1545 - q * 9).Prime :=
  absurd hd (by norm_num)
private theorem exists_1546 (hd : (¬ 3 ∣ 1546)) : ∃ q : ℕ, q.Prime ∧ (2 * 1546 - q * 9).Prime :=
  ⟨17, by norm_num, by norm_num⟩
private theorem exists_1547 (hd : (¬ 3 ∣ 1547)) : ∃ q : ℕ, q.Prime ∧ (2 * 1547 - q * 9).Prime :=
  ⟨3, by norm_num, by norm_num⟩
private theorem exists_1548 (hd : (¬ 3 ∣ 1548)) : ∃ q : ℕ, q.Prime ∧ (2 * 1548 - q * 9).Prime :=
  absurd hd (by norm_num)
private theorem exists_1549 (hd : (¬ 3 ∣ 1549)) : ∃ q : ℕ, q.Prime ∧ (2 * 1549 - q * 9).Prime :=
  ⟨11, by norm_num, by norm_num⟩
private theorem exists_1550 (hd : (¬ 3 ∣ 1550)) : ∃ q : ℕ, q.Prime ∧ (2 * 1550 - q * 9).Prime :=
  ⟨7, by norm_num, by norm_num⟩

private theorem block_1401_1425 (m : ℕ) (hlo : 1401 ≤ m) (hhi : m ≤ 1425) (h0 : (¬ 3 ∣ m)) :
    ∃ q : ℕ, q.Prime ∧ (2 * m - q * 9).Prime := by
  interval_cases m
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
  · exact exists_1420 h0
  · exact exists_1421 h0
  · exact exists_1422 h0
  · exact exists_1423 h0
  · exact exists_1424 h0
  · exact exists_1425 h0
private theorem block_1426_1450 (m : ℕ) (hlo : 1426 ≤ m) (hhi : m ≤ 1450) (h0 : (¬ 3 ∣ m)) :
    ∃ q : ℕ, q.Prime ∧ (2 * m - q * 9).Prime := by
  interval_cases m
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
  · exact exists_1445 h0
  · exact exists_1446 h0
  · exact exists_1447 h0
  · exact exists_1448 h0
  · exact exists_1449 h0
  · exact exists_1450 h0
private theorem block_1451_1475 (m : ℕ) (hlo : 1451 ≤ m) (hhi : m ≤ 1475) (h0 : (¬ 3 ∣ m)) :
    ∃ q : ℕ, q.Prime ∧ (2 * m - q * 9).Prime := by
  interval_cases m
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
  · exact exists_1470 h0
  · exact exists_1471 h0
  · exact exists_1472 h0
  · exact exists_1473 h0
  · exact exists_1474 h0
  · exact exists_1475 h0
private theorem block_1476_1500 (m : ℕ) (hlo : 1476 ≤ m) (hhi : m ≤ 1500) (h0 : (¬ 3 ∣ m)) :
    ∃ q : ℕ, q.Prime ∧ (2 * m - q * 9).Prime := by
  interval_cases m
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
private theorem block_1501_1525 (m : ℕ) (hlo : 1501 ≤ m) (hhi : m ≤ 1525) (h0 : (¬ 3 ∣ m)) :
    ∃ q : ℕ, q.Prime ∧ (2 * m - q * 9).Prime := by
  interval_cases m
  · exact exists_1501 h0
  · exact exists_1502 h0
  · exact exists_1503 h0
  · exact exists_1504 h0
  · exact exists_1505 h0
  · exact exists_1506 h0
  · exact exists_1507 h0
  · exact exists_1508 h0
  · exact exists_1509 h0
  · exact exists_1510 h0
  · exact exists_1511 h0
  · exact exists_1512 h0
  · exact exists_1513 h0
  · exact exists_1514 h0
  · exact exists_1515 h0
  · exact exists_1516 h0
  · exact exists_1517 h0
  · exact exists_1518 h0
  · exact exists_1519 h0
  · exact exists_1520 h0
  · exact exists_1521 h0
  · exact exists_1522 h0
  · exact exists_1523 h0
  · exact exists_1524 h0
  · exact exists_1525 h0
private theorem block_1526_1550 (m : ℕ) (hlo : 1526 ≤ m) (hhi : m ≤ 1550) (h0 : (¬ 3 ∣ m)) :
    ∃ q : ℕ, q.Prime ∧ (2 * m - q * 9).Prime := by
  interval_cases m
  · exact exists_1526 h0
  · exact exists_1527 h0
  · exact exists_1528 h0
  · exact exists_1529 h0
  · exact exists_1530 h0
  · exact exists_1531 h0
  · exact exists_1532 h0
  · exact exists_1533 h0
  · exact exists_1534 h0
  · exact exists_1535 h0
  · exact exists_1536 h0
  · exact exists_1537 h0
  · exact exists_1538 h0
  · exact exists_1539 h0
  · exact exists_1540 h0
  · exact exists_1541 h0
  · exact exists_1542 h0
  · exact exists_1543 h0
  · exact exists_1544 h0
  · exact exists_1545 h0
  · exact exists_1546 h0
  · exact exists_1547 h0
  · exact exists_1548 h0
  · exact exists_1549 h0
  · exact exists_1550 h0

private theorem of_range (m : ℕ) (hlo : 1401 ≤ m) (hN : m ≤ 1550) (h0 : (¬ 3 ∣ m)) :
    ∃ q : ℕ, q.Prime ∧ (2 * m - q * 9).Prime := by
  rcases Nat.lt_or_ge m 1426 with h1426 | h1426
  · exact block_1401_1425 m hlo (Nat.lt_succ_iff.mp h1426) h0
  rcases Nat.lt_or_ge m 1451 with h1451 | h1451
  · exact block_1426_1450 m h1426 (Nat.lt_succ_iff.mp h1451) h0
  rcases Nat.lt_or_ge m 1476 with h1476 | h1476
  · exact block_1451_1475 m h1451 (Nat.lt_succ_iff.mp h1476) h0
  rcases Nat.lt_or_ge m 1501 with h1501 | h1501
  · exact block_1476_1500 m h1476 (Nat.lt_succ_iff.mp h1501) h0
  rcases Nat.lt_or_ge m 1526 with h1526 | h1526
  · exact block_1501_1525 m h1501 (Nat.lt_succ_iff.mp h1526) h0
  exact block_1526_1550 m h1526 hN h0

def H1 : Prop := ∀ m : ℕ, 1400 < m → m ≤ 1550 → (¬ 3 ∣ m) → ∃ q : ℕ, q.Prime ∧ (2 * m - q * 9).Prime

def H2 : Prop := ∀ m : ℕ, 1550 < m → (¬ 3 ∣ m) → ∃ q : ℕ, q.Prime ∧ (2 * m - q * 9).Prime

theorem H1_holds : H1 := by
  intro m hlo hhi h0
  have hl : 1401 ≤ m := by omega
  exact of_range m hl hhi h0

theorem main : H1 → H2 → OMA.R_oeis_a064915_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 m hlo a0
  by_cases hle : m ≤ 1550
  · exact h1 m hlo hle a0
  · exact h2 m (by omega) a0

end OMA.R_oeis_a064915_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

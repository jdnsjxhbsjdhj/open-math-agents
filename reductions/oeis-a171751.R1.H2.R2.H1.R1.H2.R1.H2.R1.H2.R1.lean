import OMAReductions.R_oeis_a171751_R1_H2_R2_H1_R1_H2_R1_H2_R1
import Mathlib

/-! Threshold split for H2 of oeis-a171751.R1.H2.R2.H1.R1.H2.R1.H2.R1 at m = 1600 (cases in [1451, 1600]). -/

namespace OMA.R_oeis_a171751_R1_H2_R2_H1_R1_H2_R1_H2_R1_H2_R1

private theorem exists_1451 (hm : 1451 % 2 = 1) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1451 ∧ (1451 * k + 1).Prime :=
  ⟨2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1452 (hm : 1452 % 2 = 1) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1452 ∧ (1452 * k + 1).Prime :=
  absurd hm (by norm_num)
private theorem exists_1453 (hm : 1453 % 2 = 1) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1453 ∧ (1453 * k + 1).Prime :=
  ⟨4, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1454 (hm : 1454 % 2 = 1) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1454 ∧ (1454 * k + 1).Prime :=
  absurd hm (by norm_num)
private theorem exists_1455 (hm : 1455 % 2 = 1) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1455 ∧ (1455 * k + 1).Prime :=
  ⟨4, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1456 (hm : 1456 % 2 = 1) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1456 ∧ (1456 * k + 1).Prime :=
  absurd hm (by norm_num)
private theorem exists_1457 (hm : 1457 % 2 = 1) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1457 ∧ (1457 * k + 1).Prime :=
  ⟨8, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1458 (hm : 1458 % 2 = 1) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1458 ∧ (1458 * k + 1).Prime :=
  absurd hm (by norm_num)
private theorem exists_1459 (hm : 1459 % 2 = 1) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1459 ∧ (1459 * k + 1).Prime :=
  ⟨10, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1460 (hm : 1460 % 2 = 1) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1460 ∧ (1460 * k + 1).Prime :=
  absurd hm (by norm_num)
private theorem exists_1461 (hm : 1461 % 2 = 1) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1461 ∧ (1461 * k + 1).Prime :=
  ⟨8, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1462 (hm : 1462 % 2 = 1) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1462 ∧ (1462 * k + 1).Prime :=
  absurd hm (by norm_num)
private theorem exists_1463 (hm : 1463 % 2 = 1) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1463 ∧ (1463 * k + 1).Prime :=
  ⟨2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1464 (hm : 1464 % 2 = 1) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1464 ∧ (1464 * k + 1).Prime :=
  absurd hm (by norm_num)
private theorem exists_1465 (hm : 1465 % 2 = 1) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1465 ∧ (1465 * k + 1).Prime :=
  ⟨4, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1466 (hm : 1466 % 2 = 1) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1466 ∧ (1466 * k + 1).Prime :=
  absurd hm (by norm_num)
private theorem exists_1467 (hm : 1467 % 2 = 1) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1467 ∧ (1467 * k + 1).Prime :=
  ⟨4, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1468 (hm : 1468 % 2 = 1) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1468 ∧ (1468 * k + 1).Prime :=
  absurd hm (by norm_num)
private theorem exists_1469 (hm : 1469 % 2 = 1) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1469 ∧ (1469 * k + 1).Prime :=
  ⟨2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1470 (hm : 1470 % 2 = 1) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1470 ∧ (1470 * k + 1).Prime :=
  absurd hm (by norm_num)
private theorem exists_1471 (hm : 1471 % 2 = 1) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1471 ∧ (1471 * k + 1).Prime :=
  ⟨16, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1472 (hm : 1472 % 2 = 1) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1472 ∧ (1472 * k + 1).Prime :=
  absurd hm (by norm_num)
private theorem exists_1473 (hm : 1473 % 2 = 1) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1473 ∧ (1473 * k + 1).Prime :=
  ⟨6, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1474 (hm : 1474 % 2 = 1) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1474 ∧ (1474 * k + 1).Prime :=
  absurd hm (by norm_num)
private theorem exists_1475 (hm : 1475 % 2 = 1) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1475 ∧ (1475 * k + 1).Prime :=
  ⟨8, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1476 (hm : 1476 % 2 = 1) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1476 ∧ (1476 * k + 1).Prime :=
  absurd hm (by norm_num)
private theorem exists_1477 (hm : 1477 % 2 = 1) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1477 ∧ (1477 * k + 1).Prime :=
  ⟨6, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1478 (hm : 1478 % 2 = 1) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1478 ∧ (1478 * k + 1).Prime :=
  absurd hm (by norm_num)
private theorem exists_1479 (hm : 1479 % 2 = 1) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1479 ∧ (1479 * k + 1).Prime :=
  ⟨8, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1480 (hm : 1480 % 2 = 1) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1480 ∧ (1480 * k + 1).Prime :=
  absurd hm (by norm_num)
private theorem exists_1481 (hm : 1481 % 2 = 1) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1481 ∧ (1481 * k + 1).Prime :=
  ⟨2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1482 (hm : 1482 % 2 = 1) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1482 ∧ (1482 * k + 1).Prime :=
  absurd hm (by norm_num)
private theorem exists_1483 (hm : 1483 % 2 = 1) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1483 ∧ (1483 * k + 1).Prime :=
  ⟨10, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1484 (hm : 1484 % 2 = 1) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1484 ∧ (1484 * k + 1).Prime :=
  absurd hm (by norm_num)
private theorem exists_1485 (hm : 1485 % 2 = 1) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1485 ∧ (1485 * k + 1).Prime :=
  ⟨2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1486 (hm : 1486 % 2 = 1) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1486 ∧ (1486 * k + 1).Prime :=
  absurd hm (by norm_num)
private theorem exists_1487 (hm : 1487 % 2 = 1) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1487 ∧ (1487 * k + 1).Prime :=
  ⟨6, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1488 (hm : 1488 % 2 = 1) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1488 ∧ (1488 * k + 1).Prime :=
  absurd hm (by norm_num)
private theorem exists_1489 (hm : 1489 % 2 = 1) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1489 ∧ (1489 * k + 1).Prime :=
  ⟨10, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1490 (hm : 1490 % 2 = 1) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1490 ∧ (1490 * k + 1).Prime :=
  absurd hm (by norm_num)
private theorem exists_1491 (hm : 1491 % 2 = 1) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1491 ∧ (1491 * k + 1).Prime :=
  ⟨16, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1492 (hm : 1492 % 2 = 1) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1492 ∧ (1492 * k + 1).Prime :=
  absurd hm (by norm_num)
private theorem exists_1493 (hm : 1493 % 2 = 1) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1493 ∧ (1493 * k + 1).Prime :=
  ⟨14, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1494 (hm : 1494 % 2 = 1) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1494 ∧ (1494 * k + 1).Prime :=
  absurd hm (by norm_num)
private theorem exists_1495 (hm : 1495 % 2 = 1) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1495 ∧ (1495 * k + 1).Prime :=
  ⟨4, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1496 (hm : 1496 % 2 = 1) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1496 ∧ (1496 * k + 1).Prime :=
  absurd hm (by norm_num)
private theorem exists_1497 (hm : 1497 % 2 = 1) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1497 ∧ (1497 * k + 1).Prime :=
  ⟨14, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1498 (hm : 1498 % 2 = 1) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1498 ∧ (1498 * k + 1).Prime :=
  absurd hm (by norm_num)
private theorem exists_1499 (hm : 1499 % 2 = 1) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1499 ∧ (1499 * k + 1).Prime :=
  ⟨2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1500 (hm : 1500 % 2 = 1) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1500 ∧ (1500 * k + 1).Prime :=
  absurd hm (by norm_num)
private theorem exists_1501 (hm : 1501 % 2 = 1) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1501 ∧ (1501 * k + 1).Prime :=
  ⟨6, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1502 (hm : 1502 % 2 = 1) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1502 ∧ (1502 * k + 1).Prime :=
  absurd hm (by norm_num)
private theorem exists_1503 (hm : 1503 % 2 = 1) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1503 ∧ (1503 * k + 1).Prime :=
  ⟨10, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1504 (hm : 1504 % 2 = 1) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1504 ∧ (1504 * k + 1).Prime :=
  absurd hm (by norm_num)
private theorem exists_1505 (hm : 1505 % 2 = 1) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1505 ∧ (1505 * k + 1).Prime :=
  ⟨2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1506 (hm : 1506 % 2 = 1) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1506 ∧ (1506 * k + 1).Prime :=
  absurd hm (by norm_num)
private theorem exists_1507 (hm : 1507 % 2 = 1) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1507 ∧ (1507 * k + 1).Prime :=
  ⟨4, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1508 (hm : 1508 % 2 = 1) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1508 ∧ (1508 * k + 1).Prime :=
  absurd hm (by norm_num)
private theorem exists_1509 (hm : 1509 % 2 = 1) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1509 ∧ (1509 * k + 1).Prime :=
  ⟨2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1510 (hm : 1510 % 2 = 1) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1510 ∧ (1510 * k + 1).Prime :=
  absurd hm (by norm_num)
private theorem exists_1511 (hm : 1511 % 2 = 1) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1511 ∧ (1511 * k + 1).Prime :=
  ⟨2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1512 (hm : 1512 % 2 = 1) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1512 ∧ (1512 * k + 1).Prime :=
  absurd hm (by norm_num)
private theorem exists_1513 (hm : 1513 % 2 = 1) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1513 ∧ (1513 * k + 1).Prime :=
  ⟨4, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1514 (hm : 1514 % 2 = 1) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1514 ∧ (1514 * k + 1).Prime :=
  absurd hm (by norm_num)
private theorem exists_1515 (hm : 1515 % 2 = 1) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1515 ∧ (1515 * k + 1).Prime :=
  ⟨6, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1516 (hm : 1516 % 2 = 1) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1516 ∧ (1516 * k + 1).Prime :=
  absurd hm (by norm_num)
private theorem exists_1517 (hm : 1517 % 2 = 1) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1517 ∧ (1517 * k + 1).Prime :=
  ⟨6, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1518 (hm : 1518 % 2 = 1) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1518 ∧ (1518 * k + 1).Prime :=
  absurd hm (by norm_num)
private theorem exists_1519 (hm : 1519 % 2 = 1) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1519 ∧ (1519 * k + 1).Prime :=
  ⟨12, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1520 (hm : 1520 % 2 = 1) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1520 ∧ (1520 * k + 1).Prime :=
  absurd hm (by norm_num)
private theorem exists_1521 (hm : 1521 % 2 = 1) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1521 ∧ (1521 * k + 1).Prime :=
  ⟨6, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1522 (hm : 1522 % 2 = 1) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1522 ∧ (1522 * k + 1).Prime :=
  absurd hm (by norm_num)
private theorem exists_1523 (hm : 1523 % 2 = 1) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1523 ∧ (1523 * k + 1).Prime :=
  ⟨14, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1524 (hm : 1524 % 2 = 1) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1524 ∧ (1524 * k + 1).Prime :=
  absurd hm (by norm_num)
private theorem exists_1525 (hm : 1525 % 2 = 1) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1525 ∧ (1525 * k + 1).Prime :=
  ⟨4, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1526 (hm : 1526 % 2 = 1) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1526 ∧ (1526 * k + 1).Prime :=
  absurd hm (by norm_num)
private theorem exists_1527 (hm : 1527 % 2 = 1) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1527 ∧ (1527 * k + 1).Prime :=
  ⟨10, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1528 (hm : 1528 % 2 = 1) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1528 ∧ (1528 * k + 1).Prime :=
  absurd hm (by norm_num)
private theorem exists_1529 (hm : 1529 % 2 = 1) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1529 ∧ (1529 * k + 1).Prime :=
  ⟨14, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1530 (hm : 1530 % 2 = 1) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1530 ∧ (1530 * k + 1).Prime :=
  absurd hm (by norm_num)
private theorem exists_1531 (hm : 1531 % 2 = 1) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1531 ∧ (1531 * k + 1).Prime :=
  ⟨6, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1532 (hm : 1532 % 2 = 1) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1532 ∧ (1532 * k + 1).Prime :=
  absurd hm (by norm_num)
private theorem exists_1533 (hm : 1533 % 2 = 1) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1533 ∧ (1533 * k + 1).Prime :=
  ⟨2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1534 (hm : 1534 % 2 = 1) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1534 ∧ (1534 * k + 1).Prime :=
  absurd hm (by norm_num)
private theorem exists_1535 (hm : 1535 % 2 = 1) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1535 ∧ (1535 * k + 1).Prime :=
  ⟨8, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1536 (hm : 1536 % 2 = 1) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1536 ∧ (1536 * k + 1).Prime :=
  absurd hm (by norm_num)
private theorem exists_1537 (hm : 1537 % 2 = 1) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1537 ∧ (1537 * k + 1).Prime :=
  ⟨16, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1538 (hm : 1538 % 2 = 1) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1538 ∧ (1538 * k + 1).Prime :=
  absurd hm (by norm_num)
private theorem exists_1539 (hm : 1539 % 2 = 1) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1539 ∧ (1539 * k + 1).Prime :=
  ⟨2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1540 (hm : 1540 % 2 = 1) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1540 ∧ (1540 * k + 1).Prime :=
  absurd hm (by norm_num)
private theorem exists_1541 (hm : 1541 % 2 = 1) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1541 ∧ (1541 * k + 1).Prime :=
  ⟨2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1542 (hm : 1542 % 2 = 1) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1542 ∧ (1542 * k + 1).Prime :=
  absurd hm (by norm_num)
private theorem exists_1543 (hm : 1543 % 2 = 1) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1543 ∧ (1543 * k + 1).Prime :=
  ⟨4, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1544 (hm : 1544 % 2 = 1) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1544 ∧ (1544 * k + 1).Prime :=
  absurd hm (by norm_num)
private theorem exists_1545 (hm : 1545 % 2 = 1) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1545 ∧ (1545 * k + 1).Prime :=
  ⟨10, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1546 (hm : 1546 % 2 = 1) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1546 ∧ (1546 * k + 1).Prime :=
  absurd hm (by norm_num)
private theorem exists_1547 (hm : 1547 % 2 = 1) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1547 ∧ (1547 * k + 1).Prime :=
  ⟨6, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1548 (hm : 1548 % 2 = 1) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1548 ∧ (1548 * k + 1).Prime :=
  absurd hm (by norm_num)
private theorem exists_1549 (hm : 1549 % 2 = 1) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1549 ∧ (1549 * k + 1).Prime :=
  ⟨4, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1550 (hm : 1550 % 2 = 1) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1550 ∧ (1550 * k + 1).Prime :=
  absurd hm (by norm_num)
private theorem exists_1551 (hm : 1551 % 2 = 1) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1551 ∧ (1551 * k + 1).Prime :=
  ⟨8, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1552 (hm : 1552 % 2 = 1) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1552 ∧ (1552 * k + 1).Prime :=
  absurd hm (by norm_num)
private theorem exists_1553 (hm : 1553 % 2 = 1) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1553 ∧ (1553 * k + 1).Prime :=
  ⟨6, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1554 (hm : 1554 % 2 = 1) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1554 ∧ (1554 * k + 1).Prime :=
  absurd hm (by norm_num)
private theorem exists_1555 (hm : 1555 % 2 = 1) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1555 ∧ (1555 * k + 1).Prime :=
  ⟨4, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1556 (hm : 1556 % 2 = 1) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1556 ∧ (1556 * k + 1).Prime :=
  absurd hm (by norm_num)
private theorem exists_1557 (hm : 1557 % 2 = 1) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1557 ∧ (1557 * k + 1).Prime :=
  ⟨4, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1558 (hm : 1558 % 2 = 1) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1558 ∧ (1558 * k + 1).Prime :=
  absurd hm (by norm_num)
private theorem exists_1559 (hm : 1559 % 2 = 1) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1559 ∧ (1559 * k + 1).Prime :=
  ⟨2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1560 (hm : 1560 % 2 = 1) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1560 ∧ (1560 * k + 1).Prime :=
  absurd hm (by norm_num)
private theorem exists_1561 (hm : 1561 % 2 = 1) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1561 ∧ (1561 * k + 1).Prime :=
  ⟨16, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1562 (hm : 1562 % 2 = 1) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1562 ∧ (1562 * k + 1).Prime :=
  absurd hm (by norm_num)
private theorem exists_1563 (hm : 1563 % 2 = 1) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1563 ∧ (1563 * k + 1).Prime :=
  ⟨12, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1564 (hm : 1564 % 2 = 1) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1564 ∧ (1564 * k + 1).Prime :=
  absurd hm (by norm_num)
private theorem exists_1565 (hm : 1565 % 2 = 1) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1565 ∧ (1565 * k + 1).Prime :=
  ⟨6, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1566 (hm : 1566 % 2 = 1) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1566 ∧ (1566 * k + 1).Prime :=
  absurd hm (by norm_num)
private theorem exists_1567 (hm : 1567 % 2 = 1) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1567 ∧ (1567 * k + 1).Prime :=
  ⟨4, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1568 (hm : 1568 % 2 = 1) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1568 ∧ (1568 * k + 1).Prime :=
  absurd hm (by norm_num)
private theorem exists_1569 (hm : 1569 % 2 = 1) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1569 ∧ (1569 * k + 1).Prime :=
  ⟨4, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1570 (hm : 1570 % 2 = 1) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1570 ∧ (1570 * k + 1).Prime :=
  absurd hm (by norm_num)
private theorem exists_1571 (hm : 1571 % 2 = 1) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1571 ∧ (1571 * k + 1).Prime :=
  ⟨8, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1572 (hm : 1572 % 2 = 1) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1572 ∧ (1572 * k + 1).Prime :=
  absurd hm (by norm_num)
private theorem exists_1573 (hm : 1573 % 2 = 1) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1573 ∧ (1573 * k + 1).Prime :=
  ⟨6, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1574 (hm : 1574 % 2 = 1) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1574 ∧ (1574 * k + 1).Prime :=
  absurd hm (by norm_num)
private theorem exists_1575 (hm : 1575 % 2 = 1) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1575 ∧ (1575 * k + 1).Prime :=
  ⟨4, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1576 (hm : 1576 % 2 = 1) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1576 ∧ (1576 * k + 1).Prime :=
  absurd hm (by norm_num)
private theorem exists_1577 (hm : 1577 % 2 = 1) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1577 ∧ (1577 * k + 1).Prime :=
  ⟨6, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1578 (hm : 1578 % 2 = 1) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1578 ∧ (1578 * k + 1).Prime :=
  absurd hm (by norm_num)
private theorem exists_1579 (hm : 1579 % 2 = 1) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1579 ∧ (1579 * k + 1).Prime :=
  ⟨4, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1580 (hm : 1580 % 2 = 1) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1580 ∧ (1580 * k + 1).Prime :=
  absurd hm (by norm_num)
private theorem exists_1581 (hm : 1581 % 2 = 1) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1581 ∧ (1581 * k + 1).Prime :=
  ⟨2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1582 (hm : 1582 % 2 = 1) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1582 ∧ (1582 * k + 1).Prime :=
  absurd hm (by norm_num)
private theorem exists_1583 (hm : 1583 % 2 = 1) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1583 ∧ (1583 * k + 1).Prime :=
  ⟨2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1584 (hm : 1584 % 2 = 1) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1584 ∧ (1584 * k + 1).Prime :=
  absurd hm (by norm_num)
private theorem exists_1585 (hm : 1585 % 2 = 1) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1585 ∧ (1585 * k + 1).Prime :=
  ⟨6, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1586 (hm : 1586 % 2 = 1) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1586 ∧ (1586 * k + 1).Prime :=
  absurd hm (by norm_num)
private theorem exists_1587 (hm : 1587 % 2 = 1) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1587 ∧ (1587 * k + 1).Prime :=
  ⟨8, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1588 (hm : 1588 % 2 = 1) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1588 ∧ (1588 * k + 1).Prime :=
  absurd hm (by norm_num)
private theorem exists_1589 (hm : 1589 % 2 = 1) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1589 ∧ (1589 * k + 1).Prime :=
  ⟨8, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1590 (hm : 1590 % 2 = 1) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1590 ∧ (1590 * k + 1).Prime :=
  absurd hm (by norm_num)
private theorem exists_1591 (hm : 1591 % 2 = 1) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1591 ∧ (1591 * k + 1).Prime :=
  ⟨6, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1592 (hm : 1592 % 2 = 1) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1592 ∧ (1592 * k + 1).Prime :=
  absurd hm (by norm_num)
private theorem exists_1593 (hm : 1593 % 2 = 1) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1593 ∧ (1593 * k + 1).Prime :=
  ⟨2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1594 (hm : 1594 % 2 = 1) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1594 ∧ (1594 * k + 1).Prime :=
  absurd hm (by norm_num)
private theorem exists_1595 (hm : 1595 % 2 = 1) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1595 ∧ (1595 * k + 1).Prime :=
  ⟨2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1596 (hm : 1596 % 2 = 1) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1596 ∧ (1596 * k + 1).Prime :=
  absurd hm (by norm_num)
private theorem exists_1597 (hm : 1597 % 2 = 1) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1597 ∧ (1597 * k + 1).Prime :=
  ⟨4, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1598 (hm : 1598 % 2 = 1) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1598 ∧ (1598 * k + 1).Prime :=
  absurd hm (by norm_num)
private theorem exists_1599 (hm : 1599 % 2 = 1) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1599 ∧ (1599 * k + 1).Prime :=
  ⟨4, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1600 (hm : 1600 % 2 = 1) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1600 ∧ (1600 * k + 1).Prime :=
  absurd hm (by norm_num)

private theorem block_1451_1475 (m : ℕ) (hlo : 1451 ≤ m) (hhi : m ≤ 1475) (h0 : m % 2 = 1) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ m ∧ (m * k + 1).Prime := by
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
private theorem block_1476_1500 (m : ℕ) (hlo : 1476 ≤ m) (hhi : m ≤ 1500) (h0 : m % 2 = 1) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ m ∧ (m * k + 1).Prime := by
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
private theorem block_1501_1525 (m : ℕ) (hlo : 1501 ≤ m) (hhi : m ≤ 1525) (h0 : m % 2 = 1) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ m ∧ (m * k + 1).Prime := by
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
private theorem block_1526_1550 (m : ℕ) (hlo : 1526 ≤ m) (hhi : m ≤ 1550) (h0 : m % 2 = 1) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ m ∧ (m * k + 1).Prime := by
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
private theorem block_1551_1575 (m : ℕ) (hlo : 1551 ≤ m) (hhi : m ≤ 1575) (h0 : m % 2 = 1) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ m ∧ (m * k + 1).Prime := by
  interval_cases m
  · exact exists_1551 h0
  · exact exists_1552 h0
  · exact exists_1553 h0
  · exact exists_1554 h0
  · exact exists_1555 h0
  · exact exists_1556 h0
  · exact exists_1557 h0
  · exact exists_1558 h0
  · exact exists_1559 h0
  · exact exists_1560 h0
  · exact exists_1561 h0
  · exact exists_1562 h0
  · exact exists_1563 h0
  · exact exists_1564 h0
  · exact exists_1565 h0
  · exact exists_1566 h0
  · exact exists_1567 h0
  · exact exists_1568 h0
  · exact exists_1569 h0
  · exact exists_1570 h0
  · exact exists_1571 h0
  · exact exists_1572 h0
  · exact exists_1573 h0
  · exact exists_1574 h0
  · exact exists_1575 h0
private theorem block_1576_1600 (m : ℕ) (hlo : 1576 ≤ m) (hhi : m ≤ 1600) (h0 : m % 2 = 1) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ m ∧ (m * k + 1).Prime := by
  interval_cases m
  · exact exists_1576 h0
  · exact exists_1577 h0
  · exact exists_1578 h0
  · exact exists_1579 h0
  · exact exists_1580 h0
  · exact exists_1581 h0
  · exact exists_1582 h0
  · exact exists_1583 h0
  · exact exists_1584 h0
  · exact exists_1585 h0
  · exact exists_1586 h0
  · exact exists_1587 h0
  · exact exists_1588 h0
  · exact exists_1589 h0
  · exact exists_1590 h0
  · exact exists_1591 h0
  · exact exists_1592 h0
  · exact exists_1593 h0
  · exact exists_1594 h0
  · exact exists_1595 h0
  · exact exists_1596 h0
  · exact exists_1597 h0
  · exact exists_1598 h0
  · exact exists_1599 h0
  · exact exists_1600 h0

private theorem of_range (m : ℕ) (hlo : 1451 ≤ m) (hN : m ≤ 1600) (h0 : m % 2 = 1) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ m ∧ (m * k + 1).Prime := by
  rcases Nat.lt_or_ge m 1476 with h1476 | h1476
  · exact block_1451_1475 m hlo (Nat.lt_succ_iff.mp h1476) h0
  rcases Nat.lt_or_ge m 1501 with h1501 | h1501
  · exact block_1476_1500 m h1476 (Nat.lt_succ_iff.mp h1501) h0
  rcases Nat.lt_or_ge m 1526 with h1526 | h1526
  · exact block_1501_1525 m h1501 (Nat.lt_succ_iff.mp h1526) h0
  rcases Nat.lt_or_ge m 1551 with h1551 | h1551
  · exact block_1526_1550 m h1526 (Nat.lt_succ_iff.mp h1551) h0
  rcases Nat.lt_or_ge m 1576 with h1576 | h1576
  · exact block_1551_1575 m h1551 (Nat.lt_succ_iff.mp h1576) h0
  exact block_1576_1600 m h1576 hN h0

def H1 : Prop := ∀ m : ℕ, 1450 < m → m ≤ 1600 → m % 2 = 1 → ∃ k : ℕ, 1 ≤ k ∧ k ≤ m ∧ (m * k + 1).Prime

def H2 : Prop := ∀ m : ℕ, 1600 < m → m % 2 = 1 → ∃ k : ℕ, 1 ≤ k ∧ k ≤ m ∧ (m * k + 1).Prime

theorem H1_holds : H1 := by
  intro m hlo hhi h0
  have hl : 1451 ≤ m := by omega
  exact of_range m hl hhi h0

theorem main : H1 → H2 → OMA.R_oeis_a171751_R1_H2_R2_H1_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 m hlo a0
  by_cases hle : m ≤ 1600
  · exact h1 m hlo hle a0
  · exact h2 m (by omega) a0

end OMA.R_oeis_a171751_R1_H2_R2_H1_R1_H2_R1_H2_R1_H2_R1

import OMAReductions.R_oeis_a219026_R1_H1_R1_H2_R1_H2_R1
import Mathlib

/-! Threshold split for H2 of oeis-a219026.R1.H1.R1.H2.R1.H2.R1 at n = 1600 (cases in [1451, 1600]). -/

namespace OMA.R_oeis_a219026_R1_H1_R1_H2_R1_H2_R1_H2_R1

private theorem exists_1451 (ho : Odd 1451) : ∃ p : ℕ, p ≤ 1451 ∧ Nat.Prime p ∧ Nat.Prime (2 * 1451 - p) ∧ Nat.Prime (2 * 1451 + p - 2) :=
  ⟨101, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1452 (ho : Odd 1452) : ∃ p : ℕ, p ≤ 1452 ∧ Nat.Prime p ∧ Nat.Prime (2 * 1452 - p) ∧ Nat.Prime (2 * 1452 + p - 2) :=
  absurd ho (by decide)
private theorem exists_1453 (ho : Odd 1453) : ∃ p : ℕ, p ≤ 1453 ∧ Nat.Prime p ∧ Nat.Prime (2 * 1453 - p) ∧ Nat.Prime (2 * 1453 + p - 2) :=
  ⟨157, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1454 (ho : Odd 1454) : ∃ p : ℕ, p ≤ 1454 ∧ Nat.Prime p ∧ Nat.Prime (2 * 1454 - p) ∧ Nat.Prime (2 * 1454 + p - 2) :=
  absurd ho (by decide)
private theorem exists_1455 (ho : Odd 1455) : ∃ p : ℕ, p ≤ 1455 ∧ Nat.Prime p ∧ Nat.Prime (2 * 1455 - p) ∧ Nat.Prime (2 * 1455 + p - 2) :=
  ⟨31, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1456 (ho : Odd 1456) : ∃ p : ℕ, p ≤ 1456 ∧ Nat.Prime p ∧ Nat.Prime (2 * 1456 - p) ∧ Nat.Prime (2 * 1456 + p - 2) :=
  absurd ho (by decide)
private theorem exists_1457 (ho : Odd 1457) : ∃ p : ℕ, p ≤ 1457 ∧ Nat.Prime p ∧ Nat.Prime (2 * 1457 - p) ∧ Nat.Prime (2 * 1457 + p - 2) :=
  ⟨5, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1458 (ho : Odd 1458) : ∃ p : ℕ, p ≤ 1458 ∧ Nat.Prime p ∧ Nat.Prime (2 * 1458 - p) ∧ Nat.Prime (2 * 1458 + p - 2) :=
  absurd ho (by decide)
private theorem exists_1459 (ho : Odd 1459) : ∃ p : ℕ, p ≤ 1459 ∧ Nat.Prime p ∧ Nat.Prime (2 * 1459 - p) ∧ Nat.Prime (2 * 1459 + p - 2) :=
  ⟨151, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1460 (ho : Odd 1460) : ∃ p : ℕ, p ≤ 1460 ∧ Nat.Prime p ∧ Nat.Prime (2 * 1460 - p) ∧ Nat.Prime (2 * 1460 + p - 2) :=
  absurd ho (by decide)
private theorem exists_1461 (ho : Odd 1461) : ∃ p : ℕ, p ≤ 1461 ∧ Nat.Prime p ∧ Nat.Prime (2 * 1461 - p) ∧ Nat.Prime (2 * 1461 + p - 2) :=
  ⟨19, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1462 (ho : Odd 1462) : ∃ p : ℕ, p ≤ 1462 ∧ Nat.Prime p ∧ Nat.Prime (2 * 1462 - p) ∧ Nat.Prime (2 * 1462 + p - 2) :=
  absurd ho (by decide)
private theorem exists_1463 (ho : Odd 1463) : ∃ p : ℕ, p ≤ 1463 ∧ Nat.Prime p ∧ Nat.Prime (2 * 1463 - p) ∧ Nat.Prime (2 * 1463 + p - 2) :=
  ⟨29, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1464 (ho : Odd 1464) : ∃ p : ℕ, p ≤ 1464 ∧ Nat.Prime p ∧ Nat.Prime (2 * 1464 - p) ∧ Nat.Prime (2 * 1464 + p - 2) :=
  absurd ho (by decide)
private theorem exists_1465 (ho : Odd 1465) : ∃ p : ℕ, p ≤ 1465 ∧ Nat.Prime p ∧ Nat.Prime (2 * 1465 - p) ∧ Nat.Prime (2 * 1465 + p - 2) :=
  ⟨43, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1466 (ho : Odd 1466) : ∃ p : ℕ, p ≤ 1466 ∧ Nat.Prime p ∧ Nat.Prime (2 * 1466 - p) ∧ Nat.Prime (2 * 1466 + p - 2) :=
  absurd ho (by decide)
private theorem exists_1467 (ho : Odd 1467) : ∃ p : ℕ, p ≤ 1467 ∧ Nat.Prime p ∧ Nat.Prime (2 * 1467 - p) ∧ Nat.Prime (2 * 1467 + p - 2) :=
  ⟨7, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1468 (ho : Odd 1468) : ∃ p : ℕ, p ≤ 1468 ∧ Nat.Prime p ∧ Nat.Prime (2 * 1468 - p) ∧ Nat.Prime (2 * 1468 + p - 2) :=
  absurd ho (by decide)
private theorem exists_1469 (ho : Odd 1469) : ∃ p : ℕ, p ≤ 1469 ∧ Nat.Prime p ∧ Nat.Prime (2 * 1469 - p) ∧ Nat.Prime (2 * 1469 + p - 2) :=
  ⟨101, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1470 (ho : Odd 1470) : ∃ p : ℕ, p ≤ 1470 ∧ Nat.Prime p ∧ Nat.Prime (2 * 1470 - p) ∧ Nat.Prime (2 * 1470 + p - 2) :=
  absurd ho (by decide)
private theorem exists_1471 (ho : Odd 1471) : ∃ p : ℕ, p ≤ 1471 ∧ Nat.Prime p ∧ Nat.Prime (2 * 1471 - p) ∧ Nat.Prime (2 * 1471 + p - 2) :=
  ⟨109, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1472 (ho : Odd 1472) : ∃ p : ℕ, p ≤ 1472 ∧ Nat.Prime p ∧ Nat.Prime (2 * 1472 - p) ∧ Nat.Prime (2 * 1472 + p - 2) :=
  absurd ho (by decide)
private theorem exists_1473 (ho : Odd 1473) : ∃ p : ℕ, p ≤ 1473 ∧ Nat.Prime p ∧ Nat.Prime (2 * 1473 - p) ∧ Nat.Prime (2 * 1473 + p - 2) :=
  ⟨19, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1474 (ho : Odd 1474) : ∃ p : ℕ, p ≤ 1474 ∧ Nat.Prime p ∧ Nat.Prime (2 * 1474 - p) ∧ Nat.Prime (2 * 1474 + p - 2) :=
  absurd ho (by decide)
private theorem exists_1475 (ho : Odd 1475) : ∃ p : ℕ, p ≤ 1475 ∧ Nat.Prime p ∧ Nat.Prime (2 * 1475 - p) ∧ Nat.Prime (2 * 1475 + p - 2) :=
  ⟨23, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1476 (ho : Odd 1476) : ∃ p : ℕ, p ≤ 1476 ∧ Nat.Prime p ∧ Nat.Prime (2 * 1476 - p) ∧ Nat.Prime (2 * 1476 + p - 2) :=
  absurd ho (by decide)
private theorem exists_1477 (ho : Odd 1477) : ∃ p : ℕ, p ≤ 1477 ∧ Nat.Prime p ∧ Nat.Prime (2 * 1477 - p) ∧ Nat.Prime (2 * 1477 + p - 2) :=
  ⟨67, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1478 (ho : Odd 1478) : ∃ p : ℕ, p ≤ 1478 ∧ Nat.Prime p ∧ Nat.Prime (2 * 1478 - p) ∧ Nat.Prime (2 * 1478 + p - 2) :=
  absurd ho (by decide)
private theorem exists_1479 (ho : Odd 1479) : ∃ p : ℕ, p ≤ 1479 ∧ Nat.Prime p ∧ Nat.Prime (2 * 1479 - p) ∧ Nat.Prime (2 * 1479 + p - 2) :=
  ⟨181, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1480 (ho : Odd 1480) : ∃ p : ℕ, p ≤ 1480 ∧ Nat.Prime p ∧ Nat.Prime (2 * 1480 - p) ∧ Nat.Prime (2 * 1480 + p - 2) :=
  absurd ho (by decide)
private theorem exists_1481 (ho : Odd 1481) : ∃ p : ℕ, p ≤ 1481 ∧ Nat.Prime p ∧ Nat.Prime (2 * 1481 - p) ∧ Nat.Prime (2 * 1481 + p - 2) :=
  ⟨59, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1482 (ho : Odd 1482) : ∃ p : ℕ, p ≤ 1482 ∧ Nat.Prime p ∧ Nat.Prime (2 * 1482 - p) ∧ Nat.Prime (2 * 1482 + p - 2) :=
  absurd ho (by decide)
private theorem exists_1483 (ho : Odd 1483) : ∃ p : ℕ, p ≤ 1483 ∧ Nat.Prime p ∧ Nat.Prime (2 * 1483 - p) ∧ Nat.Prime (2 * 1483 + p - 2) :=
  ⟨199, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1484 (ho : Odd 1484) : ∃ p : ℕ, p ≤ 1484 ∧ Nat.Prime p ∧ Nat.Prime (2 * 1484 - p) ∧ Nat.Prime (2 * 1484 + p - 2) :=
  absurd ho (by decide)
private theorem exists_1485 (ho : Odd 1485) : ∃ p : ℕ, p ≤ 1485 ∧ Nat.Prime p ∧ Nat.Prime (2 * 1485 - p) ∧ Nat.Prime (2 * 1485 + p - 2) :=
  ⟨31, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1486 (ho : Odd 1486) : ∃ p : ℕ, p ≤ 1486 ∧ Nat.Prime p ∧ Nat.Prime (2 * 1486 - p) ∧ Nat.Prime (2 * 1486 + p - 2) :=
  absurd ho (by decide)
private theorem exists_1487 (ho : Odd 1487) : ∃ p : ℕ, p ≤ 1487 ∧ Nat.Prime p ∧ Nat.Prime (2 * 1487 - p) ∧ Nat.Prime (2 * 1487 + p - 2) :=
  ⟨47, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1488 (ho : Odd 1488) : ∃ p : ℕ, p ≤ 1488 ∧ Nat.Prime p ∧ Nat.Prime (2 * 1488 - p) ∧ Nat.Prime (2 * 1488 + p - 2) :=
  absurd ho (by decide)
private theorem exists_1489 (ho : Odd 1489) : ∃ p : ℕ, p ≤ 1489 ∧ Nat.Prime p ∧ Nat.Prime (2 * 1489 - p) ∧ Nat.Prime (2 * 1489 + p - 2) :=
  ⟨61, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1490 (ho : Odd 1490) : ∃ p : ℕ, p ≤ 1490 ∧ Nat.Prime p ∧ Nat.Prime (2 * 1490 - p) ∧ Nat.Prime (2 * 1490 + p - 2) :=
  absurd ho (by decide)
private theorem exists_1491 (ho : Odd 1491) : ∃ p : ℕ, p ≤ 1491 ∧ Nat.Prime p ∧ Nat.Prime (2 * 1491 - p) ∧ Nat.Prime (2 * 1491 + p - 2) :=
  ⟨19, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1492 (ho : Odd 1492) : ∃ p : ℕ, p ≤ 1492 ∧ Nat.Prime p ∧ Nat.Prime (2 * 1492 - p) ∧ Nat.Prime (2 * 1492 + p - 2) :=
  absurd ho (by decide)
private theorem exists_1493 (ho : Odd 1493) : ∃ p : ℕ, p ≤ 1493 ∧ Nat.Prime p ∧ Nat.Prime (2 * 1493 - p) ∧ Nat.Prime (2 * 1493 + p - 2) :=
  ⟨17, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1494 (ho : Odd 1494) : ∃ p : ℕ, p ≤ 1494 ∧ Nat.Prime p ∧ Nat.Prime (2 * 1494 - p) ∧ Nat.Prime (2 * 1494 + p - 2) :=
  absurd ho (by decide)
private theorem exists_1495 (ho : Odd 1495) : ∃ p : ℕ, p ≤ 1495 ∧ Nat.Prime p ∧ Nat.Prime (2 * 1495 - p) ∧ Nat.Prime (2 * 1495 + p - 2) :=
  ⟨73, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1496 (ho : Odd 1496) : ∃ p : ℕ, p ≤ 1496 ∧ Nat.Prime p ∧ Nat.Prime (2 * 1496 - p) ∧ Nat.Prime (2 * 1496 + p - 2) :=
  absurd ho (by decide)
private theorem exists_1497 (ho : Odd 1497) : ∃ p : ℕ, p ≤ 1497 ∧ Nat.Prime p ∧ Nat.Prime (2 * 1497 - p) ∧ Nat.Prime (2 * 1497 + p - 2) :=
  ⟨31, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1498 (ho : Odd 1498) : ∃ p : ℕ, p ≤ 1498 ∧ Nat.Prime p ∧ Nat.Prime (2 * 1498 - p) ∧ Nat.Prime (2 * 1498 + p - 2) :=
  absurd ho (by decide)
private theorem exists_1499 (ho : Odd 1499) : ∃ p : ℕ, p ≤ 1499 ∧ Nat.Prime p ∧ Nat.Prime (2 * 1499 - p) ∧ Nat.Prime (2 * 1499 + p - 2) :=
  ⟨41, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1500 (ho : Odd 1500) : ∃ p : ℕ, p ≤ 1500 ∧ Nat.Prime p ∧ Nat.Prime (2 * 1500 - p) ∧ Nat.Prime (2 * 1500 + p - 2) :=
  absurd ho (by decide)
private theorem exists_1501 (ho : Odd 1501) : ∃ p : ℕ, p ≤ 1501 ∧ Nat.Prime p ∧ Nat.Prime (2 * 1501 - p) ∧ Nat.Prime (2 * 1501 + p - 2) :=
  ⟨271, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1502 (ho : Odd 1502) : ∃ p : ℕ, p ≤ 1502 ∧ Nat.Prime p ∧ Nat.Prime (2 * 1502 - p) ∧ Nat.Prime (2 * 1502 + p - 2) :=
  absurd ho (by decide)
private theorem exists_1503 (ho : Odd 1503) : ∃ p : ℕ, p ≤ 1503 ∧ Nat.Prime p ∧ Nat.Prime (2 * 1503 - p) ∧ Nat.Prime (2 * 1503 + p - 2) :=
  ⟨7, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1504 (ho : Odd 1504) : ∃ p : ℕ, p ≤ 1504 ∧ Nat.Prime p ∧ Nat.Prime (2 * 1504 - p) ∧ Nat.Prime (2 * 1504 + p - 2) :=
  absurd ho (by decide)
private theorem exists_1505 (ho : Odd 1505) : ∃ p : ℕ, p ≤ 1505 ∧ Nat.Prime p ∧ Nat.Prime (2 * 1505 - p) ∧ Nat.Prime (2 * 1505 + p - 2) :=
  ⟨11, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1506 (ho : Odd 1506) : ∃ p : ℕ, p ≤ 1506 ∧ Nat.Prime p ∧ Nat.Prime (2 * 1506 - p) ∧ Nat.Prime (2 * 1506 + p - 2) :=
  absurd ho (by decide)
private theorem exists_1507 (ho : Odd 1507) : ∃ p : ℕ, p ≤ 1507 ∧ Nat.Prime p ∧ Nat.Prime (2 * 1507 - p) ∧ Nat.Prime (2 * 1507 + p - 2) :=
  ⟨97, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1508 (ho : Odd 1508) : ∃ p : ℕ, p ≤ 1508 ∧ Nat.Prime p ∧ Nat.Prime (2 * 1508 - p) ∧ Nat.Prime (2 * 1508 + p - 2) :=
  absurd ho (by decide)
private theorem exists_1509 (ho : Odd 1509) : ∃ p : ℕ, p ≤ 1509 ∧ Nat.Prime p ∧ Nat.Prime (2 * 1509 - p) ∧ Nat.Prime (2 * 1509 + p - 2) :=
  ⟨7, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1510 (ho : Odd 1510) : ∃ p : ℕ, p ≤ 1510 ∧ Nat.Prime p ∧ Nat.Prime (2 * 1510 - p) ∧ Nat.Prime (2 * 1510 + p - 2) :=
  absurd ho (by decide)
private theorem exists_1511 (ho : Odd 1511) : ∃ p : ℕ, p ≤ 1511 ∧ Nat.Prime p ∧ Nat.Prime (2 * 1511 - p) ∧ Nat.Prime (2 * 1511 + p - 2) :=
  ⟨3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1512 (ho : Odd 1512) : ∃ p : ℕ, p ≤ 1512 ∧ Nat.Prime p ∧ Nat.Prime (2 * 1512 - p) ∧ Nat.Prime (2 * 1512 + p - 2) :=
  absurd ho (by decide)
private theorem exists_1513 (ho : Odd 1513) : ∃ p : ℕ, p ≤ 1513 ∧ Nat.Prime p ∧ Nat.Prime (2 * 1513 - p) ∧ Nat.Prime (2 * 1513 + p - 2) :=
  ⟨139, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1514 (ho : Odd 1514) : ∃ p : ℕ, p ≤ 1514 ∧ Nat.Prime p ∧ Nat.Prime (2 * 1514 - p) ∧ Nat.Prime (2 * 1514 + p - 2) :=
  absurd ho (by decide)
private theorem exists_1515 (ho : Odd 1515) : ∃ p : ℕ, p ≤ 1515 ∧ Nat.Prime p ∧ Nat.Prime (2 * 1515 - p) ∧ Nat.Prime (2 * 1515 + p - 2) :=
  ⟨61, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1516 (ho : Odd 1516) : ∃ p : ℕ, p ≤ 1516 ∧ Nat.Prime p ∧ Nat.Prime (2 * 1516 - p) ∧ Nat.Prime (2 * 1516 + p - 2) :=
  absurd ho (by decide)
private theorem exists_1517 (ho : Odd 1517) : ∃ p : ℕ, p ≤ 1517 ∧ Nat.Prime p ∧ Nat.Prime (2 * 1517 - p) ∧ Nat.Prime (2 * 1517 + p - 2) :=
  ⟨131, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1518 (ho : Odd 1518) : ∃ p : ℕ, p ≤ 1518 ∧ Nat.Prime p ∧ Nat.Prime (2 * 1518 - p) ∧ Nat.Prime (2 * 1518 + p - 2) :=
  absurd ho (by decide)
private theorem exists_1519 (ho : Odd 1519) : ∃ p : ℕ, p ≤ 1519 ∧ Nat.Prime p ∧ Nat.Prime (2 * 1519 - p) ∧ Nat.Prime (2 * 1519 + p - 2) :=
  ⟨151, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1520 (ho : Odd 1520) : ∃ p : ℕ, p ≤ 1520 ∧ Nat.Prime p ∧ Nat.Prime (2 * 1520 - p) ∧ Nat.Prime (2 * 1520 + p - 2) :=
  absurd ho (by decide)
private theorem exists_1521 (ho : Odd 1521) : ∃ p : ℕ, p ≤ 1521 ∧ Nat.Prime p ∧ Nat.Prime (2 * 1521 - p) ∧ Nat.Prime (2 * 1521 + p - 2) :=
  ⟨43, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1522 (ho : Odd 1522) : ∃ p : ℕ, p ≤ 1522 ∧ Nat.Prime p ∧ Nat.Prime (2 * 1522 - p) ∧ Nat.Prime (2 * 1522 + p - 2) :=
  absurd ho (by decide)
private theorem exists_1523 (ho : Odd 1523) : ∃ p : ℕ, p ≤ 1523 ∧ Nat.Prime p ∧ Nat.Prime (2 * 1523 - p) ∧ Nat.Prime (2 * 1523 + p - 2) :=
  ⟨5, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1524 (ho : Odd 1524) : ∃ p : ℕ, p ≤ 1524 ∧ Nat.Prime p ∧ Nat.Prime (2 * 1524 - p) ∧ Nat.Prime (2 * 1524 + p - 2) :=
  absurd ho (by decide)
private theorem exists_1525 (ho : Odd 1525) : ∃ p : ℕ, p ≤ 1525 ∧ Nat.Prime p ∧ Nat.Prime (2 * 1525 - p) ∧ Nat.Prime (2 * 1525 + p - 2) :=
  ⟨13, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1526 (ho : Odd 1526) : ∃ p : ℕ, p ≤ 1526 ∧ Nat.Prime p ∧ Nat.Prime (2 * 1526 - p) ∧ Nat.Prime (2 * 1526 + p - 2) :=
  absurd ho (by decide)
private theorem exists_1527 (ho : Odd 1527) : ∃ p : ℕ, p ≤ 1527 ∧ Nat.Prime p ∧ Nat.Prime (2 * 1527 - p) ∧ Nat.Prime (2 * 1527 + p - 2) :=
  ⟨31, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1528 (ho : Odd 1528) : ∃ p : ℕ, p ≤ 1528 ∧ Nat.Prime p ∧ Nat.Prime (2 * 1528 - p) ∧ Nat.Prime (2 * 1528 + p - 2) :=
  absurd ho (by decide)
private theorem exists_1529 (ho : Odd 1529) : ∃ p : ℕ, p ≤ 1529 ∧ Nat.Prime p ∧ Nat.Prime (2 * 1529 - p) ∧ Nat.Prime (2 * 1529 + p - 2) :=
  ⟨131, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1530 (ho : Odd 1530) : ∃ p : ℕ, p ≤ 1530 ∧ Nat.Prime p ∧ Nat.Prime (2 * 1530 - p) ∧ Nat.Prime (2 * 1530 + p - 2) :=
  absurd ho (by decide)
private theorem exists_1531 (ho : Odd 1531) : ∃ p : ℕ, p ≤ 1531 ∧ Nat.Prime p ∧ Nat.Prime (2 * 1531 - p) ∧ Nat.Prime (2 * 1531 + p - 2) :=
  ⟨61, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1532 (ho : Odd 1532) : ∃ p : ℕ, p ≤ 1532 ∧ Nat.Prime p ∧ Nat.Prime (2 * 1532 - p) ∧ Nat.Prime (2 * 1532 + p - 2) :=
  absurd ho (by decide)
private theorem exists_1533 (ho : Odd 1533) : ∃ p : ℕ, p ≤ 1533 ∧ Nat.Prime p ∧ Nat.Prime (2 * 1533 - p) ∧ Nat.Prime (2 * 1533 + p - 2) :=
  ⟨103, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1534 (ho : Odd 1534) : ∃ p : ℕ, p ≤ 1534 ∧ Nat.Prime p ∧ Nat.Prime (2 * 1534 - p) ∧ Nat.Prime (2 * 1534 + p - 2) :=
  absurd ho (by decide)
private theorem exists_1535 (ho : Odd 1535) : ∃ p : ℕ, p ≤ 1535 ∧ Nat.Prime p ∧ Nat.Prime (2 * 1535 - p) ∧ Nat.Prime (2 * 1535 + p - 2) :=
  ⟨101, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1536 (ho : Odd 1536) : ∃ p : ℕ, p ≤ 1536 ∧ Nat.Prime p ∧ Nat.Prime (2 * 1536 - p) ∧ Nat.Prime (2 * 1536 + p - 2) :=
  absurd ho (by decide)
private theorem exists_1537 (ho : Odd 1537) : ∃ p : ℕ, p ≤ 1537 ∧ Nat.Prime p ∧ Nat.Prime (2 * 1537 - p) ∧ Nat.Prime (2 * 1537 + p - 2) :=
  ⟨7, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1538 (ho : Odd 1538) : ∃ p : ℕ, p ≤ 1538 ∧ Nat.Prime p ∧ Nat.Prime (2 * 1538 - p) ∧ Nat.Prime (2 * 1538 + p - 2) :=
  absurd ho (by decide)
private theorem exists_1539 (ho : Odd 1539) : ∃ p : ℕ, p ≤ 1539 ∧ Nat.Prime p ∧ Nat.Prime (2 * 1539 - p) ∧ Nat.Prime (2 * 1539 + p - 2) :=
  ⟨181, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1540 (ho : Odd 1540) : ∃ p : ℕ, p ≤ 1540 ∧ Nat.Prime p ∧ Nat.Prime (2 * 1540 - p) ∧ Nat.Prime (2 * 1540 + p - 2) :=
  absurd ho (by decide)
private theorem exists_1541 (ho : Odd 1541) : ∃ p : ℕ, p ≤ 1541 ∧ Nat.Prime p ∧ Nat.Prime (2 * 1541 - p) ∧ Nat.Prime (2 * 1541 + p - 2) :=
  ⟨3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1542 (ho : Odd 1542) : ∃ p : ℕ, p ≤ 1542 ∧ Nat.Prime p ∧ Nat.Prime (2 * 1542 - p) ∧ Nat.Prime (2 * 1542 + p - 2) :=
  absurd ho (by decide)
private theorem exists_1543 (ho : Odd 1543) : ∃ p : ℕ, p ≤ 1543 ∧ Nat.Prime p ∧ Nat.Prime (2 * 1543 - p) ∧ Nat.Prime (2 * 1543 + p - 2) :=
  ⟨37, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1544 (ho : Odd 1544) : ∃ p : ℕ, p ≤ 1544 ∧ Nat.Prime p ∧ Nat.Prime (2 * 1544 - p) ∧ Nat.Prime (2 * 1544 + p - 2) :=
  absurd ho (by decide)
private theorem exists_1545 (ho : Odd 1545) : ∃ p : ℕ, p ≤ 1545 ∧ Nat.Prime p ∧ Nat.Prime (2 * 1545 - p) ∧ Nat.Prime (2 * 1545 + p - 2) :=
  ⟨79, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1546 (ho : Odd 1546) : ∃ p : ℕ, p ≤ 1546 ∧ Nat.Prime p ∧ Nat.Prime (2 * 1546 - p) ∧ Nat.Prime (2 * 1546 + p - 2) :=
  absurd ho (by decide)
private theorem exists_1547 (ho : Odd 1547) : ∃ p : ℕ, p ≤ 1547 ∧ Nat.Prime p ∧ Nat.Prime (2 * 1547 - p) ∧ Nat.Prime (2 * 1547 + p - 2) :=
  ⟨71, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1548 (ho : Odd 1548) : ∃ p : ℕ, p ≤ 1548 ∧ Nat.Prime p ∧ Nat.Prime (2 * 1548 - p) ∧ Nat.Prime (2 * 1548 + p - 2) :=
  absurd ho (by decide)
private theorem exists_1549 (ho : Odd 1549) : ∃ p : ℕ, p ≤ 1549 ∧ Nat.Prime p ∧ Nat.Prime (2 * 1549 - p) ∧ Nat.Prime (2 * 1549 + p - 2) :=
  ⟨211, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1550 (ho : Odd 1550) : ∃ p : ℕ, p ≤ 1550 ∧ Nat.Prime p ∧ Nat.Prime (2 * 1550 - p) ∧ Nat.Prime (2 * 1550 + p - 2) :=
  absurd ho (by decide)
private theorem exists_1551 (ho : Odd 1551) : ∃ p : ℕ, p ≤ 1551 ∧ Nat.Prime p ∧ Nat.Prime (2 * 1551 - p) ∧ Nat.Prime (2 * 1551 + p - 2) :=
  ⟨19, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1552 (ho : Odd 1552) : ∃ p : ℕ, p ≤ 1552 ∧ Nat.Prime p ∧ Nat.Prime (2 * 1552 - p) ∧ Nat.Prime (2 * 1552 + p - 2) :=
  absurd ho (by decide)
private theorem exists_1553 (ho : Odd 1553) : ∃ p : ℕ, p ≤ 1553 ∧ Nat.Prime p ∧ Nat.Prime (2 * 1553 - p) ∧ Nat.Prime (2 * 1553 + p - 2) :=
  ⟨17, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1554 (ho : Odd 1554) : ∃ p : ℕ, p ≤ 1554 ∧ Nat.Prime p ∧ Nat.Prime (2 * 1554 - p) ∧ Nat.Prime (2 * 1554 + p - 2) :=
  absurd ho (by decide)
private theorem exists_1555 (ho : Odd 1555) : ∃ p : ℕ, p ≤ 1555 ∧ Nat.Prime p ∧ Nat.Prime (2 * 1555 - p) ∧ Nat.Prime (2 * 1555 + p - 2) :=
  ⟨61, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1556 (ho : Odd 1556) : ∃ p : ℕ, p ≤ 1556 ∧ Nat.Prime p ∧ Nat.Prime (2 * 1556 - p) ∧ Nat.Prime (2 * 1556 + p - 2) :=
  absurd ho (by decide)
private theorem exists_1557 (ho : Odd 1557) : ∃ p : ℕ, p ≤ 1557 ∧ Nat.Prime p ∧ Nat.Prime (2 * 1557 - p) ∧ Nat.Prime (2 * 1557 + p - 2) :=
  ⟨211, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1558 (ho : Odd 1558) : ∃ p : ℕ, p ≤ 1558 ∧ Nat.Prime p ∧ Nat.Prime (2 * 1558 - p) ∧ Nat.Prime (2 * 1558 + p - 2) :=
  absurd ho (by decide)
private theorem exists_1559 (ho : Odd 1559) : ∃ p : ℕ, p ≤ 1559 ∧ Nat.Prime p ∧ Nat.Prime (2 * 1559 - p) ∧ Nat.Prime (2 * 1559 + p - 2) :=
  ⟨191, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1560 (ho : Odd 1560) : ∃ p : ℕ, p ≤ 1560 ∧ Nat.Prime p ∧ Nat.Prime (2 * 1560 - p) ∧ Nat.Prime (2 * 1560 + p - 2) :=
  absurd ho (by decide)
private theorem exists_1561 (ho : Odd 1561) : ∃ p : ℕ, p ≤ 1561 ∧ Nat.Prime p ∧ Nat.Prime (2 * 1561 - p) ∧ Nat.Prime (2 * 1561 + p - 2) :=
  ⟨43, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1562 (ho : Odd 1562) : ∃ p : ℕ, p ≤ 1562 ∧ Nat.Prime p ∧ Nat.Prime (2 * 1562 - p) ∧ Nat.Prime (2 * 1562 + p - 2) :=
  absurd ho (by decide)
private theorem exists_1563 (ho : Odd 1563) : ∃ p : ℕ, p ≤ 1563 ∧ Nat.Prime p ∧ Nat.Prime (2 * 1563 - p) ∧ Nat.Prime (2 * 1563 + p - 2) :=
  ⟨43, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1564 (ho : Odd 1564) : ∃ p : ℕ, p ≤ 1564 ∧ Nat.Prime p ∧ Nat.Prime (2 * 1564 - p) ∧ Nat.Prime (2 * 1564 + p - 2) :=
  absurd ho (by decide)
private theorem exists_1565 (ho : Odd 1565) : ∃ p : ℕ, p ≤ 1565 ∧ Nat.Prime p ∧ Nat.Prime (2 * 1565 - p) ∧ Nat.Prime (2 * 1565 + p - 2) :=
  ⟨41, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1566 (ho : Odd 1566) : ∃ p : ℕ, p ≤ 1566 ∧ Nat.Prime p ∧ Nat.Prime (2 * 1566 - p) ∧ Nat.Prime (2 * 1566 + p - 2) :=
  absurd ho (by decide)
private theorem exists_1567 (ho : Odd 1567) : ∃ p : ℕ, p ≤ 1567 ∧ Nat.Prime p ∧ Nat.Prime (2 * 1567 - p) ∧ Nat.Prime (2 * 1567 + p - 2) :=
  ⟨97, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1568 (ho : Odd 1568) : ∃ p : ℕ, p ≤ 1568 ∧ Nat.Prime p ∧ Nat.Prime (2 * 1568 - p) ∧ Nat.Prime (2 * 1568 + p - 2) :=
  absurd ho (by decide)
private theorem exists_1569 (ho : Odd 1569) : ∃ p : ℕ, p ≤ 1569 ∧ Nat.Prime p ∧ Nat.Prime (2 * 1569 - p) ∧ Nat.Prime (2 * 1569 + p - 2) :=
  ⟨211, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1570 (ho : Odd 1570) : ∃ p : ℕ, p ≤ 1570 ∧ Nat.Prime p ∧ Nat.Prime (2 * 1570 - p) ∧ Nat.Prime (2 * 1570 + p - 2) :=
  absurd ho (by decide)
private theorem exists_1571 (ho : Odd 1571) : ∃ p : ℕ, p ≤ 1571 ∧ Nat.Prime p ∧ Nat.Prime (2 * 1571 - p) ∧ Nat.Prime (2 * 1571 + p - 2) :=
  ⟨23, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1572 (ho : Odd 1572) : ∃ p : ℕ, p ≤ 1572 ∧ Nat.Prime p ∧ Nat.Prime (2 * 1572 - p) ∧ Nat.Prime (2 * 1572 + p - 2) :=
  absurd ho (by decide)
private theorem exists_1573 (ho : Odd 1573) : ∃ p : ℕ, p ≤ 1573 ∧ Nat.Prime p ∧ Nat.Prime (2 * 1573 - p) ∧ Nat.Prime (2 * 1573 + p - 2) :=
  ⟨37, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1574 (ho : Odd 1574) : ∃ p : ℕ, p ≤ 1574 ∧ Nat.Prime p ∧ Nat.Prime (2 * 1574 - p) ∧ Nat.Prime (2 * 1574 + p - 2) :=
  absurd ho (by decide)
private theorem exists_1575 (ho : Odd 1575) : ∃ p : ℕ, p ≤ 1575 ∧ Nat.Prime p ∧ Nat.Prime (2 * 1575 - p) ∧ Nat.Prime (2 * 1575 + p - 2) :=
  ⟨61, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1576 (ho : Odd 1576) : ∃ p : ℕ, p ≤ 1576 ∧ Nat.Prime p ∧ Nat.Prime (2 * 1576 - p) ∧ Nat.Prime (2 * 1576 + p - 2) :=
  absurd ho (by decide)
private theorem exists_1577 (ho : Odd 1577) : ∃ p : ℕ, p ≤ 1577 ∧ Nat.Prime p ∧ Nat.Prime (2 * 1577 - p) ∧ Nat.Prime (2 * 1577 + p - 2) :=
  ⟨17, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1578 (ho : Odd 1578) : ∃ p : ℕ, p ≤ 1578 ∧ Nat.Prime p ∧ Nat.Prime (2 * 1578 - p) ∧ Nat.Prime (2 * 1578 + p - 2) :=
  absurd ho (by decide)
private theorem exists_1579 (ho : Odd 1579) : ∃ p : ℕ, p ≤ 1579 ∧ Nat.Prime p ∧ Nat.Prime (2 * 1579 - p) ∧ Nat.Prime (2 * 1579 + p - 2) :=
  ⟨97, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1580 (ho : Odd 1580) : ∃ p : ℕ, p ≤ 1580 ∧ Nat.Prime p ∧ Nat.Prime (2 * 1580 - p) ∧ Nat.Prime (2 * 1580 + p - 2) :=
  absurd ho (by decide)
private theorem exists_1581 (ho : Odd 1581) : ∃ p : ℕ, p ≤ 1581 ∧ Nat.Prime p ∧ Nat.Prime (2 * 1581 - p) ∧ Nat.Prime (2 * 1581 + p - 2) :=
  ⟨43, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1582 (ho : Odd 1582) : ∃ p : ℕ, p ≤ 1582 ∧ Nat.Prime p ∧ Nat.Prime (2 * 1582 - p) ∧ Nat.Prime (2 * 1582 + p - 2) :=
  absurd ho (by decide)
private theorem exists_1583 (ho : Odd 1583) : ∃ p : ℕ, p ≤ 1583 ∧ Nat.Prime p ∧ Nat.Prime (2 * 1583 - p) ∧ Nat.Prime (2 * 1583 + p - 2) :=
  ⟨3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1584 (ho : Odd 1584) : ∃ p : ℕ, p ≤ 1584 ∧ Nat.Prime p ∧ Nat.Prime (2 * 1584 - p) ∧ Nat.Prime (2 * 1584 + p - 2) :=
  absurd ho (by decide)
private theorem exists_1585 (ho : Odd 1585) : ∃ p : ℕ, p ≤ 1585 ∧ Nat.Prime p ∧ Nat.Prime (2 * 1585 - p) ∧ Nat.Prime (2 * 1585 + p - 2) :=
  ⟨61, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1586 (ho : Odd 1586) : ∃ p : ℕ, p ≤ 1586 ∧ Nat.Prime p ∧ Nat.Prime (2 * 1586 - p) ∧ Nat.Prime (2 * 1586 + p - 2) :=
  absurd ho (by decide)
private theorem exists_1587 (ho : Odd 1587) : ∃ p : ℕ, p ≤ 1587 ∧ Nat.Prime p ∧ Nat.Prime (2 * 1587 - p) ∧ Nat.Prime (2 * 1587 + p - 2) :=
  ⟨37, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1588 (ho : Odd 1588) : ∃ p : ℕ, p ≤ 1588 ∧ Nat.Prime p ∧ Nat.Prime (2 * 1588 - p) ∧ Nat.Prime (2 * 1588 + p - 2) :=
  absurd ho (by decide)
private theorem exists_1589 (ho : Odd 1589) : ∃ p : ℕ, p ≤ 1589 ∧ Nat.Prime p ∧ Nat.Prime (2 * 1589 - p) ∧ Nat.Prime (2 * 1589 + p - 2) :=
  ⟨11, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1590 (ho : Odd 1590) : ∃ p : ℕ, p ≤ 1590 ∧ Nat.Prime p ∧ Nat.Prime (2 * 1590 - p) ∧ Nat.Prime (2 * 1590 + p - 2) :=
  absurd ho (by decide)
private theorem exists_1591 (ho : Odd 1591) : ∃ p : ℕ, p ≤ 1591 ∧ Nat.Prime p ∧ Nat.Prime (2 * 1591 - p) ∧ Nat.Prime (2 * 1591 + p - 2) :=
  ⟨73, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1592 (ho : Odd 1592) : ∃ p : ℕ, p ≤ 1592 ∧ Nat.Prime p ∧ Nat.Prime (2 * 1592 - p) ∧ Nat.Prime (2 * 1592 + p - 2) :=
  absurd ho (by decide)
private theorem exists_1593 (ho : Odd 1593) : ∃ p : ℕ, p ≤ 1593 ∧ Nat.Prime p ∧ Nat.Prime (2 * 1593 - p) ∧ Nat.Prime (2 * 1593 + p - 2) :=
  ⟨19, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1594 (ho : Odd 1594) : ∃ p : ℕ, p ≤ 1594 ∧ Nat.Prime p ∧ Nat.Prime (2 * 1594 - p) ∧ Nat.Prime (2 * 1594 + p - 2) :=
  absurd ho (by decide)
private theorem exists_1595 (ho : Odd 1595) : ∃ p : ℕ, p ≤ 1595 ∧ Nat.Prime p ∧ Nat.Prime (2 * 1595 - p) ∧ Nat.Prime (2 * 1595 + p - 2) :=
  ⟨3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1596 (ho : Odd 1596) : ∃ p : ℕ, p ≤ 1596 ∧ Nat.Prime p ∧ Nat.Prime (2 * 1596 - p) ∧ Nat.Prime (2 * 1596 + p - 2) :=
  absurd ho (by decide)
private theorem exists_1597 (ho : Odd 1597) : ∃ p : ℕ, p ≤ 1597 ∧ Nat.Prime p ∧ Nat.Prime (2 * 1597 - p) ∧ Nat.Prime (2 * 1597 + p - 2) :=
  ⟨127, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1598 (ho : Odd 1598) : ∃ p : ℕ, p ≤ 1598 ∧ Nat.Prime p ∧ Nat.Prime (2 * 1598 - p) ∧ Nat.Prime (2 * 1598 + p - 2) :=
  absurd ho (by decide)
private theorem exists_1599 (ho : Odd 1599) : ∃ p : ℕ, p ≤ 1599 ∧ Nat.Prime p ∧ Nat.Prime (2 * 1599 - p) ∧ Nat.Prime (2 * 1599 + p - 2) :=
  ⟨7, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1600 (ho : Odd 1600) : ∃ p : ℕ, p ≤ 1600 ∧ Nat.Prime p ∧ Nat.Prime (2 * 1600 - p) ∧ Nat.Prime (2 * 1600 + p - 2) :=
  absurd ho (by decide)

private theorem block_1451_1475 (n : ℕ) (hlo : 1451 ≤ n) (hhi : n ≤ 1475) (h0 : 150 < n) (h1 : Odd n) :
    ∃ p : ℕ, p ≤ n ∧ Nat.Prime p ∧ Nat.Prime (2 * n - p) ∧ Nat.Prime (2 * n + p - 2) := by
  interval_cases n
  · exact exists_1451 h1
  · exact exists_1452 h1
  · exact exists_1453 h1
  · exact exists_1454 h1
  · exact exists_1455 h1
  · exact exists_1456 h1
  · exact exists_1457 h1
  · exact exists_1458 h1
  · exact exists_1459 h1
  · exact exists_1460 h1
  · exact exists_1461 h1
  · exact exists_1462 h1
  · exact exists_1463 h1
  · exact exists_1464 h1
  · exact exists_1465 h1
  · exact exists_1466 h1
  · exact exists_1467 h1
  · exact exists_1468 h1
  · exact exists_1469 h1
  · exact exists_1470 h1
  · exact exists_1471 h1
  · exact exists_1472 h1
  · exact exists_1473 h1
  · exact exists_1474 h1
  · exact exists_1475 h1
private theorem block_1476_1500 (n : ℕ) (hlo : 1476 ≤ n) (hhi : n ≤ 1500) (h0 : 150 < n) (h1 : Odd n) :
    ∃ p : ℕ, p ≤ n ∧ Nat.Prime p ∧ Nat.Prime (2 * n - p) ∧ Nat.Prime (2 * n + p - 2) := by
  interval_cases n
  · exact exists_1476 h1
  · exact exists_1477 h1
  · exact exists_1478 h1
  · exact exists_1479 h1
  · exact exists_1480 h1
  · exact exists_1481 h1
  · exact exists_1482 h1
  · exact exists_1483 h1
  · exact exists_1484 h1
  · exact exists_1485 h1
  · exact exists_1486 h1
  · exact exists_1487 h1
  · exact exists_1488 h1
  · exact exists_1489 h1
  · exact exists_1490 h1
  · exact exists_1491 h1
  · exact exists_1492 h1
  · exact exists_1493 h1
  · exact exists_1494 h1
  · exact exists_1495 h1
  · exact exists_1496 h1
  · exact exists_1497 h1
  · exact exists_1498 h1
  · exact exists_1499 h1
  · exact exists_1500 h1
private theorem block_1501_1525 (n : ℕ) (hlo : 1501 ≤ n) (hhi : n ≤ 1525) (h0 : 150 < n) (h1 : Odd n) :
    ∃ p : ℕ, p ≤ n ∧ Nat.Prime p ∧ Nat.Prime (2 * n - p) ∧ Nat.Prime (2 * n + p - 2) := by
  interval_cases n
  · exact exists_1501 h1
  · exact exists_1502 h1
  · exact exists_1503 h1
  · exact exists_1504 h1
  · exact exists_1505 h1
  · exact exists_1506 h1
  · exact exists_1507 h1
  · exact exists_1508 h1
  · exact exists_1509 h1
  · exact exists_1510 h1
  · exact exists_1511 h1
  · exact exists_1512 h1
  · exact exists_1513 h1
  · exact exists_1514 h1
  · exact exists_1515 h1
  · exact exists_1516 h1
  · exact exists_1517 h1
  · exact exists_1518 h1
  · exact exists_1519 h1
  · exact exists_1520 h1
  · exact exists_1521 h1
  · exact exists_1522 h1
  · exact exists_1523 h1
  · exact exists_1524 h1
  · exact exists_1525 h1
private theorem block_1526_1550 (n : ℕ) (hlo : 1526 ≤ n) (hhi : n ≤ 1550) (h0 : 150 < n) (h1 : Odd n) :
    ∃ p : ℕ, p ≤ n ∧ Nat.Prime p ∧ Nat.Prime (2 * n - p) ∧ Nat.Prime (2 * n + p - 2) := by
  interval_cases n
  · exact exists_1526 h1
  · exact exists_1527 h1
  · exact exists_1528 h1
  · exact exists_1529 h1
  · exact exists_1530 h1
  · exact exists_1531 h1
  · exact exists_1532 h1
  · exact exists_1533 h1
  · exact exists_1534 h1
  · exact exists_1535 h1
  · exact exists_1536 h1
  · exact exists_1537 h1
  · exact exists_1538 h1
  · exact exists_1539 h1
  · exact exists_1540 h1
  · exact exists_1541 h1
  · exact exists_1542 h1
  · exact exists_1543 h1
  · exact exists_1544 h1
  · exact exists_1545 h1
  · exact exists_1546 h1
  · exact exists_1547 h1
  · exact exists_1548 h1
  · exact exists_1549 h1
  · exact exists_1550 h1
private theorem block_1551_1575 (n : ℕ) (hlo : 1551 ≤ n) (hhi : n ≤ 1575) (h0 : 150 < n) (h1 : Odd n) :
    ∃ p : ℕ, p ≤ n ∧ Nat.Prime p ∧ Nat.Prime (2 * n - p) ∧ Nat.Prime (2 * n + p - 2) := by
  interval_cases n
  · exact exists_1551 h1
  · exact exists_1552 h1
  · exact exists_1553 h1
  · exact exists_1554 h1
  · exact exists_1555 h1
  · exact exists_1556 h1
  · exact exists_1557 h1
  · exact exists_1558 h1
  · exact exists_1559 h1
  · exact exists_1560 h1
  · exact exists_1561 h1
  · exact exists_1562 h1
  · exact exists_1563 h1
  · exact exists_1564 h1
  · exact exists_1565 h1
  · exact exists_1566 h1
  · exact exists_1567 h1
  · exact exists_1568 h1
  · exact exists_1569 h1
  · exact exists_1570 h1
  · exact exists_1571 h1
  · exact exists_1572 h1
  · exact exists_1573 h1
  · exact exists_1574 h1
  · exact exists_1575 h1
private theorem block_1576_1600 (n : ℕ) (hlo : 1576 ≤ n) (hhi : n ≤ 1600) (h0 : 150 < n) (h1 : Odd n) :
    ∃ p : ℕ, p ≤ n ∧ Nat.Prime p ∧ Nat.Prime (2 * n - p) ∧ Nat.Prime (2 * n + p - 2) := by
  interval_cases n
  · exact exists_1576 h1
  · exact exists_1577 h1
  · exact exists_1578 h1
  · exact exists_1579 h1
  · exact exists_1580 h1
  · exact exists_1581 h1
  · exact exists_1582 h1
  · exact exists_1583 h1
  · exact exists_1584 h1
  · exact exists_1585 h1
  · exact exists_1586 h1
  · exact exists_1587 h1
  · exact exists_1588 h1
  · exact exists_1589 h1
  · exact exists_1590 h1
  · exact exists_1591 h1
  · exact exists_1592 h1
  · exact exists_1593 h1
  · exact exists_1594 h1
  · exact exists_1595 h1
  · exact exists_1596 h1
  · exact exists_1597 h1
  · exact exists_1598 h1
  · exact exists_1599 h1
  · exact exists_1600 h1

private theorem of_range (n : ℕ) (hlo : 1451 ≤ n) (hN : n ≤ 1600) (h0 : 150 < n) (h1 : Odd n) :
    ∃ p : ℕ, p ≤ n ∧ Nat.Prime p ∧ Nat.Prime (2 * n - p) ∧ Nat.Prime (2 * n + p - 2) := by
  rcases Nat.lt_or_ge n 1476 with h1476 | h1476
  · exact block_1451_1475 n hlo (Nat.lt_succ_iff.mp h1476) h0 h1
  rcases Nat.lt_or_ge n 1501 with h1501 | h1501
  · exact block_1476_1500 n h1476 (Nat.lt_succ_iff.mp h1501) h0 h1
  rcases Nat.lt_or_ge n 1526 with h1526 | h1526
  · exact block_1501_1525 n h1501 (Nat.lt_succ_iff.mp h1526) h0 h1
  rcases Nat.lt_or_ge n 1551 with h1551 | h1551
  · exact block_1526_1550 n h1526 (Nat.lt_succ_iff.mp h1551) h0 h1
  rcases Nat.lt_or_ge n 1576 with h1576 | h1576
  · exact block_1551_1575 n h1551 (Nat.lt_succ_iff.mp h1576) h0 h1
  exact block_1576_1600 n h1576 hN h0 h1

def H1 : Prop := ∀ n : ℕ, 1450 < n → n ≤ 1600 → 150 < n → Odd n → ∃ p : ℕ, p ≤ n ∧ Nat.Prime p ∧ Nat.Prime (2 * n - p) ∧ Nat.Prime (2 * n + p - 2)

def H2 : Prop := ∀ n : ℕ, 1600 < n → 150 < n → Odd n → ∃ p : ℕ, p ≤ n ∧ Nat.Prime p ∧ Nat.Prime (2 * n - p) ∧ Nat.Prime (2 * n + p - 2)

theorem H1_holds : H1 := by
  intro n hlo hhi h0 h1
  have hl : 1451 ≤ n := by omega
  exact of_range n hl hhi h0 h1

theorem main : H1 → H2 → OMA.R_oeis_a219026_R1_H1_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 n hlo a0 a1
  by_cases hle : n ≤ 1600
  · exact h1 n hlo hle a0 a1
  · exact h2 n (by omega) a0 a1

end OMA.R_oeis_a219026_R1_H1_R1_H2_R1_H2_R1_H2_R1

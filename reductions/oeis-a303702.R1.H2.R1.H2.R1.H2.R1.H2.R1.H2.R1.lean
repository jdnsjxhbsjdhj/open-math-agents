import OMAReductions.R_oeis_a303702_R1_H2_R1_H2_R1_H2_R1_H2_R1
import Mathlib

/-! Threshold split for H2 of oeis-a303702.R1.H2.R1.H2.R1.H2.R1.H2.R1 at n = 1621 (cases in [1472, 1621]). -/

namespace OMA.R_oeis_a303702_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

private theorem exists_1472 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 1472 :=
  ⟨2939, 1, 1, by norm_num, by norm_num⟩
private theorem exists_1473 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 1473 :=
  ⟨2917, 1, 3, by norm_num, by norm_num⟩
private theorem exists_1474 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 1474 :=
  ⟨2917, 2, 3, by norm_num, by norm_num⟩
private theorem exists_1475 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 1475 :=
  ⟨2939, 1, 2, by norm_num, by norm_num⟩
private theorem exists_1476 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 1476 :=
  ⟨2707, 1, 5, by norm_num, by norm_num⟩
private theorem exists_1477 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 1477 :=
  ⟨2707, 2, 5, by norm_num, by norm_num⟩
private theorem exists_1478 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 1478 :=
  ⟨2953, 1, 0, by norm_num, by norm_num⟩
private theorem exists_1479 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 1479 :=
  ⟨2953, 1, 1, by norm_num, by norm_num⟩
private theorem exists_1480 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 1480 :=
  ⟨2957, 1, 0, by norm_num, by norm_num⟩
private theorem exists_1481 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 1481 :=
  ⟨2957, 1, 1, by norm_num, by norm_num⟩
private theorem exists_1482 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 1482 :=
  ⟨2953, 1, 2, by norm_num, by norm_num⟩
private theorem exists_1483 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 1483 :=
  ⟨2963, 1, 0, by norm_num, by norm_num⟩
private theorem exists_1484 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 1484 :=
  ⟨2963, 1, 1, by norm_num, by norm_num⟩
private theorem exists_1485 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 1485 :=
  ⟨2887, 1, 4, by norm_num, by norm_num⟩
private theorem exists_1486 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 1486 :=
  ⟨2969, 1, 0, by norm_num, by norm_num⟩
private theorem exists_1487 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 1487 :=
  ⟨2971, 1, 0, by norm_num, by norm_num⟩
private theorem exists_1488 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 1488 :=
  ⟨2971, 1, 1, by norm_num, by norm_num⟩
private theorem exists_1489 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 1489 :=
  ⟨2971, 2, 1, by norm_num, by norm_num⟩
private theorem exists_1490 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 1490 :=
  ⟨2969, 1, 2, by norm_num, by norm_num⟩
private theorem exists_1491 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 1491 :=
  ⟨2971, 1, 2, by norm_num, by norm_num⟩
private theorem exists_1492 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 1492 :=
  ⟨2971, 2, 2, by norm_num, by norm_num⟩
private theorem exists_1493 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 1493 :=
  ⟨2957, 1, 3, by norm_num, by norm_num⟩
private theorem exists_1494 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 1494 :=
  ⟨2957, 2, 3, by norm_num, by norm_num⟩
private theorem exists_1495 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 1495 :=
  ⟨2971, 4, 1, by norm_num, by norm_num⟩
private theorem exists_1496 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 1496 :=
  ⟨2963, 1, 3, by norm_num, by norm_num⟩
private theorem exists_1497 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 1497 :=
  ⟨2749, 1, 5, by norm_num, by norm_num⟩
private theorem exists_1498 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 1498 :=
  ⟨2749, 2, 5, by norm_num, by norm_num⟩
private theorem exists_1499 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 1499 :=
  ⟨2969, 1, 3, by norm_num, by norm_num⟩
private theorem exists_1500 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 1500 :=
  ⟨2971, 1, 3, by norm_num, by norm_num⟩
private theorem exists_1501 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 1501 :=
  ⟨2999, 1, 0, by norm_num, by norm_num⟩
private theorem exists_1502 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 1502 :=
  ⟨3001, 1, 0, by norm_num, by norm_num⟩
private theorem exists_1503 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 1503 :=
  ⟨3001, 1, 1, by norm_num, by norm_num⟩
private theorem exists_1504 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 1504 :=
  ⟨3001, 2, 1, by norm_num, by norm_num⟩
private theorem exists_1505 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 1505 :=
  ⟨2999, 1, 2, by norm_num, by norm_num⟩
private theorem exists_1506 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 1506 :=
  ⟨3001, 1, 2, by norm_num, by norm_num⟩
private theorem exists_1507 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 1507 :=
  ⟨3011, 1, 0, by norm_num, by norm_num⟩
private theorem exists_1508 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 1508 :=
  ⟨3011, 1, 1, by norm_num, by norm_num⟩
private theorem exists_1509 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 1509 :=
  ⟨2287, 1, 6, by norm_num, by norm_num⟩
private theorem exists_1510 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 1510 :=
  ⟨2287, 2, 6, by norm_num, by norm_num⟩
private theorem exists_1511 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 1511 :=
  ⟨3019, 1, 0, by norm_num, by norm_num⟩
private theorem exists_1512 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 1512 :=
  ⟨3019, 1, 1, by norm_num, by norm_num⟩
private theorem exists_1513 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 1513 :=
  ⟨3023, 1, 0, by norm_num, by norm_num⟩
private theorem exists_1514 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 1514 :=
  ⟨3023, 1, 1, by norm_num, by norm_num⟩
private theorem exists_1515 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 1515 :=
  ⟨3019, 1, 2, by norm_num, by norm_num⟩
private theorem exists_1516 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 1516 :=
  ⟨3019, 2, 2, by norm_num, by norm_num⟩
private theorem exists_1517 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 1517 :=
  ⟨3023, 1, 2, by norm_num, by norm_num⟩
private theorem exists_1518 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 1518 :=
  ⟨2953, 1, 4, by norm_num, by norm_num⟩
private theorem exists_1519 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 1519 :=
  ⟨2953, 2, 4, by norm_num, by norm_num⟩
private theorem exists_1520 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 1520 :=
  ⟨3037, 1, 0, by norm_num, by norm_num⟩
private theorem exists_1521 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 1521 :=
  ⟨3037, 1, 1, by norm_num, by norm_num⟩
private theorem exists_1522 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 1522 :=
  ⟨3041, 1, 0, by norm_num, by norm_num⟩
private theorem exists_1523 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 1523 :=
  ⟨3041, 1, 1, by norm_num, by norm_num⟩
private theorem exists_1524 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 1524 :=
  ⟨3037, 1, 2, by norm_num, by norm_num⟩
private theorem exists_1525 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 1525 :=
  ⟨3037, 2, 2, by norm_num, by norm_num⟩
private theorem exists_1526 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 1526 :=
  ⟨3049, 1, 0, by norm_num, by norm_num⟩
private theorem exists_1527 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 1527 :=
  ⟨3049, 1, 1, by norm_num, by norm_num⟩
private theorem exists_1528 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 1528 :=
  ⟨3049, 2, 1, by norm_num, by norm_num⟩
private theorem exists_1529 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 1529 :=
  ⟨3049, 3, 0, by norm_num, by norm_num⟩
private theorem exists_1530 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 1530 :=
  ⟨3049, 1, 2, by norm_num, by norm_num⟩
private theorem exists_1531 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 1531 :=
  ⟨3049, 2, 2, by norm_num, by norm_num⟩
private theorem exists_1532 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 1532 :=
  ⟨3061, 1, 0, by norm_num, by norm_num⟩
private theorem exists_1533 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 1533 :=
  ⟨3061, 1, 1, by norm_num, by norm_num⟩
private theorem exists_1534 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 1534 :=
  ⟨3061, 2, 1, by norm_num, by norm_num⟩
private theorem exists_1535 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 1535 :=
  ⟨3067, 1, 0, by norm_num, by norm_num⟩
private theorem exists_1536 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 1536 :=
  ⟨3067, 1, 1, by norm_num, by norm_num⟩
private theorem exists_1537 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 1537 :=
  ⟨3067, 2, 1, by norm_num, by norm_num⟩
private theorem exists_1538 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 1538 :=
  ⟨887, 1, 7, by norm_num, by norm_num⟩
private theorem exists_1539 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 1539 :=
  ⟨3067, 1, 2, by norm_num, by norm_num⟩
private theorem exists_1540 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 1540 :=
  ⟨3067, 2, 2, by norm_num, by norm_num⟩
private theorem exists_1541 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 1541 :=
  ⟨3079, 1, 0, by norm_num, by norm_num⟩
private theorem exists_1542 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 1542 :=
  ⟨3079, 1, 1, by norm_num, by norm_num⟩
private theorem exists_1543 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 1543 :=
  ⟨3083, 1, 0, by norm_num, by norm_num⟩
private theorem exists_1544 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 1544 :=
  ⟨3083, 1, 1, by norm_num, by norm_num⟩
private theorem exists_1545 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 1545 :=
  ⟨3079, 1, 2, by norm_num, by norm_num⟩
private theorem exists_1546 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 1546 :=
  ⟨3089, 1, 0, by norm_num, by norm_num⟩
private theorem exists_1547 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 1547 :=
  ⟨3089, 1, 1, by norm_num, by norm_num⟩
private theorem exists_1548 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 1548 :=
  ⟨3067, 1, 3, by norm_num, by norm_num⟩
private theorem exists_1549 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 1549 :=
  ⟨3067, 2, 3, by norm_num, by norm_num⟩
private theorem exists_1550 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 1550 :=
  ⟨3089, 1, 2, by norm_num, by norm_num⟩
private theorem exists_1551 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 1551 :=
  ⟨3019, 1, 4, by norm_num, by norm_num⟩
private theorem exists_1552 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 1552 :=
  ⟨3019, 2, 4, by norm_num, by norm_num⟩
private theorem exists_1553 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 1553 :=
  ⟨3023, 1, 4, by norm_num, by norm_num⟩
private theorem exists_1554 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 1554 :=
  ⟨3079, 1, 3, by norm_num, by norm_num⟩
private theorem exists_1555 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 1555 :=
  ⟨3079, 2, 3, by norm_num, by norm_num⟩
private theorem exists_1556 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 1556 :=
  ⟨3109, 1, 0, by norm_num, by norm_num⟩
private theorem exists_1557 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 1557 :=
  ⟨3109, 1, 1, by norm_num, by norm_num⟩
private theorem exists_1558 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 1558 :=
  ⟨3109, 2, 1, by norm_num, by norm_num⟩
private theorem exists_1559 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 1559 :=
  ⟨3089, 1, 3, by norm_num, by norm_num⟩
private theorem exists_1560 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 1560 :=
  ⟨3109, 1, 2, by norm_num, by norm_num⟩
private theorem exists_1561 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 1561 :=
  ⟨3119, 1, 0, by norm_num, by norm_num⟩
private theorem exists_1562 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 1562 :=
  ⟨3121, 1, 0, by norm_num, by norm_num⟩
private theorem exists_1563 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 1563 :=
  ⟨3121, 1, 1, by norm_num, by norm_num⟩
private theorem exists_1564 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 1564 :=
  ⟨3121, 2, 1, by norm_num, by norm_num⟩
private theorem exists_1565 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 1565 :=
  ⟨3119, 1, 2, by norm_num, by norm_num⟩
private theorem exists_1566 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 1566 :=
  ⟨3121, 1, 2, by norm_num, by norm_num⟩
private theorem exists_1567 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 1567 :=
  ⟨3121, 2, 2, by norm_num, by norm_num⟩
private theorem exists_1568 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 1568 :=
  ⟨947, 1, 7, by norm_num, by norm_num⟩
private theorem exists_1569 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 1569 :=
  ⟨3109, 1, 3, by norm_num, by norm_num⟩
private theorem exists_1570 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 1570 :=
  ⟨3137, 1, 0, by norm_num, by norm_num⟩
private theorem exists_1571 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 1571 :=
  ⟨3137, 1, 1, by norm_num, by norm_num⟩
private theorem exists_1572 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 1572 :=
  ⟨3061, 1, 4, by norm_num, by norm_num⟩
private theorem exists_1573 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 1573 :=
  ⟨3061, 2, 4, by norm_num, by norm_num⟩
private theorem exists_1574 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 1574 :=
  ⟨3137, 1, 2, by norm_num, by norm_num⟩
private theorem exists_1575 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 1575 :=
  ⟨3121, 1, 3, by norm_num, by norm_num⟩
private theorem exists_1576 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 1576 :=
  ⟨3121, 2, 3, by norm_num, by norm_num⟩
private theorem exists_1577 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 1577 :=
  ⟨2909, 1, 5, by norm_num, by norm_num⟩
private theorem exists_1578 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 1578 :=
  ⟨967, 1, 7, by norm_num, by norm_num⟩
private theorem exists_1579 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 1579 :=
  ⟨967, 2, 7, by norm_num, by norm_num⟩
private theorem exists_1580 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 1580 :=
  ⟨971, 1, 7, by norm_num, by norm_num⟩
private theorem exists_1581 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 1581 :=
  ⟨3079, 1, 4, by norm_num, by norm_num⟩
private theorem exists_1582 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 1582 :=
  ⟨3079, 2, 4, by norm_num, by norm_num⟩
private theorem exists_1583 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 1583 :=
  ⟨3163, 1, 0, by norm_num, by norm_num⟩
private theorem exists_1584 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 1584 :=
  ⟨3163, 1, 1, by norm_num, by norm_num⟩
private theorem exists_1585 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 1585 :=
  ⟨3167, 1, 0, by norm_num, by norm_num⟩
private theorem exists_1586 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 1586 :=
  ⟨3169, 1, 0, by norm_num, by norm_num⟩
private theorem exists_1587 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 1587 :=
  ⟨3169, 1, 1, by norm_num, by norm_num⟩
private theorem exists_1588 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 1588 :=
  ⟨3169, 2, 1, by norm_num, by norm_num⟩
private theorem exists_1589 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 1589 :=
  ⟨3167, 1, 2, by norm_num, by norm_num⟩
private theorem exists_1590 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 1590 :=
  ⟨3169, 1, 2, by norm_num, by norm_num⟩
private theorem exists_1591 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 1591 :=
  ⟨3169, 2, 2, by norm_num, by norm_num⟩
private theorem exists_1592 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 1592 :=
  ⟨3181, 1, 0, by norm_num, by norm_num⟩
private theorem exists_1593 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 1593 :=
  ⟨3181, 1, 1, by norm_num, by norm_num⟩
private theorem exists_1594 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 1594 :=
  ⟨3181, 2, 1, by norm_num, by norm_num⟩
private theorem exists_1595 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 1595 :=
  ⟨3187, 1, 0, by norm_num, by norm_num⟩
private theorem exists_1596 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 1596 :=
  ⟨3187, 1, 1, by norm_num, by norm_num⟩
private theorem exists_1597 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 1597 :=
  ⟨3191, 1, 0, by norm_num, by norm_num⟩
private theorem exists_1598 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 1598 :=
  ⟨3191, 1, 1, by norm_num, by norm_num⟩
private theorem exists_1599 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 1599 :=
  ⟨3187, 1, 2, by norm_num, by norm_num⟩
private theorem exists_1600 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 1600 :=
  ⟨3187, 2, 2, by norm_num, by norm_num⟩
private theorem exists_1601 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 1601 :=
  ⟨3191, 1, 2, by norm_num, by norm_num⟩
private theorem exists_1602 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 1602 :=
  ⟨3121, 1, 4, by norm_num, by norm_num⟩
private theorem exists_1603 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 1603 :=
  ⟨3203, 1, 0, by norm_num, by norm_num⟩
private theorem exists_1604 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 1604 :=
  ⟨3203, 1, 1, by norm_num, by norm_num⟩
private theorem exists_1605 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 1605 :=
  ⟨3181, 1, 3, by norm_num, by norm_num⟩
private theorem exists_1606 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 1606 :=
  ⟨3209, 1, 0, by norm_num, by norm_num⟩
private theorem exists_1607 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 1607 :=
  ⟨3209, 1, 1, by norm_num, by norm_num⟩
private theorem exists_1608 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 1608 :=
  ⟨3187, 1, 3, by norm_num, by norm_num⟩
private theorem exists_1609 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 1609 :=
  ⟨3187, 2, 3, by norm_num, by norm_num⟩
private theorem exists_1610 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 1610 :=
  ⟨3217, 1, 0, by norm_num, by norm_num⟩
private theorem exists_1611 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 1611 :=
  ⟨3217, 1, 1, by norm_num, by norm_num⟩
private theorem exists_1612 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 1612 :=
  ⟨3221, 1, 0, by norm_num, by norm_num⟩
private theorem exists_1613 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 1613 :=
  ⟨3221, 1, 1, by norm_num, by norm_num⟩
private theorem exists_1614 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 1614 :=
  ⟨3217, 1, 2, by norm_num, by norm_num⟩
private theorem exists_1615 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 1615 :=
  ⟨3217, 2, 2, by norm_num, by norm_num⟩
private theorem exists_1616 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 1616 :=
  ⟨3229, 1, 0, by norm_num, by norm_num⟩
private theorem exists_1617 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 1617 :=
  ⟨3229, 1, 1, by norm_num, by norm_num⟩
private theorem exists_1618 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 1618 :=
  ⟨3229, 2, 1, by norm_num, by norm_num⟩
private theorem exists_1619 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 1619 :=
  ⟨3209, 1, 3, by norm_num, by norm_num⟩
private theorem exists_1620 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 1620 :=
  ⟨3229, 1, 2, by norm_num, by norm_num⟩
private theorem exists_1621 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 1621 :=
  ⟨3229, 2, 2, by norm_num, by norm_num⟩

private theorem block_1472_1496 (n : ℕ) (hlo : 1472 ≤ n) (hhi : n ≤ 1496) (h0 : 1 < n) :
    ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * n := by
  interval_cases n
  · exact exists_1472
  · exact exists_1473
  · exact exists_1474
  · exact exists_1475
  · exact exists_1476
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
private theorem block_1497_1521 (n : ℕ) (hlo : 1497 ≤ n) (hhi : n ≤ 1521) (h0 : 1 < n) :
    ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * n := by
  interval_cases n
  · exact exists_1497
  · exact exists_1498
  · exact exists_1499
  · exact exists_1500
  · exact exists_1501
  · exact exists_1502
  · exact exists_1503
  · exact exists_1504
  · exact exists_1505
  · exact exists_1506
  · exact exists_1507
  · exact exists_1508
  · exact exists_1509
  · exact exists_1510
  · exact exists_1511
  · exact exists_1512
  · exact exists_1513
  · exact exists_1514
  · exact exists_1515
  · exact exists_1516
  · exact exists_1517
  · exact exists_1518
  · exact exists_1519
  · exact exists_1520
  · exact exists_1521
private theorem block_1522_1546 (n : ℕ) (hlo : 1522 ≤ n) (hhi : n ≤ 1546) (h0 : 1 < n) :
    ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * n := by
  interval_cases n
  · exact exists_1522
  · exact exists_1523
  · exact exists_1524
  · exact exists_1525
  · exact exists_1526
  · exact exists_1527
  · exact exists_1528
  · exact exists_1529
  · exact exists_1530
  · exact exists_1531
  · exact exists_1532
  · exact exists_1533
  · exact exists_1534
  · exact exists_1535
  · exact exists_1536
  · exact exists_1537
  · exact exists_1538
  · exact exists_1539
  · exact exists_1540
  · exact exists_1541
  · exact exists_1542
  · exact exists_1543
  · exact exists_1544
  · exact exists_1545
  · exact exists_1546
private theorem block_1547_1571 (n : ℕ) (hlo : 1547 ≤ n) (hhi : n ≤ 1571) (h0 : 1 < n) :
    ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * n := by
  interval_cases n
  · exact exists_1547
  · exact exists_1548
  · exact exists_1549
  · exact exists_1550
  · exact exists_1551
  · exact exists_1552
  · exact exists_1553
  · exact exists_1554
  · exact exists_1555
  · exact exists_1556
  · exact exists_1557
  · exact exists_1558
  · exact exists_1559
  · exact exists_1560
  · exact exists_1561
  · exact exists_1562
  · exact exists_1563
  · exact exists_1564
  · exact exists_1565
  · exact exists_1566
  · exact exists_1567
  · exact exists_1568
  · exact exists_1569
  · exact exists_1570
  · exact exists_1571
private theorem block_1572_1596 (n : ℕ) (hlo : 1572 ≤ n) (hhi : n ≤ 1596) (h0 : 1 < n) :
    ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * n := by
  interval_cases n
  · exact exists_1572
  · exact exists_1573
  · exact exists_1574
  · exact exists_1575
  · exact exists_1576
  · exact exists_1577
  · exact exists_1578
  · exact exists_1579
  · exact exists_1580
  · exact exists_1581
  · exact exists_1582
  · exact exists_1583
  · exact exists_1584
  · exact exists_1585
  · exact exists_1586
  · exact exists_1587
  · exact exists_1588
  · exact exists_1589
  · exact exists_1590
  · exact exists_1591
  · exact exists_1592
  · exact exists_1593
  · exact exists_1594
  · exact exists_1595
  · exact exists_1596
private theorem block_1597_1621 (n : ℕ) (hlo : 1597 ≤ n) (hhi : n ≤ 1621) (h0 : 1 < n) :
    ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * n := by
  interval_cases n
  · exact exists_1597
  · exact exists_1598
  · exact exists_1599
  · exact exists_1600
  · exact exists_1601
  · exact exists_1602
  · exact exists_1603
  · exact exists_1604
  · exact exists_1605
  · exact exists_1606
  · exact exists_1607
  · exact exists_1608
  · exact exists_1609
  · exact exists_1610
  · exact exists_1611
  · exact exists_1612
  · exact exists_1613
  · exact exists_1614
  · exact exists_1615
  · exact exists_1616
  · exact exists_1617
  · exact exists_1618
  · exact exists_1619
  · exact exists_1620
  · exact exists_1621

private theorem of_range (n : ℕ) (hlo : 1472 ≤ n) (hN : n ≤ 1621) (h0 : 1 < n) :
    ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * n := by
  rcases Nat.lt_or_ge n 1497 with h1497 | h1497
  · exact block_1472_1496 n hlo (Nat.lt_succ_iff.mp h1497) h0
  rcases Nat.lt_or_ge n 1522 with h1522 | h1522
  · exact block_1497_1521 n h1497 (Nat.lt_succ_iff.mp h1522) h0
  rcases Nat.lt_or_ge n 1547 with h1547 | h1547
  · exact block_1522_1546 n h1522 (Nat.lt_succ_iff.mp h1547) h0
  rcases Nat.lt_or_ge n 1572 with h1572 | h1572
  · exact block_1547_1571 n h1547 (Nat.lt_succ_iff.mp h1572) h0
  rcases Nat.lt_or_ge n 1597 with h1597 | h1597
  · exact block_1572_1596 n h1572 (Nat.lt_succ_iff.mp h1597) h0
  exact block_1597_1621 n h1597 hN h0

def H1 : Prop := ∀ n : ℕ, 1471 < n → n ≤ 1621 → 1 < n → ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * n

def H2 : Prop := ∀ n : ℕ, 1621 < n → 1 < n → ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * n

theorem H1_holds : H1 := by
  intro n hlo hhi h0
  have hl : 1472 ≤ n := by omega
  exact of_range n hl hhi h0

theorem main : H1 → H2 → OMA.R_oeis_a303702_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 n hlo a0
  by_cases hle : n ≤ 1621
  · exact h1 n hlo hle a0
  · exact h2 n (by omega) a0

end OMA.R_oeis_a303702_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

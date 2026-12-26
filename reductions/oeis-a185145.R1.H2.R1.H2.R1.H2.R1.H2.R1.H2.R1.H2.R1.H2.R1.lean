import OMAReductions.R_oeis_a185145_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
import Mathlib

/-! Threshold split for H2 of oeis-a185145.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1 at n = 1636 (cases in [1487, 1636]). -/

namespace OMA.R_oeis_a185145_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

private theorem exists_1487 (h1n : 1 ≤ 1487) : ∃ s : ℕ, (s - 1).Prime ∧ (s + 1).Prime ∧ (1487 * s - 1).Prime ∧ (1487 * s + 1).Prime := by
  exact ⟨150, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1488 (h1n : 1 ≤ 1488) : ∃ s : ℕ, (s - 1).Prime ∧ (s + 1).Prime ∧ (1488 * s - 1).Prime ∧ (1488 * s + 1).Prime := by
  exact ⟨6300, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1489 (h1n : 1 ≤ 1489) : ∃ s : ℕ, (s - 1).Prime ∧ (s + 1).Prime ∧ (1489 * s - 1).Prime ∧ (1489 * s + 1).Prime := by
  exact ⟨618, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1490 (h1n : 1 ≤ 1490) : ∃ s : ℕ, (s - 1).Prime ∧ (s + 1).Prime ∧ (1490 * s - 1).Prime ∧ (1490 * s + 1).Prime := by
  exact ⟨30, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1491 (h1n : 1 ≤ 1491) : ∃ s : ℕ, (s - 1).Prime ∧ (s + 1).Prime ∧ (1491 * s - 1).Prime ∧ (1491 * s + 1).Prime := by
  exact ⟨102, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1492 (h1n : 1 ≤ 1492) : ∃ s : ℕ, (s - 1).Prime ∧ (s + 1).Prime ∧ (1492 * s - 1).Prime ∧ (1492 * s + 1).Prime := by
  exact ⟨60, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1493 (h1n : 1 ≤ 1493) : ∃ s : ℕ, (s - 1).Prime ∧ (s + 1).Prime ∧ (1493 * s - 1).Prime ∧ (1493 * s + 1).Prime := by
  exact ⟨600, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1494 (h1n : 1 ≤ 1494) : ∃ s : ℕ, (s - 1).Prime ∧ (s + 1).Prime ∧ (1494 * s - 1).Prime ∧ (1494 * s + 1).Prime := by
  exact ⟨18, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1495 (h1n : 1 ≤ 1495) : ∃ s : ℕ, (s - 1).Prime ∧ (s + 1).Prime ∧ (1495 * s - 1).Prime ∧ (1495 * s + 1).Prime := by
  exact ⟨6, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1496 (h1n : 1 ≤ 1496) : ∃ s : ℕ, (s - 1).Prime ∧ (s + 1).Prime ∧ (1496 * s - 1).Prime ∧ (1496 * s + 1).Prime := by
  exact ⟨348, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1497 (h1n : 1 ≤ 1497) : ∃ s : ℕ, (s - 1).Prime ∧ (s + 1).Prime ∧ (1497 * s - 1).Prime ∧ (1497 * s + 1).Prime := by
  exact ⟨60, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1498 (h1n : 1 ≤ 1498) : ∃ s : ℕ, (s - 1).Prime ∧ (s + 1).Prime ∧ (1498 * s - 1).Prime ∧ (1498 * s + 1).Prime := by
  exact ⟨1320, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1499 (h1n : 1 ≤ 1499) : ∃ s : ℕ, (s - 1).Prime ∧ (s + 1).Prime ∧ (1499 * s - 1).Prime ∧ (1499 * s + 1).Prime := by
  exact ⟨12, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1500 (h1n : 1 ≤ 1500) : ∃ s : ℕ, (s - 1).Prime ∧ (s + 1).Prime ∧ (1500 * s - 1).Prime ∧ (1500 * s + 1).Prime := by
  exact ⟨6, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1501 (h1n : 1 ≤ 1501) : ∃ s : ℕ, (s - 1).Prime ∧ (s + 1).Prime ∧ (1501 * s - 1).Prime ∧ (1501 * s + 1).Prime := by
  exact ⟨1788, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1502 (h1n : 1 ≤ 1502) : ∃ s : ℕ, (s - 1).Prime ∧ (s + 1).Prime ∧ (1502 * s - 1).Prime ∧ (1502 * s + 1).Prime := by
  exact ⟨6, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1503 (h1n : 1 ≤ 1503) : ∃ s : ℕ, (s - 1).Prime ∧ (s + 1).Prime ∧ (1503 * s - 1).Prime ∧ (1503 * s + 1).Prime := by
  exact ⟨660, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1504 (h1n : 1 ≤ 1504) : ∃ s : ℕ, (s - 1).Prime ∧ (s + 1).Prime ∧ (1504 * s - 1).Prime ∧ (1504 * s + 1).Prime := by
  exact ⟨12, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1505 (h1n : 1 ≤ 1505) : ∃ s : ℕ, (s - 1).Prime ∧ (s + 1).Prime ∧ (1505 * s - 1).Prime ∧ (1505 * s + 1).Prime := by
  exact ⟨12, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1506 (h1n : 1 ≤ 1506) : ∃ s : ℕ, (s - 1).Prime ∧ (s + 1).Prime ∧ (1506 * s - 1).Prime ∧ (1506 * s + 1).Prime := by
  exact ⟨18, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1507 (h1n : 1 ≤ 1507) : ∃ s : ℕ, (s - 1).Prime ∧ (s + 1).Prime ∧ (1507 * s - 1).Prime ∧ (1507 * s + 1).Prime := by
  exact ⟨6, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1508 (h1n : 1 ≤ 1508) : ∃ s : ℕ, (s - 1).Prime ∧ (s + 1).Prime ∧ (1508 * s - 1).Prime ∧ (1508 * s + 1).Prime := by
  exact ⟨150, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1509 (h1n : 1 ≤ 1509) : ∃ s : ℕ, (s - 1).Prime ∧ (s + 1).Prime ∧ (1509 * s - 1).Prime ∧ (1509 * s + 1).Prime := by
  exact ⟨108, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1510 (h1n : 1 ≤ 1510) : ∃ s : ℕ, (s - 1).Prime ∧ (s + 1).Prime ∧ (1510 * s - 1).Prime ∧ (1510 * s + 1).Prime := by
  exact ⟨12, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1511 (h1n : 1 ≤ 1511) : ∃ s : ℕ, (s - 1).Prime ∧ (s + 1).Prime ∧ (1511 * s - 1).Prime ∧ (1511 * s + 1).Prime := by
  exact ⟨12, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1512 (h1n : 1 ≤ 1512) : ∃ s : ℕ, (s - 1).Prime ∧ (s + 1).Prime ∧ (1512 * s - 1).Prime ∧ (1512 * s + 1).Prime := by
  exact ⟨1620, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1513 (h1n : 1 ≤ 1513) : ∃ s : ℕ, (s - 1).Prime ∧ (s + 1).Prime ∧ (1513 * s - 1).Prime ∧ (1513 * s + 1).Prime := by
  exact ⟨3120, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1514 (h1n : 1 ≤ 1514) : ∃ s : ℕ, (s - 1).Prime ∧ (s + 1).Prime ∧ (1514 * s - 1).Prime ∧ (1514 * s + 1).Prime := by
  exact ⟨42, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1515 (h1n : 1 ≤ 1515) : ∃ s : ℕ, (s - 1).Prime ∧ (s + 1).Prime ∧ (1515 * s - 1).Prime ∧ (1515 * s + 1).Prime := by
  exact ⟨1788, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1516 (h1n : 1 ≤ 1516) : ∃ s : ℕ, (s - 1).Prime ∧ (s + 1).Prime ∧ (1516 * s - 1).Prime ∧ (1516 * s + 1).Prime := by
  exact ⟨420, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1517 (h1n : 1 ≤ 1517) : ∃ s : ℕ, (s - 1).Prime ∧ (s + 1).Prime ∧ (1517 * s - 1).Prime ∧ (1517 * s + 1).Prime := by
  exact ⟨180, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1518 (h1n : 1 ≤ 1518) : ∃ s : ℕ, (s - 1).Prime ∧ (s + 1).Prime ∧ (1518 * s - 1).Prime ∧ (1518 * s + 1).Prime := by
  exact ⟨60, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1519 (h1n : 1 ≤ 1519) : ∃ s : ℕ, (s - 1).Prime ∧ (s + 1).Prime ∧ (1519 * s - 1).Prime ∧ (1519 * s + 1).Prime := by
  exact ⟨60, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1520 (h1n : 1 ≤ 1520) : ∃ s : ℕ, (s - 1).Prime ∧ (s + 1).Prime ∧ (1520 * s - 1).Prime ∧ (1520 * s + 1).Prime := by
  exact ⟨42, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1521 (h1n : 1 ≤ 1521) : ∃ s : ℕ, (s - 1).Prime ∧ (s + 1).Prime ∧ (1521 * s - 1).Prime ∧ (1521 * s + 1).Prime := by
  exact ⟨12, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1522 (h1n : 1 ≤ 1522) : ∃ s : ℕ, (s - 1).Prime ∧ (s + 1).Prime ∧ (1522 * s - 1).Prime ∧ (1522 * s + 1).Prime := by
  exact ⟨150, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1523 (h1n : 1 ≤ 1523) : ∃ s : ℕ, (s - 1).Prime ∧ (s + 1).Prime ∧ (1523 * s - 1).Prime ∧ (1523 * s + 1).Prime := by
  exact ⟨6570, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1524 (h1n : 1 ≤ 1524) : ∃ s : ℕ, (s - 1).Prime ∧ (s + 1).Prime ∧ (1524 * s - 1).Prime ∧ (1524 * s + 1).Prime := by
  exact ⟨12, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1525 (h1n : 1 ≤ 1525) : ∃ s : ℕ, (s - 1).Prime ∧ (s + 1).Prime ∧ (1525 * s - 1).Prime ∧ (1525 * s + 1).Prime := by
  exact ⟨462, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1526 (h1n : 1 ≤ 1526) : ∃ s : ℕ, (s - 1).Prime ∧ (s + 1).Prime ∧ (1526 * s - 1).Prime ∧ (1526 * s + 1).Prime := by
  exact ⟨12, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1527 (h1n : 1 ≤ 1527) : ∃ s : ℕ, (s - 1).Prime ∧ (s + 1).Prime ∧ (1527 * s - 1).Prime ∧ (1527 * s + 1).Prime := by
  exact ⟨1290, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1528 (h1n : 1 ≤ 1528) : ∃ s : ℕ, (s - 1).Prime ∧ (s + 1).Prime ∧ (1528 * s - 1).Prime ∧ (1528 * s + 1).Prime := by
  exact ⟨1020, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1529 (h1n : 1 ≤ 1529) : ∃ s : ℕ, (s - 1).Prime ∧ (s + 1).Prime ∧ (1529 * s - 1).Prime ∧ (1529 * s + 1).Prime := by
  exact ⟨2310, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1530 (h1n : 1 ≤ 1530) : ∃ s : ℕ, (s - 1).Prime ∧ (s + 1).Prime ∧ (1530 * s - 1).Prime ∧ (1530 * s + 1).Prime := by
  exact ⟨18, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1531 (h1n : 1 ≤ 1531) : ∃ s : ℕ, (s - 1).Prime ∧ (s + 1).Prime ∧ (1531 * s - 1).Prime ∧ (1531 * s + 1).Prime := by
  exact ⟨42, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1532 (h1n : 1 ≤ 1532) : ∃ s : ℕ, (s - 1).Prime ∧ (s + 1).Prime ∧ (1532 * s - 1).Prime ∧ (1532 * s + 1).Prime := by
  exact ⟨1620, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1533 (h1n : 1 ≤ 1533) : ∃ s : ℕ, (s - 1).Prime ∧ (s + 1).Prime ∧ (1533 * s - 1).Prime ∧ (1533 * s + 1).Prime := by
  exact ⟨4, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1534 (h1n : 1 ≤ 1534) : ∃ s : ℕ, (s - 1).Prime ∧ (s + 1).Prime ∧ (1534 * s - 1).Prime ∧ (1534 * s + 1).Prime := by
  exact ⟨138, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1535 (h1n : 1 ≤ 1535) : ∃ s : ℕ, (s - 1).Prime ∧ (s + 1).Prime ∧ (1535 * s - 1).Prime ∧ (1535 * s + 1).Prime := by
  exact ⟨30, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1536 (h1n : 1 ≤ 1536) : ∃ s : ℕ, (s - 1).Prime ∧ (s + 1).Prime ∧ (1536 * s - 1).Prime ∧ (1536 * s + 1).Prime := by
  exact ⟨570, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1537 (h1n : 1 ≤ 1537) : ∃ s : ℕ, (s - 1).Prime ∧ (s + 1).Prime ∧ (1537 * s - 1).Prime ∧ (1537 * s + 1).Prime := by
  exact ⟨60, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1538 (h1n : 1 ≤ 1538) : ∃ s : ℕ, (s - 1).Prime ∧ (s + 1).Prime ∧ (1538 * s - 1).Prime ∧ (1538 * s + 1).Prime := by
  exact ⟨810, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1539 (h1n : 1 ≤ 1539) : ∃ s : ℕ, (s - 1).Prime ∧ (s + 1).Prime ∧ (1539 * s - 1).Prime ∧ (1539 * s + 1).Prime := by
  exact ⟨312, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1540 (h1n : 1 ≤ 1540) : ∃ s : ℕ, (s - 1).Prime ∧ (s + 1).Prime ∧ (1540 * s - 1).Prime ∧ (1540 * s + 1).Prime := by
  exact ⟨6, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1541 (h1n : 1 ≤ 1541) : ∃ s : ℕ, (s - 1).Prime ∧ (s + 1).Prime ∧ (1541 * s - 1).Prime ∧ (1541 * s + 1).Prime := by
  exact ⟨18, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1542 (h1n : 1 ≤ 1542) : ∃ s : ℕ, (s - 1).Prime ∧ (s + 1).Prime ∧ (1542 * s - 1).Prime ∧ (1542 * s + 1).Prime := by
  exact ⟨660, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1543 (h1n : 1 ≤ 1543) : ∃ s : ℕ, (s - 1).Prime ∧ (s + 1).Prime ∧ (1543 * s - 1).Prime ∧ (1543 * s + 1).Prime := by
  exact ⟨420, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1544 (h1n : 1 ≤ 1544) : ∃ s : ℕ, (s - 1).Prime ∧ (s + 1).Prime ∧ (1544 * s - 1).Prime ∧ (1544 * s + 1).Prime := by
  exact ⟨18, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1545 (h1n : 1 ≤ 1545) : ∃ s : ℕ, (s - 1).Prime ∧ (s + 1).Prime ∧ (1545 * s - 1).Prime ∧ (1545 * s + 1).Prime := by
  exact ⟨12, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1546 (h1n : 1 ≤ 1546) : ∃ s : ℕ, (s - 1).Prime ∧ (s + 1).Prime ∧ (1546 * s - 1).Prime ∧ (1546 * s + 1).Prime := by
  exact ⟨192, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1547 (h1n : 1 ≤ 1547) : ∃ s : ℕ, (s - 1).Prime ∧ (s + 1).Prime ∧ (1547 * s - 1).Prime ∧ (1547 * s + 1).Prime := by
  exact ⟨6, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1548 (h1n : 1 ≤ 1548) : ∃ s : ℕ, (s - 1).Prime ∧ (s + 1).Prime ∧ (1548 * s - 1).Prime ∧ (1548 * s + 1).Prime := by
  exact ⟨30, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1549 (h1n : 1 ≤ 1549) : ∃ s : ℕ, (s - 1).Prime ∧ (s + 1).Prime ∧ (1549 * s - 1).Prime ∧ (1549 * s + 1).Prime := by
  exact ⟨198, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1550 (h1n : 1 ≤ 1550) : ∃ s : ℕ, (s - 1).Prime ∧ (s + 1).Prime ∧ (1550 * s - 1).Prime ∧ (1550 * s + 1).Prime := by
  exact ⟨42, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1551 (h1n : 1 ≤ 1551) : ∃ s : ℕ, (s - 1).Prime ∧ (s + 1).Prime ∧ (1551 * s - 1).Prime ∧ (1551 * s + 1).Prime := by
  exact ⟨18, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1552 (h1n : 1 ≤ 1552) : ∃ s : ℕ, (s - 1).Prime ∧ (s + 1).Prime ∧ (1552 * s - 1).Prime ∧ (1552 * s + 1).Prime := by
  exact ⟨420, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1553 (h1n : 1 ≤ 1553) : ∃ s : ℕ, (s - 1).Prime ∧ (s + 1).Prime ∧ (1553 * s - 1).Prime ∧ (1553 * s + 1).Prime := by
  exact ⟨30, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1554 (h1n : 1 ≤ 1554) : ∃ s : ℕ, (s - 1).Prime ∧ (s + 1).Prime ∧ (1554 * s - 1).Prime ∧ (1554 * s + 1).Prime := by
  exact ⟨42, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1555 (h1n : 1 ≤ 1555) : ∃ s : ℕ, (s - 1).Prime ∧ (s + 1).Prime ∧ (1555 * s - 1).Prime ∧ (1555 * s + 1).Prime := by
  exact ⟨600, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1556 (h1n : 1 ≤ 1556) : ∃ s : ℕ, (s - 1).Prime ∧ (s + 1).Prime ∧ (1556 * s - 1).Prime ∧ (1556 * s + 1).Prime := by
  exact ⟨30, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1557 (h1n : 1 ≤ 1557) : ∃ s : ℕ, (s - 1).Prime ∧ (s + 1).Prime ∧ (1557 * s - 1).Prime ∧ (1557 * s + 1).Prime := by
  exact ⟨6, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1558 (h1n : 1 ≤ 1558) : ∃ s : ℕ, (s - 1).Prime ∧ (s + 1).Prime ∧ (1558 * s - 1).Prime ∧ (1558 * s + 1).Prime := by
  exact ⟨60, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1559 (h1n : 1 ≤ 1559) : ∃ s : ℕ, (s - 1).Prime ∧ (s + 1).Prime ∧ (1559 * s - 1).Prime ∧ (1559 * s + 1).Prime := by
  exact ⟨30, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1560 (h1n : 1 ≤ 1560) : ∃ s : ℕ, (s - 1).Prime ∧ (s + 1).Prime ∧ (1560 * s - 1).Prime ∧ (1560 * s + 1).Prime := by
  exact ⟨42, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1561 (h1n : 1 ≤ 1561) : ∃ s : ℕ, (s - 1).Prime ∧ (s + 1).Prime ∧ (1561 * s - 1).Prime ∧ (1561 * s + 1).Prime := by
  exact ⟨18, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1562 (h1n : 1 ≤ 1562) : ∃ s : ℕ, (s - 1).Prime ∧ (s + 1).Prime ∧ (1562 * s - 1).Prime ∧ (1562 * s + 1).Prime := by
  exact ⟨270, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1563 (h1n : 1 ≤ 1563) : ∃ s : ℕ, (s - 1).Prime ∧ (s + 1).Prime ∧ (1563 * s - 1).Prime ∧ (1563 * s + 1).Prime := by
  exact ⟨240, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1564 (h1n : 1 ≤ 1564) : ∃ s : ℕ, (s - 1).Prime ∧ (s + 1).Prime ∧ (1564 * s - 1).Prime ∧ (1564 * s + 1).Prime := by
  exact ⟨882, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1565 (h1n : 1 ≤ 1565) : ∃ s : ℕ, (s - 1).Prime ∧ (s + 1).Prime ∧ (1565 * s - 1).Prime ∧ (1565 * s + 1).Prime := by
  exact ⟨42, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1566 (h1n : 1 ≤ 1566) : ∃ s : ℕ, (s - 1).Prime ∧ (s + 1).Prime ∧ (1566 * s - 1).Prime ∧ (1566 * s + 1).Prime := by
  exact ⟨462, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1567 (h1n : 1 ≤ 1567) : ∃ s : ℕ, (s - 1).Prime ∧ (s + 1).Prime ∧ (1567 * s - 1).Prime ∧ (1567 * s + 1).Prime := by
  exact ⟨660, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1568 (h1n : 1 ≤ 1568) : ∃ s : ℕ, (s - 1).Prime ∧ (s + 1).Prime ∧ (1568 * s - 1).Prime ∧ (1568 * s + 1).Prime := by
  exact ⟨180, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1569 (h1n : 1 ≤ 1569) : ∃ s : ℕ, (s - 1).Prime ∧ (s + 1).Prime ∧ (1569 * s - 1).Prime ∧ (1569 * s + 1).Prime := by
  exact ⟨642, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1570 (h1n : 1 ≤ 1570) : ∃ s : ℕ, (s - 1).Prime ∧ (s + 1).Prime ∧ (1570 * s - 1).Prime ∧ (1570 * s + 1).Prime := by
  exact ⟨6, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1571 (h1n : 1 ≤ 1571) : ∃ s : ℕ, (s - 1).Prime ∧ (s + 1).Prime ∧ (1571 * s - 1).Prime ∧ (1571 * s + 1).Prime := by
  exact ⟨18, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1572 (h1n : 1 ≤ 1572) : ∃ s : ℕ, (s - 1).Prime ∧ (s + 1).Prime ∧ (1572 * s - 1).Prime ∧ (1572 * s + 1).Prime := by
  exact ⟨6, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1573 (h1n : 1 ≤ 1573) : ∃ s : ℕ, (s - 1).Prime ∧ (s + 1).Prime ∧ (1573 * s - 1).Prime ∧ (1573 * s + 1).Prime := by
  exact ⟨6, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1574 (h1n : 1 ≤ 1574) : ∃ s : ℕ, (s - 1).Prime ∧ (s + 1).Prime ∧ (1574 * s - 1).Prime ∧ (1574 * s + 1).Prime := by
  exact ⟨42, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1575 (h1n : 1 ≤ 1575) : ∃ s : ℕ, (s - 1).Prime ∧ (s + 1).Prime ∧ (1575 * s - 1).Prime ∧ (1575 * s + 1).Prime := by
  exact ⟨4, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1576 (h1n : 1 ≤ 1576) : ∃ s : ℕ, (s - 1).Prime ∧ (s + 1).Prime ∧ (1576 * s - 1).Prime ∧ (1576 * s + 1).Prime := by
  exact ⟨12, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1577 (h1n : 1 ≤ 1577) : ∃ s : ℕ, (s - 1).Prime ∧ (s + 1).Prime ∧ (1577 * s - 1).Prime ∧ (1577 * s + 1).Prime := by
  exact ⟨6, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1578 (h1n : 1 ≤ 1578) : ∃ s : ℕ, (s - 1).Prime ∧ (s + 1).Prime ∧ (1578 * s - 1).Prime ∧ (1578 * s + 1).Prime := by
  exact ⟨150, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1579 (h1n : 1 ≤ 1579) : ∃ s : ℕ, (s - 1).Prime ∧ (s + 1).Prime ∧ (1579 * s - 1).Prime ∧ (1579 * s + 1).Prime := by
  exact ⟨3822, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1580 (h1n : 1 ≤ 1580) : ∃ s : ℕ, (s - 1).Prime ∧ (s + 1).Prime ∧ (1580 * s - 1).Prime ∧ (1580 * s + 1).Prime := by
  exact ⟨42, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1581 (h1n : 1 ≤ 1581) : ∃ s : ℕ, (s - 1).Prime ∧ (s + 1).Prime ∧ (1581 * s - 1).Prime ∧ (1581 * s + 1).Prime := by
  exact ⟨192, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1582 (h1n : 1 ≤ 1582) : ∃ s : ℕ, (s - 1).Prime ∧ (s + 1).Prime ∧ (1582 * s - 1).Prime ∧ (1582 * s + 1).Prime := by
  exact ⟨240, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1583 (h1n : 1 ≤ 1583) : ∃ s : ℕ, (s - 1).Prime ∧ (s + 1).Prime ∧ (1583 * s - 1).Prime ∧ (1583 * s + 1).Prime := by
  exact ⟨660, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1584 (h1n : 1 ≤ 1584) : ∃ s : ℕ, (s - 1).Prime ∧ (s + 1).Prime ∧ (1584 * s - 1).Prime ∧ (1584 * s + 1).Prime := by
  exact ⟨180, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1585 (h1n : 1 ≤ 1585) : ∃ s : ℕ, (s - 1).Prime ∧ (s + 1).Prime ∧ (1585 * s - 1).Prime ∧ (1585 * s + 1).Prime := by
  exact ⟨42, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1586 (h1n : 1 ≤ 1586) : ∃ s : ℕ, (s - 1).Prime ∧ (s + 1).Prime ∧ (1586 * s - 1).Prime ∧ (1586 * s + 1).Prime := by
  exact ⟨18, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1587 (h1n : 1 ≤ 1587) : ∃ s : ℕ, (s - 1).Prime ∧ (s + 1).Prime ∧ (1587 * s - 1).Prime ∧ (1587 * s + 1).Prime := by
  exact ⟨240, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1588 (h1n : 1 ≤ 1588) : ∃ s : ℕ, (s - 1).Prime ∧ (s + 1).Prime ∧ (1588 * s - 1).Prime ∧ (1588 * s + 1).Prime := by
  exact ⟨180, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1589 (h1n : 1 ≤ 1589) : ∃ s : ℕ, (s - 1).Prime ∧ (s + 1).Prime ∧ (1589 * s - 1).Prime ∧ (1589 * s + 1).Prime := by
  exact ⟨228, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1590 (h1n : 1 ≤ 1590) : ∃ s : ℕ, (s - 1).Prime ∧ (s + 1).Prime ∧ (1590 * s - 1).Prime ∧ (1590 * s + 1).Prime := by
  exact ⟨4, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1591 (h1n : 1 ≤ 1591) : ∃ s : ℕ, (s - 1).Prime ∧ (s + 1).Prime ∧ (1591 * s - 1).Prime ∧ (1591 * s + 1).Prime := by
  exact ⟨810, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1592 (h1n : 1 ≤ 1592) : ∃ s : ℕ, (s - 1).Prime ∧ (s + 1).Prime ∧ (1592 * s - 1).Prime ∧ (1592 * s + 1).Prime := by
  exact ⟨8970, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1593 (h1n : 1 ≤ 1593) : ∃ s : ℕ, (s - 1).Prime ∧ (s + 1).Prime ∧ (1593 * s - 1).Prime ∧ (1593 * s + 1).Prime := by
  exact ⟨1620, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1594 (h1n : 1 ≤ 1594) : ∃ s : ℕ, (s - 1).Prime ∧ (s + 1).Prime ∧ (1594 * s - 1).Prime ∧ (1594 * s + 1).Prime := by
  exact ⟨42, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1595 (h1n : 1 ≤ 1595) : ∃ s : ℕ, (s - 1).Prime ∧ (s + 1).Prime ∧ (1595 * s - 1).Prime ∧ (1595 * s + 1).Prime := by
  exact ⟨12, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1596 (h1n : 1 ≤ 1596) : ∃ s : ℕ, (s - 1).Prime ∧ (s + 1).Prime ∧ (1596 * s - 1).Prime ∧ (1596 * s + 1).Prime := by
  exact ⟨180, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1597 (h1n : 1 ≤ 1597) : ∃ s : ℕ, (s - 1).Prime ∧ (s + 1).Prime ∧ (1597 * s - 1).Prime ∧ (1597 * s + 1).Prime := by
  exact ⟨6690, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1598 (h1n : 1 ≤ 1598) : ∃ s : ℕ, (s - 1).Prime ∧ (s + 1).Prime ∧ (1598 * s - 1).Prime ∧ (1598 * s + 1).Prime := by
  exact ⟨240, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1599 (h1n : 1 ≤ 1599) : ∃ s : ℕ, (s - 1).Prime ∧ (s + 1).Prime ∧ (1599 * s - 1).Prime ∧ (1599 * s + 1).Prime := by
  exact ⟨150, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1600 (h1n : 1 ≤ 1600) : ∃ s : ℕ, (s - 1).Prime ∧ (s + 1).Prime ∧ (1600 * s - 1).Prime ∧ (1600 * s + 1).Prime := by
  exact ⟨462, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1601 (h1n : 1 ≤ 1601) : ∃ s : ℕ, (s - 1).Prime ∧ (s + 1).Prime ∧ (1601 * s - 1).Prime ∧ (1601 * s + 1).Prime := by
  exact ⟨12, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1602 (h1n : 1 ≤ 1602) : ∃ s : ℕ, (s - 1).Prime ∧ (s + 1).Prime ∧ (1602 * s - 1).Prime ∧ (1602 * s + 1).Prime := by
  exact ⟨180, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1603 (h1n : 1 ≤ 1603) : ∃ s : ℕ, (s - 1).Prime ∧ (s + 1).Prime ∧ (1603 * s - 1).Prime ∧ (1603 * s + 1).Prime := by
  exact ⟨60, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1604 (h1n : 1 ≤ 1604) : ∃ s : ℕ, (s - 1).Prime ∧ (s + 1).Prime ∧ (1604 * s - 1).Prime ∧ (1604 * s + 1).Prime := by
  exact ⟨30, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1605 (h1n : 1 ≤ 1605) : ∃ s : ℕ, (s - 1).Prime ∧ (s + 1).Prime ∧ (1605 * s - 1).Prime ∧ (1605 * s + 1).Prime := by
  exact ⟨6, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1606 (h1n : 1 ≤ 1606) : ∃ s : ℕ, (s - 1).Prime ∧ (s + 1).Prime ∧ (1606 * s - 1).Prime ∧ (1606 * s + 1).Prime := by
  exact ⟨228, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1607 (h1n : 1 ≤ 1607) : ∃ s : ℕ, (s - 1).Prime ∧ (s + 1).Prime ∧ (1607 * s - 1).Prime ∧ (1607 * s + 1).Prime := by
  exact ⟨150, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1608 (h1n : 1 ≤ 1608) : ∃ s : ℕ, (s - 1).Prime ∧ (s + 1).Prime ∧ (1608 * s - 1).Prime ∧ (1608 * s + 1).Prime := by
  exact ⟨2730, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1609 (h1n : 1 ≤ 1609) : ∃ s : ℕ, (s - 1).Prime ∧ (s + 1).Prime ∧ (1609 * s - 1).Prime ∧ (1609 * s + 1).Prime := by
  exact ⟨42, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1610 (h1n : 1 ≤ 1610) : ∃ s : ℕ, (s - 1).Prime ∧ (s + 1).Prime ∧ (1610 * s - 1).Prime ∧ (1610 * s + 1).Prime := by
  exact ⟨660, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1611 (h1n : 1 ≤ 1611) : ∃ s : ℕ, (s - 1).Prime ∧ (s + 1).Prime ∧ (1611 * s - 1).Prime ∧ (1611 * s + 1).Prime := by
  exact ⟨192, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1612 (h1n : 1 ≤ 1612) : ∃ s : ℕ, (s - 1).Prime ∧ (s + 1).Prime ∧ (1612 * s - 1).Prime ∧ (1612 * s + 1).Prime := by
  exact ⟨660, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1613 (h1n : 1 ≤ 1613) : ∃ s : ℕ, (s - 1).Prime ∧ (s + 1).Prime ∧ (1613 * s - 1).Prime ∧ (1613 * s + 1).Prime := by
  exact ⟨6, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1614 (h1n : 1 ≤ 1614) : ∃ s : ℕ, (s - 1).Prime ∧ (s + 1).Prime ∧ (1614 * s - 1).Prime ∧ (1614 * s + 1).Prime := by
  exact ⟨1032, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1615 (h1n : 1 ≤ 1615) : ∃ s : ℕ, (s - 1).Prime ∧ (s + 1).Prime ∧ (1615 * s - 1).Prime ∧ (1615 * s + 1).Prime := by
  exact ⟨12, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1616 (h1n : 1 ≤ 1616) : ∃ s : ℕ, (s - 1).Prime ∧ (s + 1).Prime ∧ (1616 * s - 1).Prime ∧ (1616 * s + 1).Prime := by
  exact ⟨30, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1617 (h1n : 1 ≤ 1617) : ∃ s : ℕ, (s - 1).Prime ∧ (s + 1).Prime ∧ (1617 * s - 1).Prime ∧ (1617 * s + 1).Prime := by
  exact ⟨1290, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1618 (h1n : 1 ≤ 1618) : ∃ s : ℕ, (s - 1).Prime ∧ (s + 1).Prime ∧ (1618 * s - 1).Prime ∧ (1618 * s + 1).Prime := by
  exact ⟨30, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1619 (h1n : 1 ≤ 1619) : ∃ s : ℕ, (s - 1).Prime ∧ (s + 1).Prime ∧ (1619 * s - 1).Prime ∧ (1619 * s + 1).Prime := by
  exact ⟨12, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1620 (h1n : 1 ≤ 1620) : ∃ s : ℕ, (s - 1).Prime ∧ (s + 1).Prime ∧ (1620 * s - 1).Prime ∧ (1620 * s + 1).Prime := by
  exact ⟨6, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1621 (h1n : 1 ≤ 1621) : ∃ s : ℕ, (s - 1).Prime ∧ (s + 1).Prime ∧ (1621 * s - 1).Prime ∧ (1621 * s + 1).Prime := by
  exact ⟨108, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1622 (h1n : 1 ≤ 1622) : ∃ s : ℕ, (s - 1).Prime ∧ (s + 1).Prime ∧ (1622 * s - 1).Prime ∧ (1622 * s + 1).Prime := by
  exact ⟨9420, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1623 (h1n : 1 ≤ 1623) : ∃ s : ℕ, (s - 1).Prime ∧ (s + 1).Prime ∧ (1623 * s - 1).Prime ∧ (1623 * s + 1).Prime := by
  exact ⟨60, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1624 (h1n : 1 ≤ 1624) : ∃ s : ℕ, (s - 1).Prime ∧ (s + 1).Prime ∧ (1624 * s - 1).Prime ∧ (1624 * s + 1).Prime := by
  exact ⟨42, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1625 (h1n : 1 ≤ 1625) : ∃ s : ℕ, (s - 1).Prime ∧ (s + 1).Prime ∧ (1625 * s - 1).Prime ∧ (1625 * s + 1).Prime := by
  exact ⟨60, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1626 (h1n : 1 ≤ 1626) : ∃ s : ℕ, (s - 1).Prime ∧ (s + 1).Prime ∧ (1626 * s - 1).Prime ∧ (1626 * s + 1).Prime := by
  exact ⟨30, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1627 (h1n : 1 ≤ 1627) : ∃ s : ℕ, (s - 1).Prime ∧ (s + 1).Prime ∧ (1627 * s - 1).Prime ∧ (1627 * s + 1).Prime := by
  exact ⟨2790, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1628 (h1n : 1 ≤ 1628) : ∃ s : ℕ, (s - 1).Prime ∧ (s + 1).Prime ∧ (1628 * s - 1).Prime ∧ (1628 * s + 1).Prime := by
  exact ⟨6, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1629 (h1n : 1 ≤ 1629) : ∃ s : ℕ, (s - 1).Prime ∧ (s + 1).Prime ∧ (1629 * s - 1).Prime ∧ (1629 * s + 1).Prime := by
  exact ⟨30, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1630 (h1n : 1 ≤ 1630) : ∃ s : ℕ, (s - 1).Prime ∧ (s + 1).Prime ∧ (1630 * s - 1).Prime ∧ (1630 * s + 1).Prime := by
  exact ⟨1428, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1631 (h1n : 1 ≤ 1631) : ∃ s : ℕ, (s - 1).Prime ∧ (s + 1).Prime ∧ (1631 * s - 1).Prime ∧ (1631 * s + 1).Prime := by
  exact ⟨60, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1632 (h1n : 1 ≤ 1632) : ∃ s : ℕ, (s - 1).Prime ∧ (s + 1).Prime ∧ (1632 * s - 1).Prime ∧ (1632 * s + 1).Prime := by
  exact ⟨1050, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1633 (h1n : 1 ≤ 1633) : ∃ s : ℕ, (s - 1).Prime ∧ (s + 1).Prime ∧ (1633 * s - 1).Prime ∧ (1633 * s + 1).Prime := by
  exact ⟨30, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1634 (h1n : 1 ≤ 1634) : ∃ s : ℕ, (s - 1).Prime ∧ (s + 1).Prime ∧ (1634 * s - 1).Prime ∧ (1634 * s + 1).Prime := by
  exact ⟨102, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1635 (h1n : 1 ≤ 1635) : ∃ s : ℕ, (s - 1).Prime ∧ (s + 1).Prime ∧ (1635 * s - 1).Prime ∧ (1635 * s + 1).Prime := by
  exact ⟨882, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1636 (h1n : 1 ≤ 1636) : ∃ s : ℕ, (s - 1).Prime ∧ (s + 1).Prime ∧ (1636 * s - 1).Prime ∧ (1636 * s + 1).Prime := by
  exact ⟨42, by norm_num, by norm_num, by norm_num, by norm_num⟩

private theorem block_1487_1511 (n : ℕ) (hlo : 1487 ≤ n) (hhi : n ≤ 1511) (h0 : 1 ≤ n) :
    ∃ s : ℕ, (s - 1).Prime ∧ (s + 1).Prime ∧ (n * s - 1).Prime ∧ (n * s + 1).Prime := by
  interval_cases n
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
  · exact exists_1505 h0
  · exact exists_1506 h0
  · exact exists_1507 h0
  · exact exists_1508 h0
  · exact exists_1509 h0
  · exact exists_1510 h0
  · exact exists_1511 h0
private theorem block_1512_1536 (n : ℕ) (hlo : 1512 ≤ n) (hhi : n ≤ 1536) (h0 : 1 ≤ n) :
    ∃ s : ℕ, (s - 1).Prime ∧ (s + 1).Prime ∧ (n * s - 1).Prime ∧ (n * s + 1).Prime := by
  interval_cases n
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
private theorem block_1537_1561 (n : ℕ) (hlo : 1537 ≤ n) (hhi : n ≤ 1561) (h0 : 1 ≤ n) :
    ∃ s : ℕ, (s - 1).Prime ∧ (s + 1).Prime ∧ (n * s - 1).Prime ∧ (n * s + 1).Prime := by
  interval_cases n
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
private theorem block_1562_1586 (n : ℕ) (hlo : 1562 ≤ n) (hhi : n ≤ 1586) (h0 : 1 ≤ n) :
    ∃ s : ℕ, (s - 1).Prime ∧ (s + 1).Prime ∧ (n * s - 1).Prime ∧ (n * s + 1).Prime := by
  interval_cases n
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
private theorem block_1587_1611 (n : ℕ) (hlo : 1587 ≤ n) (hhi : n ≤ 1611) (h0 : 1 ≤ n) :
    ∃ s : ℕ, (s - 1).Prime ∧ (s + 1).Prime ∧ (n * s - 1).Prime ∧ (n * s + 1).Prime := by
  interval_cases n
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
  · exact exists_1601 h0
  · exact exists_1602 h0
  · exact exists_1603 h0
  · exact exists_1604 h0
  · exact exists_1605 h0
  · exact exists_1606 h0
  · exact exists_1607 h0
  · exact exists_1608 h0
  · exact exists_1609 h0
  · exact exists_1610 h0
  · exact exists_1611 h0
private theorem block_1612_1636 (n : ℕ) (hlo : 1612 ≤ n) (hhi : n ≤ 1636) (h0 : 1 ≤ n) :
    ∃ s : ℕ, (s - 1).Prime ∧ (s + 1).Prime ∧ (n * s - 1).Prime ∧ (n * s + 1).Prime := by
  interval_cases n
  · exact exists_1612 h0
  · exact exists_1613 h0
  · exact exists_1614 h0
  · exact exists_1615 h0
  · exact exists_1616 h0
  · exact exists_1617 h0
  · exact exists_1618 h0
  · exact exists_1619 h0
  · exact exists_1620 h0
  · exact exists_1621 h0
  · exact exists_1622 h0
  · exact exists_1623 h0
  · exact exists_1624 h0
  · exact exists_1625 h0
  · exact exists_1626 h0
  · exact exists_1627 h0
  · exact exists_1628 h0
  · exact exists_1629 h0
  · exact exists_1630 h0
  · exact exists_1631 h0
  · exact exists_1632 h0
  · exact exists_1633 h0
  · exact exists_1634 h0
  · exact exists_1635 h0
  · exact exists_1636 h0

private theorem of_range (n : ℕ) (hlo : 1487 ≤ n) (hN : n ≤ 1636) (h0 : 1 ≤ n) :
    ∃ s : ℕ, (s - 1).Prime ∧ (s + 1).Prime ∧ (n * s - 1).Prime ∧ (n * s + 1).Prime := by
  rcases Nat.lt_or_ge n 1512 with h1512 | h1512
  · exact block_1487_1511 n hlo (Nat.lt_succ_iff.mp h1512) h0
  rcases Nat.lt_or_ge n 1537 with h1537 | h1537
  · exact block_1512_1536 n h1512 (Nat.lt_succ_iff.mp h1537) h0
  rcases Nat.lt_or_ge n 1562 with h1562 | h1562
  · exact block_1537_1561 n h1537 (Nat.lt_succ_iff.mp h1562) h0
  rcases Nat.lt_or_ge n 1587 with h1587 | h1587
  · exact block_1562_1586 n h1562 (Nat.lt_succ_iff.mp h1587) h0
  rcases Nat.lt_or_ge n 1612 with h1612 | h1612
  · exact block_1587_1611 n h1587 (Nat.lt_succ_iff.mp h1612) h0
  exact block_1612_1636 n h1612 hN h0

def H1 : Prop := ∀ n : ℕ, 1486 < n → n ≤ 1636 → 1 ≤ n → ∃ s : ℕ, (s - 1).Prime ∧ (s + 1).Prime ∧ (n * s - 1).Prime ∧ (n * s + 1).Prime

def H2 : Prop := ∀ n : ℕ, 1636 < n → 1 ≤ n → ∃ s : ℕ, (s - 1).Prime ∧ (s + 1).Prime ∧ (n * s - 1).Prime ∧ (n * s + 1).Prime

theorem H1_holds : H1 := by
  intro n hlo hhi h0
  have hl : 1487 ≤ n := by omega
  exact of_range n hl hhi h0

theorem main : H1 → H2 → OMA.R_oeis_a185145_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 n hlo a0
  by_cases hle : n ≤ 1636
  · exact h1 n hlo hle a0
  · exact h2 n (by omega) a0

end OMA.R_oeis_a185145_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

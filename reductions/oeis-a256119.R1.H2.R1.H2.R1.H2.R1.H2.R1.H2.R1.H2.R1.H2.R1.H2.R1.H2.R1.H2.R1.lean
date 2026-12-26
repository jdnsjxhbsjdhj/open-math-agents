import OMAReductions.R_oeis_a256119_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
import Mathlib

/-! Threshold split for H2 of oeis-a256119.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1 at n = 1670 (cases in [1521, 1670]). -/

namespace OMA.R_oeis_a256119_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

private theorem exists_1521 : ∃ p : ℕ, (p = 0 ∨ (p.Prime ∧ Odd p)) ∧ ∃ k : ℤ, 2 * (1521 : ℤ) = 2 * p + k * (3 * k - 1) :=
  ⟨331, Or.inr ⟨by norm_num, by decide⟩, -28, by norm_num⟩
private theorem exists_1522 : ∃ p : ℕ, (p = 0 ∨ (p.Prime ∧ Odd p)) ∧ ∃ k : ℤ, 2 * (1522 : ℤ) = 2 * p + k * (3 * k - 1) :=
  ⟨157, Or.inr ⟨by norm_num, by decide⟩, -30, by norm_num⟩
private theorem exists_1523 : ∃ p : ℕ, (p = 0 ∨ (p.Prime ∧ Odd p)) ∧ ∃ k : ℤ, 2 * (1523 : ℤ) = 2 * p + k * (3 * k - 1) :=
  ⟨647, Or.inr ⟨by norm_num, by decide⟩, -24, by norm_num⟩
private theorem exists_1524 : ∃ p : ℕ, (p = 0 ∨ (p.Prime ∧ Odd p)) ∧ ∃ k : ℤ, 2 * (1524 : ℤ) = 2 * p + k * (3 * k - 1) :=
  ⟨67, Or.inr ⟨by norm_num, by decide⟩, -31, by norm_num⟩
private theorem exists_1525 : ∃ p : ℕ, (p = 0 ∨ (p.Prime ∧ Odd p)) ∧ ∃ k : ℤ, 2 * (1525 : ℤ) = 2 * p + k * (3 * k - 1) :=
  ⟨853, Or.inr ⟨by norm_num, by decide⟩, -21, by norm_num⟩
private theorem exists_1526 : ∃ p : ℕ, (p = 0 ∨ (p.Prime ∧ Odd p)) ∧ ∃ k : ℤ, 2 * (1526 : ℤ) = 2 * p + k * (3 * k - 1) :=
  ⟨419, Or.inr ⟨by norm_num, by decide⟩, -27, by norm_num⟩
private theorem exists_1527 : ∃ p : ℕ, (p = 0 ∨ (p.Prime ∧ Odd p)) ∧ ∃ k : ℤ, 2 * (1527 : ℤ) = 2 * p + k * (3 * k - 1) :=
  ⟨251, Or.inr ⟨by norm_num, by decide⟩, -29, by norm_num⟩
private theorem exists_1528 : ∃ p : ℕ, (p = 0 ∨ (p.Prime ∧ Odd p)) ∧ ∃ k : ℤ, 2 * (1528 : ℤ) = 2 * p + k * (3 * k - 1) :=
  ⟨71, Or.inr ⟨by norm_num, by decide⟩, -31, by norm_num⟩
private theorem exists_1529 : ∃ p : ℕ, (p = 0 ∨ (p.Prime ∧ Odd p)) ∧ ∃ k : ℤ, 2 * (1529 : ℤ) = 2 * p + k * (3 * k - 1) :=
  ⟨653, Or.inr ⟨by norm_num, by decide⟩, -24, by norm_num⟩
private theorem exists_1530 : ∃ p : ℕ, (p = 0 ∨ (p.Prime ∧ Odd p)) ∧ ∃ k : ℤ, 2 * (1530 : ℤ) = 2 * p + k * (3 * k - 1) :=
  ⟨73, Or.inr ⟨by norm_num, by decide⟩, -31, by norm_num⟩
private theorem exists_1531 : ∃ p : ℕ, (p = 0 ∨ (p.Prime ∧ Odd p)) ∧ ∃ k : ℤ, 2 * (1531 : ℤ) = 2 * p + k * (3 * k - 1) :=
  ⟨859, Or.inr ⟨by norm_num, by decide⟩, -21, by norm_num⟩
private theorem exists_1532 : ∃ p : ℕ, (p = 0 ∨ (p.Prime ∧ Odd p)) ∧ ∃ k : ℤ, 2 * (1532 : ℤ) = 2 * p + k * (3 * k - 1) :=
  ⟨167, Or.inr ⟨by norm_num, by decide⟩, -30, by norm_num⟩
private theorem exists_1533 : ∃ p : ℕ, (p = 0 ∨ (p.Prime ∧ Odd p)) ∧ ∃ k : ℤ, 2 * (1533 : ℤ) = 2 * p + k * (3 * k - 1) :=
  ⟨257, Or.inr ⟨by norm_num, by decide⟩, -29, by norm_num⟩
private theorem exists_1534 : ∃ p : ℕ, (p = 0 ∨ (p.Prime ∧ Odd p)) ∧ ∃ k : ℤ, 2 * (1534 : ℤ) = 2 * p + k * (3 * k - 1) :=
  ⟨797, Or.inr ⟨by norm_num, by decide⟩, -22, by norm_num⟩
private theorem exists_1535 : ∃ p : ℕ, (p = 0 ∨ (p.Prime ∧ Odd p)) ∧ ∃ k : ℤ, 2 * (1535 : ℤ) = 2 * p + k * (3 * k - 1) :=
  ⟨659, Or.inr ⟨by norm_num, by decide⟩, -24, by norm_num⟩
private theorem exists_1536 : ∃ p : ℕ, (p = 0 ∨ (p.Prime ∧ Odd p)) ∧ ∃ k : ℤ, 2 * (1536 : ℤ) = 2 * p + k * (3 * k - 1) :=
  ⟨79, Or.inr ⟨by norm_num, by decide⟩, -31, by norm_num⟩
private theorem exists_1537 : ∃ p : ℕ, (p = 0 ∨ (p.Prime ∧ Odd p)) ∧ ∃ k : ℤ, 2 * (1537 : ℤ) = 2 * p + k * (3 * k - 1) :=
  ⟨347, Or.inr ⟨by norm_num, by decide⟩, -28, by norm_num⟩
private theorem exists_1538 : ∃ p : ℕ, (p = 0 ∨ (p.Prime ∧ Odd p)) ∧ ∃ k : ℤ, 2 * (1538 : ℤ) = 2 * p + k * (3 * k - 1) :=
  ⟨173, Or.inr ⟨by norm_num, by decide⟩, -30, by norm_num⟩
private theorem exists_1539 : ∃ p : ℕ, (p = 0 ∨ (p.Prime ∧ Odd p)) ∧ ∃ k : ℤ, 2 * (1539 : ℤ) = 2 * p + k * (3 * k - 1) :=
  ⟨263, Or.inr ⟨by norm_num, by decide⟩, -29, by norm_num⟩
private theorem exists_1540 : ∃ p : ℕ, (p = 0 ∨ (p.Prime ∧ Odd p)) ∧ ∃ k : ℤ, 2 * (1540 : ℤ) = 2 * p + k * (3 * k - 1) :=
  ⟨83, Or.inr ⟨by norm_num, by decide⟩, -31, by norm_num⟩
private theorem exists_1541 : ∃ p : ℕ, (p = 0 ∨ (p.Prime ∧ Odd p)) ∧ ∃ k : ℤ, 2 * (1541 : ℤ) = 2 * p + k * (3 * k - 1) :=
  ⟨1319, Or.inr ⟨by norm_num, by decide⟩, -12, by norm_num⟩
private theorem exists_1542 : ∃ p : ℕ, (p = 0 ∨ (p.Prime ∧ Odd p)) ∧ ∃ k : ℤ, 2 * (1542 : ℤ) = 2 * p + k * (3 * k - 1) :=
  ⟨991, Or.inr ⟨by norm_num, by decide⟩, -19, by norm_num⟩
private theorem exists_1543 : ∃ p : ℕ, (p = 0 ∨ (p.Prime ∧ Odd p)) ∧ ∃ k : ℤ, 2 * (1543 : ℤ) = 2 * p + k * (3 * k - 1) :=
  ⟨353, Or.inr ⟨by norm_num, by decide⟩, -28, by norm_num⟩
private theorem exists_1544 : ∃ p : ℕ, (p = 0 ∨ (p.Prime ∧ Odd p)) ∧ ∃ k : ℤ, 2 * (1544 : ℤ) = 2 * p + k * (3 * k - 1) :=
  ⟨179, Or.inr ⟨by norm_num, by decide⟩, -30, by norm_num⟩
private theorem exists_1545 : ∃ p : ℕ, (p = 0 ∨ (p.Prime ∧ Odd p)) ∧ ∃ k : ℤ, 2 * (1545 : ℤ) = 2 * p + k * (3 * k - 1) :=
  ⟨269, Or.inr ⟨by norm_num, by decide⟩, -29, by norm_num⟩
private theorem exists_1546 : ∃ p : ℕ, (p = 0 ∨ (p.Prime ∧ Odd p)) ∧ ∃ k : ℤ, 2 * (1546 : ℤ) = 2 * p + k * (3 * k - 1) :=
  ⟨89, Or.inr ⟨by norm_num, by decide⟩, -31, by norm_num⟩
private theorem exists_1547 : ∃ p : ℕ, (p = 0 ∨ (p.Prime ∧ Odd p)) ∧ ∃ k : ℤ, 2 * (1547 : ℤ) = 2 * p + k * (3 * k - 1) :=
  ⟨271, Or.inr ⟨by norm_num, by decide⟩, -29, by norm_num⟩
private theorem exists_1548 : ∃ p : ℕ, (p = 0 ∨ (p.Prime ∧ Odd p)) ∧ ∃ k : ℤ, 2 * (1548 : ℤ) = 2 * p + k * (3 * k - 1) :=
  ⟨521, Or.inr ⟨by norm_num, by decide⟩, -26, by norm_num⟩
private theorem exists_1549 : ∃ p : ℕ, (p = 0 ∨ (p.Prime ∧ Odd p)) ∧ ∃ k : ℤ, 2 * (1549 : ℤ) = 2 * p + k * (3 * k - 1) :=
  ⟨359, Or.inr ⟨by norm_num, by decide⟩, -28, by norm_num⟩
private theorem exists_1550 : ∃ p : ℕ, (p = 0 ∨ (p.Prime ∧ Odd p)) ∧ ∃ k : ℤ, 2 * (1550 : ℤ) = 2 * p + k * (3 * k - 1) :=
  ⟨443, Or.inr ⟨by norm_num, by decide⟩, -27, by norm_num⟩
private theorem exists_1551 : ∃ p : ℕ, (p = 0 ∨ (p.Prime ∧ Odd p)) ∧ ∃ k : ℤ, 2 * (1551 : ℤ) = 2 * p + k * (3 * k - 1) :=
  ⟨601, Or.inr ⟨by norm_num, by decide⟩, -25, by norm_num⟩
private theorem exists_1552 : ∃ p : ℕ, (p = 0 ∨ (p.Prime ∧ Odd p)) ∧ ∃ k : ℤ, 2 * (1552 : ℤ) = 2 * p + k * (3 * k - 1) :=
  ⟨0, Or.inl rfl, -32, by norm_num⟩
private theorem exists_1553 : ∃ p : ℕ, (p = 0 ∨ (p.Prime ∧ Odd p)) ∧ ∃ k : ℤ, 2 * (1553 : ℤ) = 2 * p + k * (3 * k - 1) :=
  ⟨277, Or.inr ⟨by norm_num, by decide⟩, -29, by norm_num⟩
private theorem exists_1554 : ∃ p : ℕ, (p = 0 ∨ (p.Prime ∧ Odd p)) ∧ ∃ k : ℤ, 2 * (1554 : ℤ) = 2 * p + k * (3 * k - 1) :=
  ⟨97, Or.inr ⟨by norm_num, by decide⟩, -31, by norm_num⟩
private theorem exists_1555 : ∃ p : ℕ, (p = 0 ∨ (p.Prime ∧ Odd p)) ∧ ∃ k : ℤ, 2 * (1555 : ℤ) = 2 * p + k * (3 * k - 1) :=
  ⟨3, Or.inr ⟨by norm_num, by decide⟩, -32, by norm_num⟩
private theorem exists_1556 : ∃ p : ℕ, (p = 0 ∨ (p.Prime ∧ Odd p)) ∧ ∃ k : ℤ, 2 * (1556 : ℤ) = 2 * p + k * (3 * k - 1) :=
  ⟨191, Or.inr ⟨by norm_num, by decide⟩, -30, by norm_num⟩
private theorem exists_1557 : ∃ p : ℕ, (p = 0 ∨ (p.Prime ∧ Odd p)) ∧ ∃ k : ℤ, 2 * (1557 : ℤ) = 2 * p + k * (3 * k - 1) :=
  ⟨5, Or.inr ⟨by norm_num, by decide⟩, -32, by norm_num⟩
private theorem exists_1558 : ∃ p : ℕ, (p = 0 ∨ (p.Prime ∧ Odd p)) ∧ ∃ k : ℤ, 2 * (1558 : ℤ) = 2 * p + k * (3 * k - 1) :=
  ⟨101, Or.inr ⟨by norm_num, by decide⟩, -31, by norm_num⟩
private theorem exists_1559 : ∃ p : ℕ, (p = 0 ∨ (p.Prime ∧ Odd p)) ∧ ∃ k : ℤ, 2 * (1559 : ℤ) = 2 * p + k * (3 * k - 1) :=
  ⟨7, Or.inr ⟨by norm_num, by decide⟩, -32, by norm_num⟩
private theorem exists_1560 : ∃ p : ℕ, (p = 0 ∨ (p.Prime ∧ Odd p)) ∧ ∃ k : ℤ, 2 * (1560 : ℤ) = 2 * p + k * (3 * k - 1) :=
  ⟨103, Or.inr ⟨by norm_num, by decide⟩, -31, by norm_num⟩
private theorem exists_1561 : ∃ p : ℕ, (p = 0 ∨ (p.Prime ∧ Odd p)) ∧ ∃ k : ℤ, 2 * (1561 : ℤ) = 2 * p + k * (3 * k - 1) :=
  ⟨1301, Or.inr ⟨by norm_num, by decide⟩, -13, by norm_num⟩
private theorem exists_1562 : ∃ p : ℕ, (p = 0 ∨ (p.Prime ∧ Odd p)) ∧ ∃ k : ℤ, 2 * (1562 : ℤ) = 2 * p + k * (3 * k - 1) :=
  ⟨197, Or.inr ⟨by norm_num, by decide⟩, -30, by norm_num⟩
private theorem exists_1563 : ∃ p : ℕ, (p = 0 ∨ (p.Prime ∧ Odd p)) ∧ ∃ k : ℤ, 2 * (1563 : ℤ) = 2 * p + k * (3 * k - 1) :=
  ⟨11, Or.inr ⟨by norm_num, by decide⟩, -32, by norm_num⟩
private theorem exists_1564 : ∃ p : ℕ, (p = 0 ∨ (p.Prime ∧ Odd p)) ∧ ∃ k : ℤ, 2 * (1564 : ℤ) = 2 * p + k * (3 * k - 1) :=
  ⟨107, Or.inr ⟨by norm_num, by decide⟩, -31, by norm_num⟩
private theorem exists_1565 : ∃ p : ℕ, (p = 0 ∨ (p.Prime ∧ Odd p)) ∧ ∃ k : ℤ, 2 * (1565 : ℤ) = 2 * p + k * (3 * k - 1) :=
  ⟨13, Or.inr ⟨by norm_num, by decide⟩, -32, by norm_num⟩
private theorem exists_1566 : ∃ p : ℕ, (p = 0 ∨ (p.Prime ∧ Odd p)) ∧ ∃ k : ℤ, 2 * (1566 : ℤ) = 2 * p + k * (3 * k - 1) :=
  ⟨109, Or.inr ⟨by norm_num, by decide⟩, -31, by norm_num⟩
private theorem exists_1567 : ∃ p : ℕ, (p = 0 ∨ (p.Prime ∧ Odd p)) ∧ ∃ k : ℤ, 2 * (1567 : ℤ) = 2 * p + k * (3 * k - 1) :=
  ⟨617, Or.inr ⟨by norm_num, by decide⟩, -25, by norm_num⟩
private theorem exists_1568 : ∃ p : ℕ, (p = 0 ∨ (p.Prime ∧ Odd p)) ∧ ∃ k : ℤ, 2 * (1568 : ℤ) = 2 * p + k * (3 * k - 1) :=
  ⟨461, Or.inr ⟨by norm_num, by decide⟩, -27, by norm_num⟩
private theorem exists_1569 : ∃ p : ℕ, (p = 0 ∨ (p.Prime ∧ Odd p)) ∧ ∃ k : ℤ, 2 * (1569 : ℤ) = 2 * p + k * (3 * k - 1) :=
  ⟨17, Or.inr ⟨by norm_num, by decide⟩, -32, by norm_num⟩
private theorem exists_1570 : ∃ p : ℕ, (p = 0 ∨ (p.Prime ∧ Odd p)) ∧ ∃ k : ℤ, 2 * (1570 : ℤ) = 2 * p + k * (3 * k - 1) :=
  ⟨113, Or.inr ⟨by norm_num, by decide⟩, -31, by norm_num⟩
private theorem exists_1571 : ∃ p : ℕ, (p = 0 ∨ (p.Prime ∧ Odd p)) ∧ ∃ k : ℤ, 2 * (1571 : ℤ) = 2 * p + k * (3 * k - 1) :=
  ⟨19, Or.inr ⟨by norm_num, by decide⟩, -32, by norm_num⟩
private theorem exists_1572 : ∃ p : ℕ, (p = 0 ∨ (p.Prime ∧ Odd p)) ∧ ∃ k : ℤ, 2 * (1572 : ℤ) = 2 * p + k * (3 * k - 1) :=
  ⟨1021, Or.inr ⟨by norm_num, by decide⟩, -19, by norm_num⟩
private theorem exists_1573 : ∃ p : ℕ, (p = 0 ∨ (p.Prime ∧ Odd p)) ∧ ∃ k : ℤ, 2 * (1573 : ℤ) = 2 * p + k * (3 * k - 1) :=
  ⟨383, Or.inr ⟨by norm_num, by decide⟩, -28, by norm_num⟩
private theorem exists_1574 : ∃ p : ℕ, (p = 0 ∨ (p.Prime ∧ Odd p)) ∧ ∃ k : ℤ, 2 * (1574 : ℤ) = 2 * p + k * (3 * k - 1) :=
  ⟨467, Or.inr ⟨by norm_num, by decide⟩, -27, by norm_num⟩
private theorem exists_1575 : ∃ p : ℕ, (p = 0 ∨ (p.Prime ∧ Odd p)) ∧ ∃ k : ℤ, 2 * (1575 : ℤ) = 2 * p + k * (3 * k - 1) :=
  ⟨23, Or.inr ⟨by norm_num, by decide⟩, -32, by norm_num⟩
private theorem exists_1576 : ∃ p : ℕ, (p = 0 ∨ (p.Prime ∧ Odd p)) ∧ ∃ k : ℤ, 2 * (1576 : ℤ) = 2 * p + k * (3 * k - 1) :=
  ⟨211, Or.inr ⟨by norm_num, by decide⟩, -30, by norm_num⟩
private theorem exists_1577 : ∃ p : ℕ, (p = 0 ∨ (p.Prime ∧ Odd p)) ∧ ∃ k : ℤ, 2 * (1577 : ℤ) = 2 * p + k * (3 * k - 1) :=
  ⟨701, Or.inr ⟨by norm_num, by decide⟩, -24, by norm_num⟩
private theorem exists_1578 : ∃ p : ℕ, (p = 0 ∨ (p.Prime ∧ Odd p)) ∧ ∃ k : ℤ, 2 * (1578 : ℤ) = 2 * p + k * (3 * k - 1) :=
  ⟨773, Or.inr ⟨by norm_num, by decide⟩, -23, by norm_num⟩
private theorem exists_1579 : ∃ p : ℕ, (p = 0 ∨ (p.Prime ∧ Odd p)) ∧ ∃ k : ℤ, 2 * (1579 : ℤ) = 2 * p + k * (3 * k - 1) :=
  ⟨389, Or.inr ⟨by norm_num, by decide⟩, -28, by norm_num⟩
private theorem exists_1580 : ∃ p : ℕ, (p = 0 ∨ (p.Prime ∧ Odd p)) ∧ ∃ k : ℤ, 2 * (1580 : ℤ) = 2 * p + k * (3 * k - 1) :=
  ⟨1279, Or.inr ⟨by norm_num, by decide⟩, -14, by norm_num⟩
private theorem exists_1581 : ∃ p : ℕ, (p = 0 ∨ (p.Prime ∧ Odd p)) ∧ ∃ k : ℤ, 2 * (1581 : ℤ) = 2 * p + k * (3 * k - 1) :=
  ⟨29, Or.inr ⟨by norm_num, by decide⟩, -32, by norm_num⟩
private theorem exists_1582 : ∃ p : ℕ, (p = 0 ∨ (p.Prime ∧ Odd p)) ∧ ∃ k : ℤ, 2 * (1582 : ℤ) = 2 * p + k * (3 * k - 1) :=
  ⟨1031, Or.inr ⟨by norm_num, by decide⟩, -19, by norm_num⟩
private theorem exists_1583 : ∃ p : ℕ, (p = 0 ∨ (p.Prime ∧ Odd p)) ∧ ∃ k : ℤ, 2 * (1583 : ℤ) = 2 * p + k * (3 * k - 1) :=
  ⟨31, Or.inr ⟨by norm_num, by decide⟩, -32, by norm_num⟩
private theorem exists_1584 : ∃ p : ℕ, (p = 0 ∨ (p.Prime ∧ Odd p)) ∧ ∃ k : ℤ, 2 * (1584 : ℤ) = 2 * p + k * (3 * k - 1) :=
  ⟨127, Or.inr ⟨by norm_num, by decide⟩, -31, by norm_num⟩
private theorem exists_1585 : ∃ p : ℕ, (p = 0 ∨ (p.Prime ∧ Odd p)) ∧ ∃ k : ℤ, 2 * (1585 : ℤ) = 2 * p + k * (3 * k - 1) :=
  ⟨709, Or.inr ⟨by norm_num, by decide⟩, -24, by norm_num⟩
private theorem exists_1586 : ∃ p : ℕ, (p = 0 ∨ (p.Prime ∧ Odd p)) ∧ ∃ k : ℤ, 2 * (1586 : ℤ) = 2 * p + k * (3 * k - 1) :=
  ⟨479, Or.inr ⟨by norm_num, by decide⟩, -27, by norm_num⟩
private theorem exists_1587 : ∃ p : ℕ, (p = 0 ∨ (p.Prime ∧ Odd p)) ∧ ∃ k : ℤ, 2 * (1587 : ℤ) = 2 * p + k * (3 * k - 1) :=
  ⟨311, Or.inr ⟨by norm_num, by decide⟩, -29, by norm_num⟩
private theorem exists_1588 : ∃ p : ℕ, (p = 0 ∨ (p.Prime ∧ Odd p)) ∧ ∃ k : ℤ, 2 * (1588 : ℤ) = 2 * p + k * (3 * k - 1) :=
  ⟨131, Or.inr ⟨by norm_num, by decide⟩, -31, by norm_num⟩
private theorem exists_1589 : ∃ p : ℕ, (p = 0 ∨ (p.Prime ∧ Odd p)) ∧ ∃ k : ℤ, 2 * (1589 : ℤ) = 2 * p + k * (3 * k - 1) :=
  ⟨37, Or.inr ⟨by norm_num, by decide⟩, -32, by norm_num⟩
private theorem exists_1590 : ∃ p : ℕ, (p = 0 ∨ (p.Prime ∧ Odd p)) ∧ ∃ k : ℤ, 2 * (1590 : ℤ) = 2 * p + k * (3 * k - 1) :=
  ⟨563, Or.inr ⟨by norm_num, by decide⟩, -26, by norm_num⟩
private theorem exists_1591 : ∃ p : ℕ, (p = 0 ∨ (p.Prime ∧ Odd p)) ∧ ∃ k : ℤ, 2 * (1591 : ℤ) = 2 * p + k * (3 * k - 1) :=
  ⟨401, Or.inr ⟨by norm_num, by decide⟩, -28, by norm_num⟩
private theorem exists_1592 : ∃ p : ℕ, (p = 0 ∨ (p.Prime ∧ Odd p)) ∧ ∃ k : ℤ, 2 * (1592 : ℤ) = 2 * p + k * (3 * k - 1) :=
  ⟨227, Or.inr ⟨by norm_num, by decide⟩, -30, by norm_num⟩
private theorem exists_1593 : ∃ p : ℕ, (p = 0 ∨ (p.Prime ∧ Odd p)) ∧ ∃ k : ℤ, 2 * (1593 : ℤ) = 2 * p + k * (3 * k - 1) :=
  ⟨41, Or.inr ⟨by norm_num, by decide⟩, -32, by norm_num⟩
private theorem exists_1594 : ∃ p : ℕ, (p = 0 ∨ (p.Prime ∧ Odd p)) ∧ ∃ k : ℤ, 2 * (1594 : ℤ) = 2 * p + k * (3 * k - 1) :=
  ⟨137, Or.inr ⟨by norm_num, by decide⟩, -31, by norm_num⟩
private theorem exists_1595 : ∃ p : ℕ, (p = 0 ∨ (p.Prime ∧ Odd p)) ∧ ∃ k : ℤ, 2 * (1595 : ℤ) = 2 * p + k * (3 * k - 1) :=
  ⟨43, Or.inr ⟨by norm_num, by decide⟩, -32, by norm_num⟩
private theorem exists_1596 : ∃ p : ℕ, (p = 0 ∨ (p.Prime ∧ Odd p)) ∧ ∃ k : ℤ, 2 * (1596 : ℤ) = 2 * p + k * (3 * k - 1) :=
  ⟨139, Or.inr ⟨by norm_num, by decide⟩, -31, by norm_num⟩
private theorem exists_1597 : ∃ p : ℕ, (p = 0 ∨ (p.Prime ∧ Odd p)) ∧ ∃ k : ℤ, 2 * (1597 : ℤ) = 2 * p + k * (3 * k - 1) :=
  ⟨647, Or.inr ⟨by norm_num, by decide⟩, -25, by norm_num⟩
private theorem exists_1598 : ∃ p : ℕ, (p = 0 ∨ (p.Prime ∧ Odd p)) ∧ ∃ k : ℤ, 2 * (1598 : ℤ) = 2 * p + k * (3 * k - 1) :=
  ⟨233, Or.inr ⟨by norm_num, by decide⟩, -30, by norm_num⟩
private theorem exists_1599 : ∃ p : ℕ, (p = 0 ∨ (p.Prime ∧ Odd p)) ∧ ∃ k : ℤ, 2 * (1599 : ℤ) = 2 * p + k * (3 * k - 1) :=
  ⟨47, Or.inr ⟨by norm_num, by decide⟩, -32, by norm_num⟩
private theorem exists_1600 : ∃ p : ℕ, (p = 0 ∨ (p.Prime ∧ Odd p)) ∧ ∃ k : ℤ, 2 * (1600 : ℤ) = 2 * p + k * (3 * k - 1) :=
  ⟨863, Or.inr ⟨by norm_num, by decide⟩, -22, by norm_num⟩
private theorem exists_1601 : ∃ p : ℕ, (p = 0 ∨ (p.Prime ∧ Odd p)) ∧ ∃ k : ℤ, 2 * (1601 : ℤ) = 2 * p + k * (3 * k - 1) :=
  ⟨929, Or.inr ⟨by norm_num, by decide⟩, -21, by norm_num⟩
private theorem exists_1602 : ∃ p : ℕ, (p = 0 ∨ (p.Prime ∧ Odd p)) ∧ ∃ k : ℤ, 2 * (1602 : ℤ) = 2 * p + k * (3 * k - 1) :=
  ⟨797, Or.inr ⟨by norm_num, by decide⟩, -23, by norm_num⟩
private theorem exists_1603 : ∃ p : ℕ, (p = 0 ∨ (p.Prime ∧ Odd p)) ∧ ∃ k : ℤ, 2 * (1603 : ℤ) = 2 * p + k * (3 * k - 1) :=
  ⟨653, Or.inr ⟨by norm_num, by decide⟩, -25, by norm_num⟩
private theorem exists_1604 : ∃ p : ℕ, (p = 0 ∨ (p.Prime ∧ Odd p)) ∧ ∃ k : ℤ, 2 * (1604 : ℤ) = 2 * p + k * (3 * k - 1) :=
  ⟨239, Or.inr ⟨by norm_num, by decide⟩, -30, by norm_num⟩
private theorem exists_1605 : ∃ p : ℕ, (p = 0 ∨ (p.Prime ∧ Odd p)) ∧ ∃ k : ℤ, 2 * (1605 : ℤ) = 2 * p + k * (3 * k - 1) :=
  ⟨53, Or.inr ⟨by norm_num, by decide⟩, -32, by norm_num⟩
private theorem exists_1606 : ∃ p : ℕ, (p = 0 ∨ (p.Prime ∧ Odd p)) ∧ ∃ k : ℤ, 2 * (1606 : ℤ) = 2 * p + k * (3 * k - 1) :=
  ⟨149, Or.inr ⟨by norm_num, by decide⟩, -31, by norm_num⟩
private theorem exists_1607 : ∃ p : ℕ, (p = 0 ∨ (p.Prime ∧ Odd p)) ∧ ∃ k : ℤ, 2 * (1607 : ℤ) = 2 * p + k * (3 * k - 1) :=
  ⟨331, Or.inr ⟨by norm_num, by decide⟩, -29, by norm_num⟩
private theorem exists_1608 : ∃ p : ℕ, (p = 0 ∨ (p.Prime ∧ Odd p)) ∧ ∃ k : ℤ, 2 * (1608 : ℤ) = 2 * p + k * (3 * k - 1) :=
  ⟨151, Or.inr ⟨by norm_num, by decide⟩, -31, by norm_num⟩
private theorem exists_1609 : ∃ p : ℕ, (p = 0 ∨ (p.Prime ∧ Odd p)) ∧ ∃ k : ℤ, 2 * (1609 : ℤ) = 2 * p + k * (3 * k - 1) :=
  ⟨419, Or.inr ⟨by norm_num, by decide⟩, -28, by norm_num⟩
private theorem exists_1610 : ∃ p : ℕ, (p = 0 ∨ (p.Prime ∧ Odd p)) ∧ ∃ k : ℤ, 2 * (1610 : ℤ) = 2 * p + k * (3 * k - 1) :=
  ⟨503, Or.inr ⟨by norm_num, by decide⟩, -27, by norm_num⟩
private theorem exists_1611 : ∃ p : ℕ, (p = 0 ∨ (p.Prime ∧ Odd p)) ∧ ∃ k : ℤ, 2 * (1611 : ℤ) = 2 * p + k * (3 * k - 1) :=
  ⟨59, Or.inr ⟨by norm_num, by decide⟩, -32, by norm_num⟩
private theorem exists_1612 : ∃ p : ℕ, (p = 0 ∨ (p.Prime ∧ Odd p)) ∧ ∃ k : ℤ, 2 * (1612 : ℤ) = 2 * p + k * (3 * k - 1) :=
  ⟨1061, Or.inr ⟨by norm_num, by decide⟩, -19, by norm_num⟩
private theorem exists_1613 : ∃ p : ℕ, (p = 0 ∨ (p.Prime ∧ Odd p)) ∧ ∃ k : ℤ, 2 * (1613 : ℤ) = 2 * p + k * (3 * k - 1) :=
  ⟨61, Or.inr ⟨by norm_num, by decide⟩, -32, by norm_num⟩
private theorem exists_1614 : ∃ p : ℕ, (p = 0 ∨ (p.Prime ∧ Odd p)) ∧ ∃ k : ℤ, 2 * (1614 : ℤ) = 2 * p + k * (3 * k - 1) :=
  ⟨157, Or.inr ⟨by norm_num, by decide⟩, -31, by norm_num⟩
private theorem exists_1615 : ∃ p : ℕ, (p = 0 ∨ (p.Prime ∧ Odd p)) ∧ ∃ k : ℤ, 2 * (1615 : ℤ) = 2 * p + k * (3 * k - 1) :=
  ⟨739, Or.inr ⟨by norm_num, by decide⟩, -24, by norm_num⟩
private theorem exists_1616 : ∃ p : ℕ, (p = 0 ∨ (p.Prime ∧ Odd p)) ∧ ∃ k : ℤ, 2 * (1616 : ℤ) = 2 * p + k * (3 * k - 1) :=
  ⟨251, Or.inr ⟨by norm_num, by decide⟩, -30, by norm_num⟩
private theorem exists_1617 : ∃ p : ℕ, (p = 0 ∨ (p.Prime ∧ Odd p)) ∧ ∃ k : ℤ, 2 * (1617 : ℤ) = 2 * p + k * (3 * k - 1) :=
  ⟨191, Or.inr ⟨by norm_num, by decide⟩, 31, by norm_num⟩
private theorem exists_1618 : ∃ p : ℕ, (p = 0 ∨ (p.Prime ∧ Odd p)) ∧ ∃ k : ℤ, 2 * (1618 : ℤ) = 2 * p + k * (3 * k - 1) :=
  ⟨881, Or.inr ⟨by norm_num, by decide⟩, -22, by norm_num⟩
private theorem exists_1619 : ∃ p : ℕ, (p = 0 ∨ (p.Prime ∧ Odd p)) ∧ ∃ k : ℤ, 2 * (1619 : ℤ) = 2 * p + k * (3 * k - 1) :=
  ⟨67, Or.inr ⟨by norm_num, by decide⟩, -32, by norm_num⟩
private theorem exists_1620 : ∃ p : ℕ, (p = 0 ∨ (p.Prime ∧ Odd p)) ∧ ∃ k : ℤ, 2 * (1620 : ℤ) = 2 * p + k * (3 * k - 1) :=
  ⟨163, Or.inr ⟨by norm_num, by decide⟩, -31, by norm_num⟩
private theorem exists_1621 : ∃ p : ℕ, (p = 0 ∨ (p.Prime ∧ Odd p)) ∧ ∃ k : ℤ, 2 * (1621 : ℤ) = 2 * p + k * (3 * k - 1) :=
  ⟨431, Or.inr ⟨by norm_num, by decide⟩, -28, by norm_num⟩
private theorem exists_1622 : ∃ p : ℕ, (p = 0 ∨ (p.Prime ∧ Odd p)) ∧ ∃ k : ℤ, 2 * (1622 : ℤ) = 2 * p + k * (3 * k - 1) :=
  ⟨257, Or.inr ⟨by norm_num, by decide⟩, -30, by norm_num⟩
private theorem exists_1623 : ∃ p : ℕ, (p = 0 ∨ (p.Prime ∧ Odd p)) ∧ ∃ k : ℤ, 2 * (1623 : ℤ) = 2 * p + k * (3 * k - 1) :=
  ⟨71, Or.inr ⟨by norm_num, by decide⟩, -32, by norm_num⟩
private theorem exists_1624 : ∃ p : ℕ, (p = 0 ∨ (p.Prime ∧ Odd p)) ∧ ∃ k : ℤ, 2 * (1624 : ℤ) = 2 * p + k * (3 * k - 1) :=
  ⟨167, Or.inr ⟨by norm_num, by decide⟩, -31, by norm_num⟩
private theorem exists_1625 : ∃ p : ℕ, (p = 0 ∨ (p.Prime ∧ Odd p)) ∧ ∃ k : ℤ, 2 * (1625 : ℤ) = 2 * p + k * (3 * k - 1) :=
  ⟨73, Or.inr ⟨by norm_num, by decide⟩, -32, by norm_num⟩
private theorem exists_1626 : ∃ p : ℕ, (p = 0 ∨ (p.Prime ∧ Odd p)) ∧ ∃ k : ℤ, 2 * (1626 : ℤ) = 2 * p + k * (3 * k - 1) :=
  ⟨599, Or.inr ⟨by norm_num, by decide⟩, -26, by norm_num⟩
private theorem exists_1627 : ∃ p : ℕ, (p = 0 ∨ (p.Prime ∧ Odd p)) ∧ ∃ k : ℤ, 2 * (1627 : ℤ) = 2 * p + k * (3 * k - 1) :=
  ⟨677, Or.inr ⟨by norm_num, by decide⟩, -25, by norm_num⟩
private theorem exists_1628 : ∃ p : ℕ, (p = 0 ∨ (p.Prime ∧ Odd p)) ∧ ∃ k : ℤ, 2 * (1628 : ℤ) = 2 * p + k * (3 * k - 1) :=
  ⟨263, Or.inr ⟨by norm_num, by decide⟩, -30, by norm_num⟩
private theorem exists_1629 : ∃ p : ℕ, (p = 0 ∨ (p.Prime ∧ Odd p)) ∧ ∃ k : ℤ, 2 * (1629 : ℤ) = 2 * p + k * (3 * k - 1) :=
  ⟨353, Or.inr ⟨by norm_num, by decide⟩, -29, by norm_num⟩
private theorem exists_1630 : ∃ p : ℕ, (p = 0 ∨ (p.Prime ∧ Odd p)) ∧ ∃ k : ℤ, 2 * (1630 : ℤ) = 2 * p + k * (3 * k - 1) :=
  ⟨173, Or.inr ⟨by norm_num, by decide⟩, -31, by norm_num⟩
private theorem exists_1631 : ∃ p : ℕ, (p = 0 ∨ (p.Prime ∧ Odd p)) ∧ ∃ k : ℤ, 2 * (1631 : ℤ) = 2 * p + k * (3 * k - 1) :=
  ⟨79, Or.inr ⟨by norm_num, by decide⟩, -32, by norm_num⟩
private theorem exists_1632 : ∃ p : ℕ, (p = 0 ∨ (p.Prime ∧ Odd p)) ∧ ∃ k : ℤ, 2 * (1632 : ℤ) = 2 * p + k * (3 * k - 1) :=
  ⟨827, Or.inr ⟨by norm_num, by decide⟩, -23, by norm_num⟩
private theorem exists_1633 : ∃ p : ℕ, (p = 0 ∨ (p.Prime ∧ Odd p)) ∧ ∃ k : ℤ, 2 * (1633 : ℤ) = 2 * p + k * (3 * k - 1) :=
  ⟨443, Or.inr ⟨by norm_num, by decide⟩, -28, by norm_num⟩
private theorem exists_1634 : ∃ p : ℕ, (p = 0 ∨ (p.Prime ∧ Odd p)) ∧ ∃ k : ℤ, 2 * (1634 : ℤ) = 2 * p + k * (3 * k - 1) :=
  ⟨269, Or.inr ⟨by norm_num, by decide⟩, -30, by norm_num⟩
private theorem exists_1635 : ∃ p : ℕ, (p = 0 ∨ (p.Prime ∧ Odd p)) ∧ ∃ k : ℤ, 2 * (1635 : ℤ) = 2 * p + k * (3 * k - 1) :=
  ⟨83, Or.inr ⟨by norm_num, by decide⟩, -32, by norm_num⟩
private theorem exists_1636 : ∃ p : ℕ, (p = 0 ∨ (p.Prime ∧ Odd p)) ∧ ∃ k : ℤ, 2 * (1636 : ℤ) = 2 * p + k * (3 * k - 1) :=
  ⟨179, Or.inr ⟨by norm_num, by decide⟩, -31, by norm_num⟩
private theorem exists_1637 : ∃ p : ℕ, (p = 0 ∨ (p.Prime ∧ Odd p)) ∧ ∃ k : ℤ, 2 * (1637 : ℤ) = 2 * p + k * (3 * k - 1) :=
  ⟨761, Or.inr ⟨by norm_num, by decide⟩, -24, by norm_num⟩
private theorem exists_1638 : ∃ p : ℕ, (p = 0 ∨ (p.Prime ∧ Odd p)) ∧ ∃ k : ℤ, 2 * (1638 : ℤ) = 2 * p + k * (3 * k - 1) :=
  ⟨181, Or.inr ⟨by norm_num, by decide⟩, -31, by norm_num⟩
private theorem exists_1639 : ∃ p : ℕ, (p = 0 ∨ (p.Prime ∧ Odd p)) ∧ ∃ k : ℤ, 2 * (1639 : ℤ) = 2 * p + k * (3 * k - 1) :=
  ⟨449, Or.inr ⟨by norm_num, by decide⟩, -28, by norm_num⟩
private theorem exists_1640 : ∃ p : ℕ, (p = 0 ∨ (p.Prime ∧ Odd p)) ∧ ∃ k : ℤ, 2 * (1640 : ℤ) = 2 * p + k * (3 * k - 1) :=
  ⟨613, Or.inr ⟨by norm_num, by decide⟩, -26, by norm_num⟩
private theorem exists_1641 : ∃ p : ℕ, (p = 0 ∨ (p.Prime ∧ Odd p)) ∧ ∃ k : ℤ, 2 * (1641 : ℤ) = 2 * p + k * (3 * k - 1) :=
  ⟨89, Or.inr ⟨by norm_num, by decide⟩, -32, by norm_num⟩
private theorem exists_1642 : ∃ p : ℕ, (p = 0 ∨ (p.Prime ∧ Odd p)) ∧ ∃ k : ℤ, 2 * (1642 : ℤ) = 2 * p + k * (3 * k - 1) :=
  ⟨277, Or.inr ⟨by norm_num, by decide⟩, -30, by norm_num⟩
private theorem exists_1643 : ∃ p : ℕ, (p = 0 ∨ (p.Prime ∧ Odd p)) ∧ ∃ k : ℤ, 2 * (1643 : ℤ) = 2 * p + k * (3 * k - 1) :=
  ⟨367, Or.inr ⟨by norm_num, by decide⟩, -29, by norm_num⟩
private theorem exists_1644 : ∃ p : ℕ, (p = 0 ∨ (p.Prime ∧ Odd p)) ∧ ∃ k : ℤ, 2 * (1644 : ℤ) = 2 * p + k * (3 * k - 1) :=
  ⟨617, Or.inr ⟨by norm_num, by decide⟩, -26, by norm_num⟩
private theorem exists_1645 : ∃ p : ℕ, (p = 0 ∨ (p.Prime ∧ Odd p)) ∧ ∃ k : ℤ, 2 * (1645 : ℤ) = 2 * p + k * (3 * k - 1) :=
  ⟨769, Or.inr ⟨by norm_num, by decide⟩, -24, by norm_num⟩
private theorem exists_1646 : ∃ p : ℕ, (p = 0 ∨ (p.Prime ∧ Odd p)) ∧ ∃ k : ℤ, 2 * (1646 : ℤ) = 2 * p + k * (3 * k - 1) :=
  ⟨281, Or.inr ⟨by norm_num, by decide⟩, -30, by norm_num⟩
private theorem exists_1647 : ∃ p : ℕ, (p = 0 ∨ (p.Prime ∧ Odd p)) ∧ ∃ k : ℤ, 2 * (1647 : ℤ) = 2 * p + k * (3 * k - 1) :=
  ⟨457, Or.inr ⟨by norm_num, by decide⟩, -28, by norm_num⟩
private theorem exists_1648 : ∃ p : ℕ, (p = 0 ∨ (p.Prime ∧ Odd p)) ∧ ∃ k : ℤ, 2 * (1648 : ℤ) = 2 * p + k * (3 * k - 1) :=
  ⟨191, Or.inr ⟨by norm_num, by decide⟩, -31, by norm_num⟩
private theorem exists_1649 : ∃ p : ℕ, (p = 0 ∨ (p.Prime ∧ Odd p)) ∧ ∃ k : ℤ, 2 * (1649 : ℤ) = 2 * p + k * (3 * k - 1) :=
  ⟨97, Or.inr ⟨by norm_num, by decide⟩, -32, by norm_num⟩
private theorem exists_1650 : ∃ p : ℕ, (p = 0 ∨ (p.Prime ∧ Odd p)) ∧ ∃ k : ℤ, 2 * (1650 : ℤ) = 2 * p + k * (3 * k - 1) :=
  ⟨0, Or.inl rfl, -33, by norm_num⟩
private theorem exists_1651 : ∃ p : ℕ, (p = 0 ∨ (p.Prime ∧ Odd p)) ∧ ∃ k : ℤ, 2 * (1651 : ℤ) = 2 * p + k * (3 * k - 1) :=
  ⟨461, Or.inr ⟨by norm_num, by decide⟩, -28, by norm_num⟩
private theorem exists_1652 : ∃ p : ℕ, (p = 0 ∨ (p.Prime ∧ Odd p)) ∧ ∃ k : ℤ, 2 * (1652 : ℤ) = 2 * p + k * (3 * k - 1) :=
  ⟨1307, Or.inr ⟨by norm_num, by decide⟩, -15, by norm_num⟩
private theorem exists_1653 : ∃ p : ℕ, (p = 0 ∨ (p.Prime ∧ Odd p)) ∧ ∃ k : ℤ, 2 * (1653 : ℤ) = 2 * p + k * (3 * k - 1) :=
  ⟨3, Or.inr ⟨by norm_num, by decide⟩, -33, by norm_num⟩
private theorem exists_1654 : ∃ p : ℕ, (p = 0 ∨ (p.Prime ∧ Odd p)) ∧ ∃ k : ℤ, 2 * (1654 : ℤ) = 2 * p + k * (3 * k - 1) :=
  ⟨197, Or.inr ⟨by norm_num, by decide⟩, -31, by norm_num⟩
private theorem exists_1655 : ∃ p : ℕ, (p = 0 ∨ (p.Prime ∧ Odd p)) ∧ ∃ k : ℤ, 2 * (1655 : ℤ) = 2 * p + k * (3 * k - 1) :=
  ⟨5, Or.inr ⟨by norm_num, by decide⟩, -33, by norm_num⟩
private theorem exists_1656 : ∃ p : ℕ, (p = 0 ∨ (p.Prime ∧ Odd p)) ∧ ∃ k : ℤ, 2 * (1656 : ℤ) = 2 * p + k * (3 * k - 1) :=
  ⟨199, Or.inr ⟨by norm_num, by decide⟩, -31, by norm_num⟩
private theorem exists_1657 : ∃ p : ℕ, (p = 0 ∨ (p.Prime ∧ Odd p)) ∧ ∃ k : ℤ, 2 * (1657 : ℤ) = 2 * p + k * (3 * k - 1) :=
  ⟨7, Or.inr ⟨by norm_num, by decide⟩, -33, by norm_num⟩
private theorem exists_1658 : ∃ p : ℕ, (p = 0 ∨ (p.Prime ∧ Odd p)) ∧ ∃ k : ℤ, 2 * (1658 : ℤ) = 2 * p + k * (3 * k - 1) :=
  ⟨293, Or.inr ⟨by norm_num, by decide⟩, -30, by norm_num⟩
private theorem exists_1659 : ∃ p : ℕ, (p = 0 ∨ (p.Prime ∧ Odd p)) ∧ ∃ k : ℤ, 2 * (1659 : ℤ) = 2 * p + k * (3 * k - 1) :=
  ⟨107, Or.inr ⟨by norm_num, by decide⟩, -32, by norm_num⟩
private theorem exists_1660 : ∃ p : ℕ, (p = 0 ∨ (p.Prime ∧ Odd p)) ∧ ∃ k : ℤ, 2 * (1660 : ℤ) = 2 * p + k * (3 * k - 1) :=
  ⟨1109, Or.inr ⟨by norm_num, by decide⟩, -19, by norm_num⟩
private theorem exists_1661 : ∃ p : ℕ, (p = 0 ∨ (p.Prime ∧ Odd p)) ∧ ∃ k : ℤ, 2 * (1661 : ℤ) = 2 * p + k * (3 * k - 1) :=
  ⟨11, Or.inr ⟨by norm_num, by decide⟩, -33, by norm_num⟩
private theorem exists_1662 : ∃ p : ℕ, (p = 0 ∨ (p.Prime ∧ Odd p)) ∧ ∃ k : ℤ, 2 * (1662 : ℤ) = 2 * p + k * (3 * k - 1) :=
  ⟨857, Or.inr ⟨by norm_num, by decide⟩, -23, by norm_num⟩
private theorem exists_1663 : ∃ p : ℕ, (p = 0 ∨ (p.Prime ∧ Odd p)) ∧ ∃ k : ℤ, 2 * (1663 : ℤ) = 2 * p + k * (3 * k - 1) :=
  ⟨13, Or.inr ⟨by norm_num, by decide⟩, -33, by norm_num⟩
private theorem exists_1664 : ∃ p : ℕ, (p = 0 ∨ (p.Prime ∧ Odd p)) ∧ ∃ k : ℤ, 2 * (1664 : ℤ) = 2 * p + k * (3 * k - 1) :=
  ⟨557, Or.inr ⟨by norm_num, by decide⟩, -27, by norm_num⟩
private theorem exists_1665 : ∃ p : ℕ, (p = 0 ∨ (p.Prime ∧ Odd p)) ∧ ∃ k : ℤ, 2 * (1665 : ℤ) = 2 * p + k * (3 * k - 1) :=
  ⟨113, Or.inr ⟨by norm_num, by decide⟩, -32, by norm_num⟩
private theorem exists_1666 : ∃ p : ℕ, (p = 0 ∨ (p.Prime ∧ Odd p)) ∧ ∃ k : ℤ, 2 * (1666 : ℤ) = 2 * p + k * (3 * k - 1) :=
  ⟨929, Or.inr ⟨by norm_num, by decide⟩, -22, by norm_num⟩
private theorem exists_1667 : ∃ p : ℕ, (p = 0 ∨ (p.Prime ∧ Odd p)) ∧ ∃ k : ℤ, 2 * (1667 : ℤ) = 2 * p + k * (3 * k - 1) :=
  ⟨17, Or.inr ⟨by norm_num, by decide⟩, -33, by norm_num⟩
private theorem exists_1668 : ∃ p : ℕ, (p = 0 ∨ (p.Prime ∧ Odd p)) ∧ ∃ k : ℤ, 2 * (1668 : ℤ) = 2 * p + k * (3 * k - 1) :=
  ⟨211, Or.inr ⟨by norm_num, by decide⟩, -31, by norm_num⟩
private theorem exists_1669 : ∃ p : ℕ, (p = 0 ∨ (p.Prime ∧ Odd p)) ∧ ∃ k : ℤ, 2 * (1669 : ℤ) = 2 * p + k * (3 * k - 1) :=
  ⟨19, Or.inr ⟨by norm_num, by decide⟩, -33, by norm_num⟩
private theorem exists_1670 : ∃ p : ℕ, (p = 0 ∨ (p.Prime ∧ Odd p)) ∧ ∃ k : ℤ, 2 * (1670 : ℤ) = 2 * p + k * (3 * k - 1) :=
  ⟨563, Or.inr ⟨by norm_num, by decide⟩, -27, by norm_num⟩

private theorem block_1521_1545 (n : ℕ) (hlo : 1521 ≤ n) (hhi : n ≤ 1545) :
    ∃ p : ℕ, (p = 0 ∨ (p.Prime ∧ Odd p)) ∧ ∃ k : ℤ, 2 * (n : ℤ) = 2 * p + k * (3 * k - 1) := by
  interval_cases n
  · exact exists_1521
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
private theorem block_1546_1570 (n : ℕ) (hlo : 1546 ≤ n) (hhi : n ≤ 1570) :
    ∃ p : ℕ, (p = 0 ∨ (p.Prime ∧ Odd p)) ∧ ∃ k : ℤ, 2 * (n : ℤ) = 2 * p + k * (3 * k - 1) := by
  interval_cases n
  · exact exists_1546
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
private theorem block_1571_1595 (n : ℕ) (hlo : 1571 ≤ n) (hhi : n ≤ 1595) :
    ∃ p : ℕ, (p = 0 ∨ (p.Prime ∧ Odd p)) ∧ ∃ k : ℤ, 2 * (n : ℤ) = 2 * p + k * (3 * k - 1) := by
  interval_cases n
  · exact exists_1571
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
private theorem block_1596_1620 (n : ℕ) (hlo : 1596 ≤ n) (hhi : n ≤ 1620) :
    ∃ p : ℕ, (p = 0 ∨ (p.Prime ∧ Odd p)) ∧ ∃ k : ℤ, 2 * (n : ℤ) = 2 * p + k * (3 * k - 1) := by
  interval_cases n
  · exact exists_1596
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
private theorem block_1621_1645 (n : ℕ) (hlo : 1621 ≤ n) (hhi : n ≤ 1645) :
    ∃ p : ℕ, (p = 0 ∨ (p.Prime ∧ Odd p)) ∧ ∃ k : ℤ, 2 * (n : ℤ) = 2 * p + k * (3 * k - 1) := by
  interval_cases n
  · exact exists_1621
  · exact exists_1622
  · exact exists_1623
  · exact exists_1624
  · exact exists_1625
  · exact exists_1626
  · exact exists_1627
  · exact exists_1628
  · exact exists_1629
  · exact exists_1630
  · exact exists_1631
  · exact exists_1632
  · exact exists_1633
  · exact exists_1634
  · exact exists_1635
  · exact exists_1636
  · exact exists_1637
  · exact exists_1638
  · exact exists_1639
  · exact exists_1640
  · exact exists_1641
  · exact exists_1642
  · exact exists_1643
  · exact exists_1644
  · exact exists_1645
private theorem block_1646_1670 (n : ℕ) (hlo : 1646 ≤ n) (hhi : n ≤ 1670) :
    ∃ p : ℕ, (p = 0 ∨ (p.Prime ∧ Odd p)) ∧ ∃ k : ℤ, 2 * (n : ℤ) = 2 * p + k * (3 * k - 1) := by
  interval_cases n
  · exact exists_1646
  · exact exists_1647
  · exact exists_1648
  · exact exists_1649
  · exact exists_1650
  · exact exists_1651
  · exact exists_1652
  · exact exists_1653
  · exact exists_1654
  · exact exists_1655
  · exact exists_1656
  · exact exists_1657
  · exact exists_1658
  · exact exists_1659
  · exact exists_1660
  · exact exists_1661
  · exact exists_1662
  · exact exists_1663
  · exact exists_1664
  · exact exists_1665
  · exact exists_1666
  · exact exists_1667
  · exact exists_1668
  · exact exists_1669
  · exact exists_1670

private theorem of_range (n : ℕ) (hlo : 1521 ≤ n) (hN : n ≤ 1670) :
    ∃ p : ℕ, (p = 0 ∨ (p.Prime ∧ Odd p)) ∧ ∃ k : ℤ, 2 * (n : ℤ) = 2 * p + k * (3 * k - 1) := by
  rcases Nat.lt_or_ge n 1546 with h1546 | h1546
  · exact block_1521_1545 n hlo (Nat.lt_succ_iff.mp h1546)
  rcases Nat.lt_or_ge n 1571 with h1571 | h1571
  · exact block_1546_1570 n h1546 (Nat.lt_succ_iff.mp h1571)
  rcases Nat.lt_or_ge n 1596 with h1596 | h1596
  · exact block_1571_1595 n h1571 (Nat.lt_succ_iff.mp h1596)
  rcases Nat.lt_or_ge n 1621 with h1621 | h1621
  · exact block_1596_1620 n h1596 (Nat.lt_succ_iff.mp h1621)
  rcases Nat.lt_or_ge n 1646 with h1646 | h1646
  · exact block_1621_1645 n h1621 (Nat.lt_succ_iff.mp h1646)
  exact block_1646_1670 n h1646 hN

def H1 : Prop := ∀ n : ℕ, 1520 < n → n ≤ 1670 → ∃ p : ℕ, (p = 0 ∨ (p.Prime ∧ Odd p)) ∧ ∃ k : ℤ, 2 * (n : ℤ) = 2 * p + k * (3 * k - 1)

def H2 : Prop := ∀ n : ℕ, 1670 < n → ∃ p : ℕ, (p = 0 ∨ (p.Prime ∧ Odd p)) ∧ ∃ k : ℤ, 2 * (n : ℤ) = 2 * p + k * (3 * k - 1)

theorem H1_holds : H1 := by
  intro n hlo hhi
  have hl : 1521 ≤ n := by omega
  exact of_range n hl hhi

theorem main : H1 → H2 → OMA.R_oeis_a256119_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 n hlo
  by_cases hle : n ≤ 1670
  · exact h1 n hlo hle
  · exact h2 n (by omega)

end OMA.R_oeis_a256119_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

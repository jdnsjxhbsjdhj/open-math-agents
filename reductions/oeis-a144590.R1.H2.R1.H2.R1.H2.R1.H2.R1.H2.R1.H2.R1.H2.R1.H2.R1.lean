import OMAReductions.R_oeis_a144590_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
import Mathlib

/-! Threshold split for H2 of oeis-a144590.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1 at p = 1750 (cases in [1601, 1750]). -/

namespace OMA.R_oeis_a144590_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

private theorem exists_1601 (hp : Nat.Prime 1601) (h1 : ¬ (1601 - 2).Prime) (h2 : ¬ (1601 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 1601 :=
  ⟨1571, 5, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1602 (hp : Nat.Prime 1602) (h1 : ¬ (1602 - 2).Prime) (h2 : ¬ (1602 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 1602 :=
  by exact absurd hp (by norm_num)
private theorem exists_1603 (hp : Nat.Prime 1603) (h1 : ¬ (1603 - 2).Prime) (h2 : ¬ (1603 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 1603 :=
  by exact absurd hp (by norm_num)
private theorem exists_1604 (hp : Nat.Prime 1604) (h1 : ¬ (1604 - 2).Prime) (h2 : ¬ (1604 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 1604 :=
  by exact absurd hp (by norm_num)
private theorem exists_1605 (hp : Nat.Prime 1605) (h1 : ¬ (1605 - 2).Prime) (h2 : ¬ (1605 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 1605 :=
  by exact absurd hp (by norm_num)
private theorem exists_1606 (hp : Nat.Prime 1606) (h1 : ¬ (1606 - 2).Prime) (h2 : ¬ (1606 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 1606 :=
  by exact absurd hp (by norm_num)
private theorem exists_1607 (hp : Nat.Prime 1607) (h1 : ¬ (1607 - 2).Prime) (h2 : ¬ (1607 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 1607 :=
  by exact absurd (by norm_num : Nat.Prime 1601) h2
private theorem exists_1608 (hp : Nat.Prime 1608) (h1 : ¬ (1608 - 2).Prime) (h2 : ¬ (1608 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 1608 :=
  by exact absurd hp (by norm_num)
private theorem exists_1609 (hp : Nat.Prime 1609) (h1 : ¬ (1609 - 2).Prime) (h2 : ¬ (1609 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 1609 :=
  by exact absurd (by norm_num : Nat.Prime 1607) h1
private theorem exists_1610 (hp : Nat.Prime 1610) (h1 : ¬ (1610 - 2).Prime) (h2 : ¬ (1610 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 1610 :=
  by exact absurd hp (by norm_num)
private theorem exists_1611 (hp : Nat.Prime 1611) (h1 : ¬ (1611 - 2).Prime) (h2 : ¬ (1611 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 1611 :=
  by exact absurd hp (by norm_num)
private theorem exists_1612 (hp : Nat.Prime 1612) (h1 : ¬ (1612 - 2).Prime) (h2 : ¬ (1612 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 1612 :=
  by exact absurd hp (by norm_num)
private theorem exists_1613 (hp : Nat.Prime 1613) (h1 : ¬ (1613 - 2).Prime) (h2 : ¬ (1613 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 1613 :=
  by exact absurd (by norm_num : Nat.Prime 1607) h2
private theorem exists_1614 (hp : Nat.Prime 1614) (h1 : ¬ (1614 - 2).Prime) (h2 : ¬ (1614 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 1614 :=
  by exact absurd hp (by norm_num)
private theorem exists_1615 (hp : Nat.Prime 1615) (h1 : ¬ (1615 - 2).Prime) (h2 : ¬ (1615 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 1615 :=
  by exact absurd hp (by norm_num)
private theorem exists_1616 (hp : Nat.Prime 1616) (h1 : ¬ (1616 - 2).Prime) (h2 : ¬ (1616 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 1616 :=
  by exact absurd hp (by norm_num)
private theorem exists_1617 (hp : Nat.Prime 1617) (h1 : ¬ (1617 - 2).Prime) (h2 : ¬ (1617 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 1617 :=
  by exact absurd hp (by norm_num)
private theorem exists_1618 (hp : Nat.Prime 1618) (h1 : ¬ (1618 - 2).Prime) (h2 : ¬ (1618 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 1618 :=
  by exact absurd hp (by norm_num)
private theorem exists_1619 (hp : Nat.Prime 1619) (h1 : ¬ (1619 - 2).Prime) (h2 : ¬ (1619 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 1619 :=
  by exact absurd (by norm_num : Nat.Prime 1613) h2
private theorem exists_1620 (hp : Nat.Prime 1620) (h1 : ¬ (1620 - 2).Prime) (h2 : ¬ (1620 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 1620 :=
  by exact absurd hp (by norm_num)
private theorem exists_1621 (hp : Nat.Prime 1621) (h1 : ¬ (1621 - 2).Prime) (h2 : ¬ (1621 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 1621 :=
  by exact absurd (by norm_num : Nat.Prime 1619) h1
private theorem exists_1622 (hp : Nat.Prime 1622) (h1 : ¬ (1622 - 2).Prime) (h2 : ¬ (1622 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 1622 :=
  by exact absurd hp (by norm_num)
private theorem exists_1623 (hp : Nat.Prime 1623) (h1 : ¬ (1623 - 2).Prime) (h2 : ¬ (1623 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 1623 :=
  by exact absurd hp (by norm_num)
private theorem exists_1624 (hp : Nat.Prime 1624) (h1 : ¬ (1624 - 2).Prime) (h2 : ¬ (1624 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 1624 :=
  by exact absurd hp (by norm_num)
private theorem exists_1625 (hp : Nat.Prime 1625) (h1 : ¬ (1625 - 2).Prime) (h2 : ¬ (1625 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 1625 :=
  by exact absurd hp (by norm_num)
private theorem exists_1626 (hp : Nat.Prime 1626) (h1 : ¬ (1626 - 2).Prime) (h2 : ¬ (1626 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 1626 :=
  by exact absurd hp (by norm_num)
private theorem exists_1627 (hp : Nat.Prime 1627) (h1 : ¬ (1627 - 2).Prime) (h2 : ¬ (1627 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 1627 :=
  by exact absurd (by norm_num : Nat.Prime 1621) h2
private theorem exists_1628 (hp : Nat.Prime 1628) (h1 : ¬ (1628 - 2).Prime) (h2 : ¬ (1628 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 1628 :=
  by exact absurd hp (by norm_num)
private theorem exists_1629 (hp : Nat.Prime 1629) (h1 : ¬ (1629 - 2).Prime) (h2 : ¬ (1629 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 1629 :=
  by exact absurd hp (by norm_num)
private theorem exists_1630 (hp : Nat.Prime 1630) (h1 : ¬ (1630 - 2).Prime) (h2 : ¬ (1630 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 1630 :=
  by exact absurd hp (by norm_num)
private theorem exists_1631 (hp : Nat.Prime 1631) (h1 : ¬ (1631 - 2).Prime) (h2 : ¬ (1631 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 1631 :=
  by exact absurd hp (by norm_num)
private theorem exists_1632 (hp : Nat.Prime 1632) (h1 : ¬ (1632 - 2).Prime) (h2 : ¬ (1632 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 1632 :=
  by exact absurd hp (by norm_num)
private theorem exists_1633 (hp : Nat.Prime 1633) (h1 : ¬ (1633 - 2).Prime) (h2 : ¬ (1633 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 1633 :=
  by exact absurd hp (by norm_num)
private theorem exists_1634 (hp : Nat.Prime 1634) (h1 : ¬ (1634 - 2).Prime) (h2 : ¬ (1634 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 1634 :=
  by exact absurd hp (by norm_num)
private theorem exists_1635 (hp : Nat.Prime 1635) (h1 : ¬ (1635 - 2).Prime) (h2 : ¬ (1635 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 1635 :=
  by exact absurd hp (by norm_num)
private theorem exists_1636 (hp : Nat.Prime 1636) (h1 : ¬ (1636 - 2).Prime) (h2 : ¬ (1636 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 1636 :=
  by exact absurd hp (by norm_num)
private theorem exists_1637 (hp : Nat.Prime 1637) (h1 : ¬ (1637 - 2).Prime) (h2 : ¬ (1637 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 1637 :=
  ⟨1607, 5, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1638 (hp : Nat.Prime 1638) (h1 : ¬ (1638 - 2).Prime) (h2 : ¬ (1638 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 1638 :=
  by exact absurd hp (by norm_num)
private theorem exists_1639 (hp : Nat.Prime 1639) (h1 : ¬ (1639 - 2).Prime) (h2 : ¬ (1639 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 1639 :=
  by exact absurd hp (by norm_num)
private theorem exists_1640 (hp : Nat.Prime 1640) (h1 : ¬ (1640 - 2).Prime) (h2 : ¬ (1640 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 1640 :=
  by exact absurd hp (by norm_num)
private theorem exists_1641 (hp : Nat.Prime 1641) (h1 : ¬ (1641 - 2).Prime) (h2 : ¬ (1641 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 1641 :=
  by exact absurd hp (by norm_num)
private theorem exists_1642 (hp : Nat.Prime 1642) (h1 : ¬ (1642 - 2).Prime) (h2 : ¬ (1642 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 1642 :=
  by exact absurd hp (by norm_num)
private theorem exists_1643 (hp : Nat.Prime 1643) (h1 : ¬ (1643 - 2).Prime) (h2 : ¬ (1643 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 1643 :=
  by exact absurd hp (by norm_num)
private theorem exists_1644 (hp : Nat.Prime 1644) (h1 : ¬ (1644 - 2).Prime) (h2 : ¬ (1644 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 1644 :=
  by exact absurd hp (by norm_num)
private theorem exists_1645 (hp : Nat.Prime 1645) (h1 : ¬ (1645 - 2).Prime) (h2 : ¬ (1645 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 1645 :=
  by exact absurd hp (by norm_num)
private theorem exists_1646 (hp : Nat.Prime 1646) (h1 : ¬ (1646 - 2).Prime) (h2 : ¬ (1646 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 1646 :=
  by exact absurd hp (by norm_num)
private theorem exists_1647 (hp : Nat.Prime 1647) (h1 : ¬ (1647 - 2).Prime) (h2 : ¬ (1647 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 1647 :=
  by exact absurd hp (by norm_num)
private theorem exists_1648 (hp : Nat.Prime 1648) (h1 : ¬ (1648 - 2).Prime) (h2 : ¬ (1648 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 1648 :=
  by exact absurd hp (by norm_num)
private theorem exists_1649 (hp : Nat.Prime 1649) (h1 : ¬ (1649 - 2).Prime) (h2 : ¬ (1649 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 1649 :=
  by exact absurd hp (by norm_num)
private theorem exists_1650 (hp : Nat.Prime 1650) (h1 : ¬ (1650 - 2).Prime) (h2 : ¬ (1650 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 1650 :=
  by exact absurd hp (by norm_num)
private theorem exists_1651 (hp : Nat.Prime 1651) (h1 : ¬ (1651 - 2).Prime) (h2 : ¬ (1651 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 1651 :=
  by exact absurd hp (by norm_num)
private theorem exists_1652 (hp : Nat.Prime 1652) (h1 : ¬ (1652 - 2).Prime) (h2 : ¬ (1652 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 1652 :=
  by exact absurd hp (by norm_num)
private theorem exists_1653 (hp : Nat.Prime 1653) (h1 : ¬ (1653 - 2).Prime) (h2 : ¬ (1653 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 1653 :=
  by exact absurd hp (by norm_num)
private theorem exists_1654 (hp : Nat.Prime 1654) (h1 : ¬ (1654 - 2).Prime) (h2 : ¬ (1654 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 1654 :=
  by exact absurd hp (by norm_num)
private theorem exists_1655 (hp : Nat.Prime 1655) (h1 : ¬ (1655 - 2).Prime) (h2 : ¬ (1655 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 1655 :=
  by exact absurd hp (by norm_num)
private theorem exists_1656 (hp : Nat.Prime 1656) (h1 : ¬ (1656 - 2).Prime) (h2 : ¬ (1656 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 1656 :=
  by exact absurd hp (by norm_num)
private theorem exists_1657 (hp : Nat.Prime 1657) (h1 : ¬ (1657 - 2).Prime) (h2 : ¬ (1657 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 1657 :=
  ⟨1637, 4, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1658 (hp : Nat.Prime 1658) (h1 : ¬ (1658 - 2).Prime) (h2 : ¬ (1658 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 1658 :=
  by exact absurd hp (by norm_num)
private theorem exists_1659 (hp : Nat.Prime 1659) (h1 : ¬ (1659 - 2).Prime) (h2 : ¬ (1659 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 1659 :=
  by exact absurd hp (by norm_num)
private theorem exists_1660 (hp : Nat.Prime 1660) (h1 : ¬ (1660 - 2).Prime) (h2 : ¬ (1660 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 1660 :=
  by exact absurd hp (by norm_num)
private theorem exists_1661 (hp : Nat.Prime 1661) (h1 : ¬ (1661 - 2).Prime) (h2 : ¬ (1661 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 1661 :=
  by exact absurd hp (by norm_num)
private theorem exists_1662 (hp : Nat.Prime 1662) (h1 : ¬ (1662 - 2).Prime) (h2 : ¬ (1662 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 1662 :=
  by exact absurd hp (by norm_num)
private theorem exists_1663 (hp : Nat.Prime 1663) (h1 : ¬ (1663 - 2).Prime) (h2 : ¬ (1663 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 1663 :=
  by exact absurd (by norm_num : Nat.Prime 1657) h2
private theorem exists_1664 (hp : Nat.Prime 1664) (h1 : ¬ (1664 - 2).Prime) (h2 : ¬ (1664 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 1664 :=
  by exact absurd hp (by norm_num)
private theorem exists_1665 (hp : Nat.Prime 1665) (h1 : ¬ (1665 - 2).Prime) (h2 : ¬ (1665 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 1665 :=
  by exact absurd hp (by norm_num)
private theorem exists_1666 (hp : Nat.Prime 1666) (h1 : ¬ (1666 - 2).Prime) (h2 : ¬ (1666 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 1666 :=
  by exact absurd hp (by norm_num)
private theorem exists_1667 (hp : Nat.Prime 1667) (h1 : ¬ (1667 - 2).Prime) (h2 : ¬ (1667 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 1667 :=
  ⟨1637, 5, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1668 (hp : Nat.Prime 1668) (h1 : ¬ (1668 - 2).Prime) (h2 : ¬ (1668 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 1668 :=
  by exact absurd hp (by norm_num)
private theorem exists_1669 (hp : Nat.Prime 1669) (h1 : ¬ (1669 - 2).Prime) (h2 : ¬ (1669 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 1669 :=
  by exact absurd (by norm_num : Nat.Prime 1667) h1
private theorem exists_1670 (hp : Nat.Prime 1670) (h1 : ¬ (1670 - 2).Prime) (h2 : ¬ (1670 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 1670 :=
  by exact absurd hp (by norm_num)
private theorem exists_1671 (hp : Nat.Prime 1671) (h1 : ¬ (1671 - 2).Prime) (h2 : ¬ (1671 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 1671 :=
  by exact absurd hp (by norm_num)
private theorem exists_1672 (hp : Nat.Prime 1672) (h1 : ¬ (1672 - 2).Prime) (h2 : ¬ (1672 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 1672 :=
  by exact absurd hp (by norm_num)
private theorem exists_1673 (hp : Nat.Prime 1673) (h1 : ¬ (1673 - 2).Prime) (h2 : ¬ (1673 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 1673 :=
  by exact absurd hp (by norm_num)
private theorem exists_1674 (hp : Nat.Prime 1674) (h1 : ¬ (1674 - 2).Prime) (h2 : ¬ (1674 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 1674 :=
  by exact absurd hp (by norm_num)
private theorem exists_1675 (hp : Nat.Prime 1675) (h1 : ¬ (1675 - 2).Prime) (h2 : ¬ (1675 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 1675 :=
  by exact absurd hp (by norm_num)
private theorem exists_1676 (hp : Nat.Prime 1676) (h1 : ¬ (1676 - 2).Prime) (h2 : ¬ (1676 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 1676 :=
  by exact absurd hp (by norm_num)
private theorem exists_1677 (hp : Nat.Prime 1677) (h1 : ¬ (1677 - 2).Prime) (h2 : ¬ (1677 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 1677 :=
  by exact absurd hp (by norm_num)
private theorem exists_1678 (hp : Nat.Prime 1678) (h1 : ¬ (1678 - 2).Prime) (h2 : ¬ (1678 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 1678 :=
  by exact absurd hp (by norm_num)
private theorem exists_1679 (hp : Nat.Prime 1679) (h1 : ¬ (1679 - 2).Prime) (h2 : ¬ (1679 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 1679 :=
  by exact absurd hp (by norm_num)
private theorem exists_1680 (hp : Nat.Prime 1680) (h1 : ¬ (1680 - 2).Prime) (h2 : ¬ (1680 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 1680 :=
  by exact absurd hp (by norm_num)
private theorem exists_1681 (hp : Nat.Prime 1681) (h1 : ¬ (1681 - 2).Prime) (h2 : ¬ (1681 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 1681 :=
  by exact absurd hp (by norm_num)
private theorem exists_1682 (hp : Nat.Prime 1682) (h1 : ¬ (1682 - 2).Prime) (h2 : ¬ (1682 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 1682 :=
  by exact absurd hp (by norm_num)
private theorem exists_1683 (hp : Nat.Prime 1683) (h1 : ¬ (1683 - 2).Prime) (h2 : ¬ (1683 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 1683 :=
  by exact absurd hp (by norm_num)
private theorem exists_1684 (hp : Nat.Prime 1684) (h1 : ¬ (1684 - 2).Prime) (h2 : ¬ (1684 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 1684 :=
  by exact absurd hp (by norm_num)
private theorem exists_1685 (hp : Nat.Prime 1685) (h1 : ¬ (1685 - 2).Prime) (h2 : ¬ (1685 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 1685 :=
  by exact absurd hp (by norm_num)
private theorem exists_1686 (hp : Nat.Prime 1686) (h1 : ¬ (1686 - 2).Prime) (h2 : ¬ (1686 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 1686 :=
  by exact absurd hp (by norm_num)
private theorem exists_1687 (hp : Nat.Prime 1687) (h1 : ¬ (1687 - 2).Prime) (h2 : ¬ (1687 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 1687 :=
  by exact absurd hp (by norm_num)
private theorem exists_1688 (hp : Nat.Prime 1688) (h1 : ¬ (1688 - 2).Prime) (h2 : ¬ (1688 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 1688 :=
  by exact absurd hp (by norm_num)
private theorem exists_1689 (hp : Nat.Prime 1689) (h1 : ¬ (1689 - 2).Prime) (h2 : ¬ (1689 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 1689 :=
  by exact absurd hp (by norm_num)
private theorem exists_1690 (hp : Nat.Prime 1690) (h1 : ¬ (1690 - 2).Prime) (h2 : ¬ (1690 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 1690 :=
  by exact absurd hp (by norm_num)
private theorem exists_1691 (hp : Nat.Prime 1691) (h1 : ¬ (1691 - 2).Prime) (h2 : ¬ (1691 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 1691 :=
  by exact absurd hp (by norm_num)
private theorem exists_1692 (hp : Nat.Prime 1692) (h1 : ¬ (1692 - 2).Prime) (h2 : ¬ (1692 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 1692 :=
  by exact absurd hp (by norm_num)
private theorem exists_1693 (hp : Nat.Prime 1693) (h1 : ¬ (1693 - 2).Prime) (h2 : ¬ (1693 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 1693 :=
  ⟨1663, 5, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1694 (hp : Nat.Prime 1694) (h1 : ¬ (1694 - 2).Prime) (h2 : ¬ (1694 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 1694 :=
  by exact absurd hp (by norm_num)
private theorem exists_1695 (hp : Nat.Prime 1695) (h1 : ¬ (1695 - 2).Prime) (h2 : ¬ (1695 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 1695 :=
  by exact absurd hp (by norm_num)
private theorem exists_1696 (hp : Nat.Prime 1696) (h1 : ¬ (1696 - 2).Prime) (h2 : ¬ (1696 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 1696 :=
  by exact absurd hp (by norm_num)
private theorem exists_1697 (hp : Nat.Prime 1697) (h1 : ¬ (1697 - 2).Prime) (h2 : ¬ (1697 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 1697 :=
  ⟨1667, 5, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1698 (hp : Nat.Prime 1698) (h1 : ¬ (1698 - 2).Prime) (h2 : ¬ (1698 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 1698 :=
  by exact absurd hp (by norm_num)
private theorem exists_1699 (hp : Nat.Prime 1699) (h1 : ¬ (1699 - 2).Prime) (h2 : ¬ (1699 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 1699 :=
  by exact absurd (by norm_num : Nat.Prime 1697) h1
private theorem exists_1700 (hp : Nat.Prime 1700) (h1 : ¬ (1700 - 2).Prime) (h2 : ¬ (1700 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 1700 :=
  by exact absurd hp (by norm_num)
private theorem exists_1701 (hp : Nat.Prime 1701) (h1 : ¬ (1701 - 2).Prime) (h2 : ¬ (1701 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 1701 :=
  by exact absurd hp (by norm_num)
private theorem exists_1702 (hp : Nat.Prime 1702) (h1 : ¬ (1702 - 2).Prime) (h2 : ¬ (1702 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 1702 :=
  by exact absurd hp (by norm_num)
private theorem exists_1703 (hp : Nat.Prime 1703) (h1 : ¬ (1703 - 2).Prime) (h2 : ¬ (1703 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 1703 :=
  by exact absurd hp (by norm_num)
private theorem exists_1704 (hp : Nat.Prime 1704) (h1 : ¬ (1704 - 2).Prime) (h2 : ¬ (1704 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 1704 :=
  by exact absurd hp (by norm_num)
private theorem exists_1705 (hp : Nat.Prime 1705) (h1 : ¬ (1705 - 2).Prime) (h2 : ¬ (1705 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 1705 :=
  by exact absurd hp (by norm_num)
private theorem exists_1706 (hp : Nat.Prime 1706) (h1 : ¬ (1706 - 2).Prime) (h2 : ¬ (1706 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 1706 :=
  by exact absurd hp (by norm_num)
private theorem exists_1707 (hp : Nat.Prime 1707) (h1 : ¬ (1707 - 2).Prime) (h2 : ¬ (1707 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 1707 :=
  by exact absurd hp (by norm_num)
private theorem exists_1708 (hp : Nat.Prime 1708) (h1 : ¬ (1708 - 2).Prime) (h2 : ¬ (1708 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 1708 :=
  by exact absurd hp (by norm_num)
private theorem exists_1709 (hp : Nat.Prime 1709) (h1 : ¬ (1709 - 2).Prime) (h2 : ¬ (1709 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 1709 :=
  ⟨1697, 3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1710 (hp : Nat.Prime 1710) (h1 : ¬ (1710 - 2).Prime) (h2 : ¬ (1710 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 1710 :=
  by exact absurd hp (by norm_num)
private theorem exists_1711 (hp : Nat.Prime 1711) (h1 : ¬ (1711 - 2).Prime) (h2 : ¬ (1711 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 1711 :=
  by exact absurd hp (by norm_num)
private theorem exists_1712 (hp : Nat.Prime 1712) (h1 : ¬ (1712 - 2).Prime) (h2 : ¬ (1712 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 1712 :=
  by exact absurd hp (by norm_num)
private theorem exists_1713 (hp : Nat.Prime 1713) (h1 : ¬ (1713 - 2).Prime) (h2 : ¬ (1713 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 1713 :=
  by exact absurd hp (by norm_num)
private theorem exists_1714 (hp : Nat.Prime 1714) (h1 : ¬ (1714 - 2).Prime) (h2 : ¬ (1714 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 1714 :=
  by exact absurd hp (by norm_num)
private theorem exists_1715 (hp : Nat.Prime 1715) (h1 : ¬ (1715 - 2).Prime) (h2 : ¬ (1715 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 1715 :=
  by exact absurd hp (by norm_num)
private theorem exists_1716 (hp : Nat.Prime 1716) (h1 : ¬ (1716 - 2).Prime) (h2 : ¬ (1716 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 1716 :=
  by exact absurd hp (by norm_num)
private theorem exists_1717 (hp : Nat.Prime 1717) (h1 : ¬ (1717 - 2).Prime) (h2 : ¬ (1717 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 1717 :=
  by exact absurd hp (by norm_num)
private theorem exists_1718 (hp : Nat.Prime 1718) (h1 : ¬ (1718 - 2).Prime) (h2 : ¬ (1718 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 1718 :=
  by exact absurd hp (by norm_num)
private theorem exists_1719 (hp : Nat.Prime 1719) (h1 : ¬ (1719 - 2).Prime) (h2 : ¬ (1719 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 1719 :=
  by exact absurd hp (by norm_num)
private theorem exists_1720 (hp : Nat.Prime 1720) (h1 : ¬ (1720 - 2).Prime) (h2 : ¬ (1720 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 1720 :=
  by exact absurd hp (by norm_num)
private theorem exists_1721 (hp : Nat.Prime 1721) (h1 : ¬ (1721 - 2).Prime) (h2 : ¬ (1721 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 1721 :=
  ⟨1709, 3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1722 (hp : Nat.Prime 1722) (h1 : ¬ (1722 - 2).Prime) (h2 : ¬ (1722 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 1722 :=
  by exact absurd hp (by norm_num)
private theorem exists_1723 (hp : Nat.Prime 1723) (h1 : ¬ (1723 - 2).Prime) (h2 : ¬ (1723 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 1723 :=
  by exact absurd (by norm_num : Nat.Prime 1721) h1
private theorem exists_1724 (hp : Nat.Prime 1724) (h1 : ¬ (1724 - 2).Prime) (h2 : ¬ (1724 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 1724 :=
  by exact absurd hp (by norm_num)
private theorem exists_1725 (hp : Nat.Prime 1725) (h1 : ¬ (1725 - 2).Prime) (h2 : ¬ (1725 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 1725 :=
  by exact absurd hp (by norm_num)
private theorem exists_1726 (hp : Nat.Prime 1726) (h1 : ¬ (1726 - 2).Prime) (h2 : ¬ (1726 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 1726 :=
  by exact absurd hp (by norm_num)
private theorem exists_1727 (hp : Nat.Prime 1727) (h1 : ¬ (1727 - 2).Prime) (h2 : ¬ (1727 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 1727 :=
  by exact absurd hp (by norm_num)
private theorem exists_1728 (hp : Nat.Prime 1728) (h1 : ¬ (1728 - 2).Prime) (h2 : ¬ (1728 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 1728 :=
  by exact absurd hp (by norm_num)
private theorem exists_1729 (hp : Nat.Prime 1729) (h1 : ¬ (1729 - 2).Prime) (h2 : ¬ (1729 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 1729 :=
  by exact absurd hp (by norm_num)
private theorem exists_1730 (hp : Nat.Prime 1730) (h1 : ¬ (1730 - 2).Prime) (h2 : ¬ (1730 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 1730 :=
  by exact absurd hp (by norm_num)
private theorem exists_1731 (hp : Nat.Prime 1731) (h1 : ¬ (1731 - 2).Prime) (h2 : ¬ (1731 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 1731 :=
  by exact absurd hp (by norm_num)
private theorem exists_1732 (hp : Nat.Prime 1732) (h1 : ¬ (1732 - 2).Prime) (h2 : ¬ (1732 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 1732 :=
  by exact absurd hp (by norm_num)
private theorem exists_1733 (hp : Nat.Prime 1733) (h1 : ¬ (1733 - 2).Prime) (h2 : ¬ (1733 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 1733 :=
  ⟨1721, 3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1734 (hp : Nat.Prime 1734) (h1 : ¬ (1734 - 2).Prime) (h2 : ¬ (1734 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 1734 :=
  by exact absurd hp (by norm_num)
private theorem exists_1735 (hp : Nat.Prime 1735) (h1 : ¬ (1735 - 2).Prime) (h2 : ¬ (1735 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 1735 :=
  by exact absurd hp (by norm_num)
private theorem exists_1736 (hp : Nat.Prime 1736) (h1 : ¬ (1736 - 2).Prime) (h2 : ¬ (1736 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 1736 :=
  by exact absurd hp (by norm_num)
private theorem exists_1737 (hp : Nat.Prime 1737) (h1 : ¬ (1737 - 2).Prime) (h2 : ¬ (1737 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 1737 :=
  by exact absurd hp (by norm_num)
private theorem exists_1738 (hp : Nat.Prime 1738) (h1 : ¬ (1738 - 2).Prime) (h2 : ¬ (1738 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 1738 :=
  by exact absurd hp (by norm_num)
private theorem exists_1739 (hp : Nat.Prime 1739) (h1 : ¬ (1739 - 2).Prime) (h2 : ¬ (1739 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 1739 :=
  by exact absurd hp (by norm_num)
private theorem exists_1740 (hp : Nat.Prime 1740) (h1 : ¬ (1740 - 2).Prime) (h2 : ¬ (1740 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 1740 :=
  by exact absurd hp (by norm_num)
private theorem exists_1741 (hp : Nat.Prime 1741) (h1 : ¬ (1741 - 2).Prime) (h2 : ¬ (1741 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 1741 :=
  ⟨1721, 4, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1742 (hp : Nat.Prime 1742) (h1 : ¬ (1742 - 2).Prime) (h2 : ¬ (1742 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 1742 :=
  by exact absurd hp (by norm_num)
private theorem exists_1743 (hp : Nat.Prime 1743) (h1 : ¬ (1743 - 2).Prime) (h2 : ¬ (1743 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 1743 :=
  by exact absurd hp (by norm_num)
private theorem exists_1744 (hp : Nat.Prime 1744) (h1 : ¬ (1744 - 2).Prime) (h2 : ¬ (1744 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 1744 :=
  by exact absurd hp (by norm_num)
private theorem exists_1745 (hp : Nat.Prime 1745) (h1 : ¬ (1745 - 2).Prime) (h2 : ¬ (1745 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 1745 :=
  by exact absurd hp (by norm_num)
private theorem exists_1746 (hp : Nat.Prime 1746) (h1 : ¬ (1746 - 2).Prime) (h2 : ¬ (1746 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 1746 :=
  by exact absurd hp (by norm_num)
private theorem exists_1747 (hp : Nat.Prime 1747) (h1 : ¬ (1747 - 2).Prime) (h2 : ¬ (1747 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 1747 :=
  by exact absurd (by norm_num : Nat.Prime 1741) h2
private theorem exists_1748 (hp : Nat.Prime 1748) (h1 : ¬ (1748 - 2).Prime) (h2 : ¬ (1748 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 1748 :=
  by exact absurd hp (by norm_num)
private theorem exists_1749 (hp : Nat.Prime 1749) (h1 : ¬ (1749 - 2).Prime) (h2 : ¬ (1749 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 1749 :=
  by exact absurd hp (by norm_num)
private theorem exists_1750 (hp : Nat.Prime 1750) (h1 : ¬ (1750 - 2).Prime) (h2 : ¬ (1750 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 1750 :=
  by exact absurd hp (by norm_num)

private theorem block_1601_1625 (p : ℕ) (hlo : 1601 ≤ p) (hhi : p ≤ 1625) (h0 : p.Prime) (h1 : ¬ (p - 2).Prime) (h2 : ¬ (p - 6).Prime) :
    ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = p := by
  interval_cases p
  · exact exists_1601 h0 h1 h2
  · exact exists_1602 h0 h1 h2
  · exact exists_1603 h0 h1 h2
  · exact exists_1604 h0 h1 h2
  · exact exists_1605 h0 h1 h2
  · exact exists_1606 h0 h1 h2
  · exact exists_1607 h0 h1 h2
  · exact exists_1608 h0 h1 h2
  · exact exists_1609 h0 h1 h2
  · exact exists_1610 h0 h1 h2
  · exact exists_1611 h0 h1 h2
  · exact exists_1612 h0 h1 h2
  · exact exists_1613 h0 h1 h2
  · exact exists_1614 h0 h1 h2
  · exact exists_1615 h0 h1 h2
  · exact exists_1616 h0 h1 h2
  · exact exists_1617 h0 h1 h2
  · exact exists_1618 h0 h1 h2
  · exact exists_1619 h0 h1 h2
  · exact exists_1620 h0 h1 h2
  · exact exists_1621 h0 h1 h2
  · exact exists_1622 h0 h1 h2
  · exact exists_1623 h0 h1 h2
  · exact exists_1624 h0 h1 h2
  · exact exists_1625 h0 h1 h2
private theorem block_1626_1650 (p : ℕ) (hlo : 1626 ≤ p) (hhi : p ≤ 1650) (h0 : p.Prime) (h1 : ¬ (p - 2).Prime) (h2 : ¬ (p - 6).Prime) :
    ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = p := by
  interval_cases p
  · exact exists_1626 h0 h1 h2
  · exact exists_1627 h0 h1 h2
  · exact exists_1628 h0 h1 h2
  · exact exists_1629 h0 h1 h2
  · exact exists_1630 h0 h1 h2
  · exact exists_1631 h0 h1 h2
  · exact exists_1632 h0 h1 h2
  · exact exists_1633 h0 h1 h2
  · exact exists_1634 h0 h1 h2
  · exact exists_1635 h0 h1 h2
  · exact exists_1636 h0 h1 h2
  · exact exists_1637 h0 h1 h2
  · exact exists_1638 h0 h1 h2
  · exact exists_1639 h0 h1 h2
  · exact exists_1640 h0 h1 h2
  · exact exists_1641 h0 h1 h2
  · exact exists_1642 h0 h1 h2
  · exact exists_1643 h0 h1 h2
  · exact exists_1644 h0 h1 h2
  · exact exists_1645 h0 h1 h2
  · exact exists_1646 h0 h1 h2
  · exact exists_1647 h0 h1 h2
  · exact exists_1648 h0 h1 h2
  · exact exists_1649 h0 h1 h2
  · exact exists_1650 h0 h1 h2
private theorem block_1651_1675 (p : ℕ) (hlo : 1651 ≤ p) (hhi : p ≤ 1675) (h0 : p.Prime) (h1 : ¬ (p - 2).Prime) (h2 : ¬ (p - 6).Prime) :
    ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = p := by
  interval_cases p
  · exact exists_1651 h0 h1 h2
  · exact exists_1652 h0 h1 h2
  · exact exists_1653 h0 h1 h2
  · exact exists_1654 h0 h1 h2
  · exact exists_1655 h0 h1 h2
  · exact exists_1656 h0 h1 h2
  · exact exists_1657 h0 h1 h2
  · exact exists_1658 h0 h1 h2
  · exact exists_1659 h0 h1 h2
  · exact exists_1660 h0 h1 h2
  · exact exists_1661 h0 h1 h2
  · exact exists_1662 h0 h1 h2
  · exact exists_1663 h0 h1 h2
  · exact exists_1664 h0 h1 h2
  · exact exists_1665 h0 h1 h2
  · exact exists_1666 h0 h1 h2
  · exact exists_1667 h0 h1 h2
  · exact exists_1668 h0 h1 h2
  · exact exists_1669 h0 h1 h2
  · exact exists_1670 h0 h1 h2
  · exact exists_1671 h0 h1 h2
  · exact exists_1672 h0 h1 h2
  · exact exists_1673 h0 h1 h2
  · exact exists_1674 h0 h1 h2
  · exact exists_1675 h0 h1 h2
private theorem block_1676_1700 (p : ℕ) (hlo : 1676 ≤ p) (hhi : p ≤ 1700) (h0 : p.Prime) (h1 : ¬ (p - 2).Prime) (h2 : ¬ (p - 6).Prime) :
    ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = p := by
  interval_cases p
  · exact exists_1676 h0 h1 h2
  · exact exists_1677 h0 h1 h2
  · exact exists_1678 h0 h1 h2
  · exact exists_1679 h0 h1 h2
  · exact exists_1680 h0 h1 h2
  · exact exists_1681 h0 h1 h2
  · exact exists_1682 h0 h1 h2
  · exact exists_1683 h0 h1 h2
  · exact exists_1684 h0 h1 h2
  · exact exists_1685 h0 h1 h2
  · exact exists_1686 h0 h1 h2
  · exact exists_1687 h0 h1 h2
  · exact exists_1688 h0 h1 h2
  · exact exists_1689 h0 h1 h2
  · exact exists_1690 h0 h1 h2
  · exact exists_1691 h0 h1 h2
  · exact exists_1692 h0 h1 h2
  · exact exists_1693 h0 h1 h2
  · exact exists_1694 h0 h1 h2
  · exact exists_1695 h0 h1 h2
  · exact exists_1696 h0 h1 h2
  · exact exists_1697 h0 h1 h2
  · exact exists_1698 h0 h1 h2
  · exact exists_1699 h0 h1 h2
  · exact exists_1700 h0 h1 h2
private theorem block_1701_1725 (p : ℕ) (hlo : 1701 ≤ p) (hhi : p ≤ 1725) (h0 : p.Prime) (h1 : ¬ (p - 2).Prime) (h2 : ¬ (p - 6).Prime) :
    ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = p := by
  interval_cases p
  · exact exists_1701 h0 h1 h2
  · exact exists_1702 h0 h1 h2
  · exact exists_1703 h0 h1 h2
  · exact exists_1704 h0 h1 h2
  · exact exists_1705 h0 h1 h2
  · exact exists_1706 h0 h1 h2
  · exact exists_1707 h0 h1 h2
  · exact exists_1708 h0 h1 h2
  · exact exists_1709 h0 h1 h2
  · exact exists_1710 h0 h1 h2
  · exact exists_1711 h0 h1 h2
  · exact exists_1712 h0 h1 h2
  · exact exists_1713 h0 h1 h2
  · exact exists_1714 h0 h1 h2
  · exact exists_1715 h0 h1 h2
  · exact exists_1716 h0 h1 h2
  · exact exists_1717 h0 h1 h2
  · exact exists_1718 h0 h1 h2
  · exact exists_1719 h0 h1 h2
  · exact exists_1720 h0 h1 h2
  · exact exists_1721 h0 h1 h2
  · exact exists_1722 h0 h1 h2
  · exact exists_1723 h0 h1 h2
  · exact exists_1724 h0 h1 h2
  · exact exists_1725 h0 h1 h2
private theorem block_1726_1750 (p : ℕ) (hlo : 1726 ≤ p) (hhi : p ≤ 1750) (h0 : p.Prime) (h1 : ¬ (p - 2).Prime) (h2 : ¬ (p - 6).Prime) :
    ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = p := by
  interval_cases p
  · exact exists_1726 h0 h1 h2
  · exact exists_1727 h0 h1 h2
  · exact exists_1728 h0 h1 h2
  · exact exists_1729 h0 h1 h2
  · exact exists_1730 h0 h1 h2
  · exact exists_1731 h0 h1 h2
  · exact exists_1732 h0 h1 h2
  · exact exists_1733 h0 h1 h2
  · exact exists_1734 h0 h1 h2
  · exact exists_1735 h0 h1 h2
  · exact exists_1736 h0 h1 h2
  · exact exists_1737 h0 h1 h2
  · exact exists_1738 h0 h1 h2
  · exact exists_1739 h0 h1 h2
  · exact exists_1740 h0 h1 h2
  · exact exists_1741 h0 h1 h2
  · exact exists_1742 h0 h1 h2
  · exact exists_1743 h0 h1 h2
  · exact exists_1744 h0 h1 h2
  · exact exists_1745 h0 h1 h2
  · exact exists_1746 h0 h1 h2
  · exact exists_1747 h0 h1 h2
  · exact exists_1748 h0 h1 h2
  · exact exists_1749 h0 h1 h2
  · exact exists_1750 h0 h1 h2

private theorem of_range (p : ℕ) (hlo : 1601 ≤ p) (hN : p ≤ 1750) (h0 : p.Prime) (h1 : ¬ (p - 2).Prime) (h2 : ¬ (p - 6).Prime) :
    ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = p := by
  rcases Nat.lt_or_ge p 1626 with h1626 | h1626
  · exact block_1601_1625 p hlo (Nat.lt_succ_iff.mp h1626) h0 h1 h2
  rcases Nat.lt_or_ge p 1651 with h1651 | h1651
  · exact block_1626_1650 p h1626 (Nat.lt_succ_iff.mp h1651) h0 h1 h2
  rcases Nat.lt_or_ge p 1676 with h1676 | h1676
  · exact block_1651_1675 p h1651 (Nat.lt_succ_iff.mp h1676) h0 h1 h2
  rcases Nat.lt_or_ge p 1701 with h1701 | h1701
  · exact block_1676_1700 p h1676 (Nat.lt_succ_iff.mp h1701) h0 h1 h2
  rcases Nat.lt_or_ge p 1726 with h1726 | h1726
  · exact block_1701_1725 p h1701 (Nat.lt_succ_iff.mp h1726) h0 h1 h2
  exact block_1726_1750 p h1726 hN h0 h1 h2

def H1 : Prop := ∀ p : ℕ, 1600 < p → p ≤ 1750 → p.Prime → ¬ (p - 2).Prime → ¬ (p - 6).Prime → ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = p

def H2 : Prop := ∀ p : ℕ, 1750 < p → p.Prime → ¬ (p - 2).Prime → ¬ (p - 6).Prime → ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = p

theorem H1_holds : H1 := by
  intro p hlo hhi h0 h1 h2
  have hl : 1601 ≤ p := by omega
  exact of_range p hl hhi h0 h1 h2

theorem main : H1 → H2 → OMA.R_oeis_a144590_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 p hlo a0 a1 a2
  by_cases hle : p ≤ 1750
  · exact h1 p hlo hle a0 a1 a2
  · exact h2 p (by omega) a0 a1 a2

end OMA.R_oeis_a144590_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

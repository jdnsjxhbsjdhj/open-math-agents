import OMAReductions.R_oeis_a230254_R1_H2_R1_H2_R1_H2_R1_H2_R1
import Mathlib

/-! Threshold split for H2 of oeis-a230254.R1.H2.R1.H2.R1.H2.R1.H2.R1 at n = 1750 (cases in [1601, 1750]). -/

namespace OMA.R_oeis_a230254_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

private theorem exists_1601 : ∃ p q : ℕ, p + q = 1601 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) :=
  ⟨5, 1596, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1602 : ∃ p q : ℕ, p + q = 1602 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) :=
  ⟨11, 1591, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1603 : ∃ p q : ℕ, p + q = 1603 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) :=
  ⟨13, 1590, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1604 : ∃ p q : ℕ, p + q = 1604 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) :=
  ⟨3, 1601, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1605 : ∃ p q : ℕ, p + q = 1605 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) :=
  ⟨5, 1600, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1606 : ∃ p q : ℕ, p + q = 1606 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) :=
  ⟨7, 1599, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1607 : ∃ p q : ℕ, p + q = 1607 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) :=
  ⟨3, 1604, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1608 : ∃ p q : ℕ, p + q = 1608 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) :=
  ⟨59, 1549, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1609 : ∃ p q : ℕ, p + q = 1609 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) :=
  ⟨5, 1604, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1610 : ∃ p q : ℕ, p + q = 1610 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) :=
  ⟨107, 1503, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1611 : ∃ p q : ℕ, p + q = 1611 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) :=
  ⟨3, 1608, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1612 : ∃ p q : ℕ, p + q = 1612 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) :=
  ⟨7, 1605, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1613 : ∃ p q : ℕ, p + q = 1613 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) :=
  ⟨3, 1610, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1614 : ∃ p q : ℕ, p + q = 1614 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) :=
  ⟨11, 1603, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1615 : ∃ p q : ℕ, p + q = 1615 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) :=
  ⟨5, 1610, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1616 : ∃ p q : ℕ, p + q = 1616 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) :=
  ⟨11, 1605, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1617 : ∃ p q : ℕ, p + q = 1617 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) :=
  ⟨3, 1614, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1618 : ∃ p q : ℕ, p + q = 1618 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) :=
  ⟨11, 1607, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1619 : ∃ p q : ℕ, p + q = 1619 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) :=
  ⟨7, 1612, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1620 : ∃ p q : ℕ, p + q = 1620 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) :=
  ⟨59, 1561, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1621 : ∃ p q : ℕ, p + q = 1621 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) :=
  ⟨11, 1610, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1622 : ∃ p q : ℕ, p + q = 1622 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) :=
  ⟨31, 1591, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1623 : ∃ p q : ℕ, p + q = 1623 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) :=
  ⟨29, 1594, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1624 : ∃ p q : ℕ, p + q = 1624 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) :=
  ⟨7, 1617, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1625 : ∃ p q : ℕ, p + q = 1625 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) :=
  ⟨5, 1620, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1626 : ∃ p q : ℕ, p + q = 1626 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) :=
  ⟨2, 1624, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1627 : ∃ p q : ℕ, p + q = 1627 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) :=
  ⟨7, 1620, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1628 : ∃ p q : ℕ, p + q = 1628 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) :=
  ⟨3, 1625, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1629 : ∃ p q : ℕ, p + q = 1629 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) :=
  ⟨3, 1626, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1630 : ∃ p q : ℕ, p + q = 1630 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) :=
  ⟨19, 1611, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1631 : ∃ p q : ℕ, p + q = 1631 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) :=
  ⟨3, 1628, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1632 : ∃ p q : ℕ, p + q = 1632 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) :=
  ⟨3, 1629, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1633 : ∃ p q : ℕ, p + q = 1633 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) :=
  ⟨11, 1622, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1634 : ∃ p q : ℕ, p + q = 1634 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) :=
  ⟨11, 1623, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1635 : ∃ p q : ℕ, p + q = 1635 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) :=
  ⟨17, 1618, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1636 : ∃ p q : ℕ, p + q = 1636 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) :=
  ⟨107, 1529, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1637 : ∃ p q : ℕ, p + q = 1637 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) :=
  ⟨7, 1630, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1638 : ∃ p q : ℕ, p + q = 1638 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) :=
  ⟨3, 1635, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1639 : ∃ p q : ℕ, p + q = 1639 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) :=
  ⟨5, 1634, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1640 : ∃ p q : ℕ, p + q = 1640 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) :=
  ⟨59, 1581, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1641 : ∃ p q : ℕ, p + q = 1641 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) :=
  ⟨5, 1636, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1642 : ∃ p q : ℕ, p + q = 1642 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) :=
  ⟨11, 1631, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1643 : ∃ p q : ℕ, p + q = 1643 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) :=
  ⟨13, 1630, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1644 : ∃ p q : ℕ, p + q = 1644 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) :=
  ⟨47, 1597, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1645 : ∃ p q : ℕ, p + q = 1645 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) :=
  ⟨7, 1638, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1646 : ∃ p q : ℕ, p + q = 1646 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) :=
  ⟨2, 1644, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1647 : ∃ p q : ℕ, p + q = 1647 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) :=
  ⟨11, 1636, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1648 : ∃ p q : ℕ, p + q = 1648 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) :=
  ⟨23, 1625, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1649 : ∃ p q : ℕ, p + q = 1649 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) :=
  ⟨5, 1644, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1650 : ∃ p q : ℕ, p + q = 1650 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) :=
  ⟨2, 1648, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1651 : ∃ p q : ℕ, p + q = 1651 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) :=
  ⟨7, 1644, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1652 : ∃ p q : ℕ, p + q = 1652 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) :=
  ⟨3, 1649, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1653 : ∃ p q : ℕ, p + q = 1653 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) :=
  ⟨3, 1650, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1654 : ∃ p q : ℕ, p + q = 1654 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) :=
  ⟨11, 1643, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1655 : ∃ p q : ℕ, p + q = 1655 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) :=
  ⟨5, 1650, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1656 : ∃ p q : ℕ, p + q = 1656 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) :=
  ⟨3, 1653, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1657 : ∃ p q : ℕ, p + q = 1657 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) :=
  ⟨5, 1652, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1658 : ∃ p q : ℕ, p + q = 1658 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) :=
  ⟨11, 1647, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1659 : ∃ p q : ℕ, p + q = 1659 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) :=
  ⟨3, 1656, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1660 : ∃ p q : ℕ, p + q = 1660 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) :=
  ⟨19, 1641, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1661 : ∃ p q : ℕ, p + q = 1661 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) :=
  ⟨5, 1656, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1662 : ∃ p q : ℕ, p + q = 1662 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) :=
  ⟨3, 1659, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1663 : ∃ p q : ℕ, p + q = 1663 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) :=
  ⟨13, 1650, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1664 : ∃ p q : ℕ, p + q = 1664 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) :=
  ⟨3, 1661, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1665 : ∃ p q : ℕ, p + q = 1665 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) :=
  ⟨47, 1618, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1666 : ∃ p q : ℕ, p + q = 1666 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) :=
  ⟨7, 1659, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1667 : ∃ p q : ℕ, p + q = 1667 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) :=
  ⟨3, 1664, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1668 : ∃ p q : ℕ, p + q = 1668 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) :=
  ⟨3, 1665, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1669 : ∃ p q : ℕ, p + q = 1669 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) :=
  ⟨5, 1664, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1670 : ∃ p q : ℕ, p + q = 1670 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) :=
  ⟨2, 1668, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1671 : ∃ p q : ℕ, p + q = 1671 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) :=
  ⟨5, 1666, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1672 : ∃ p q : ℕ, p + q = 1672 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) :=
  ⟨7, 1665, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1673 : ∃ p q : ℕ, p + q = 1673 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) :=
  ⟨11, 1662, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1674 : ∃ p q : ℕ, p + q = 1674 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) :=
  ⟨3, 1671, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1675 : ∃ p q : ℕ, p + q = 1675 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) :=
  ⟨5, 1670, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1676 : ∃ p q : ℕ, p + q = 1676 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) :=
  ⟨3, 1673, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1677 : ∃ p q : ℕ, p + q = 1677 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) :=
  ⟨59, 1618, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1678 : ∃ p q : ℕ, p + q = 1678 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) :=
  ⟨23, 1655, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1679 : ∃ p q : ℕ, p + q = 1679 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) :=
  ⟨5, 1674, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1680 : ∃ p q : ℕ, p + q = 1680 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) :=
  ⟨347, 1333, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1681 : ∃ p q : ℕ, p + q = 1681 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) :=
  ⟨13, 1668, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1682 : ∃ p q : ℕ, p + q = 1682 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) :=
  ⟨2, 1680, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1683 : ∃ p q : ℕ, p + q = 1683 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) :=
  ⟨3, 1680, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1684 : ∃ p q : ℕ, p + q = 1684 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) :=
  ⟨7, 1677, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1685 : ∃ p q : ℕ, p + q = 1685 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) :=
  ⟨17, 1668, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1686 : ∃ p q : ℕ, p + q = 1686 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) :=
  ⟨167, 1519, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1687 : ∃ p q : ℕ, p + q = 1687 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) :=
  ⟨13, 1674, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1688 : ∃ p q : ℕ, p + q = 1688 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) :=
  ⟨3, 1685, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1689 : ∃ p q : ℕ, p + q = 1689 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) :=
  ⟨3, 1686, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1690 : ∃ p q : ℕ, p + q = 1690 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) :=
  ⟨7, 1683, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1691 : ∃ p q : ℕ, p + q = 1691 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) :=
  ⟨5, 1686, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1692 : ∃ p q : ℕ, p + q = 1692 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) :=
  ⟨23, 1669, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1693 : ∃ p q : ℕ, p + q = 1693 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) :=
  ⟨11, 1682, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1694 : ∃ p q : ℕ, p + q = 1694 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) :=
  ⟨2, 1692, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1695 : ∃ p q : ℕ, p + q = 1695 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) :=
  ⟨59, 1636, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1696 : ∃ p q : ℕ, p + q = 1696 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) :=
  ⟨11, 1685, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1697 : ∃ p q : ℕ, p + q = 1697 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) :=
  ⟨3, 1694, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1698 : ∃ p q : ℕ, p + q = 1698 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) :=
  ⟨3, 1695, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1699 : ∃ p q : ℕ, p + q = 1699 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) :=
  ⟨17, 1682, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1700 : ∃ p q : ℕ, p + q = 1700 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) :=
  ⟨19, 1681, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1701 : ∃ p q : ℕ, p + q = 1701 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) :=
  ⟨11, 1690, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1702 : ∃ p q : ℕ, p + q = 1702 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) :=
  ⟨2, 1700, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1703 : ∃ p q : ℕ, p + q = 1703 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) :=
  ⟨13, 1690, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1704 : ∃ p q : ℕ, p + q = 1704 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) :=
  ⟨11, 1693, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1705 : ∃ p q : ℕ, p + q = 1705 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) :=
  ⟨5, 1700, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1706 : ∃ p q : ℕ, p + q = 1706 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) :=
  ⟨2, 1704, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1707 : ∃ p q : ℕ, p + q = 1707 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) :=
  ⟨5, 1702, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1708 : ∃ p q : ℕ, p + q = 1708 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) :=
  ⟨31, 1677, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1709 : ∃ p q : ℕ, p + q = 1709 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) :=
  ⟨3, 1706, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1710 : ∃ p q : ℕ, p + q = 1710 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) :=
  ⟨59, 1651, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1711 : ∃ p q : ℕ, p + q = 1711 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) :=
  ⟨5, 1706, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1712 : ∃ p q : ℕ, p + q = 1712 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) :=
  ⟨19, 1693, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1713 : ∃ p q : ℕ, p + q = 1713 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) :=
  ⟨29, 1684, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1714 : ∃ p q : ℕ, p + q = 1714 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) :=
  ⟨7, 1707, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1715 : ∃ p q : ℕ, p + q = 1715 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) :=
  ⟨7, 1708, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1716 : ∃ p q : ℕ, p + q = 1716 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) :=
  ⟨59, 1657, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1717 : ∃ p q : ℕ, p + q = 1717 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) :=
  ⟨7, 1710, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1718 : ∃ p q : ℕ, p + q = 1718 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) :=
  ⟨11, 1707, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1719 : ∃ p q : ℕ, p + q = 1719 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) :=
  ⟨3, 1716, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1720 : ∃ p q : ℕ, p + q = 1720 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) :=
  ⟨19, 1701, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1721 : ∃ p q : ℕ, p + q = 1721 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) :=
  ⟨7, 1714, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1722 : ∃ p q : ℕ, p + q = 1722 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) :=
  ⟨11, 1711, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1723 : ∃ p q : ℕ, p + q = 1723 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) :=
  ⟨11, 1712, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1724 : ∃ p q : ℕ, p + q = 1724 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) :=
  ⟨7, 1717, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1725 : ∃ p q : ℕ, p + q = 1725 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) :=
  ⟨17, 1708, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1726 : ∃ p q : ℕ, p + q = 1726 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) :=
  ⟨71, 1655, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1727 : ∃ p q : ℕ, p + q = 1727 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) :=
  ⟨3, 1724, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1728 : ∃ p q : ℕ, p + q = 1728 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) :=
  ⟨11, 1717, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1729 : ∃ p q : ℕ, p + q = 1729 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) :=
  ⟨41, 1688, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1730 : ∃ p q : ℕ, p + q = 1730 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) :=
  ⟨2, 1728, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1731 : ∃ p q : ℕ, p + q = 1731 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) :=
  ⟨3, 1728, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1732 : ∃ p q : ℕ, p + q = 1732 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) :=
  ⟨23, 1709, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1733 : ∃ p q : ℕ, p + q = 1733 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) :=
  ⟨3, 1730, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1734 : ∃ p q : ℕ, p + q = 1734 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) :=
  ⟨3, 1731, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1735 : ∃ p q : ℕ, p + q = 1735 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) :=
  ⟨67, 1668, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1736 : ∃ p q : ℕ, p + q = 1736 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) :=
  ⟨3, 1733, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1737 : ∃ p q : ℕ, p + q = 1737 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) :=
  ⟨3, 1734, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1738 : ∃ p q : ℕ, p + q = 1738 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) :=
  ⟨19, 1719, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1739 : ∃ p q : ℕ, p + q = 1739 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) :=
  ⟨11, 1728, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1740 : ∃ p q : ℕ, p + q = 1740 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) :=
  ⟨419, 1321, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1741 : ∃ p q : ℕ, p + q = 1741 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) :=
  ⟨5, 1736, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1742 : ∃ p q : ℕ, p + q = 1742 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) :=
  ⟨19, 1723, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1743 : ∃ p q : ℕ, p + q = 1743 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) :=
  ⟨23, 1720, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1744 : ∃ p q : ℕ, p + q = 1744 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) :=
  ⟨7, 1737, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1745 : ∃ p q : ℕ, p + q = 1745 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) :=
  ⟨29, 1716, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1746 : ∃ p q : ℕ, p + q = 1746 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) :=
  ⟨2, 1744, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1747 : ∃ p q : ℕ, p + q = 1747 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) :=
  ⟨5, 1742, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1748 : ∃ p q : ℕ, p + q = 1748 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) :=
  ⟨3, 1745, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1749 : ∃ p q : ℕ, p + q = 1749 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) :=
  ⟨5, 1744, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1750 : ∃ p q : ℕ, p + q = 1750 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) :=
  ⟨67, 1683, by norm_num, by norm_num, by norm_num, by norm_num⟩

private theorem block_1601_1625 (n : ℕ) (hlo : 1601 ≤ n) (hhi : n ≤ 1625) :
    ∃ p q : ℕ, p + q = n ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) := by
  interval_cases n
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
  · exact exists_1622
  · exact exists_1623
  · exact exists_1624
  · exact exists_1625
private theorem block_1626_1650 (n : ℕ) (hlo : 1626 ≤ n) (hhi : n ≤ 1650) :
    ∃ p q : ℕ, p + q = n ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) := by
  interval_cases n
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
  · exact exists_1646
  · exact exists_1647
  · exact exists_1648
  · exact exists_1649
  · exact exists_1650
private theorem block_1651_1675 (n : ℕ) (hlo : 1651 ≤ n) (hhi : n ≤ 1675) :
    ∃ p q : ℕ, p + q = n ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) := by
  interval_cases n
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
  · exact exists_1671
  · exact exists_1672
  · exact exists_1673
  · exact exists_1674
  · exact exists_1675
private theorem block_1676_1700 (n : ℕ) (hlo : 1676 ≤ n) (hhi : n ≤ 1700) :
    ∃ p q : ℕ, p + q = n ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) := by
  interval_cases n
  · exact exists_1676
  · exact exists_1677
  · exact exists_1678
  · exact exists_1679
  · exact exists_1680
  · exact exists_1681
  · exact exists_1682
  · exact exists_1683
  · exact exists_1684
  · exact exists_1685
  · exact exists_1686
  · exact exists_1687
  · exact exists_1688
  · exact exists_1689
  · exact exists_1690
  · exact exists_1691
  · exact exists_1692
  · exact exists_1693
  · exact exists_1694
  · exact exists_1695
  · exact exists_1696
  · exact exists_1697
  · exact exists_1698
  · exact exists_1699
  · exact exists_1700
private theorem block_1701_1725 (n : ℕ) (hlo : 1701 ≤ n) (hhi : n ≤ 1725) :
    ∃ p q : ℕ, p + q = n ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) := by
  interval_cases n
  · exact exists_1701
  · exact exists_1702
  · exact exists_1703
  · exact exists_1704
  · exact exists_1705
  · exact exists_1706
  · exact exists_1707
  · exact exists_1708
  · exact exists_1709
  · exact exists_1710
  · exact exists_1711
  · exact exists_1712
  · exact exists_1713
  · exact exists_1714
  · exact exists_1715
  · exact exists_1716
  · exact exists_1717
  · exact exists_1718
  · exact exists_1719
  · exact exists_1720
  · exact exists_1721
  · exact exists_1722
  · exact exists_1723
  · exact exists_1724
  · exact exists_1725
private theorem block_1726_1750 (n : ℕ) (hlo : 1726 ≤ n) (hhi : n ≤ 1750) :
    ∃ p q : ℕ, p + q = n ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) := by
  interval_cases n
  · exact exists_1726
  · exact exists_1727
  · exact exists_1728
  · exact exists_1729
  · exact exists_1730
  · exact exists_1731
  · exact exists_1732
  · exact exists_1733
  · exact exists_1734
  · exact exists_1735
  · exact exists_1736
  · exact exists_1737
  · exact exists_1738
  · exact exists_1739
  · exact exists_1740
  · exact exists_1741
  · exact exists_1742
  · exact exists_1743
  · exact exists_1744
  · exact exists_1745
  · exact exists_1746
  · exact exists_1747
  · exact exists_1748
  · exact exists_1749
  · exact exists_1750

private theorem of_range (n : ℕ) (hlo : 1601 ≤ n) (hN : n ≤ 1750) :
    ∃ p q : ℕ, p + q = n ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) := by
  rcases Nat.lt_or_ge n 1626 with h1626 | h1626
  · exact block_1601_1625 n hlo (Nat.lt_succ_iff.mp h1626)
  rcases Nat.lt_or_ge n 1651 with h1651 | h1651
  · exact block_1626_1650 n h1626 (Nat.lt_succ_iff.mp h1651)
  rcases Nat.lt_or_ge n 1676 with h1676 | h1676
  · exact block_1651_1675 n h1651 (Nat.lt_succ_iff.mp h1676)
  rcases Nat.lt_or_ge n 1701 with h1701 | h1701
  · exact block_1676_1700 n h1676 (Nat.lt_succ_iff.mp h1701)
  rcases Nat.lt_or_ge n 1726 with h1726 | h1726
  · exact block_1701_1725 n h1701 (Nat.lt_succ_iff.mp h1726)
  exact block_1726_1750 n h1726 hN

def H1 : Prop := ∀ n : ℕ, 1600 < n → n ≤ 1750 → ∃ p q : ℕ, p + q = n ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1)

def H2 : Prop := ∀ n : ℕ, 1750 < n → ∃ p q : ℕ, p + q = n ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1)

theorem H1_holds : H1 := by
  intro n hlo hhi
  have hl : 1601 ≤ n := by omega
  exact of_range n hl hhi

theorem main : H1 → H2 → OMA.R_oeis_a230254_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 n hlo
  by_cases hle : n ≤ 1750
  · exact h1 n hlo hle
  · exact h2 n (by omega)

end OMA.R_oeis_a230254_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

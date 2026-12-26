import OMAReductions.R_oeis_a256855_R2_H2_R1_H1_R1_H2_R1_H2_R1
import Mathlib

/-! Threshold split for H2 of oeis-a256855.R2.H2.R1.H1.R1.H2.R1.H2.R1 at n = 1750 (cases in [1601, 1750]). -/

namespace OMA.R_oeis_a256855_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1

private theorem exists_1601 : ∃ x y : ℕ, ∃ z : ℤ, (1601 : ℤ) = (x : ℤ) * (3 * x - 1) / 2 + (y : ℤ) * (3 * y + 1) / 2 + z * (3 * z + 1) :=
  ⟨0, 26, -14, by norm_num⟩
private theorem exists_1602 : ∃ x y : ℕ, ∃ z : ℤ, (1602 : ℤ) = (x : ℤ) * (3 * x - 1) / 2 + (y : ℤ) * (3 * y + 1) / 2 + z * (3 * z + 1) :=
  ⟨1, 26, -14, by norm_num⟩
private theorem exists_1603 : ∃ x y : ℕ, ∃ z : ℤ, (1603 : ℤ) = (x : ℤ) * (3 * x - 1) / 2 + (y : ℤ) * (3 * y + 1) / 2 + z * (3 * z + 1) :=
  ⟨0, 14, -21, by norm_num⟩
private theorem exists_1604 : ∃ x y : ℕ, ∃ z : ℤ, (1604 : ℤ) = (x : ℤ) * (3 * x - 1) / 2 + (y : ℤ) * (3 * y + 1) / 2 + z * (3 * z + 1) :=
  ⟨0, 5, -23, by norm_num⟩
private theorem exists_1605 : ∃ x y : ℕ, ∃ z : ℤ, (1605 : ℤ) = (x : ℤ) * (3 * x - 1) / 2 + (y : ℤ) * (3 * y + 1) / 2 + z * (3 * z + 1) :=
  ⟨1, 5, -23, by norm_num⟩
private theorem exists_1606 : ∃ x y : ℕ, ∃ z : ℤ, (1606 : ℤ) = (x : ℤ) * (3 * x - 1) / 2 + (y : ℤ) * (3 * y + 1) / 2 + z * (3 * z + 1) :=
  ⟨2, 26, -14, by norm_num⟩
private theorem exists_1607 : ∃ x y : ℕ, ∃ z : ℤ, (1607 : ℤ) = (x : ℤ) * (3 * x - 1) / 2 + (y : ℤ) * (3 * y + 1) / 2 + z * (3 * z + 1) :=
  ⟨4, 10, -22, by norm_num⟩
private theorem exists_1608 : ∃ x y : ℕ, ∃ z : ℤ, (1608 : ℤ) = (x : ℤ) * (3 * x - 1) / 2 + (y : ℤ) * (3 * y + 1) / 2 + z * (3 * z + 1) :=
  ⟨2, 14, -21, by norm_num⟩
private theorem exists_1609 : ∃ x y : ℕ, ∃ z : ℤ, (1609 : ℤ) = (x : ℤ) * (3 * x - 1) / 2 + (y : ℤ) * (3 * y + 1) / 2 + z * (3 * z + 1) :=
  ⟨2, 5, -23, by norm_num⟩
private theorem exists_1610 : ∃ x y : ℕ, ∃ z : ℤ, (1610 : ℤ) = (x : ℤ) * (3 * x - 1) / 2 + (y : ℤ) * (3 * y + 1) / 2 + z * (3 * z + 1) :=
  ⟨0, 0, 23, by norm_num⟩
private theorem exists_1611 : ∃ x y : ℕ, ∃ z : ℤ, (1611 : ℤ) = (x : ℤ) * (3 * x - 1) / 2 + (y : ℤ) * (3 * y + 1) / 2 + z * (3 * z + 1) :=
  ⟨0, 31, 7, by norm_num⟩
private theorem exists_1612 : ∃ x y : ℕ, ∃ z : ℤ, (1612 : ℤ) = (x : ℤ) * (3 * x - 1) / 2 + (y : ℤ) * (3 * y + 1) / 2 + z * (3 * z + 1) :=
  ⟨0, 1, 23, by norm_num⟩
private theorem exists_1613 : ∃ x y : ℕ, ∃ z : ℤ, (1613 : ℤ) = (x : ℤ) * (3 * x - 1) / 2 + (y : ℤ) * (3 * y + 1) / 2 + z * (3 * z + 1) :=
  ⟨1, 1, 23, by norm_num⟩
private theorem exists_1614 : ∃ x y : ℕ, ∃ z : ℤ, (1614 : ℤ) = (x : ℤ) * (3 * x - 1) / 2 + (y : ℤ) * (3 * y + 1) / 2 + z * (3 * z + 1) :=
  ⟨5, 3, -23, by norm_num⟩
private theorem exists_1615 : ∃ x y : ℕ, ∃ z : ℤ, (1615 : ℤ) = (x : ℤ) * (3 * x - 1) / 2 + (y : ℤ) * (3 * y + 1) / 2 + z * (3 * z + 1) :=
  ⟨0, 19, -19, by norm_num⟩
private theorem exists_1616 : ∃ x y : ℕ, ∃ z : ℤ, (1616 : ℤ) = (x : ℤ) * (3 * x - 1) / 2 + (y : ℤ) * (3 * y + 1) / 2 + z * (3 * z + 1) :=
  ⟨1, 19, -19, by norm_num⟩
private theorem exists_1617 : ∃ x y : ℕ, ∃ z : ℤ, (1617 : ℤ) = (x : ℤ) * (3 * x - 1) / 2 + (y : ℤ) * (3 * y + 1) / 2 + z * (3 * z + 1) :=
  ⟨0, 2, 23, by norm_num⟩
private theorem exists_1618 : ∃ x y : ℕ, ∃ z : ℤ, (1618 : ℤ) = (x : ℤ) * (3 * x - 1) / 2 + (y : ℤ) * (3 * y + 1) / 2 + z * (3 * z + 1) :=
  ⟨1, 2, 23, by norm_num⟩
private theorem exists_1619 : ∃ x y : ℕ, ∃ z : ℤ, (1619 : ℤ) = (x : ℤ) * (3 * x - 1) / 2 + (y : ℤ) * (3 * y + 1) / 2 + z * (3 * z + 1) :=
  ⟨4, 18, 19, by norm_num⟩
private theorem exists_1620 : ∃ x y : ℕ, ∃ z : ℤ, (1620 : ℤ) = (x : ℤ) * (3 * x - 1) / 2 + (y : ℤ) * (3 * y + 1) / 2 + z * (3 * z + 1) :=
  ⟨2, 19, -19, by norm_num⟩
private theorem exists_1621 : ∃ x y : ℕ, ∃ z : ℤ, (1621 : ℤ) = (x : ℤ) * (3 * x - 1) / 2 + (y : ℤ) * (3 * y + 1) / 2 + z * (3 * z + 1) :=
  ⟨0, 6, -23, by norm_num⟩
private theorem exists_1622 : ∃ x y : ℕ, ∃ z : ℤ, (1622 : ℤ) = (x : ℤ) * (3 * x - 1) / 2 + (y : ℤ) * (3 * y + 1) / 2 + z * (3 * z + 1) :=
  ⟨0, 17, -20, by norm_num⟩
private theorem exists_1623 : ∃ x y : ℕ, ∃ z : ℤ, (1623 : ℤ) = (x : ℤ) * (3 * x - 1) / 2 + (y : ℤ) * (3 * y + 1) / 2 + z * (3 * z + 1) :=
  ⟨1, 17, -20, by norm_num⟩
private theorem exists_1624 : ∃ x y : ℕ, ∃ z : ℤ, (1624 : ℤ) = (x : ℤ) * (3 * x - 1) / 2 + (y : ℤ) * (3 * y + 1) / 2 + z * (3 * z + 1) :=
  ⟨3, 1, 23, by norm_num⟩
private theorem exists_1625 : ∃ x y : ℕ, ∃ z : ℤ, (1625 : ℤ) = (x : ℤ) * (3 * x - 1) / 2 + (y : ℤ) * (3 * y + 1) / 2 + z * (3 * z + 1) :=
  ⟨0, 3, 23, by norm_num⟩
private theorem exists_1626 : ∃ x y : ℕ, ∃ z : ℤ, (1626 : ℤ) = (x : ℤ) * (3 * x - 1) / 2 + (y : ℤ) * (3 * y + 1) / 2 + z * (3 * z + 1) :=
  ⟨0, 21, -18, by norm_num⟩
private theorem exists_1627 : ∃ x y : ℕ, ∃ z : ℤ, (1627 : ℤ) = (x : ℤ) * (3 * x - 1) / 2 + (y : ℤ) * (3 * y + 1) / 2 + z * (3 * z + 1) :=
  ⟨0, 27, 13, by norm_num⟩
private theorem exists_1628 : ∃ x y : ℕ, ∃ z : ℤ, (1628 : ℤ) = (x : ℤ) * (3 * x - 1) / 2 + (y : ℤ) * (3 * y + 1) / 2 + z * (3 * z + 1) :=
  ⟨0, 24, -16, by norm_num⟩
private theorem exists_1629 : ∃ x y : ℕ, ∃ z : ℤ, (1629 : ℤ) = (x : ℤ) * (3 * x - 1) / 2 + (y : ℤ) * (3 * y + 1) / 2 + z * (3 * z + 1) :=
  ⟨0, 10, 22, by norm_num⟩
private theorem exists_1630 : ∃ x y : ℕ, ∃ z : ℤ, (1630 : ℤ) = (x : ℤ) * (3 * x - 1) / 2 + (y : ℤ) * (3 * y + 1) / 2 + z * (3 * z + 1) :=
  ⟨1, 10, 22, by norm_num⟩
private theorem exists_1631 : ∃ x y : ℕ, ∃ z : ℤ, (1631 : ℤ) = (x : ℤ) * (3 * x - 1) / 2 + (y : ℤ) * (3 * y + 1) / 2 + z * (3 * z + 1) :=
  ⟨2, 21, -18, by norm_num⟩
private theorem exists_1632 : ∃ x y : ℕ, ∃ z : ℤ, (1632 : ℤ) = (x : ℤ) * (3 * x - 1) / 2 + (y : ℤ) * (3 * y + 1) / 2 + z * (3 * z + 1) :=
  ⟨0, 32, 5, by norm_num⟩
private theorem exists_1633 : ∃ x y : ℕ, ∃ z : ℤ, (1633 : ℤ) = (x : ℤ) * (3 * x - 1) / 2 + (y : ℤ) * (3 * y + 1) / 2 + z * (3 * z + 1) :=
  ⟨1, 32, 5, by norm_num⟩
private theorem exists_1634 : ∃ x y : ℕ, ∃ z : ℤ, (1634 : ℤ) = (x : ℤ) * (3 * x - 1) / 2 + (y : ℤ) * (3 * y + 1) / 2 + z * (3 * z + 1) :=
  ⟨0, 28, 12, by norm_num⟩
private theorem exists_1635 : ∃ x y : ℕ, ∃ z : ℤ, (1635 : ℤ) = (x : ℤ) * (3 * x - 1) / 2 + (y : ℤ) * (3 * y + 1) / 2 + z * (3 * z + 1) :=
  ⟨1, 28, 12, by norm_num⟩
private theorem exists_1636 : ∃ x y : ℕ, ∃ z : ℤ, (1636 : ℤ) = (x : ℤ) * (3 * x - 1) / 2 + (y : ℤ) * (3 * y + 1) / 2 + z * (3 * z + 1) :=
  ⟨0, 4, 23, by norm_num⟩
private theorem exists_1637 : ∃ x y : ℕ, ∃ z : ℤ, (1637 : ℤ) = (x : ℤ) * (3 * x - 1) / 2 + (y : ℤ) * (3 * y + 1) / 2 + z * (3 * z + 1) :=
  ⟨1, 4, 23, by norm_num⟩
private theorem exists_1638 : ∃ x y : ℕ, ∃ z : ℤ, (1638 : ℤ) = (x : ℤ) * (3 * x - 1) / 2 + (y : ℤ) * (3 * y + 1) / 2 + z * (3 * z + 1) :=
  ⟨3, 21, -18, by norm_num⟩
private theorem exists_1639 : ∃ x y : ℕ, ∃ z : ℤ, (1639 : ℤ) = (x : ℤ) * (3 * x - 1) / 2 + (y : ℤ) * (3 * y + 1) / 2 + z * (3 * z + 1) :=
  ⟨2, 28, 12, by norm_num⟩
private theorem exists_1640 : ∃ x y : ℕ, ∃ z : ℤ, (1640 : ℤ) = (x : ℤ) * (3 * x - 1) / 2 + (y : ℤ) * (3 * y + 1) / 2 + z * (3 * z + 1) :=
  ⟨0, 25, 15, by norm_num⟩
private theorem exists_1641 : ∃ x y : ℕ, ∃ z : ℤ, (1641 : ℤ) = (x : ℤ) * (3 * x - 1) / 2 + (y : ℤ) * (3 * y + 1) / 2 + z * (3 * z + 1) :=
  ⟨0, 7, -23, by norm_num⟩
private theorem exists_1642 : ∃ x y : ℕ, ∃ z : ℤ, (1642 : ℤ) = (x : ℤ) * (3 * x - 1) / 2 + (y : ℤ) * (3 * y + 1) / 2 + z * (3 * z + 1) :=
  ⟨1, 7, -23, by norm_num⟩
private theorem exists_1643 : ∃ x y : ℕ, ∃ z : ℤ, (1643 : ℤ) = (x : ℤ) * (3 * x - 1) / 2 + (y : ℤ) * (3 * y + 1) / 2 + z * (3 * z + 1) :=
  ⟨4, 6, -23, by norm_num⟩
private theorem exists_1644 : ∃ x y : ℕ, ∃ z : ℤ, (1644 : ℤ) = (x : ℤ) * (3 * x - 1) / 2 + (y : ℤ) * (3 * y + 1) / 2 + z * (3 * z + 1) :=
  ⟨3, 32, 5, by norm_num⟩
private theorem exists_1645 : ∃ x y : ℕ, ∃ z : ℤ, (1645 : ℤ) = (x : ℤ) * (3 * x - 1) / 2 + (y : ℤ) * (3 * y + 1) / 2 + z * (3 * z + 1) :=
  ⟨0, 14, 21, by norm_num⟩
private theorem exists_1646 : ∃ x y : ℕ, ∃ z : ℤ, (1646 : ℤ) = (x : ℤ) * (3 * x - 1) / 2 + (y : ℤ) * (3 * y + 1) / 2 + z * (3 * z + 1) :=
  ⟨1, 14, 21, by norm_num⟩
private theorem exists_1647 : ∃ x y : ℕ, ∃ z : ℤ, (1647 : ℤ) = (x : ℤ) * (3 * x - 1) / 2 + (y : ℤ) * (3 * y + 1) / 2 + z * (3 * z + 1) :=
  ⟨0, 15, -21, by norm_num⟩
private theorem exists_1648 : ∃ x y : ℕ, ∃ z : ℤ, (1648 : ℤ) = (x : ℤ) * (3 * x - 1) / 2 + (y : ℤ) * (3 * y + 1) / 2 + z * (3 * z + 1) :=
  ⟨1, 15, -21, by norm_num⟩
private theorem exists_1649 : ∃ x y : ℕ, ∃ z : ℤ, (1649 : ℤ) = (x : ℤ) * (3 * x - 1) / 2 + (y : ℤ) * (3 * y + 1) / 2 + z * (3 * z + 1) :=
  ⟨4, 27, 13, by norm_num⟩
private theorem exists_1650 : ∃ x y : ℕ, ∃ z : ℤ, (1650 : ℤ) = (x : ℤ) * (3 * x - 1) / 2 + (y : ℤ) * (3 * y + 1) / 2 + z * (3 * z + 1) :=
  ⟨0, 5, 23, by norm_num⟩
private theorem exists_1651 : ∃ x y : ℕ, ∃ z : ℤ, (1651 : ℤ) = (x : ℤ) * (3 * x - 1) / 2 + (y : ℤ) * (3 * y + 1) / 2 + z * (3 * z + 1) :=
  ⟨1, 5, 23, by norm_num⟩
private theorem exists_1652 : ∃ x y : ℕ, ∃ z : ℤ, (1652 : ℤ) = (x : ℤ) * (3 * x - 1) / 2 + (y : ℤ) * (3 * y + 1) / 2 + z * (3 * z + 1) :=
  ⟨0, 12, -22, by norm_num⟩
private theorem exists_1653 : ∃ x y : ℕ, ∃ z : ℤ, (1653 : ℤ) = (x : ℤ) * (3 * x - 1) / 2 + (y : ℤ) * (3 * y + 1) / 2 + z * (3 * z + 1) :=
  ⟨0, 19, 19, by norm_num⟩
private theorem exists_1654 : ∃ x y : ℕ, ∃ z : ℤ, (1654 : ℤ) = (x : ℤ) * (3 * x - 1) / 2 + (y : ℤ) * (3 * y + 1) / 2 + z * (3 * z + 1) :=
  ⟨0, 32, -6, by norm_num⟩
private theorem exists_1655 : ∃ x y : ℕ, ∃ z : ℤ, (1655 : ℤ) = (x : ℤ) * (3 * x - 1) / 2 + (y : ℤ) * (3 * y + 1) / 2 + z * (3 * z + 1) :=
  ⟨0, 23, -17, by norm_num⟩
private theorem exists_1656 : ∃ x y : ℕ, ∃ z : ℤ, (1656 : ℤ) = (x : ℤ) * (3 * x - 1) / 2 + (y : ℤ) * (3 * y + 1) / 2 + z * (3 * z + 1) :=
  ⟨1, 23, -17, by norm_num⟩
private theorem exists_1657 : ∃ x y : ℕ, ∃ z : ℤ, (1657 : ℤ) = (x : ℤ) * (3 * x - 1) / 2 + (y : ℤ) * (3 * y + 1) / 2 + z * (3 * z + 1) :=
  ⟨0, 31, 8, by norm_num⟩
private theorem exists_1658 : ∃ x y : ℕ, ∃ z : ℤ, (1658 : ℤ) = (x : ℤ) * (3 * x - 1) / 2 + (y : ℤ) * (3 * y + 1) / 2 + z * (3 * z + 1) :=
  ⟨1, 31, 8, by norm_num⟩
private theorem exists_1659 : ∃ x y : ℕ, ∃ z : ℤ, (1659 : ℤ) = (x : ℤ) * (3 * x - 1) / 2 + (y : ℤ) * (3 * y + 1) / 2 + z * (3 * z + 1) :=
  ⟨2, 32, -6, by norm_num⟩
private theorem exists_1660 : ∃ x y : ℕ, ∃ z : ℤ, (1660 : ℤ) = (x : ℤ) * (3 * x - 1) / 2 + (y : ℤ) * (3 * y + 1) / 2 + z * (3 * z + 1) :=
  ⟨0, 24, 16, by norm_num⟩
private theorem exists_1661 : ∃ x y : ℕ, ∃ z : ℤ, (1661 : ℤ) = (x : ℤ) * (3 * x - 1) / 2 + (y : ℤ) * (3 * y + 1) / 2 + z * (3 * z + 1) :=
  ⟨0, 11, 22, by norm_num⟩
private theorem exists_1662 : ∃ x y : ℕ, ∃ z : ℤ, (1662 : ℤ) = (x : ℤ) * (3 * x - 1) / 2 + (y : ℤ) * (3 * y + 1) / 2 + z * (3 * z + 1) :=
  ⟨0, 17, 20, by norm_num⟩
private theorem exists_1663 : ∃ x y : ℕ, ∃ z : ℤ, (1663 : ℤ) = (x : ℤ) * (3 * x - 1) / 2 + (y : ℤ) * (3 * y + 1) / 2 + z * (3 * z + 1) :=
  ⟨1, 17, 20, by norm_num⟩
private theorem exists_1664 : ∃ x y : ℕ, ∃ z : ℤ, (1664 : ℤ) = (x : ℤ) * (3 * x - 1) / 2 + (y : ℤ) * (3 * y + 1) / 2 + z * (3 * z + 1) :=
  ⟨0, 8, -23, by norm_num⟩
private theorem exists_1665 : ∃ x y : ℕ, ∃ z : ℤ, (1665 : ℤ) = (x : ℤ) * (3 * x - 1) / 2 + (y : ℤ) * (3 * y + 1) / 2 + z * (3 * z + 1) :=
  ⟨1, 8, -23, by norm_num⟩
private theorem exists_1666 : ∃ x y : ℕ, ∃ z : ℤ, (1666 : ℤ) = (x : ℤ) * (3 * x - 1) / 2 + (y : ℤ) * (3 * y + 1) / 2 + z * (3 * z + 1) :=
  ⟨0, 32, 6, by norm_num⟩
private theorem exists_1667 : ∃ x y : ℕ, ∃ z : ℤ, (1667 : ℤ) = (x : ℤ) * (3 * x - 1) / 2 + (y : ℤ) * (3 * y + 1) / 2 + z * (3 * z + 1) :=
  ⟨0, 6, 23, by norm_num⟩
private theorem exists_1668 : ∃ x y : ℕ, ∃ z : ℤ, (1668 : ℤ) = (x : ℤ) * (3 * x - 1) / 2 + (y : ℤ) * (3 * y + 1) / 2 + z * (3 * z + 1) :=
  ⟨1, 6, 23, by norm_num⟩
private theorem exists_1669 : ∃ x y : ℕ, ∃ z : ℤ, (1669 : ℤ) = (x : ℤ) * (3 * x - 1) / 2 + (y : ℤ) * (3 * y + 1) / 2 + z * (3 * z + 1) :=
  ⟨2, 8, -23, by norm_num⟩
private theorem exists_1670 : ∃ x y : ℕ, ∃ z : ℤ, (1670 : ℤ) = (x : ℤ) * (3 * x - 1) / 2 + (y : ℤ) * (3 * y + 1) / 2 + z * (3 * z + 1) :=
  ⟨7, 9, 22, by norm_num⟩
private theorem exists_1671 : ∃ x y : ℕ, ∃ z : ℤ, (1671 : ℤ) = (x : ℤ) * (3 * x - 1) / 2 + (y : ℤ) * (3 * y + 1) / 2 + z * (3 * z + 1) :=
  ⟨2, 32, 6, by norm_num⟩
private theorem exists_1672 : ∃ x y : ℕ, ∃ z : ℤ, (1672 : ℤ) = (x : ℤ) * (3 * x - 1) / 2 + (y : ℤ) * (3 * y + 1) / 2 + z * (3 * z + 1) :=
  ⟨2, 6, 23, by norm_num⟩
private theorem exists_1673 : ∃ x y : ℕ, ∃ z : ℤ, (1673 : ℤ) = (x : ℤ) * (3 * x - 1) / 2 + (y : ℤ) * (3 * y + 1) / 2 + z * (3 * z + 1) :=
  ⟨3, 11, 22, by norm_num⟩
private theorem exists_1674 : ∃ x y : ℕ, ∃ z : ℤ, (1674 : ℤ) = (x : ℤ) * (3 * x - 1) / 2 + (y : ℤ) * (3 * y + 1) / 2 + z * (3 * z + 1) :=
  ⟨0, 20, -19, by norm_num⟩
private theorem exists_1675 : ∃ x y : ℕ, ∃ z : ℤ, (1675 : ℤ) = (x : ℤ) * (3 * x - 1) / 2 + (y : ℤ) * (3 * y + 1) / 2 + z * (3 * z + 1) :=
  ⟨0, 18, -20, by norm_num⟩
private theorem exists_1676 : ∃ x y : ℕ, ∃ z : ℤ, (1676 : ℤ) = (x : ℤ) * (3 * x - 1) / 2 + (y : ℤ) * (3 * y + 1) / 2 + z * (3 * z + 1) :=
  ⟨1, 18, -20, by norm_num⟩
private theorem exists_1677 : ∃ x y : ℕ, ∃ z : ℤ, (1677 : ℤ) = (x : ℤ) * (3 * x - 1) / 2 + (y : ℤ) * (3 * y + 1) / 2 + z * (3 * z + 1) :=
  ⟨4, 23, -17, by norm_num⟩
private theorem exists_1678 : ∃ x y : ℕ, ∃ z : ℤ, (1678 : ℤ) = (x : ℤ) * (3 * x - 1) / 2 + (y : ℤ) * (3 * y + 1) / 2 + z * (3 * z + 1) :=
  ⟨3, 32, 6, by norm_num⟩
private theorem exists_1679 : ∃ x y : ℕ, ∃ z : ℤ, (1679 : ℤ) = (x : ℤ) * (3 * x - 1) / 2 + (y : ℤ) * (3 * y + 1) / 2 + z * (3 * z + 1) :=
  ⟨2, 20, -19, by norm_num⟩
private theorem exists_1680 : ∃ x y : ℕ, ∃ z : ℤ, (1680 : ℤ) = (x : ℤ) * (3 * x - 1) / 2 + (y : ℤ) * (3 * y + 1) / 2 + z * (3 * z + 1) :=
  ⟨0, 33, 3, by norm_num⟩
private theorem exists_1681 : ∃ x y : ℕ, ∃ z : ℤ, (1681 : ℤ) = (x : ℤ) * (3 * x - 1) / 2 + (y : ℤ) * (3 * y + 1) / 2 + z * (3 * z + 1) :=
  ⟨0, 27, -14, by norm_num⟩
private theorem exists_1682 : ∃ x y : ℕ, ∃ z : ℤ, (1682 : ℤ) = (x : ℤ) * (3 * x - 1) / 2 + (y : ℤ) * (3 * y + 1) / 2 + z * (3 * z + 1) :=
  ⟨1, 27, -14, by norm_num⟩
private theorem exists_1683 : ∃ x y : ℕ, ∃ z : ℤ, (1683 : ℤ) = (x : ℤ) * (3 * x - 1) / 2 + (y : ℤ) * (3 * y + 1) / 2 + z * (3 * z + 1) :=
  ⟨4, 11, 22, by norm_num⟩
private theorem exists_1684 : ∃ x y : ℕ, ∃ z : ℤ, (1684 : ℤ) = (x : ℤ) * (3 * x - 1) / 2 + (y : ℤ) * (3 * y + 1) / 2 + z * (3 * z + 1) :=
  ⟨0, 28, -13, by norm_num⟩
private theorem exists_1685 : ∃ x y : ℕ, ∃ z : ℤ, (1685 : ℤ) = (x : ℤ) * (3 * x - 1) / 2 + (y : ℤ) * (3 * y + 1) / 2 + z * (3 * z + 1) :=
  ⟨1, 28, -13, by norm_num⟩
private theorem exists_1686 : ∃ x y : ℕ, ∃ z : ℤ, (1686 : ℤ) = (x : ℤ) * (3 * x - 1) / 2 + (y : ℤ) * (3 * y + 1) / 2 + z * (3 * z + 1) :=
  ⟨2, 27, -14, by norm_num⟩
private theorem exists_1687 : ∃ x y : ℕ, ∃ z : ℤ, (1687 : ℤ) = (x : ℤ) * (3 * x - 1) / 2 + (y : ℤ) * (3 * y + 1) / 2 + z * (3 * z + 1) :=
  ⟨0, 7, 23, by norm_num⟩
private theorem exists_1688 : ∃ x y : ℕ, ∃ z : ℤ, (1688 : ℤ) = (x : ℤ) * (3 * x - 1) / 2 + (y : ℤ) * (3 * y + 1) / 2 + z * (3 * z + 1) :=
  ⟨1, 7, 23, by norm_num⟩
private theorem exists_1689 : ∃ x y : ℕ, ∃ z : ℤ, (1689 : ℤ) = (x : ℤ) * (3 * x - 1) / 2 + (y : ℤ) * (3 * y + 1) / 2 + z * (3 * z + 1) :=
  ⟨0, 15, 21, by norm_num⟩
private theorem exists_1690 : ∃ x y : ℕ, ∃ z : ℤ, (1690 : ℤ) = (x : ℤ) * (3 * x - 1) / 2 + (y : ℤ) * (3 * y + 1) / 2 + z * (3 * z + 1) :=
  ⟨0, 9, -23, by norm_num⟩
private theorem exists_1691 : ∃ x y : ℕ, ∃ z : ℤ, (1691 : ℤ) = (x : ℤ) * (3 * x - 1) / 2 + (y : ℤ) * (3 * y + 1) / 2 + z * (3 * z + 1) :=
  ⟨0, 22, -18, by norm_num⟩
private theorem exists_1692 : ∃ x y : ℕ, ∃ z : ℤ, (1692 : ℤ) = (x : ℤ) * (3 * x - 1) / 2 + (y : ℤ) * (3 * y + 1) / 2 + z * (3 * z + 1) :=
  ⟨0, 32, -7, by norm_num⟩
private theorem exists_1693 : ∃ x y : ℕ, ∃ z : ℤ, (1693 : ℤ) = (x : ℤ) * (3 * x - 1) / 2 + (y : ℤ) * (3 * y + 1) / 2 + z * (3 * z + 1) :=
  ⟨1, 32, -7, by norm_num⟩
private theorem exists_1694 : ∃ x y : ℕ, ∃ z : ℤ, (1694 : ℤ) = (x : ℤ) * (3 * x - 1) / 2 + (y : ℤ) * (3 * y + 1) / 2 + z * (3 * z + 1) :=
  ⟨0, 16, -21, by norm_num⟩
private theorem exists_1695 : ∃ x y : ℕ, ∃ z : ℤ, (1695 : ℤ) = (x : ℤ) * (3 * x - 1) / 2 + (y : ℤ) * (3 * y + 1) / 2 + z * (3 * z + 1) :=
  ⟨1, 16, -21, by norm_num⟩
private theorem exists_1696 : ∃ x y : ℕ, ∃ z : ℤ, (1696 : ℤ) = (x : ℤ) * (3 * x - 1) / 2 + (y : ℤ) * (3 * y + 1) / 2 + z * (3 * z + 1) :=
  ⟨0, 12, 22, by norm_num⟩
private theorem exists_1697 : ∃ x y : ℕ, ∃ z : ℤ, (1697 : ℤ) = (x : ℤ) * (3 * x - 1) / 2 + (y : ℤ) * (3 * y + 1) / 2 + z * (3 * z + 1) :=
  ⟨1, 12, 22, by norm_num⟩
private theorem exists_1698 : ∃ x y : ℕ, ∃ z : ℤ, (1698 : ℤ) = (x : ℤ) * (3 * x - 1) / 2 + (y : ℤ) * (3 * y + 1) / 2 + z * (3 * z + 1) :=
  ⟨6, 15, -21, by norm_num⟩
private theorem exists_1699 : ∃ x y : ℕ, ∃ z : ℤ, (1699 : ℤ) = (x : ℤ) * (3 * x - 1) / 2 + (y : ℤ) * (3 * y + 1) / 2 + z * (3 * z + 1) :=
  ⟨2, 16, -21, by norm_num⟩
private theorem exists_1700 : ∃ x y : ℕ, ∃ z : ℤ, (1700 : ℤ) = (x : ℤ) * (3 * x - 1) / 2 + (y : ℤ) * (3 * y + 1) / 2 + z * (3 * z + 1) :=
  ⟨11, 12, -21, by norm_num⟩
private theorem exists_1701 : ∃ x y : ℕ, ∃ z : ℤ, (1701 : ℤ) = (x : ℤ) * (3 * x - 1) / 2 + (y : ℤ) * (3 * y + 1) / 2 + z * (3 * z + 1) :=
  ⟨2, 12, 22, by norm_num⟩
private theorem exists_1702 : ∃ x y : ℕ, ∃ z : ℤ, (1702 : ℤ) = (x : ℤ) * (3 * x - 1) / 2 + (y : ℤ) * (3 * y + 1) / 2 + z * (3 * z + 1) :=
  ⟨0, 25, -16, by norm_num⟩
private theorem exists_1703 : ∃ x y : ℕ, ∃ z : ℤ, (1703 : ℤ) = (x : ℤ) * (3 * x - 1) / 2 + (y : ℤ) * (3 * y + 1) / 2 + z * (3 * z + 1) :=
  ⟨1, 25, -16, by norm_num⟩
private theorem exists_1704 : ∃ x y : ℕ, ∃ z : ℤ, (1704 : ℤ) = (x : ℤ) * (3 * x - 1) / 2 + (y : ℤ) * (3 * y + 1) / 2 + z * (3 * z + 1) :=
  ⟨0, 0, -24, by norm_num⟩
private theorem exists_1705 : ∃ x y : ℕ, ∃ z : ℤ, (1705 : ℤ) = (x : ℤ) * (3 * x - 1) / 2 + (y : ℤ) * (3 * y + 1) / 2 + z * (3 * z + 1) :=
  ⟨1, 0, -24, by norm_num⟩
private theorem exists_1706 : ∃ x y : ℕ, ∃ z : ℤ, (1706 : ℤ) = (x : ℤ) * (3 * x - 1) / 2 + (y : ℤ) * (3 * y + 1) / 2 + z * (3 * z + 1) :=
  ⟨0, 1, -24, by norm_num⟩
private theorem exists_1707 : ∃ x y : ℕ, ∃ z : ℤ, (1707 : ℤ) = (x : ℤ) * (3 * x - 1) / 2 + (y : ℤ) * (3 * y + 1) / 2 + z * (3 * z + 1) :=
  ⟨1, 1, -24, by norm_num⟩
private theorem exists_1708 : ∃ x y : ℕ, ∃ z : ℤ, (1708 : ℤ) = (x : ℤ) * (3 * x - 1) / 2 + (y : ℤ) * (3 * y + 1) / 2 + z * (3 * z + 1) :=
  ⟨3, 12, 22, by norm_num⟩
private theorem exists_1709 : ∃ x y : ℕ, ∃ z : ℤ, (1709 : ℤ) = (x : ℤ) * (3 * x - 1) / 2 + (y : ℤ) * (3 * y + 1) / 2 + z * (3 * z + 1) :=
  ⟨0, 27, 14, by norm_num⟩
private theorem exists_1710 : ∃ x y : ℕ, ∃ z : ℤ, (1710 : ℤ) = (x : ℤ) * (3 * x - 1) / 2 + (y : ℤ) * (3 * y + 1) / 2 + z * (3 * z + 1) :=
  ⟨0, 8, 23, by norm_num⟩
private theorem exists_1711 : ∃ x y : ℕ, ∃ z : ℤ, (1711 : ℤ) = (x : ℤ) * (3 * x - 1) / 2 + (y : ℤ) * (3 * y + 1) / 2 + z * (3 * z + 1) :=
  ⟨0, 2, -24, by norm_num⟩
private theorem exists_1712 : ∃ x y : ℕ, ∃ z : ℤ, (1712 : ℤ) = (x : ℤ) * (3 * x - 1) / 2 + (y : ℤ) * (3 * y + 1) / 2 + z * (3 * z + 1) :=
  ⟨0, 20, 19, by norm_num⟩
private theorem exists_1713 : ∃ x y : ℕ, ∃ z : ℤ, (1713 : ℤ) = (x : ℤ) * (3 * x - 1) / 2 + (y : ℤ) * (3 * y + 1) / 2 + z * (3 * z + 1) :=
  ⟨1, 20, 19, by norm_num⟩
private theorem exists_1714 : ∃ x y : ℕ, ∃ z : ℤ, (1714 : ℤ) = (x : ℤ) * (3 * x - 1) / 2 + (y : ℤ) * (3 * y + 1) / 2 + z * (3 * z + 1) :=
  ⟨2, 27, 14, by norm_num⟩
private theorem exists_1715 : ∃ x y : ℕ, ∃ z : ℤ, (1715 : ℤ) = (x : ℤ) * (3 * x - 1) / 2 + (y : ℤ) * (3 * y + 1) / 2 + z * (3 * z + 1) :=
  ⟨0, 18, 20, by norm_num⟩
private theorem exists_1716 : ∃ x y : ℕ, ∃ z : ℤ, (1716 : ℤ) = (x : ℤ) * (3 * x - 1) / 2 + (y : ℤ) * (3 * y + 1) / 2 + z * (3 * z + 1) :=
  ⟨1, 18, 20, by norm_num⟩
private theorem exists_1717 : ∃ x y : ℕ, ∃ z : ℤ, (1717 : ℤ) = (x : ℤ) * (3 * x - 1) / 2 + (y : ℤ) * (3 * y + 1) / 2 + z * (3 * z + 1) :=
  ⟨0, 26, 15, by norm_num⟩
private theorem exists_1718 : ∃ x y : ℕ, ∃ z : ℤ, (1718 : ℤ) = (x : ℤ) * (3 * x - 1) / 2 + (y : ℤ) * (3 * y + 1) / 2 + z * (3 * z + 1) :=
  ⟨1, 26, 15, by norm_num⟩
private theorem exists_1719 : ∃ x y : ℕ, ∃ z : ℤ, (1719 : ℤ) = (x : ℤ) * (3 * x - 1) / 2 + (y : ℤ) * (3 * y + 1) / 2 + z * (3 * z + 1) :=
  ⟨0, 3, -24, by norm_num⟩
private theorem exists_1720 : ∃ x y : ℕ, ∃ z : ℤ, (1720 : ℤ) = (x : ℤ) * (3 * x - 1) / 2 + (y : ℤ) * (3 * y + 1) / 2 + z * (3 * z + 1) :=
  ⟨0, 29, 12, by norm_num⟩
private theorem exists_1721 : ∃ x y : ℕ, ∃ z : ℤ, (1721 : ℤ) = (x : ℤ) * (3 * x - 1) / 2 + (y : ℤ) * (3 * y + 1) / 2 + z * (3 * z + 1) :=
  ⟨1, 29, 12, by norm_num⟩
private theorem exists_1722 : ∃ x y : ℕ, ∃ z : ℤ, (1722 : ℤ) = (x : ℤ) * (3 * x - 1) / 2 + (y : ℤ) * (3 * y + 1) / 2 + z * (3 * z + 1) :=
  ⟨2, 26, 15, by norm_num⟩
private theorem exists_1723 : ∃ x y : ℕ, ∃ z : ℤ, (1723 : ℤ) = (x : ℤ) * (3 * x - 1) / 2 + (y : ℤ) * (3 * y + 1) / 2 + z * (3 * z + 1) :=
  ⟨3, 2, -24, by norm_num⟩
private theorem exists_1724 : ∃ x y : ℕ, ∃ z : ℤ, (1724 : ℤ) = (x : ℤ) * (3 * x - 1) / 2 + (y : ℤ) * (3 * y + 1) / 2 + z * (3 * z + 1) :=
  ⟨2, 3, -24, by norm_num⟩
private theorem exists_1725 : ∃ x y : ℕ, ∃ z : ℤ, (1725 : ℤ) = (x : ℤ) * (3 * x - 1) / 2 + (y : ℤ) * (3 * y + 1) / 2 + z * (3 * z + 1) :=
  ⟨2, 29, 12, by norm_num⟩
private theorem exists_1726 : ∃ x y : ℕ, ∃ z : ℤ, (1726 : ℤ) = (x : ℤ) * (3 * x - 1) / 2 + (y : ℤ) * (3 * y + 1) / 2 + z * (3 * z + 1) :=
  ⟨0, 24, -17, by norm_num⟩
private theorem exists_1727 : ∃ x y : ℕ, ∃ z : ℤ, (1727 : ℤ) = (x : ℤ) * (3 * x - 1) / 2 + (y : ℤ) * (3 * y + 1) / 2 + z * (3 * z + 1) :=
  ⟨0, 22, 18, by norm_num⟩
private theorem exists_1728 : ∃ x y : ℕ, ∃ z : ℤ, (1728 : ℤ) = (x : ℤ) * (3 * x - 1) / 2 + (y : ℤ) * (3 * y + 1) / 2 + z * (3 * z + 1) :=
  ⟨1, 22, 18, by norm_num⟩
private theorem exists_1729 : ∃ x y : ℕ, ∃ z : ℤ, (1729 : ℤ) = (x : ℤ) * (3 * x - 1) / 2 + (y : ℤ) * (3 * y + 1) / 2 + z * (3 * z + 1) :=
  ⟨3, 26, 15, by norm_num⟩
private theorem exists_1730 : ∃ x y : ℕ, ∃ z : ℤ, (1730 : ℤ) = (x : ℤ) * (3 * x - 1) / 2 + (y : ℤ) * (3 * y + 1) / 2 + z * (3 * z + 1) :=
  ⟨0, 4, -24, by norm_num⟩
private theorem exists_1731 : ∃ x y : ℕ, ∃ z : ℤ, (1731 : ℤ) = (x : ℤ) * (3 * x - 1) / 2 + (y : ℤ) * (3 * y + 1) / 2 + z * (3 * z + 1) :=
  ⟨0, 14, -22, by norm_num⟩
private theorem exists_1732 : ∃ x y : ℕ, ∃ z : ℤ, (1732 : ℤ) = (x : ℤ) * (3 * x - 1) / 2 + (y : ℤ) * (3 * y + 1) / 2 + z * (3 * z + 1) :=
  ⟨1, 14, -22, by norm_num⟩
private theorem exists_1733 : ∃ x y : ℕ, ∃ z : ℤ, (1733 : ℤ) = (x : ℤ) * (3 * x - 1) / 2 + (y : ℤ) * (3 * y + 1) / 2 + z * (3 * z + 1) :=
  ⟨4, 2, -24, by norm_num⟩
private theorem exists_1734 : ∃ x y : ℕ, ∃ z : ℤ, (1734 : ℤ) = (x : ℤ) * (3 * x - 1) / 2 + (y : ℤ) * (3 * y + 1) / 2 + z * (3 * z + 1) :=
  ⟨0, 13, 22, by norm_num⟩
private theorem exists_1735 : ∃ x y : ℕ, ∃ z : ℤ, (1735 : ℤ) = (x : ℤ) * (3 * x - 1) / 2 + (y : ℤ) * (3 * y + 1) / 2 + z * (3 * z + 1) :=
  ⟨1, 13, 22, by norm_num⟩
private theorem exists_1736 : ∃ x y : ℕ, ∃ z : ℤ, (1736 : ℤ) = (x : ℤ) * (3 * x - 1) / 2 + (y : ℤ) * (3 * y + 1) / 2 + z * (3 * z + 1) :=
  ⟨0, 9, 23, by norm_num⟩
private theorem exists_1737 : ∃ x y : ℕ, ∃ z : ℤ, (1737 : ℤ) = (x : ℤ) * (3 * x - 1) / 2 + (y : ℤ) * (3 * y + 1) / 2 + z * (3 * z + 1) :=
  ⟨1, 9, 23, by norm_num⟩
private theorem exists_1738 : ∃ x y : ℕ, ∃ z : ℤ, (1738 : ℤ) = (x : ℤ) * (3 * x - 1) / 2 + (y : ℤ) * (3 * y + 1) / 2 + z * (3 * z + 1) :=
  ⟨3, 24, -17, by norm_num⟩
private theorem exists_1739 : ∃ x y : ℕ, ∃ z : ℤ, (1739 : ℤ) = (x : ℤ) * (3 * x - 1) / 2 + (y : ℤ) * (3 * y + 1) / 2 + z * (3 * z + 1) :=
  ⟨0, 30, 11, by norm_num⟩
private theorem exists_1740 : ∃ x y : ℕ, ∃ z : ℤ, (1740 : ℤ) = (x : ℤ) * (3 * x - 1) / 2 + (y : ℤ) * (3 * y + 1) / 2 + z * (3 * z + 1) :=
  ⟨1, 30, 11, by norm_num⟩
private theorem exists_1741 : ∃ x y : ℕ, ∃ z : ℤ, (1741 : ℤ) = (x : ℤ) * (3 * x - 1) / 2 + (y : ℤ) * (3 * y + 1) / 2 + z * (3 * z + 1) :=
  ⟨2, 9, 23, by norm_num⟩
private theorem exists_1742 : ∃ x y : ℕ, ∃ z : ℤ, (1742 : ℤ) = (x : ℤ) * (3 * x - 1) / 2 + (y : ℤ) * (3 * y + 1) / 2 + z * (3 * z + 1) :=
  ⟨3, 4, -24, by norm_num⟩
private theorem exists_1743 : ∃ x y : ℕ, ∃ z : ℤ, (1743 : ℤ) = (x : ℤ) * (3 * x - 1) / 2 + (y : ℤ) * (3 * y + 1) / 2 + z * (3 * z + 1) :=
  ⟨3, 14, -22, by norm_num⟩
private theorem exists_1744 : ∃ x y : ℕ, ∃ z : ℤ, (1744 : ℤ) = (x : ℤ) * (3 * x - 1) / 2 + (y : ℤ) * (3 * y + 1) / 2 + z * (3 * z + 1) :=
  ⟨0, 5, -24, by norm_num⟩
private theorem exists_1745 : ∃ x y : ℕ, ∃ z : ℤ, (1745 : ℤ) = (x : ℤ) * (3 * x - 1) / 2 + (y : ℤ) * (3 * y + 1) / 2 + z * (3 * z + 1) :=
  ⟨1, 5, -24, by norm_num⟩
private theorem exists_1746 : ∃ x y : ℕ, ∃ z : ℤ, (1746 : ℤ) = (x : ℤ) * (3 * x - 1) / 2 + (y : ℤ) * (3 * y + 1) / 2 + z * (3 * z + 1) :=
  ⟨3, 13, 22, by norm_num⟩
private theorem exists_1747 : ∃ x y : ℕ, ∃ z : ℤ, (1747 : ℤ) = (x : ℤ) * (3 * x - 1) / 2 + (y : ℤ) * (3 * y + 1) / 2 + z * (3 * z + 1) :=
  ⟨0, 31, -10, by norm_num⟩
private theorem exists_1748 : ∃ x y : ℕ, ∃ z : ℤ, (1748 : ℤ) = (x : ℤ) * (3 * x - 1) / 2 + (y : ℤ) * (3 * y + 1) / 2 + z * (3 * z + 1) :=
  ⟨1, 31, -10, by norm_num⟩
private theorem exists_1749 : ∃ x y : ℕ, ∃ z : ℤ, (1749 : ℤ) = (x : ℤ) * (3 * x - 1) / 2 + (y : ℤ) * (3 * y + 1) / 2 + z * (3 * z + 1) :=
  ⟨2, 5, -24, by norm_num⟩
private theorem exists_1750 : ∃ x y : ℕ, ∃ z : ℤ, (1750 : ℤ) = (x : ℤ) * (3 * x - 1) / 2 + (y : ℤ) * (3 * y + 1) / 2 + z * (3 * z + 1) :=
  ⟨5, 18, 20, by norm_num⟩

private theorem block_1601_1625 (n : ℕ) (hlo : 1601 ≤ n) (hhi : n ≤ 1625) :
    ∃ x y : ℕ, ∃ z : ℤ, (n : ℤ) = (x : ℤ) * (3 * x - 1) / 2 + (y : ℤ) * (3 * y + 1) / 2 + z * (3 * z + 1) := by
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
    ∃ x y : ℕ, ∃ z : ℤ, (n : ℤ) = (x : ℤ) * (3 * x - 1) / 2 + (y : ℤ) * (3 * y + 1) / 2 + z * (3 * z + 1) := by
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
    ∃ x y : ℕ, ∃ z : ℤ, (n : ℤ) = (x : ℤ) * (3 * x - 1) / 2 + (y : ℤ) * (3 * y + 1) / 2 + z * (3 * z + 1) := by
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
    ∃ x y : ℕ, ∃ z : ℤ, (n : ℤ) = (x : ℤ) * (3 * x - 1) / 2 + (y : ℤ) * (3 * y + 1) / 2 + z * (3 * z + 1) := by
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
    ∃ x y : ℕ, ∃ z : ℤ, (n : ℤ) = (x : ℤ) * (3 * x - 1) / 2 + (y : ℤ) * (3 * y + 1) / 2 + z * (3 * z + 1) := by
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
    ∃ x y : ℕ, ∃ z : ℤ, (n : ℤ) = (x : ℤ) * (3 * x - 1) / 2 + (y : ℤ) * (3 * y + 1) / 2 + z * (3 * z + 1) := by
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
    ∃ x y : ℕ, ∃ z : ℤ, (n : ℤ) = (x : ℤ) * (3 * x - 1) / 2 + (y : ℤ) * (3 * y + 1) / 2 + z * (3 * z + 1) := by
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

def H1 : Prop := ∀ n : ℕ, 1600 < n → n ≤ 1750 → ∃ x y : ℕ, ∃ z : ℤ, (n : ℤ) = (x : ℤ) * (3 * x - 1) / 2 + (y : ℤ) * (3 * y + 1) / 2 + z * (3 * z + 1)

def H2 : Prop := ∀ n : ℕ, 1750 < n → ∃ x y : ℕ, ∃ z : ℤ, (n : ℤ) = (x : ℤ) * (3 * x - 1) / 2 + (y : ℤ) * (3 * y + 1) / 2 + z * (3 * z + 1)

theorem H1_holds : H1 := by
  intro n hlo hhi
  have hl : 1601 ≤ n := by omega
  exact of_range n hl hhi

theorem main : H1 → H2 → OMA.R_oeis_a256855_R2_H2_R1_H1_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 n hlo
  by_cases hle : n ≤ 1750
  · exact h1 n hlo hle
  · exact h2 n (by omega)

end OMA.R_oeis_a256855_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1

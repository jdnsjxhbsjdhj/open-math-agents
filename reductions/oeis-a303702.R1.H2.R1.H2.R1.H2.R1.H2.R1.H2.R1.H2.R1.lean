import OMAReductions.R_oeis_a303702_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
import Mathlib

/-! Threshold split for H2 of oeis-a303702.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1 at n = 1771 (cases in [1622, 1771]). -/

namespace OMA.R_oeis_a303702_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

private theorem exists_1622 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 1622 :=
  ⟨2999, 1, 5, by norm_num, by norm_num⟩
private theorem exists_1623 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 1623 :=
  ⟨3217, 1, 3, by norm_num, by norm_num⟩
private theorem exists_1624 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 1624 :=
  ⟨3217, 2, 3, by norm_num, by norm_num⟩
private theorem exists_1625 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 1625 :=
  ⟨3221, 1, 3, by norm_num, by norm_num⟩
private theorem exists_1626 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 1626 :=
  ⟨3169, 1, 4, by norm_num, by norm_num⟩
private theorem exists_1627 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 1627 :=
  ⟨3251, 1, 0, by norm_num, by norm_num⟩
private theorem exists_1628 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 1628 :=
  ⟨3253, 1, 0, by norm_num, by norm_num⟩
private theorem exists_1629 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 1629 :=
  ⟨3253, 1, 1, by norm_num, by norm_num⟩
private theorem exists_1630 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 1630 :=
  ⟨3257, 1, 0, by norm_num, by norm_num⟩
private theorem exists_1631 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 1631 :=
  ⟨3259, 1, 0, by norm_num, by norm_num⟩
private theorem exists_1632 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 1632 :=
  ⟨3259, 1, 1, by norm_num, by norm_num⟩
private theorem exists_1633 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 1633 :=
  ⟨3259, 2, 1, by norm_num, by norm_num⟩
private theorem exists_1634 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 1634 :=
  ⟨3257, 1, 2, by norm_num, by norm_num⟩
private theorem exists_1635 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 1635 :=
  ⟨3259, 1, 2, by norm_num, by norm_num⟩
private theorem exists_1636 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 1636 :=
  ⟨3259, 2, 2, by norm_num, by norm_num⟩
private theorem exists_1637 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 1637 :=
  ⟨3271, 1, 0, by norm_num, by norm_num⟩
private theorem exists_1638 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 1638 :=
  ⟨3271, 1, 1, by norm_num, by norm_num⟩
private theorem exists_1639 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 1639 :=
  ⟨3271, 2, 1, by norm_num, by norm_num⟩
private theorem exists_1640 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 1640 :=
  ⟨3251, 1, 3, by norm_num, by norm_num⟩
private theorem exists_1641 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 1641 :=
  ⟨3271, 1, 2, by norm_num, by norm_num⟩
private theorem exists_1642 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 1642 :=
  ⟨3271, 2, 2, by norm_num, by norm_num⟩
private theorem exists_1643 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 1643 :=
  ⟨3257, 1, 3, by norm_num, by norm_num⟩
private theorem exists_1644 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 1644 :=
  ⟨3259, 1, 3, by norm_num, by norm_num⟩
private theorem exists_1645 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 1645 :=
  ⟨3259, 2, 3, by norm_num, by norm_num⟩
private theorem exists_1646 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 1646 :=
  ⟨3209, 1, 4, by norm_num, by norm_num⟩
private theorem exists_1647 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 1647 :=
  ⟨3049, 1, 5, by norm_num, by norm_num⟩
private theorem exists_1648 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 1648 :=
  ⟨3049, 2, 5, by norm_num, by norm_num⟩
private theorem exists_1649 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 1649 :=
  ⟨1109, 1, 7, by norm_num, by norm_num⟩
private theorem exists_1650 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 1650 :=
  ⟨3271, 1, 3, by norm_num, by norm_num⟩
private theorem exists_1651 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 1651 :=
  ⟨3299, 1, 0, by norm_num, by norm_num⟩
private theorem exists_1652 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 1652 :=
  ⟨3301, 1, 0, by norm_num, by norm_num⟩
private theorem exists_1653 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 1653 :=
  ⟨3301, 1, 1, by norm_num, by norm_num⟩
private theorem exists_1654 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 1654 :=
  ⟨3301, 2, 1, by norm_num, by norm_num⟩
private theorem exists_1655 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 1655 :=
  ⟨3307, 1, 0, by norm_num, by norm_num⟩
private theorem exists_1656 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 1656 :=
  ⟨3307, 1, 1, by norm_num, by norm_num⟩
private theorem exists_1657 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 1657 :=
  ⟨3307, 2, 1, by norm_num, by norm_num⟩
private theorem exists_1658 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 1658 :=
  ⟨3313, 1, 0, by norm_num, by norm_num⟩
private theorem exists_1659 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 1659 :=
  ⟨3313, 1, 1, by norm_num, by norm_num⟩
private theorem exists_1660 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 1660 :=
  ⟨3313, 2, 1, by norm_num, by norm_num⟩
private theorem exists_1661 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 1661 :=
  ⟨3319, 1, 0, by norm_num, by norm_num⟩
private theorem exists_1662 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 1662 :=
  ⟨3319, 1, 1, by norm_num, by norm_num⟩
private theorem exists_1663 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 1663 :=
  ⟨3323, 1, 0, by norm_num, by norm_num⟩
private theorem exists_1664 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 1664 :=
  ⟨3323, 1, 1, by norm_num, by norm_num⟩
private theorem exists_1665 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 1665 :=
  ⟨3319, 1, 2, by norm_num, by norm_num⟩
private theorem exists_1666 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 1666 :=
  ⟨3329, 1, 0, by norm_num, by norm_num⟩
private theorem exists_1667 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 1667 :=
  ⟨3331, 1, 0, by norm_num, by norm_num⟩
private theorem exists_1668 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 1668 :=
  ⟨3331, 1, 1, by norm_num, by norm_num⟩
private theorem exists_1669 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 1669 :=
  ⟨3331, 2, 1, by norm_num, by norm_num⟩
private theorem exists_1670 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 1670 :=
  ⟨3329, 1, 2, by norm_num, by norm_num⟩
private theorem exists_1671 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 1671 :=
  ⟨3331, 1, 2, by norm_num, by norm_num⟩
private theorem exists_1672 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 1672 :=
  ⟨3331, 2, 2, by norm_num, by norm_num⟩
private theorem exists_1673 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 1673 :=
  ⟨3343, 1, 0, by norm_num, by norm_num⟩
private theorem exists_1674 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 1674 :=
  ⟨3343, 1, 1, by norm_num, by norm_num⟩
private theorem exists_1675 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 1675 :=
  ⟨3347, 1, 0, by norm_num, by norm_num⟩
private theorem exists_1676 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 1676 :=
  ⟨3347, 1, 1, by norm_num, by norm_num⟩
private theorem exists_1677 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 1677 :=
  ⟨3343, 1, 2, by norm_num, by norm_num⟩
private theorem exists_1678 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 1678 :=
  ⟨3343, 2, 2, by norm_num, by norm_num⟩
private theorem exists_1679 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 1679 :=
  ⟨3347, 1, 2, by norm_num, by norm_num⟩
private theorem exists_1680 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 1680 :=
  ⟨3331, 1, 3, by norm_num, by norm_num⟩
private theorem exists_1681 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 1681 :=
  ⟨3359, 1, 0, by norm_num, by norm_num⟩
private theorem exists_1682 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 1682 :=
  ⟨3361, 1, 0, by norm_num, by norm_num⟩
private theorem exists_1683 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 1683 :=
  ⟨3361, 1, 1, by norm_num, by norm_num⟩
private theorem exists_1684 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 1684 :=
  ⟨3361, 2, 1, by norm_num, by norm_num⟩
private theorem exists_1685 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 1685 :=
  ⟨3359, 1, 2, by norm_num, by norm_num⟩
private theorem exists_1686 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 1686 :=
  ⟨3361, 1, 2, by norm_num, by norm_num⟩
private theorem exists_1687 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 1687 :=
  ⟨3371, 1, 0, by norm_num, by norm_num⟩
private theorem exists_1688 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 1688 :=
  ⟨3373, 1, 0, by norm_num, by norm_num⟩
private theorem exists_1689 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 1689 :=
  ⟨3373, 1, 1, by norm_num, by norm_num⟩
private theorem exists_1690 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 1690 :=
  ⟨3373, 2, 1, by norm_num, by norm_num⟩
private theorem exists_1691 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 1691 :=
  ⟨3371, 1, 2, by norm_num, by norm_num⟩
private theorem exists_1692 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 1692 :=
  ⟨3373, 1, 2, by norm_num, by norm_num⟩
private theorem exists_1693 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 1693 :=
  ⟨3373, 2, 2, by norm_num, by norm_num⟩
private theorem exists_1694 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 1694 :=
  ⟨3359, 1, 3, by norm_num, by norm_num⟩
private theorem exists_1695 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 1695 :=
  ⟨3361, 1, 3, by norm_num, by norm_num⟩
private theorem exists_1696 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 1696 :=
  ⟨3389, 1, 0, by norm_num, by norm_num⟩
private theorem exists_1697 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 1697 :=
  ⟨3391, 1, 0, by norm_num, by norm_num⟩
private theorem exists_1698 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 1698 :=
  ⟨3391, 1, 1, by norm_num, by norm_num⟩
private theorem exists_1699 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 1699 :=
  ⟨3391, 2, 1, by norm_num, by norm_num⟩
private theorem exists_1700 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 1700 :=
  ⟨3389, 1, 2, by norm_num, by norm_num⟩
private theorem exists_1701 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 1701 :=
  ⟨3391, 1, 2, by norm_num, by norm_num⟩
private theorem exists_1702 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 1702 :=
  ⟨3391, 2, 2, by norm_num, by norm_num⟩
private theorem exists_1703 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 1703 :=
  ⟨3323, 1, 4, by norm_num, by norm_num⟩
private theorem exists_1704 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 1704 :=
  ⟨3163, 1, 5, by norm_num, by norm_num⟩
private theorem exists_1705 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 1705 :=
  ⟨3407, 1, 0, by norm_num, by norm_num⟩
private theorem exists_1706 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 1706 :=
  ⟨3407, 1, 1, by norm_num, by norm_num⟩
private theorem exists_1707 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 1707 :=
  ⟨3331, 1, 4, by norm_num, by norm_num⟩
private theorem exists_1708 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 1708 :=
  ⟨3413, 1, 0, by norm_num, by norm_num⟩
private theorem exists_1709 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 1709 :=
  ⟨3413, 1, 1, by norm_num, by norm_num⟩
private theorem exists_1710 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 1710 :=
  ⟨3391, 1, 3, by norm_num, by norm_num⟩
private theorem exists_1711 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 1711 :=
  ⟨3391, 2, 3, by norm_num, by norm_num⟩
private theorem exists_1712 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 1712 :=
  ⟨3413, 1, 2, by norm_num, by norm_num⟩
private theorem exists_1713 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 1713 :=
  ⟨3343, 1, 4, by norm_num, by norm_num⟩
private theorem exists_1714 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 1714 :=
  ⟨3343, 2, 4, by norm_num, by norm_num⟩
private theorem exists_1715 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 1715 :=
  ⟨3347, 1, 4, by norm_num, by norm_num⟩
private theorem exists_1716 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 1716 :=
  ⟨3187, 1, 5, by norm_num, by norm_num⟩
private theorem exists_1717 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 1717 :=
  ⟨3187, 2, 5, by norm_num, by norm_num⟩
private theorem exists_1718 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 1718 :=
  ⟨3433, 1, 0, by norm_num, by norm_num⟩
private theorem exists_1719 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 1719 :=
  ⟨3433, 1, 1, by norm_num, by norm_num⟩
private theorem exists_1720 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 1720 :=
  ⟨3433, 2, 1, by norm_num, by norm_num⟩
private theorem exists_1721 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 1721 :=
  ⟨3413, 1, 3, by norm_num, by norm_num⟩
private theorem exists_1722 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 1722 :=
  ⟨3433, 1, 2, by norm_num, by norm_num⟩
private theorem exists_1723 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 1723 :=
  ⟨3433, 2, 2, by norm_num, by norm_num⟩
private theorem exists_1724 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 1724 :=
  ⟨3203, 1, 5, by norm_num, by norm_num⟩
private theorem exists_1725 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 1725 :=
  ⟨2719, 1, 6, by norm_num, by norm_num⟩
private theorem exists_1726 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 1726 :=
  ⟨3449, 1, 0, by norm_num, by norm_num⟩
private theorem exists_1727 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 1727 :=
  ⟨3449, 1, 1, by norm_num, by norm_num⟩
private theorem exists_1728 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 1728 :=
  ⟨3373, 1, 4, by norm_num, by norm_num⟩
private theorem exists_1729 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 1729 :=
  ⟨3373, 2, 4, by norm_num, by norm_num⟩
private theorem exists_1730 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 1730 :=
  ⟨3457, 1, 0, by norm_num, by norm_num⟩
private theorem exists_1731 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 1731 :=
  ⟨3457, 1, 1, by norm_num, by norm_num⟩
private theorem exists_1732 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 1732 :=
  ⟨3461, 1, 0, by norm_num, by norm_num⟩
private theorem exists_1733 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 1733 :=
  ⟨3463, 1, 0, by norm_num, by norm_num⟩
private theorem exists_1734 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 1734 :=
  ⟨3463, 1, 1, by norm_num, by norm_num⟩
private theorem exists_1735 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 1735 :=
  ⟨3467, 1, 0, by norm_num, by norm_num⟩
private theorem exists_1736 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 1736 :=
  ⟨3469, 1, 0, by norm_num, by norm_num⟩
private theorem exists_1737 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 1737 :=
  ⟨3469, 1, 1, by norm_num, by norm_num⟩
private theorem exists_1738 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 1738 :=
  ⟨3469, 2, 1, by norm_num, by norm_num⟩
private theorem exists_1739 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 1739 :=
  ⟨3467, 1, 2, by norm_num, by norm_num⟩
private theorem exists_1740 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 1740 :=
  ⟨3469, 1, 2, by norm_num, by norm_num⟩
private theorem exists_1741 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 1741 :=
  ⟨3469, 2, 2, by norm_num, by norm_num⟩
private theorem exists_1742 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 1742 :=
  ⟨2753, 1, 6, by norm_num, by norm_num⟩
private theorem exists_1743 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 1743 :=
  ⟨3457, 1, 3, by norm_num, by norm_num⟩
private theorem exists_1744 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 1744 :=
  ⟨3457, 2, 3, by norm_num, by norm_num⟩
private theorem exists_1745 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 1745 :=
  ⟨3461, 1, 3, by norm_num, by norm_num⟩
private theorem exists_1746 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 1746 :=
  ⟨3463, 1, 3, by norm_num, by norm_num⟩
private theorem exists_1747 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 1747 :=
  ⟨3491, 1, 0, by norm_num, by norm_num⟩
private theorem exists_1748 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 1748 :=
  ⟨3491, 1, 1, by norm_num, by norm_num⟩
private theorem exists_1749 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 1749 :=
  ⟨3469, 1, 3, by norm_num, by norm_num⟩
private theorem exists_1750 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 1750 :=
  ⟨3469, 2, 3, by norm_num, by norm_num⟩
private theorem exists_1751 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 1751 :=
  ⟨3499, 1, 0, by norm_num, by norm_num⟩
private theorem exists_1752 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 1752 :=
  ⟨3499, 1, 1, by norm_num, by norm_num⟩
private theorem exists_1753 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 1753 :=
  ⟨3499, 2, 1, by norm_num, by norm_num⟩
private theorem exists_1754 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 1754 :=
  ⟨2777, 1, 6, by norm_num, by norm_num⟩
private theorem exists_1755 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 1755 :=
  ⟨3499, 1, 2, by norm_num, by norm_num⟩
private theorem exists_1756 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 1756 :=
  ⟨3499, 2, 2, by norm_num, by norm_num⟩
private theorem exists_1757 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 1757 :=
  ⟨3511, 1, 0, by norm_num, by norm_num⟩
private theorem exists_1758 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 1758 :=
  ⟨3511, 1, 1, by norm_num, by norm_num⟩
private theorem exists_1759 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 1759 :=
  ⟨3511, 2, 1, by norm_num, by norm_num⟩
private theorem exists_1760 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 1760 :=
  ⟨3517, 1, 0, by norm_num, by norm_num⟩
private theorem exists_1761 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 1761 :=
  ⟨3517, 1, 1, by norm_num, by norm_num⟩
private theorem exists_1762 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 1762 :=
  ⟨3517, 2, 1, by norm_num, by norm_num⟩
private theorem exists_1763 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 1763 :=
  ⟨3517, 3, 0, by norm_num, by norm_num⟩
private theorem exists_1764 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 1764 :=
  ⟨3517, 1, 2, by norm_num, by norm_num⟩
private theorem exists_1765 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 1765 :=
  ⟨3527, 1, 0, by norm_num, by norm_num⟩
private theorem exists_1766 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 1766 :=
  ⟨3529, 1, 0, by norm_num, by norm_num⟩
private theorem exists_1767 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 1767 :=
  ⟨3529, 1, 1, by norm_num, by norm_num⟩
private theorem exists_1768 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 1768 :=
  ⟨3533, 1, 0, by norm_num, by norm_num⟩
private theorem exists_1769 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 1769 :=
  ⟨3533, 1, 1, by norm_num, by norm_num⟩
private theorem exists_1770 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 1770 :=
  ⟨3529, 1, 2, by norm_num, by norm_num⟩
private theorem exists_1771 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 1771 :=
  ⟨3539, 1, 0, by norm_num, by norm_num⟩

private theorem block_1622_1646 (n : ℕ) (hlo : 1622 ≤ n) (hhi : n ≤ 1646) (h0 : 1 < n) :
    ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * n := by
  interval_cases n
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
  · exact exists_1646
private theorem block_1647_1671 (n : ℕ) (hlo : 1647 ≤ n) (hhi : n ≤ 1671) (h0 : 1 < n) :
    ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * n := by
  interval_cases n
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
  · exact exists_1671
private theorem block_1672_1696 (n : ℕ) (hlo : 1672 ≤ n) (hhi : n ≤ 1696) (h0 : 1 < n) :
    ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * n := by
  interval_cases n
  · exact exists_1672
  · exact exists_1673
  · exact exists_1674
  · exact exists_1675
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
private theorem block_1697_1721 (n : ℕ) (hlo : 1697 ≤ n) (hhi : n ≤ 1721) (h0 : 1 < n) :
    ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * n := by
  interval_cases n
  · exact exists_1697
  · exact exists_1698
  · exact exists_1699
  · exact exists_1700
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
private theorem block_1722_1746 (n : ℕ) (hlo : 1722 ≤ n) (hhi : n ≤ 1746) (h0 : 1 < n) :
    ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * n := by
  interval_cases n
  · exact exists_1722
  · exact exists_1723
  · exact exists_1724
  · exact exists_1725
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
private theorem block_1747_1771 (n : ℕ) (hlo : 1747 ≤ n) (hhi : n ≤ 1771) (h0 : 1 < n) :
    ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * n := by
  interval_cases n
  · exact exists_1747
  · exact exists_1748
  · exact exists_1749
  · exact exists_1750
  · exact exists_1751
  · exact exists_1752
  · exact exists_1753
  · exact exists_1754
  · exact exists_1755
  · exact exists_1756
  · exact exists_1757
  · exact exists_1758
  · exact exists_1759
  · exact exists_1760
  · exact exists_1761
  · exact exists_1762
  · exact exists_1763
  · exact exists_1764
  · exact exists_1765
  · exact exists_1766
  · exact exists_1767
  · exact exists_1768
  · exact exists_1769
  · exact exists_1770
  · exact exists_1771

private theorem of_range (n : ℕ) (hlo : 1622 ≤ n) (hN : n ≤ 1771) (h0 : 1 < n) :
    ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * n := by
  rcases Nat.lt_or_ge n 1647 with h1647 | h1647
  · exact block_1622_1646 n hlo (Nat.lt_succ_iff.mp h1647) h0
  rcases Nat.lt_or_ge n 1672 with h1672 | h1672
  · exact block_1647_1671 n h1647 (Nat.lt_succ_iff.mp h1672) h0
  rcases Nat.lt_or_ge n 1697 with h1697 | h1697
  · exact block_1672_1696 n h1672 (Nat.lt_succ_iff.mp h1697) h0
  rcases Nat.lt_or_ge n 1722 with h1722 | h1722
  · exact block_1697_1721 n h1697 (Nat.lt_succ_iff.mp h1722) h0
  rcases Nat.lt_or_ge n 1747 with h1747 | h1747
  · exact block_1722_1746 n h1722 (Nat.lt_succ_iff.mp h1747) h0
  exact block_1747_1771 n h1747 hN h0

def H1 : Prop := ∀ n : ℕ, 1621 < n → n ≤ 1771 → 1 < n → ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * n

def H2 : Prop := ∀ n : ℕ, 1771 < n → 1 < n → ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * n

theorem H1_holds : H1 := by
  intro n hlo hhi h0
  have hl : 1622 ≤ n := by omega
  exact of_range n hl hhi h0

theorem main : H1 → H2 → OMA.R_oeis_a303702_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 n hlo a0
  by_cases hle : n ≤ 1771
  · exact h1 n hlo hle a0
  · exact h2 n (by omega) a0

end OMA.R_oeis_a303702_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

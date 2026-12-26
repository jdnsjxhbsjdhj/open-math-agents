import OMAReductions.R_oeis_a249113_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
import Mathlib

/-! Threshold split for H2 of oeis-a249113.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1 at n = 1820 (cases in [1671, 1820]). -/

namespace OMA.R_oeis_a249113_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

private theorem exists_1671 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (1671 + k₁ * (k₁ + 1) / 2).Prime ∧ (1671 + k₂ * (k₂ + 1) / 2).Prime ∧ (1671 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨7, 19, 43, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1672 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (1672 + k₁ * (k₁ + 1) / 2).Prime ∧ (1672 + k₂ * (k₂ + 1) / 2).Prime ∧ (1672 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨6, 14, 25, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1673 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (1673 + k₁ * (k₁ + 1) / 2).Prime ∧ (1673 + k₂ * (k₂ + 1) / 2).Prime ∧ (1673 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨8, 23, 24, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1674 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (1674 + k₁ * (k₁ + 1) / 2).Prime ∧ (1674 + k₂ * (k₂ + 1) / 2).Prime ∧ (1674 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨25, 34, 37, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1675 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (1675 + k₁ * (k₁ + 1) / 2).Prime ∧ (1675 + k₂ * (k₂ + 1) / 2).Prime ∧ (1675 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨11, 12, 16, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1676 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (1676 + k₁ * (k₁ + 1) / 2).Prime ∧ (1676 + k₂ * (k₂ + 1) / 2).Prime ∧ (1676 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨6, 9, 18, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1677 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (1677 + k₁ * (k₁ + 1) / 2).Prime ∧ (1677 + k₂ * (k₂ + 1) / 2).Prime ∧ (1677 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨19, 28, 55, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1678 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (1678 + k₁ * (k₁ + 1) / 2).Prime ∧ (1678 + k₂ * (k₂ + 1) / 2).Prime ∧ (1678 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨5, 6, 9, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1679 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (1679 + k₁ * (k₁ + 1) / 2).Prime ∧ (1679 + k₂ * (k₂ + 1) / 2).Prime ∧ (1679 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨20, 24, 32, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1680 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (1680 + k₁ * (k₁ + 1) / 2).Prime ∧ (1680 + k₂ * (k₂ + 1) / 2).Prime ∧ (1680 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨22, 37, 58, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1681 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (1681 + k₁ * (k₁ + 1) / 2).Prime ∧ (1681 + k₂ * (k₂ + 1) / 2).Prime ∧ (1681 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨7, 11, 12, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1682 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (1682 + k₁ * (k₁ + 1) / 2).Prime ∧ (1682 + k₂ * (k₂ + 1) / 2).Prime ∧ (1682 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨5, 14, 21, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1683 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (1683 + k₁ * (k₁ + 1) / 2).Prime ∧ (1683 + k₂ * (k₂ + 1) / 2).Prime ∧ (1683 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨4, 19, 28, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1684 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (1684 + k₁ * (k₁ + 1) / 2).Prime ∧ (1684 + k₂ * (k₂ + 1) / 2).Prime ∧ (1684 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨5, 14, 45, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1685 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (1685 + k₁ * (k₁ + 1) / 2).Prime ∧ (1685 + k₂ * (k₂ + 1) / 2).Prime ∧ (1685 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨8, 27, 32, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1686 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (1686 + k₁ * (k₁ + 1) / 2).Prime ∧ (1686 + k₂ * (k₂ + 1) / 2).Prime ∧ (1686 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨10, 13, 25, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1687 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (1687 + k₁ * (k₁ + 1) / 2).Prime ∧ (1687 + k₂ * (k₂ + 1) / 2).Prime ∧ (1687 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨3, 4, 8, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1688 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (1688 + k₁ * (k₁ + 1) / 2).Prime ∧ (1688 + k₂ * (k₂ + 1) / 2).Prime ∧ (1688 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨6, 9, 26, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1689 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (1689 + k₁ * (k₁ + 1) / 2).Prime ∧ (1689 + k₂ * (k₂ + 1) / 2).Prime ∧ (1689 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨4, 19, 52, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1690 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (1690 + k₁ * (k₁ + 1) / 2).Prime ∧ (1690 + k₂ * (k₂ + 1) / 2).Prime ∧ (1690 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨2, 18, 33, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1691 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (1691 + k₁ * (k₁ + 1) / 2).Prime ∧ (1691 + k₂ * (k₂ + 1) / 2).Prime ∧ (1691 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨3, 15, 20, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1692 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (1692 + k₁ * (k₁ + 1) / 2).Prime ∧ (1692 + k₂ * (k₂ + 1) / 2).Prime ∧ (1692 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨1, 10, 13, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1693 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (1693 + k₁ * (k₁ + 1) / 2).Prime ∧ (1693 + k₂ * (k₂ + 1) / 2).Prime ∧ (1693 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨3, 7, 11, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1694 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (1694 + k₁ * (k₁ + 1) / 2).Prime ∧ (1694 + k₂ * (k₂ + 1) / 2).Prime ∧ (1694 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨2, 5, 17, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1695 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (1695 + k₁ * (k₁ + 1) / 2).Prime ∧ (1695 + k₂ * (k₂ + 1) / 2).Prime ∧ (1695 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨7, 16, 76, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1696 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (1696 + k₁ * (k₁ + 1) / 2).Prime ∧ (1696 + k₂ * (k₂ + 1) / 2).Prime ∧ (1696 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨1, 2, 9, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1697 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (1697 + k₁ * (k₁ + 1) / 2).Prime ∧ (1697 + k₂ * (k₂ + 1) / 2).Prime ∧ (1697 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨8, 20, 23, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1698 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (1698 + k₁ * (k₁ + 1) / 2).Prime ∧ (1698 + k₂ * (k₂ + 1) / 2).Prime ∧ (1698 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨1, 10, 13, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1699 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (1699 + k₁ * (k₁ + 1) / 2).Prime ∧ (1699 + k₂ * (k₂ + 1) / 2).Prime ∧ (1699 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨4, 12, 19, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1700 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (1700 + k₁ * (k₁ + 1) / 2).Prime ∧ (1700 + k₂ * (k₂ + 1) / 2).Prime ∧ (1700 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨6, 18, 21, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1701 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (1701 + k₁ * (k₁ + 1) / 2).Prime ∧ (1701 + k₂ * (k₂ + 1) / 2).Prime ∧ (1701 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨40, 43, 52, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1702 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (1702 + k₁ * (k₁ + 1) / 2).Prime ∧ (1702 + k₂ * (k₂ + 1) / 2).Prime ∧ (1702 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨6, 9, 18, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1703 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (1703 + k₁ * (k₁ + 1) / 2).Prime ∧ (1703 + k₂ * (k₂ + 1) / 2).Prime ∧ (1703 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨3, 15, 20, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1704 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (1704 + k₁ * (k₁ + 1) / 2).Prime ∧ (1704 + k₂ * (k₂ + 1) / 2).Prime ∧ (1704 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨10, 25, 82, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1705 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (1705 + k₁ * (k₁ + 1) / 2).Prime ∧ (1705 + k₂ * (k₂ + 1) / 2).Prime ∧ (1705 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨7, 8, 12, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1706 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (1706 + k₁ * (k₁ + 1) / 2).Prime ∧ (1706 + k₂ * (k₂ + 1) / 2).Prime ∧ (1706 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨2, 5, 14, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1707 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (1707 + k₁ * (k₁ + 1) / 2).Prime ∧ (1707 + k₂ * (k₂ + 1) / 2).Prime ∧ (1707 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨28, 31, 88, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1708 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (1708 + k₁ * (k₁ + 1) / 2).Prime ∧ (1708 + k₂ * (k₂ + 1) / 2).Prime ∧ (1708 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨1, 5, 9, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1709 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (1709 + k₁ * (k₁ + 1) / 2).Prime ∧ (1709 + k₂ * (k₂ + 1) / 2).Prime ∧ (1709 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨12, 27, 32, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1710 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (1710 + k₁ * (k₁ + 1) / 2).Prime ∧ (1710 + k₂ * (k₂ + 1) / 2).Prime ∧ (1710 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨13, 46, 82, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1711 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (1711 + k₁ * (k₁ + 1) / 2).Prime ∧ (1711 + k₂ * (k₂ + 1) / 2).Prime ∧ (1711 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨4, 8, 11, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1712 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (1712 + k₁ * (k₁ + 1) / 2).Prime ∧ (1712 + k₂ * (k₂ + 1) / 2).Prime ∧ (1712 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨6, 26, 33, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1713 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (1713 + k₁ * (k₁ + 1) / 2).Prime ∧ (1713 + k₂ * (k₂ + 1) / 2).Prime ∧ (1713 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨4, 7, 43, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1714 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (1714 + k₁ * (k₁ + 1) / 2).Prime ∧ (1714 + k₂ * (k₂ + 1) / 2).Prime ∧ (1714 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨9, 17, 25, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1715 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (1715 + k₁ * (k₁ + 1) / 2).Prime ∧ (1715 + k₂ * (k₂ + 1) / 2).Prime ∧ (1715 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨3, 32, 36, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1716 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (1716 + k₁ * (k₁ + 1) / 2).Prime ∧ (1716 + k₂ * (k₂ + 1) / 2).Prime ∧ (1716 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨34, 46, 61, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1717 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (1717 + k₁ * (k₁ + 1) / 2).Prime ∧ (1717 + k₂ * (k₂ + 1) / 2).Prime ∧ (1717 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨3, 8, 11, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1718 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (1718 + k₁ * (k₁ + 1) / 2).Prime ∧ (1718 + k₂ * (k₂ + 1) / 2).Prime ∧ (1718 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨2, 5, 14, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1719 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (1719 + k₁ * (k₁ + 1) / 2).Prime ∧ (1719 + k₂ * (k₂ + 1) / 2).Prime ∧ (1719 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨7, 40, 55, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1720 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (1720 + k₁ * (k₁ + 1) / 2).Prime ∧ (1720 + k₂ * (k₂ + 1) / 2).Prime ∧ (1720 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨1, 2, 6, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1721 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (1721 + k₁ * (k₁ + 1) / 2).Prime ∧ (1721 + k₂ * (k₂ + 1) / 2).Prime ∧ (1721 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨11, 20, 23, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1722 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (1722 + k₁ * (k₁ + 1) / 2).Prime ∧ (1722 + k₂ * (k₂ + 1) / 2).Prime ∧ (1722 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨1, 10, 46, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1723 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (1723 + k₁ * (k₁ + 1) / 2).Prime ∧ (1723 + k₂ * (k₂ + 1) / 2).Prime ∧ (1723 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨4, 8, 11, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1724 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (1724 + k₁ * (k₁ + 1) / 2).Prime ∧ (1724 + k₂ * (k₂ + 1) / 2).Prime ∧ (1724 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨17, 50, 54, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1725 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (1725 + k₁ * (k₁ + 1) / 2).Prime ∧ (1725 + k₂ * (k₂ + 1) / 2).Prime ∧ (1725 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨7, 16, 28, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1726 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (1726 + k₁ * (k₁ + 1) / 2).Prime ∧ (1726 + k₂ * (k₂ + 1) / 2).Prime ∧ (1726 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨5, 6, 14, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1727 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (1727 + k₁ * (k₁ + 1) / 2).Prime ∧ (1727 + k₂ * (k₂ + 1) / 2).Prime ∧ (1727 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨3, 15, 23, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1728 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (1728 + k₁ * (k₁ + 1) / 2).Prime ∧ (1728 + k₂ * (k₂ + 1) / 2).Prime ∧ (1728 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨10, 25, 49, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1729 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (1729 + k₁ * (k₁ + 1) / 2).Prime ∧ (1729 + k₂ * (k₂ + 1) / 2).Prime ∧ (1729 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨24, 40, 44, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1730 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (1730 + k₁ * (k₁ + 1) / 2).Prime ∧ (1730 + k₂ * (k₂ + 1) / 2).Prime ∧ (1730 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨2, 18, 26, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1731 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (1731 + k₁ * (k₁ + 1) / 2).Prime ∧ (1731 + k₂ * (k₂ + 1) / 2).Prime ∧ (1731 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨4, 7, 16, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1732 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (1732 + k₁ * (k₁ + 1) / 2).Prime ∧ (1732 + k₂ * (k₂ + 1) / 2).Prime ∧ (1732 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨1, 5, 6, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1733 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (1733 + k₁ * (k₁ + 1) / 2).Prime ∧ (1733 + k₂ * (k₂ + 1) / 2).Prime ∧ (1733 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨12, 27, 36, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1734 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (1734 + k₁ * (k₁ + 1) / 2).Prime ∧ (1734 + k₂ * (k₂ + 1) / 2).Prime ∧ (1734 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨10, 22, 37, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1735 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (1735 + k₁ * (k₁ + 1) / 2).Prime ∧ (1735 + k₂ * (k₂ + 1) / 2).Prime ∧ (1735 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨3, 11, 16, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1736 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (1736 + k₁ * (k₁ + 1) / 2).Prime ∧ (1736 + k₂ * (k₂ + 1) / 2).Prime ∧ (1736 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨17, 18, 26, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1737 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (1737 + k₁ * (k₁ + 1) / 2).Prime ∧ (1737 + k₂ * (k₂ + 1) / 2).Prime ∧ (1737 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨4, 16, 28, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1738 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (1738 + k₁ * (k₁ + 1) / 2).Prime ∧ (1738 + k₂ * (k₂ + 1) / 2).Prime ∧ (1738 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨2, 5, 6, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1739 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (1739 + k₁ * (k₁ + 1) / 2).Prime ∧ (1739 + k₂ * (k₂ + 1) / 2).Prime ∧ (1739 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨20, 24, 32, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1740 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (1740 + k₁ * (k₁ + 1) / 2).Prime ∧ (1740 + k₂ * (k₂ + 1) / 2).Prime ∧ (1740 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨1, 13, 22, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1741 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (1741 + k₁ * (k₁ + 1) / 2).Prime ∧ (1741 + k₂ * (k₂ + 1) / 2).Prime ∧ (1741 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨3, 8, 15, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1742 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (1742 + k₁ * (k₁ + 1) / 2).Prime ∧ (1742 + k₂ * (k₂ + 1) / 2).Prime ∧ (1742 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨9, 14, 18, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1743 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (1743 + k₁ * (k₁ + 1) / 2).Prime ∧ (1743 + k₂ * (k₂ + 1) / 2).Prime ∧ (1743 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨4, 16, 19, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1744 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (1744 + k₁ * (k₁ + 1) / 2).Prime ∧ (1744 + k₂ * (k₂ + 1) / 2).Prime ∧ (1744 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨2, 5, 9, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1745 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (1745 + k₁ * (k₁ + 1) / 2).Prime ∧ (1745 + k₂ * (k₂ + 1) / 2).Prime ∧ (1745 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨11, 12, 32, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1746 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (1746 + k₁ * (k₁ + 1) / 2).Prime ∧ (1746 + k₂ * (k₂ + 1) / 2).Prime ∧ (1746 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨1, 10, 22, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1747 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (1747 + k₁ * (k₁ + 1) / 2).Prime ∧ (1747 + k₂ * (k₂ + 1) / 2).Prime ∧ (1747 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨3, 8, 15, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1748 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (1748 + k₁ * (k₁ + 1) / 2).Prime ∧ (1748 + k₂ * (k₂ + 1) / 2).Prime ∧ (1748 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨17, 21, 26, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1749 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (1749 + k₁ * (k₁ + 1) / 2).Prime ∧ (1749 + k₂ * (k₂ + 1) / 2).Prime ∧ (1749 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨4, 7, 67, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1750 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (1750 + k₁ * (k₁ + 1) / 2).Prime ∧ (1750 + k₂ * (k₂ + 1) / 2).Prime ∧ (1750 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨2, 22, 33, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1751 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (1751 + k₁ * (k₁ + 1) / 2).Prime ∧ (1751 + k₂ * (k₂ + 1) / 2).Prime ∧ (1751 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨8, 15, 23, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1752 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (1752 + k₁ * (k₁ + 1) / 2).Prime ∧ (1752 + k₂ * (k₂ + 1) / 2).Prime ∧ (1752 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨1, 34, 46, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1753 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (1753 + k₁ * (k₁ + 1) / 2).Prime ∧ (1753 + k₂ * (k₂ + 1) / 2).Prime ∧ (1753 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨3, 8, 12, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1754 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (1754 + k₁ * (k₁ + 1) / 2).Prime ∧ (1754 + k₂ * (k₂ + 1) / 2).Prime ∧ (1754 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨17, 42, 45, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1755 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (1755 + k₁ * (k₁ + 1) / 2).Prime ∧ (1755 + k₂ * (k₂ + 1) / 2).Prime ∧ (1755 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨7, 28, 31, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1756 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (1756 + k₁ * (k₁ + 1) / 2).Prime ∧ (1756 + k₂ * (k₂ + 1) / 2).Prime ∧ (1756 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨2, 6, 9, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1757 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (1757 + k₁ * (k₁ + 1) / 2).Prime ∧ (1757 + k₂ * (k₂ + 1) / 2).Prime ∧ (1757 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨11, 15, 36, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1758 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (1758 + k₁ * (k₁ + 1) / 2).Prime ∧ (1758 + k₂ * (k₂ + 1) / 2).Prime ∧ (1758 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨1, 22, 25, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1759 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (1759 + k₁ * (k₁ + 1) / 2).Prime ∧ (1759 + k₂ * (k₂ + 1) / 2).Prime ∧ (1759 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨7, 15, 19, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1760 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (1760 + k₁ * (k₁ + 1) / 2).Prime ∧ (1760 + k₂ * (k₂ + 1) / 2).Prime ∧ (1760 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨17, 18, 26, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1761 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (1761 + k₁ * (k₁ + 1) / 2).Prime ∧ (1761 + k₂ * (k₂ + 1) / 2).Prime ∧ (1761 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨7, 19, 43, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1762 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (1762 + k₁ * (k₁ + 1) / 2).Prime ∧ (1762 + k₂ * (k₂ + 1) / 2).Prime ∧ (1762 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨5, 6, 14, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1763 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (1763 + k₁ * (k₁ + 1) / 2).Prime ∧ (1763 + k₂ * (k₂ + 1) / 2).Prime ∧ (1763 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨20, 23, 24, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1764 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (1764 + k₁ * (k₁ + 1) / 2).Prime ∧ (1764 + k₂ * (k₂ + 1) / 2).Prime ∧ (1764 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨22, 25, 37, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1765 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (1765 + k₁ * (k₁ + 1) / 2).Prime ∧ (1765 + k₂ * (k₂ + 1) / 2).Prime ∧ (1765 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨8, 11, 16, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1766 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (1766 + k₁ * (k₁ + 1) / 2).Prime ∧ (1766 + k₂ * (k₂ + 1) / 2).Prime ∧ (1766 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨6, 9, 14, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1767 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (1767 + k₁ * (k₁ + 1) / 2).Prime ∧ (1767 + k₂ * (k₂ + 1) / 2).Prime ∧ (1767 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨4, 43, 55, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1768 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (1768 + k₁ * (k₁ + 1) / 2).Prime ∧ (1768 + k₂ * (k₂ + 1) / 2).Prime ∧ (1768 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨5, 6, 10, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1769 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (1769 + k₁ * (k₁ + 1) / 2).Prime ∧ (1769 + k₂ * (k₂ + 1) / 2).Prime ∧ (1769 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨12, 15, 20, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1770 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (1770 + k₁ * (k₁ + 1) / 2).Prime ∧ (1770 + k₂ * (k₂ + 1) / 2).Prime ∧ (1770 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨13, 37, 46, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1771 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (1771 + k₁ * (k₁ + 1) / 2).Prime ∧ (1771 + k₂ * (k₂ + 1) / 2).Prime ∧ (1771 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨3, 16, 31, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1772 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (1772 + k₁ * (k₁ + 1) / 2).Prime ∧ (1772 + k₂ * (k₂ + 1) / 2).Prime ∧ (1772 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨5, 14, 21, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1773 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (1773 + k₁ * (k₁ + 1) / 2).Prime ∧ (1773 + k₂ * (k₂ + 1) / 2).Prime ∧ (1773 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨4, 7, 28, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1774 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (1774 + k₁ * (k₁ + 1) / 2).Prime ∧ (1774 + k₂ * (k₂ + 1) / 2).Prime ∧ (1774 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨2, 5, 14, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1775 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (1775 + k₁ * (k₁ + 1) / 2).Prime ∧ (1775 + k₂ * (k₂ + 1) / 2).Prime ∧ (1775 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨8, 27, 36, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1776 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (1776 + k₁ * (k₁ + 1) / 2).Prime ∧ (1776 + k₂ * (k₂ + 1) / 2).Prime ∧ (1776 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨1, 10, 13, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1777 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (1777 + k₁ * (k₁ + 1) / 2).Prime ∧ (1777 + k₂ * (k₂ + 1) / 2).Prime ∧ (1777 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨3, 4, 16, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1778 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (1778 + k₁ * (k₁ + 1) / 2).Prime ∧ (1778 + k₂ * (k₂ + 1) / 2).Prime ∧ (1778 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨9, 17, 18, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1779 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (1779 + k₁ * (k₁ + 1) / 2).Prime ∧ (1779 + k₂ * (k₂ + 1) / 2).Prime ∧ (1779 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨4, 55, 67, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1780 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (1780 + k₁ * (k₁ + 1) / 2).Prime ∧ (1780 + k₂ * (k₂ + 1) / 2).Prime ∧ (1780 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨2, 6, 13, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1781 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (1781 + k₁ * (k₁ + 1) / 2).Prime ∧ (1781 + k₂ * (k₂ + 1) / 2).Prime ∧ (1781 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨3, 11, 15, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1782 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (1782 + k₁ * (k₁ + 1) / 2).Prime ∧ (1782 + k₂ * (k₂ + 1) / 2).Prime ∧ (1782 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨1, 13, 34, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1783 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (1783 + k₁ * (k₁ + 1) / 2).Prime ∧ (1783 + k₂ * (k₂ + 1) / 2).Prime ∧ (1783 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨3, 7, 12, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1784 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (1784 + k₁ * (k₁ + 1) / 2).Prime ∧ (1784 + k₂ * (k₂ + 1) / 2).Prime ∧ (1784 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨2, 14, 42, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1785 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (1785 + k₁ * (k₁ + 1) / 2).Prime ∧ (1785 + k₂ * (k₂ + 1) / 2).Prime ∧ (1785 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨31, 43, 52, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1786 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (1786 + k₁ * (k₁ + 1) / 2).Prime ∧ (1786 + k₂ * (k₂ + 1) / 2).Prime ∧ (1786 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨1, 2, 5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1787 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (1787 + k₁ * (k₁ + 1) / 2).Prime ∧ (1787 + k₂ * (k₂ + 1) / 2).Prime ∧ (1787 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨8, 15, 20, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1788 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (1788 + k₁ * (k₁ + 1) / 2).Prime ∧ (1788 + k₂ * (k₂ + 1) / 2).Prime ∧ (1788 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨1, 13, 25, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1789 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (1789 + k₁ * (k₁ + 1) / 2).Prime ∧ (1789 + k₂ * (k₂ + 1) / 2).Prime ∧ (1789 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨12, 19, 20, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1790 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (1790 + k₁ * (k₁ + 1) / 2).Prime ∧ (1790 + k₂ * (k₂ + 1) / 2).Prime ∧ (1790 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨6, 26, 33, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1791 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (1791 + k₁ * (k₁ + 1) / 2).Prime ∧ (1791 + k₂ * (k₂ + 1) / 2).Prime ∧ (1791 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨4, 31, 52, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1792 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (1792 + k₁ * (k₁ + 1) / 2).Prime ∧ (1792 + k₂ * (k₂ + 1) / 2).Prime ∧ (1792 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨10, 26, 50, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1793 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (1793 + k₁ * (k₁ + 1) / 2).Prime ∧ (1793 + k₂ * (k₂ + 1) / 2).Prime ∧ (1793 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨12, 15, 20, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1794 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (1794 + k₁ * (k₁ + 1) / 2).Prime ∧ (1794 + k₂ * (k₂ + 1) / 2).Prime ∧ (1794 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨34, 49, 82, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1795 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (1795 + k₁ * (k₁ + 1) / 2).Prime ∧ (1795 + k₂ * (k₂ + 1) / 2).Prime ∧ (1795 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨3, 7, 8, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1796 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (1796 + k₁ * (k₁ + 1) / 2).Prime ∧ (1796 + k₂ * (k₂ + 1) / 2).Prime ∧ (1796 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨5, 14, 17, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1797 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (1797 + k₁ * (k₁ + 1) / 2).Prime ∧ (1797 + k₂ * (k₂ + 1) / 2).Prime ∧ (1797 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨16, 19, 28, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1798 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (1798 + k₁ * (k₁ + 1) / 2).Prime ∧ (1798 + k₂ * (k₂ + 1) / 2).Prime ∧ (1798 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨2, 13, 17, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1799 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (1799 + k₁ * (k₁ + 1) / 2).Prime ∧ (1799 + k₂ * (k₂ + 1) / 2).Prime ∧ (1799 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨12, 24, 39, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1800 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (1800 + k₁ * (k₁ + 1) / 2).Prime ∧ (1800 + k₂ * (k₂ + 1) / 2).Prime ∧ (1800 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨1, 22, 37, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1801 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (1801 + k₁ * (k₁ + 1) / 2).Prime ∧ (1801 + k₂ * (k₂ + 1) / 2).Prime ∧ (1801 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨4, 11, 12, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1802 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (1802 + k₁ * (k₁ + 1) / 2).Prime ∧ (1802 + k₂ * (k₂ + 1) / 2).Prime ∧ (1802 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨6, 9, 14, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1803 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (1803 + k₁ * (k₁ + 1) / 2).Prime ∧ (1803 + k₂ * (k₂ + 1) / 2).Prime ∧ (1803 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨7, 19, 43, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1804 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (1804 + k₁ * (k₁ + 1) / 2).Prime ∧ (1804 + k₂ * (k₂ + 1) / 2).Prime ∧ (1804 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨25, 29, 30, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1805 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (1805 + k₁ * (k₁ + 1) / 2).Prime ∧ (1805 + k₂ * (k₂ + 1) / 2).Prime ∧ (1805 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨3, 11, 23, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1806 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (1806 + k₁ * (k₁ + 1) / 2).Prime ∧ (1806 + k₂ * (k₂ + 1) / 2).Prime ∧ (1806 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨10, 25, 46, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1807 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (1807 + k₁ * (k₁ + 1) / 2).Prime ∧ (1807 + k₂ * (k₂ + 1) / 2).Prime ∧ (1807 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨11, 19, 20, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1808 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (1808 + k₁ * (k₁ + 1) / 2).Prime ∧ (1808 + k₂ * (k₂ + 1) / 2).Prime ∧ (1808 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨2, 5, 14, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1809 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (1809 + k₁ * (k₁ + 1) / 2).Prime ∧ (1809 + k₂ * (k₂ + 1) / 2).Prime ∧ (1809 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨19, 52, 64, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1810 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (1810 + k₁ * (k₁ + 1) / 2).Prime ∧ (1810 + k₂ * (k₂ + 1) / 2).Prime ∧ (1810 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨1, 6, 13, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1811 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (1811 + k₁ * (k₁ + 1) / 2).Prime ∧ (1811 + k₂ * (k₂ + 1) / 2).Prime ∧ (1811 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨8, 11, 12, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1812 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (1812 + k₁ * (k₁ + 1) / 2).Prime ∧ (1812 + k₂ * (k₂ + 1) / 2).Prime ∧ (1812 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨10, 25, 49, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1813 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (1813 + k₁ * (k₁ + 1) / 2).Prime ∧ (1813 + k₂ * (k₂ + 1) / 2).Prime ∧ (1813 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨4, 11, 15, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1814 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (1814 + k₁ * (k₁ + 1) / 2).Prime ∧ (1814 + k₂ * (k₂ + 1) / 2).Prime ∧ (1814 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨50, 54, 57, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1815 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (1815 + k₁ * (k₁ + 1) / 2).Prime ∧ (1815 + k₂ * (k₂ + 1) / 2).Prime ∧ (1815 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨16, 28, 31, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1816 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (1816 + k₁ * (k₁ + 1) / 2).Prime ∧ (1816 + k₂ * (k₂ + 1) / 2).Prime ∧ (1816 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨5, 9, 10, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1817 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (1817 + k₁ * (k₁ + 1) / 2).Prime ∧ (1817 + k₂ * (k₂ + 1) / 2).Prime ∧ (1817 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨3, 20, 35, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1818 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (1818 + k₁ * (k₁ + 1) / 2).Prime ∧ (1818 + k₂ * (k₂ + 1) / 2).Prime ∧ (1818 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨10, 25, 37, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1819 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (1819 + k₁ * (k₁ + 1) / 2).Prime ∧ (1819 + k₂ * (k₂ + 1) / 2).Prime ∧ (1819 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨7, 20, 32, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1820 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (1820 + k₁ * (k₁ + 1) / 2).Prime ∧ (1820 + k₂ * (k₂ + 1) / 2).Prime ∧ (1820 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨2, 17, 33, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private theorem block_1671_1695 (n : ℕ) (hlo : 1671 ≤ n) (hhi : n ≤ 1695) (h0 : 1 ≤ n) :
    ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (n + k₁ * (k₁ + 1) / 2).Prime ∧ (n + k₂ * (k₂ + 1) / 2).Prime ∧ (n + k₃ * (k₃ + 1) / 2).Prime := by
  interval_cases n
  · exact exists_1671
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
private theorem block_1696_1720 (n : ℕ) (hlo : 1696 ≤ n) (hhi : n ≤ 1720) (h0 : 1 ≤ n) :
    ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (n + k₁ * (k₁ + 1) / 2).Prime ∧ (n + k₂ * (k₂ + 1) / 2).Prime ∧ (n + k₃ * (k₃ + 1) / 2).Prime := by
  interval_cases n
  · exact exists_1696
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
private theorem block_1721_1745 (n : ℕ) (hlo : 1721 ≤ n) (hhi : n ≤ 1745) (h0 : 1 ≤ n) :
    ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (n + k₁ * (k₁ + 1) / 2).Prime ∧ (n + k₂ * (k₂ + 1) / 2).Prime ∧ (n + k₃ * (k₃ + 1) / 2).Prime := by
  interval_cases n
  · exact exists_1721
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
private theorem block_1746_1770 (n : ℕ) (hlo : 1746 ≤ n) (hhi : n ≤ 1770) (h0 : 1 ≤ n) :
    ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (n + k₁ * (k₁ + 1) / 2).Prime ∧ (n + k₂ * (k₂ + 1) / 2).Prime ∧ (n + k₃ * (k₃ + 1) / 2).Prime := by
  interval_cases n
  · exact exists_1746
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
private theorem block_1771_1795 (n : ℕ) (hlo : 1771 ≤ n) (hhi : n ≤ 1795) (h0 : 1 ≤ n) :
    ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (n + k₁ * (k₁ + 1) / 2).Prime ∧ (n + k₂ * (k₂ + 1) / 2).Prime ∧ (n + k₃ * (k₃ + 1) / 2).Prime := by
  interval_cases n
  · exact exists_1771
  · exact exists_1772
  · exact exists_1773
  · exact exists_1774
  · exact exists_1775
  · exact exists_1776
  · exact exists_1777
  · exact exists_1778
  · exact exists_1779
  · exact exists_1780
  · exact exists_1781
  · exact exists_1782
  · exact exists_1783
  · exact exists_1784
  · exact exists_1785
  · exact exists_1786
  · exact exists_1787
  · exact exists_1788
  · exact exists_1789
  · exact exists_1790
  · exact exists_1791
  · exact exists_1792
  · exact exists_1793
  · exact exists_1794
  · exact exists_1795
private theorem block_1796_1820 (n : ℕ) (hlo : 1796 ≤ n) (hhi : n ≤ 1820) (h0 : 1 ≤ n) :
    ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (n + k₁ * (k₁ + 1) / 2).Prime ∧ (n + k₂ * (k₂ + 1) / 2).Prime ∧ (n + k₃ * (k₃ + 1) / 2).Prime := by
  interval_cases n
  · exact exists_1796
  · exact exists_1797
  · exact exists_1798
  · exact exists_1799
  · exact exists_1800
  · exact exists_1801
  · exact exists_1802
  · exact exists_1803
  · exact exists_1804
  · exact exists_1805
  · exact exists_1806
  · exact exists_1807
  · exact exists_1808
  · exact exists_1809
  · exact exists_1810
  · exact exists_1811
  · exact exists_1812
  · exact exists_1813
  · exact exists_1814
  · exact exists_1815
  · exact exists_1816
  · exact exists_1817
  · exact exists_1818
  · exact exists_1819
  · exact exists_1820

private theorem of_range (n : ℕ) (hlo : 1671 ≤ n) (hN : n ≤ 1820) (h0 : 1 ≤ n) :
    ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (n + k₁ * (k₁ + 1) / 2).Prime ∧ (n + k₂ * (k₂ + 1) / 2).Prime ∧ (n + k₃ * (k₃ + 1) / 2).Prime := by
  rcases Nat.lt_or_ge n 1696 with h1696 | h1696
  · exact block_1671_1695 n hlo (Nat.lt_succ_iff.mp h1696) h0
  rcases Nat.lt_or_ge n 1721 with h1721 | h1721
  · exact block_1696_1720 n h1696 (Nat.lt_succ_iff.mp h1721) h0
  rcases Nat.lt_or_ge n 1746 with h1746 | h1746
  · exact block_1721_1745 n h1721 (Nat.lt_succ_iff.mp h1746) h0
  rcases Nat.lt_or_ge n 1771 with h1771 | h1771
  · exact block_1746_1770 n h1746 (Nat.lt_succ_iff.mp h1771) h0
  rcases Nat.lt_or_ge n 1796 with h1796 | h1796
  · exact block_1771_1795 n h1771 (Nat.lt_succ_iff.mp h1796) h0
  exact block_1796_1820 n h1796 hN h0

def H1 : Prop := ∀ n : ℕ, 1670 < n → n ≤ 1820 → 1 ≤ n → ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (n + k₁ * (k₁ + 1) / 2).Prime ∧ (n + k₂ * (k₂ + 1) / 2).Prime ∧ (n + k₃ * (k₃ + 1) / 2).Prime

def H2 : Prop := ∀ n : ℕ, 1820 < n → 1 ≤ n → ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (n + k₁ * (k₁ + 1) / 2).Prime ∧ (n + k₂ * (k₂ + 1) / 2).Prime ∧ (n + k₃ * (k₃ + 1) / 2).Prime

theorem H1_holds : H1 := by
  intro n hlo hhi h0
  have hl : 1671 ≤ n := by omega
  exact of_range n hl hhi h0

theorem main : H1 → H2 → OMA.R_oeis_a249113_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 n hlo a0
  by_cases hle : n ≤ 1820
  · exact h1 n hlo hle a0
  · exact h2 n (by omega) a0

end OMA.R_oeis_a249113_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

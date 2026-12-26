import OMAReductions.R_oeis_a144559_R1_H2_R1_H2_R1_H2_R1_H2_R1
import Mathlib

/-! Threshold split for H2 of oeis-a144559.R1.H2.R1.H2.R1.H2.R1.H2.R1 at n = 1754 (cases in [1605, 1754]). -/

namespace OMA.R_oeis_a144559_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

private theorem exists_1605 (_h4 : 4 < 1605) (_hlo : 1004 < 1605) :
    ∃ p a b : ℕ, p.Prime ∧ p ≠ 2 ∧ Odd (Nat.fib a) ∧ 0 < Nat.fib b ∧ p + Nat.fib a + Nat.fib b = 1605 := by
  refine ⟨1601, 1, 4, by norm_num, by norm_num, ?_, ?_, by norm_num⟩
  rw [show Nat.fib 1 = 1 by decide]
  decide
  rw [show Nat.fib 4 = 3 by decide]
  decide
private theorem exists_1606 (_h4 : 4 < 1606) (_hlo : 1004 < 1606) :
    ∃ p a b : ℕ, p.Prime ∧ p ≠ 2 ∧ Odd (Nat.fib a) ∧ 0 < Nat.fib b ∧ p + Nat.fib a + Nat.fib b = 1606 := by
  refine ⟨1597, 1, 6, by norm_num, by norm_num, ?_, ?_, by norm_num⟩
  rw [show Nat.fib 1 = 1 by decide]
  decide
  rw [show Nat.fib 6 = 8 by decide]
  decide
private theorem exists_1607 (_h4 : 4 < 1607) (_hlo : 1004 < 1607) :
    ∃ p a b : ℕ, p.Prime ∧ p ≠ 2 ∧ Odd (Nat.fib a) ∧ 0 < Nat.fib b ∧ p + Nat.fib a + Nat.fib b = 1607 := by
  refine ⟨1601, 1, 5, by norm_num, by norm_num, ?_, ?_, by norm_num⟩
  rw [show Nat.fib 1 = 1 by decide]
  decide
  rw [show Nat.fib 5 = 5 by decide]
  decide
private theorem exists_1608 (_h4 : 4 < 1608) (_hlo : 1004 < 1608) :
    ∃ p a b : ℕ, p.Prime ∧ p ≠ 2 ∧ Odd (Nat.fib a) ∧ 0 < Nat.fib b ∧ p + Nat.fib a + Nat.fib b = 1608 := by
  refine ⟨997, 1, 15, by norm_num, by norm_num, ?_, ?_, by norm_num⟩
  rw [show Nat.fib 1 = 1 by decide]
  decide
  rw [show Nat.fib 15 = 610 by decide]
  decide
private theorem exists_1609 (_h4 : 4 < 1609) (_hlo : 1004 < 1609) :
    ∃ p a b : ℕ, p.Prime ∧ p ≠ 2 ∧ Odd (Nat.fib a) ∧ 0 < Nat.fib b ∧ p + Nat.fib a + Nat.fib b = 1609 := by
  refine ⟨1607, 1, 1, by norm_num, by norm_num, ?_, ?_, by norm_num⟩
  rw [show Nat.fib 1 = 1 by decide]
  decide
  rw [show Nat.fib 1 = 1 by decide]
  decide
private theorem exists_1610 (_h4 : 4 < 1610) (_hlo : 1004 < 1610) :
    ∃ p a b : ℕ, p.Prime ∧ p ≠ 2 ∧ Odd (Nat.fib a) ∧ 0 < Nat.fib b ∧ p + Nat.fib a + Nat.fib b = 1610 := by
  refine ⟨1607, 1, 3, by norm_num, by norm_num, ?_, ?_, by norm_num⟩
  rw [show Nat.fib 1 = 1 by decide]
  decide
  rw [show Nat.fib 3 = 2 by decide]
  decide
private theorem exists_1611 (_h4 : 4 < 1611) (_hlo : 1004 < 1611) :
    ∃ p a b : ℕ, p.Prime ∧ p ≠ 2 ∧ Odd (Nat.fib a) ∧ 0 < Nat.fib b ∧ p + Nat.fib a + Nat.fib b = 1611 := by
  refine ⟨1609, 1, 1, by norm_num, by norm_num, ?_, ?_, by norm_num⟩
  rw [show Nat.fib 1 = 1 by decide]
  decide
  rw [show Nat.fib 1 = 1 by decide]
  decide
private theorem exists_1612 (_h4 : 4 < 1612) (_hlo : 1004 < 1612) :
    ∃ p a b : ℕ, p.Prime ∧ p ≠ 2 ∧ Odd (Nat.fib a) ∧ 0 < Nat.fib b ∧ p + Nat.fib a + Nat.fib b = 1612 := by
  refine ⟨1609, 1, 3, by norm_num, by norm_num, ?_, ?_, by norm_num⟩
  rw [show Nat.fib 1 = 1 by decide]
  decide
  rw [show Nat.fib 3 = 2 by decide]
  decide
private theorem exists_1613 (_h4 : 4 < 1613) (_hlo : 1004 < 1613) :
    ∃ p a b : ℕ, p.Prime ∧ p ≠ 2 ∧ Odd (Nat.fib a) ∧ 0 < Nat.fib b ∧ p + Nat.fib a + Nat.fib b = 1613 := by
  refine ⟨1609, 1, 4, by norm_num, by norm_num, ?_, ?_, by norm_num⟩
  rw [show Nat.fib 1 = 1 by decide]
  decide
  rw [show Nat.fib 4 = 3 by decide]
  decide
private theorem exists_1614 (_h4 : 4 < 1614) (_hlo : 1004 < 1614) :
    ∃ p a b : ℕ, p.Prime ∧ p ≠ 2 ∧ Odd (Nat.fib a) ∧ 0 < Nat.fib b ∧ p + Nat.fib a + Nat.fib b = 1614 := by
  refine ⟨1579, 1, 9, by norm_num, by norm_num, ?_, ?_, by norm_num⟩
  rw [show Nat.fib 1 = 1 by decide]
  decide
  rw [show Nat.fib 9 = 34 by decide]
  decide
private theorem exists_1615 (_h4 : 4 < 1615) (_hlo : 1004 < 1615) :
    ∃ p a b : ℕ, p.Prime ∧ p ≠ 2 ∧ Odd (Nat.fib a) ∧ 0 < Nat.fib b ∧ p + Nat.fib a + Nat.fib b = 1615 := by
  refine ⟨1613, 1, 1, by norm_num, by norm_num, ?_, ?_, by norm_num⟩
  rw [show Nat.fib 1 = 1 by decide]
  decide
  rw [show Nat.fib 1 = 1 by decide]
  decide
private theorem exists_1616 (_h4 : 4 < 1616) (_hlo : 1004 < 1616) :
    ∃ p a b : ℕ, p.Prime ∧ p ≠ 2 ∧ Odd (Nat.fib a) ∧ 0 < Nat.fib b ∧ p + Nat.fib a + Nat.fib b = 1616 := by
  refine ⟨1613, 1, 3, by norm_num, by norm_num, ?_, ?_, by norm_num⟩
  rw [show Nat.fib 1 = 1 by decide]
  decide
  rw [show Nat.fib 3 = 2 by decide]
  decide
private theorem exists_1617 (_h4 : 4 < 1617) (_hlo : 1004 < 1617) :
    ∃ p a b : ℕ, p.Prime ∧ p ≠ 2 ∧ Odd (Nat.fib a) ∧ 0 < Nat.fib b ∧ p + Nat.fib a + Nat.fib b = 1617 := by
  refine ⟨1613, 1, 4, by norm_num, by norm_num, ?_, ?_, by norm_num⟩
  rw [show Nat.fib 1 = 1 by decide]
  decide
  rw [show Nat.fib 4 = 3 by decide]
  decide
private theorem exists_1618 (_h4 : 4 < 1618) (_hlo : 1004 < 1618) :
    ∃ p a b : ℕ, p.Prime ∧ p ≠ 2 ∧ Odd (Nat.fib a) ∧ 0 < Nat.fib b ∧ p + Nat.fib a + Nat.fib b = 1618 := by
  refine ⟨1609, 1, 6, by norm_num, by norm_num, ?_, ?_, by norm_num⟩
  rw [show Nat.fib 1 = 1 by decide]
  decide
  rw [show Nat.fib 6 = 8 by decide]
  decide
private theorem exists_1619 (_h4 : 4 < 1619) (_hlo : 1004 < 1619) :
    ∃ p a b : ℕ, p.Prime ∧ p ≠ 2 ∧ Odd (Nat.fib a) ∧ 0 < Nat.fib b ∧ p + Nat.fib a + Nat.fib b = 1619 := by
  refine ⟨1613, 1, 5, by norm_num, by norm_num, ?_, ?_, by norm_num⟩
  rw [show Nat.fib 1 = 1 by decide]
  decide
  rw [show Nat.fib 5 = 5 by decide]
  decide
private theorem exists_1620 (_h4 : 4 < 1620) (_hlo : 1004 < 1620) :
    ∃ p a b : ℕ, p.Prime ∧ p ≠ 2 ∧ Odd (Nat.fib a) ∧ 0 < Nat.fib b ∧ p + Nat.fib a + Nat.fib b = 1620 := by
  refine ⟨1009, 1, 15, by norm_num, by norm_num, ?_, ?_, by norm_num⟩
  rw [show Nat.fib 1 = 1 by decide]
  decide
  rw [show Nat.fib 15 = 610 by decide]
  decide
private theorem exists_1621 (_h4 : 4 < 1621) (_hlo : 1004 < 1621) :
    ∃ p a b : ℕ, p.Prime ∧ p ≠ 2 ∧ Odd (Nat.fib a) ∧ 0 < Nat.fib b ∧ p + Nat.fib a + Nat.fib b = 1621 := by
  refine ⟨1619, 1, 1, by norm_num, by norm_num, ?_, ?_, by norm_num⟩
  rw [show Nat.fib 1 = 1 by decide]
  decide
  rw [show Nat.fib 1 = 1 by decide]
  decide
private theorem exists_1622 (_h4 : 4 < 1622) (_hlo : 1004 < 1622) :
    ∃ p a b : ℕ, p.Prime ∧ p ≠ 2 ∧ Odd (Nat.fib a) ∧ 0 < Nat.fib b ∧ p + Nat.fib a + Nat.fib b = 1622 := by
  refine ⟨1619, 1, 3, by norm_num, by norm_num, ?_, ?_, by norm_num⟩
  rw [show Nat.fib 1 = 1 by decide]
  decide
  rw [show Nat.fib 3 = 2 by decide]
  decide
private theorem exists_1623 (_h4 : 4 < 1623) (_hlo : 1004 < 1623) :
    ∃ p a b : ℕ, p.Prime ∧ p ≠ 2 ∧ Odd (Nat.fib a) ∧ 0 < Nat.fib b ∧ p + Nat.fib a + Nat.fib b = 1623 := by
  refine ⟨1621, 1, 1, by norm_num, by norm_num, ?_, ?_, by norm_num⟩
  rw [show Nat.fib 1 = 1 by decide]
  decide
  rw [show Nat.fib 1 = 1 by decide]
  decide
private theorem exists_1624 (_h4 : 4 < 1624) (_hlo : 1004 < 1624) :
    ∃ p a b : ℕ, p.Prime ∧ p ≠ 2 ∧ Odd (Nat.fib a) ∧ 0 < Nat.fib b ∧ p + Nat.fib a + Nat.fib b = 1624 := by
  refine ⟨1621, 1, 3, by norm_num, by norm_num, ?_, ?_, by norm_num⟩
  rw [show Nat.fib 1 = 1 by decide]
  decide
  rw [show Nat.fib 3 = 2 by decide]
  decide
private theorem exists_1625 (_h4 : 4 < 1625) (_hlo : 1004 < 1625) :
    ∃ p a b : ℕ, p.Prime ∧ p ≠ 2 ∧ Odd (Nat.fib a) ∧ 0 < Nat.fib b ∧ p + Nat.fib a + Nat.fib b = 1625 := by
  refine ⟨1621, 1, 4, by norm_num, by norm_num, ?_, ?_, by norm_num⟩
  rw [show Nat.fib 1 = 1 by decide]
  decide
  rw [show Nat.fib 4 = 3 by decide]
  decide
private theorem exists_1626 (_h4 : 4 < 1626) (_hlo : 1004 < 1626) :
    ∃ p a b : ℕ, p.Prime ∧ p ≠ 2 ∧ Odd (Nat.fib a) ∧ 0 < Nat.fib b ∧ p + Nat.fib a + Nat.fib b = 1626 := by
  refine ⟨1481, 1, 12, by norm_num, by norm_num, ?_, ?_, by norm_num⟩
  rw [show Nat.fib 1 = 1 by decide]
  decide
  rw [show Nat.fib 12 = 144 by decide]
  decide
private theorem exists_1627 (_h4 : 4 < 1627) (_hlo : 1004 < 1627) :
    ∃ p a b : ℕ, p.Prime ∧ p ≠ 2 ∧ Odd (Nat.fib a) ∧ 0 < Nat.fib b ∧ p + Nat.fib a + Nat.fib b = 1627 := by
  refine ⟨1621, 1, 5, by norm_num, by norm_num, ?_, ?_, by norm_num⟩
  rw [show Nat.fib 1 = 1 by decide]
  decide
  rw [show Nat.fib 5 = 5 by decide]
  decide
private theorem exists_1628 (_h4 : 4 < 1628) (_hlo : 1004 < 1628) :
    ∃ p a b : ℕ, p.Prime ∧ p ≠ 2 ∧ Odd (Nat.fib a) ∧ 0 < Nat.fib b ∧ p + Nat.fib a + Nat.fib b = 1628 := by
  refine ⟨1619, 1, 6, by norm_num, by norm_num, ?_, ?_, by norm_num⟩
  rw [show Nat.fib 1 = 1 by decide]
  decide
  rw [show Nat.fib 6 = 8 by decide]
  decide
private theorem exists_1629 (_h4 : 4 < 1629) (_hlo : 1004 < 1629) :
    ∃ p a b : ℕ, p.Prime ∧ p ≠ 2 ∧ Odd (Nat.fib a) ∧ 0 < Nat.fib b ∧ p + Nat.fib a + Nat.fib b = 1629 := by
  refine ⟨1627, 1, 1, by norm_num, by norm_num, ?_, ?_, by norm_num⟩
  rw [show Nat.fib 1 = 1 by decide]
  decide
  rw [show Nat.fib 1 = 1 by decide]
  decide
private theorem exists_1630 (_h4 : 4 < 1630) (_hlo : 1004 < 1630) :
    ∃ p a b : ℕ, p.Prime ∧ p ≠ 2 ∧ Odd (Nat.fib a) ∧ 0 < Nat.fib b ∧ p + Nat.fib a + Nat.fib b = 1630 := by
  refine ⟨1627, 1, 3, by norm_num, by norm_num, ?_, ?_, by norm_num⟩
  rw [show Nat.fib 1 = 1 by decide]
  decide
  rw [show Nat.fib 3 = 2 by decide]
  decide
private theorem exists_1631 (_h4 : 4 < 1631) (_hlo : 1004 < 1631) :
    ∃ p a b : ℕ, p.Prime ∧ p ≠ 2 ∧ Odd (Nat.fib a) ∧ 0 < Nat.fib b ∧ p + Nat.fib a + Nat.fib b = 1631 := by
  refine ⟨1627, 1, 4, by norm_num, by norm_num, ?_, ?_, by norm_num⟩
  rw [show Nat.fib 1 = 1 by decide]
  decide
  rw [show Nat.fib 4 = 3 by decide]
  decide
private theorem exists_1632 (_h4 : 4 < 1632) (_hlo : 1004 < 1632) :
    ∃ p a b : ℕ, p.Prime ∧ p ≠ 2 ∧ Odd (Nat.fib a) ∧ 0 < Nat.fib b ∧ p + Nat.fib a + Nat.fib b = 1632 := by
  refine ⟨1597, 1, 9, by norm_num, by norm_num, ?_, ?_, by norm_num⟩
  rw [show Nat.fib 1 = 1 by decide]
  decide
  rw [show Nat.fib 9 = 34 by decide]
  decide
private theorem exists_1633 (_h4 : 4 < 1633) (_hlo : 1004 < 1633) :
    ∃ p a b : ℕ, p.Prime ∧ p ≠ 2 ∧ Odd (Nat.fib a) ∧ 0 < Nat.fib b ∧ p + Nat.fib a + Nat.fib b = 1633 := by
  refine ⟨1627, 1, 5, by norm_num, by norm_num, ?_, ?_, by norm_num⟩
  rw [show Nat.fib 1 = 1 by decide]
  decide
  rw [show Nat.fib 5 = 5 by decide]
  decide
private theorem exists_1634 (_h4 : 4 < 1634) (_hlo : 1004 < 1634) :
    ∃ p a b : ℕ, p.Prime ∧ p ≠ 2 ∧ Odd (Nat.fib a) ∧ 0 < Nat.fib b ∧ p + Nat.fib a + Nat.fib b = 1634 := by
  refine ⟨1489, 1, 12, by norm_num, by norm_num, ?_, ?_, by norm_num⟩
  rw [show Nat.fib 1 = 1 by decide]
  decide
  rw [show Nat.fib 12 = 144 by decide]
  decide
private theorem exists_1635 (_h4 : 4 < 1635) (_hlo : 1004 < 1635) :
    ∃ p a b : ℕ, p.Prime ∧ p ≠ 2 ∧ Odd (Nat.fib a) ∧ 0 < Nat.fib b ∧ p + Nat.fib a + Nat.fib b = 1635 := by
  refine ⟨1621, 1, 7, by norm_num, by norm_num, ?_, ?_, by norm_num⟩
  rw [show Nat.fib 1 = 1 by decide]
  decide
  rw [show Nat.fib 7 = 13 by decide]
  decide
private theorem exists_1636 (_h4 : 4 < 1636) (_hlo : 1004 < 1636) :
    ∃ p a b : ℕ, p.Prime ∧ p ≠ 2 ∧ Odd (Nat.fib a) ∧ 0 < Nat.fib b ∧ p + Nat.fib a + Nat.fib b = 1636 := by
  refine ⟨1627, 1, 6, by norm_num, by norm_num, ?_, ?_, by norm_num⟩
  rw [show Nat.fib 1 = 1 by decide]
  decide
  rw [show Nat.fib 6 = 8 by decide]
  decide
private theorem exists_1637 (_h4 : 4 < 1637) (_hlo : 1004 < 1637) :
    ∃ p a b : ℕ, p.Prime ∧ p ≠ 2 ∧ Odd (Nat.fib a) ∧ 0 < Nat.fib b ∧ p + Nat.fib a + Nat.fib b = 1637 := by
  refine ⟨1259, 1, 14, by norm_num, by norm_num, ?_, ?_, by norm_num⟩
  rw [show Nat.fib 1 = 1 by decide]
  decide
  rw [show Nat.fib 14 = 377 by decide]
  decide
private theorem exists_1638 (_h4 : 4 < 1638) (_hlo : 1004 < 1638) :
    ∃ p a b : ℕ, p.Prime ∧ p ≠ 2 ∧ Odd (Nat.fib a) ∧ 0 < Nat.fib b ∧ p + Nat.fib a + Nat.fib b = 1638 := by
  refine ⟨1493, 1, 12, by norm_num, by norm_num, ?_, ?_, by norm_num⟩
  rw [show Nat.fib 1 = 1 by decide]
  decide
  rw [show Nat.fib 12 = 144 by decide]
  decide
private theorem exists_1639 (_h4 : 4 < 1639) (_hlo : 1004 < 1639) :
    ∃ p a b : ℕ, p.Prime ∧ p ≠ 2 ∧ Odd (Nat.fib a) ∧ 0 < Nat.fib b ∧ p + Nat.fib a + Nat.fib b = 1639 := by
  refine ⟨1637, 1, 1, by norm_num, by norm_num, ?_, ?_, by norm_num⟩
  rw [show Nat.fib 1 = 1 by decide]
  decide
  rw [show Nat.fib 1 = 1 by decide]
  decide
private theorem exists_1640 (_h4 : 4 < 1640) (_hlo : 1004 < 1640) :
    ∃ p a b : ℕ, p.Prime ∧ p ≠ 2 ∧ Odd (Nat.fib a) ∧ 0 < Nat.fib b ∧ p + Nat.fib a + Nat.fib b = 1640 := by
  refine ⟨1637, 1, 3, by norm_num, by norm_num, ?_, ?_, by norm_num⟩
  rw [show Nat.fib 1 = 1 by decide]
  decide
  rw [show Nat.fib 3 = 2 by decide]
  decide
private theorem exists_1641 (_h4 : 4 < 1641) (_hlo : 1004 < 1641) :
    ∃ p a b : ℕ, p.Prime ∧ p ≠ 2 ∧ Odd (Nat.fib a) ∧ 0 < Nat.fib b ∧ p + Nat.fib a + Nat.fib b = 1641 := by
  refine ⟨1637, 1, 4, by norm_num, by norm_num, ?_, ?_, by norm_num⟩
  rw [show Nat.fib 1 = 1 by decide]
  decide
  rw [show Nat.fib 4 = 3 by decide]
  decide
private theorem exists_1642 (_h4 : 4 < 1642) (_hlo : 1004 < 1642) :
    ∃ p a b : ℕ, p.Prime ∧ p ≠ 2 ∧ Odd (Nat.fib a) ∧ 0 < Nat.fib b ∧ p + Nat.fib a + Nat.fib b = 1642 := by
  refine ⟨1607, 1, 9, by norm_num, by norm_num, ?_, ?_, by norm_num⟩
  rw [show Nat.fib 1 = 1 by decide]
  decide
  rw [show Nat.fib 9 = 34 by decide]
  decide
private theorem exists_1643 (_h4 : 4 < 1643) (_hlo : 1004 < 1643) :
    ∃ p a b : ℕ, p.Prime ∧ p ≠ 2 ∧ Odd (Nat.fib a) ∧ 0 < Nat.fib b ∧ p + Nat.fib a + Nat.fib b = 1643 := by
  refine ⟨1637, 1, 5, by norm_num, by norm_num, ?_, ?_, by norm_num⟩
  rw [show Nat.fib 1 = 1 by decide]
  decide
  rw [show Nat.fib 5 = 5 by decide]
  decide
private theorem exists_1644 (_h4 : 4 < 1644) (_hlo : 1004 < 1644) :
    ∃ p a b : ℕ, p.Prime ∧ p ≠ 2 ∧ Odd (Nat.fib a) ∧ 0 < Nat.fib b ∧ p + Nat.fib a + Nat.fib b = 1644 := by
  refine ⟨1609, 1, 9, by norm_num, by norm_num, ?_, ?_, by norm_num⟩
  rw [show Nat.fib 1 = 1 by decide]
  decide
  rw [show Nat.fib 9 = 34 by decide]
  decide
private theorem exists_1645 (_h4 : 4 < 1645) (_hlo : 1004 < 1645) :
    ∃ p a b : ℕ, p.Prime ∧ p ≠ 2 ∧ Odd (Nat.fib a) ∧ 0 < Nat.fib b ∧ p + Nat.fib a + Nat.fib b = 1645 := by
  refine ⟨47, 1, 17, by norm_num, by norm_num, ?_, ?_, by norm_num⟩
  rw [show Nat.fib 1 = 1 by decide]
  decide
  rw [show Nat.fib 17 = 1597 by decide]
  decide
private theorem exists_1646 (_h4 : 4 < 1646) (_hlo : 1004 < 1646) :
    ∃ p a b : ℕ, p.Prime ∧ p ≠ 2 ∧ Odd (Nat.fib a) ∧ 0 < Nat.fib b ∧ p + Nat.fib a + Nat.fib b = 1646 := by
  refine ⟨1637, 1, 6, by norm_num, by norm_num, ?_, ?_, by norm_num⟩
  rw [show Nat.fib 1 = 1 by decide]
  decide
  rw [show Nat.fib 6 = 8 by decide]
  decide
private theorem exists_1647 (_h4 : 4 < 1647) (_hlo : 1004 < 1647) :
    ∃ p a b : ℕ, p.Prime ∧ p ≠ 2 ∧ Odd (Nat.fib a) ∧ 0 < Nat.fib b ∧ p + Nat.fib a + Nat.fib b = 1647 := by
  refine ⟨659, 1, 16, by norm_num, by norm_num, ?_, ?_, by norm_num⟩
  rw [show Nat.fib 1 = 1 by decide]
  decide
  rw [show Nat.fib 16 = 987 by decide]
  decide
private theorem exists_1648 (_h4 : 4 < 1648) (_hlo : 1004 < 1648) :
    ∃ p a b : ℕ, p.Prime ∧ p ≠ 2 ∧ Odd (Nat.fib a) ∧ 0 < Nat.fib b ∧ p + Nat.fib a + Nat.fib b = 1648 := by
  refine ⟨1613, 1, 9, by norm_num, by norm_num, ?_, ?_, by norm_num⟩
  rw [show Nat.fib 1 = 1 by decide]
  decide
  rw [show Nat.fib 9 = 34 by decide]
  decide
private theorem exists_1649 (_h4 : 4 < 1649) (_hlo : 1004 < 1649) :
    ∃ p a b : ℕ, p.Prime ∧ p ≠ 2 ∧ Odd (Nat.fib a) ∧ 0 < Nat.fib b ∧ p + Nat.fib a + Nat.fib b = 1649 := by
  refine ⟨1627, 1, 8, by norm_num, by norm_num, ?_, ?_, by norm_num⟩
  rw [show Nat.fib 1 = 1 by decide]
  decide
  rw [show Nat.fib 8 = 21 by decide]
  decide
private theorem exists_1650 (_h4 : 4 < 1650) (_hlo : 1004 < 1650) :
    ∃ p a b : ℕ, p.Prime ∧ p ≠ 2 ∧ Odd (Nat.fib a) ∧ 0 < Nat.fib b ∧ p + Nat.fib a + Nat.fib b = 1650 := by
  refine ⟨1039, 1, 15, by norm_num, by norm_num, ?_, ?_, by norm_num⟩
  rw [show Nat.fib 1 = 1 by decide]
  decide
  rw [show Nat.fib 15 = 610 by decide]
  decide
private theorem exists_1651 (_h4 : 4 < 1651) (_hlo : 1004 < 1651) :
    ∃ p a b : ℕ, p.Prime ∧ p ≠ 2 ∧ Odd (Nat.fib a) ∧ 0 < Nat.fib b ∧ p + Nat.fib a + Nat.fib b = 1651 := by
  refine ⟨1637, 1, 7, by norm_num, by norm_num, ?_, ?_, by norm_num⟩
  rw [show Nat.fib 1 = 1 by decide]
  decide
  rw [show Nat.fib 7 = 13 by decide]
  decide
private theorem exists_1652 (_h4 : 4 < 1652) (_hlo : 1004 < 1652) :
    ∃ p a b : ℕ, p.Prime ∧ p ≠ 2 ∧ Odd (Nat.fib a) ∧ 0 < Nat.fib b ∧ p + Nat.fib a + Nat.fib b = 1652 := by
  refine ⟨1039, 4, 15, by norm_num, by norm_num, ?_, ?_, by norm_num⟩
  rw [show Nat.fib 4 = 3 by decide]
  decide
  rw [show Nat.fib 15 = 610 by decide]
  decide
private theorem exists_1653 (_h4 : 4 < 1653) (_hlo : 1004 < 1653) :
    ∃ p a b : ℕ, p.Prime ∧ p ≠ 2 ∧ Odd (Nat.fib a) ∧ 0 < Nat.fib b ∧ p + Nat.fib a + Nat.fib b = 1653 := by
  refine ⟨1597, 1, 10, by norm_num, by norm_num, ?_, ?_, by norm_num⟩
  rw [show Nat.fib 1 = 1 by decide]
  decide
  rw [show Nat.fib 10 = 55 by decide]
  decide
private theorem exists_1654 (_h4 : 4 < 1654) (_hlo : 1004 < 1654) :
    ∃ p a b : ℕ, p.Prime ∧ p ≠ 2 ∧ Odd (Nat.fib a) ∧ 0 < Nat.fib b ∧ p + Nat.fib a + Nat.fib b = 1654 := by
  refine ⟨1619, 1, 9, by norm_num, by norm_num, ?_, ?_, by norm_num⟩
  rw [show Nat.fib 1 = 1 by decide]
  decide
  rw [show Nat.fib 9 = 34 by decide]
  decide
private theorem exists_1655 (_h4 : 4 < 1655) (_hlo : 1004 < 1655) :
    ∃ p a b : ℕ, p.Prime ∧ p ≠ 2 ∧ Odd (Nat.fib a) ∧ 0 < Nat.fib b ∧ p + Nat.fib a + Nat.fib b = 1655 := by
  refine ⟨1277, 1, 14, by norm_num, by norm_num, ?_, ?_, by norm_num⟩
  rw [show Nat.fib 1 = 1 by decide]
  decide
  rw [show Nat.fib 14 = 377 by decide]
  decide
private theorem exists_1656 (_h4 : 4 < 1656) (_hlo : 1004 < 1656) :
    ∃ p a b : ℕ, p.Prime ∧ p ≠ 2 ∧ Odd (Nat.fib a) ∧ 0 < Nat.fib b ∧ p + Nat.fib a + Nat.fib b = 1656 := by
  refine ⟨1621, 1, 9, by norm_num, by norm_num, ?_, ?_, by norm_num⟩
  rw [show Nat.fib 1 = 1 by decide]
  decide
  rw [show Nat.fib 9 = 34 by decide]
  decide
private theorem exists_1657 (_h4 : 4 < 1657) (_hlo : 1004 < 1657) :
    ∃ p a b : ℕ, p.Prime ∧ p ≠ 2 ∧ Odd (Nat.fib a) ∧ 0 < Nat.fib b ∧ p + Nat.fib a + Nat.fib b = 1657 := by
  refine ⟨1601, 1, 10, by norm_num, by norm_num, ?_, ?_, by norm_num⟩
  rw [show Nat.fib 1 = 1 by decide]
  decide
  rw [show Nat.fib 10 = 55 by decide]
  decide
private theorem exists_1658 (_h4 : 4 < 1658) (_hlo : 1004 < 1658) :
    ∃ p a b : ℕ, p.Prime ∧ p ≠ 2 ∧ Odd (Nat.fib a) ∧ 0 < Nat.fib b ∧ p + Nat.fib a + Nat.fib b = 1658 := by
  refine ⟨1621, 4, 9, by norm_num, by norm_num, ?_, ?_, by norm_num⟩
  rw [show Nat.fib 4 = 3 by decide]
  decide
  rw [show Nat.fib 9 = 34 by decide]
  decide
private theorem exists_1659 (_h4 : 4 < 1659) (_hlo : 1004 < 1659) :
    ∃ p a b : ℕ, p.Prime ∧ p ≠ 2 ∧ Odd (Nat.fib a) ∧ 0 < Nat.fib b ∧ p + Nat.fib a + Nat.fib b = 1659 := by
  refine ⟨1657, 1, 1, by norm_num, by norm_num, ?_, ?_, by norm_num⟩
  rw [show Nat.fib 1 = 1 by decide]
  decide
  rw [show Nat.fib 1 = 1 by decide]
  decide
private theorem exists_1660 (_h4 : 4 < 1660) (_hlo : 1004 < 1660) :
    ∃ p a b : ℕ, p.Prime ∧ p ≠ 2 ∧ Odd (Nat.fib a) ∧ 0 < Nat.fib b ∧ p + Nat.fib a + Nat.fib b = 1660 := by
  refine ⟨1657, 1, 3, by norm_num, by norm_num, ?_, ?_, by norm_num⟩
  rw [show Nat.fib 1 = 1 by decide]
  decide
  rw [show Nat.fib 3 = 2 by decide]
  decide
private theorem exists_1661 (_h4 : 4 < 1661) (_hlo : 1004 < 1661) :
    ∃ p a b : ℕ, p.Prime ∧ p ≠ 2 ∧ Odd (Nat.fib a) ∧ 0 < Nat.fib b ∧ p + Nat.fib a + Nat.fib b = 1661 := by
  refine ⟨1657, 1, 4, by norm_num, by norm_num, ?_, ?_, by norm_num⟩
  rw [show Nat.fib 1 = 1 by decide]
  decide
  rw [show Nat.fib 4 = 3 by decide]
  decide
private theorem exists_1662 (_h4 : 4 < 1662) (_hlo : 1004 < 1662) :
    ∃ p a b : ℕ, p.Prime ∧ p ≠ 2 ∧ Odd (Nat.fib a) ∧ 0 < Nat.fib b ∧ p + Nat.fib a + Nat.fib b = 1662 := by
  refine ⟨1627, 1, 9, by norm_num, by norm_num, ?_, ?_, by norm_num⟩
  rw [show Nat.fib 1 = 1 by decide]
  decide
  rw [show Nat.fib 9 = 34 by decide]
  decide
private theorem exists_1663 (_h4 : 4 < 1663) (_hlo : 1004 < 1663) :
    ∃ p a b : ℕ, p.Prime ∧ p ≠ 2 ∧ Odd (Nat.fib a) ∧ 0 < Nat.fib b ∧ p + Nat.fib a + Nat.fib b = 1663 := by
  refine ⟨1657, 1, 5, by norm_num, by norm_num, ?_, ?_, by norm_num⟩
  rw [show Nat.fib 1 = 1 by decide]
  decide
  rw [show Nat.fib 5 = 5 by decide]
  decide
private theorem exists_1664 (_h4 : 4 < 1664) (_hlo : 1004 < 1664) :
    ∃ p a b : ℕ, p.Prime ∧ p ≠ 2 ∧ Odd (Nat.fib a) ∧ 0 < Nat.fib b ∧ p + Nat.fib a + Nat.fib b = 1664 := by
  refine ⟨1627, 4, 9, by norm_num, by norm_num, ?_, ?_, by norm_num⟩
  rw [show Nat.fib 4 = 3 by decide]
  decide
  rw [show Nat.fib 9 = 34 by decide]
  decide
private theorem exists_1665 (_h4 : 4 < 1665) (_hlo : 1004 < 1665) :
    ∃ p a b : ℕ, p.Prime ∧ p ≠ 2 ∧ Odd (Nat.fib a) ∧ 0 < Nat.fib b ∧ p + Nat.fib a + Nat.fib b = 1665 := by
  refine ⟨1663, 1, 1, by norm_num, by norm_num, ?_, ?_, by norm_num⟩
  rw [show Nat.fib 1 = 1 by decide]
  decide
  rw [show Nat.fib 1 = 1 by decide]
  decide
private theorem exists_1666 (_h4 : 4 < 1666) (_hlo : 1004 < 1666) :
    ∃ p a b : ℕ, p.Prime ∧ p ≠ 2 ∧ Odd (Nat.fib a) ∧ 0 < Nat.fib b ∧ p + Nat.fib a + Nat.fib b = 1666 := by
  refine ⟨1663, 1, 3, by norm_num, by norm_num, ?_, ?_, by norm_num⟩
  rw [show Nat.fib 1 = 1 by decide]
  decide
  rw [show Nat.fib 3 = 2 by decide]
  decide
private theorem exists_1667 (_h4 : 4 < 1667) (_hlo : 1004 < 1667) :
    ∃ p a b : ℕ, p.Prime ∧ p ≠ 2 ∧ Odd (Nat.fib a) ∧ 0 < Nat.fib b ∧ p + Nat.fib a + Nat.fib b = 1667 := by
  refine ⟨1663, 1, 4, by norm_num, by norm_num, ?_, ?_, by norm_num⟩
  rw [show Nat.fib 1 = 1 by decide]
  decide
  rw [show Nat.fib 4 = 3 by decide]
  decide
private theorem exists_1668 (_h4 : 4 < 1668) (_hlo : 1004 < 1668) :
    ∃ p a b : ℕ, p.Prime ∧ p ≠ 2 ∧ Odd (Nat.fib a) ∧ 0 < Nat.fib b ∧ p + Nat.fib a + Nat.fib b = 1668 := by
  refine ⟨1523, 1, 12, by norm_num, by norm_num, ?_, ?_, by norm_num⟩
  rw [show Nat.fib 1 = 1 by decide]
  decide
  rw [show Nat.fib 12 = 144 by decide]
  decide
private theorem exists_1669 (_h4 : 4 < 1669) (_hlo : 1004 < 1669) :
    ∃ p a b : ℕ, p.Prime ∧ p ≠ 2 ∧ Odd (Nat.fib a) ∧ 0 < Nat.fib b ∧ p + Nat.fib a + Nat.fib b = 1669 := by
  refine ⟨1667, 1, 1, by norm_num, by norm_num, ?_, ?_, by norm_num⟩
  rw [show Nat.fib 1 = 1 by decide]
  decide
  rw [show Nat.fib 1 = 1 by decide]
  decide
private theorem exists_1670 (_h4 : 4 < 1670) (_hlo : 1004 < 1670) :
    ∃ p a b : ℕ, p.Prime ∧ p ≠ 2 ∧ Odd (Nat.fib a) ∧ 0 < Nat.fib b ∧ p + Nat.fib a + Nat.fib b = 1670 := by
  refine ⟨1667, 1, 3, by norm_num, by norm_num, ?_, ?_, by norm_num⟩
  rw [show Nat.fib 1 = 1 by decide]
  decide
  rw [show Nat.fib 3 = 2 by decide]
  decide
private theorem exists_1671 (_h4 : 4 < 1671) (_hlo : 1004 < 1671) :
    ∃ p a b : ℕ, p.Prime ∧ p ≠ 2 ∧ Odd (Nat.fib a) ∧ 0 < Nat.fib b ∧ p + Nat.fib a + Nat.fib b = 1671 := by
  refine ⟨1669, 1, 1, by norm_num, by norm_num, ?_, ?_, by norm_num⟩
  rw [show Nat.fib 1 = 1 by decide]
  decide
  rw [show Nat.fib 1 = 1 by decide]
  decide
private theorem exists_1672 (_h4 : 4 < 1672) (_hlo : 1004 < 1672) :
    ∃ p a b : ℕ, p.Prime ∧ p ≠ 2 ∧ Odd (Nat.fib a) ∧ 0 < Nat.fib b ∧ p + Nat.fib a + Nat.fib b = 1672 := by
  refine ⟨1669, 1, 3, by norm_num, by norm_num, ?_, ?_, by norm_num⟩
  rw [show Nat.fib 1 = 1 by decide]
  decide
  rw [show Nat.fib 3 = 2 by decide]
  decide
private theorem exists_1673 (_h4 : 4 < 1673) (_hlo : 1004 < 1673) :
    ∃ p a b : ℕ, p.Prime ∧ p ≠ 2 ∧ Odd (Nat.fib a) ∧ 0 < Nat.fib b ∧ p + Nat.fib a + Nat.fib b = 1673 := by
  refine ⟨1669, 1, 4, by norm_num, by norm_num, ?_, ?_, by norm_num⟩
  rw [show Nat.fib 1 = 1 by decide]
  decide
  rw [show Nat.fib 4 = 3 by decide]
  decide
private theorem exists_1674 (_h4 : 4 < 1674) (_hlo : 1004 < 1674) :
    ∃ p a b : ℕ, p.Prime ∧ p ≠ 2 ∧ Odd (Nat.fib a) ∧ 0 < Nat.fib b ∧ p + Nat.fib a + Nat.fib b = 1674 := by
  refine ⟨1063, 1, 15, by norm_num, by norm_num, ?_, ?_, by norm_num⟩
  rw [show Nat.fib 1 = 1 by decide]
  decide
  rw [show Nat.fib 15 = 610 by decide]
  decide
private theorem exists_1675 (_h4 : 4 < 1675) (_hlo : 1004 < 1675) :
    ∃ p a b : ℕ, p.Prime ∧ p ≠ 2 ∧ Odd (Nat.fib a) ∧ 0 < Nat.fib b ∧ p + Nat.fib a + Nat.fib b = 1675 := by
  refine ⟨1669, 1, 5, by norm_num, by norm_num, ?_, ?_, by norm_num⟩
  rw [show Nat.fib 1 = 1 by decide]
  decide
  rw [show Nat.fib 5 = 5 by decide]
  decide
private theorem exists_1676 (_h4 : 4 < 1676) (_hlo : 1004 < 1676) :
    ∃ p a b : ℕ, p.Prime ∧ p ≠ 2 ∧ Odd (Nat.fib a) ∧ 0 < Nat.fib b ∧ p + Nat.fib a + Nat.fib b = 1676 := by
  refine ⟨1667, 1, 6, by norm_num, by norm_num, ?_, ?_, by norm_num⟩
  rw [show Nat.fib 1 = 1 by decide]
  decide
  rw [show Nat.fib 6 = 8 by decide]
  decide
private theorem exists_1677 (_h4 : 4 < 1677) (_hlo : 1004 < 1677) :
    ∃ p a b : ℕ, p.Prime ∧ p ≠ 2 ∧ Odd (Nat.fib a) ∧ 0 < Nat.fib b ∧ p + Nat.fib a + Nat.fib b = 1677 := by
  refine ⟨1663, 1, 7, by norm_num, by norm_num, ?_, ?_, by norm_num⟩
  rw [show Nat.fib 1 = 1 by decide]
  decide
  rw [show Nat.fib 7 = 13 by decide]
  decide
private theorem exists_1678 (_h4 : 4 < 1678) (_hlo : 1004 < 1678) :
    ∃ p a b : ℕ, p.Prime ∧ p ≠ 2 ∧ Odd (Nat.fib a) ∧ 0 < Nat.fib b ∧ p + Nat.fib a + Nat.fib b = 1678 := by
  refine ⟨1669, 1, 6, by norm_num, by norm_num, ?_, ?_, by norm_num⟩
  rw [show Nat.fib 1 = 1 by decide]
  decide
  rw [show Nat.fib 6 = 8 by decide]
  decide
private theorem exists_1679 (_h4 : 4 < 1679) (_hlo : 1004 < 1679) :
    ∃ p a b : ℕ, p.Prime ∧ p ≠ 2 ∧ Odd (Nat.fib a) ∧ 0 < Nat.fib b ∧ p + Nat.fib a + Nat.fib b = 1679 := by
  refine ⟨1657, 1, 8, by norm_num, by norm_num, ?_, ?_, by norm_num⟩
  rw [show Nat.fib 1 = 1 by decide]
  decide
  rw [show Nat.fib 8 = 21 by decide]
  decide
private theorem exists_1680 (_h4 : 4 < 1680) (_hlo : 1004 < 1680) :
    ∃ p a b : ℕ, p.Prime ∧ p ≠ 2 ∧ Odd (Nat.fib a) ∧ 0 < Nat.fib b ∧ p + Nat.fib a + Nat.fib b = 1680 := by
  refine ⟨1069, 1, 15, by norm_num, by norm_num, ?_, ?_, by norm_num⟩
  rw [show Nat.fib 1 = 1 by decide]
  decide
  rw [show Nat.fib 15 = 610 by decide]
  decide
private theorem exists_1681 (_h4 : 4 < 1681) (_hlo : 1004 < 1681) :
    ∃ p a b : ℕ, p.Prime ∧ p ≠ 2 ∧ Odd (Nat.fib a) ∧ 0 < Nat.fib b ∧ p + Nat.fib a + Nat.fib b = 1681 := by
  refine ⟨1667, 1, 7, by norm_num, by norm_num, ?_, ?_, by norm_num⟩
  rw [show Nat.fib 1 = 1 by decide]
  decide
  rw [show Nat.fib 7 = 13 by decide]
  decide
private theorem exists_1682 (_h4 : 4 < 1682) (_hlo : 1004 < 1682) :
    ∃ p a b : ℕ, p.Prime ∧ p ≠ 2 ∧ Odd (Nat.fib a) ∧ 0 < Nat.fib b ∧ p + Nat.fib a + Nat.fib b = 1682 := by
  refine ⟨1069, 4, 15, by norm_num, by norm_num, ?_, ?_, by norm_num⟩
  rw [show Nat.fib 4 = 3 by decide]
  decide
  rw [show Nat.fib 15 = 610 by decide]
  decide
private theorem exists_1683 (_h4 : 4 < 1683) (_hlo : 1004 < 1683) :
    ∃ p a b : ℕ, p.Prime ∧ p ≠ 2 ∧ Odd (Nat.fib a) ∧ 0 < Nat.fib b ∧ p + Nat.fib a + Nat.fib b = 1683 := by
  refine ⟨1669, 1, 7, by norm_num, by norm_num, ?_, ?_, by norm_num⟩
  rw [show Nat.fib 1 = 1 by decide]
  decide
  rw [show Nat.fib 7 = 13 by decide]
  decide
private theorem exists_1684 (_h4 : 4 < 1684) (_hlo : 1004 < 1684) :
    ∃ p a b : ℕ, p.Prime ∧ p ≠ 2 ∧ Odd (Nat.fib a) ∧ 0 < Nat.fib b ∧ p + Nat.fib a + Nat.fib b = 1684 := by
  refine ⟨1069, 5, 15, by norm_num, by norm_num, ?_, ?_, by norm_num⟩
  rw [show Nat.fib 5 = 5 by decide]
  decide
  rw [show Nat.fib 15 = 610 by decide]
  decide
private theorem exists_1685 (_h4 : 4 < 1685) (_hlo : 1004 < 1685) :
    ∃ p a b : ℕ, p.Prime ∧ p ≠ 2 ∧ Odd (Nat.fib a) ∧ 0 < Nat.fib b ∧ p + Nat.fib a + Nat.fib b = 1685 := by
  refine ⟨1663, 1, 8, by norm_num, by norm_num, ?_, ?_, by norm_num⟩
  rw [show Nat.fib 1 = 1 by decide]
  decide
  rw [show Nat.fib 8 = 21 by decide]
  decide
private theorem exists_1686 (_h4 : 4 < 1686) (_hlo : 1004 < 1686) :
    ∃ p a b : ℕ, p.Prime ∧ p ≠ 2 ∧ Odd (Nat.fib a) ∧ 0 < Nat.fib b ∧ p + Nat.fib a + Nat.fib b = 1686 := by
  refine ⟨1063, 7, 15, by norm_num, by norm_num, ?_, ?_, by norm_num⟩
  rw [show Nat.fib 7 = 13 by decide]
  decide
  rw [show Nat.fib 15 = 610 by decide]
  decide
private theorem exists_1687 (_h4 : 4 < 1687) (_hlo : 1004 < 1687) :
    ∃ p a b : ℕ, p.Prime ∧ p ≠ 2 ∧ Odd (Nat.fib a) ∧ 0 < Nat.fib b ∧ p + Nat.fib a + Nat.fib b = 1687 := by
  refine ⟨1597, 1, 11, by norm_num, by norm_num, ?_, ?_, by norm_num⟩
  rw [show Nat.fib 1 = 1 by decide]
  decide
  rw [show Nat.fib 11 = 89 by decide]
  decide
private theorem exists_1688 (_h4 : 4 < 1688) (_hlo : 1004 < 1688) :
    ∃ p a b : ℕ, p.Prime ∧ p ≠ 2 ∧ Odd (Nat.fib a) ∧ 0 < Nat.fib b ∧ p + Nat.fib a + Nat.fib b = 1688 := by
  refine ⟨1543, 1, 12, by norm_num, by norm_num, ?_, ?_, by norm_num⟩
  rw [show Nat.fib 1 = 1 by decide]
  decide
  rw [show Nat.fib 12 = 144 by decide]
  decide
private theorem exists_1689 (_h4 : 4 < 1689) (_hlo : 1004 < 1689) :
    ∃ p a b : ℕ, p.Prime ∧ p ≠ 2 ∧ Odd (Nat.fib a) ∧ 0 < Nat.fib b ∧ p + Nat.fib a + Nat.fib b = 1689 := by
  refine ⟨1667, 1, 8, by norm_num, by norm_num, ?_, ?_, by norm_num⟩
  rw [show Nat.fib 1 = 1 by decide]
  decide
  rw [show Nat.fib 8 = 21 by decide]
  decide
private theorem exists_1690 (_h4 : 4 < 1690) (_hlo : 1004 < 1690) :
    ∃ p a b : ℕ, p.Prime ∧ p ≠ 2 ∧ Odd (Nat.fib a) ∧ 0 < Nat.fib b ∧ p + Nat.fib a + Nat.fib b = 1690 := by
  refine ⟨1543, 4, 12, by norm_num, by norm_num, ?_, ?_, by norm_num⟩
  rw [show Nat.fib 4 = 3 by decide]
  decide
  rw [show Nat.fib 12 = 144 by decide]
  decide
private theorem exists_1691 (_h4 : 4 < 1691) (_hlo : 1004 < 1691) :
    ∃ p a b : ℕ, p.Prime ∧ p ≠ 2 ∧ Odd (Nat.fib a) ∧ 0 < Nat.fib b ∧ p + Nat.fib a + Nat.fib b = 1691 := by
  refine ⟨1669, 1, 8, by norm_num, by norm_num, ?_, ?_, by norm_num⟩
  rw [show Nat.fib 1 = 1 by decide]
  decide
  rw [show Nat.fib 8 = 21 by decide]
  decide
private theorem exists_1692 (_h4 : 4 < 1692) (_hlo : 1004 < 1692) :
    ∃ p a b : ℕ, p.Prime ∧ p ≠ 2 ∧ Odd (Nat.fib a) ∧ 0 < Nat.fib b ∧ p + Nat.fib a + Nat.fib b = 1692 := by
  refine ⟨1657, 1, 9, by norm_num, by norm_num, ?_, ?_, by norm_num⟩
  rw [show Nat.fib 1 = 1 by decide]
  decide
  rw [show Nat.fib 9 = 34 by decide]
  decide
private theorem exists_1693 (_h4 : 4 < 1693) (_hlo : 1004 < 1693) :
    ∃ p a b : ℕ, p.Prime ∧ p ≠ 2 ∧ Odd (Nat.fib a) ∧ 0 < Nat.fib b ∧ p + Nat.fib a + Nat.fib b = 1693 := by
  refine ⟨1637, 1, 10, by norm_num, by norm_num, ?_, ?_, by norm_num⟩
  rw [show Nat.fib 1 = 1 by decide]
  decide
  rw [show Nat.fib 10 = 55 by decide]
  decide
private theorem exists_1694 (_h4 : 4 < 1694) (_hlo : 1004 < 1694) :
    ∃ p a b : ℕ, p.Prime ∧ p ≠ 2 ∧ Odd (Nat.fib a) ∧ 0 < Nat.fib b ∧ p + Nat.fib a + Nat.fib b = 1694 := by
  refine ⟨1549, 1, 12, by norm_num, by norm_num, ?_, ?_, by norm_num⟩
  rw [show Nat.fib 1 = 1 by decide]
  decide
  rw [show Nat.fib 12 = 144 by decide]
  decide
private theorem exists_1695 (_h4 : 4 < 1695) (_hlo : 1004 < 1695) :
    ∃ p a b : ℕ, p.Prime ∧ p ≠ 2 ∧ Odd (Nat.fib a) ∧ 0 < Nat.fib b ∧ p + Nat.fib a + Nat.fib b = 1695 := by
  refine ⟨1693, 1, 1, by norm_num, by norm_num, ?_, ?_, by norm_num⟩
  rw [show Nat.fib 1 = 1 by decide]
  decide
  rw [show Nat.fib 1 = 1 by decide]
  decide
private theorem exists_1696 (_h4 : 4 < 1696) (_hlo : 1004 < 1696) :
    ∃ p a b : ℕ, p.Prime ∧ p ≠ 2 ∧ Odd (Nat.fib a) ∧ 0 < Nat.fib b ∧ p + Nat.fib a + Nat.fib b = 1696 := by
  refine ⟨1693, 1, 3, by norm_num, by norm_num, ?_, ?_, by norm_num⟩
  rw [show Nat.fib 1 = 1 by decide]
  decide
  rw [show Nat.fib 3 = 2 by decide]
  decide
private theorem exists_1697 (_h4 : 4 < 1697) (_hlo : 1004 < 1697) :
    ∃ p a b : ℕ, p.Prime ∧ p ≠ 2 ∧ Odd (Nat.fib a) ∧ 0 < Nat.fib b ∧ p + Nat.fib a + Nat.fib b = 1697 := by
  refine ⟨1693, 1, 4, by norm_num, by norm_num, ?_, ?_, by norm_num⟩
  rw [show Nat.fib 1 = 1 by decide]
  decide
  rw [show Nat.fib 4 = 3 by decide]
  decide
private theorem exists_1698 (_h4 : 4 < 1698) (_hlo : 1004 < 1698) :
    ∃ p a b : ℕ, p.Prime ∧ p ≠ 2 ∧ Odd (Nat.fib a) ∧ 0 < Nat.fib b ∧ p + Nat.fib a + Nat.fib b = 1698 := by
  refine ⟨1663, 1, 9, by norm_num, by norm_num, ?_, ?_, by norm_num⟩
  rw [show Nat.fib 1 = 1 by decide]
  decide
  rw [show Nat.fib 9 = 34 by decide]
  decide
private theorem exists_1699 (_h4 : 4 < 1699) (_hlo : 1004 < 1699) :
    ∃ p a b : ℕ, p.Prime ∧ p ≠ 2 ∧ Odd (Nat.fib a) ∧ 0 < Nat.fib b ∧ p + Nat.fib a + Nat.fib b = 1699 := by
  refine ⟨1697, 1, 1, by norm_num, by norm_num, ?_, ?_, by norm_num⟩
  rw [show Nat.fib 1 = 1 by decide]
  decide
  rw [show Nat.fib 1 = 1 by decide]
  decide
private theorem exists_1700 (_h4 : 4 < 1700) (_hlo : 1004 < 1700) :
    ∃ p a b : ℕ, p.Prime ∧ p ≠ 2 ∧ Odd (Nat.fib a) ∧ 0 < Nat.fib b ∧ p + Nat.fib a + Nat.fib b = 1700 := by
  refine ⟨1697, 1, 3, by norm_num, by norm_num, ?_, ?_, by norm_num⟩
  rw [show Nat.fib 1 = 1 by decide]
  decide
  rw [show Nat.fib 3 = 2 by decide]
  decide
private theorem exists_1701 (_h4 : 4 < 1701) (_hlo : 1004 < 1701) :
    ∃ p a b : ℕ, p.Prime ∧ p ≠ 2 ∧ Odd (Nat.fib a) ∧ 0 < Nat.fib b ∧ p + Nat.fib a + Nat.fib b = 1701 := by
  refine ⟨1699, 1, 1, by norm_num, by norm_num, ?_, ?_, by norm_num⟩
  rw [show Nat.fib 1 = 1 by decide]
  decide
  rw [show Nat.fib 1 = 1 by decide]
  decide
private theorem exists_1702 (_h4 : 4 < 1702) (_hlo : 1004 < 1702) :
    ∃ p a b : ℕ, p.Prime ∧ p ≠ 2 ∧ Odd (Nat.fib a) ∧ 0 < Nat.fib b ∧ p + Nat.fib a + Nat.fib b = 1702 := by
  refine ⟨1699, 1, 3, by norm_num, by norm_num, ?_, ?_, by norm_num⟩
  rw [show Nat.fib 1 = 1 by decide]
  decide
  rw [show Nat.fib 3 = 2 by decide]
  decide
private theorem exists_1703 (_h4 : 4 < 1703) (_hlo : 1004 < 1703) :
    ∃ p a b : ℕ, p.Prime ∧ p ≠ 2 ∧ Odd (Nat.fib a) ∧ 0 < Nat.fib b ∧ p + Nat.fib a + Nat.fib b = 1703 := by
  refine ⟨1699, 1, 4, by norm_num, by norm_num, ?_, ?_, by norm_num⟩
  rw [show Nat.fib 1 = 1 by decide]
  decide
  rw [show Nat.fib 4 = 3 by decide]
  decide
private theorem exists_1704 (_h4 : 4 < 1704) (_hlo : 1004 < 1704) :
    ∃ p a b : ℕ, p.Prime ∧ p ≠ 2 ∧ Odd (Nat.fib a) ∧ 0 < Nat.fib b ∧ p + Nat.fib a + Nat.fib b = 1704 := by
  refine ⟨1669, 1, 9, by norm_num, by norm_num, ?_, ?_, by norm_num⟩
  rw [show Nat.fib 1 = 1 by decide]
  decide
  rw [show Nat.fib 9 = 34 by decide]
  decide
private theorem exists_1705 (_h4 : 4 < 1705) (_hlo : 1004 < 1705) :
    ∃ p a b : ℕ, p.Prime ∧ p ≠ 2 ∧ Odd (Nat.fib a) ∧ 0 < Nat.fib b ∧ p + Nat.fib a + Nat.fib b = 1705 := by
  refine ⟨1699, 1, 5, by norm_num, by norm_num, ?_, ?_, by norm_num⟩
  rw [show Nat.fib 1 = 1 by decide]
  decide
  rw [show Nat.fib 5 = 5 by decide]
  decide
private theorem exists_1706 (_h4 : 4 < 1706) (_hlo : 1004 < 1706) :
    ∃ p a b : ℕ, p.Prime ∧ p ≠ 2 ∧ Odd (Nat.fib a) ∧ 0 < Nat.fib b ∧ p + Nat.fib a + Nat.fib b = 1706 := by
  refine ⟨1697, 1, 6, by norm_num, by norm_num, ?_, ?_, by norm_num⟩
  rw [show Nat.fib 1 = 1 by decide]
  decide
  rw [show Nat.fib 6 = 8 by decide]
  decide
private theorem exists_1707 (_h4 : 4 < 1707) (_hlo : 1004 < 1707) :
    ∃ p a b : ℕ, p.Prime ∧ p ≠ 2 ∧ Odd (Nat.fib a) ∧ 0 < Nat.fib b ∧ p + Nat.fib a + Nat.fib b = 1707 := by
  refine ⟨1693, 1, 7, by norm_num, by norm_num, ?_, ?_, by norm_num⟩
  rw [show Nat.fib 1 = 1 by decide]
  decide
  rw [show Nat.fib 7 = 13 by decide]
  decide
private theorem exists_1708 (_h4 : 4 < 1708) (_hlo : 1004 < 1708) :
    ∃ p a b : ℕ, p.Prime ∧ p ≠ 2 ∧ Odd (Nat.fib a) ∧ 0 < Nat.fib b ∧ p + Nat.fib a + Nat.fib b = 1708 := by
  refine ⟨1699, 1, 6, by norm_num, by norm_num, ?_, ?_, by norm_num⟩
  rw [show Nat.fib 1 = 1 by decide]
  decide
  rw [show Nat.fib 6 = 8 by decide]
  decide
private theorem exists_1709 (_h4 : 4 < 1709) (_hlo : 1004 < 1709) :
    ∃ p a b : ℕ, p.Prime ∧ p ≠ 2 ∧ Odd (Nat.fib a) ∧ 0 < Nat.fib b ∧ p + Nat.fib a + Nat.fib b = 1709 := by
  refine ⟨1619, 1, 11, by norm_num, by norm_num, ?_, ?_, by norm_num⟩
  rw [show Nat.fib 1 = 1 by decide]
  decide
  rw [show Nat.fib 11 = 89 by decide]
  decide
private theorem exists_1710 (_h4 : 4 < 1710) (_hlo : 1004 < 1710) :
    ∃ p a b : ℕ, p.Prime ∧ p ≠ 2 ∧ Odd (Nat.fib a) ∧ 0 < Nat.fib b ∧ p + Nat.fib a + Nat.fib b = 1710 := by
  refine ⟨1699, 4, 6, by norm_num, by norm_num, ?_, ?_, by norm_num⟩
  rw [show Nat.fib 4 = 3 by decide]
  decide
  rw [show Nat.fib 6 = 8 by decide]
  decide
private theorem exists_1711 (_h4 : 4 < 1711) (_hlo : 1004 < 1711) :
    ∃ p a b : ℕ, p.Prime ∧ p ≠ 2 ∧ Odd (Nat.fib a) ∧ 0 < Nat.fib b ∧ p + Nat.fib a + Nat.fib b = 1711 := by
  refine ⟨1709, 1, 1, by norm_num, by norm_num, ?_, ?_, by norm_num⟩
  rw [show Nat.fib 1 = 1 by decide]
  decide
  rw [show Nat.fib 1 = 1 by decide]
  decide
private theorem exists_1712 (_h4 : 4 < 1712) (_hlo : 1004 < 1712) :
    ∃ p a b : ℕ, p.Prime ∧ p ≠ 2 ∧ Odd (Nat.fib a) ∧ 0 < Nat.fib b ∧ p + Nat.fib a + Nat.fib b = 1712 := by
  refine ⟨1709, 1, 3, by norm_num, by norm_num, ?_, ?_, by norm_num⟩
  rw [show Nat.fib 1 = 1 by decide]
  decide
  rw [show Nat.fib 3 = 2 by decide]
  decide
private theorem exists_1713 (_h4 : 4 < 1713) (_hlo : 1004 < 1713) :
    ∃ p a b : ℕ, p.Prime ∧ p ≠ 2 ∧ Odd (Nat.fib a) ∧ 0 < Nat.fib b ∧ p + Nat.fib a + Nat.fib b = 1713 := by
  refine ⟨1709, 1, 4, by norm_num, by norm_num, ?_, ?_, by norm_num⟩
  rw [show Nat.fib 1 = 1 by decide]
  decide
  rw [show Nat.fib 4 = 3 by decide]
  decide
private theorem exists_1714 (_h4 : 4 < 1714) (_hlo : 1004 < 1714) :
    ∃ p a b : ℕ, p.Prime ∧ p ≠ 2 ∧ Odd (Nat.fib a) ∧ 0 < Nat.fib b ∧ p + Nat.fib a + Nat.fib b = 1714 := by
  refine ⟨1103, 1, 15, by norm_num, by norm_num, ?_, ?_, by norm_num⟩
  rw [show Nat.fib 1 = 1 by decide]
  decide
  rw [show Nat.fib 15 = 610 by decide]
  decide
private theorem exists_1715 (_h4 : 4 < 1715) (_hlo : 1004 < 1715) :
    ∃ p a b : ℕ, p.Prime ∧ p ≠ 2 ∧ Odd (Nat.fib a) ∧ 0 < Nat.fib b ∧ p + Nat.fib a + Nat.fib b = 1715 := by
  refine ⟨1709, 1, 5, by norm_num, by norm_num, ?_, ?_, by norm_num⟩
  rw [show Nat.fib 1 = 1 by decide]
  decide
  rw [show Nat.fib 5 = 5 by decide]
  decide
private theorem exists_1716 (_h4 : 4 < 1716) (_hlo : 1004 < 1716) :
    ∃ p a b : ℕ, p.Prime ∧ p ≠ 2 ∧ Odd (Nat.fib a) ∧ 0 < Nat.fib b ∧ p + Nat.fib a + Nat.fib b = 1716 := by
  refine ⟨1571, 1, 12, by norm_num, by norm_num, ?_, ?_, by norm_num⟩
  rw [show Nat.fib 1 = 1 by decide]
  decide
  rw [show Nat.fib 12 = 144 by decide]
  decide
private theorem exists_1717 (_h4 : 4 < 1717) (_hlo : 1004 < 1717) :
    ∃ p a b : ℕ, p.Prime ∧ p ≠ 2 ∧ Odd (Nat.fib a) ∧ 0 < Nat.fib b ∧ p + Nat.fib a + Nat.fib b = 1717 := by
  refine ⟨1627, 1, 11, by norm_num, by norm_num, ?_, ?_, by norm_num⟩
  rw [show Nat.fib 1 = 1 by decide]
  decide
  rw [show Nat.fib 11 = 89 by decide]
  decide
private theorem exists_1718 (_h4 : 4 < 1718) (_hlo : 1004 < 1718) :
    ∃ p a b : ℕ, p.Prime ∧ p ≠ 2 ∧ Odd (Nat.fib a) ∧ 0 < Nat.fib b ∧ p + Nat.fib a + Nat.fib b = 1718 := by
  refine ⟨1709, 1, 6, by norm_num, by norm_num, ?_, ?_, by norm_num⟩
  rw [show Nat.fib 1 = 1 by decide]
  decide
  rw [show Nat.fib 6 = 8 by decide]
  decide
private theorem exists_1719 (_h4 : 4 < 1719) (_hlo : 1004 < 1719) :
    ∃ p a b : ℕ, p.Prime ∧ p ≠ 2 ∧ Odd (Nat.fib a) ∧ 0 < Nat.fib b ∧ p + Nat.fib a + Nat.fib b = 1719 := by
  refine ⟨1697, 1, 8, by norm_num, by norm_num, ?_, ?_, by norm_num⟩
  rw [show Nat.fib 1 = 1 by decide]
  decide
  rw [show Nat.fib 8 = 21 by decide]
  decide
private theorem exists_1720 (_h4 : 4 < 1720) (_hlo : 1004 < 1720) :
    ∃ p a b : ℕ, p.Prime ∧ p ≠ 2 ∧ Odd (Nat.fib a) ∧ 0 < Nat.fib b ∧ p + Nat.fib a + Nat.fib b = 1720 := by
  refine ⟨1109, 1, 15, by norm_num, by norm_num, ?_, ?_, by norm_num⟩
  rw [show Nat.fib 1 = 1 by decide]
  decide
  rw [show Nat.fib 15 = 610 by decide]
  decide
private theorem exists_1721 (_h4 : 4 < 1721) (_hlo : 1004 < 1721) :
    ∃ p a b : ℕ, p.Prime ∧ p ≠ 2 ∧ Odd (Nat.fib a) ∧ 0 < Nat.fib b ∧ p + Nat.fib a + Nat.fib b = 1721 := by
  refine ⟨1699, 1, 8, by norm_num, by norm_num, ?_, ?_, by norm_num⟩
  rw [show Nat.fib 1 = 1 by decide]
  decide
  rw [show Nat.fib 8 = 21 by decide]
  decide
private theorem exists_1722 (_h4 : 4 < 1722) (_hlo : 1004 < 1722) :
    ∃ p a b : ℕ, p.Prime ∧ p ≠ 2 ∧ Odd (Nat.fib a) ∧ 0 < Nat.fib b ∧ p + Nat.fib a + Nat.fib b = 1722 := by
  refine ⟨1109, 4, 15, by norm_num, by norm_num, ?_, ?_, by norm_num⟩
  rw [show Nat.fib 4 = 3 by decide]
  decide
  rw [show Nat.fib 15 = 610 by decide]
  decide
private theorem exists_1723 (_h4 : 4 < 1723) (_hlo : 1004 < 1723) :
    ∃ p a b : ℕ, p.Prime ∧ p ≠ 2 ∧ Odd (Nat.fib a) ∧ 0 < Nat.fib b ∧ p + Nat.fib a + Nat.fib b = 1723 := by
  refine ⟨1721, 1, 1, by norm_num, by norm_num, ?_, ?_, by norm_num⟩
  rw [show Nat.fib 1 = 1 by decide]
  decide
  rw [show Nat.fib 1 = 1 by decide]
  decide
private theorem exists_1724 (_h4 : 4 < 1724) (_hlo : 1004 < 1724) :
    ∃ p a b : ℕ, p.Prime ∧ p ≠ 2 ∧ Odd (Nat.fib a) ∧ 0 < Nat.fib b ∧ p + Nat.fib a + Nat.fib b = 1724 := by
  refine ⟨1721, 1, 3, by norm_num, by norm_num, ?_, ?_, by norm_num⟩
  rw [show Nat.fib 1 = 1 by decide]
  decide
  rw [show Nat.fib 3 = 2 by decide]
  decide
private theorem exists_1725 (_h4 : 4 < 1725) (_hlo : 1004 < 1725) :
    ∃ p a b : ℕ, p.Prime ∧ p ≠ 2 ∧ Odd (Nat.fib a) ∧ 0 < Nat.fib b ∧ p + Nat.fib a + Nat.fib b = 1725 := by
  refine ⟨1723, 1, 1, by norm_num, by norm_num, ?_, ?_, by norm_num⟩
  rw [show Nat.fib 1 = 1 by decide]
  decide
  rw [show Nat.fib 1 = 1 by decide]
  decide
private theorem exists_1726 (_h4 : 4 < 1726) (_hlo : 1004 < 1726) :
    ∃ p a b : ℕ, p.Prime ∧ p ≠ 2 ∧ Odd (Nat.fib a) ∧ 0 < Nat.fib b ∧ p + Nat.fib a + Nat.fib b = 1726 := by
  refine ⟨1723, 1, 3, by norm_num, by norm_num, ?_, ?_, by norm_num⟩
  rw [show Nat.fib 1 = 1 by decide]
  decide
  rw [show Nat.fib 3 = 2 by decide]
  decide
private theorem exists_1727 (_h4 : 4 < 1727) (_hlo : 1004 < 1727) :
    ∃ p a b : ℕ, p.Prime ∧ p ≠ 2 ∧ Odd (Nat.fib a) ∧ 0 < Nat.fib b ∧ p + Nat.fib a + Nat.fib b = 1727 := by
  refine ⟨1723, 1, 4, by norm_num, by norm_num, ?_, ?_, by norm_num⟩
  rw [show Nat.fib 1 = 1 by decide]
  decide
  rw [show Nat.fib 4 = 3 by decide]
  decide
private theorem exists_1728 (_h4 : 4 < 1728) (_hlo : 1004 < 1728) :
    ∃ p a b : ℕ, p.Prime ∧ p ≠ 2 ∧ Odd (Nat.fib a) ∧ 0 < Nat.fib b ∧ p + Nat.fib a + Nat.fib b = 1728 := by
  refine ⟨1693, 1, 9, by norm_num, by norm_num, ?_, ?_, by norm_num⟩
  rw [show Nat.fib 1 = 1 by decide]
  decide
  rw [show Nat.fib 9 = 34 by decide]
  decide
private theorem exists_1729 (_h4 : 4 < 1729) (_hlo : 1004 < 1729) :
    ∃ p a b : ℕ, p.Prime ∧ p ≠ 2 ∧ Odd (Nat.fib a) ∧ 0 < Nat.fib b ∧ p + Nat.fib a + Nat.fib b = 1729 := by
  refine ⟨1723, 1, 5, by norm_num, by norm_num, ?_, ?_, by norm_num⟩
  rw [show Nat.fib 1 = 1 by decide]
  decide
  rw [show Nat.fib 5 = 5 by decide]
  decide
private theorem exists_1730 (_h4 : 4 < 1730) (_hlo : 1004 < 1730) :
    ∃ p a b : ℕ, p.Prime ∧ p ≠ 2 ∧ Odd (Nat.fib a) ∧ 0 < Nat.fib b ∧ p + Nat.fib a + Nat.fib b = 1730 := by
  refine ⟨1721, 1, 6, by norm_num, by norm_num, ?_, ?_, by norm_num⟩
  rw [show Nat.fib 1 = 1 by decide]
  decide
  rw [show Nat.fib 6 = 8 by decide]
  decide
private theorem exists_1731 (_h4 : 4 < 1731) (_hlo : 1004 < 1731) :
    ∃ p a b : ℕ, p.Prime ∧ p ≠ 2 ∧ Odd (Nat.fib a) ∧ 0 < Nat.fib b ∧ p + Nat.fib a + Nat.fib b = 1731 := by
  refine ⟨1709, 1, 8, by norm_num, by norm_num, ?_, ?_, by norm_num⟩
  rw [show Nat.fib 1 = 1 by decide]
  decide
  rw [show Nat.fib 8 = 21 by decide]
  decide
private theorem exists_1732 (_h4 : 4 < 1732) (_hlo : 1004 < 1732) :
    ∃ p a b : ℕ, p.Prime ∧ p ≠ 2 ∧ Odd (Nat.fib a) ∧ 0 < Nat.fib b ∧ p + Nat.fib a + Nat.fib b = 1732 := by
  refine ⟨1723, 1, 6, by norm_num, by norm_num, ?_, ?_, by norm_num⟩
  rw [show Nat.fib 1 = 1 by decide]
  decide
  rw [show Nat.fib 6 = 8 by decide]
  decide
private theorem exists_1733 (_h4 : 4 < 1733) (_hlo : 1004 < 1733) :
    ∃ p a b : ℕ, p.Prime ∧ p ≠ 2 ∧ Odd (Nat.fib a) ∧ 0 < Nat.fib b ∧ p + Nat.fib a + Nat.fib b = 1733 := by
  refine ⟨1499, 1, 13, by norm_num, by norm_num, ?_, ?_, by norm_num⟩
  rw [show Nat.fib 1 = 1 by decide]
  decide
  rw [show Nat.fib 13 = 233 by decide]
  decide
private theorem exists_1734 (_h4 : 4 < 1734) (_hlo : 1004 < 1734) :
    ∃ p a b : ℕ, p.Prime ∧ p ≠ 2 ∧ Odd (Nat.fib a) ∧ 0 < Nat.fib b ∧ p + Nat.fib a + Nat.fib b = 1734 := by
  refine ⟨1699, 1, 9, by norm_num, by norm_num, ?_, ?_, by norm_num⟩
  rw [show Nat.fib 1 = 1 by decide]
  decide
  rw [show Nat.fib 9 = 34 by decide]
  decide
private theorem exists_1735 (_h4 : 4 < 1735) (_hlo : 1004 < 1735) :
    ∃ p a b : ℕ, p.Prime ∧ p ≠ 2 ∧ Odd (Nat.fib a) ∧ 0 < Nat.fib b ∧ p + Nat.fib a + Nat.fib b = 1735 := by
  refine ⟨1733, 1, 1, by norm_num, by norm_num, ?_, ?_, by norm_num⟩
  rw [show Nat.fib 1 = 1 by decide]
  decide
  rw [show Nat.fib 1 = 1 by decide]
  decide
private theorem exists_1736 (_h4 : 4 < 1736) (_hlo : 1004 < 1736) :
    ∃ p a b : ℕ, p.Prime ∧ p ≠ 2 ∧ Odd (Nat.fib a) ∧ 0 < Nat.fib b ∧ p + Nat.fib a + Nat.fib b = 1736 := by
  refine ⟨1733, 1, 3, by norm_num, by norm_num, ?_, ?_, by norm_num⟩
  rw [show Nat.fib 1 = 1 by decide]
  decide
  rw [show Nat.fib 3 = 2 by decide]
  decide
private theorem exists_1737 (_h4 : 4 < 1737) (_hlo : 1004 < 1737) :
    ∃ p a b : ℕ, p.Prime ∧ p ≠ 2 ∧ Odd (Nat.fib a) ∧ 0 < Nat.fib b ∧ p + Nat.fib a + Nat.fib b = 1737 := by
  refine ⟨1733, 1, 4, by norm_num, by norm_num, ?_, ?_, by norm_num⟩
  rw [show Nat.fib 1 = 1 by decide]
  decide
  rw [show Nat.fib 4 = 3 by decide]
  decide
private theorem exists_1738 (_h4 : 4 < 1738) (_hlo : 1004 < 1738) :
    ∃ p a b : ℕ, p.Prime ∧ p ≠ 2 ∧ Odd (Nat.fib a) ∧ 0 < Nat.fib b ∧ p + Nat.fib a + Nat.fib b = 1738 := by
  refine ⟨1733, 4, 3, by norm_num, by norm_num, ?_, ?_, by norm_num⟩
  rw [show Nat.fib 4 = 3 by decide]
  decide
  rw [show Nat.fib 3 = 2 by decide]
  decide
private theorem exists_1739 (_h4 : 4 < 1739) (_hlo : 1004 < 1739) :
    ∃ p a b : ℕ, p.Prime ∧ p ≠ 2 ∧ Odd (Nat.fib a) ∧ 0 < Nat.fib b ∧ p + Nat.fib a + Nat.fib b = 1739 := by
  refine ⟨1733, 1, 5, by norm_num, by norm_num, ?_, ?_, by norm_num⟩
  rw [show Nat.fib 1 = 1 by decide]
  decide
  rw [show Nat.fib 5 = 5 by decide]
  decide
private theorem exists_1740 (_h4 : 4 < 1740) (_hlo : 1004 < 1740) :
    ∃ p a b : ℕ, p.Prime ∧ p ≠ 2 ∧ Odd (Nat.fib a) ∧ 0 < Nat.fib b ∧ p + Nat.fib a + Nat.fib b = 1740 := by
  refine ⟨1129, 1, 15, by norm_num, by norm_num, ?_, ?_, by norm_num⟩
  rw [show Nat.fib 1 = 1 by decide]
  decide
  rw [show Nat.fib 15 = 610 by decide]
  decide
private theorem exists_1741 (_h4 : 4 < 1741) (_hlo : 1004 < 1741) :
    ∃ p a b : ℕ, p.Prime ∧ p ≠ 2 ∧ Odd (Nat.fib a) ∧ 0 < Nat.fib b ∧ p + Nat.fib a + Nat.fib b = 1741 := by
  refine ⟨1733, 4, 5, by norm_num, by norm_num, ?_, ?_, by norm_num⟩
  rw [show Nat.fib 4 = 3 by decide]
  decide
  rw [show Nat.fib 5 = 5 by decide]
  decide
private theorem exists_1742 (_h4 : 4 < 1742) (_hlo : 1004 < 1742) :
    ∃ p a b : ℕ, p.Prime ∧ p ≠ 2 ∧ Odd (Nat.fib a) ∧ 0 < Nat.fib b ∧ p + Nat.fib a + Nat.fib b = 1742 := by
  refine ⟨1733, 1, 6, by norm_num, by norm_num, ?_, ?_, by norm_num⟩
  rw [show Nat.fib 1 = 1 by decide]
  decide
  rw [show Nat.fib 6 = 8 by decide]
  decide
private theorem exists_1743 (_h4 : 4 < 1743) (_hlo : 1004 < 1743) :
    ∃ p a b : ℕ, p.Prime ∧ p ≠ 2 ∧ Odd (Nat.fib a) ∧ 0 < Nat.fib b ∧ p + Nat.fib a + Nat.fib b = 1743 := by
  refine ⟨1741, 1, 1, by norm_num, by norm_num, ?_, ?_, by norm_num⟩
  rw [show Nat.fib 1 = 1 by decide]
  decide
  rw [show Nat.fib 1 = 1 by decide]
  decide
private theorem exists_1744 (_h4 : 4 < 1744) (_hlo : 1004 < 1744) :
    ∃ p a b : ℕ, p.Prime ∧ p ≠ 2 ∧ Odd (Nat.fib a) ∧ 0 < Nat.fib b ∧ p + Nat.fib a + Nat.fib b = 1744 := by
  refine ⟨1741, 1, 3, by norm_num, by norm_num, ?_, ?_, by norm_num⟩
  rw [show Nat.fib 1 = 1 by decide]
  decide
  rw [show Nat.fib 3 = 2 by decide]
  decide
private theorem exists_1745 (_h4 : 4 < 1745) (_hlo : 1004 < 1745) :
    ∃ p a b : ℕ, p.Prime ∧ p ≠ 2 ∧ Odd (Nat.fib a) ∧ 0 < Nat.fib b ∧ p + Nat.fib a + Nat.fib b = 1745 := by
  refine ⟨1741, 1, 4, by norm_num, by norm_num, ?_, ?_, by norm_num⟩
  rw [show Nat.fib 1 = 1 by decide]
  decide
  rw [show Nat.fib 4 = 3 by decide]
  decide
private theorem exists_1746 (_h4 : 4 < 1746) (_hlo : 1004 < 1746) :
    ∃ p a b : ℕ, p.Prime ∧ p ≠ 2 ∧ Odd (Nat.fib a) ∧ 0 < Nat.fib b ∧ p + Nat.fib a + Nat.fib b = 1746 := by
  refine ⟨1601, 1, 12, by norm_num, by norm_num, ?_, ?_, by norm_num⟩
  rw [show Nat.fib 1 = 1 by decide]
  decide
  rw [show Nat.fib 12 = 144 by decide]
  decide
private theorem exists_1747 (_h4 : 4 < 1747) (_hlo : 1004 < 1747) :
    ∃ p a b : ℕ, p.Prime ∧ p ≠ 2 ∧ Odd (Nat.fib a) ∧ 0 < Nat.fib b ∧ p + Nat.fib a + Nat.fib b = 1747 := by
  refine ⟨1741, 1, 5, by norm_num, by norm_num, ?_, ?_, by norm_num⟩
  rw [show Nat.fib 1 = 1 by decide]
  decide
  rw [show Nat.fib 5 = 5 by decide]
  decide
private theorem exists_1748 (_h4 : 4 < 1748) (_hlo : 1004 < 1748) :
    ∃ p a b : ℕ, p.Prime ∧ p ≠ 2 ∧ Odd (Nat.fib a) ∧ 0 < Nat.fib b ∧ p + Nat.fib a + Nat.fib b = 1748 := by
  refine ⟨1601, 4, 12, by norm_num, by norm_num, ?_, ?_, by norm_num⟩
  rw [show Nat.fib 4 = 3 by decide]
  decide
  rw [show Nat.fib 12 = 144 by decide]
  decide
private theorem exists_1749 (_h4 : 4 < 1749) (_hlo : 1004 < 1749) :
    ∃ p a b : ℕ, p.Prime ∧ p ≠ 2 ∧ Odd (Nat.fib a) ∧ 0 < Nat.fib b ∧ p + Nat.fib a + Nat.fib b = 1749 := by
  refine ⟨1747, 1, 1, by norm_num, by norm_num, ?_, ?_, by norm_num⟩
  rw [show Nat.fib 1 = 1 by decide]
  decide
  rw [show Nat.fib 1 = 1 by decide]
  decide
private theorem exists_1750 (_h4 : 4 < 1750) (_hlo : 1004 < 1750) :
    ∃ p a b : ℕ, p.Prime ∧ p ≠ 2 ∧ Odd (Nat.fib a) ∧ 0 < Nat.fib b ∧ p + Nat.fib a + Nat.fib b = 1750 := by
  refine ⟨1747, 1, 3, by norm_num, by norm_num, ?_, ?_, by norm_num⟩
  rw [show Nat.fib 1 = 1 by decide]
  decide
  rw [show Nat.fib 3 = 2 by decide]
  decide
private theorem exists_1751 (_h4 : 4 < 1751) (_hlo : 1004 < 1751) :
    ∃ p a b : ℕ, p.Prime ∧ p ≠ 2 ∧ Odd (Nat.fib a) ∧ 0 < Nat.fib b ∧ p + Nat.fib a + Nat.fib b = 1751 := by
  refine ⟨1747, 1, 4, by norm_num, by norm_num, ?_, ?_, by norm_num⟩
  rw [show Nat.fib 1 = 1 by decide]
  decide
  rw [show Nat.fib 4 = 3 by decide]
  decide
private theorem exists_1752 (_h4 : 4 < 1752) (_hlo : 1004 < 1752) :
    ∃ p a b : ℕ, p.Prime ∧ p ≠ 2 ∧ Odd (Nat.fib a) ∧ 0 < Nat.fib b ∧ p + Nat.fib a + Nat.fib b = 1752 := by
  refine ⟨1607, 1, 12, by norm_num, by norm_num, ?_, ?_, by norm_num⟩
  rw [show Nat.fib 1 = 1 by decide]
  decide
  rw [show Nat.fib 12 = 144 by decide]
  decide
private theorem exists_1753 (_h4 : 4 < 1753) (_hlo : 1004 < 1753) :
    ∃ p a b : ℕ, p.Prime ∧ p ≠ 2 ∧ Odd (Nat.fib a) ∧ 0 < Nat.fib b ∧ p + Nat.fib a + Nat.fib b = 1753 := by
  refine ⟨1747, 1, 5, by norm_num, by norm_num, ?_, ?_, by norm_num⟩
  rw [show Nat.fib 1 = 1 by decide]
  decide
  rw [show Nat.fib 5 = 5 by decide]
  decide
private theorem exists_1754 (_h4 : 4 < 1754) (_hlo : 1004 < 1754) :
    ∃ p a b : ℕ, p.Prime ∧ p ≠ 2 ∧ Odd (Nat.fib a) ∧ 0 < Nat.fib b ∧ p + Nat.fib a + Nat.fib b = 1754 := by
  refine ⟨1609, 1, 12, by norm_num, by norm_num, ?_, ?_, by norm_num⟩
  rw [show Nat.fib 1 = 1 by decide]
  decide
  rw [show Nat.fib 12 = 144 by decide]
  decide

private theorem block_1605_1629 (n : ℕ) (hlo : 1605 ≤ n) (hhi : n ≤ 1629) (h0 : 4 < n) (h1 : 1004 < n) :
    ∃ p a b : ℕ, p.Prime ∧ p ≠ 2 ∧ Odd (Nat.fib a) ∧ 0 < Nat.fib b ∧ p + Nat.fib a + Nat.fib b = n := by
  interval_cases n
  · exact exists_1605 h0 h1
  · exact exists_1606 h0 h1
  · exact exists_1607 h0 h1
  · exact exists_1608 h0 h1
  · exact exists_1609 h0 h1
  · exact exists_1610 h0 h1
  · exact exists_1611 h0 h1
  · exact exists_1612 h0 h1
  · exact exists_1613 h0 h1
  · exact exists_1614 h0 h1
  · exact exists_1615 h0 h1
  · exact exists_1616 h0 h1
  · exact exists_1617 h0 h1
  · exact exists_1618 h0 h1
  · exact exists_1619 h0 h1
  · exact exists_1620 h0 h1
  · exact exists_1621 h0 h1
  · exact exists_1622 h0 h1
  · exact exists_1623 h0 h1
  · exact exists_1624 h0 h1
  · exact exists_1625 h0 h1
  · exact exists_1626 h0 h1
  · exact exists_1627 h0 h1
  · exact exists_1628 h0 h1
  · exact exists_1629 h0 h1
private theorem block_1630_1654 (n : ℕ) (hlo : 1630 ≤ n) (hhi : n ≤ 1654) (h0 : 4 < n) (h1 : 1004 < n) :
    ∃ p a b : ℕ, p.Prime ∧ p ≠ 2 ∧ Odd (Nat.fib a) ∧ 0 < Nat.fib b ∧ p + Nat.fib a + Nat.fib b = n := by
  interval_cases n
  · exact exists_1630 h0 h1
  · exact exists_1631 h0 h1
  · exact exists_1632 h0 h1
  · exact exists_1633 h0 h1
  · exact exists_1634 h0 h1
  · exact exists_1635 h0 h1
  · exact exists_1636 h0 h1
  · exact exists_1637 h0 h1
  · exact exists_1638 h0 h1
  · exact exists_1639 h0 h1
  · exact exists_1640 h0 h1
  · exact exists_1641 h0 h1
  · exact exists_1642 h0 h1
  · exact exists_1643 h0 h1
  · exact exists_1644 h0 h1
  · exact exists_1645 h0 h1
  · exact exists_1646 h0 h1
  · exact exists_1647 h0 h1
  · exact exists_1648 h0 h1
  · exact exists_1649 h0 h1
  · exact exists_1650 h0 h1
  · exact exists_1651 h0 h1
  · exact exists_1652 h0 h1
  · exact exists_1653 h0 h1
  · exact exists_1654 h0 h1
private theorem block_1655_1679 (n : ℕ) (hlo : 1655 ≤ n) (hhi : n ≤ 1679) (h0 : 4 < n) (h1 : 1004 < n) :
    ∃ p a b : ℕ, p.Prime ∧ p ≠ 2 ∧ Odd (Nat.fib a) ∧ 0 < Nat.fib b ∧ p + Nat.fib a + Nat.fib b = n := by
  interval_cases n
  · exact exists_1655 h0 h1
  · exact exists_1656 h0 h1
  · exact exists_1657 h0 h1
  · exact exists_1658 h0 h1
  · exact exists_1659 h0 h1
  · exact exists_1660 h0 h1
  · exact exists_1661 h0 h1
  · exact exists_1662 h0 h1
  · exact exists_1663 h0 h1
  · exact exists_1664 h0 h1
  · exact exists_1665 h0 h1
  · exact exists_1666 h0 h1
  · exact exists_1667 h0 h1
  · exact exists_1668 h0 h1
  · exact exists_1669 h0 h1
  · exact exists_1670 h0 h1
  · exact exists_1671 h0 h1
  · exact exists_1672 h0 h1
  · exact exists_1673 h0 h1
  · exact exists_1674 h0 h1
  · exact exists_1675 h0 h1
  · exact exists_1676 h0 h1
  · exact exists_1677 h0 h1
  · exact exists_1678 h0 h1
  · exact exists_1679 h0 h1
private theorem block_1680_1704 (n : ℕ) (hlo : 1680 ≤ n) (hhi : n ≤ 1704) (h0 : 4 < n) (h1 : 1004 < n) :
    ∃ p a b : ℕ, p.Prime ∧ p ≠ 2 ∧ Odd (Nat.fib a) ∧ 0 < Nat.fib b ∧ p + Nat.fib a + Nat.fib b = n := by
  interval_cases n
  · exact exists_1680 h0 h1
  · exact exists_1681 h0 h1
  · exact exists_1682 h0 h1
  · exact exists_1683 h0 h1
  · exact exists_1684 h0 h1
  · exact exists_1685 h0 h1
  · exact exists_1686 h0 h1
  · exact exists_1687 h0 h1
  · exact exists_1688 h0 h1
  · exact exists_1689 h0 h1
  · exact exists_1690 h0 h1
  · exact exists_1691 h0 h1
  · exact exists_1692 h0 h1
  · exact exists_1693 h0 h1
  · exact exists_1694 h0 h1
  · exact exists_1695 h0 h1
  · exact exists_1696 h0 h1
  · exact exists_1697 h0 h1
  · exact exists_1698 h0 h1
  · exact exists_1699 h0 h1
  · exact exists_1700 h0 h1
  · exact exists_1701 h0 h1
  · exact exists_1702 h0 h1
  · exact exists_1703 h0 h1
  · exact exists_1704 h0 h1
private theorem block_1705_1729 (n : ℕ) (hlo : 1705 ≤ n) (hhi : n ≤ 1729) (h0 : 4 < n) (h1 : 1004 < n) :
    ∃ p a b : ℕ, p.Prime ∧ p ≠ 2 ∧ Odd (Nat.fib a) ∧ 0 < Nat.fib b ∧ p + Nat.fib a + Nat.fib b = n := by
  interval_cases n
  · exact exists_1705 h0 h1
  · exact exists_1706 h0 h1
  · exact exists_1707 h0 h1
  · exact exists_1708 h0 h1
  · exact exists_1709 h0 h1
  · exact exists_1710 h0 h1
  · exact exists_1711 h0 h1
  · exact exists_1712 h0 h1
  · exact exists_1713 h0 h1
  · exact exists_1714 h0 h1
  · exact exists_1715 h0 h1
  · exact exists_1716 h0 h1
  · exact exists_1717 h0 h1
  · exact exists_1718 h0 h1
  · exact exists_1719 h0 h1
  · exact exists_1720 h0 h1
  · exact exists_1721 h0 h1
  · exact exists_1722 h0 h1
  · exact exists_1723 h0 h1
  · exact exists_1724 h0 h1
  · exact exists_1725 h0 h1
  · exact exists_1726 h0 h1
  · exact exists_1727 h0 h1
  · exact exists_1728 h0 h1
  · exact exists_1729 h0 h1
private theorem block_1730_1754 (n : ℕ) (hlo : 1730 ≤ n) (hhi : n ≤ 1754) (h0 : 4 < n) (h1 : 1004 < n) :
    ∃ p a b : ℕ, p.Prime ∧ p ≠ 2 ∧ Odd (Nat.fib a) ∧ 0 < Nat.fib b ∧ p + Nat.fib a + Nat.fib b = n := by
  interval_cases n
  · exact exists_1730 h0 h1
  · exact exists_1731 h0 h1
  · exact exists_1732 h0 h1
  · exact exists_1733 h0 h1
  · exact exists_1734 h0 h1
  · exact exists_1735 h0 h1
  · exact exists_1736 h0 h1
  · exact exists_1737 h0 h1
  · exact exists_1738 h0 h1
  · exact exists_1739 h0 h1
  · exact exists_1740 h0 h1
  · exact exists_1741 h0 h1
  · exact exists_1742 h0 h1
  · exact exists_1743 h0 h1
  · exact exists_1744 h0 h1
  · exact exists_1745 h0 h1
  · exact exists_1746 h0 h1
  · exact exists_1747 h0 h1
  · exact exists_1748 h0 h1
  · exact exists_1749 h0 h1
  · exact exists_1750 h0 h1
  · exact exists_1751 h0 h1
  · exact exists_1752 h0 h1
  · exact exists_1753 h0 h1
  · exact exists_1754 h0 h1

private theorem of_range (n : ℕ) (hlo : 1605 ≤ n) (hN : n ≤ 1754) (h0 : 4 < n) (h1 : 1004 < n) :
    ∃ p a b : ℕ, p.Prime ∧ p ≠ 2 ∧ Odd (Nat.fib a) ∧ 0 < Nat.fib b ∧ p + Nat.fib a + Nat.fib b = n := by
  rcases Nat.lt_or_ge n 1630 with h1630 | h1630
  · exact block_1605_1629 n hlo (Nat.lt_succ_iff.mp h1630) h0 h1
  rcases Nat.lt_or_ge n 1655 with h1655 | h1655
  · exact block_1630_1654 n h1630 (Nat.lt_succ_iff.mp h1655) h0 h1
  rcases Nat.lt_or_ge n 1680 with h1680 | h1680
  · exact block_1655_1679 n h1655 (Nat.lt_succ_iff.mp h1680) h0 h1
  rcases Nat.lt_or_ge n 1705 with h1705 | h1705
  · exact block_1680_1704 n h1680 (Nat.lt_succ_iff.mp h1705) h0 h1
  rcases Nat.lt_or_ge n 1730 with h1730 | h1730
  · exact block_1705_1729 n h1705 (Nat.lt_succ_iff.mp h1730) h0 h1
  exact block_1730_1754 n h1730 hN h0 h1

def H1 : Prop := ∀ n : ℕ, 1604 < n → n ≤ 1754 → 4 < n → 1004 < n → ∃ p a b : ℕ, p.Prime ∧ p ≠ 2 ∧ Odd (Nat.fib a) ∧ 0 < Nat.fib b ∧ p + Nat.fib a + Nat.fib b = n

def H2 : Prop := ∀ n : ℕ, 1754 < n → 4 < n → 1004 < n → ∃ p a b : ℕ, p.Prime ∧ p ≠ 2 ∧ Odd (Nat.fib a) ∧ 0 < Nat.fib b ∧ p + Nat.fib a + Nat.fib b = n

theorem H1_holds : H1 := by
  intro n hlo hhi h0 h1
  have hl : 1605 ≤ n := by omega
  exact of_range n hl hhi h0 h1

theorem main : H1 → H2 → OMA.R_oeis_a144559_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 n hlo a0 a1
  by_cases hle : n ≤ 1754
  · exact h1 n hlo hle a0 a1
  · exact h2 n (by omega) a0 a1

end OMA.R_oeis_a144559_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

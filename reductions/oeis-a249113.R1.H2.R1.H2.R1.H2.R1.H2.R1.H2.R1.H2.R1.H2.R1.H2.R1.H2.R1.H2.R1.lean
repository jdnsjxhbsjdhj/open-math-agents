import OMAReductions.R_oeis_a249113_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
import Mathlib

/-! Threshold split for H2 of oeis-a249113.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1 at n = 1670 (cases in [1521, 1670]). -/

namespace OMA.R_oeis_a249113_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

private theorem exists_1521 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (1521 + k₁ * (k₁ + 1) / 2).Prime ∧ (1521 + k₂ * (k₂ + 1) / 2).Prime ∧ (1521 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨4, 7, 16, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1522 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (1522 + k₁ * (k₁ + 1) / 2).Prime ∧ (1522 + k₂ * (k₂ + 1) / 2).Prime ∧ (1522 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨1, 6, 9, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1523 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (1523 + k₁ * (k₁ + 1) / 2).Prime ∧ (1523 + k₂ * (k₂ + 1) / 2).Prime ∧ (1523 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨8, 12, 20, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1524 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (1524 + k₁ * (k₁ + 1) / 2).Prime ∧ (1524 + k₂ * (k₂ + 1) / 2).Prime ∧ (1524 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨10, 22, 49, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1525 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (1525 + k₁ * (k₁ + 1) / 2).Prime ∧ (1525 + k₂ * (k₂ + 1) / 2).Prime ∧ (1525 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨3, 7, 23, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1526 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (1526 + k₁ * (k₁ + 1) / 2).Prime ∧ (1526 + k₂ * (k₂ + 1) / 2).Prime ∧ (1526 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨9, 18, 26, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1527 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (1527 + k₁ * (k₁ + 1) / 2).Prime ∧ (1527 + k₂ * (k₂ + 1) / 2).Prime ∧ (1527 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨16, 28, 40, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1528 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (1528 + k₁ * (k₁ + 1) / 2).Prime ∧ (1528 + k₂ * (k₂ + 1) / 2).Prime ∧ (1528 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨2, 5, 6, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1529 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (1529 + k₁ * (k₁ + 1) / 2).Prime ∧ (1529 + k₂ * (k₂ + 1) / 2).Prime ∧ (1529 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨12, 27, 39, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1530 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (1530 + k₁ * (k₁ + 1) / 2).Prime ∧ (1530 + k₂ * (k₂ + 1) / 2).Prime ∧ (1530 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨1, 13, 22, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1531 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (1531 + k₁ * (k₁ + 1) / 2).Prime ∧ (1531 + k₂ * (k₂ + 1) / 2).Prime ∧ (1531 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨7, 8, 11, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1532 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (1532 + k₁ * (k₁ + 1) / 2).Prime ∧ (1532 + k₂ * (k₂ + 1) / 2).Prime ∧ (1532 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨6, 14, 30, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1533 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (1533 + k₁ * (k₁ + 1) / 2).Prime ∧ (1533 + k₂ * (k₂ + 1) / 2).Prime ∧ (1533 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨4, 16, 19, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1534 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (1534 + k₁ * (k₁ + 1) / 2).Prime ∧ (1534 + k₂ * (k₂ + 1) / 2).Prime ∧ (1534 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨5, 9, 22, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1535 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (1535 + k₁ * (k₁ + 1) / 2).Prime ∧ (1535 + k₂ * (k₂ + 1) / 2).Prime ∧ (1535 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨8, 11, 12, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1536 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (1536 + k₁ * (k₁ + 1) / 2).Prime ∧ (1536 + k₂ * (k₂ + 1) / 2).Prime ∧ (1536 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨13, 22, 25, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1537 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (1537 + k₁ * (k₁ + 1) / 2).Prime ∧ (1537 + k₂ * (k₂ + 1) / 2).Prime ∧ (1537 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨3, 15, 20, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1538 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (1538 + k₁ * (k₁ + 1) / 2).Prime ∧ (1538 + k₂ * (k₂ + 1) / 2).Prime ∧ (1538 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨5, 6, 9, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1539 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (1539 + k₁ * (k₁ + 1) / 2).Prime ∧ (1539 + k₂ * (k₂ + 1) / 2).Prime ∧ (1539 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨4, 7, 52, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1540 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (1540 + k₁ * (k₁ + 1) / 2).Prime ∧ (1540 + k₂ * (k₂ + 1) / 2).Prime ∧ (1540 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨2, 17, 37, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1541 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (1541 + k₁ * (k₁ + 1) / 2).Prime ∧ (1541 + k₂ * (k₂ + 1) / 2).Prime ∧ (1541 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨11, 12, 32, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1542 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (1542 + k₁ * (k₁ + 1) / 2).Prime ∧ (1542 + k₂ * (k₂ + 1) / 2).Prime ∧ (1542 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨1, 10, 25, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1543 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (1543 + k₁ * (k₁ + 1) / 2).Prime ∧ (1543 + k₂ * (k₂ + 1) / 2).Prime ∧ (1543 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨3, 4, 7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1544 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (1544 + k₁ * (k₁ + 1) / 2).Prime ∧ (1544 + k₂ * (k₂ + 1) / 2).Prime ∧ (1544 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨5, 17, 29, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1545 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (1545 + k₁ * (k₁ + 1) / 2).Prime ∧ (1545 + k₂ * (k₂ + 1) / 2).Prime ∧ (1545 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨28, 67, 112, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1546 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (1546 + k₁ * (k₁ + 1) / 2).Prime ∧ (1546 + k₂ * (k₂ + 1) / 2).Prime ∧ (1546 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨2, 6, 10, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1547 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (1547 + k₁ * (k₁ + 1) / 2).Prime ∧ (1547 + k₂ * (k₂ + 1) / 2).Prime ∧ (1547 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨3, 8, 11, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1548 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (1548 + k₁ * (k₁ + 1) / 2).Prime ∧ (1548 + k₂ * (k₂ + 1) / 2).Prime ∧ (1548 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨1, 22, 25, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1549 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (1549 + k₁ * (k₁ + 1) / 2).Prime ∧ (1549 + k₂ * (k₂ + 1) / 2).Prime ∧ (1549 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨4, 12, 15, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1550 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (1550 + k₁ * (k₁ + 1) / 2).Prime ∧ (1550 + k₂ * (k₂ + 1) / 2).Prime ∧ (1550 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨2, 6, 18, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1551 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (1551 + k₁ * (k₁ + 1) / 2).Prime ∧ (1551 + k₂ * (k₂ + 1) / 2).Prime ∧ (1551 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨7, 19, 40, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1552 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (1552 + k₁ * (k₁ + 1) / 2).Prime ∧ (1552 + k₂ * (k₂ + 1) / 2).Prime ∧ (1552 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨1, 5, 9, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1553 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (1553 + k₁ * (k₁ + 1) / 2).Prime ∧ (1553 + k₂ * (k₂ + 1) / 2).Prime ∧ (1553 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨3, 11, 27, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1554 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (1554 + k₁ * (k₁ + 1) / 2).Prime ∧ (1554 + k₂ * (k₂ + 1) / 2).Prime ∧ (1554 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨10, 25, 82, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1555 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (1555 + k₁ * (k₁ + 1) / 2).Prime ∧ (1555 + k₂ * (k₂ + 1) / 2).Prime ∧ (1555 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨7, 11, 23, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1556 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (1556 + k₁ * (k₁ + 1) / 2).Prime ∧ (1556 + k₂ * (k₂ + 1) / 2).Prime ∧ (1556 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨2, 5, 9, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1557 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (1557 + k₁ * (k₁ + 1) / 2).Prime ∧ (1557 + k₂ * (k₂ + 1) / 2).Prime ∧ (1557 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨4, 16, 19, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1558 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (1558 + k₁ * (k₁ + 1) / 2).Prime ∧ (1558 + k₂ * (k₂ + 1) / 2).Prime ∧ (1558 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨1, 6, 10, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1559 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (1559 + k₁ * (k₁ + 1) / 2).Prime ∧ (1559 + k₂ * (k₂ + 1) / 2).Prime ∧ (1559 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨12, 32, 39, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1560 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (1560 + k₁ * (k₁ + 1) / 2).Prime ∧ (1560 + k₂ * (k₂ + 1) / 2).Prime ∧ (1560 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨58, 73, 118, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1561 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (1561 + k₁ * (k₁ + 1) / 2).Prime ∧ (1561 + k₂ * (k₂ + 1) / 2).Prime ∧ (1561 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨3, 4, 8, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1562 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (1562 + k₁ * (k₁ + 1) / 2).Prime ∧ (1562 + k₂ * (k₂ + 1) / 2).Prime ∧ (1562 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨6, 9, 14, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1563 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (1563 + k₁ * (k₁ + 1) / 2).Prime ∧ (1563 + k₂ * (k₂ + 1) / 2).Prime ∧ (1563 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨16, 19, 40, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1564 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (1564 + k₁ * (k₁ + 1) / 2).Prime ∧ (1564 + k₂ * (k₂ + 1) / 2).Prime ∧ (1564 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨2, 5, 9, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1565 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (1565 + k₁ * (k₁ + 1) / 2).Prime ∧ (1565 + k₂ * (k₂ + 1) / 2).Prime ∧ (1565 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨3, 8, 47, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1566 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (1566 + k₁ * (k₁ + 1) / 2).Prime ∧ (1566 + k₂ * (k₂ + 1) / 2).Prime ∧ (1566 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨1, 10, 13, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1567 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (1567 + k₁ * (k₁ + 1) / 2).Prime ∧ (1567 + k₂ * (k₂ + 1) / 2).Prime ∧ (1567 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨20, 24, 28, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1568 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (1568 + k₁ * (k₁ + 1) / 2).Prime ∧ (1568 + k₂ * (k₂ + 1) / 2).Prime ∧ (1568 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨2, 5, 9, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1569 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (1569 + k₁ * (k₁ + 1) / 2).Prime ∧ (1569 + k₂ * (k₂ + 1) / 2).Prime ∧ (1569 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨4, 7, 19, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1570 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (1570 + k₁ * (k₁ + 1) / 2).Prime ∧ (1570 + k₂ * (k₂ + 1) / 2).Prime ∧ (1570 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨1, 17, 18, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1571 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (1571 + k₁ * (k₁ + 1) / 2).Prime ∧ (1571 + k₂ * (k₂ + 1) / 2).Prime ∧ (1571 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨8, 11, 23, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1572 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (1572 + k₁ * (k₁ + 1) / 2).Prime ∧ (1572 + k₂ * (k₂ + 1) / 2).Prime ∧ (1572 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨10, 13, 49, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1573 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (1573 + k₁ * (k₁ + 1) / 2).Prime ∧ (1573 + k₂ * (k₂ + 1) / 2).Prime ∧ (1573 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨3, 4, 7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1574 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (1574 + k₁ * (k₁ + 1) / 2).Prime ∧ (1574 + k₂ * (k₂ + 1) / 2).Prime ∧ (1574 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨9, 30, 42, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1575 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (1575 + k₁ * (k₁ + 1) / 2).Prime ∧ (1575 + k₂ * (k₂ + 1) / 2).Prime ∧ (1575 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨43, 52, 67, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1576 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (1576 + k₁ * (k₁ + 1) / 2).Prime ∧ (1576 + k₂ * (k₂ + 1) / 2).Prime ∧ (1576 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨2, 6, 9, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1577 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (1577 + k₁ * (k₁ + 1) / 2).Prime ∧ (1577 + k₂ * (k₂ + 1) / 2).Prime ∧ (1577 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨3, 8, 15, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1578 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (1578 + k₁ * (k₁ + 1) / 2).Prime ∧ (1578 + k₂ * (k₂ + 1) / 2).Prime ∧ (1578 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨1, 13, 22, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1579 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (1579 + k₁ * (k₁ + 1) / 2).Prime ∧ (1579 + k₂ * (k₂ + 1) / 2).Prime ∧ (1579 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨7, 12, 15, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1580 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (1580 + k₁ * (k₁ + 1) / 2).Prime ∧ (1580 + k₂ * (k₂ + 1) / 2).Prime ∧ (1580 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨2, 6, 17, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1581 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (1581 + k₁ * (k₁ + 1) / 2).Prime ∧ (1581 + k₂ * (k₂ + 1) / 2).Prime ∧ (1581 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨7, 28, 55, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1582 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (1582 + k₁ * (k₁ + 1) / 2).Prime ∧ (1582 + k₂ * (k₂ + 1) / 2).Prime ∧ (1582 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨1, 5, 9, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1583 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (1583 + k₁ * (k₁ + 1) / 2).Prime ∧ (1583 + k₂ * (k₂ + 1) / 2).Prime ∧ (1583 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨8, 32, 35, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1584 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (1584 + k₁ * (k₁ + 1) / 2).Prime ∧ (1584 + k₂ * (k₂ + 1) / 2).Prime ∧ (1584 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨34, 37, 82, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1585 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (1585 + k₁ * (k₁ + 1) / 2).Prime ∧ (1585 + k₂ * (k₂ + 1) / 2).Prime ∧ (1585 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨7, 8, 12, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1586 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (1586 + k₁ * (k₁ + 1) / 2).Prime ∧ (1586 + k₂ * (k₂ + 1) / 2).Prime ∧ (1586 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨5, 6, 41, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1587 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (1587 + k₁ * (k₁ + 1) / 2).Prime ∧ (1587 + k₂ * (k₂ + 1) / 2).Prime ∧ (1587 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨4, 16, 19, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1588 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (1588 + k₁ * (k₁ + 1) / 2).Prime ∧ (1588 + k₂ * (k₂ + 1) / 2).Prime ∧ (1588 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨6, 14, 17, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1589 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (1589 + k₁ * (k₁ + 1) / 2).Prime ∧ (1589 + k₂ * (k₂ + 1) / 2).Prime ∧ (1589 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨12, 15, 24, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1590 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (1590 + k₁ * (k₁ + 1) / 2).Prime ∧ (1590 + k₂ * (k₂ + 1) / 2).Prime ∧ (1590 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨37, 46, 58, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1591 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (1591 + k₁ * (k₁ + 1) / 2).Prime ∧ (1591 + k₂ * (k₂ + 1) / 2).Prime ∧ (1591 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨3, 4, 7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1592 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (1592 + k₁ * (k₁ + 1) / 2).Prime ∧ (1592 + k₂ * (k₂ + 1) / 2).Prime ∧ (1592 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨5, 6, 9, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1593 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (1593 + k₁ * (k₁ + 1) / 2).Prime ∧ (1593 + k₂ * (k₂ + 1) / 2).Prime ∧ (1593 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨7, 19, 28, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1594 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (1594 + k₁ * (k₁ + 1) / 2).Prime ∧ (1594 + k₂ * (k₂ + 1) / 2).Prime ∧ (1594 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨2, 5, 14, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1595 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (1595 + k₁ * (k₁ + 1) / 2).Prime ∧ (1595 + k₂ * (k₂ + 1) / 2).Prime ∧ (1595 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨3, 23, 27, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1596 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (1596 + k₁ * (k₁ + 1) / 2).Prime ∧ (1596 + k₂ * (k₂ + 1) / 2).Prime ∧ (1596 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨1, 46, 58, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1597 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (1597 + k₁ * (k₁ + 1) / 2).Prime ∧ (1597 + k₂ * (k₂ + 1) / 2).Prime ∧ (1597 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨4, 11, 16, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1598 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (1598 + k₁ * (k₁ + 1) / 2).Prime ∧ (1598 + k₂ * (k₂ + 1) / 2).Prime ∧ (1598 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨2, 5, 6, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1599 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (1599 + k₁ * (k₁ + 1) / 2).Prime ∧ (1599 + k₂ * (k₂ + 1) / 2).Prime ∧ (1599 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨4, 7, 19, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1600 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (1600 + k₁ * (k₁ + 1) / 2).Prime ∧ (1600 + k₂ * (k₂ + 1) / 2).Prime ∧ (1600 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨1, 6, 17, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1601 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (1601 + k₁ * (k₁ + 1) / 2).Prime ∧ (1601 + k₂ * (k₂ + 1) / 2).Prime ∧ (1601 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨3, 8, 11, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1602 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (1602 + k₁ * (k₁ + 1) / 2).Prime ∧ (1602 + k₂ * (k₂ + 1) / 2).Prime ∧ (1602 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨10, 13, 46, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1603 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (1603 + k₁ * (k₁ + 1) / 2).Prime ∧ (1603 + k₂ * (k₂ + 1) / 2).Prime ∧ (1603 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨3, 4, 11, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1604 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (1604 + k₁ * (k₁ + 1) / 2).Prime ∧ (1604 + k₂ * (k₂ + 1) / 2).Prime ∧ (1604 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨2, 5, 14, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1605 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (1605 + k₁ * (k₁ + 1) / 2).Prime ∧ (1605 + k₂ * (k₂ + 1) / 2).Prime ∧ (1605 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨16, 28, 43, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1606 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (1606 + k₁ * (k₁ + 1) / 2).Prime ∧ (1606 + k₂ * (k₂ + 1) / 2).Prime ∧ (1606 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨1, 2, 5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1607 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (1607 + k₁ * (k₁ + 1) / 2).Prime ∧ (1607 + k₂ * (k₂ + 1) / 2).Prime ∧ (1607 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨3, 24, 35, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1608 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (1608 + k₁ * (k₁ + 1) / 2).Prime ∧ (1608 + k₂ * (k₂ + 1) / 2).Prime ∧ (1608 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨1, 10, 13, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1609 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (1609 + k₁ * (k₁ + 1) / 2).Prime ∧ (1609 + k₂ * (k₂ + 1) / 2).Prime ∧ (1609 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨4, 7, 27, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1610 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (1610 + k₁ * (k₁ + 1) / 2).Prime ∧ (1610 + k₂ * (k₂ + 1) / 2).Prime ∧ (1610 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨2, 38, 53, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1611 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (1611 + k₁ * (k₁ + 1) / 2).Prime ∧ (1611 + k₂ * (k₂ + 1) / 2).Prime ∧ (1611 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨4, 16, 19, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1612 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (1612 + k₁ * (k₁ + 1) / 2).Prime ∧ (1612 + k₂ * (k₂ + 1) / 2).Prime ∧ (1612 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨1, 5, 9, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1613 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (1613 + k₁ * (k₁ + 1) / 2).Prime ∧ (1613 + k₂ * (k₂ + 1) / 2).Prime ∧ (1613 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨3, 15, 20, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1614 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (1614 + k₁ * (k₁ + 1) / 2).Prime ∧ (1614 + k₂ * (k₂ + 1) / 2).Prime ∧ (1614 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨10, 22, 70, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1615 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (1615 + k₁ * (k₁ + 1) / 2).Prime ∧ (1615 + k₂ * (k₂ + 1) / 2).Prime ∧ (1615 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨3, 12, 27, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1616 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (1616 + k₁ * (k₁ + 1) / 2).Prime ∧ (1616 + k₂ * (k₂ + 1) / 2).Prime ∧ (1616 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨2, 6, 14, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1617 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (1617 + k₁ * (k₁ + 1) / 2).Prime ∧ (1617 + k₂ * (k₂ + 1) / 2).Prime ∧ (1617 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨4, 16, 31, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1618 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (1618 + k₁ * (k₁ + 1) / 2).Prime ∧ (1618 + k₂ * (k₂ + 1) / 2).Prime ∧ (1618 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨1, 2, 9, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1619 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (1619 + k₁ * (k₁ + 1) / 2).Prime ∧ (1619 + k₂ * (k₂ + 1) / 2).Prime ∧ (1619 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨12, 27, 39, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1620 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (1620 + k₁ * (k₁ + 1) / 2).Prime ∧ (1620 + k₂ * (k₂ + 1) / 2).Prime ∧ (1620 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨1, 22, 58, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1621 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (1621 + k₁ * (k₁ + 1) / 2).Prime ∧ (1621 + k₂ * (k₂ + 1) / 2).Prime ∧ (1621 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨3, 8, 12, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1622 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (1622 + k₁ * (k₁ + 1) / 2).Prime ∧ (1622 + k₂ * (k₂ + 1) / 2).Prime ∧ (1622 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨5, 9, 26, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1623 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (1623 + k₁ * (k₁ + 1) / 2).Prime ∧ (1623 + k₂ * (k₂ + 1) / 2).Prime ∧ (1623 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨16, 28, 52, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1624 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (1624 + k₁ * (k₁ + 1) / 2).Prime ∧ (1624 + k₂ * (k₂ + 1) / 2).Prime ∧ (1624 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨2, 9, 17, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1625 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (1625 + k₁ * (k₁ + 1) / 2).Prime ∧ (1625 + k₂ * (k₂ + 1) / 2).Prime ∧ (1625 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨23, 27, 32, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1626 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (1626 + k₁ * (k₁ + 1) / 2).Prime ∧ (1626 + k₂ * (k₂ + 1) / 2).Prime ∧ (1626 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨1, 22, 25, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1627 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (1627 + k₁ * (k₁ + 1) / 2).Prime ∧ (1627 + k₂ * (k₂ + 1) / 2).Prime ∧ (1627 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨4, 8, 11, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1628 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (1628 + k₁ * (k₁ + 1) / 2).Prime ∧ (1628 + k₂ * (k₂ + 1) / 2).Prime ∧ (1628 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨14, 26, 29, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1629 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (1629 + k₁ * (k₁ + 1) / 2).Prime ∧ (1629 + k₂ * (k₂ + 1) / 2).Prime ∧ (1629 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨7, 55, 64, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1630 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (1630 + k₁ * (k₁ + 1) / 2).Prime ∧ (1630 + k₂ * (k₂ + 1) / 2).Prime ∧ (1630 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨13, 17, 18, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1631 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (1631 + k₁ * (k₁ + 1) / 2).Prime ∧ (1631 + k₂ * (k₂ + 1) / 2).Prime ∧ (1631 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨3, 8, 11, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1632 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (1632 + k₁ * (k₁ + 1) / 2).Prime ∧ (1632 + k₂ * (k₂ + 1) / 2).Prime ∧ (1632 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨13, 46, 49, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1633 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (1633 + k₁ * (k₁ + 1) / 2).Prime ∧ (1633 + k₂ * (k₂ + 1) / 2).Prime ∧ (1633 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨8, 11, 15, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1634 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (1634 + k₁ * (k₁ + 1) / 2).Prime ∧ (1634 + k₂ * (k₂ + 1) / 2).Prime ∧ (1634 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨2, 17, 29, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1635 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (1635 + k₁ * (k₁ + 1) / 2).Prime ∧ (1635 + k₂ * (k₂ + 1) / 2).Prime ∧ (1635 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨7, 31, 76, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1636 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (1636 + k₁ * (k₁ + 1) / 2).Prime ∧ (1636 + k₂ * (k₂ + 1) / 2).Prime ∧ (1636 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨1, 6, 14, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1637 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (1637 + k₁ * (k₁ + 1) / 2).Prime ∧ (1637 + k₂ * (k₂ + 1) / 2).Prime ∧ (1637 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨20, 23, 35, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1638 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (1638 + k₁ * (k₁ + 1) / 2).Prime ∧ (1638 + k₂ * (k₂ + 1) / 2).Prime ∧ (1638 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨10, 37, 46, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1639 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (1639 + k₁ * (k₁ + 1) / 2).Prime ∧ (1639 + k₂ * (k₂ + 1) / 2).Prime ∧ (1639 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨7, 15, 27, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1640 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (1640 + k₁ * (k₁ + 1) / 2).Prime ∧ (1640 + k₂ * (k₂ + 1) / 2).Prime ∧ (1640 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨18, 21, 38, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1641 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (1641 + k₁ * (k₁ + 1) / 2).Prime ∧ (1641 + k₂ * (k₂ + 1) / 2).Prime ∧ (1641 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨7, 16, 19, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1642 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (1642 + k₁ * (k₁ + 1) / 2).Prime ∧ (1642 + k₂ * (k₂ + 1) / 2).Prime ∧ (1642 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨5, 6, 10, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1643 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (1643 + k₁ * (k₁ + 1) / 2).Prime ∧ (1643 + k₂ * (k₂ + 1) / 2).Prime ∧ (1643 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨11, 12, 35, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1644 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (1644 + k₁ * (k₁ + 1) / 2).Prime ∧ (1644 + k₂ * (k₂ + 1) / 2).Prime ∧ (1644 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨10, 34, 37, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1645 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (1645 + k₁ * (k₁ + 1) / 2).Prime ∧ (1645 + k₂ * (k₂ + 1) / 2).Prime ∧ (1645 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨12, 31, 36, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1646 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (1646 + k₁ * (k₁ + 1) / 2).Prime ∧ (1646 + k₂ * (k₂ + 1) / 2).Prime ∧ (1646 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨6, 21, 26, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1647 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (1647 + k₁ * (k₁ + 1) / 2).Prime ∧ (1647 + k₂ * (k₂ + 1) / 2).Prime ∧ (1647 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨4, 16, 28, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1648 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (1648 + k₁ * (k₁ + 1) / 2).Prime ∧ (1648 + k₂ * (k₂ + 1) / 2).Prime ∧ (1648 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨5, 6, 9, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1649 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (1649 + k₁ * (k₁ + 1) / 2).Prime ∧ (1649 + k₂ * (k₂ + 1) / 2).Prime ∧ (1649 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨24, 27, 47, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1650 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (1650 + k₁ * (k₁ + 1) / 2).Prime ∧ (1650 + k₂ * (k₂ + 1) / 2).Prime ∧ (1650 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨13, 46, 58, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1651 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (1651 + k₁ * (k₁ + 1) / 2).Prime ∧ (1651 + k₂ * (k₂ + 1) / 2).Prime ∧ (1651 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨3, 16, 20, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1652 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (1652 + k₁ * (k₁ + 1) / 2).Prime ∧ (1652 + k₂ * (k₂ + 1) / 2).Prime ∧ (1652 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨5, 9, 18, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1653 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (1653 + k₁ * (k₁ + 1) / 2).Prime ∧ (1653 + k₂ * (k₂ + 1) / 2).Prime ∧ (1653 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨4, 16, 40, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1654 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (1654 + k₁ * (k₁ + 1) / 2).Prime ∧ (1654 + k₂ * (k₂ + 1) / 2).Prime ∧ (1654 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨2, 5, 9, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1655 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (1655 + k₁ * (k₁ + 1) / 2).Prime ∧ (1655 + k₂ * (k₂ + 1) / 2).Prime ∧ (1655 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨11, 12, 23, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1656 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (1656 + k₁ * (k₁ + 1) / 2).Prime ∧ (1656 + k₂ * (k₂ + 1) / 2).Prime ∧ (1656 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨1, 13, 34, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1657 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (1657 + k₁ * (k₁ + 1) / 2).Prime ∧ (1657 + k₂ * (k₂ + 1) / 2).Prime ∧ (1657 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨3, 4, 8, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1658 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (1658 + k₁ * (k₁ + 1) / 2).Prime ∧ (1658 + k₂ * (k₂ + 1) / 2).Prime ∧ (1658 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨17, 21, 38, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1659 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (1659 + k₁ * (k₁ + 1) / 2).Prime ∧ (1659 + k₂ * (k₂ + 1) / 2).Prime ∧ (1659 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨4, 52, 64, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1660 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (1660 + k₁ * (k₁ + 1) / 2).Prime ∧ (1660 + k₂ * (k₂ + 1) / 2).Prime ∧ (1660 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨2, 18, 22, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1661 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (1661 + k₁ * (k₁ + 1) / 2).Prime ∧ (1661 + k₂ * (k₂ + 1) / 2).Prime ∧ (1661 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨3, 8, 20, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1662 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (1662 + k₁ * (k₁ + 1) / 2).Prime ∧ (1662 + k₂ * (k₂ + 1) / 2).Prime ∧ (1662 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨1, 13, 25, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1663 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (1663 + k₁ * (k₁ + 1) / 2).Prime ∧ (1663 + k₂ * (k₂ + 1) / 2).Prime ∧ (1663 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨3, 8, 12, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1664 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (1664 + k₁ * (k₁ + 1) / 2).Prime ∧ (1664 + k₂ * (k₂ + 1) / 2).Prime ∧ (1664 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨2, 9, 29, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1665 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (1665 + k₁ * (k₁ + 1) / 2).Prime ∧ (1665 + k₂ * (k₂ + 1) / 2).Prime ∧ (1665 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨7, 16, 31, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1666 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (1666 + k₁ * (k₁ + 1) / 2).Prime ∧ (1666 + k₂ * (k₂ + 1) / 2).Prime ∧ (1666 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨1, 2, 10, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1667 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (1667 + k₁ * (k₁ + 1) / 2).Prime ∧ (1667 + k₂ * (k₂ + 1) / 2).Prime ∧ (1667 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨11, 15, 20, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1668 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (1668 + k₁ * (k₁ + 1) / 2).Prime ∧ (1668 + k₂ * (k₂ + 1) / 2).Prime ∧ (1668 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨1, 10, 13, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1669 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (1669 + k₁ * (k₁ + 1) / 2).Prime ∧ (1669 + k₂ * (k₂ + 1) / 2).Prime ∧ (1669 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨7, 12, 15, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1670 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (1670 + k₁ * (k₁ + 1) / 2).Prime ∧ (1670 + k₂ * (k₂ + 1) / 2).Prime ∧ (1670 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨17, 21, 38, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private theorem block_1521_1545 (n : ℕ) (hlo : 1521 ≤ n) (hhi : n ≤ 1545) (h0 : 1 ≤ n) :
    ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (n + k₁ * (k₁ + 1) / 2).Prime ∧ (n + k₂ * (k₂ + 1) / 2).Prime ∧ (n + k₃ * (k₃ + 1) / 2).Prime := by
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
private theorem block_1546_1570 (n : ℕ) (hlo : 1546 ≤ n) (hhi : n ≤ 1570) (h0 : 1 ≤ n) :
    ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (n + k₁ * (k₁ + 1) / 2).Prime ∧ (n + k₂ * (k₂ + 1) / 2).Prime ∧ (n + k₃ * (k₃ + 1) / 2).Prime := by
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
private theorem block_1571_1595 (n : ℕ) (hlo : 1571 ≤ n) (hhi : n ≤ 1595) (h0 : 1 ≤ n) :
    ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (n + k₁ * (k₁ + 1) / 2).Prime ∧ (n + k₂ * (k₂ + 1) / 2).Prime ∧ (n + k₃ * (k₃ + 1) / 2).Prime := by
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
private theorem block_1596_1620 (n : ℕ) (hlo : 1596 ≤ n) (hhi : n ≤ 1620) (h0 : 1 ≤ n) :
    ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (n + k₁ * (k₁ + 1) / 2).Prime ∧ (n + k₂ * (k₂ + 1) / 2).Prime ∧ (n + k₃ * (k₃ + 1) / 2).Prime := by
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
private theorem block_1621_1645 (n : ℕ) (hlo : 1621 ≤ n) (hhi : n ≤ 1645) (h0 : 1 ≤ n) :
    ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (n + k₁ * (k₁ + 1) / 2).Prime ∧ (n + k₂ * (k₂ + 1) / 2).Prime ∧ (n + k₃ * (k₃ + 1) / 2).Prime := by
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
private theorem block_1646_1670 (n : ℕ) (hlo : 1646 ≤ n) (hhi : n ≤ 1670) (h0 : 1 ≤ n) :
    ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (n + k₁ * (k₁ + 1) / 2).Prime ∧ (n + k₂ * (k₂ + 1) / 2).Prime ∧ (n + k₃ * (k₃ + 1) / 2).Prime := by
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

private theorem of_range (n : ℕ) (hlo : 1521 ≤ n) (hN : n ≤ 1670) (h0 : 1 ≤ n) :
    ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (n + k₁ * (k₁ + 1) / 2).Prime ∧ (n + k₂ * (k₂ + 1) / 2).Prime ∧ (n + k₃ * (k₃ + 1) / 2).Prime := by
  rcases Nat.lt_or_ge n 1546 with h1546 | h1546
  · exact block_1521_1545 n hlo (Nat.lt_succ_iff.mp h1546) h0
  rcases Nat.lt_or_ge n 1571 with h1571 | h1571
  · exact block_1546_1570 n h1546 (Nat.lt_succ_iff.mp h1571) h0
  rcases Nat.lt_or_ge n 1596 with h1596 | h1596
  · exact block_1571_1595 n h1571 (Nat.lt_succ_iff.mp h1596) h0
  rcases Nat.lt_or_ge n 1621 with h1621 | h1621
  · exact block_1596_1620 n h1596 (Nat.lt_succ_iff.mp h1621) h0
  rcases Nat.lt_or_ge n 1646 with h1646 | h1646
  · exact block_1621_1645 n h1621 (Nat.lt_succ_iff.mp h1646) h0
  exact block_1646_1670 n h1646 hN h0

def H1 : Prop := ∀ n : ℕ, 1520 < n → n ≤ 1670 → 1 ≤ n → ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (n + k₁ * (k₁ + 1) / 2).Prime ∧ (n + k₂ * (k₂ + 1) / 2).Prime ∧ (n + k₃ * (k₃ + 1) / 2).Prime

def H2 : Prop := ∀ n : ℕ, 1670 < n → 1 ≤ n → ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (n + k₁ * (k₁ + 1) / 2).Prime ∧ (n + k₂ * (k₂ + 1) / 2).Prime ∧ (n + k₃ * (k₃ + 1) / 2).Prime

theorem H1_holds : H1 := by
  intro n hlo hhi h0
  have hl : 1521 ≤ n := by omega
  exact of_range n hl hhi h0

theorem main : H1 → H2 → OMA.R_oeis_a249113_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 n hlo a0
  by_cases hle : n ≤ 1670
  · exact h1 n hlo hle a0
  · exact h2 n (by omega) a0

end OMA.R_oeis_a249113_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

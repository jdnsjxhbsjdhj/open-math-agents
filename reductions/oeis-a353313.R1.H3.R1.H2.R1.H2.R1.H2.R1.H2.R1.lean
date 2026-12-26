import OMAReductions.R_oeis_a353313_R1_H3_R1_H2_R1_H2_R1_H2_R1
import Mathlib

/-! Threshold split for H2 of oeis-a353313.R1.H3.R1.H2.R1.H2.R1.H2.R1 at n = 1706 (cases in [1557, 1706]). -/

namespace OMA.R_oeis_a353313_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1

open OMA.S_oeis_a353313

private lemma step_trans {k1 k2 x y z : ℕ} (h1 : step^[k1] x = y) (h2 : step^[k2] y = z) :
    step^[k1 + k2] x = z := by
  rw [add_comm, Function.iterate_add_apply, h1, h2]

private lemma mk_cycle {n t p y : ℕ} (hp : 0 < p) (h3 : 3 ∣ y)
    (ht : step^[t] n = y) (hper : step^[p] y = y) :
    ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] n ∧ step^[p] (step^[t] n) = step^[t] n :=
  ⟨t, p, hp, ht ▸ h3, by rw [ht, hper]⟩

private theorem exists_1557 (hr : 1557 % 27 = 14) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1557 ∧ step^[p] (step^[t] 1557) = step^[t] 1557 :=
  absurd hr (by decide)
private theorem exists_1558 (hr : 1558 % 27 = 14) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1558 ∧ step^[p] (step^[t] 1558) = step^[t] 1558 :=
  absurd hr (by decide)
private theorem exists_1559 (hr : 1559 % 27 = 14) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1559 ∧ step^[p] (step^[t] 1559) = step^[t] 1559 :=
  absurd hr (by decide)
private theorem exists_1560 (hr : 1560 % 27 = 14) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1560 ∧ step^[p] (step^[t] 1560) = step^[t] 1560 :=
  absurd hr (by decide)
private theorem exists_1561 (hr : 1561 % 27 = 14) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1561 ∧ step^[p] (step^[t] 1561) = step^[t] 1561 :=
  absurd hr (by decide)
private theorem exists_1562 (hr : 1562 % 27 = 14) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1562 ∧ step^[p] (step^[t] 1562) = step^[t] 1562 :=
  absurd hr (by decide)
private theorem exists_1563 (hr : 1563 % 27 = 14) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1563 ∧ step^[p] (step^[t] 1563) = step^[t] 1563 :=
  absurd hr (by decide)
private theorem exists_1564 (hr : 1564 % 27 = 14) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1564 ∧ step^[p] (step^[t] 1564) = step^[t] 1564 :=
  absurd hr (by decide)
private theorem exists_1565 (hr : 1565 % 27 = 14) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1565 ∧ step^[p] (step^[t] 1565) = step^[t] 1565 :=
  absurd hr (by decide)
private theorem exists_1566 (hr : 1566 % 27 = 14) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1566 ∧ step^[p] (step^[t] 1566) = step^[t] 1566 :=
  absurd hr (by decide)
private theorem exists_1567 (hr : 1567 % 27 = 14) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1567 ∧ step^[p] (step^[t] 1567) = step^[t] 1567 :=
  absurd hr (by decide)
private theorem exists_1568 (hr : 1568 % 27 = 14) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1568 ∧ step^[p] (step^[t] 1568) = step^[t] 1568 :=
  absurd hr (by decide)
private theorem exists_1569 (hr : 1569 % 27 = 14) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1569 ∧ step^[p] (step^[t] 1569) = step^[t] 1569 :=
  absurd hr (by decide)
private theorem exists_1570 (hr : 1570 % 27 = 14) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1570 ∧ step^[p] (step^[t] 1570) = step^[t] 1570 :=
  absurd hr (by decide)
private theorem exists_1571 (hr : 1571 % 27 = 14) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1571 ∧ step^[p] (step^[t] 1571) = step^[t] 1571 :=
  absurd hr (by decide)
private theorem exists_1572 (hr : 1572 % 27 = 14) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1572 ∧ step^[p] (step^[t] 1572) = step^[t] 1572 :=
  absurd hr (by decide)
private theorem exists_1573 (hr : 1573 % 27 = 14) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1573 ∧ step^[p] (step^[t] 1573) = step^[t] 1573 :=
  absurd hr (by decide)
private theorem exists_1574 (hr : 1574 % 27 = 14) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1574 ∧ step^[p] (step^[t] 1574) = step^[t] 1574 :=
  absurd hr (by decide)
private theorem exists_1575 (hr : 1575 % 27 = 14) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1575 ∧ step^[p] (step^[t] 1575) = step^[t] 1575 :=
  absurd hr (by decide)
private theorem exists_1576 (hr : 1576 % 27 = 14) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1576 ∧ step^[p] (step^[t] 1576) = step^[t] 1576 :=
  absurd hr (by decide)
private theorem exists_1577 (hr : 1577 % 27 = 14) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1577 ∧ step^[p] (step^[t] 1577) = step^[t] 1577 :=
  absurd hr (by decide)
private theorem exists_1578 (hr : 1578 % 27 = 14) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1578 ∧ step^[p] (step^[t] 1578) = step^[t] 1578 :=
  absurd hr (by decide)
private theorem exists_1579 (hr : 1579 % 27 = 14) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1579 ∧ step^[p] (step^[t] 1579) = step^[t] 1579 :=
  absurd hr (by decide)
private theorem exists_1580 (hr : 1580 % 27 = 14) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1580 ∧ step^[p] (step^[t] 1580) = step^[t] 1580 :=
  mk_cycle (by omega) (by decide) (step_trans (step_trans (by decide : step^[15] 1580 = 5395) (by decide : step^[15] 5395 = 744)) (step_trans (by decide : step^[15] 744 = 109) (by decide : step^[11] 109 = 60))) (by decide : step^[3] 60 = 60)
private theorem exists_1581 (hr : 1581 % 27 = 14) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1581 ∧ step^[p] (step^[t] 1581) = step^[t] 1581 :=
  absurd hr (by decide)
private theorem exists_1582 (hr : 1582 % 27 = 14) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1582 ∧ step^[p] (step^[t] 1582) = step^[t] 1582 :=
  absurd hr (by decide)
private theorem exists_1583 (hr : 1583 % 27 = 14) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1583 ∧ step^[p] (step^[t] 1583) = step^[t] 1583 :=
  absurd hr (by decide)
private theorem exists_1584 (hr : 1584 % 27 = 14) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1584 ∧ step^[p] (step^[t] 1584) = step^[t] 1584 :=
  absurd hr (by decide)
private theorem exists_1585 (hr : 1585 % 27 = 14) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1585 ∧ step^[p] (step^[t] 1585) = step^[t] 1585 :=
  absurd hr (by decide)
private theorem exists_1586 (hr : 1586 % 27 = 14) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1586 ∧ step^[p] (step^[t] 1586) = step^[t] 1586 :=
  absurd hr (by decide)
private theorem exists_1587 (hr : 1587 % 27 = 14) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1587 ∧ step^[p] (step^[t] 1587) = step^[t] 1587 :=
  absurd hr (by decide)
private theorem exists_1588 (hr : 1588 % 27 = 14) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1588 ∧ step^[p] (step^[t] 1588) = step^[t] 1588 :=
  absurd hr (by decide)
private theorem exists_1589 (hr : 1589 % 27 = 14) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1589 ∧ step^[p] (step^[t] 1589) = step^[t] 1589 :=
  absurd hr (by decide)
private theorem exists_1590 (hr : 1590 % 27 = 14) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1590 ∧ step^[p] (step^[t] 1590) = step^[t] 1590 :=
  absurd hr (by decide)
private theorem exists_1591 (hr : 1591 % 27 = 14) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1591 ∧ step^[p] (step^[t] 1591) = step^[t] 1591 :=
  absurd hr (by decide)
private theorem exists_1592 (hr : 1592 % 27 = 14) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1592 ∧ step^[p] (step^[t] 1592) = step^[t] 1592 :=
  absurd hr (by decide)
private theorem exists_1593 (hr : 1593 % 27 = 14) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1593 ∧ step^[p] (step^[t] 1593) = step^[t] 1593 :=
  absurd hr (by decide)
private theorem exists_1594 (hr : 1594 % 27 = 14) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1594 ∧ step^[p] (step^[t] 1594) = step^[t] 1594 :=
  absurd hr (by decide)
private theorem exists_1595 (hr : 1595 % 27 = 14) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1595 ∧ step^[p] (step^[t] 1595) = step^[t] 1595 :=
  absurd hr (by decide)
private theorem exists_1596 (hr : 1596 % 27 = 14) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1596 ∧ step^[p] (step^[t] 1596) = step^[t] 1596 :=
  absurd hr (by decide)
private theorem exists_1597 (hr : 1597 % 27 = 14) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1597 ∧ step^[p] (step^[t] 1597) = step^[t] 1597 :=
  absurd hr (by decide)
private theorem exists_1598 (hr : 1598 % 27 = 14) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1598 ∧ step^[p] (step^[t] 1598) = step^[t] 1598 :=
  absurd hr (by decide)
private theorem exists_1599 (hr : 1599 % 27 = 14) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1599 ∧ step^[p] (step^[t] 1599) = step^[t] 1599 :=
  absurd hr (by decide)
private theorem exists_1600 (hr : 1600 % 27 = 14) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1600 ∧ step^[p] (step^[t] 1600) = step^[t] 1600 :=
  absurd hr (by decide)
private theorem exists_1601 (hr : 1601 % 27 = 14) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1601 ∧ step^[p] (step^[t] 1601) = step^[t] 1601 :=
  absurd hr (by decide)
private theorem exists_1602 (hr : 1602 % 27 = 14) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1602 ∧ step^[p] (step^[t] 1602) = step^[t] 1602 :=
  absurd hr (by decide)
private theorem exists_1603 (hr : 1603 % 27 = 14) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1603 ∧ step^[p] (step^[t] 1603) = step^[t] 1603 :=
  absurd hr (by decide)
private theorem exists_1604 (hr : 1604 % 27 = 14) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1604 ∧ step^[p] (step^[t] 1604) = step^[t] 1604 :=
  absurd hr (by decide)
private theorem exists_1605 (hr : 1605 % 27 = 14) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1605 ∧ step^[p] (step^[t] 1605) = step^[t] 1605 :=
  absurd hr (by decide)
private theorem exists_1606 (hr : 1606 % 27 = 14) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1606 ∧ step^[p] (step^[t] 1606) = step^[t] 1606 :=
  absurd hr (by decide)
private theorem exists_1607 (hr : 1607 % 27 = 14) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1607 ∧ step^[p] (step^[t] 1607) = step^[t] 1607 :=
  mk_cycle (by omega) (by decide) (step_trans (step_trans (step_trans (by decide : step^[15] 1607 = 27435) (by decide : step^[15] 27435 = 466965)) (step_trans (by decide : step^[15] 466965 = 2550) (by decide : step^[15] 2550 = 351))) (by decide : step^[6] 351 = 15)) (step_trans (step_trans (step_trans (by decide : step^[15] 15 = 2048) (by decide : step^[15] 2048 = 174935)) (step_trans (by decide : step^[15] 174935 = 595300) (by decide : step^[15] 595300 = 81185))) (step_trans (step_trans (by decide : step^[15] 81185 = 276294) (by decide : step^[15] 276294 = 7534)) (by decide : step^[13] 7534 = 15)))
private theorem exists_1608 (hr : 1608 % 27 = 14) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1608 ∧ step^[p] (step^[t] 1608) = step^[t] 1608 :=
  absurd hr (by decide)
private theorem exists_1609 (hr : 1609 % 27 = 14) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1609 ∧ step^[p] (step^[t] 1609) = step^[t] 1609 :=
  absurd hr (by decide)
private theorem exists_1610 (hr : 1610 % 27 = 14) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1610 ∧ step^[p] (step^[t] 1610) = step^[t] 1610 :=
  absurd hr (by decide)
private theorem exists_1611 (hr : 1611 % 27 = 14) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1611 ∧ step^[p] (step^[t] 1611) = step^[t] 1611 :=
  absurd hr (by decide)
private theorem exists_1612 (hr : 1612 % 27 = 14) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1612 ∧ step^[p] (step^[t] 1612) = step^[t] 1612 :=
  absurd hr (by decide)
private theorem exists_1613 (hr : 1613 % 27 = 14) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1613 ∧ step^[p] (step^[t] 1613) = step^[t] 1613 :=
  absurd hr (by decide)
private theorem exists_1614 (hr : 1614 % 27 = 14) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1614 ∧ step^[p] (step^[t] 1614) = step^[t] 1614 :=
  absurd hr (by decide)
private theorem exists_1615 (hr : 1615 % 27 = 14) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1615 ∧ step^[p] (step^[t] 1615) = step^[t] 1615 :=
  absurd hr (by decide)
private theorem exists_1616 (hr : 1616 % 27 = 14) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1616 ∧ step^[p] (step^[t] 1616) = step^[t] 1616 :=
  absurd hr (by decide)
private theorem exists_1617 (hr : 1617 % 27 = 14) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1617 ∧ step^[p] (step^[t] 1617) = step^[t] 1617 :=
  absurd hr (by decide)
private theorem exists_1618 (hr : 1618 % 27 = 14) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1618 ∧ step^[p] (step^[t] 1618) = step^[t] 1618 :=
  absurd hr (by decide)
private theorem exists_1619 (hr : 1619 % 27 = 14) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1619 ∧ step^[p] (step^[t] 1619) = step^[t] 1619 :=
  absurd hr (by decide)
private theorem exists_1620 (hr : 1620 % 27 = 14) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1620 ∧ step^[p] (step^[t] 1620) = step^[t] 1620 :=
  absurd hr (by decide)
private theorem exists_1621 (hr : 1621 % 27 = 14) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1621 ∧ step^[p] (step^[t] 1621) = step^[t] 1621 :=
  absurd hr (by decide)
private theorem exists_1622 (hr : 1622 % 27 = 14) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1622 ∧ step^[p] (step^[t] 1622) = step^[t] 1622 :=
  absurd hr (by decide)
private theorem exists_1623 (hr : 1623 % 27 = 14) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1623 ∧ step^[p] (step^[t] 1623) = step^[t] 1623 :=
  absurd hr (by decide)
private theorem exists_1624 (hr : 1624 % 27 = 14) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1624 ∧ step^[p] (step^[t] 1624) = step^[t] 1624 :=
  absurd hr (by decide)
private theorem exists_1625 (hr : 1625 % 27 = 14) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1625 ∧ step^[p] (step^[t] 1625) = step^[t] 1625 :=
  absurd hr (by decide)
private theorem exists_1626 (hr : 1626 % 27 = 14) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1626 ∧ step^[p] (step^[t] 1626) = step^[t] 1626 :=
  absurd hr (by decide)
private theorem exists_1627 (hr : 1627 % 27 = 14) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1627 ∧ step^[p] (step^[t] 1627) = step^[t] 1627 :=
  absurd hr (by decide)
private theorem exists_1628 (hr : 1628 % 27 = 14) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1628 ∧ step^[p] (step^[t] 1628) = step^[t] 1628 :=
  absurd hr (by decide)
private theorem exists_1629 (hr : 1629 % 27 = 14) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1629 ∧ step^[p] (step^[t] 1629) = step^[t] 1629 :=
  absurd hr (by decide)
private theorem exists_1630 (hr : 1630 % 27 = 14) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1630 ∧ step^[p] (step^[t] 1630) = step^[t] 1630 :=
  absurd hr (by decide)
private theorem exists_1631 (hr : 1631 % 27 = 14) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1631 ∧ step^[p] (step^[t] 1631) = step^[t] 1631 :=
  absurd hr (by decide)
private theorem exists_1632 (hr : 1632 % 27 = 14) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1632 ∧ step^[p] (step^[t] 1632) = step^[t] 1632 :=
  absurd hr (by decide)
private theorem exists_1633 (hr : 1633 % 27 = 14) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1633 ∧ step^[p] (step^[t] 1633) = step^[t] 1633 :=
  absurd hr (by decide)
private theorem exists_1634 (hr : 1634 % 27 = 14) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1634 ∧ step^[p] (step^[t] 1634) = step^[t] 1634 :=
  mk_cycle (by omega) (by decide) (step_trans (by decide : step^[15] 1634 = 225) (by decide : step^[1] 225 = 75)) (by decide : step^[3] 75 = 75)
private theorem exists_1635 (hr : 1635 % 27 = 14) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1635 ∧ step^[p] (step^[t] 1635) = step^[t] 1635 :=
  absurd hr (by decide)
private theorem exists_1636 (hr : 1636 % 27 = 14) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1636 ∧ step^[p] (step^[t] 1636) = step^[t] 1636 :=
  absurd hr (by decide)
private theorem exists_1637 (hr : 1637 % 27 = 14) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1637 ∧ step^[p] (step^[t] 1637) = step^[t] 1637 :=
  absurd hr (by decide)
private theorem exists_1638 (hr : 1638 % 27 = 14) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1638 ∧ step^[p] (step^[t] 1638) = step^[t] 1638 :=
  absurd hr (by decide)
private theorem exists_1639 (hr : 1639 % 27 = 14) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1639 ∧ step^[p] (step^[t] 1639) = step^[t] 1639 :=
  absurd hr (by decide)
private theorem exists_1640 (hr : 1640 % 27 = 14) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1640 ∧ step^[p] (step^[t] 1640) = step^[t] 1640 :=
  absurd hr (by decide)
private theorem exists_1641 (hr : 1641 % 27 = 14) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1641 ∧ step^[p] (step^[t] 1641) = step^[t] 1641 :=
  absurd hr (by decide)
private theorem exists_1642 (hr : 1642 % 27 = 14) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1642 ∧ step^[p] (step^[t] 1642) = step^[t] 1642 :=
  absurd hr (by decide)
private theorem exists_1643 (hr : 1643 % 27 = 14) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1643 ∧ step^[p] (step^[t] 1643) = step^[t] 1643 :=
  absurd hr (by decide)
private theorem exists_1644 (hr : 1644 % 27 = 14) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1644 ∧ step^[p] (step^[t] 1644) = step^[t] 1644 :=
  absurd hr (by decide)
private theorem exists_1645 (hr : 1645 % 27 = 14) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1645 ∧ step^[p] (step^[t] 1645) = step^[t] 1645 :=
  absurd hr (by decide)
private theorem exists_1646 (hr : 1646 % 27 = 14) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1646 ∧ step^[p] (step^[t] 1646) = step^[t] 1646 :=
  absurd hr (by decide)
private theorem exists_1647 (hr : 1647 % 27 = 14) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1647 ∧ step^[p] (step^[t] 1647) = step^[t] 1647 :=
  absurd hr (by decide)
private theorem exists_1648 (hr : 1648 % 27 = 14) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1648 ∧ step^[p] (step^[t] 1648) = step^[t] 1648 :=
  absurd hr (by decide)
private theorem exists_1649 (hr : 1649 % 27 = 14) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1649 ∧ step^[p] (step^[t] 1649) = step^[t] 1649 :=
  absurd hr (by decide)
private theorem exists_1650 (hr : 1650 % 27 = 14) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1650 ∧ step^[p] (step^[t] 1650) = step^[t] 1650 :=
  absurd hr (by decide)
private theorem exists_1651 (hr : 1651 % 27 = 14) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1651 ∧ step^[p] (step^[t] 1651) = step^[t] 1651 :=
  absurd hr (by decide)
private theorem exists_1652 (hr : 1652 % 27 = 14) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1652 ∧ step^[p] (step^[t] 1652) = step^[t] 1652 :=
  absurd hr (by decide)
private theorem exists_1653 (hr : 1653 % 27 = 14) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1653 ∧ step^[p] (step^[t] 1653) = step^[t] 1653 :=
  absurd hr (by decide)
private theorem exists_1654 (hr : 1654 % 27 = 14) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1654 ∧ step^[p] (step^[t] 1654) = step^[t] 1654 :=
  absurd hr (by decide)
private theorem exists_1655 (hr : 1655 % 27 = 14) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1655 ∧ step^[p] (step^[t] 1655) = step^[t] 1655 :=
  absurd hr (by decide)
private theorem exists_1656 (hr : 1656 % 27 = 14) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1656 ∧ step^[p] (step^[t] 1656) = step^[t] 1656 :=
  absurd hr (by decide)
private theorem exists_1657 (hr : 1657 % 27 = 14) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1657 ∧ step^[p] (step^[t] 1657) = step^[t] 1657 :=
  absurd hr (by decide)
private theorem exists_1658 (hr : 1658 % 27 = 14) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1658 ∧ step^[p] (step^[t] 1658) = step^[t] 1658 :=
  absurd hr (by decide)
private theorem exists_1659 (hr : 1659 % 27 = 14) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1659 ∧ step^[p] (step^[t] 1659) = step^[t] 1659 :=
  absurd hr (by decide)
private theorem exists_1660 (hr : 1660 % 27 = 14) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1660 ∧ step^[p] (step^[t] 1660) = step^[t] 1660 :=
  absurd hr (by decide)
private theorem exists_1661 (hr : 1661 % 27 = 14) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1661 ∧ step^[p] (step^[t] 1661) = step^[t] 1661 :=
  mk_cycle (by omega) (by decide) (step_trans (step_trans (step_trans (by decide : step^[15] 1661 = 5662) (by decide : step^[15] 5662 = 3860)) (step_trans (by decide : step^[15] 3860 = 535) (by decide : step^[15] 535 = 76))) (step_trans (step_trans (by decide : step^[15] 76 = 1450) (by decide : step^[15] 1450 = 4949)) (step_trans (by decide : step^[15] 4949 = 16884) (by decide : step^[11] 16884 = 60)))) (by decide : step^[3] 60 = 60)
private theorem exists_1662 (hr : 1662 % 27 = 14) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1662 ∧ step^[p] (step^[t] 1662) = step^[t] 1662 :=
  absurd hr (by decide)
private theorem exists_1663 (hr : 1663 % 27 = 14) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1663 ∧ step^[p] (step^[t] 1663) = step^[t] 1663 :=
  absurd hr (by decide)
private theorem exists_1664 (hr : 1664 % 27 = 14) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1664 ∧ step^[p] (step^[t] 1664) = step^[t] 1664 :=
  absurd hr (by decide)
private theorem exists_1665 (hr : 1665 % 27 = 14) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1665 ∧ step^[p] (step^[t] 1665) = step^[t] 1665 :=
  absurd hr (by decide)
private theorem exists_1666 (hr : 1666 % 27 = 14) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1666 ∧ step^[p] (step^[t] 1666) = step^[t] 1666 :=
  absurd hr (by decide)
private theorem exists_1667 (hr : 1667 % 27 = 14) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1667 ∧ step^[p] (step^[t] 1667) = step^[t] 1667 :=
  absurd hr (by decide)
private theorem exists_1668 (hr : 1668 % 27 = 14) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1668 ∧ step^[p] (step^[t] 1668) = step^[t] 1668 :=
  absurd hr (by decide)
private theorem exists_1669 (hr : 1669 % 27 = 14) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1669 ∧ step^[p] (step^[t] 1669) = step^[t] 1669 :=
  absurd hr (by decide)
private theorem exists_1670 (hr : 1670 % 27 = 14) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1670 ∧ step^[p] (step^[t] 1670) = step^[t] 1670 :=
  absurd hr (by decide)
private theorem exists_1671 (hr : 1671 % 27 = 14) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1671 ∧ step^[p] (step^[t] 1671) = step^[t] 1671 :=
  absurd hr (by decide)
private theorem exists_1672 (hr : 1672 % 27 = 14) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1672 ∧ step^[p] (step^[t] 1672) = step^[t] 1672 :=
  absurd hr (by decide)
private theorem exists_1673 (hr : 1673 % 27 = 14) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1673 ∧ step^[p] (step^[t] 1673) = step^[t] 1673 :=
  absurd hr (by decide)
private theorem exists_1674 (hr : 1674 % 27 = 14) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1674 ∧ step^[p] (step^[t] 1674) = step^[t] 1674 :=
  absurd hr (by decide)
private theorem exists_1675 (hr : 1675 % 27 = 14) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1675 ∧ step^[p] (step^[t] 1675) = step^[t] 1675 :=
  absurd hr (by decide)
private theorem exists_1676 (hr : 1676 % 27 = 14) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1676 ∧ step^[p] (step^[t] 1676) = step^[t] 1676 :=
  absurd hr (by decide)
private theorem exists_1677 (hr : 1677 % 27 = 14) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1677 ∧ step^[p] (step^[t] 1677) = step^[t] 1677 :=
  absurd hr (by decide)
private theorem exists_1678 (hr : 1678 % 27 = 14) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1678 ∧ step^[p] (step^[t] 1678) = step^[t] 1678 :=
  absurd hr (by decide)
private theorem exists_1679 (hr : 1679 % 27 = 14) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1679 ∧ step^[p] (step^[t] 1679) = step^[t] 1679 :=
  absurd hr (by decide)
private theorem exists_1680 (hr : 1680 % 27 = 14) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1680 ∧ step^[p] (step^[t] 1680) = step^[t] 1680 :=
  absurd hr (by decide)
private theorem exists_1681 (hr : 1681 % 27 = 14) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1681 ∧ step^[p] (step^[t] 1681) = step^[t] 1681 :=
  absurd hr (by decide)
private theorem exists_1682 (hr : 1682 % 27 = 14) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1682 ∧ step^[p] (step^[t] 1682) = step^[t] 1682 :=
  absurd hr (by decide)
private theorem exists_1683 (hr : 1683 % 27 = 14) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1683 ∧ step^[p] (step^[t] 1683) = step^[t] 1683 :=
  absurd hr (by decide)
private theorem exists_1684 (hr : 1684 % 27 = 14) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1684 ∧ step^[p] (step^[t] 1684) = step^[t] 1684 :=
  absurd hr (by decide)
private theorem exists_1685 (hr : 1685 % 27 = 14) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1685 ∧ step^[p] (step^[t] 1685) = step^[t] 1685 :=
  absurd hr (by decide)
private theorem exists_1686 (hr : 1686 % 27 = 14) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1686 ∧ step^[p] (step^[t] 1686) = step^[t] 1686 :=
  absurd hr (by decide)
private theorem exists_1687 (hr : 1687 % 27 = 14) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1687 ∧ step^[p] (step^[t] 1687) = step^[t] 1687 :=
  absurd hr (by decide)
private theorem exists_1688 (hr : 1688 % 27 = 14) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1688 ∧ step^[p] (step^[t] 1688) = step^[t] 1688 :=
  mk_cycle (by omega) (by decide) (step_trans (step_trans (step_trans (by decide : step^[15] 1688 = 28798) (by decide : step^[15] 28798 = 490144)) (step_trans (by decide : step^[15] 490144 = 333624) (by decide : step^[15] 333624 = 227084))) (step_trans (step_trans (by decide : step^[15] 227084 = 30915) (by decide : step^[15] 30915 = 170)) (by decide : step^[9] 170 = 144))) (by decide : step^[6] 144 = 144)
private theorem exists_1689 (hr : 1689 % 27 = 14) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1689 ∧ step^[p] (step^[t] 1689) = step^[t] 1689 :=
  absurd hr (by decide)
private theorem exists_1690 (hr : 1690 % 27 = 14) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1690 ∧ step^[p] (step^[t] 1690) = step^[t] 1690 :=
  absurd hr (by decide)
private theorem exists_1691 (hr : 1691 % 27 = 14) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1691 ∧ step^[p] (step^[t] 1691) = step^[t] 1691 :=
  absurd hr (by decide)
private theorem exists_1692 (hr : 1692 % 27 = 14) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1692 ∧ step^[p] (step^[t] 1692) = step^[t] 1692 :=
  absurd hr (by decide)
private theorem exists_1693 (hr : 1693 % 27 = 14) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1693 ∧ step^[p] (step^[t] 1693) = step^[t] 1693 :=
  absurd hr (by decide)
private theorem exists_1694 (hr : 1694 % 27 = 14) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1694 ∧ step^[p] (step^[t] 1694) = step^[t] 1694 :=
  absurd hr (by decide)
private theorem exists_1695 (hr : 1695 % 27 = 14) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1695 ∧ step^[p] (step^[t] 1695) = step^[t] 1695 :=
  absurd hr (by decide)
private theorem exists_1696 (hr : 1696 % 27 = 14) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1696 ∧ step^[p] (step^[t] 1696) = step^[t] 1696 :=
  absurd hr (by decide)
private theorem exists_1697 (hr : 1697 % 27 = 14) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1697 ∧ step^[p] (step^[t] 1697) = step^[t] 1697 :=
  absurd hr (by decide)
private theorem exists_1698 (hr : 1698 % 27 = 14) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1698 ∧ step^[p] (step^[t] 1698) = step^[t] 1698 :=
  absurd hr (by decide)
private theorem exists_1699 (hr : 1699 % 27 = 14) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1699 ∧ step^[p] (step^[t] 1699) = step^[t] 1699 :=
  absurd hr (by decide)
private theorem exists_1700 (hr : 1700 % 27 = 14) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1700 ∧ step^[p] (step^[t] 1700) = step^[t] 1700 :=
  absurd hr (by decide)
private theorem exists_1701 (hr : 1701 % 27 = 14) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1701 ∧ step^[p] (step^[t] 1701) = step^[t] 1701 :=
  absurd hr (by decide)
private theorem exists_1702 (hr : 1702 % 27 = 14) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1702 ∧ step^[p] (step^[t] 1702) = step^[t] 1702 :=
  absurd hr (by decide)
private theorem exists_1703 (hr : 1703 % 27 = 14) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1703 ∧ step^[p] (step^[t] 1703) = step^[t] 1703 :=
  absurd hr (by decide)
private theorem exists_1704 (hr : 1704 % 27 = 14) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1704 ∧ step^[p] (step^[t] 1704) = step^[t] 1704 :=
  absurd hr (by decide)
private theorem exists_1705 (hr : 1705 % 27 = 14) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1705 ∧ step^[p] (step^[t] 1705) = step^[t] 1705 :=
  absurd hr (by decide)
private theorem exists_1706 (hr : 1706 % 27 = 14) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1706 ∧ step^[p] (step^[t] 1706) = step^[t] 1706 :=
  absurd hr (by decide)

private theorem block_1557_1581 (n : ℕ) (hlo : 1557 ≤ n) (hhi : n ≤ 1581) (h0 : n % 27 = 14) :
    ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] n ∧ step^[p] (step^[t] n) = step^[t] n := by
  interval_cases n
  · exact exists_1557 h0
  · exact exists_1558 h0
  · exact exists_1559 h0
  · exact exists_1560 h0
  · exact exists_1561 h0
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
private theorem block_1582_1606 (n : ℕ) (hlo : 1582 ≤ n) (hhi : n ≤ 1606) (h0 : n % 27 = 14) :
    ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] n ∧ step^[p] (step^[t] n) = step^[t] n := by
  interval_cases n
  · exact exists_1582 h0
  · exact exists_1583 h0
  · exact exists_1584 h0
  · exact exists_1585 h0
  · exact exists_1586 h0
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
private theorem block_1607_1631 (n : ℕ) (hlo : 1607 ≤ n) (hhi : n ≤ 1631) (h0 : n % 27 = 14) :
    ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] n ∧ step^[p] (step^[t] n) = step^[t] n := by
  interval_cases n
  · exact exists_1607 h0
  · exact exists_1608 h0
  · exact exists_1609 h0
  · exact exists_1610 h0
  · exact exists_1611 h0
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
private theorem block_1632_1656 (n : ℕ) (hlo : 1632 ≤ n) (hhi : n ≤ 1656) (h0 : n % 27 = 14) :
    ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] n ∧ step^[p] (step^[t] n) = step^[t] n := by
  interval_cases n
  · exact exists_1632 h0
  · exact exists_1633 h0
  · exact exists_1634 h0
  · exact exists_1635 h0
  · exact exists_1636 h0
  · exact exists_1637 h0
  · exact exists_1638 h0
  · exact exists_1639 h0
  · exact exists_1640 h0
  · exact exists_1641 h0
  · exact exists_1642 h0
  · exact exists_1643 h0
  · exact exists_1644 h0
  · exact exists_1645 h0
  · exact exists_1646 h0
  · exact exists_1647 h0
  · exact exists_1648 h0
  · exact exists_1649 h0
  · exact exists_1650 h0
  · exact exists_1651 h0
  · exact exists_1652 h0
  · exact exists_1653 h0
  · exact exists_1654 h0
  · exact exists_1655 h0
  · exact exists_1656 h0
private theorem block_1657_1681 (n : ℕ) (hlo : 1657 ≤ n) (hhi : n ≤ 1681) (h0 : n % 27 = 14) :
    ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] n ∧ step^[p] (step^[t] n) = step^[t] n := by
  interval_cases n
  · exact exists_1657 h0
  · exact exists_1658 h0
  · exact exists_1659 h0
  · exact exists_1660 h0
  · exact exists_1661 h0
  · exact exists_1662 h0
  · exact exists_1663 h0
  · exact exists_1664 h0
  · exact exists_1665 h0
  · exact exists_1666 h0
  · exact exists_1667 h0
  · exact exists_1668 h0
  · exact exists_1669 h0
  · exact exists_1670 h0
  · exact exists_1671 h0
  · exact exists_1672 h0
  · exact exists_1673 h0
  · exact exists_1674 h0
  · exact exists_1675 h0
  · exact exists_1676 h0
  · exact exists_1677 h0
  · exact exists_1678 h0
  · exact exists_1679 h0
  · exact exists_1680 h0
  · exact exists_1681 h0
private theorem block_1682_1706 (n : ℕ) (hlo : 1682 ≤ n) (hhi : n ≤ 1706) (h0 : n % 27 = 14) :
    ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] n ∧ step^[p] (step^[t] n) = step^[t] n := by
  interval_cases n
  · exact exists_1682 h0
  · exact exists_1683 h0
  · exact exists_1684 h0
  · exact exists_1685 h0
  · exact exists_1686 h0
  · exact exists_1687 h0
  · exact exists_1688 h0
  · exact exists_1689 h0
  · exact exists_1690 h0
  · exact exists_1691 h0
  · exact exists_1692 h0
  · exact exists_1693 h0
  · exact exists_1694 h0
  · exact exists_1695 h0
  · exact exists_1696 h0
  · exact exists_1697 h0
  · exact exists_1698 h0
  · exact exists_1699 h0
  · exact exists_1700 h0
  · exact exists_1701 h0
  · exact exists_1702 h0
  · exact exists_1703 h0
  · exact exists_1704 h0
  · exact exists_1705 h0
  · exact exists_1706 h0

private theorem of_range (n : ℕ) (hlo : 1557 ≤ n) (hN : n ≤ 1706) (h0 : n % 27 = 14) :
    ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] n ∧ step^[p] (step^[t] n) = step^[t] n := by
  rcases Nat.lt_or_ge n 1582 with h1582 | h1582
  · exact block_1557_1581 n hlo (Nat.lt_succ_iff.mp h1582) h0
  rcases Nat.lt_or_ge n 1607 with h1607 | h1607
  · exact block_1582_1606 n h1582 (Nat.lt_succ_iff.mp h1607) h0
  rcases Nat.lt_or_ge n 1632 with h1632 | h1632
  · exact block_1607_1631 n h1607 (Nat.lt_succ_iff.mp h1632) h0
  rcases Nat.lt_or_ge n 1657 with h1657 | h1657
  · exact block_1632_1656 n h1632 (Nat.lt_succ_iff.mp h1657) h0
  rcases Nat.lt_or_ge n 1682 with h1682 | h1682
  · exact block_1657_1681 n h1657 (Nat.lt_succ_iff.mp h1682) h0
  exact block_1682_1706 n h1682 hN h0

def H1 : Prop := ∀ n : ℕ, 1556 < n → n ≤ 1706 → n % 27 = 14 → ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] n ∧ step^[p] (step^[t] n) = step^[t] n

def H2 : Prop := ∀ n : ℕ, 1706 < n → n % 27 = 14 → ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] n ∧ step^[p] (step^[t] n) = step^[t] n

theorem H1_holds : H1 := by
  intro n hlo hhi h0
  have hl : 1557 ≤ n := by omega
  exact of_range n hl hhi h0

theorem main : H1 → H2 → OMA.R_oeis_a353313_R1_H3_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 n hlo a0
  by_cases hle : n ≤ 1706
  · exact h1 n hlo hle a0
  · exact h2 n (by omega) a0

end OMA.R_oeis_a353313_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1

import OMAReductions.R_oeis_a257230_R2_H1_R1_H2_R1_H2_R1_H2_R1
import Mathlib

/-! Threshold split for H2 of oeis-a257230.R2.H1.R1.H2.R1.H2.R1.H2.R1 at k = 1750 (cases in [1601, 1750]). -/

namespace OMA.R_oeis_a257230_R2_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1

private theorem exists_1601 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1601^2 ∧ 1601^2 < q ∧ q-p < 1601 :=
  ⟨2561627, 2563207, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1602 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1602^2 ∧ 1602^2 < q ∧ q-p < 1602 :=
  ⟨2564813, 2566411, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1603 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1603^2 ∧ 1603^2 < q ∧ q-p < 1603 :=
  ⟨2568061, 2569649, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1604 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1604^2 ∧ 1604^2 < q ∧ q-p < 1604 :=
  ⟨2571269, 2572859, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1605 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1605^2 ∧ 1605^2 < q ∧ q-p < 1605 :=
  ⟨2574433, 2576033, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1606 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1606^2 ∧ 1606^2 < q ∧ q-p < 1606 :=
  ⟨2577661, 2579249, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1607 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1607^2 ∧ 1607^2 < q ∧ q-p < 1607 :=
  ⟨2580887, 2582491, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1608 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1608^2 ∧ 1608^2 < q ∧ q-p < 1608 :=
  ⟨2584111, 2585707, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1609 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1609^2 ∧ 1609^2 < q ∧ q-p < 1609 :=
  ⟨2587289, 2588893, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1610 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1610^2 ∧ 1610^2 < q ∧ q-p < 1610 :=
  ⟨2590501, 2592103, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1611 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1611^2 ∧ 1611^2 < q ∧ q-p < 1611 :=
  ⟨2593729, 2595323, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1612 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1612^2 ∧ 1612^2 < q ∧ q-p < 1612 :=
  ⟨2596943, 2598553, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1613 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1613^2 ∧ 1613^2 < q ∧ q-p < 1613 :=
  ⟨2600161, 2601773, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1614 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1614^2 ∧ 1614^2 < q ∧ q-p < 1614 :=
  ⟨2603389, 2604997, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1615 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1615^2 ∧ 1615^2 < q ∧ q-p < 1615 :=
  ⟨2606633, 2608237, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1616 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1616^2 ∧ 1616^2 < q ∧ q-p < 1616 :=
  ⟨2609899, 2611457, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1617 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1617^2 ∧ 1617^2 < q ∧ q-p < 1617 :=
  ⟨2613077, 2614691, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1618 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1618^2 ∧ 1618^2 < q ∧ q-p < 1618 :=
  ⟨2616347, 2617957, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1619 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1619^2 ∧ 1619^2 < q ∧ q-p < 1619 :=
  ⟨2619557, 2621167, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1620 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1620^2 ∧ 1620^2 < q ∧ q-p < 1620 :=
  ⟨2622799, 2624411, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1621 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1621^2 ∧ 1621^2 < q ∧ q-p < 1621 :=
  ⟨2626049, 2627657, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1622 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1622^2 ∧ 1622^2 < q ∧ q-p < 1622 :=
  ⟨2629307, 2630891, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1623 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1623^2 ∧ 1623^2 < q ∧ q-p < 1623 :=
  ⟨2632523, 2634131, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1624 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1624^2 ∧ 1624^2 < q ∧ q-p < 1624 :=
  ⟨2635757, 2637379, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1625 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1625^2 ∧ 1625^2 < q ∧ q-p < 1625 :=
  ⟨2639041, 2640643, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1626 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1626^2 ∧ 1626^2 < q ∧ q-p < 1626 :=
  ⟨2642287, 2643889, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1627 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1627^2 ∧ 1627^2 < q ∧ q-p < 1627 :=
  ⟨2645507, 2647133, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1628 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1628^2 ∧ 1628^2 < q ∧ q-p < 1628 :=
  ⟨2648761, 2650387, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1629 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1629^2 ∧ 1629^2 < q ∧ q-p < 1629 :=
  ⟨2652101, 2653681, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1630 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1630^2 ∧ 1630^2 < q ∧ q-p < 1630 :=
  ⟨2655313, 2656909, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1631 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1631^2 ∧ 1631^2 < q ∧ q-p < 1631 :=
  ⟨2658553, 2660173, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1632 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1632^2 ∧ 1632^2 < q ∧ q-p < 1632 :=
  ⟨2661821, 2663429, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1633 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1633^2 ∧ 1633^2 < q ∧ q-p < 1633 :=
  ⟨2665063, 2666693, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1634 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1634^2 ∧ 1634^2 < q ∧ q-p < 1634 :=
  ⟨2668333, 2669959, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1635 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1635^2 ∧ 1635^2 < q ∧ q-p < 1635 :=
  ⟨2671597, 2673227, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1636 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1636^2 ∧ 1636^2 < q ∧ q-p < 1636 :=
  ⟨2674913, 2676523, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1637 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1637^2 ∧ 1637^2 < q ∧ q-p < 1637 :=
  ⟨2678141, 2679773, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1638 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1638^2 ∧ 1638^2 < q ∧ q-p < 1638 :=
  ⟨2681417, 2683049, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1639 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1639^2 ∧ 1639^2 < q ∧ q-p < 1639 :=
  ⟨2684701, 2686337, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1640 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1640^2 ∧ 1640^2 < q ∧ q-p < 1640 :=
  ⟨2687969, 2689601, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1641 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1641^2 ∧ 1641^2 < q ∧ q-p < 1641 :=
  ⟨2691251, 2692891, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1642 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1642^2 ∧ 1642^2 < q ∧ q-p < 1642 :=
  ⟨2694533, 2696167, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1643 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1643^2 ∧ 1643^2 < q ∧ q-p < 1643 :=
  ⟨2697823, 2699453, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1644 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1644^2 ∧ 1644^2 < q ∧ q-p < 1644 :=
  ⟨2701099, 2702737, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1645 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1645^2 ∧ 1645^2 < q ∧ q-p < 1645 :=
  ⟨2704391, 2706029, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1646 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1646^2 ∧ 1646^2 < q ∧ q-p < 1646 :=
  ⟨2707699, 2709319, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1647 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1647^2 ∧ 1647^2 < q ∧ q-p < 1647 :=
  ⟨2710969, 2712613, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1648 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1648^2 ∧ 1648^2 < q ∧ q-p < 1648 :=
  ⟨2714273, 2715913, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1649 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1649^2 ∧ 1649^2 < q ∧ q-p < 1649 :=
  ⟨2717563, 2719207, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1650 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1650^2 ∧ 1650^2 < q ∧ q-p < 1650 :=
  ⟨2720881, 2722507, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1651 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1651^2 ∧ 1651^2 < q ∧ q-p < 1651 :=
  ⟨2724181, 2725817, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1652 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1652^2 ∧ 1652^2 < q ∧ q-p < 1652 :=
  ⟨2727521, 2729107, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1653 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1653^2 ∧ 1653^2 < q ∧ q-p < 1653 :=
  ⟨2730797, 2732437, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1654 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1654^2 ∧ 1654^2 < q ∧ q-p < 1654 :=
  ⟨2734097, 2735717, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1655 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1655^2 ∧ 1655^2 < q ∧ q-p < 1655 :=
  ⟨2737409, 2739031, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1656 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1656^2 ∧ 1656^2 < q ∧ q-p < 1656 :=
  ⟨2740721, 2742343, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1657 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1657^2 ∧ 1657^2 < q ∧ q-p < 1657 :=
  ⟨2744017, 2745661, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1658 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1658^2 ∧ 1658^2 < q ∧ q-p < 1658 :=
  ⟨2747321, 2748971, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1659 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1659^2 ∧ 1659^2 < q ∧ q-p < 1659 :=
  ⟨2750653, 2752307, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1660 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1660^2 ∧ 1660^2 < q ∧ q-p < 1660 :=
  ⟨2753957, 2755601, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1661 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1661^2 ∧ 1661^2 < q ∧ q-p < 1661 :=
  ⟨2757311, 2758937, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1662 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1662^2 ∧ 1662^2 < q ∧ q-p < 1662 :=
  ⟨2760617, 2762251, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1663 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1663^2 ∧ 1663^2 < q ∧ q-p < 1663 :=
  ⟨2763931, 2765579, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1664 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1664^2 ∧ 1664^2 < q ∧ q-p < 1664 :=
  ⟨2767241, 2768897, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1665 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1665^2 ∧ 1665^2 < q ∧ q-p < 1665 :=
  ⟨2770571, 2772227, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1666 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1666^2 ∧ 1666^2 < q ∧ q-p < 1666 :=
  ⟨2773919, 2775559, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1667 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1667^2 ∧ 1667^2 < q ∧ q-p < 1667 :=
  ⟨2777251, 2778901, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1668 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1668^2 ∧ 1668^2 < q ∧ q-p < 1668 :=
  ⟨2780621, 2782279, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1669 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1669^2 ∧ 1669^2 < q ∧ q-p < 1669 :=
  ⟨2783909, 2785577, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1670 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1670^2 ∧ 1670^2 < q ∧ q-p < 1670 :=
  ⟨2787259, 2788927, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1671 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1671^2 ∧ 1671^2 < q ∧ q-p < 1671 :=
  ⟨2790629, 2792249, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1672 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1672^2 ∧ 1672^2 < q ∧ q-p < 1672 :=
  ⟨2793941, 2795593, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1673 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1673^2 ∧ 1673^2 < q ∧ q-p < 1673 :=
  ⟨2797273, 2798933, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1674 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1674^2 ∧ 1674^2 < q ∧ q-p < 1674 :=
  ⟨2800607, 2802277, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1675 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1675^2 ∧ 1675^2 < q ∧ q-p < 1675 :=
  ⟨2803967, 2805631, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1676 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1676^2 ∧ 1676^2 < q ∧ q-p < 1676 :=
  ⟨2807303, 2808977, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1677 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1677^2 ∧ 1677^2 < q ∧ q-p < 1677 :=
  ⟨2810657, 2812331, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1678 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1678^2 ∧ 1678^2 < q ∧ q-p < 1678 :=
  ⟨2814017, 2815691, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1679 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1679^2 ∧ 1679^2 < q ∧ q-p < 1679 :=
  ⟨2817383, 2819051, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1680 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1680^2 ∧ 1680^2 < q ∧ q-p < 1680 :=
  ⟨2820733, 2822411, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1681 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1681^2 ∧ 1681^2 < q ∧ q-p < 1681 :=
  ⟨2824097, 2825773, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1682 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1682^2 ∧ 1682^2 < q ∧ q-p < 1682 :=
  ⟨2827469, 2829133, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1683 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1683^2 ∧ 1683^2 < q ∧ q-p < 1683 :=
  ⟨2830813, 2832491, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1684 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1684^2 ∧ 1684^2 < q ∧ q-p < 1684 :=
  ⟨2834179, 2835857, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1685 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1685^2 ∧ 1685^2 < q ∧ q-p < 1685 :=
  ⟨2837599, 2839271, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1686 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1686^2 ∧ 1686^2 < q ∧ q-p < 1686 :=
  ⟨2840917, 2842597, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1687 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1687^2 ∧ 1687^2 < q ∧ q-p < 1687 :=
  ⟨2844311, 2845979, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1688 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1688^2 ∧ 1688^2 < q ∧ q-p < 1688 :=
  ⟨2847671, 2849351, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1689 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1689^2 ∧ 1689^2 < q ∧ q-p < 1689 :=
  ⟨2851061, 2852743, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1690 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1690^2 ∧ 1690^2 < q ∧ q-p < 1690 :=
  ⟨2854433, 2856107, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1691 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1691^2 ∧ 1691^2 < q ∧ q-p < 1691 :=
  ⟨2857801, 2859491, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1692 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1692^2 ∧ 1692^2 < q ∧ q-p < 1692 :=
  ⟨2861197, 2862883, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1693 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1693^2 ∧ 1693^2 < q ∧ q-p < 1693 :=
  ⟨2864569, 2866261, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1694 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1694^2 ∧ 1694^2 < q ∧ q-p < 1694 :=
  ⟨2867957, 2869649, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1695 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1695^2 ∧ 1695^2 < q ∧ q-p < 1695 :=
  ⟨2871347, 2873029, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1696 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1696^2 ∧ 1696^2 < q ∧ q-p < 1696 :=
  ⟨2874749, 2876443, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1697 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1697^2 ∧ 1697^2 < q ∧ q-p < 1697 :=
  ⟨2878123, 2879819, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1698 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1698^2 ∧ 1698^2 < q ∧ q-p < 1698 :=
  ⟨2881547, 2883229, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1699 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1699^2 ∧ 1699^2 < q ∧ q-p < 1699 :=
  ⟨2884919, 2886607, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1700 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1700^2 ∧ 1700^2 < q ∧ q-p < 1700 :=
  ⟨2888311, 2890001, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1701 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1701^2 ∧ 1701^2 < q ∧ q-p < 1701 :=
  ⟨2891729, 2893409, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1702 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1702^2 ∧ 1702^2 < q ∧ q-p < 1702 :=
  ⟨2895119, 2896813, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1703 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1703^2 ∧ 1703^2 < q ∧ q-p < 1703 :=
  ⟨2898541, 2900237, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1704 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1704^2 ∧ 1704^2 < q ∧ q-p < 1704 :=
  ⟨2901931, 2903623, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1705 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1705^2 ∧ 1705^2 < q ∧ q-p < 1705 :=
  ⟨2905339, 2907029, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1706 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1706^2 ∧ 1706^2 < q ∧ q-p < 1706 :=
  ⟨2908747, 2910449, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1707 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1707^2 ∧ 1707^2 < q ∧ q-p < 1707 :=
  ⟨2912197, 2913863, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1708 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1708^2 ∧ 1708^2 < q ∧ q-p < 1708 :=
  ⟨2915587, 2917289, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1709 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1709^2 ∧ 1709^2 < q ∧ q-p < 1709 :=
  ⟨2919011, 2920691, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1710 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1710^2 ∧ 1710^2 < q ∧ q-p < 1710 :=
  ⟨2922407, 2924111, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1711 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1711^2 ∧ 1711^2 < q ∧ q-p < 1711 :=
  ⟨2925821, 2927531, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1712 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1712^2 ∧ 1712^2 < q ∧ q-p < 1712 :=
  ⟨2929237, 2930947, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1713 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1713^2 ∧ 1713^2 < q ∧ q-p < 1713 :=
  ⟨2932691, 2934401, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1714 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1714^2 ∧ 1714^2 < q ∧ q-p < 1714 :=
  ⟨2936107, 2937817, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1715 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1715^2 ∧ 1715^2 < q ∧ q-p < 1715 :=
  ⟨2939533, 2941231, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1716 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1716^2 ∧ 1716^2 < q ∧ q-p < 1716 :=
  ⟨2942959, 2944657, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1717 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1717^2 ∧ 1717^2 < q ∧ q-p < 1717 :=
  ⟨2946407, 2948119, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1718 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1718^2 ∧ 1718^2 < q ∧ q-p < 1718 :=
  ⟨2949839, 2951537, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1719 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1719^2 ∧ 1719^2 < q ∧ q-p < 1719 :=
  ⟨2953261, 2954977, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1720 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1720^2 ∧ 1720^2 < q ∧ q-p < 1720 :=
  ⟨2956703, 2958413, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1721 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1721^2 ∧ 1721^2 < q ∧ q-p < 1721 :=
  ⟨2960137, 2961851, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1722 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1722^2 ∧ 1722^2 < q ∧ q-p < 1722 :=
  ⟨2963599, 2965289, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1723 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1723^2 ∧ 1723^2 < q ∧ q-p < 1723 :=
  ⟨2967011, 2968733, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1724 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1724^2 ∧ 1724^2 < q ∧ q-p < 1724 :=
  ⟨2970467, 2972183, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1725 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1725^2 ∧ 1725^2 < q ∧ q-p < 1725 :=
  ⟨2973917, 2975639, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1726 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1726^2 ∧ 1726^2 < q ∧ q-p < 1726 :=
  ⟨2977367, 2979091, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1727 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1727^2 ∧ 1727^2 < q ∧ q-p < 1727 :=
  ⟨2980843, 2982557, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1728 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1728^2 ∧ 1728^2 < q ∧ q-p < 1728 :=
  ⟨2984269, 2985991, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1729 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1729^2 ∧ 1729^2 < q ∧ q-p < 1729 :=
  ⟨2987729, 2989447, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1730 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1730^2 ∧ 1730^2 < q ∧ q-p < 1730 :=
  ⟨2991187, 2992903, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1731 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1731^2 ∧ 1731^2 < q ∧ q-p < 1731 :=
  ⟨2994661, 2996377, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1732 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1732^2 ∧ 1732^2 < q ∧ q-p < 1732 :=
  ⟨2998097, 2999827, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1733 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1733^2 ∧ 1733^2 < q ∧ q-p < 1733 :=
  ⟨3001577, 3003307, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1734 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1734^2 ∧ 1734^2 < q ∧ q-p < 1734 :=
  ⟨3005033, 3006761, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1735 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1735^2 ∧ 1735^2 < q ∧ q-p < 1735 :=
  ⟨3008563, 3010279, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1736 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1736^2 ∧ 1736^2 < q ∧ q-p < 1736 :=
  ⟨3011963, 3013697, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1737 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1737^2 ∧ 1737^2 < q ∧ q-p < 1737 :=
  ⟨3015437, 3017171, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1738 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1738^2 ∧ 1738^2 < q ∧ q-p < 1738 :=
  ⟨3018919, 3020651, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1739 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1739^2 ∧ 1739^2 < q ∧ q-p < 1739 :=
  ⟨3022403, 3024137, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1740 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1740^2 ∧ 1740^2 < q ∧ q-p < 1740 :=
  ⟨3025909, 3027617, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1741 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1741^2 ∧ 1741^2 < q ∧ q-p < 1741 :=
  ⟨3029381, 3031103, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1742 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1742^2 ∧ 1742^2 < q ∧ q-p < 1742 :=
  ⟨3032839, 3034573, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1743 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1743^2 ∧ 1743^2 < q ∧ q-p < 1743 :=
  ⟨3036343, 3038071, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1744 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1744^2 ∧ 1744^2 < q ∧ q-p < 1744 :=
  ⟨3039811, 3041551, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1745 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1745^2 ∧ 1745^2 < q ∧ q-p < 1745 :=
  ⟨3043303, 3045041, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1746 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1746^2 ∧ 1746^2 < q ∧ q-p < 1746 :=
  ⟨3046789, 3048523, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1747 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1747^2 ∧ 1747^2 < q ∧ q-p < 1747 :=
  ⟨3050303, 3052033, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1748 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1748^2 ∧ 1748^2 < q ∧ q-p < 1748 :=
  ⟨3053767, 3055513, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1749 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1749^2 ∧ 1749^2 < q ∧ q-p < 1749 :=
  ⟨3057281, 3059003, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1750 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1750^2 ∧ 1750^2 < q ∧ q-p < 1750 :=
  ⟨3060763, 3062509, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private theorem block_1601_1625 (k : ℕ) (hlo : 1601 ≤ k) (hhi : k ≤ 1625) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < k^2 ∧ k^2 < q ∧ q-p < k := by
  interval_cases k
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
private theorem block_1626_1650 (k : ℕ) (hlo : 1626 ≤ k) (hhi : k ≤ 1650) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < k^2 ∧ k^2 < q ∧ q-p < k := by
  interval_cases k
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
private theorem block_1651_1675 (k : ℕ) (hlo : 1651 ≤ k) (hhi : k ≤ 1675) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < k^2 ∧ k^2 < q ∧ q-p < k := by
  interval_cases k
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
private theorem block_1676_1700 (k : ℕ) (hlo : 1676 ≤ k) (hhi : k ≤ 1700) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < k^2 ∧ k^2 < q ∧ q-p < k := by
  interval_cases k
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
private theorem block_1701_1725 (k : ℕ) (hlo : 1701 ≤ k) (hhi : k ≤ 1725) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < k^2 ∧ k^2 < q ∧ q-p < k := by
  interval_cases k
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
private theorem block_1726_1750 (k : ℕ) (hlo : 1726 ≤ k) (hhi : k ≤ 1750) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < k^2 ∧ k^2 < q ∧ q-p < k := by
  interval_cases k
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

private theorem of_range (k : ℕ) (hlo : 1601 ≤ k) (hN : k ≤ 1750) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < k^2 ∧ k^2 < q ∧ q-p < k := by
  rcases Nat.lt_or_ge k 1626 with h1626 | h1626
  · exact block_1601_1625 k hlo (Nat.lt_succ_iff.mp h1626)
  rcases Nat.lt_or_ge k 1651 with h1651 | h1651
  · exact block_1626_1650 k h1626 (Nat.lt_succ_iff.mp h1651)
  rcases Nat.lt_or_ge k 1676 with h1676 | h1676
  · exact block_1651_1675 k h1651 (Nat.lt_succ_iff.mp h1676)
  rcases Nat.lt_or_ge k 1701 with h1701 | h1701
  · exact block_1676_1700 k h1676 (Nat.lt_succ_iff.mp h1701)
  rcases Nat.lt_or_ge k 1726 with h1726 | h1726
  · exact block_1701_1725 k h1701 (Nat.lt_succ_iff.mp h1726)
  exact block_1726_1750 k h1726 hN

def H1 : Prop := ∀ k : ℕ, 1600 < k → k ≤ 1750 → ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < k^2 ∧ k^2 < q ∧ q-p < k

def H2 : Prop := ∀ k : ℕ, 1750 < k → ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < k^2 ∧ k^2 < q ∧ q-p < k

theorem H1_holds : H1 := by
  intro k hlo hhi
  have hl : 1601 ≤ k := by omega
  exact of_range k hl hhi

theorem main : H1 → H2 → OMA.R_oeis_a257230_R2_H1_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 k hlo
  by_cases hle : k ≤ 1750
  · exact h1 k hlo hle
  · exact h2 k (by omega)

end OMA.R_oeis_a257230_R2_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1

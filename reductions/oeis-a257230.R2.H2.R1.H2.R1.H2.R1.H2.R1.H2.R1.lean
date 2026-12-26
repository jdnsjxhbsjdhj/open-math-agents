import OMAReductions.R_oeis_a257230_R2_H2_R1_H2_R1_H2_R1_H2_R1
import Mathlib

/-! Threshold split for H2 of oeis-a257230.R2.H2.R1.H2.R1.H2.R1.H2.R1 at k = 1750 (cases in [1601, 1750]). -/

namespace OMA.R_oeis_a257230_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

private theorem exists_1601 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1601*(1601+1) ∧ 1601*(1601+1) < q ∧ q-p < 1601 :=
  ⟨2563217, 2564813, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1602 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1602*(1602+1) ∧ 1602*(1602+1) < q ∧ q-p < 1602 :=
  ⟨2566411, 2568011, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1603 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1603*(1603+1) ∧ 1603*(1603+1) < q ∧ q-p < 1603 :=
  ⟨2569667, 2571269, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1604 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1604*(1604+1) ∧ 1604*(1604+1) < q ∧ q-p < 1604 :=
  ⟨2572859, 2574433, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1605 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1605*(1605+1) ∧ 1605*(1605+1) < q ∧ q-p < 1605 :=
  ⟨2576033, 2577637, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1606 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1606*(1606+1) ∧ 1606*(1606+1) < q ∧ q-p < 1606 :=
  ⟨2579249, 2580847, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1607 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1607*(1607+1) ∧ 1607*(1607+1) < q ∧ q-p < 1607 :=
  ⟨2582491, 2584061, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1608 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1608*(1608+1) ∧ 1608*(1608+1) < q ∧ q-p < 1608 :=
  ⟨2585707, 2587279, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1609 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1609*(1609+1) ∧ 1609*(1609+1) < q ∧ q-p < 1609 :=
  ⟨2588893, 2590493, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1610 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1610*(1610+1) ∧ 1610*(1610+1) < q ∧ q-p < 1610 :=
  ⟨2592133, 2593729, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1611 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1611*(1611+1) ∧ 1611*(1611+1) < q ∧ q-p < 1611 :=
  ⟨2595323, 2596933, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1612 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1612*(1612+1) ∧ 1612*(1612+1) < q ∧ q-p < 1612 :=
  ⟨2598553, 2600161, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1613 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1613*(1613+1) ∧ 1613*(1613+1) < q ∧ q-p < 1613 :=
  ⟨2601787, 2603389, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1614 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1614*(1614+1) ∧ 1614*(1614+1) < q ∧ q-p < 1614 :=
  ⟨2605021, 2606633, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1615 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1615*(1615+1) ∧ 1615*(1615+1) < q ∧ q-p < 1615 :=
  ⟨2608303, 2609899, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1616 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1616*(1616+1) ∧ 1616*(1616+1) < q ∧ q-p < 1616 :=
  ⟨2611481, 2613073, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1617 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1617*(1617+1) ∧ 1617*(1617+1) < q ∧ q-p < 1617 :=
  ⟨2614739, 2616331, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1618 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1618*(1618+1) ∧ 1618*(1618+1) < q ∧ q-p < 1618 :=
  ⟨2617957, 2619557, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1619 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1619*(1619+1) ∧ 1619*(1619+1) < q ∧ q-p < 1619 :=
  ⟨2621197, 2622799, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1620 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1620*(1620+1) ∧ 1620*(1620+1) < q ∧ q-p < 1620 :=
  ⟨2624411, 2626021, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1621 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1621*(1621+1) ∧ 1621*(1621+1) < q ∧ q-p < 1621 :=
  ⟨2627657, 2629267, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1622 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1622*(1622+1) ∧ 1622*(1622+1) < q ∧ q-p < 1622 :=
  ⟨2630917, 2632523, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1623 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1623*(1623+1) ∧ 1623*(1623+1) < q ∧ q-p < 1623 :=
  ⟨2634139, 2635757, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1624 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1624*(1624+1) ∧ 1624*(1624+1) < q ∧ q-p < 1624 :=
  ⟨2637419, 2639041, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1625 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1625*(1625+1) ∧ 1625*(1625+1) < q ∧ q-p < 1625 :=
  ⟨2640643, 2642257, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1626 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1626*(1626+1) ∧ 1626*(1626+1) < q ∧ q-p < 1626 :=
  ⟨2643889, 2645507, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1627 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1627*(1627+1) ∧ 1627*(1627+1) < q ∧ q-p < 1627 :=
  ⟨2647157, 2648761, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1628 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1628*(1628+1) ∧ 1628*(1628+1) < q ∧ q-p < 1628 :=
  ⟨2650409, 2652029, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1629 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1629*(1629+1) ∧ 1629*(1629+1) < q ∧ q-p < 1629 :=
  ⟨2653687, 2655313, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1630 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1630*(1630+1) ∧ 1630*(1630+1) < q ∧ q-p < 1630 :=
  ⟨2656949, 2658553, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1631 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1631*(1631+1) ∧ 1631*(1631+1) < q ∧ q-p < 1631 :=
  ⟨2660173, 2661797, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1632 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1632*(1632+1) ∧ 1632*(1632+1) < q ∧ q-p < 1632 :=
  ⟨2663429, 2665057, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1633 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1633*(1633+1) ∧ 1633*(1633+1) < q ∧ q-p < 1633 :=
  ⟨2666717, 2668333, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1634 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1634*(1634+1) ∧ 1634*(1634+1) < q ∧ q-p < 1634 :=
  ⟨2669977, 2671597, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1635 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1635*(1635+1) ∧ 1635*(1635+1) < q ∧ q-p < 1635 :=
  ⟨2673257, 2674871, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1636 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1636*(1636+1) ∧ 1636*(1636+1) < q ∧ q-p < 1636 :=
  ⟨2676523, 2678141, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1637 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1637*(1637+1) ∧ 1637*(1637+1) < q ∧ q-p < 1637 :=
  ⟨2679811, 2681417, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1638 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1638*(1638+1) ∧ 1638*(1638+1) < q ∧ q-p < 1638 :=
  ⟨2683073, 2684701, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1639 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1639*(1639+1) ∧ 1639*(1639+1) < q ∧ q-p < 1639 :=
  ⟨2686337, 2687969, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1640 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1640*(1640+1) ∧ 1640*(1640+1) < q ∧ q-p < 1640 :=
  ⟨2689613, 2691251, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1641 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1641*(1641+1) ∧ 1641*(1641+1) < q ∧ q-p < 1641 :=
  ⟨2692933, 2694533, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1642 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1642*(1642+1) ∧ 1642*(1642+1) < q ∧ q-p < 1642 :=
  ⟨2696171, 2697809, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1643 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1643*(1643+1) ∧ 1643*(1643+1) < q ∧ q-p < 1643 :=
  ⟨2699461, 2701099, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1644 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1644*(1644+1) ∧ 1644*(1644+1) < q ∧ q-p < 1644 :=
  ⟨2702741, 2704381, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1645 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1645*(1645+1) ∧ 1645*(1645+1) < q ∧ q-p < 1645 :=
  ⟨2706059, 2707699, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1646 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1646*(1646+1) ∧ 1646*(1646+1) < q ∧ q-p < 1646 :=
  ⟨2709319, 2710963, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1647 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1647*(1647+1) ∧ 1647*(1647+1) < q ∧ q-p < 1647 :=
  ⟨2712637, 2714263, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1648 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1648*(1648+1) ∧ 1648*(1648+1) < q ∧ q-p < 1648 :=
  ⟨2715929, 2717563, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1649 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1649*(1649+1) ∧ 1649*(1649+1) < q ∧ q-p < 1649 :=
  ⟨2719273, 2720881, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1650 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1650*(1650+1) ∧ 1650*(1650+1) < q ∧ q-p < 1650 :=
  ⟨2722507, 2724151, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1651 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1651*(1651+1) ∧ 1651*(1651+1) < q ∧ q-p < 1651 :=
  ⟨2725871, 2727521, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1652 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1652*(1652+1) ∧ 1652*(1652+1) < q ∧ q-p < 1652 :=
  ⟨2729119, 2730769, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1653 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1653*(1653+1) ∧ 1653*(1653+1) < q ∧ q-p < 1653 :=
  ⟨2732449, 2734097, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1654 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1654*(1654+1) ∧ 1654*(1654+1) < q ∧ q-p < 1654 :=
  ⟨2735767, 2737409, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1655 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1655*(1655+1) ∧ 1655*(1655+1) < q ∧ q-p < 1655 :=
  ⟨2739071, 2740721, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1656 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1656*(1656+1) ∧ 1656*(1656+1) < q ∧ q-p < 1656 :=
  ⟨2742361, 2744003, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1657 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1657*(1657+1) ∧ 1657*(1657+1) < q ∧ q-p < 1657 :=
  ⟨2745661, 2747309, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1658 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1658*(1658+1) ∧ 1658*(1658+1) < q ∧ q-p < 1658 :=
  ⟨2748971, 2750623, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1659 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1659*(1659+1) ∧ 1659*(1659+1) < q ∧ q-p < 1659 :=
  ⟨2752307, 2753941, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1660 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1660*(1660+1) ∧ 1660*(1660+1) < q ∧ q-p < 1660 :=
  ⟨2755661, 2757311, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1661 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1661*(1661+1) ∧ 1661*(1661+1) < q ∧ q-p < 1661 :=
  ⟨2758937, 2760587, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1662 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1662*(1662+1) ∧ 1662*(1662+1) < q ∧ q-p < 1662 :=
  ⟨2762273, 2763931, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1663 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1663*(1663+1) ∧ 1663*(1663+1) < q ∧ q-p < 1663 :=
  ⟨2765579, 2767241, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1664 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1664*(1664+1) ∧ 1664*(1664+1) < q ∧ q-p < 1664 :=
  ⟨2768923, 2770571, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1665 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1665*(1665+1) ∧ 1665*(1665+1) < q ∧ q-p < 1665 :=
  ⟨2772227, 2773891, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1666 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1666*(1666+1) ∧ 1666*(1666+1) < q ∧ q-p < 1666 :=
  ⟨2775569, 2777231, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1667 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1667*(1667+1) ∧ 1667*(1667+1) < q ∧ q-p < 1667 :=
  ⟨2778967, 2780597, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1668 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1668*(1668+1) ∧ 1668*(1668+1) < q ∧ q-p < 1668 :=
  ⟨2782279, 2783909, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1669 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1669*(1669+1) ∧ 1669*(1669+1) < q ∧ q-p < 1669 :=
  ⟨2785577, 2787233, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1670 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1670*(1670+1) ∧ 1670*(1670+1) < q ∧ q-p < 1670 :=
  ⟨2788979, 2790629, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1671 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1671*(1671+1) ∧ 1671*(1671+1) < q ∧ q-p < 1671 :=
  ⟨2792281, 2793941, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1672 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1672*(1672+1) ∧ 1672*(1672+1) < q ∧ q-p < 1672 :=
  ⟨2795593, 2797259, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1673 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1673*(1673+1) ∧ 1673*(1673+1) < q ∧ q-p < 1673 :=
  ⟨2798941, 2800607, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1674 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1674*(1674+1) ∧ 1674*(1674+1) < q ∧ q-p < 1674 :=
  ⟨2802301, 2803967, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1675 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1675*(1675+1) ∧ 1675*(1675+1) < q ∧ q-p < 1675 :=
  ⟨2805631, 2807303, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1676 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1676*(1676+1) ∧ 1676*(1676+1) < q ∧ q-p < 1676 :=
  ⟨2808983, 2810653, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1677 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1677*(1677+1) ∧ 1677*(1677+1) < q ∧ q-p < 1677 :=
  ⟨2812343, 2814013, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1678 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1678*(1678+1) ∧ 1678*(1678+1) < q ∧ q-p < 1678 :=
  ⟨2815733, 2817371, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1679 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1679*(1679+1) ∧ 1679*(1679+1) < q ∧ q-p < 1679 :=
  ⟨2819099, 2820733, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1680 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1680*(1680+1) ∧ 1680*(1680+1) < q ∧ q-p < 1680 :=
  ⟨2822423, 2824097, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1681 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1681*(1681+1) ∧ 1681*(1681+1) < q ∧ q-p < 1681 :=
  ⟨2825819, 2827469, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1682 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1682*(1682+1) ∧ 1682*(1682+1) < q ∧ q-p < 1682 :=
  ⟨2829133, 2830813, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1683 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1683*(1683+1) ∧ 1683*(1683+1) < q ∧ q-p < 1683 :=
  ⟨2832503, 2834179, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1684 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1684*(1684+1) ∧ 1684*(1684+1) < q ∧ q-p < 1684 :=
  ⟨2835869, 2837551, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1685 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1685*(1685+1) ∧ 1685*(1685+1) < q ∧ q-p < 1685 :=
  ⟨2839271, 2840911, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1686 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1686*(1686+1) ∧ 1686*(1686+1) < q ∧ q-p < 1686 :=
  ⟨2842643, 2844311, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1687 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1687*(1687+1) ∧ 1687*(1687+1) < q ∧ q-p < 1687 :=
  ⟨2845979, 2847661, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1688 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1688*(1688+1) ∧ 1688*(1688+1) < q ∧ q-p < 1688 :=
  ⟨2849389, 2851049, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1689 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1689*(1689+1) ∧ 1689*(1689+1) < q ∧ q-p < 1689 :=
  ⟨2852747, 2854433, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1690 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1690*(1690+1) ∧ 1690*(1690+1) < q ∧ q-p < 1690 :=
  ⟨2856121, 2857801, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1691 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1691*(1691+1) ∧ 1691*(1691+1) < q ∧ q-p < 1691 :=
  ⟨2859499, 2861189, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1692 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1692*(1692+1) ∧ 1692*(1692+1) < q ∧ q-p < 1692 :=
  ⟨2862883, 2864557, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1693 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1693*(1693+1) ∧ 1693*(1693+1) < q ∧ q-p < 1693 :=
  ⟨2866261, 2867947, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1694 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1694*(1694+1) ∧ 1694*(1694+1) < q ∧ q-p < 1694 :=
  ⟨2869663, 2871347, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1695 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1695*(1695+1) ∧ 1695*(1695+1) < q ∧ q-p < 1695 :=
  ⟨2873029, 2874721, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1696 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1696*(1696+1) ∧ 1696*(1696+1) < q ∧ q-p < 1696 :=
  ⟨2876443, 2878123, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1697 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1697*(1697+1) ∧ 1697*(1697+1) < q ∧ q-p < 1697 :=
  ⟨2879819, 2881513, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1698 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1698*(1698+1) ∧ 1698*(1698+1) < q ∧ q-p < 1698 :=
  ⟨2883229, 2884919, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1699 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1699*(1699+1) ∧ 1699*(1699+1) < q ∧ q-p < 1699 :=
  ⟨2886619, 2888311, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1700 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1700*(1700+1) ∧ 1700*(1700+1) < q ∧ q-p < 1700 :=
  ⟨2890003, 2891701, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1701 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1701*(1701+1) ∧ 1701*(1701+1) < q ∧ q-p < 1701 :=
  ⟨2893409, 2895103, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1702 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1702*(1702+1) ∧ 1702*(1702+1) < q ∧ q-p < 1702 :=
  ⟨2896837, 2898527, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1703 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1703*(1703+1) ∧ 1703*(1703+1) < q ∧ q-p < 1703 :=
  ⟨2900237, 2901919, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1704 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1704*(1704+1) ∧ 1704*(1704+1) < q ∧ q-p < 1704 :=
  ⟨2903639, 2905339, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1705 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1705*(1705+1) ∧ 1705*(1705+1) < q ∧ q-p < 1705 :=
  ⟨2907043, 2908747, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1706 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1706*(1706+1) ∧ 1706*(1706+1) < q ∧ q-p < 1706 :=
  ⟨2910499, 2912197, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1707 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1707*(1707+1) ∧ 1707*(1707+1) < q ∧ q-p < 1707 :=
  ⟨2913863, 2915557, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1708 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1708*(1708+1) ∧ 1708*(1708+1) < q ∧ q-p < 1708 :=
  ⟨2917289, 2918977, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1709 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1709*(1709+1) ∧ 1709*(1709+1) < q ∧ q-p < 1709 :=
  ⟨2920691, 2922391, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1710 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1710*(1710+1) ∧ 1710*(1710+1) < q ∧ q-p < 1710 :=
  ⟨2924111, 2925817, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1711 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1711*(1711+1) ∧ 1711*(1711+1) < q ∧ q-p < 1711 :=
  ⟨2927531, 2929237, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1712 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1712*(1712+1) ∧ 1712*(1712+1) < q ∧ q-p < 1712 :=
  ⟨2930969, 2932679, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1713 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1713*(1713+1) ∧ 1713*(1713+1) < q ∧ q-p < 1713 :=
  ⟨2934401, 2936099, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1714 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1714*(1714+1) ∧ 1714*(1714+1) < q ∧ q-p < 1714 :=
  ⟨2937827, 2939533, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1715 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1715*(1715+1) ∧ 1715*(1715+1) < q ∧ q-p < 1715 :=
  ⟨2941247, 2942959, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1716 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1716*(1716+1) ∧ 1716*(1716+1) < q ∧ q-p < 1716 :=
  ⟨2944673, 2946373, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1717 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1717*(1717+1) ∧ 1717*(1717+1) < q ∧ q-p < 1717 :=
  ⟨2948159, 2949839, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1718 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1718*(1718+1) ∧ 1718*(1718+1) < q ∧ q-p < 1718 :=
  ⟨2951537, 2953243, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1719 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1719*(1719+1) ∧ 1719*(1719+1) < q ∧ q-p < 1719 :=
  ⟨2954977, 2956693, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1720 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1720*(1720+1) ∧ 1720*(1720+1) < q ∧ q-p < 1720 :=
  ⟨2958413, 2960129, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1721 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1721*(1721+1) ∧ 1721*(1721+1) < q ∧ q-p < 1721 :=
  ⟨2961851, 2963567, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1722 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1722*(1722+1) ∧ 1722*(1722+1) < q ∧ q-p < 1722 :=
  ⟨2965307, 2967011, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1723 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1723*(1723+1) ∧ 1723*(1723+1) < q ∧ q-p < 1723 :=
  ⟨2968747, 2970467, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1724 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1724*(1724+1) ∧ 1724*(1724+1) < q ∧ q-p < 1724 :=
  ⟨2972197, 2973913, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1725 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1725*(1725+1) ∧ 1725*(1725+1) < q ∧ q-p < 1725 :=
  ⟨2975639, 2977361, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1726 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1726*(1726+1) ∧ 1726*(1726+1) < q ∧ q-p < 1726 :=
  ⟨2979091, 2980811, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1727 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1727*(1727+1) ∧ 1727*(1727+1) < q ∧ q-p < 1727 :=
  ⟨2982557, 2984263, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1728 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1728*(1728+1) ∧ 1728*(1728+1) < q ∧ q-p < 1728 :=
  ⟨2986003, 2987729, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1729 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1729*(1729+1) ∧ 1729*(1729+1) < q ∧ q-p < 1729 :=
  ⟨2989487, 2991187, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1730 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1730*(1730+1) ∧ 1730*(1730+1) < q ∧ q-p < 1730 :=
  ⟨2992909, 2994637, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1731 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1731*(1731+1) ∧ 1731*(1731+1) < q ∧ q-p < 1731 :=
  ⟨2996377, 2998097, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1732 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1732*(1732+1) ∧ 1732*(1732+1) < q ∧ q-p < 1732 :=
  ⟨2999851, 3001577, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1733 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1733*(1733+1) ∧ 1733*(1733+1) < q ∧ q-p < 1733 :=
  ⟨3003307, 3005027, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1734 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1734*(1734+1) ∧ 1734*(1734+1) < q ∧ q-p < 1734 :=
  ⟨3006781, 3008513, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1735 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1735*(1735+1) ∧ 1735*(1735+1) < q ∧ q-p < 1735 :=
  ⟨3010279, 3011963, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1736 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1736*(1736+1) ∧ 1736*(1736+1) < q ∧ q-p < 1736 :=
  ⟨3013721, 3015437, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1737 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1737*(1737+1) ∧ 1737*(1737+1) < q ∧ q-p < 1737 :=
  ⟨3017191, 3018919, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1738 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1738*(1738+1) ∧ 1738*(1738+1) < q ∧ q-p < 1738 :=
  ⟨3020657, 3022391, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1739 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1739*(1739+1) ∧ 1739*(1739+1) < q ∧ q-p < 1739 :=
  ⟨3024137, 3025871, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1740 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1740*(1740+1) ∧ 1740*(1740+1) < q ∧ q-p < 1740 :=
  ⟨3027623, 3029359, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1741 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1741*(1741+1) ∧ 1741*(1741+1) < q ∧ q-p < 1741 :=
  ⟨3031103, 3032831, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1742 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1742*(1742+1) ∧ 1742*(1742+1) < q ∧ q-p < 1742 :=
  ⟨3034607, 3036343, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1743 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1743*(1743+1) ∧ 1743*(1743+1) < q ∧ q-p < 1743 :=
  ⟨3038071, 3039811, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1744 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1744*(1744+1) ∧ 1744*(1744+1) < q ∧ q-p < 1744 :=
  ⟨3041551, 3043283, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1745 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1745*(1745+1) ∧ 1745*(1745+1) < q ∧ q-p < 1745 :=
  ⟨3045047, 3046789, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1746 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1746*(1746+1) ∧ 1746*(1746+1) < q ∧ q-p < 1746 :=
  ⟨3048523, 3050263, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1747 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1747*(1747+1) ∧ 1747*(1747+1) < q ∧ q-p < 1747 :=
  ⟨3052033, 3053759, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1748 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1748*(1748+1) ∧ 1748*(1748+1) < q ∧ q-p < 1748 :=
  ⟨3055513, 3057253, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1749 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1749*(1749+1) ∧ 1749*(1749+1) < q ∧ q-p < 1749 :=
  ⟨3059029, 3060763, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1750 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1750*(1750+1) ∧ 1750*(1750+1) < q ∧ q-p < 1750 :=
  ⟨3062551, 3064291, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private theorem block_1601_1625 (k : ℕ) (hlo : 1601 ≤ k) (hhi : k ≤ 1625) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < k*(k+1) ∧ k*(k+1) < q ∧ q-p < k := by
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
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < k*(k+1) ∧ k*(k+1) < q ∧ q-p < k := by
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
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < k*(k+1) ∧ k*(k+1) < q ∧ q-p < k := by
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
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < k*(k+1) ∧ k*(k+1) < q ∧ q-p < k := by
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
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < k*(k+1) ∧ k*(k+1) < q ∧ q-p < k := by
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
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < k*(k+1) ∧ k*(k+1) < q ∧ q-p < k := by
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
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < k*(k+1) ∧ k*(k+1) < q ∧ q-p < k := by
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

def H1 : Prop := ∀ k : ℕ, 1600 < k → k ≤ 1750 → ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < k*(k+1) ∧ k*(k+1) < q ∧ q-p < k

def H2 : Prop := ∀ k : ℕ, 1750 < k → ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < k*(k+1) ∧ k*(k+1) < q ∧ q-p < k

theorem H1_holds : H1 := by
  intro k hlo hhi
  have hl : 1601 ≤ k := by omega
  exact of_range k hl hhi

theorem main : H1 → H2 → OMA.R_oeis_a257230_R2_H2_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 k hlo
  by_cases hle : k ≤ 1750
  · exact h1 k hlo hle
  · exact h2 k (by omega)

end OMA.R_oeis_a257230_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

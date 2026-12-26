import OMAReductions.R_oeis_a185091_R1_H2_R1_H2_R1
import Mathlib

/-! Threshold split for H2 of oeis-a185091.R1.H2.R1.H2.R1 at n = 900 (cases in [751, 900]). -/

namespace OMA.R_oeis_a185091_R1_H2_R1_H2_R1_H2_R1

open OMA.S_oeis_a185091

private theorem exists_751 : ∃ p q : ℕ, noncomposite p ∧ noncomposite q ∧ 2 * 751 - 1 = 2 * p + q :=
  ⟨1, 1499, Or.inl rfl, Or.inr (by norm_num), by norm_num⟩
private theorem exists_752 : ∃ p q : ℕ, noncomposite p ∧ noncomposite q ∧ 2 * 752 - 1 = 2 * p + q :=
  ⟨2, 1499, Or.inr (by norm_num), Or.inr (by norm_num), by norm_num⟩
private theorem exists_753 : ∃ p q : ℕ, noncomposite p ∧ noncomposite q ∧ 2 * 753 - 1 = 2 * p + q :=
  ⟨3, 1499, Or.inr (by norm_num), Or.inr (by norm_num), by norm_num⟩
private theorem exists_754 : ∃ p q : ℕ, noncomposite p ∧ noncomposite q ∧ 2 * 754 - 1 = 2 * p + q :=
  ⟨7, 1493, Or.inr (by norm_num), Or.inr (by norm_num), by norm_num⟩
private theorem exists_755 : ∃ p q : ℕ, noncomposite p ∧ noncomposite q ∧ 2 * 755 - 1 = 2 * p + q :=
  ⟨5, 1499, Or.inr (by norm_num), Or.inr (by norm_num), by norm_num⟩
private theorem exists_756 : ∃ p q : ℕ, noncomposite p ∧ noncomposite q ∧ 2 * 756 - 1 = 2 * p + q :=
  ⟨11, 1489, Or.inr (by norm_num), Or.inr (by norm_num), by norm_num⟩
private theorem exists_757 : ∃ p q : ℕ, noncomposite p ∧ noncomposite q ∧ 2 * 757 - 1 = 2 * p + q :=
  ⟨1, 1511, Or.inl rfl, Or.inr (by norm_num), by norm_num⟩
private theorem exists_758 : ∃ p q : ℕ, noncomposite p ∧ noncomposite q ∧ 2 * 758 - 1 = 2 * p + q :=
  ⟨2, 1511, Or.inr (by norm_num), Or.inr (by norm_num), by norm_num⟩
private theorem exists_759 : ∃ p q : ℕ, noncomposite p ∧ noncomposite q ∧ 2 * 759 - 1 = 2 * p + q :=
  ⟨3, 1511, Or.inr (by norm_num), Or.inr (by norm_num), by norm_num⟩
private theorem exists_760 : ∃ p q : ℕ, noncomposite p ∧ noncomposite q ∧ 2 * 760 - 1 = 2 * p + q :=
  ⟨13, 1493, Or.inr (by norm_num), Or.inr (by norm_num), by norm_num⟩
private theorem exists_761 : ∃ p q : ℕ, noncomposite p ∧ noncomposite q ∧ 2 * 761 - 1 = 2 * p + q :=
  ⟨5, 1511, Or.inr (by norm_num), Or.inr (by norm_num), by norm_num⟩
private theorem exists_762 : ∃ p q : ℕ, noncomposite p ∧ noncomposite q ∧ 2 * 762 - 1 = 2 * p + q :=
  ⟨17, 1489, Or.inr (by norm_num), Or.inr (by norm_num), by norm_num⟩
private theorem exists_763 : ∃ p q : ℕ, noncomposite p ∧ noncomposite q ∧ 2 * 763 - 1 = 2 * p + q :=
  ⟨1, 1523, Or.inl rfl, Or.inr (by norm_num), by norm_num⟩
private theorem exists_764 : ∃ p q : ℕ, noncomposite p ∧ noncomposite q ∧ 2 * 764 - 1 = 2 * p + q :=
  ⟨2, 1523, Or.inr (by norm_num), Or.inr (by norm_num), by norm_num⟩
private theorem exists_765 : ∃ p q : ℕ, noncomposite p ∧ noncomposite q ∧ 2 * 765 - 1 = 2 * p + q :=
  ⟨3, 1523, Or.inr (by norm_num), Or.inr (by norm_num), by norm_num⟩
private theorem exists_766 : ∃ p q : ℕ, noncomposite p ∧ noncomposite q ∧ 2 * 766 - 1 = 2 * p + q :=
  ⟨19, 1493, Or.inr (by norm_num), Or.inr (by norm_num), by norm_num⟩
private theorem exists_767 : ∃ p q : ℕ, noncomposite p ∧ noncomposite q ∧ 2 * 767 - 1 = 2 * p + q :=
  ⟨1, 1531, Or.inl rfl, Or.inr (by norm_num), by norm_num⟩
private theorem exists_768 : ∃ p q : ℕ, noncomposite p ∧ noncomposite q ∧ 2 * 768 - 1 = 2 * p + q :=
  ⟨2, 1531, Or.inr (by norm_num), Or.inr (by norm_num), by norm_num⟩
private theorem exists_769 : ∃ p q : ℕ, noncomposite p ∧ noncomposite q ∧ 2 * 769 - 1 = 2 * p + q :=
  ⟨3, 1531, Or.inr (by norm_num), Or.inr (by norm_num), by norm_num⟩
private theorem exists_770 : ∃ p q : ℕ, noncomposite p ∧ noncomposite q ∧ 2 * 770 - 1 = 2 * p + q :=
  ⟨23, 1493, Or.inr (by norm_num), Or.inr (by norm_num), by norm_num⟩
private theorem exists_771 : ∃ p q : ℕ, noncomposite p ∧ noncomposite q ∧ 2 * 771 - 1 = 2 * p + q :=
  ⟨5, 1531, Or.inr (by norm_num), Or.inr (by norm_num), by norm_num⟩
private theorem exists_772 : ∃ p q : ℕ, noncomposite p ∧ noncomposite q ∧ 2 * 772 - 1 = 2 * p + q :=
  ⟨31, 1481, Or.inr (by norm_num), Or.inr (by norm_num), by norm_num⟩
private theorem exists_773 : ∃ p q : ℕ, noncomposite p ∧ noncomposite q ∧ 2 * 773 - 1 = 2 * p + q :=
  ⟨1, 1543, Or.inl rfl, Or.inr (by norm_num), by norm_num⟩
private theorem exists_774 : ∃ p q : ℕ, noncomposite p ∧ noncomposite q ∧ 2 * 774 - 1 = 2 * p + q :=
  ⟨2, 1543, Or.inr (by norm_num), Or.inr (by norm_num), by norm_num⟩
private theorem exists_775 : ∃ p q : ℕ, noncomposite p ∧ noncomposite q ∧ 2 * 775 - 1 = 2 * p + q :=
  ⟨3, 1543, Or.inr (by norm_num), Or.inr (by norm_num), by norm_num⟩
private theorem exists_776 : ∃ p q : ℕ, noncomposite p ∧ noncomposite q ∧ 2 * 776 - 1 = 2 * p + q :=
  ⟨1, 1549, Or.inl rfl, Or.inr (by norm_num), by norm_num⟩
private theorem exists_777 : ∃ p q : ℕ, noncomposite p ∧ noncomposite q ∧ 2 * 777 - 1 = 2 * p + q :=
  ⟨2, 1549, Or.inr (by norm_num), Or.inr (by norm_num), by norm_num⟩
private theorem exists_778 : ∃ p q : ℕ, noncomposite p ∧ noncomposite q ∧ 2 * 778 - 1 = 2 * p + q :=
  ⟨1, 1553, Or.inl rfl, Or.inr (by norm_num), by norm_num⟩
private theorem exists_779 : ∃ p q : ℕ, noncomposite p ∧ noncomposite q ∧ 2 * 779 - 1 = 2 * p + q :=
  ⟨2, 1553, Or.inr (by norm_num), Or.inr (by norm_num), by norm_num⟩
private theorem exists_780 : ∃ p q : ℕ, noncomposite p ∧ noncomposite q ∧ 2 * 780 - 1 = 2 * p + q :=
  ⟨3, 1553, Or.inr (by norm_num), Or.inr (by norm_num), by norm_num⟩
private theorem exists_781 : ∃ p q : ℕ, noncomposite p ∧ noncomposite q ∧ 2 * 781 - 1 = 2 * p + q :=
  ⟨1, 1559, Or.inl rfl, Or.inr (by norm_num), by norm_num⟩
private theorem exists_782 : ∃ p q : ℕ, noncomposite p ∧ noncomposite q ∧ 2 * 782 - 1 = 2 * p + q :=
  ⟨2, 1559, Or.inr (by norm_num), Or.inr (by norm_num), by norm_num⟩
private theorem exists_783 : ∃ p q : ℕ, noncomposite p ∧ noncomposite q ∧ 2 * 783 - 1 = 2 * p + q :=
  ⟨3, 1559, Or.inr (by norm_num), Or.inr (by norm_num), by norm_num⟩
private theorem exists_784 : ∃ p q : ℕ, noncomposite p ∧ noncomposite q ∧ 2 * 784 - 1 = 2 * p + q :=
  ⟨7, 1553, Or.inr (by norm_num), Or.inr (by norm_num), by norm_num⟩
private theorem exists_785 : ∃ p q : ℕ, noncomposite p ∧ noncomposite q ∧ 2 * 785 - 1 = 2 * p + q :=
  ⟨1, 1567, Or.inl rfl, Or.inr (by norm_num), by norm_num⟩
private theorem exists_786 : ∃ p q : ℕ, noncomposite p ∧ noncomposite q ∧ 2 * 786 - 1 = 2 * p + q :=
  ⟨2, 1567, Or.inr (by norm_num), Or.inr (by norm_num), by norm_num⟩
private theorem exists_787 : ∃ p q : ℕ, noncomposite p ∧ noncomposite q ∧ 2 * 787 - 1 = 2 * p + q :=
  ⟨1, 1571, Or.inl rfl, Or.inr (by norm_num), by norm_num⟩
private theorem exists_788 : ∃ p q : ℕ, noncomposite p ∧ noncomposite q ∧ 2 * 788 - 1 = 2 * p + q :=
  ⟨2, 1571, Or.inr (by norm_num), Or.inr (by norm_num), by norm_num⟩
private theorem exists_789 : ∃ p q : ℕ, noncomposite p ∧ noncomposite q ∧ 2 * 789 - 1 = 2 * p + q :=
  ⟨3, 1571, Or.inr (by norm_num), Or.inr (by norm_num), by norm_num⟩
private theorem exists_790 : ∃ p q : ℕ, noncomposite p ∧ noncomposite q ∧ 2 * 790 - 1 = 2 * p + q :=
  ⟨13, 1553, Or.inr (by norm_num), Or.inr (by norm_num), by norm_num⟩
private theorem exists_791 : ∃ p q : ℕ, noncomposite p ∧ noncomposite q ∧ 2 * 791 - 1 = 2 * p + q :=
  ⟨1, 1579, Or.inl rfl, Or.inr (by norm_num), by norm_num⟩
private theorem exists_792 : ∃ p q : ℕ, noncomposite p ∧ noncomposite q ∧ 2 * 792 - 1 = 2 * p + q :=
  ⟨2, 1579, Or.inr (by norm_num), Or.inr (by norm_num), by norm_num⟩
private theorem exists_793 : ∃ p q : ℕ, noncomposite p ∧ noncomposite q ∧ 2 * 793 - 1 = 2 * p + q :=
  ⟨1, 1583, Or.inl rfl, Or.inr (by norm_num), by norm_num⟩
private theorem exists_794 : ∃ p q : ℕ, noncomposite p ∧ noncomposite q ∧ 2 * 794 - 1 = 2 * p + q :=
  ⟨2, 1583, Or.inr (by norm_num), Or.inr (by norm_num), by norm_num⟩
private theorem exists_795 : ∃ p q : ℕ, noncomposite p ∧ noncomposite q ∧ 2 * 795 - 1 = 2 * p + q :=
  ⟨3, 1583, Or.inr (by norm_num), Or.inr (by norm_num), by norm_num⟩
private theorem exists_796 : ∃ p q : ℕ, noncomposite p ∧ noncomposite q ∧ 2 * 796 - 1 = 2 * p + q :=
  ⟨19, 1553, Or.inr (by norm_num), Or.inr (by norm_num), by norm_num⟩
private theorem exists_797 : ∃ p q : ℕ, noncomposite p ∧ noncomposite q ∧ 2 * 797 - 1 = 2 * p + q :=
  ⟨5, 1583, Or.inr (by norm_num), Or.inr (by norm_num), by norm_num⟩
private theorem exists_798 : ∃ p q : ℕ, noncomposite p ∧ noncomposite q ∧ 2 * 798 - 1 = 2 * p + q :=
  ⟨23, 1549, Or.inr (by norm_num), Or.inr (by norm_num), by norm_num⟩
private theorem exists_799 : ∃ p q : ℕ, noncomposite p ∧ noncomposite q ∧ 2 * 799 - 1 = 2 * p + q :=
  ⟨7, 1583, Or.inr (by norm_num), Or.inr (by norm_num), by norm_num⟩
private theorem exists_800 : ∃ p q : ℕ, noncomposite p ∧ noncomposite q ∧ 2 * 800 - 1 = 2 * p + q :=
  ⟨1, 1597, Or.inl rfl, Or.inr (by norm_num), by norm_num⟩
private theorem exists_801 : ∃ p q : ℕ, noncomposite p ∧ noncomposite q ∧ 2 * 801 - 1 = 2 * p + q :=
  ⟨2, 1597, Or.inr (by norm_num), Or.inr (by norm_num), by norm_num⟩
private theorem exists_802 : ∃ p q : ℕ, noncomposite p ∧ noncomposite q ∧ 2 * 802 - 1 = 2 * p + q :=
  ⟨1, 1601, Or.inl rfl, Or.inr (by norm_num), by norm_num⟩
private theorem exists_803 : ∃ p q : ℕ, noncomposite p ∧ noncomposite q ∧ 2 * 803 - 1 = 2 * p + q :=
  ⟨2, 1601, Or.inr (by norm_num), Or.inr (by norm_num), by norm_num⟩
private theorem exists_804 : ∃ p q : ℕ, noncomposite p ∧ noncomposite q ∧ 2 * 804 - 1 = 2 * p + q :=
  ⟨3, 1601, Or.inr (by norm_num), Or.inr (by norm_num), by norm_num⟩
private theorem exists_805 : ∃ p q : ℕ, noncomposite p ∧ noncomposite q ∧ 2 * 805 - 1 = 2 * p + q :=
  ⟨1, 1607, Or.inl rfl, Or.inr (by norm_num), by norm_num⟩
private theorem exists_806 : ∃ p q : ℕ, noncomposite p ∧ noncomposite q ∧ 2 * 806 - 1 = 2 * p + q :=
  ⟨1, 1609, Or.inl rfl, Or.inr (by norm_num), by norm_num⟩
private theorem exists_807 : ∃ p q : ℕ, noncomposite p ∧ noncomposite q ∧ 2 * 807 - 1 = 2 * p + q :=
  ⟨2, 1609, Or.inr (by norm_num), Or.inr (by norm_num), by norm_num⟩
private theorem exists_808 : ∃ p q : ℕ, noncomposite p ∧ noncomposite q ∧ 2 * 808 - 1 = 2 * p + q :=
  ⟨1, 1613, Or.inl rfl, Or.inr (by norm_num), by norm_num⟩
private theorem exists_809 : ∃ p q : ℕ, noncomposite p ∧ noncomposite q ∧ 2 * 809 - 1 = 2 * p + q :=
  ⟨2, 1613, Or.inr (by norm_num), Or.inr (by norm_num), by norm_num⟩
private theorem exists_810 : ∃ p q : ℕ, noncomposite p ∧ noncomposite q ∧ 2 * 810 - 1 = 2 * p + q :=
  ⟨3, 1613, Or.inr (by norm_num), Or.inr (by norm_num), by norm_num⟩
private theorem exists_811 : ∃ p q : ℕ, noncomposite p ∧ noncomposite q ∧ 2 * 811 - 1 = 2 * p + q :=
  ⟨1, 1619, Or.inl rfl, Or.inr (by norm_num), by norm_num⟩
private theorem exists_812 : ∃ p q : ℕ, noncomposite p ∧ noncomposite q ∧ 2 * 812 - 1 = 2 * p + q :=
  ⟨1, 1621, Or.inl rfl, Or.inr (by norm_num), by norm_num⟩
private theorem exists_813 : ∃ p q : ℕ, noncomposite p ∧ noncomposite q ∧ 2 * 813 - 1 = 2 * p + q :=
  ⟨2, 1621, Or.inr (by norm_num), Or.inr (by norm_num), by norm_num⟩
private theorem exists_814 : ∃ p q : ℕ, noncomposite p ∧ noncomposite q ∧ 2 * 814 - 1 = 2 * p + q :=
  ⟨3, 1621, Or.inr (by norm_num), Or.inr (by norm_num), by norm_num⟩
private theorem exists_815 : ∃ p q : ℕ, noncomposite p ∧ noncomposite q ∧ 2 * 815 - 1 = 2 * p + q :=
  ⟨1, 1627, Or.inl rfl, Or.inr (by norm_num), by norm_num⟩
private theorem exists_816 : ∃ p q : ℕ, noncomposite p ∧ noncomposite q ∧ 2 * 816 - 1 = 2 * p + q :=
  ⟨2, 1627, Or.inr (by norm_num), Or.inr (by norm_num), by norm_num⟩
private theorem exists_817 : ∃ p q : ℕ, noncomposite p ∧ noncomposite q ∧ 2 * 817 - 1 = 2 * p + q :=
  ⟨3, 1627, Or.inr (by norm_num), Or.inr (by norm_num), by norm_num⟩
private theorem exists_818 : ∃ p q : ℕ, noncomposite p ∧ noncomposite q ∧ 2 * 818 - 1 = 2 * p + q :=
  ⟨7, 1621, Or.inr (by norm_num), Or.inr (by norm_num), by norm_num⟩
private theorem exists_819 : ∃ p q : ℕ, noncomposite p ∧ noncomposite q ∧ 2 * 819 - 1 = 2 * p + q :=
  ⟨5, 1627, Or.inr (by norm_num), Or.inr (by norm_num), by norm_num⟩
private theorem exists_820 : ∃ p q : ℕ, noncomposite p ∧ noncomposite q ∧ 2 * 820 - 1 = 2 * p + q :=
  ⟨1, 1637, Or.inl rfl, Or.inr (by norm_num), by norm_num⟩
private theorem exists_821 : ∃ p q : ℕ, noncomposite p ∧ noncomposite q ∧ 2 * 821 - 1 = 2 * p + q :=
  ⟨2, 1637, Or.inr (by norm_num), Or.inr (by norm_num), by norm_num⟩
private theorem exists_822 : ∃ p q : ℕ, noncomposite p ∧ noncomposite q ∧ 2 * 822 - 1 = 2 * p + q :=
  ⟨3, 1637, Or.inr (by norm_num), Or.inr (by norm_num), by norm_num⟩
private theorem exists_823 : ∃ p q : ℕ, noncomposite p ∧ noncomposite q ∧ 2 * 823 - 1 = 2 * p + q :=
  ⟨13, 1619, Or.inr (by norm_num), Or.inr (by norm_num), by norm_num⟩
private theorem exists_824 : ∃ p q : ℕ, noncomposite p ∧ noncomposite q ∧ 2 * 824 - 1 = 2 * p + q :=
  ⟨5, 1637, Or.inr (by norm_num), Or.inr (by norm_num), by norm_num⟩
private theorem exists_825 : ∃ p q : ℕ, noncomposite p ∧ noncomposite q ∧ 2 * 825 - 1 = 2 * p + q :=
  ⟨11, 1627, Or.inr (by norm_num), Or.inr (by norm_num), by norm_num⟩
private theorem exists_826 : ∃ p q : ℕ, noncomposite p ∧ noncomposite q ∧ 2 * 826 - 1 = 2 * p + q :=
  ⟨7, 1637, Or.inr (by norm_num), Or.inr (by norm_num), by norm_num⟩
private theorem exists_827 : ∃ p q : ℕ, noncomposite p ∧ noncomposite q ∧ 2 * 827 - 1 = 2 * p + q :=
  ⟨13, 1627, Or.inr (by norm_num), Or.inr (by norm_num), by norm_num⟩
private theorem exists_828 : ∃ p q : ℕ, noncomposite p ∧ noncomposite q ∧ 2 * 828 - 1 = 2 * p + q :=
  ⟨17, 1621, Or.inr (by norm_num), Or.inr (by norm_num), by norm_num⟩
private theorem exists_829 : ∃ p q : ℕ, noncomposite p ∧ noncomposite q ∧ 2 * 829 - 1 = 2 * p + q :=
  ⟨19, 1619, Or.inr (by norm_num), Or.inr (by norm_num), by norm_num⟩
private theorem exists_830 : ∃ p q : ℕ, noncomposite p ∧ noncomposite q ∧ 2 * 830 - 1 = 2 * p + q :=
  ⟨1, 1657, Or.inl rfl, Or.inr (by norm_num), by norm_num⟩
private theorem exists_831 : ∃ p q : ℕ, noncomposite p ∧ noncomposite q ∧ 2 * 831 - 1 = 2 * p + q :=
  ⟨2, 1657, Or.inr (by norm_num), Or.inr (by norm_num), by norm_num⟩
private theorem exists_832 : ∃ p q : ℕ, noncomposite p ∧ noncomposite q ∧ 2 * 832 - 1 = 2 * p + q :=
  ⟨3, 1657, Or.inr (by norm_num), Or.inr (by norm_num), by norm_num⟩
private theorem exists_833 : ∃ p q : ℕ, noncomposite p ∧ noncomposite q ∧ 2 * 833 - 1 = 2 * p + q :=
  ⟨1, 1663, Or.inl rfl, Or.inr (by norm_num), by norm_num⟩
private theorem exists_834 : ∃ p q : ℕ, noncomposite p ∧ noncomposite q ∧ 2 * 834 - 1 = 2 * p + q :=
  ⟨2, 1663, Or.inr (by norm_num), Or.inr (by norm_num), by norm_num⟩
private theorem exists_835 : ∃ p q : ℕ, noncomposite p ∧ noncomposite q ∧ 2 * 835 - 1 = 2 * p + q :=
  ⟨1, 1667, Or.inl rfl, Or.inr (by norm_num), by norm_num⟩
private theorem exists_836 : ∃ p q : ℕ, noncomposite p ∧ noncomposite q ∧ 2 * 836 - 1 = 2 * p + q :=
  ⟨1, 1669, Or.inl rfl, Or.inr (by norm_num), by norm_num⟩
private theorem exists_837 : ∃ p q : ℕ, noncomposite p ∧ noncomposite q ∧ 2 * 837 - 1 = 2 * p + q :=
  ⟨2, 1669, Or.inr (by norm_num), Or.inr (by norm_num), by norm_num⟩
private theorem exists_838 : ∃ p q : ℕ, noncomposite p ∧ noncomposite q ∧ 2 * 838 - 1 = 2 * p + q :=
  ⟨3, 1669, Or.inr (by norm_num), Or.inr (by norm_num), by norm_num⟩
private theorem exists_839 : ∃ p q : ℕ, noncomposite p ∧ noncomposite q ∧ 2 * 839 - 1 = 2 * p + q :=
  ⟨5, 1667, Or.inr (by norm_num), Or.inr (by norm_num), by norm_num⟩
private theorem exists_840 : ∃ p q : ℕ, noncomposite p ∧ noncomposite q ∧ 2 * 840 - 1 = 2 * p + q :=
  ⟨5, 1669, Or.inr (by norm_num), Or.inr (by norm_num), by norm_num⟩
private theorem exists_841 : ∃ p q : ℕ, noncomposite p ∧ noncomposite q ∧ 2 * 841 - 1 = 2 * p + q :=
  ⟨7, 1667, Or.inr (by norm_num), Or.inr (by norm_num), by norm_num⟩
private theorem exists_842 : ∃ p q : ℕ, noncomposite p ∧ noncomposite q ∧ 2 * 842 - 1 = 2 * p + q :=
  ⟨7, 1669, Or.inr (by norm_num), Or.inr (by norm_num), by norm_num⟩
private theorem exists_843 : ∃ p q : ℕ, noncomposite p ∧ noncomposite q ∧ 2 * 843 - 1 = 2 * p + q :=
  ⟨11, 1663, Or.inr (by norm_num), Or.inr (by norm_num), by norm_num⟩
private theorem exists_844 : ∃ p q : ℕ, noncomposite p ∧ noncomposite q ∧ 2 * 844 - 1 = 2 * p + q :=
  ⟨37, 1613, Or.inr (by norm_num), Or.inr (by norm_num), by norm_num⟩
private theorem exists_845 : ∃ p q : ℕ, noncomposite p ∧ noncomposite q ∧ 2 * 845 - 1 = 2 * p + q :=
  ⟨11, 1667, Or.inr (by norm_num), Or.inr (by norm_num), by norm_num⟩
private theorem exists_846 : ∃ p q : ℕ, noncomposite p ∧ noncomposite q ∧ 2 * 846 - 1 = 2 * p + q :=
  ⟨11, 1669, Or.inr (by norm_num), Or.inr (by norm_num), by norm_num⟩
private theorem exists_847 : ∃ p q : ℕ, noncomposite p ∧ noncomposite q ∧ 2 * 847 - 1 = 2 * p + q :=
  ⟨13, 1667, Or.inr (by norm_num), Or.inr (by norm_num), by norm_num⟩
private theorem exists_848 : ∃ p q : ℕ, noncomposite p ∧ noncomposite q ∧ 2 * 848 - 1 = 2 * p + q :=
  ⟨1, 1693, Or.inl rfl, Or.inr (by norm_num), by norm_num⟩
private theorem exists_849 : ∃ p q : ℕ, noncomposite p ∧ noncomposite q ∧ 2 * 849 - 1 = 2 * p + q :=
  ⟨2, 1693, Or.inr (by norm_num), Or.inr (by norm_num), by norm_num⟩
private theorem exists_850 : ∃ p q : ℕ, noncomposite p ∧ noncomposite q ∧ 2 * 850 - 1 = 2 * p + q :=
  ⟨1, 1697, Or.inl rfl, Or.inr (by norm_num), by norm_num⟩
private theorem exists_851 : ∃ p q : ℕ, noncomposite p ∧ noncomposite q ∧ 2 * 851 - 1 = 2 * p + q :=
  ⟨1, 1699, Or.inl rfl, Or.inr (by norm_num), by norm_num⟩
private theorem exists_852 : ∃ p q : ℕ, noncomposite p ∧ noncomposite q ∧ 2 * 852 - 1 = 2 * p + q :=
  ⟨2, 1699, Or.inr (by norm_num), Or.inr (by norm_num), by norm_num⟩
private theorem exists_853 : ∃ p q : ℕ, noncomposite p ∧ noncomposite q ∧ 2 * 853 - 1 = 2 * p + q :=
  ⟨3, 1699, Or.inr (by norm_num), Or.inr (by norm_num), by norm_num⟩
private theorem exists_854 : ∃ p q : ℕ, noncomposite p ∧ noncomposite q ∧ 2 * 854 - 1 = 2 * p + q :=
  ⟨5, 1697, Or.inr (by norm_num), Or.inr (by norm_num), by norm_num⟩
private theorem exists_855 : ∃ p q : ℕ, noncomposite p ∧ noncomposite q ∧ 2 * 855 - 1 = 2 * p + q :=
  ⟨5, 1699, Or.inr (by norm_num), Or.inr (by norm_num), by norm_num⟩
private theorem exists_856 : ∃ p q : ℕ, noncomposite p ∧ noncomposite q ∧ 2 * 856 - 1 = 2 * p + q :=
  ⟨1, 1709, Or.inl rfl, Or.inr (by norm_num), by norm_num⟩
private theorem exists_857 : ∃ p q : ℕ, noncomposite p ∧ noncomposite q ∧ 2 * 857 - 1 = 2 * p + q :=
  ⟨2, 1709, Or.inr (by norm_num), Or.inr (by norm_num), by norm_num⟩
private theorem exists_858 : ∃ p q : ℕ, noncomposite p ∧ noncomposite q ∧ 2 * 858 - 1 = 2 * p + q :=
  ⟨3, 1709, Or.inr (by norm_num), Or.inr (by norm_num), by norm_num⟩
private theorem exists_859 : ∃ p q : ℕ, noncomposite p ∧ noncomposite q ∧ 2 * 859 - 1 = 2 * p + q :=
  ⟨67, 1583, Or.inr (by norm_num), Or.inr (by norm_num), by norm_num⟩
private theorem exists_860 : ∃ p q : ℕ, noncomposite p ∧ noncomposite q ∧ 2 * 860 - 1 = 2 * p + q :=
  ⟨5, 1709, Or.inr (by norm_num), Or.inr (by norm_num), by norm_num⟩
private theorem exists_861 : ∃ p q : ℕ, noncomposite p ∧ noncomposite q ∧ 2 * 861 - 1 = 2 * p + q :=
  ⟨11, 1699, Or.inr (by norm_num), Or.inr (by norm_num), by norm_num⟩
private theorem exists_862 : ∃ p q : ℕ, noncomposite p ∧ noncomposite q ∧ 2 * 862 - 1 = 2 * p + q :=
  ⟨1, 1721, Or.inl rfl, Or.inr (by norm_num), by norm_num⟩
private theorem exists_863 : ∃ p q : ℕ, noncomposite p ∧ noncomposite q ∧ 2 * 863 - 1 = 2 * p + q :=
  ⟨1, 1723, Or.inl rfl, Or.inr (by norm_num), by norm_num⟩
private theorem exists_864 : ∃ p q : ℕ, noncomposite p ∧ noncomposite q ∧ 2 * 864 - 1 = 2 * p + q :=
  ⟨2, 1723, Or.inr (by norm_num), Or.inr (by norm_num), by norm_num⟩
private theorem exists_865 : ∃ p q : ℕ, noncomposite p ∧ noncomposite q ∧ 2 * 865 - 1 = 2 * p + q :=
  ⟨3, 1723, Or.inr (by norm_num), Or.inr (by norm_num), by norm_num⟩
private theorem exists_866 : ∃ p q : ℕ, noncomposite p ∧ noncomposite q ∧ 2 * 866 - 1 = 2 * p + q :=
  ⟨5, 1721, Or.inr (by norm_num), Or.inr (by norm_num), by norm_num⟩
private theorem exists_867 : ∃ p q : ℕ, noncomposite p ∧ noncomposite q ∧ 2 * 867 - 1 = 2 * p + q :=
  ⟨5, 1723, Or.inr (by norm_num), Or.inr (by norm_num), by norm_num⟩
private theorem exists_868 : ∃ p q : ℕ, noncomposite p ∧ noncomposite q ∧ 2 * 868 - 1 = 2 * p + q :=
  ⟨1, 1733, Or.inl rfl, Or.inr (by norm_num), by norm_num⟩
private theorem exists_869 : ∃ p q : ℕ, noncomposite p ∧ noncomposite q ∧ 2 * 869 - 1 = 2 * p + q :=
  ⟨2, 1733, Or.inr (by norm_num), Or.inr (by norm_num), by norm_num⟩
private theorem exists_870 : ∃ p q : ℕ, noncomposite p ∧ noncomposite q ∧ 2 * 870 - 1 = 2 * p + q :=
  ⟨3, 1733, Or.inr (by norm_num), Or.inr (by norm_num), by norm_num⟩
private theorem exists_871 : ∃ p q : ℕ, noncomposite p ∧ noncomposite q ∧ 2 * 871 - 1 = 2 * p + q :=
  ⟨37, 1667, Or.inr (by norm_num), Or.inr (by norm_num), by norm_num⟩
private theorem exists_872 : ∃ p q : ℕ, noncomposite p ∧ noncomposite q ∧ 2 * 872 - 1 = 2 * p + q :=
  ⟨1, 1741, Or.inl rfl, Or.inr (by norm_num), by norm_num⟩
private theorem exists_873 : ∃ p q : ℕ, noncomposite p ∧ noncomposite q ∧ 2 * 873 - 1 = 2 * p + q :=
  ⟨2, 1741, Or.inr (by norm_num), Or.inr (by norm_num), by norm_num⟩
private theorem exists_874 : ∃ p q : ℕ, noncomposite p ∧ noncomposite q ∧ 2 * 874 - 1 = 2 * p + q :=
  ⟨3, 1741, Or.inr (by norm_num), Or.inr (by norm_num), by norm_num⟩
private theorem exists_875 : ∃ p q : ℕ, noncomposite p ∧ noncomposite q ∧ 2 * 875 - 1 = 2 * p + q :=
  ⟨1, 1747, Or.inl rfl, Or.inr (by norm_num), by norm_num⟩
private theorem exists_876 : ∃ p q : ℕ, noncomposite p ∧ noncomposite q ∧ 2 * 876 - 1 = 2 * p + q :=
  ⟨2, 1747, Or.inr (by norm_num), Or.inr (by norm_num), by norm_num⟩
private theorem exists_877 : ∃ p q : ℕ, noncomposite p ∧ noncomposite q ∧ 2 * 877 - 1 = 2 * p + q :=
  ⟨3, 1747, Or.inr (by norm_num), Or.inr (by norm_num), by norm_num⟩
private theorem exists_878 : ∃ p q : ℕ, noncomposite p ∧ noncomposite q ∧ 2 * 878 - 1 = 2 * p + q :=
  ⟨1, 1753, Or.inl rfl, Or.inr (by norm_num), by norm_num⟩
private theorem exists_879 : ∃ p q : ℕ, noncomposite p ∧ noncomposite q ∧ 2 * 879 - 1 = 2 * p + q :=
  ⟨2, 1753, Or.inr (by norm_num), Or.inr (by norm_num), by norm_num⟩
private theorem exists_880 : ∃ p q : ℕ, noncomposite p ∧ noncomposite q ∧ 2 * 880 - 1 = 2 * p + q :=
  ⟨3, 1753, Or.inr (by norm_num), Or.inr (by norm_num), by norm_num⟩
private theorem exists_881 : ∃ p q : ℕ, noncomposite p ∧ noncomposite q ∧ 2 * 881 - 1 = 2 * p + q :=
  ⟨1, 1759, Or.inl rfl, Or.inr (by norm_num), by norm_num⟩
private theorem exists_882 : ∃ p q : ℕ, noncomposite p ∧ noncomposite q ∧ 2 * 882 - 1 = 2 * p + q :=
  ⟨2, 1759, Or.inr (by norm_num), Or.inr (by norm_num), by norm_num⟩
private theorem exists_883 : ∃ p q : ℕ, noncomposite p ∧ noncomposite q ∧ 2 * 883 - 1 = 2 * p + q :=
  ⟨3, 1759, Or.inr (by norm_num), Or.inr (by norm_num), by norm_num⟩
private theorem exists_884 : ∃ p q : ℕ, noncomposite p ∧ noncomposite q ∧ 2 * 884 - 1 = 2 * p + q :=
  ⟨7, 1753, Or.inr (by norm_num), Or.inr (by norm_num), by norm_num⟩
private theorem exists_885 : ∃ p q : ℕ, noncomposite p ∧ noncomposite q ∧ 2 * 885 - 1 = 2 * p + q :=
  ⟨5, 1759, Or.inr (by norm_num), Or.inr (by norm_num), by norm_num⟩
private theorem exists_886 : ∃ p q : ℕ, noncomposite p ∧ noncomposite q ∧ 2 * 886 - 1 = 2 * p + q :=
  ⟨19, 1733, Or.inr (by norm_num), Or.inr (by norm_num), by norm_num⟩
private theorem exists_887 : ∃ p q : ℕ, noncomposite p ∧ noncomposite q ∧ 2 * 887 - 1 = 2 * p + q :=
  ⟨7, 1759, Or.inr (by norm_num), Or.inr (by norm_num), by norm_num⟩
private theorem exists_888 : ∃ p q : ℕ, noncomposite p ∧ noncomposite q ∧ 2 * 888 - 1 = 2 * p + q :=
  ⟨11, 1753, Or.inr (by norm_num), Or.inr (by norm_num), by norm_num⟩
private theorem exists_889 : ∃ p q : ℕ, noncomposite p ∧ noncomposite q ∧ 2 * 889 - 1 = 2 * p + q :=
  ⟨79, 1619, Or.inr (by norm_num), Or.inr (by norm_num), by norm_num⟩
private theorem exists_890 : ∃ p q : ℕ, noncomposite p ∧ noncomposite q ∧ 2 * 890 - 1 = 2 * p + q :=
  ⟨1, 1777, Or.inl rfl, Or.inr (by norm_num), by norm_num⟩
private theorem exists_891 : ∃ p q : ℕ, noncomposite p ∧ noncomposite q ∧ 2 * 891 - 1 = 2 * p + q :=
  ⟨2, 1777, Or.inr (by norm_num), Or.inr (by norm_num), by norm_num⟩
private theorem exists_892 : ∃ p q : ℕ, noncomposite p ∧ noncomposite q ∧ 2 * 892 - 1 = 2 * p + q :=
  ⟨3, 1777, Or.inr (by norm_num), Or.inr (by norm_num), by norm_num⟩
private theorem exists_893 : ∃ p q : ℕ, noncomposite p ∧ noncomposite q ∧ 2 * 893 - 1 = 2 * p + q :=
  ⟨1, 1783, Or.inl rfl, Or.inr (by norm_num), by norm_num⟩
private theorem exists_894 : ∃ p q : ℕ, noncomposite p ∧ noncomposite q ∧ 2 * 894 - 1 = 2 * p + q :=
  ⟨2, 1783, Or.inr (by norm_num), Or.inr (by norm_num), by norm_num⟩
private theorem exists_895 : ∃ p q : ℕ, noncomposite p ∧ noncomposite q ∧ 2 * 895 - 1 = 2 * p + q :=
  ⟨1, 1787, Or.inl rfl, Or.inr (by norm_num), by norm_num⟩
private theorem exists_896 : ∃ p q : ℕ, noncomposite p ∧ noncomposite q ∧ 2 * 896 - 1 = 2 * p + q :=
  ⟨1, 1789, Or.inl rfl, Or.inr (by norm_num), by norm_num⟩
private theorem exists_897 : ∃ p q : ℕ, noncomposite p ∧ noncomposite q ∧ 2 * 897 - 1 = 2 * p + q :=
  ⟨2, 1789, Or.inr (by norm_num), Or.inr (by norm_num), by norm_num⟩
private theorem exists_898 : ∃ p q : ℕ, noncomposite p ∧ noncomposite q ∧ 2 * 898 - 1 = 2 * p + q :=
  ⟨3, 1789, Or.inr (by norm_num), Or.inr (by norm_num), by norm_num⟩
private theorem exists_899 : ∃ p q : ℕ, noncomposite p ∧ noncomposite q ∧ 2 * 899 - 1 = 2 * p + q :=
  ⟨5, 1787, Or.inr (by norm_num), Or.inr (by norm_num), by norm_num⟩
private theorem exists_900 : ∃ p q : ℕ, noncomposite p ∧ noncomposite q ∧ 2 * 900 - 1 = 2 * p + q :=
  ⟨5, 1789, Or.inr (by norm_num), Or.inr (by norm_num), by norm_num⟩

private theorem block_751_775 (n : ℕ) (hlo : 751 ≤ n) (hhi : n ≤ 775) :
    ∃ p q : ℕ, noncomposite p ∧ noncomposite q ∧ 2 * n - 1 = 2 * p + q := by
  interval_cases n
  · exact exists_751
  · exact exists_752
  · exact exists_753
  · exact exists_754
  · exact exists_755
  · exact exists_756
  · exact exists_757
  · exact exists_758
  · exact exists_759
  · exact exists_760
  · exact exists_761
  · exact exists_762
  · exact exists_763
  · exact exists_764
  · exact exists_765
  · exact exists_766
  · exact exists_767
  · exact exists_768
  · exact exists_769
  · exact exists_770
  · exact exists_771
  · exact exists_772
  · exact exists_773
  · exact exists_774
  · exact exists_775
private theorem block_776_800 (n : ℕ) (hlo : 776 ≤ n) (hhi : n ≤ 800) :
    ∃ p q : ℕ, noncomposite p ∧ noncomposite q ∧ 2 * n - 1 = 2 * p + q := by
  interval_cases n
  · exact exists_776
  · exact exists_777
  · exact exists_778
  · exact exists_779
  · exact exists_780
  · exact exists_781
  · exact exists_782
  · exact exists_783
  · exact exists_784
  · exact exists_785
  · exact exists_786
  · exact exists_787
  · exact exists_788
  · exact exists_789
  · exact exists_790
  · exact exists_791
  · exact exists_792
  · exact exists_793
  · exact exists_794
  · exact exists_795
  · exact exists_796
  · exact exists_797
  · exact exists_798
  · exact exists_799
  · exact exists_800
private theorem block_801_825 (n : ℕ) (hlo : 801 ≤ n) (hhi : n ≤ 825) :
    ∃ p q : ℕ, noncomposite p ∧ noncomposite q ∧ 2 * n - 1 = 2 * p + q := by
  interval_cases n
  · exact exists_801
  · exact exists_802
  · exact exists_803
  · exact exists_804
  · exact exists_805
  · exact exists_806
  · exact exists_807
  · exact exists_808
  · exact exists_809
  · exact exists_810
  · exact exists_811
  · exact exists_812
  · exact exists_813
  · exact exists_814
  · exact exists_815
  · exact exists_816
  · exact exists_817
  · exact exists_818
  · exact exists_819
  · exact exists_820
  · exact exists_821
  · exact exists_822
  · exact exists_823
  · exact exists_824
  · exact exists_825
private theorem block_826_850 (n : ℕ) (hlo : 826 ≤ n) (hhi : n ≤ 850) :
    ∃ p q : ℕ, noncomposite p ∧ noncomposite q ∧ 2 * n - 1 = 2 * p + q := by
  interval_cases n
  · exact exists_826
  · exact exists_827
  · exact exists_828
  · exact exists_829
  · exact exists_830
  · exact exists_831
  · exact exists_832
  · exact exists_833
  · exact exists_834
  · exact exists_835
  · exact exists_836
  · exact exists_837
  · exact exists_838
  · exact exists_839
  · exact exists_840
  · exact exists_841
  · exact exists_842
  · exact exists_843
  · exact exists_844
  · exact exists_845
  · exact exists_846
  · exact exists_847
  · exact exists_848
  · exact exists_849
  · exact exists_850
private theorem block_851_875 (n : ℕ) (hlo : 851 ≤ n) (hhi : n ≤ 875) :
    ∃ p q : ℕ, noncomposite p ∧ noncomposite q ∧ 2 * n - 1 = 2 * p + q := by
  interval_cases n
  · exact exists_851
  · exact exists_852
  · exact exists_853
  · exact exists_854
  · exact exists_855
  · exact exists_856
  · exact exists_857
  · exact exists_858
  · exact exists_859
  · exact exists_860
  · exact exists_861
  · exact exists_862
  · exact exists_863
  · exact exists_864
  · exact exists_865
  · exact exists_866
  · exact exists_867
  · exact exists_868
  · exact exists_869
  · exact exists_870
  · exact exists_871
  · exact exists_872
  · exact exists_873
  · exact exists_874
  · exact exists_875
private theorem block_876_900 (n : ℕ) (hlo : 876 ≤ n) (hhi : n ≤ 900) :
    ∃ p q : ℕ, noncomposite p ∧ noncomposite q ∧ 2 * n - 1 = 2 * p + q := by
  interval_cases n
  · exact exists_876
  · exact exists_877
  · exact exists_878
  · exact exists_879
  · exact exists_880
  · exact exists_881
  · exact exists_882
  · exact exists_883
  · exact exists_884
  · exact exists_885
  · exact exists_886
  · exact exists_887
  · exact exists_888
  · exact exists_889
  · exact exists_890
  · exact exists_891
  · exact exists_892
  · exact exists_893
  · exact exists_894
  · exact exists_895
  · exact exists_896
  · exact exists_897
  · exact exists_898
  · exact exists_899
  · exact exists_900

private theorem of_range (n : ℕ) (hlo : 751 ≤ n) (hN : n ≤ 900) :
    ∃ p q : ℕ, noncomposite p ∧ noncomposite q ∧ 2 * n - 1 = 2 * p + q := by
  rcases Nat.lt_or_ge n 776 with h776 | h776
  · exact block_751_775 n hlo (Nat.lt_succ_iff.mp h776)
  rcases Nat.lt_or_ge n 801 with h801 | h801
  · exact block_776_800 n h776 (Nat.lt_succ_iff.mp h801)
  rcases Nat.lt_or_ge n 826 with h826 | h826
  · exact block_801_825 n h801 (Nat.lt_succ_iff.mp h826)
  rcases Nat.lt_or_ge n 851 with h851 | h851
  · exact block_826_850 n h826 (Nat.lt_succ_iff.mp h851)
  rcases Nat.lt_or_ge n 876 with h876 | h876
  · exact block_851_875 n h851 (Nat.lt_succ_iff.mp h876)
  exact block_876_900 n h876 hN

def H1 : Prop := ∀ n : ℕ, 750 < n → n ≤ 900 → ∃ p q : ℕ, noncomposite p ∧ noncomposite q ∧ 2 * n - 1 = 2 * p + q

def H2 : Prop := ∀ n : ℕ, 900 < n → ∃ p q : ℕ, noncomposite p ∧ noncomposite q ∧ 2 * n - 1 = 2 * p + q

theorem H1_holds : H1 := by
  intro n hlo hhi
  have hl : 751 ≤ n := by omega
  exact of_range n hl hhi

theorem main : H1 → H2 → OMA.R_oeis_a185091_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 n hlo
  by_cases hle : n ≤ 900
  · exact h1 n hlo hle
  · exact h2 n (by omega)

end OMA.R_oeis_a185091_R1_H2_R1_H2_R1_H2_R1

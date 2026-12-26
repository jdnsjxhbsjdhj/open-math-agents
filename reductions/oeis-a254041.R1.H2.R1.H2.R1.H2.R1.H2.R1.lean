import OMAReductions.R_oeis_a254041_R1_H2_R1_H2_R1_H2_R1
import Mathlib

/-! Threshold split for H2 of oeis-a254041.R1.H2.R1.H2.R1.H2.R1 at n = 900 (cases in [751, 900]). -/

namespace OMA.R_oeis_a254041_R1_H2_R1_H2_R1_H2_R1_H2_R1

open OMA.S_oeis_a254041

private theorem exists_751 (h4 : 4 < 751) : ∃ p q : ℕ, IsA136207 p ∧ IsA136207 q ∧ p + q = 2 * 751 :=
  ⟨13, 1489, ⟨by norm_num, Or.inl (by norm_num)⟩, ⟨by norm_num, Or.inl (by norm_num)⟩, by decide⟩
private theorem exists_752 (h4 : 4 < 752) : ∃ p q : ℕ, IsA136207 p ∧ IsA136207 q ∧ p + q = 2 * 752 :=
  ⟨5, 1499, ⟨by norm_num, Or.inr (by norm_num)⟩, ⟨by norm_num, Or.inl (by norm_num)⟩, by decide⟩
private theorem exists_753 (h4 : 4 < 753) : ∃ p q : ℕ, IsA136207 p ∧ IsA136207 q ∧ p + q = 2 * 753 :=
  ⟨7, 1499, ⟨by norm_num, Or.inr (by norm_num)⟩, ⟨by norm_num, Or.inl (by norm_num)⟩, by decide⟩
private theorem exists_754 (h4 : 4 < 754) : ∃ p q : ℕ, IsA136207 p ∧ IsA136207 q ∧ p + q = 2 * 754 :=
  ⟨19, 1489, ⟨by norm_num, Or.inl (by norm_num)⟩, ⟨by norm_num, Or.inl (by norm_num)⟩, by decide⟩
private theorem exists_755 (h4 : 4 < 755) : ∃ p q : ℕ, IsA136207 p ∧ IsA136207 q ∧ p + q = 2 * 755 :=
  ⟨11, 1499, ⟨by norm_num, Or.inl (by norm_num)⟩, ⟨by norm_num, Or.inl (by norm_num)⟩, by decide⟩
private theorem exists_756 (h4 : 4 < 756) : ∃ p q : ℕ, IsA136207 p ∧ IsA136207 q ∧ p + q = 2 * 756 :=
  ⟨13, 1499, ⟨by norm_num, Or.inl (by norm_num)⟩, ⟨by norm_num, Or.inl (by norm_num)⟩, by decide⟩
private theorem exists_757 (h4 : 4 < 757) : ∃ p q : ℕ, IsA136207 p ∧ IsA136207 q ∧ p + q = 2 * 757 :=
  ⟨31, 1483, ⟨by norm_num, Or.inr (by norm_num)⟩, ⟨by norm_num, Or.inr (by norm_num)⟩, by decide⟩
private theorem exists_758 (h4 : 4 < 758) : ∃ p q : ℕ, IsA136207 p ∧ IsA136207 q ∧ p + q = 2 * 758 :=
  ⟨17, 1499, ⟨by norm_num, Or.inl (by norm_num)⟩, ⟨by norm_num, Or.inl (by norm_num)⟩, by decide⟩
private theorem exists_759 (h4 : 4 < 759) : ∃ p q : ℕ, IsA136207 p ∧ IsA136207 q ∧ p + q = 2 * 759 :=
  ⟨19, 1499, ⟨by norm_num, Or.inl (by norm_num)⟩, ⟨by norm_num, Or.inl (by norm_num)⟩, by decide⟩
private theorem exists_760 (h4 : 4 < 760) : ∃ p q : ℕ, IsA136207 p ∧ IsA136207 q ∧ p + q = 2 * 760 :=
  ⟨31, 1489, ⟨by norm_num, Or.inr (by norm_num)⟩, ⟨by norm_num, Or.inl (by norm_num)⟩, by decide⟩
private theorem exists_761 (h4 : 4 < 761) : ∃ p q : ℕ, IsA136207 p ∧ IsA136207 q ∧ p + q = 2 * 761 :=
  ⟨23, 1499, ⟨by norm_num, Or.inl (by norm_num)⟩, ⟨by norm_num, Or.inl (by norm_num)⟩, by decide⟩
private theorem exists_762 (h4 : 4 < 762) : ∃ p q : ℕ, IsA136207 p ∧ IsA136207 q ∧ p + q = 2 * 762 :=
  ⟨31, 1493, ⟨by norm_num, Or.inr (by norm_num)⟩, ⟨by norm_num, Or.inl (by norm_num)⟩, by decide⟩
private theorem exists_763 (h4 : 4 < 763) : ∃ p q : ℕ, IsA136207 p ∧ IsA136207 q ∧ p + q = 2 * 763 :=
  ⟨37, 1489, ⟨by norm_num, Or.inl (by norm_num)⟩, ⟨by norm_num, Or.inl (by norm_num)⟩, by decide⟩
private theorem exists_764 (h4 : 4 < 764) : ∃ p q : ℕ, IsA136207 p ∧ IsA136207 q ∧ p + q = 2 * 764 :=
  ⟨29, 1499, ⟨by norm_num, Or.inl (by norm_num)⟩, ⟨by norm_num, Or.inl (by norm_num)⟩, by decide⟩
private theorem exists_765 (h4 : 4 < 765) : ∃ p q : ℕ, IsA136207 p ∧ IsA136207 q ∧ p + q = 2 * 765 :=
  ⟨31, 1499, ⟨by norm_num, Or.inr (by norm_num)⟩, ⟨by norm_num, Or.inl (by norm_num)⟩, by decide⟩
private theorem exists_766 (h4 : 4 < 766) : ∃ p q : ℕ, IsA136207 p ∧ IsA136207 q ∧ p + q = 2 * 766 :=
  ⟨43, 1489, ⟨by norm_num, Or.inl (by norm_num)⟩, ⟨by norm_num, Or.inl (by norm_num)⟩, by decide⟩
private theorem exists_767 (h4 : 4 < 767) : ∃ p q : ℕ, IsA136207 p ∧ IsA136207 q ∧ p + q = 2 * 767 :=
  ⟨41, 1493, ⟨by norm_num, Or.inr (by norm_num)⟩, ⟨by norm_num, Or.inl (by norm_num)⟩, by decide⟩
private theorem exists_768 (h4 : 4 < 768) : ∃ p q : ℕ, IsA136207 p ∧ IsA136207 q ∧ p + q = 2 * 768 :=
  ⟨37, 1499, ⟨by norm_num, Or.inl (by norm_num)⟩, ⟨by norm_num, Or.inl (by norm_num)⟩, by decide⟩
private theorem exists_769 (h4 : 4 < 769) : ∃ p q : ℕ, IsA136207 p ∧ IsA136207 q ∧ p + q = 2 * 769 :=
  ⟨79, 1459, ⟨by norm_num, Or.inl (by norm_num)⟩, ⟨by norm_num, Or.inl (by norm_num)⟩, by decide⟩
private theorem exists_770 (h4 : 4 < 770) : ∃ p q : ℕ, IsA136207 p ∧ IsA136207 q ∧ p + q = 2 * 770 :=
  ⟨41, 1499, ⟨by norm_num, Or.inr (by norm_num)⟩, ⟨by norm_num, Or.inl (by norm_num)⟩, by decide⟩
private theorem exists_771 (h4 : 4 < 771) : ∃ p q : ℕ, IsA136207 p ∧ IsA136207 q ∧ p + q = 2 * 771 :=
  ⟨43, 1499, ⟨by norm_num, Or.inl (by norm_num)⟩, ⟨by norm_num, Or.inl (by norm_num)⟩, by decide⟩
private theorem exists_772 (h4 : 4 < 772) : ∃ p q : ℕ, IsA136207 p ∧ IsA136207 q ∧ p + q = 2 * 772 :=
  ⟨61, 1483, ⟨by norm_num, Or.inr (by norm_num)⟩, ⟨by norm_num, Or.inr (by norm_num)⟩, by decide⟩
private theorem exists_773 (h4 : 4 < 773) : ∃ p q : ℕ, IsA136207 p ∧ IsA136207 q ∧ p + q = 2 * 773 :=
  ⟨47, 1499, ⟨by norm_num, Or.inl (by norm_num)⟩, ⟨by norm_num, Or.inl (by norm_num)⟩, by decide⟩
private theorem exists_774 (h4 : 4 < 774) : ∃ p q : ℕ, IsA136207 p ∧ IsA136207 q ∧ p + q = 2 * 774 :=
  ⟨5, 1543, ⟨by norm_num, Or.inr (by norm_num)⟩, ⟨by norm_num, Or.inr (by norm_num)⟩, by decide⟩
private theorem exists_775 (h4 : 4 < 775) : ∃ p q : ℕ, IsA136207 p ∧ IsA136207 q ∧ p + q = 2 * 775 :=
  ⟨7, 1543, ⟨by norm_num, Or.inr (by norm_num)⟩, ⟨by norm_num, Or.inr (by norm_num)⟩, by decide⟩
private theorem exists_776 (h4 : 4 < 776) : ∃ p q : ℕ, IsA136207 p ∧ IsA136207 q ∧ p + q = 2 * 776 :=
  ⟨53, 1499, ⟨by norm_num, Or.inl (by norm_num)⟩, ⟨by norm_num, Or.inl (by norm_num)⟩, by decide⟩
private theorem exists_777 (h4 : 4 < 777) : ∃ p q : ℕ, IsA136207 p ∧ IsA136207 q ∧ p + q = 2 * 777 :=
  ⟨5, 1549, ⟨by norm_num, Or.inr (by norm_num)⟩, ⟨by norm_num, Or.inl (by norm_num)⟩, by decide⟩
private theorem exists_778 (h4 : 4 < 778) : ∃ p q : ℕ, IsA136207 p ∧ IsA136207 q ∧ p + q = 2 * 778 :=
  ⟨7, 1549, ⟨by norm_num, Or.inr (by norm_num)⟩, ⟨by norm_num, Or.inl (by norm_num)⟩, by decide⟩
private theorem exists_779 (h4 : 4 < 779) : ∃ p q : ℕ, IsA136207 p ∧ IsA136207 q ∧ p + q = 2 * 779 :=
  ⟨5, 1553, ⟨by norm_num, Or.inr (by norm_num)⟩, ⟨by norm_num, Or.inr (by norm_num)⟩, by decide⟩
private theorem exists_780 (h4 : 4 < 780) : ∃ p q : ℕ, IsA136207 p ∧ IsA136207 q ∧ p + q = 2 * 780 :=
  ⟨7, 1553, ⟨by norm_num, Or.inr (by norm_num)⟩, ⟨by norm_num, Or.inr (by norm_num)⟩, by decide⟩
private theorem exists_781 (h4 : 4 < 781) : ∃ p q : ℕ, IsA136207 p ∧ IsA136207 q ∧ p + q = 2 * 781 :=
  ⟨13, 1549, ⟨by norm_num, Or.inl (by norm_num)⟩, ⟨by norm_num, Or.inl (by norm_num)⟩, by decide⟩
private theorem exists_782 (h4 : 4 < 782) : ∃ p q : ℕ, IsA136207 p ∧ IsA136207 q ∧ p + q = 2 * 782 :=
  ⟨5, 1559, ⟨by norm_num, Or.inr (by norm_num)⟩, ⟨by norm_num, Or.inl (by norm_num)⟩, by decide⟩
private theorem exists_783 (h4 : 4 < 783) : ∃ p q : ℕ, IsA136207 p ∧ IsA136207 q ∧ p + q = 2 * 783 :=
  ⟨7, 1559, ⟨by norm_num, Or.inr (by norm_num)⟩, ⟨by norm_num, Or.inl (by norm_num)⟩, by decide⟩
private theorem exists_784 (h4 : 4 < 784) : ∃ p q : ℕ, IsA136207 p ∧ IsA136207 q ∧ p + q = 2 * 784 :=
  ⟨19, 1549, ⟨by norm_num, Or.inl (by norm_num)⟩, ⟨by norm_num, Or.inl (by norm_num)⟩, by decide⟩
private theorem exists_785 (h4 : 4 < 785) : ∃ p q : ℕ, IsA136207 p ∧ IsA136207 q ∧ p + q = 2 * 785 :=
  ⟨11, 1559, ⟨by norm_num, Or.inl (by norm_num)⟩, ⟨by norm_num, Or.inl (by norm_num)⟩, by decide⟩
private theorem exists_786 (h4 : 4 < 786) : ∃ p q : ℕ, IsA136207 p ∧ IsA136207 q ∧ p + q = 2 * 786 :=
  ⟨13, 1559, ⟨by norm_num, Or.inl (by norm_num)⟩, ⟨by norm_num, Or.inl (by norm_num)⟩, by decide⟩
private theorem exists_787 (h4 : 4 < 787) : ∃ p q : ℕ, IsA136207 p ∧ IsA136207 q ∧ p + q = 2 * 787 :=
  ⟨31, 1543, ⟨by norm_num, Or.inr (by norm_num)⟩, ⟨by norm_num, Or.inr (by norm_num)⟩, by decide⟩
private theorem exists_788 (h4 : 4 < 788) : ∃ p q : ℕ, IsA136207 p ∧ IsA136207 q ∧ p + q = 2 * 788 :=
  ⟨17, 1559, ⟨by norm_num, Or.inl (by norm_num)⟩, ⟨by norm_num, Or.inl (by norm_num)⟩, by decide⟩
private theorem exists_789 (h4 : 4 < 789) : ∃ p q : ℕ, IsA136207 p ∧ IsA136207 q ∧ p + q = 2 * 789 :=
  ⟨19, 1559, ⟨by norm_num, Or.inl (by norm_num)⟩, ⟨by norm_num, Or.inl (by norm_num)⟩, by decide⟩
private theorem exists_790 (h4 : 4 < 790) : ∃ p q : ℕ, IsA136207 p ∧ IsA136207 q ∧ p + q = 2 * 790 :=
  ⟨31, 1549, ⟨by norm_num, Or.inr (by norm_num)⟩, ⟨by norm_num, Or.inl (by norm_num)⟩, by decide⟩
private theorem exists_791 (h4 : 4 < 791) : ∃ p q : ℕ, IsA136207 p ∧ IsA136207 q ∧ p + q = 2 * 791 :=
  ⟨23, 1559, ⟨by norm_num, Or.inl (by norm_num)⟩, ⟨by norm_num, Or.inl (by norm_num)⟩, by decide⟩
private theorem exists_792 (h4 : 4 < 792) : ∃ p q : ℕ, IsA136207 p ∧ IsA136207 q ∧ p + q = 2 * 792 :=
  ⟨31, 1553, ⟨by norm_num, Or.inr (by norm_num)⟩, ⟨by norm_num, Or.inr (by norm_num)⟩, by decide⟩
private theorem exists_793 (h4 : 4 < 793) : ∃ p q : ℕ, IsA136207 p ∧ IsA136207 q ∧ p + q = 2 * 793 :=
  ⟨37, 1549, ⟨by norm_num, Or.inl (by norm_num)⟩, ⟨by norm_num, Or.inl (by norm_num)⟩, by decide⟩
private theorem exists_794 (h4 : 4 < 794) : ∃ p q : ℕ, IsA136207 p ∧ IsA136207 q ∧ p + q = 2 * 794 :=
  ⟨29, 1559, ⟨by norm_num, Or.inl (by norm_num)⟩, ⟨by norm_num, Or.inl (by norm_num)⟩, by decide⟩
private theorem exists_795 (h4 : 4 < 795) : ∃ p q : ℕ, IsA136207 p ∧ IsA136207 q ∧ p + q = 2 * 795 :=
  ⟨31, 1559, ⟨by norm_num, Or.inr (by norm_num)⟩, ⟨by norm_num, Or.inl (by norm_num)⟩, by decide⟩
private theorem exists_796 (h4 : 4 < 796) : ∃ p q : ℕ, IsA136207 p ∧ IsA136207 q ∧ p + q = 2 * 796 :=
  ⟨43, 1549, ⟨by norm_num, Or.inl (by norm_num)⟩, ⟨by norm_num, Or.inl (by norm_num)⟩, by decide⟩
private theorem exists_797 (h4 : 4 < 797) : ∃ p q : ℕ, IsA136207 p ∧ IsA136207 q ∧ p + q = 2 * 797 :=
  ⟨41, 1553, ⟨by norm_num, Or.inr (by norm_num)⟩, ⟨by norm_num, Or.inr (by norm_num)⟩, by decide⟩
private theorem exists_798 (h4 : 4 < 798) : ∃ p q : ℕ, IsA136207 p ∧ IsA136207 q ∧ p + q = 2 * 798 :=
  ⟨37, 1559, ⟨by norm_num, Or.inl (by norm_num)⟩, ⟨by norm_num, Or.inl (by norm_num)⟩, by decide⟩
private theorem exists_799 (h4 : 4 < 799) : ∃ p q : ℕ, IsA136207 p ∧ IsA136207 q ∧ p + q = 2 * 799 :=
  ⟨109, 1489, ⟨by norm_num, Or.inl (by norm_num)⟩, ⟨by norm_num, Or.inl (by norm_num)⟩, by decide⟩
private theorem exists_800 (h4 : 4 < 800) : ∃ p q : ℕ, IsA136207 p ∧ IsA136207 q ∧ p + q = 2 * 800 :=
  ⟨41, 1559, ⟨by norm_num, Or.inr (by norm_num)⟩, ⟨by norm_num, Or.inl (by norm_num)⟩, by decide⟩
private theorem exists_801 (h4 : 4 < 801) : ∃ p q : ℕ, IsA136207 p ∧ IsA136207 q ∧ p + q = 2 * 801 :=
  ⟨43, 1559, ⟨by norm_num, Or.inl (by norm_num)⟩, ⟨by norm_num, Or.inl (by norm_num)⟩, by decide⟩
private theorem exists_802 (h4 : 4 < 802) : ∃ p q : ℕ, IsA136207 p ∧ IsA136207 q ∧ p + q = 2 * 802 :=
  ⟨61, 1543, ⟨by norm_num, Or.inr (by norm_num)⟩, ⟨by norm_num, Or.inr (by norm_num)⟩, by decide⟩
private theorem exists_803 (h4 : 4 < 803) : ∃ p q : ℕ, IsA136207 p ∧ IsA136207 q ∧ p + q = 2 * 803 :=
  ⟨5, 1601, ⟨by norm_num, Or.inr (by norm_num)⟩, ⟨by norm_num, Or.inr (by norm_num)⟩, by decide⟩
private theorem exists_804 (h4 : 4 < 804) : ∃ p q : ℕ, IsA136207 p ∧ IsA136207 q ∧ p + q = 2 * 804 :=
  ⟨7, 1601, ⟨by norm_num, Or.inr (by norm_num)⟩, ⟨by norm_num, Or.inr (by norm_num)⟩, by decide⟩
private theorem exists_805 (h4 : 4 < 805) : ∃ p q : ℕ, IsA136207 p ∧ IsA136207 q ∧ p + q = 2 * 805 :=
  ⟨61, 1549, ⟨by norm_num, Or.inr (by norm_num)⟩, ⟨by norm_num, Or.inl (by norm_num)⟩, by decide⟩
private theorem exists_806 (h4 : 4 < 806) : ∃ p q : ℕ, IsA136207 p ∧ IsA136207 q ∧ p + q = 2 * 806 :=
  ⟨5, 1607, ⟨by norm_num, Or.inr (by norm_num)⟩, ⟨by norm_num, Or.inl (by norm_num)⟩, by decide⟩
private theorem exists_807 (h4 : 4 < 807) : ∃ p q : ℕ, IsA136207 p ∧ IsA136207 q ∧ p + q = 2 * 807 :=
  ⟨7, 1607, ⟨by norm_num, Or.inr (by norm_num)⟩, ⟨by norm_num, Or.inl (by norm_num)⟩, by decide⟩
private theorem exists_808 (h4 : 4 < 808) : ∃ p q : ℕ, IsA136207 p ∧ IsA136207 q ∧ p + q = 2 * 808 :=
  ⟨67, 1549, ⟨by norm_num, Or.inl (by norm_num)⟩, ⟨by norm_num, Or.inl (by norm_num)⟩, by decide⟩
private theorem exists_809 (h4 : 4 < 809) : ∃ p q : ℕ, IsA136207 p ∧ IsA136207 q ∧ p + q = 2 * 809 :=
  ⟨5, 1613, ⟨by norm_num, Or.inr (by norm_num)⟩, ⟨by norm_num, Or.inl (by norm_num)⟩, by decide⟩
private theorem exists_810 (h4 : 4 < 810) : ∃ p q : ℕ, IsA136207 p ∧ IsA136207 q ∧ p + q = 2 * 810 :=
  ⟨7, 1613, ⟨by norm_num, Or.inr (by norm_num)⟩, ⟨by norm_num, Or.inl (by norm_num)⟩, by decide⟩
private theorem exists_811 (h4 : 4 < 811) : ∃ p q : ℕ, IsA136207 p ∧ IsA136207 q ∧ p + q = 2 * 811 :=
  ⟨73, 1549, ⟨by norm_num, Or.inl (by norm_num)⟩, ⟨by norm_num, Or.inl (by norm_num)⟩, by decide⟩
private theorem exists_812 (h4 : 4 < 812) : ∃ p q : ℕ, IsA136207 p ∧ IsA136207 q ∧ p + q = 2 * 812 :=
  ⟨5, 1619, ⟨by norm_num, Or.inr (by norm_num)⟩, ⟨by norm_num, Or.inl (by norm_num)⟩, by decide⟩
private theorem exists_813 (h4 : 4 < 813) : ∃ p q : ℕ, IsA136207 p ∧ IsA136207 q ∧ p + q = 2 * 813 :=
  ⟨5, 1621, ⟨by norm_num, Or.inr (by norm_num)⟩, ⟨by norm_num, Or.inr (by norm_num)⟩, by decide⟩
private theorem exists_814 (h4 : 4 < 814) : ∃ p q : ℕ, IsA136207 p ∧ IsA136207 q ∧ p + q = 2 * 814 :=
  ⟨7, 1621, ⟨by norm_num, Or.inr (by norm_num)⟩, ⟨by norm_num, Or.inr (by norm_num)⟩, by decide⟩
private theorem exists_815 (h4 : 4 < 815) : ∃ p q : ℕ, IsA136207 p ∧ IsA136207 q ∧ p + q = 2 * 815 :=
  ⟨11, 1619, ⟨by norm_num, Or.inl (by norm_num)⟩, ⟨by norm_num, Or.inl (by norm_num)⟩, by decide⟩
private theorem exists_816 (h4 : 4 < 816) : ∃ p q : ℕ, IsA136207 p ∧ IsA136207 q ∧ p + q = 2 * 816 :=
  ⟨5, 1627, ⟨by norm_num, Or.inr (by norm_num)⟩, ⟨by norm_num, Or.inl (by norm_num)⟩, by decide⟩
private theorem exists_817 (h4 : 4 < 817) : ∃ p q : ℕ, IsA136207 p ∧ IsA136207 q ∧ p + q = 2 * 817 :=
  ⟨7, 1627, ⟨by norm_num, Or.inr (by norm_num)⟩, ⟨by norm_num, Or.inl (by norm_num)⟩, by decide⟩
private theorem exists_818 (h4 : 4 < 818) : ∃ p q : ℕ, IsA136207 p ∧ IsA136207 q ∧ p + q = 2 * 818 :=
  ⟨17, 1619, ⟨by norm_num, Or.inl (by norm_num)⟩, ⟨by norm_num, Or.inl (by norm_num)⟩, by decide⟩
private theorem exists_819 (h4 : 4 < 819) : ∃ p q : ℕ, IsA136207 p ∧ IsA136207 q ∧ p + q = 2 * 819 :=
  ⟨11, 1627, ⟨by norm_num, Or.inl (by norm_num)⟩, ⟨by norm_num, Or.inl (by norm_num)⟩, by decide⟩
private theorem exists_820 (h4 : 4 < 820) : ∃ p q : ℕ, IsA136207 p ∧ IsA136207 q ∧ p + q = 2 * 820 :=
  ⟨13, 1627, ⟨by norm_num, Or.inl (by norm_num)⟩, ⟨by norm_num, Or.inl (by norm_num)⟩, by decide⟩
private theorem exists_821 (h4 : 4 < 821) : ∃ p q : ℕ, IsA136207 p ∧ IsA136207 q ∧ p + q = 2 * 821 :=
  ⟨23, 1619, ⟨by norm_num, Or.inl (by norm_num)⟩, ⟨by norm_num, Or.inl (by norm_num)⟩, by decide⟩
private theorem exists_822 (h4 : 4 < 822) : ∃ p q : ℕ, IsA136207 p ∧ IsA136207 q ∧ p + q = 2 * 822 :=
  ⟨17, 1627, ⟨by norm_num, Or.inl (by norm_num)⟩, ⟨by norm_num, Or.inl (by norm_num)⟩, by decide⟩
private theorem exists_823 (h4 : 4 < 823) : ∃ p q : ℕ, IsA136207 p ∧ IsA136207 q ∧ p + q = 2 * 823 :=
  ⟨19, 1627, ⟨by norm_num, Or.inl (by norm_num)⟩, ⟨by norm_num, Or.inl (by norm_num)⟩, by decide⟩
private theorem exists_824 (h4 : 4 < 824) : ∃ p q : ℕ, IsA136207 p ∧ IsA136207 q ∧ p + q = 2 * 824 :=
  ⟨29, 1619, ⟨by norm_num, Or.inl (by norm_num)⟩, ⟨by norm_num, Or.inl (by norm_num)⟩, by decide⟩
private theorem exists_825 (h4 : 4 < 825) : ∃ p q : ℕ, IsA136207 p ∧ IsA136207 q ∧ p + q = 2 * 825 :=
  ⟨23, 1627, ⟨by norm_num, Or.inl (by norm_num)⟩, ⟨by norm_num, Or.inl (by norm_num)⟩, by decide⟩
private theorem exists_826 (h4 : 4 < 826) : ∃ p q : ℕ, IsA136207 p ∧ IsA136207 q ∧ p + q = 2 * 826 :=
  ⟨31, 1621, ⟨by norm_num, Or.inr (by norm_num)⟩, ⟨by norm_num, Or.inr (by norm_num)⟩, by decide⟩
private theorem exists_827 (h4 : 4 < 827) : ∃ p q : ℕ, IsA136207 p ∧ IsA136207 q ∧ p + q = 2 * 827 :=
  ⟨41, 1613, ⟨by norm_num, Or.inr (by norm_num)⟩, ⟨by norm_num, Or.inl (by norm_num)⟩, by decide⟩
private theorem exists_828 (h4 : 4 < 828) : ∃ p q : ℕ, IsA136207 p ∧ IsA136207 q ∧ p + q = 2 * 828 :=
  ⟨29, 1627, ⟨by norm_num, Or.inl (by norm_num)⟩, ⟨by norm_num, Or.inl (by norm_num)⟩, by decide⟩
private theorem exists_829 (h4 : 4 < 829) : ∃ p q : ℕ, IsA136207 p ∧ IsA136207 q ∧ p + q = 2 * 829 :=
  ⟨31, 1627, ⟨by norm_num, Or.inr (by norm_num)⟩, ⟨by norm_num, Or.inl (by norm_num)⟩, by decide⟩
private theorem exists_830 (h4 : 4 < 830) : ∃ p q : ℕ, IsA136207 p ∧ IsA136207 q ∧ p + q = 2 * 830 :=
  ⟨41, 1619, ⟨by norm_num, Or.inr (by norm_num)⟩, ⟨by norm_num, Or.inl (by norm_num)⟩, by decide⟩
private theorem exists_831 (h4 : 4 < 831) : ∃ p q : ℕ, IsA136207 p ∧ IsA136207 q ∧ p + q = 2 * 831 :=
  ⟨5, 1657, ⟨by norm_num, Or.inr (by norm_num)⟩, ⟨by norm_num, Or.inr (by norm_num)⟩, by decide⟩
private theorem exists_832 (h4 : 4 < 832) : ∃ p q : ℕ, IsA136207 p ∧ IsA136207 q ∧ p + q = 2 * 832 :=
  ⟨7, 1657, ⟨by norm_num, Or.inr (by norm_num)⟩, ⟨by norm_num, Or.inr (by norm_num)⟩, by decide⟩
private theorem exists_833 (h4 : 4 < 833) : ∃ p q : ℕ, IsA136207 p ∧ IsA136207 q ∧ p + q = 2 * 833 :=
  ⟨47, 1619, ⟨by norm_num, Or.inl (by norm_num)⟩, ⟨by norm_num, Or.inl (by norm_num)⟩, by decide⟩
private theorem exists_834 (h4 : 4 < 834) : ∃ p q : ℕ, IsA136207 p ∧ IsA136207 q ∧ p + q = 2 * 834 :=
  ⟨5, 1663, ⟨by norm_num, Or.inr (by norm_num)⟩, ⟨by norm_num, Or.inl (by norm_num)⟩, by decide⟩
private theorem exists_835 (h4 : 4 < 835) : ∃ p q : ℕ, IsA136207 p ∧ IsA136207 q ∧ p + q = 2 * 835 :=
  ⟨7, 1663, ⟨by norm_num, Or.inr (by norm_num)⟩, ⟨by norm_num, Or.inl (by norm_num)⟩, by decide⟩
private theorem exists_836 (h4 : 4 < 836) : ∃ p q : ℕ, IsA136207 p ∧ IsA136207 q ∧ p + q = 2 * 836 :=
  ⟨53, 1619, ⟨by norm_num, Or.inl (by norm_num)⟩, ⟨by norm_num, Or.inl (by norm_num)⟩, by decide⟩
private theorem exists_837 (h4 : 4 < 837) : ∃ p q : ℕ, IsA136207 p ∧ IsA136207 q ∧ p + q = 2 * 837 :=
  ⟨5, 1669, ⟨by norm_num, Or.inr (by norm_num)⟩, ⟨by norm_num, Or.inl (by norm_num)⟩, by decide⟩
private theorem exists_838 (h4 : 4 < 838) : ∃ p q : ℕ, IsA136207 p ∧ IsA136207 q ∧ p + q = 2 * 838 :=
  ⟨7, 1669, ⟨by norm_num, Or.inr (by norm_num)⟩, ⟨by norm_num, Or.inl (by norm_num)⟩, by decide⟩
private theorem exists_839 (h4 : 4 < 839) : ∃ p q : ℕ, IsA136207 p ∧ IsA136207 q ∧ p + q = 2 * 839 :=
  ⟨59, 1619, ⟨by norm_num, Or.inl (by norm_num)⟩, ⟨by norm_num, Or.inl (by norm_num)⟩, by decide⟩
private theorem exists_840 (h4 : 4 < 840) : ∃ p q : ℕ, IsA136207 p ∧ IsA136207 q ∧ p + q = 2 * 840 :=
  ⟨11, 1669, ⟨by norm_num, Or.inl (by norm_num)⟩, ⟨by norm_num, Or.inl (by norm_num)⟩, by decide⟩
private theorem exists_841 (h4 : 4 < 841) : ∃ p q : ℕ, IsA136207 p ∧ IsA136207 q ∧ p + q = 2 * 841 :=
  ⟨13, 1669, ⟨by norm_num, Or.inl (by norm_num)⟩, ⟨by norm_num, Or.inl (by norm_num)⟩, by decide⟩
private theorem exists_842 (h4 : 4 < 842) : ∃ p q : ℕ, IsA136207 p ∧ IsA136207 q ∧ p + q = 2 * 842 :=
  ⟨83, 1601, ⟨by norm_num, Or.inr (by norm_num)⟩, ⟨by norm_num, Or.inr (by norm_num)⟩, by decide⟩
private theorem exists_843 (h4 : 4 < 843) : ∃ p q : ℕ, IsA136207 p ∧ IsA136207 q ∧ p + q = 2 * 843 :=
  ⟨17, 1669, ⟨by norm_num, Or.inl (by norm_num)⟩, ⟨by norm_num, Or.inl (by norm_num)⟩, by decide⟩
private theorem exists_844 (h4 : 4 < 844) : ∃ p q : ℕ, IsA136207 p ∧ IsA136207 q ∧ p + q = 2 * 844 :=
  ⟨19, 1669, ⟨by norm_num, Or.inl (by norm_num)⟩, ⟨by norm_num, Or.inl (by norm_num)⟩, by decide⟩
private theorem exists_845 (h4 : 4 < 845) : ∃ p q : ℕ, IsA136207 p ∧ IsA136207 q ∧ p + q = 2 * 845 :=
  ⟨83, 1607, ⟨by norm_num, Or.inr (by norm_num)⟩, ⟨by norm_num, Or.inl (by norm_num)⟩, by decide⟩
private theorem exists_846 (h4 : 4 < 846) : ∃ p q : ℕ, IsA136207 p ∧ IsA136207 q ∧ p + q = 2 * 846 :=
  ⟨23, 1669, ⟨by norm_num, Or.inl (by norm_num)⟩, ⟨by norm_num, Or.inl (by norm_num)⟩, by decide⟩
private theorem exists_847 (h4 : 4 < 847) : ∃ p q : ℕ, IsA136207 p ∧ IsA136207 q ∧ p + q = 2 * 847 :=
  ⟨31, 1663, ⟨by norm_num, Or.inr (by norm_num)⟩, ⟨by norm_num, Or.inl (by norm_num)⟩, by decide⟩
private theorem exists_848 (h4 : 4 < 848) : ∃ p q : ℕ, IsA136207 p ∧ IsA136207 q ∧ p + q = 2 * 848 :=
  ⟨83, 1613, ⟨by norm_num, Or.inr (by norm_num)⟩, ⟨by norm_num, Or.inl (by norm_num)⟩, by decide⟩
private theorem exists_849 (h4 : 4 < 849) : ∃ p q : ℕ, IsA136207 p ∧ IsA136207 q ∧ p + q = 2 * 849 :=
  ⟨5, 1693, ⟨by norm_num, Or.inr (by norm_num)⟩, ⟨by norm_num, Or.inr (by norm_num)⟩, by decide⟩
private theorem exists_850 (h4 : 4 < 850) : ∃ p q : ℕ, IsA136207 p ∧ IsA136207 q ∧ p + q = 2 * 850 :=
  ⟨7, 1693, ⟨by norm_num, Or.inr (by norm_num)⟩, ⟨by norm_num, Or.inr (by norm_num)⟩, by decide⟩
private theorem exists_851 (h4 : 4 < 851) : ∃ p q : ℕ, IsA136207 p ∧ IsA136207 q ∧ p + q = 2 * 851 :=
  ⟨83, 1619, ⟨by norm_num, Or.inr (by norm_num)⟩, ⟨by norm_num, Or.inl (by norm_num)⟩, by decide⟩
private theorem exists_852 (h4 : 4 < 852) : ∃ p q : ℕ, IsA136207 p ∧ IsA136207 q ∧ p + q = 2 * 852 :=
  ⟨5, 1699, ⟨by norm_num, Or.inr (by norm_num)⟩, ⟨by norm_num, Or.inl (by norm_num)⟩, by decide⟩
private theorem exists_853 (h4 : 4 < 853) : ∃ p q : ℕ, IsA136207 p ∧ IsA136207 q ∧ p + q = 2 * 853 :=
  ⟨7, 1699, ⟨by norm_num, Or.inr (by norm_num)⟩, ⟨by norm_num, Or.inl (by norm_num)⟩, by decide⟩
private theorem exists_854 (h4 : 4 < 854) : ∃ p q : ℕ, IsA136207 p ∧ IsA136207 q ∧ p + q = 2 * 854 :=
  ⟨89, 1619, ⟨by norm_num, Or.inl (by norm_num)⟩, ⟨by norm_num, Or.inl (by norm_num)⟩, by decide⟩
private theorem exists_855 (h4 : 4 < 855) : ∃ p q : ℕ, IsA136207 p ∧ IsA136207 q ∧ p + q = 2 * 855 :=
  ⟨11, 1699, ⟨by norm_num, Or.inl (by norm_num)⟩, ⟨by norm_num, Or.inl (by norm_num)⟩, by decide⟩
private theorem exists_856 (h4 : 4 < 856) : ∃ p q : ℕ, IsA136207 p ∧ IsA136207 q ∧ p + q = 2 * 856 :=
  ⟨13, 1699, ⟨by norm_num, Or.inl (by norm_num)⟩, ⟨by norm_num, Or.inl (by norm_num)⟩, by decide⟩
private theorem exists_857 (h4 : 4 < 857) : ∃ p q : ℕ, IsA136207 p ∧ IsA136207 q ∧ p + q = 2 * 857 :=
  ⟨101, 1613, ⟨by norm_num, Or.inr (by norm_num)⟩, ⟨by norm_num, Or.inl (by norm_num)⟩, by decide⟩
private theorem exists_858 (h4 : 4 < 858) : ∃ p q : ℕ, IsA136207 p ∧ IsA136207 q ∧ p + q = 2 * 858 :=
  ⟨17, 1699, ⟨by norm_num, Or.inl (by norm_num)⟩, ⟨by norm_num, Or.inl (by norm_num)⟩, by decide⟩
private theorem exists_859 (h4 : 4 < 859) : ∃ p q : ℕ, IsA136207 p ∧ IsA136207 q ∧ p + q = 2 * 859 :=
  ⟨19, 1699, ⟨by norm_num, Or.inl (by norm_num)⟩, ⟨by norm_num, Or.inl (by norm_num)⟩, by decide⟩
private theorem exists_860 (h4 : 4 < 860) : ∃ p q : ℕ, IsA136207 p ∧ IsA136207 q ∧ p + q = 2 * 860 :=
  ⟨101, 1619, ⟨by norm_num, Or.inr (by norm_num)⟩, ⟨by norm_num, Or.inl (by norm_num)⟩, by decide⟩
private theorem exists_861 (h4 : 4 < 861) : ∃ p q : ℕ, IsA136207 p ∧ IsA136207 q ∧ p + q = 2 * 861 :=
  ⟨23, 1699, ⟨by norm_num, Or.inl (by norm_num)⟩, ⟨by norm_num, Or.inl (by norm_num)⟩, by decide⟩
private theorem exists_862 (h4 : 4 < 862) : ∃ p q : ℕ, IsA136207 p ∧ IsA136207 q ∧ p + q = 2 * 862 :=
  ⟨31, 1693, ⟨by norm_num, Or.inr (by norm_num)⟩, ⟨by norm_num, Or.inr (by norm_num)⟩, by decide⟩
private theorem exists_863 (h4 : 4 < 863) : ∃ p q : ℕ, IsA136207 p ∧ IsA136207 q ∧ p + q = 2 * 863 :=
  ⟨107, 1619, ⟨by norm_num, Or.inl (by norm_num)⟩, ⟨by norm_num, Or.inl (by norm_num)⟩, by decide⟩
private theorem exists_864 (h4 : 4 < 864) : ∃ p q : ℕ, IsA136207 p ∧ IsA136207 q ∧ p + q = 2 * 864 :=
  ⟨29, 1699, ⟨by norm_num, Or.inl (by norm_num)⟩, ⟨by norm_num, Or.inl (by norm_num)⟩, by decide⟩
private theorem exists_865 (h4 : 4 < 865) : ∃ p q : ℕ, IsA136207 p ∧ IsA136207 q ∧ p + q = 2 * 865 :=
  ⟨31, 1699, ⟨by norm_num, Or.inr (by norm_num)⟩, ⟨by norm_num, Or.inl (by norm_num)⟩, by decide⟩
private theorem exists_866 (h4 : 4 < 866) : ∃ p q : ℕ, IsA136207 p ∧ IsA136207 q ∧ p + q = 2 * 866 :=
  ⟨113, 1619, ⟨by norm_num, Or.inl (by norm_num)⟩, ⟨by norm_num, Or.inl (by norm_num)⟩, by decide⟩
private theorem exists_867 (h4 : 4 < 867) : ∃ p q : ℕ, IsA136207 p ∧ IsA136207 q ∧ p + q = 2 * 867 :=
  ⟨41, 1693, ⟨by norm_num, Or.inr (by norm_num)⟩, ⟨by norm_num, Or.inr (by norm_num)⟩, by decide⟩
private theorem exists_868 (h4 : 4 < 868) : ∃ p q : ℕ, IsA136207 p ∧ IsA136207 q ∧ p + q = 2 * 868 :=
  ⟨37, 1699, ⟨by norm_num, Or.inl (by norm_num)⟩, ⟨by norm_num, Or.inl (by norm_num)⟩, by decide⟩
private theorem exists_869 (h4 : 4 < 869) : ∃ p q : ℕ, IsA136207 p ∧ IsA136207 q ∧ p + q = 2 * 869 :=
  ⟨131, 1607, ⟨by norm_num, Or.inr (by norm_num)⟩, ⟨by norm_num, Or.inl (by norm_num)⟩, by decide⟩
private theorem exists_870 (h4 : 4 < 870) : ∃ p q : ℕ, IsA136207 p ∧ IsA136207 q ∧ p + q = 2 * 870 :=
  ⟨41, 1699, ⟨by norm_num, Or.inr (by norm_num)⟩, ⟨by norm_num, Or.inl (by norm_num)⟩, by decide⟩
private theorem exists_871 (h4 : 4 < 871) : ∃ p q : ℕ, IsA136207 p ∧ IsA136207 q ∧ p + q = 2 * 871 :=
  ⟨43, 1699, ⟨by norm_num, Or.inl (by norm_num)⟩, ⟨by norm_num, Or.inl (by norm_num)⟩, by decide⟩
private theorem exists_872 (h4 : 4 < 872) : ∃ p q : ℕ, IsA136207 p ∧ IsA136207 q ∧ p + q = 2 * 872 :=
  ⟨131, 1613, ⟨by norm_num, Or.inr (by norm_num)⟩, ⟨by norm_num, Or.inl (by norm_num)⟩, by decide⟩
private theorem exists_873 (h4 : 4 < 873) : ∃ p q : ℕ, IsA136207 p ∧ IsA136207 q ∧ p + q = 2 * 873 :=
  ⟨5, 1741, ⟨by norm_num, Or.inr (by norm_num)⟩, ⟨by norm_num, Or.inr (by norm_num)⟩, by decide⟩
private theorem exists_874 (h4 : 4 < 874) : ∃ p q : ℕ, IsA136207 p ∧ IsA136207 q ∧ p + q = 2 * 874 :=
  ⟨7, 1741, ⟨by norm_num, Or.inr (by norm_num)⟩, ⟨by norm_num, Or.inr (by norm_num)⟩, by decide⟩
private theorem exists_875 (h4 : 4 < 875) : ∃ p q : ℕ, IsA136207 p ∧ IsA136207 q ∧ p + q = 2 * 875 :=
  ⟨131, 1619, ⟨by norm_num, Or.inr (by norm_num)⟩, ⟨by norm_num, Or.inl (by norm_num)⟩, by decide⟩
private theorem exists_876 (h4 : 4 < 876) : ∃ p q : ℕ, IsA136207 p ∧ IsA136207 q ∧ p + q = 2 * 876 :=
  ⟨5, 1747, ⟨by norm_num, Or.inr (by norm_num)⟩, ⟨by norm_num, Or.inl (by norm_num)⟩, by decide⟩
private theorem exists_877 (h4 : 4 < 877) : ∃ p q : ℕ, IsA136207 p ∧ IsA136207 q ∧ p + q = 2 * 877 :=
  ⟨7, 1747, ⟨by norm_num, Or.inr (by norm_num)⟩, ⟨by norm_num, Or.inl (by norm_num)⟩, by decide⟩
private theorem exists_878 (h4 : 4 < 878) : ∃ p q : ℕ, IsA136207 p ∧ IsA136207 q ∧ p + q = 2 * 878 :=
  ⟨137, 1619, ⟨by norm_num, Or.inl (by norm_num)⟩, ⟨by norm_num, Or.inl (by norm_num)⟩, by decide⟩
private theorem exists_879 (h4 : 4 < 879) : ∃ p q : ℕ, IsA136207 p ∧ IsA136207 q ∧ p + q = 2 * 879 :=
  ⟨5, 1753, ⟨by norm_num, Or.inr (by norm_num)⟩, ⟨by norm_num, Or.inl (by norm_num)⟩, by decide⟩
private theorem exists_880 (h4 : 4 < 880) : ∃ p q : ℕ, IsA136207 p ∧ IsA136207 q ∧ p + q = 2 * 880 :=
  ⟨7, 1753, ⟨by norm_num, Or.inr (by norm_num)⟩, ⟨by norm_num, Or.inl (by norm_num)⟩, by decide⟩
private theorem exists_881 (h4 : 4 < 881) : ∃ p q : ℕ, IsA136207 p ∧ IsA136207 q ∧ p + q = 2 * 881 :=
  ⟨263, 1499, ⟨by norm_num, Or.inl (by norm_num)⟩, ⟨by norm_num, Or.inl (by norm_num)⟩, by decide⟩
private theorem exists_882 (h4 : 4 < 882) : ∃ p q : ℕ, IsA136207 p ∧ IsA136207 q ∧ p + q = 2 * 882 :=
  ⟨5, 1759, ⟨by norm_num, Or.inr (by norm_num)⟩, ⟨by norm_num, Or.inl (by norm_num)⟩, by decide⟩
private theorem exists_883 (h4 : 4 < 883) : ∃ p q : ℕ, IsA136207 p ∧ IsA136207 q ∧ p + q = 2 * 883 :=
  ⟨7, 1759, ⟨by norm_num, Or.inr (by norm_num)⟩, ⟨by norm_num, Or.inl (by norm_num)⟩, by decide⟩
private theorem exists_884 (h4 : 4 < 884) : ∃ p q : ℕ, IsA136207 p ∧ IsA136207 q ∧ p + q = 2 * 884 :=
  ⟨167, 1601, ⟨by norm_num, Or.inr (by norm_num)⟩, ⟨by norm_num, Or.inr (by norm_num)⟩, by decide⟩
private theorem exists_885 (h4 : 4 < 885) : ∃ p q : ℕ, IsA136207 p ∧ IsA136207 q ∧ p + q = 2 * 885 :=
  ⟨11, 1759, ⟨by norm_num, Or.inl (by norm_num)⟩, ⟨by norm_num, Or.inl (by norm_num)⟩, by decide⟩
private theorem exists_886 (h4 : 4 < 886) : ∃ p q : ℕ, IsA136207 p ∧ IsA136207 q ∧ p + q = 2 * 886 :=
  ⟨13, 1759, ⟨by norm_num, Or.inl (by norm_num)⟩, ⟨by norm_num, Or.inl (by norm_num)⟩, by decide⟩
private theorem exists_887 (h4 : 4 < 887) : ∃ p q : ℕ, IsA136207 p ∧ IsA136207 q ∧ p + q = 2 * 887 :=
  ⟨167, 1607, ⟨by norm_num, Or.inr (by norm_num)⟩, ⟨by norm_num, Or.inl (by norm_num)⟩, by decide⟩
private theorem exists_888 (h4 : 4 < 888) : ∃ p q : ℕ, IsA136207 p ∧ IsA136207 q ∧ p + q = 2 * 888 :=
  ⟨17, 1759, ⟨by norm_num, Or.inl (by norm_num)⟩, ⟨by norm_num, Or.inl (by norm_num)⟩, by decide⟩
private theorem exists_889 (h4 : 4 < 889) : ∃ p q : ℕ, IsA136207 p ∧ IsA136207 q ∧ p + q = 2 * 889 :=
  ⟨19, 1759, ⟨by norm_num, Or.inl (by norm_num)⟩, ⟨by norm_num, Or.inl (by norm_num)⟩, by decide⟩
private theorem exists_890 (h4 : 4 < 890) : ∃ p q : ℕ, IsA136207 p ∧ IsA136207 q ∧ p + q = 2 * 890 :=
  ⟨167, 1613, ⟨by norm_num, Or.inr (by norm_num)⟩, ⟨by norm_num, Or.inl (by norm_num)⟩, by decide⟩
private theorem exists_891 (h4 : 4 < 891) : ∃ p q : ℕ, IsA136207 p ∧ IsA136207 q ∧ p + q = 2 * 891 :=
  ⟨5, 1777, ⟨by norm_num, Or.inr (by norm_num)⟩, ⟨by norm_num, Or.inr (by norm_num)⟩, by decide⟩
private theorem exists_892 (h4 : 4 < 892) : ∃ p q : ℕ, IsA136207 p ∧ IsA136207 q ∧ p + q = 2 * 892 :=
  ⟨7, 1777, ⟨by norm_num, Or.inr (by norm_num)⟩, ⟨by norm_num, Or.inr (by norm_num)⟩, by decide⟩
private theorem exists_893 (h4 : 4 < 893) : ∃ p q : ℕ, IsA136207 p ∧ IsA136207 q ∧ p + q = 2 * 893 :=
  ⟨167, 1619, ⟨by norm_num, Or.inr (by norm_num)⟩, ⟨by norm_num, Or.inl (by norm_num)⟩, by decide⟩
private theorem exists_894 (h4 : 4 < 894) : ∃ p q : ℕ, IsA136207 p ∧ IsA136207 q ∧ p + q = 2 * 894 :=
  ⟨5, 1783, ⟨by norm_num, Or.inr (by norm_num)⟩, ⟨by norm_num, Or.inl (by norm_num)⟩, by decide⟩
private theorem exists_895 (h4 : 4 < 895) : ∃ p q : ℕ, IsA136207 p ∧ IsA136207 q ∧ p + q = 2 * 895 :=
  ⟨7, 1783, ⟨by norm_num, Or.inr (by norm_num)⟩, ⟨by norm_num, Or.inl (by norm_num)⟩, by decide⟩
private theorem exists_896 (h4 : 4 < 896) : ∃ p q : ℕ, IsA136207 p ∧ IsA136207 q ∧ p + q = 2 * 896 :=
  ⟨173, 1619, ⟨by norm_num, Or.inl (by norm_num)⟩, ⟨by norm_num, Or.inl (by norm_num)⟩, by decide⟩
private theorem exists_897 (h4 : 4 < 897) : ∃ p q : ℕ, IsA136207 p ∧ IsA136207 q ∧ p + q = 2 * 897 :=
  ⟨5, 1789, ⟨by norm_num, Or.inr (by norm_num)⟩, ⟨by norm_num, Or.inl (by norm_num)⟩, by decide⟩
private theorem exists_898 (h4 : 4 < 898) : ∃ p q : ℕ, IsA136207 p ∧ IsA136207 q ∧ p + q = 2 * 898 :=
  ⟨7, 1789, ⟨by norm_num, Or.inr (by norm_num)⟩, ⟨by norm_num, Or.inl (by norm_num)⟩, by decide⟩
private theorem exists_899 (h4 : 4 < 899) : ∃ p q : ℕ, IsA136207 p ∧ IsA136207 q ∧ p + q = 2 * 899 :=
  ⟨179, 1619, ⟨by norm_num, Or.inl (by norm_num)⟩, ⟨by norm_num, Or.inl (by norm_num)⟩, by decide⟩
private theorem exists_900 (h4 : 4 < 900) : ∃ p q : ℕ, IsA136207 p ∧ IsA136207 q ∧ p + q = 2 * 900 :=
  ⟨11, 1789, ⟨by norm_num, Or.inl (by norm_num)⟩, ⟨by norm_num, Or.inl (by norm_num)⟩, by decide⟩

private theorem block_751_775 (n : ℕ) (hlo : 751 ≤ n) (hhi : n ≤ 775) (h0 : 4 < n) :
    ∃ p q : ℕ, IsA136207 p ∧ IsA136207 q ∧ p + q = 2 * n := by
  interval_cases n
  · exact exists_751 h0
  · exact exists_752 h0
  · exact exists_753 h0
  · exact exists_754 h0
  · exact exists_755 h0
  · exact exists_756 h0
  · exact exists_757 h0
  · exact exists_758 h0
  · exact exists_759 h0
  · exact exists_760 h0
  · exact exists_761 h0
  · exact exists_762 h0
  · exact exists_763 h0
  · exact exists_764 h0
  · exact exists_765 h0
  · exact exists_766 h0
  · exact exists_767 h0
  · exact exists_768 h0
  · exact exists_769 h0
  · exact exists_770 h0
  · exact exists_771 h0
  · exact exists_772 h0
  · exact exists_773 h0
  · exact exists_774 h0
  · exact exists_775 h0
private theorem block_776_800 (n : ℕ) (hlo : 776 ≤ n) (hhi : n ≤ 800) (h0 : 4 < n) :
    ∃ p q : ℕ, IsA136207 p ∧ IsA136207 q ∧ p + q = 2 * n := by
  interval_cases n
  · exact exists_776 h0
  · exact exists_777 h0
  · exact exists_778 h0
  · exact exists_779 h0
  · exact exists_780 h0
  · exact exists_781 h0
  · exact exists_782 h0
  · exact exists_783 h0
  · exact exists_784 h0
  · exact exists_785 h0
  · exact exists_786 h0
  · exact exists_787 h0
  · exact exists_788 h0
  · exact exists_789 h0
  · exact exists_790 h0
  · exact exists_791 h0
  · exact exists_792 h0
  · exact exists_793 h0
  · exact exists_794 h0
  · exact exists_795 h0
  · exact exists_796 h0
  · exact exists_797 h0
  · exact exists_798 h0
  · exact exists_799 h0
  · exact exists_800 h0
private theorem block_801_825 (n : ℕ) (hlo : 801 ≤ n) (hhi : n ≤ 825) (h0 : 4 < n) :
    ∃ p q : ℕ, IsA136207 p ∧ IsA136207 q ∧ p + q = 2 * n := by
  interval_cases n
  · exact exists_801 h0
  · exact exists_802 h0
  · exact exists_803 h0
  · exact exists_804 h0
  · exact exists_805 h0
  · exact exists_806 h0
  · exact exists_807 h0
  · exact exists_808 h0
  · exact exists_809 h0
  · exact exists_810 h0
  · exact exists_811 h0
  · exact exists_812 h0
  · exact exists_813 h0
  · exact exists_814 h0
  · exact exists_815 h0
  · exact exists_816 h0
  · exact exists_817 h0
  · exact exists_818 h0
  · exact exists_819 h0
  · exact exists_820 h0
  · exact exists_821 h0
  · exact exists_822 h0
  · exact exists_823 h0
  · exact exists_824 h0
  · exact exists_825 h0
private theorem block_826_850 (n : ℕ) (hlo : 826 ≤ n) (hhi : n ≤ 850) (h0 : 4 < n) :
    ∃ p q : ℕ, IsA136207 p ∧ IsA136207 q ∧ p + q = 2 * n := by
  interval_cases n
  · exact exists_826 h0
  · exact exists_827 h0
  · exact exists_828 h0
  · exact exists_829 h0
  · exact exists_830 h0
  · exact exists_831 h0
  · exact exists_832 h0
  · exact exists_833 h0
  · exact exists_834 h0
  · exact exists_835 h0
  · exact exists_836 h0
  · exact exists_837 h0
  · exact exists_838 h0
  · exact exists_839 h0
  · exact exists_840 h0
  · exact exists_841 h0
  · exact exists_842 h0
  · exact exists_843 h0
  · exact exists_844 h0
  · exact exists_845 h0
  · exact exists_846 h0
  · exact exists_847 h0
  · exact exists_848 h0
  · exact exists_849 h0
  · exact exists_850 h0
private theorem block_851_875 (n : ℕ) (hlo : 851 ≤ n) (hhi : n ≤ 875) (h0 : 4 < n) :
    ∃ p q : ℕ, IsA136207 p ∧ IsA136207 q ∧ p + q = 2 * n := by
  interval_cases n
  · exact exists_851 h0
  · exact exists_852 h0
  · exact exists_853 h0
  · exact exists_854 h0
  · exact exists_855 h0
  · exact exists_856 h0
  · exact exists_857 h0
  · exact exists_858 h0
  · exact exists_859 h0
  · exact exists_860 h0
  · exact exists_861 h0
  · exact exists_862 h0
  · exact exists_863 h0
  · exact exists_864 h0
  · exact exists_865 h0
  · exact exists_866 h0
  · exact exists_867 h0
  · exact exists_868 h0
  · exact exists_869 h0
  · exact exists_870 h0
  · exact exists_871 h0
  · exact exists_872 h0
  · exact exists_873 h0
  · exact exists_874 h0
  · exact exists_875 h0
private theorem block_876_900 (n : ℕ) (hlo : 876 ≤ n) (hhi : n ≤ 900) (h0 : 4 < n) :
    ∃ p q : ℕ, IsA136207 p ∧ IsA136207 q ∧ p + q = 2 * n := by
  interval_cases n
  · exact exists_876 h0
  · exact exists_877 h0
  · exact exists_878 h0
  · exact exists_879 h0
  · exact exists_880 h0
  · exact exists_881 h0
  · exact exists_882 h0
  · exact exists_883 h0
  · exact exists_884 h0
  · exact exists_885 h0
  · exact exists_886 h0
  · exact exists_887 h0
  · exact exists_888 h0
  · exact exists_889 h0
  · exact exists_890 h0
  · exact exists_891 h0
  · exact exists_892 h0
  · exact exists_893 h0
  · exact exists_894 h0
  · exact exists_895 h0
  · exact exists_896 h0
  · exact exists_897 h0
  · exact exists_898 h0
  · exact exists_899 h0
  · exact exists_900 h0

private theorem of_range (n : ℕ) (hlo : 751 ≤ n) (hN : n ≤ 900) (h0 : 4 < n) :
    ∃ p q : ℕ, IsA136207 p ∧ IsA136207 q ∧ p + q = 2 * n := by
  rcases Nat.lt_or_ge n 776 with h776 | h776
  · exact block_751_775 n hlo (Nat.lt_succ_iff.mp h776) h0
  rcases Nat.lt_or_ge n 801 with h801 | h801
  · exact block_776_800 n h776 (Nat.lt_succ_iff.mp h801) h0
  rcases Nat.lt_or_ge n 826 with h826 | h826
  · exact block_801_825 n h801 (Nat.lt_succ_iff.mp h826) h0
  rcases Nat.lt_or_ge n 851 with h851 | h851
  · exact block_826_850 n h826 (Nat.lt_succ_iff.mp h851) h0
  rcases Nat.lt_or_ge n 876 with h876 | h876
  · exact block_851_875 n h851 (Nat.lt_succ_iff.mp h876) h0
  exact block_876_900 n h876 hN h0

def H1 : Prop := ∀ n : ℕ, 750 < n → n ≤ 900 → 4 < n → ∃ p q : ℕ, IsA136207 p ∧ IsA136207 q ∧ p + q = 2 * n

def H2 : Prop := ∀ n : ℕ, 900 < n → 4 < n → ∃ p q : ℕ, IsA136207 p ∧ IsA136207 q ∧ p + q = 2 * n

theorem H1_holds : H1 := by
  intro n hlo hhi h0
  have hl : 751 ≤ n := by omega
  exact of_range n hl hhi h0

theorem main : H1 → H2 → OMA.R_oeis_a254041_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 n hlo a0
  by_cases hle : n ≤ 900
  · exact h1 n hlo hle a0
  · exact h2 n (by omega) a0

end OMA.R_oeis_a254041_R1_H2_R1_H2_R1_H2_R1_H2_R1

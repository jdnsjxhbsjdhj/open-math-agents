import OMAReductions.R_oeis_a227898_R1_H2_R2_H3_R1_H2_R1
import Mathlib

/-! Threshold split for H2 of oeis-a227898.R1.H2.R2.H3.R1.H2.R1 at m = 901 (cases in [752, 901]). -/

namespace OMA.R_oeis_a227898_R1_H2_R2_H3_R1_H2_R1_H2_R1

private theorem exists_752 : ∃ a b : ℕ, a + b = 752 ∧ 0 < b ∧ (3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 752 + 2 + 9 * b ^ 2).Prime :=
  ⟨15, 737, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_753 : ∃ a b : ℕ, a + b = 753 ∧ 0 < b ∧ (3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 753 + 2 + 9 * b ^ 2).Prime :=
  ⟨1, 752, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_754 : ∃ a b : ℕ, a + b = 754 ∧ 0 < b ∧ (3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 754 + 2 + 9 * b ^ 2).Prime :=
  ⟨3, 751, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_755 : ∃ a b : ℕ, a + b = 755 ∧ 0 < b ∧ (3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 755 + 2 + 9 * b ^ 2).Prime :=
  ⟨3, 752, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_756 : ∃ a b : ℕ, a + b = 756 ∧ 0 < b ∧ (3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 756 + 2 + 9 * b ^ 2).Prime :=
  ⟨5, 751, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_757 : ∃ a b : ℕ, a + b = 757 ∧ 0 < b ∧ (3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 757 + 2 + 9 * b ^ 2).Prime :=
  ⟨3, 754, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_758 : ∃ a b : ℕ, a + b = 758 ∧ 0 < b ∧ (3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 758 + 2 + 9 * b ^ 2).Prime :=
  ⟨1, 757, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_759 : ∃ a b : ℕ, a + b = 759 ∧ 0 < b ∧ (3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 759 + 2 + 9 * b ^ 2).Prime :=
  ⟨3, 756, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_760 : ∃ a b : ℕ, a + b = 760 ∧ 0 < b ∧ (3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 760 + 2 + 9 * b ^ 2).Prime :=
  ⟨1, 759, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_761 : ∃ a b : ℕ, a + b = 761 ∧ 0 < b ∧ (3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 761 + 2 + 9 * b ^ 2).Prime :=
  ⟨5, 756, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_762 : ∃ a b : ℕ, a + b = 762 ∧ 0 < b ∧ (3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 762 + 2 + 9 * b ^ 2).Prime :=
  ⟨5, 757, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_763 : ∃ a b : ℕ, a + b = 763 ∧ 0 < b ∧ (3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 763 + 2 + 9 * b ^ 2).Prime :=
  ⟨13, 750, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_764 : ∃ a b : ℕ, a + b = 764 ∧ 0 < b ∧ (3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 764 + 2 + 9 * b ^ 2).Prime :=
  ⟨3, 761, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_765 : ∃ a b : ℕ, a + b = 765 ∧ 0 < b ∧ (3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 765 + 2 + 9 * b ^ 2).Prime :=
  ⟨1, 764, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_766 : ∃ a b : ℕ, a + b = 766 ∧ 0 < b ∧ (3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 766 + 2 + 9 * b ^ 2).Prime :=
  ⟨13, 753, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_767 : ∃ a b : ℕ, a + b = 767 ∧ 0 < b ∧ (3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 767 + 2 + 9 * b ^ 2).Prime :=
  ⟨7, 760, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_768 : ∃ a b : ℕ, a + b = 768 ∧ 0 < b ∧ (3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 768 + 2 + 9 * b ^ 2).Prime :=
  ⟨13, 755, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_769 : ∃ a b : ℕ, a + b = 769 ∧ 0 < b ∧ (3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 769 + 2 + 9 * b ^ 2).Prime :=
  ⟨5, 764, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_770 : ∃ a b : ℕ, a + b = 770 ∧ 0 < b ∧ (3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 770 + 2 + 9 * b ^ 2).Prime :=
  ⟨15, 755, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_771 : ∃ a b : ℕ, a + b = 771 ∧ 0 < b ∧ (3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 771 + 2 + 9 * b ^ 2).Prime :=
  ⟨17, 754, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_772 : ∃ a b : ℕ, a + b = 772 ∧ 0 < b ∧ (3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 772 + 2 + 9 * b ^ 2).Prime :=
  ⟨7, 765, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_773 : ∃ a b : ℕ, a + b = 773 ∧ 0 < b ∧ (3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 773 + 2 + 9 * b ^ 2).Prime :=
  ⟨1, 772, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_774 : ∃ a b : ℕ, a + b = 774 ∧ 0 < b ∧ (3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 774 + 2 + 9 * b ^ 2).Prime :=
  ⟨13, 761, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_775 : ∃ a b : ℕ, a + b = 775 ∧ 0 < b ∧ (3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 775 + 2 + 9 * b ^ 2).Prime :=
  ⟨3, 772, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_776 : ∃ a b : ℕ, a + b = 776 ∧ 0 < b ∧ (3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 776 + 2 + 9 * b ^ 2).Prime :=
  ⟨5, 771, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_777 : ∃ a b : ℕ, a + b = 777 ∧ 0 < b ∧ (3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 777 + 2 + 9 * b ^ 2).Prime :=
  ⟨7, 770, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_778 : ∃ a b : ℕ, a + b = 778 ∧ 0 < b ∧ (3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 778 + 2 + 9 * b ^ 2).Prime :=
  ⟨1, 777, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_779 : ∃ a b : ℕ, a + b = 779 ∧ 0 < b ∧ (3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 779 + 2 + 9 * b ^ 2).Prime :=
  ⟨13, 766, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_780 : ∃ a b : ℕ, a + b = 780 ∧ 0 < b ∧ (3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 780 + 2 + 9 * b ^ 2).Prime :=
  ⟨7, 773, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_781 : ∃ a b : ℕ, a + b = 781 ∧ 0 < b ∧ (3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 781 + 2 + 9 * b ^ 2).Prime :=
  ⟨3, 778, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_782 : ∃ a b : ℕ, a + b = 782 ∧ 0 < b ∧ (3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 782 + 2 + 9 * b ^ 2).Prime :=
  ⟨5, 777, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_783 : ∃ a b : ℕ, a + b = 783 ∧ 0 < b ∧ (3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 783 + 2 + 9 * b ^ 2).Prime :=
  ⟨3, 780, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_784 : ∃ a b : ℕ, a + b = 784 ∧ 0 < b ∧ (3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 784 + 2 + 9 * b ^ 2).Prime :=
  ⟨33, 751, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_785 : ∃ a b : ℕ, a + b = 785 ∧ 0 < b ∧ (3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 785 + 2 + 9 * b ^ 2).Prime :=
  ⟨1, 784, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_786 : ∃ a b : ℕ, a + b = 786 ∧ 0 < b ∧ (3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 786 + 2 + 9 * b ^ 2).Prime :=
  ⟨13, 773, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_787 : ∃ a b : ℕ, a + b = 787 ∧ 0 < b ∧ (3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 787 + 2 + 9 * b ^ 2).Prime :=
  ⟨7, 780, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_788 : ∃ a b : ℕ, a + b = 788 ∧ 0 < b ∧ (3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 788 + 2 + 9 * b ^ 2).Prime :=
  ⟨33, 755, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_789 : ∃ a b : ℕ, a + b = 789 ∧ 0 < b ∧ (3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 789 + 2 + 9 * b ^ 2).Prime :=
  ⟨55, 734, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_790 : ∃ a b : ℕ, a + b = 790 ∧ 0 < b ∧ (3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 790 + 2 + 9 * b ^ 2).Prime :=
  ⟨3, 787, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_791 : ∃ a b : ℕ, a + b = 791 ∧ 0 < b ∧ (3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 791 + 2 + 9 * b ^ 2).Prime :=
  ⟨13, 778, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_792 : ∃ a b : ℕ, a + b = 792 ∧ 0 < b ∧ (3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 792 + 2 + 9 * b ^ 2).Prime :=
  ⟨5, 787, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_793 : ∃ a b : ℕ, a + b = 793 ∧ 0 < b ∧ (3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 793 + 2 + 9 * b ^ 2).Prime :=
  ⟨3, 790, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_794 : ∃ a b : ℕ, a + b = 794 ∧ 0 < b ∧ (3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 794 + 2 + 9 * b ^ 2).Prime :=
  ⟨3, 791, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_795 : ∃ a b : ℕ, a + b = 795 ∧ 0 < b ∧ (3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 795 + 2 + 9 * b ^ 2).Prime :=
  ⟨5, 790, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_796 : ∃ a b : ℕ, a + b = 796 ∧ 0 < b ∧ (3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 796 + 2 + 9 * b ^ 2).Prime :=
  ⟨13, 783, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_797 : ∃ a b : ℕ, a + b = 797 ∧ 0 < b ∧ (3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 797 + 2 + 9 * b ^ 2).Prime :=
  ⟨35, 762, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_798 : ∃ a b : ℕ, a + b = 798 ∧ 0 < b ∧ (3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 798 + 2 + 9 * b ^ 2).Prime :=
  ⟨1, 797, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_799 : ∃ a b : ℕ, a + b = 799 ∧ 0 < b ∧ (3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 799 + 2 + 9 * b ^ 2).Prime :=
  ⟨13, 786, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_800 : ∃ a b : ℕ, a + b = 800 ∧ 0 < b ∧ (3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 800 + 2 + 9 * b ^ 2).Prime :=
  ⟨5, 795, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_801 : ∃ a b : ℕ, a + b = 801 ∧ 0 < b ∧ (3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 801 + 2 + 9 * b ^ 2).Prime :=
  ⟨5, 796, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_802 : ∃ a b : ℕ, a + b = 802 ∧ 0 < b ∧ (3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 802 + 2 + 9 * b ^ 2).Prime :=
  ⟨75, 727, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_803 : ∃ a b : ℕ, a + b = 803 ∧ 0 < b ∧ (3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 803 + 2 + 9 * b ^ 2).Prime :=
  ⟨3, 800, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_804 : ∃ a b : ℕ, a + b = 804 ∧ 0 < b ∧ (3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 804 + 2 + 9 * b ^ 2).Prime :=
  ⟨13, 791, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_805 : ∃ a b : ℕ, a + b = 805 ∧ 0 < b ∧ (3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 805 + 2 + 9 * b ^ 2).Prime :=
  ⟨17, 788, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_806 : ∃ a b : ℕ, a + b = 806 ∧ 0 < b ∧ (3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 806 + 2 + 9 * b ^ 2).Prime :=
  ⟨15, 791, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_807 : ∃ a b : ℕ, a + b = 807 ∧ 0 < b ∧ (3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 807 + 2 + 9 * b ^ 2).Prime :=
  ⟨17, 790, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_808 : ∃ a b : ℕ, a + b = 808 ∧ 0 < b ∧ (3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 808 + 2 + 9 * b ^ 2).Prime :=
  ⟨1, 807, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_809 : ∃ a b : ℕ, a + b = 809 ∧ 0 < b ∧ (3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 809 + 2 + 9 * b ^ 2).Prime :=
  ⟨33, 776, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_810 : ∃ a b : ℕ, a + b = 810 ∧ 0 < b ∧ (3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 810 + 2 + 9 * b ^ 2).Prime :=
  ⟨5, 805, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_811 : ∃ a b : ℕ, a + b = 811 ∧ 0 < b ∧ (3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 811 + 2 + 9 * b ^ 2).Prime :=
  ⟨35, 776, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_812 : ∃ a b : ℕ, a + b = 812 ∧ 0 < b ∧ (3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 812 + 2 + 9 * b ^ 2).Prime :=
  ⟨3, 809, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_813 : ∃ a b : ℕ, a + b = 813 ∧ 0 < b ∧ (3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 813 + 2 + 9 * b ^ 2).Prime :=
  ⟨313, 500, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_814 : ∃ a b : ℕ, a + b = 814 ∧ 0 < b ∧ (3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 814 + 2 + 9 * b ^ 2).Prime :=
  ⟨13, 801, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_815 : ∃ a b : ℕ, a + b = 815 ∧ 0 < b ∧ (3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 815 + 2 + 9 * b ^ 2).Prime :=
  ⟨35, 780, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_816 : ∃ a b : ℕ, a + b = 816 ∧ 0 < b ∧ (3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 816 + 2 + 9 * b ^ 2).Prime :=
  ⟨17, 799, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_817 : ∃ a b : ℕ, a + b = 817 ∧ 0 < b ∧ (3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 817 + 2 + 9 * b ^ 2).Prime :=
  ⟨7, 810, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_818 : ∃ a b : ℕ, a + b = 818 ∧ 0 < b ∧ (3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 818 + 2 + 9 * b ^ 2).Prime :=
  ⟨75, 743, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_819 : ∃ a b : ℕ, a + b = 819 ∧ 0 < b ∧ (3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 819 + 2 + 9 * b ^ 2).Prime :=
  ⟨3, 816, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_820 : ∃ a b : ℕ, a + b = 820 ∧ 0 < b ∧ (3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 820 + 2 + 9 * b ^ 2).Prime :=
  ⟨3, 817, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_821 : ∃ a b : ℕ, a + b = 821 ∧ 0 < b ∧ (3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 821 + 2 + 9 * b ^ 2).Prime :=
  ⟨13, 808, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_822 : ∃ a b : ℕ, a + b = 822 ∧ 0 < b ∧ (3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 822 + 2 + 9 * b ^ 2).Prime :=
  ⟨7, 815, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_823 : ∃ a b : ℕ, a + b = 823 ∧ 0 < b ∧ (3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 823 + 2 + 9 * b ^ 2).Prime :=
  ⟨3, 820, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_824 : ∃ a b : ℕ, a + b = 824 ∧ 0 < b ∧ (3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 824 + 2 + 9 * b ^ 2).Prime :=
  ⟨35, 789, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_825 : ∃ a b : ℕ, a + b = 825 ∧ 0 < b ∧ (3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 825 + 2 + 9 * b ^ 2).Prime :=
  ⟨7, 818, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_826 : ∃ a b : ℕ, a + b = 826 ∧ 0 < b ∧ (3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 826 + 2 + 9 * b ^ 2).Prime :=
  ⟨33, 793, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_827 : ∃ a b : ℕ, a + b = 827 ∧ 0 < b ∧ (3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 827 + 2 + 9 * b ^ 2).Prime :=
  ⟨13, 814, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_828 : ∃ a b : ℕ, a + b = 828 ∧ 0 < b ∧ (3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 828 + 2 + 9 * b ^ 2).Prime :=
  ⟨1, 827, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_829 : ∃ a b : ℕ, a + b = 829 ∧ 0 < b ∧ (3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 829 + 2 + 9 * b ^ 2).Prime :=
  ⟨3, 826, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_830 : ∃ a b : ℕ, a + b = 830 ∧ 0 < b ∧ (3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 830 + 2 + 9 * b ^ 2).Prime :=
  ⟨1, 829, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_831 : ∃ a b : ℕ, a + b = 831 ∧ 0 < b ∧ (3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 831 + 2 + 9 * b ^ 2).Prime :=
  ⟨7, 824, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_832 : ∃ a b : ℕ, a + b = 832 ∧ 0 < b ∧ (3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 832 + 2 + 9 * b ^ 2).Prime :=
  ⟨13, 819, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_833 : ∃ a b : ℕ, a + b = 833 ∧ 0 < b ∧ (3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 833 + 2 + 9 * b ^ 2).Prime :=
  ⟨3, 830, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_834 : ∃ a b : ℕ, a + b = 834 ∧ 0 < b ∧ (3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 834 + 2 + 9 * b ^ 2).Prime :=
  ⟨13, 821, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_835 : ∃ a b : ℕ, a + b = 835 ∧ 0 < b ∧ (3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 835 + 2 + 9 * b ^ 2).Prime :=
  ⟨15, 820, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_836 : ∃ a b : ℕ, a + b = 836 ∧ 0 < b ∧ (3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 836 + 2 + 9 * b ^ 2).Prime :=
  ⟨13, 823, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_837 : ∃ a b : ℕ, a + b = 837 ∧ 0 < b ∧ (3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 837 + 2 + 9 * b ^ 2).Prime :=
  ⟨7, 830, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_838 : ∃ a b : ℕ, a + b = 838 ∧ 0 < b ∧ (3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 838 + 2 + 9 * b ^ 2).Prime :=
  ⟨13, 825, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_839 : ∃ a b : ℕ, a + b = 839 ∧ 0 < b ∧ (3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 839 + 2 + 9 * b ^ 2).Prime :=
  ⟨13, 826, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_840 : ∃ a b : ℕ, a + b = 840 ∧ 0 < b ∧ (3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 840 + 2 + 9 * b ^ 2).Prime :=
  ⟨13, 827, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_841 : ∃ a b : ℕ, a + b = 841 ∧ 0 < b ∧ (3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 841 + 2 + 9 * b ^ 2).Prime :=
  ⟨5, 836, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_842 : ∃ a b : ℕ, a + b = 842 ∧ 0 < b ∧ (3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 842 + 2 + 9 * b ^ 2).Prime :=
  ⟨7, 835, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_843 : ∃ a b : ℕ, a + b = 843 ∧ 0 < b ∧ (3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 843 + 2 + 9 * b ^ 2).Prime :=
  ⟨5, 838, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_844 : ∃ a b : ℕ, a + b = 844 ∧ 0 < b ∧ (3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 844 + 2 + 9 * b ^ 2).Prime :=
  ⟨5, 839, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_845 : ∃ a b : ℕ, a + b = 845 ∧ 0 < b ∧ (3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 845 + 2 + 9 * b ^ 2).Prime :=
  ⟨35, 810, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_846 : ∃ a b : ℕ, a + b = 846 ∧ 0 < b ∧ (3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 846 + 2 + 9 * b ^ 2).Prime :=
  ⟨5, 841, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_847 : ∃ a b : ℕ, a + b = 847 ∧ 0 < b ∧ (3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 847 + 2 + 9 * b ^ 2).Prime :=
  ⟨13, 834, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_848 : ∃ a b : ℕ, a + b = 848 ∧ 0 < b ∧ (3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 848 + 2 + 9 * b ^ 2).Prime :=
  ⟨1, 847, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_849 : ∃ a b : ℕ, a + b = 849 ∧ 0 < b ∧ (3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 849 + 2 + 9 * b ^ 2).Prime :=
  ⟨13, 836, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_850 : ∃ a b : ℕ, a + b = 850 ∧ 0 < b ∧ (3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 850 + 2 + 9 * b ^ 2).Prime :=
  ⟨5, 845, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_851 : ∃ a b : ℕ, a + b = 851 ∧ 0 < b ∧ (3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 851 + 2 + 9 * b ^ 2).Prime :=
  ⟨5, 846, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_852 : ∃ a b : ℕ, a + b = 852 ∧ 0 < b ∧ (3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 852 + 2 + 9 * b ^ 2).Prime :=
  ⟨5, 847, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_853 : ∃ a b : ℕ, a + b = 853 ∧ 0 < b ∧ (3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 853 + 2 + 9 * b ^ 2).Prime :=
  ⟨75, 778, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_854 : ∃ a b : ℕ, a + b = 854 ∧ 0 < b ∧ (3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 854 + 2 + 9 * b ^ 2).Prime :=
  ⟨35, 819, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_855 : ∃ a b : ℕ, a + b = 855 ∧ 0 < b ∧ (3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 855 + 2 + 9 * b ^ 2).Prime :=
  ⟨33, 822, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_856 : ∃ a b : ℕ, a + b = 856 ∧ 0 < b ∧ (3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 856 + 2 + 9 * b ^ 2).Prime :=
  ⟨5, 851, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_857 : ∃ a b : ℕ, a + b = 857 ∧ 0 < b ∧ (3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 857 + 2 + 9 * b ^ 2).Prime :=
  ⟨1, 856, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_858 : ∃ a b : ℕ, a + b = 858 ∧ 0 < b ∧ (3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 858 + 2 + 9 * b ^ 2).Prime :=
  ⟨5, 853, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_859 : ∃ a b : ℕ, a + b = 859 ∧ 0 < b ∧ (3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 859 + 2 + 9 * b ^ 2).Prime :=
  ⟨33, 826, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_860 : ∃ a b : ℕ, a + b = 860 ∧ 0 < b ∧ (3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 860 + 2 + 9 * b ^ 2).Prime :=
  ⟨3, 857, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_861 : ∃ a b : ℕ, a + b = 861 ∧ 0 < b ∧ (3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 861 + 2 + 9 * b ^ 2).Prime :=
  ⟨5, 856, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_862 : ∃ a b : ℕ, a + b = 862 ∧ 0 < b ∧ (3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 862 + 2 + 9 * b ^ 2).Prime :=
  ⟨5, 857, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_863 : ∃ a b : ℕ, a + b = 863 ∧ 0 < b ∧ (3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 863 + 2 + 9 * b ^ 2).Prime :=
  ⟨35, 828, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_864 : ∃ a b : ℕ, a + b = 864 ∧ 0 < b ∧ (3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 864 + 2 + 9 * b ^ 2).Prime :=
  ⟨3, 861, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_865 : ∃ a b : ℕ, a + b = 865 ∧ 0 < b ∧ (3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 865 + 2 + 9 * b ^ 2).Prime :=
  ⟨1, 864, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_866 : ∃ a b : ℕ, a + b = 866 ∧ 0 < b ∧ (3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 866 + 2 + 9 * b ^ 2).Prime :=
  ⟨13, 853, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_867 : ∃ a b : ℕ, a + b = 867 ∧ 0 < b ∧ (3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 867 + 2 + 9 * b ^ 2).Prime :=
  ⟨5, 862, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_868 : ∃ a b : ℕ, a + b = 868 ∧ 0 < b ∧ (3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 868 + 2 + 9 * b ^ 2).Prime :=
  ⟨1, 867, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_869 : ∃ a b : ℕ, a + b = 869 ∧ 0 < b ∧ (3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 869 + 2 + 9 * b ^ 2).Prime :=
  ⟨13, 856, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_870 : ∃ a b : ℕ, a + b = 870 ∧ 0 < b ∧ (3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 870 + 2 + 9 * b ^ 2).Prime :=
  ⟨13, 857, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_871 : ∃ a b : ℕ, a + b = 871 ∧ 0 < b ∧ (3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 871 + 2 + 9 * b ^ 2).Prime :=
  ⟨5, 866, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_872 : ∃ a b : ℕ, a + b = 872 ∧ 0 < b ∧ (3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 872 + 2 + 9 * b ^ 2).Prime :=
  ⟨7, 865, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_873 : ∃ a b : ℕ, a + b = 873 ∧ 0 < b ∧ (3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 873 + 2 + 9 * b ^ 2).Prime :=
  ⟨13, 860, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_874 : ∃ a b : ℕ, a + b = 874 ∧ 0 < b ∧ (3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 874 + 2 + 9 * b ^ 2).Prime :=
  ⟨35, 839, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_875 : ∃ a b : ℕ, a + b = 875 ∧ 0 < b ∧ (3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 875 + 2 + 9 * b ^ 2).Prime :=
  ⟨15, 860, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_876 : ∃ a b : ℕ, a + b = 876 ∧ 0 < b ∧ (3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 876 + 2 + 9 * b ^ 2).Prime :=
  ⟨3, 873, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_877 : ∃ a b : ℕ, a + b = 877 ∧ 0 < b ∧ (3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 877 + 2 + 9 * b ^ 2).Prime :=
  ⟨1, 876, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_878 : ∃ a b : ℕ, a + b = 878 ∧ 0 < b ∧ (3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 878 + 2 + 9 * b ^ 2).Prime :=
  ⟨15, 863, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_879 : ∃ a b : ℕ, a + b = 879 ∧ 0 < b ∧ (3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 879 + 2 + 9 * b ^ 2).Prime :=
  ⟨33, 846, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_880 : ∃ a b : ℕ, a + b = 880 ∧ 0 < b ∧ (3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 880 + 2 + 9 * b ^ 2).Prime :=
  ⟨5, 875, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_881 : ∃ a b : ℕ, a + b = 881 ∧ 0 < b ∧ (3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 881 + 2 + 9 * b ^ 2).Prime :=
  ⟨13, 868, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_882 : ∃ a b : ℕ, a + b = 882 ∧ 0 < b ∧ (3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 882 + 2 + 9 * b ^ 2).Prime :=
  ⟨7, 875, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_883 : ∃ a b : ℕ, a + b = 883 ∧ 0 < b ∧ (3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 883 + 2 + 9 * b ^ 2).Prime :=
  ⟨15, 868, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_884 : ∃ a b : ℕ, a + b = 884 ∧ 0 < b ∧ (3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 884 + 2 + 9 * b ^ 2).Prime :=
  ⟨13, 871, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_885 : ∃ a b : ℕ, a + b = 885 ∧ 0 < b ∧ (3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 885 + 2 + 9 * b ^ 2).Prime :=
  ⟨27, 858, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_886 : ∃ a b : ℕ, a + b = 886 ∧ 0 < b ∧ (3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 886 + 2 + 9 * b ^ 2).Prime :=
  ⟨13, 873, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_887 : ∃ a b : ℕ, a + b = 887 ∧ 0 < b ∧ (3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 887 + 2 + 9 * b ^ 2).Prime :=
  ⟨17, 870, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_888 : ∃ a b : ℕ, a + b = 888 ∧ 0 < b ∧ (3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 888 + 2 + 9 * b ^ 2).Prime :=
  ⟨5, 883, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_889 : ∃ a b : ℕ, a + b = 889 ∧ 0 < b ∧ (3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 889 + 2 + 9 * b ^ 2).Prime :=
  ⟨13, 876, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_890 : ∃ a b : ℕ, a + b = 890 ∧ 0 < b ∧ (3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 890 + 2 + 9 * b ^ 2).Prime :=
  ⟨1, 889, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_891 : ∃ a b : ℕ, a + b = 891 ∧ 0 < b ∧ (3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 891 + 2 + 9 * b ^ 2).Prime :=
  ⟨15, 876, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_892 : ∃ a b : ℕ, a + b = 892 ∧ 0 < b ∧ (3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 892 + 2 + 9 * b ^ 2).Prime :=
  ⟨1, 891, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_893 : ∃ a b : ℕ, a + b = 893 ∧ 0 < b ∧ (3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 893 + 2 + 9 * b ^ 2).Prime :=
  ⟨13, 880, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_894 : ∃ a b : ℕ, a + b = 894 ∧ 0 < b ∧ (3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 894 + 2 + 9 * b ^ 2).Prime :=
  ⟨13, 881, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_895 : ∃ a b : ℕ, a + b = 895 ∧ 0 < b ∧ (3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 895 + 2 + 9 * b ^ 2).Prime :=
  ⟨7, 888, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_896 : ∃ a b : ℕ, a + b = 896 ∧ 0 < b ∧ (3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 896 + 2 + 9 * b ^ 2).Prime :=
  ⟨27, 869, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_897 : ∃ a b : ℕ, a + b = 897 ∧ 0 < b ∧ (3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 897 + 2 + 9 * b ^ 2).Prime :=
  ⟨5, 892, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_898 : ∃ a b : ℕ, a + b = 898 ∧ 0 < b ∧ (3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 898 + 2 + 9 * b ^ 2).Prime :=
  ⟨3, 895, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_899 : ∃ a b : ℕ, a + b = 899 ∧ 0 < b ∧ (3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 899 + 2 + 9 * b ^ 2).Prime :=
  ⟨5, 894, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_900 : ∃ a b : ℕ, a + b = 900 ∧ 0 < b ∧ (3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 900 + 2 + 9 * b ^ 2).Prime :=
  ⟨3, 897, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_901 : ∃ a b : ℕ, a + b = 901 ∧ 0 < b ∧ (3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 901 + 2 + 9 * b ^ 2).Prime :=
  ⟨33, 868, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private theorem block_752_776 (m : ℕ) (hlo : 752 ≤ m) (hhi : m ≤ 776) :
    ∃ a b : ℕ, a + b = m ∧ 0 < b ∧ (3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * m + 2 + 9 * b ^ 2).Prime := by
  interval_cases m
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
  · exact exists_776
private theorem block_777_801 (m : ℕ) (hlo : 777 ≤ m) (hhi : m ≤ 801) :
    ∃ a b : ℕ, a + b = m ∧ 0 < b ∧ (3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * m + 2 + 9 * b ^ 2).Prime := by
  interval_cases m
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
  · exact exists_801
private theorem block_802_826 (m : ℕ) (hlo : 802 ≤ m) (hhi : m ≤ 826) :
    ∃ a b : ℕ, a + b = m ∧ 0 < b ∧ (3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * m + 2 + 9 * b ^ 2).Prime := by
  interval_cases m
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
  · exact exists_826
private theorem block_827_851 (m : ℕ) (hlo : 827 ≤ m) (hhi : m ≤ 851) :
    ∃ a b : ℕ, a + b = m ∧ 0 < b ∧ (3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * m + 2 + 9 * b ^ 2).Prime := by
  interval_cases m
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
  · exact exists_851
private theorem block_852_876 (m : ℕ) (hlo : 852 ≤ m) (hhi : m ≤ 876) :
    ∃ a b : ℕ, a + b = m ∧ 0 < b ∧ (3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * m + 2 + 9 * b ^ 2).Prime := by
  interval_cases m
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
  · exact exists_876
private theorem block_877_901 (m : ℕ) (hlo : 877 ≤ m) (hhi : m ≤ 901) :
    ∃ a b : ℕ, a + b = m ∧ 0 < b ∧ (3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * m + 2 + 9 * b ^ 2).Prime := by
  interval_cases m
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
  · exact exists_901

private theorem of_range (m : ℕ) (hlo : 752 ≤ m) (hN : m ≤ 901) :
    ∃ a b : ℕ, a + b = m ∧ 0 < b ∧ (3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * m + 2 + 9 * b ^ 2).Prime := by
  rcases Nat.lt_or_ge m 777 with h777 | h777
  · exact block_752_776 m hlo (Nat.lt_succ_iff.mp h777)
  rcases Nat.lt_or_ge m 802 with h802 | h802
  · exact block_777_801 m h777 (Nat.lt_succ_iff.mp h802)
  rcases Nat.lt_or_ge m 827 with h827 | h827
  · exact block_802_826 m h802 (Nat.lt_succ_iff.mp h827)
  rcases Nat.lt_or_ge m 852 with h852 | h852
  · exact block_827_851 m h827 (Nat.lt_succ_iff.mp h852)
  rcases Nat.lt_or_ge m 877 with h877 | h877
  · exact block_852_876 m h852 (Nat.lt_succ_iff.mp h877)
  exact block_877_901 m h877 hN

def H1 : Prop := ∀ m : ℕ, 751 < m → m ≤ 901 → ∃ a b : ℕ, a + b = m ∧ 0 < b ∧ (3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * m + 2 + 9 * b ^ 2).Prime

def H2 : Prop := ∀ m : ℕ, 901 < m → ∃ a b : ℕ, a + b = m ∧ 0 < b ∧ (3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * m + 2 + 9 * b ^ 2).Prime

theorem H1_holds : H1 := by
  intro m hlo hhi
  have hl : 752 ≤ m := by omega
  exact of_range m hl hhi

theorem main : H1 → H2 → OMA.R_oeis_a227898_R1_H2_R2_H3_R1_H2_R1.H2 := by
  intro h1 h2 m hlo
  by_cases hle : m ≤ 901
  · exact h1 m hlo hle
  · exact h2 m (by omega)

end OMA.R_oeis_a227898_R1_H2_R2_H3_R1_H2_R1_H2_R1

import OMAReductions.R_oeis_a219842_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
import Mathlib

/-! Threshold split for H2 of oeis-a219842.R1.H1.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1 at n = 921 (cases in [772, 921]). -/

namespace OMA.R_oeis_a219842_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

private theorem exists_772 (hup : 772 ≤ 100000000) : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 772 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨1, 771, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_773 (hup : 773 ≤ 100000000) : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 773 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨3, 770, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_774 (hup : 774 ≤ 100000000) : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 774 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨2, 772, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_775 (hup : 775 ≤ 100000000) : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 775 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨1, 774, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_776 (hup : 776 ≤ 100000000) : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 776 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨3, 773, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_777 (hup : 777 ≤ 100000000) : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 777 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨1, 776, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_778 (hup : 778 ≤ 100000000) : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 778 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨3, 775, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_779 (hup : 779 ≤ 100000000) : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 779 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨2, 777, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_780 (hup : 780 ≤ 100000000) : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 780 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨1, 779, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_781 (hup : 781 ≤ 100000000) : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 781 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨4, 777, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_782 (hup : 782 ≤ 100000000) : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 782 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨2, 780, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_783 (hup : 783 ≤ 100000000) : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 783 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨8, 775, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_784 (hup : 784 ≤ 100000000) : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 784 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨1, 783, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_785 (hup : 785 ≤ 100000000) : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 785 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨6, 779, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_786 (hup : 786 ≤ 100000000) : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 786 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨1, 785, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_787 (hup : 787 ≤ 100000000) : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 787 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨10, 777, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_788 (hup : 788 ≤ 100000000) : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 788 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨14, 774, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_789 (hup : 789 ≤ 100000000) : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 789 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨5, 784, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_790 (hup : 790 ≤ 100000000) : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 790 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨1, 789, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_791 (hup : 791 ≤ 100000000) : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 791 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨3, 788, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_792 (hup : 792 ≤ 100000000) : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 792 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨1, 791, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_793 (hup : 793 ≤ 100000000) : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 793 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨10, 783, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_794 (hup : 794 ≤ 100000000) : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 794 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨2, 792, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_795 (hup : 795 ≤ 100000000) : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 795 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨4, 791, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_796 (hup : 796 ≤ 100000000) : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 796 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨3, 793, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_797 (hup : 797 ≤ 100000000) : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 797 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨2, 795, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_798 (hup : 798 ≤ 100000000) : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 798 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨4, 794, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_799 (hup : 799 ≤ 100000000) : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 799 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨1, 798, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_800 (hup : 800 ≤ 100000000) : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 800 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨3, 797, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_801 (hup : 801 ≤ 100000000) : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 801 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨1, 800, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_802 (hup : 802 ≤ 100000000) : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 802 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨7, 795, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_803 (hup : 803 ≤ 100000000) : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 803 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨3, 800, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_804 (hup : 804 ≤ 100000000) : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 804 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨1, 803, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_805 (hup : 805 ≤ 100000000) : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 805 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨1, 804, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_806 (hup : 806 ≤ 100000000) : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 806 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨2, 804, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_807 (hup : 807 ≤ 100000000) : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 807 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨1, 806, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_808 (hup : 808 ≤ 100000000) : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 808 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨3, 805, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_809 (hup : 809 ≤ 100000000) : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 809 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨2, 807, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_810 (hup : 810 ≤ 100000000) : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 810 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨1, 809, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_811 (hup : 811 ≤ 100000000) : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 811 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨1, 810, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_812 (hup : 812 ≤ 100000000) : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 812 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨11, 801, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_813 (hup : 813 ≤ 100000000) : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 813 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨3, 810, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_814 (hup : 814 ≤ 100000000) : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 814 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨1, 813, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_815 (hup : 815 ≤ 100000000) : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 815 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨2, 813, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_816 (hup : 816 ≤ 100000000) : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 816 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨2, 814, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_817 (hup : 817 ≤ 100000000) : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 817 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨6, 811, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_818 (hup : 818 ≤ 100000000) : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 818 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨9, 809, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_819 (hup : 819 ≤ 100000000) : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 819 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨1, 818, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_820 (hup : 820 ≤ 100000000) : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 820 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨3, 817, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_821 (hup : 821 ≤ 100000000) : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 821 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨3, 818, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_822 (hup : 822 ≤ 100000000) : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 822 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨5, 817, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_823 (hup : 823 ≤ 100000000) : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 823 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨4, 819, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_824 (hup : 824 ≤ 100000000) : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 824 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨5, 819, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_825 (hup : 825 ≤ 100000000) : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 825 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨3, 822, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_826 (hup : 826 ≤ 100000000) : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 826 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨4, 822, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_827 (hup : 827 ≤ 100000000) : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 827 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨2, 825, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_828 (hup : 828 ≤ 100000000) : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 828 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨3, 825, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_829 (hup : 829 ≤ 100000000) : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 829 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨1, 828, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_830 (hup : 830 ≤ 100000000) : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 830 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨2, 828, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_831 (hup : 831 ≤ 100000000) : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 831 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨3, 828, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_832 (hup : 832 ≤ 100000000) : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 832 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨1, 831, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_833 (hup : 833 ≤ 100000000) : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 833 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨24, 809, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_834 (hup : 834 ≤ 100000000) : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 834 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨1, 833, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_835 (hup : 835 ≤ 100000000) : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 835 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨1, 834, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_836 (hup : 836 ≤ 100000000) : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 836 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨3, 833, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_837 (hup : 837 ≤ 100000000) : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 837 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨6, 831, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_838 (hup : 838 ≤ 100000000) : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 838 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨3, 835, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_839 (hup : 839 ≤ 100000000) : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 839 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨8, 831, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_840 (hup : 840 ≤ 100000000) : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 840 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨3, 837, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_841 (hup : 841 ≤ 100000000) : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 841 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨7, 834, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_842 (hup : 842 ≤ 100000000) : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 842 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨2, 840, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_843 (hup : 843 ≤ 100000000) : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 843 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨9, 834, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_844 (hup : 844 ≤ 100000000) : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 844 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨7, 837, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_845 (hup : 845 ≤ 100000000) : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 845 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨2, 843, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_846 (hup : 846 ≤ 100000000) : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 846 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨3, 843, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_847 (hup : 847 ≤ 100000000) : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 847 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨1, 846, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_848 (hup : 848 ≤ 100000000) : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 848 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨5, 843, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_849 (hup : 849 ≤ 100000000) : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 849 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨1, 848, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_850 (hup : 850 ≤ 100000000) : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 850 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨1, 849, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_851 (hup : 851 ≤ 100000000) : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 851 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨5, 846, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_852 (hup : 852 ≤ 100000000) : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 852 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨7, 845, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_853 (hup : 853 ≤ 100000000) : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 853 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨3, 850, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_854 (hup : 854 ≤ 100000000) : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 854 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨3, 851, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_855 (hup : 855 ≤ 100000000) : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 855 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨1, 854, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_856 (hup : 856 ≤ 100000000) : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 856 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨3, 853, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_857 (hup : 857 ≤ 100000000) : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 857 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨5, 852, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_858 (hup : 858 ≤ 100000000) : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 858 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨4, 854, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_859 (hup : 859 ≤ 100000000) : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 859 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨4, 855, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_860 (hup : 860 ≤ 100000000) : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 860 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨2, 858, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_861 (hup : 861 ≤ 100000000) : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 861 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨1, 860, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_862 (hup : 862 ≤ 100000000) : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 862 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨1, 861, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_863 (hup : 863 ≤ 100000000) : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 863 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨5, 858, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_864 (hup : 864 ≤ 100000000) : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 864 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨2, 862, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_865 (hup : 865 ≤ 100000000) : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 865 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨13, 852, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_866 (hup : 866 ≤ 100000000) : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 866 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨2, 864, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_867 (hup : 867 ≤ 100000000) : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 867 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨1, 866, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_868 (hup : 868 ≤ 100000000) : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 868 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨28, 840, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_869 (hup : 869 ≤ 100000000) : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 869 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨2, 867, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_870 (hup : 870 ≤ 100000000) : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 870 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨6, 864, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_871 (hup : 871 ≤ 100000000) : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 871 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨1, 870, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_872 (hup : 872 ≤ 100000000) : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 872 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨12, 860, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_873 (hup : 873 ≤ 100000000) : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 873 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨5, 868, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_874 (hup : 874 ≤ 100000000) : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 874 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨1, 873, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_875 (hup : 875 ≤ 100000000) : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 875 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨3, 872, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_876 (hup : 876 ≤ 100000000) : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 876 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨4, 872, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_877 (hup : 877 ≤ 100000000) : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 877 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨1, 876, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_878 (hup : 878 ≤ 100000000) : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 878 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨5, 873, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_879 (hup : 879 ≤ 100000000) : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 879 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨4, 875, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_880 (hup : 880 ≤ 100000000) : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 880 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨1, 879, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_881 (hup : 881 ≤ 100000000) : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 881 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨2, 879, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_882 (hup : 882 ≤ 100000000) : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 882 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨6, 876, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_883 (hup : 883 ≤ 100000000) : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 883 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨3, 880, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_884 (hup : 884 ≤ 100000000) : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 884 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨2, 882, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_885 (hup : 885 ≤ 100000000) : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 885 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨2, 883, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_886 (hup : 886 ≤ 100000000) : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 886 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨4, 882, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_887 (hup : 887 ≤ 100000000) : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 887 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨2, 885, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_888 (hup : 888 ≤ 100000000) : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 888 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨5, 883, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_889 (hup : 889 ≤ 100000000) : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 889 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨1, 888, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_890 (hup : 890 ≤ 100000000) : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 890 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨3, 887, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_891 (hup : 891 ≤ 100000000) : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 891 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨2, 889, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_892 (hup : 892 ≤ 100000000) : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 892 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨1, 891, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_893 (hup : 893 ≤ 100000000) : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 893 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨9, 884, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_894 (hup : 894 ≤ 100000000) : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 894 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨1, 893, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_895 (hup : 895 ≤ 100000000) : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 895 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨1, 894, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_896 (hup : 896 ≤ 100000000) : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 896 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨11, 885, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_897 (hup : 897 ≤ 100000000) : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 897 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨2, 895, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_898 (hup : 898 ≤ 100000000) : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 898 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨10, 888, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_899 (hup : 899 ≤ 100000000) : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 899 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨5, 894, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_900 (hup : 900 ≤ 100000000) : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 900 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨2, 898, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_901 (hup : 901 ≤ 100000000) : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 901 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨1, 900, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_902 (hup : 902 ≤ 100000000) : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 902 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨5, 897, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_903 (hup : 903 ≤ 100000000) : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 903 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨4, 899, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_904 (hup : 904 ≤ 100000000) : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 904 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨3, 901, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_905 (hup : 905 ≤ 100000000) : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 905 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨2, 903, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_906 (hup : 906 ≤ 100000000) : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 906 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨1, 905, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_907 (hup : 907 ≤ 100000000) : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 907 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨7, 900, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_908 (hup : 908 ≤ 100000000) : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 908 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨3, 905, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_909 (hup : 909 ≤ 100000000) : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 909 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨3, 906, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_910 (hup : 910 ≤ 100000000) : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 910 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨3, 907, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_911 (hup : 911 ≤ 100000000) : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 911 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨2, 909, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_912 (hup : 912 ≤ 100000000) : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 912 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨1, 911, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_913 (hup : 913 ≤ 100000000) : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 913 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨9, 904, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_914 (hup : 914 ≤ 100000000) : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 914 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨5, 909, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_915 (hup : 915 ≤ 100000000) : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 915 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨6, 909, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_916 (hup : 916 ≤ 100000000) : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 916 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨1, 915, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_917 (hup : 917 ≤ 100000000) : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 917 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨15, 902, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_918 (hup : 918 ≤ 100000000) : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 918 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨8, 910, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_919 (hup : 919 ≤ 100000000) : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 919 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨4, 915, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_920 (hup : 920 ≤ 100000000) : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 920 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨2, 918, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_921 (hup : 921 ≤ 100000000) : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 921 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨2, 919, by norm_num, by norm_num, by norm_num, by norm_num⟩

private theorem block_772_796 (n : ℕ) (hlo : 772 ≤ n) (hhi : n ≤ 796) (h0 : n ≤ 100000000) :
    ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ n = x + y ∧ (2 * x * y + 1).Prime := by
  interval_cases n
  · exact exists_772 h0
  · exact exists_773 h0
  · exact exists_774 h0
  · exact exists_775 h0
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
private theorem block_797_821 (n : ℕ) (hlo : 797 ≤ n) (hhi : n ≤ 821) (h0 : n ≤ 100000000) :
    ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ n = x + y ∧ (2 * x * y + 1).Prime := by
  interval_cases n
  · exact exists_797 h0
  · exact exists_798 h0
  · exact exists_799 h0
  · exact exists_800 h0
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
private theorem block_822_846 (n : ℕ) (hlo : 822 ≤ n) (hhi : n ≤ 846) (h0 : n ≤ 100000000) :
    ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ n = x + y ∧ (2 * x * y + 1).Prime := by
  interval_cases n
  · exact exists_822 h0
  · exact exists_823 h0
  · exact exists_824 h0
  · exact exists_825 h0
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
private theorem block_847_871 (n : ℕ) (hlo : 847 ≤ n) (hhi : n ≤ 871) (h0 : n ≤ 100000000) :
    ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ n = x + y ∧ (2 * x * y + 1).Prime := by
  interval_cases n
  · exact exists_847 h0
  · exact exists_848 h0
  · exact exists_849 h0
  · exact exists_850 h0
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
private theorem block_872_896 (n : ℕ) (hlo : 872 ≤ n) (hhi : n ≤ 896) (h0 : n ≤ 100000000) :
    ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ n = x + y ∧ (2 * x * y + 1).Prime := by
  interval_cases n
  · exact exists_872 h0
  · exact exists_873 h0
  · exact exists_874 h0
  · exact exists_875 h0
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
private theorem block_897_921 (n : ℕ) (hlo : 897 ≤ n) (hhi : n ≤ 921) (h0 : n ≤ 100000000) :
    ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ n = x + y ∧ (2 * x * y + 1).Prime := by
  interval_cases n
  · exact exists_897 h0
  · exact exists_898 h0
  · exact exists_899 h0
  · exact exists_900 h0
  · exact exists_901 h0
  · exact exists_902 h0
  · exact exists_903 h0
  · exact exists_904 h0
  · exact exists_905 h0
  · exact exists_906 h0
  · exact exists_907 h0
  · exact exists_908 h0
  · exact exists_909 h0
  · exact exists_910 h0
  · exact exists_911 h0
  · exact exists_912 h0
  · exact exists_913 h0
  · exact exists_914 h0
  · exact exists_915 h0
  · exact exists_916 h0
  · exact exists_917 h0
  · exact exists_918 h0
  · exact exists_919 h0
  · exact exists_920 h0
  · exact exists_921 h0

private theorem of_range (n : ℕ) (hlo : 772 ≤ n) (hN : n ≤ 921) (h0 : n ≤ 100000000) :
    ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ n = x + y ∧ (2 * x * y + 1).Prime := by
  rcases Nat.lt_or_ge n 797 with h797 | h797
  · exact block_772_796 n hlo (Nat.lt_succ_iff.mp h797) h0
  rcases Nat.lt_or_ge n 822 with h822 | h822
  · exact block_797_821 n h797 (Nat.lt_succ_iff.mp h822) h0
  rcases Nat.lt_or_ge n 847 with h847 | h847
  · exact block_822_846 n h822 (Nat.lt_succ_iff.mp h847) h0
  rcases Nat.lt_or_ge n 872 with h872 | h872
  · exact block_847_871 n h847 (Nat.lt_succ_iff.mp h872) h0
  rcases Nat.lt_or_ge n 897 with h897 | h897
  · exact block_872_896 n h872 (Nat.lt_succ_iff.mp h897) h0
  exact block_897_921 n h897 hN h0

def H1 : Prop := ∀ n : ℕ, 771 < n → n ≤ 921 → n ≤ 100000000 → ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ n = x + y ∧ (2 * x * y + 1).Prime

def H2 : Prop := ∀ n : ℕ, 921 < n → n ≤ 100000000 → ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ n = x + y ∧ (2 * x * y + 1).Prime

theorem H1_holds : H1 := by
  intro n hlo hhi h0
  have hl : 772 ≤ n := by omega
  exact of_range n hl hhi h0

theorem main : H1 → H2 → OMA.R_oeis_a219842_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 n hlo a0
  by_cases hle : n ≤ 921
  · exact h1 n hlo hle a0
  · exact h2 n (by omega) a0

end OMA.R_oeis_a219842_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

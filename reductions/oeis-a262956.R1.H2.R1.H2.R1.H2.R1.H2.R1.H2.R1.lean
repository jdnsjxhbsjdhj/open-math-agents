import OMAReductions.R_oeis_a262956_R1_H2_R1_H2_R1_H2_R1_H2_R1
import Mathlib

/-! Threshold split for H2 of oeis-a262956.R1.H2.R1.H2.R1.H2.R1.H2.R1 at n = 920 (cases in [771, 920]). -/

namespace OMA.R_oeis_a262956_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

private theorem exists_771 : ∃ x w y : ℕ, 0 < y ∧ (771 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 771 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨3, 15, 30, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_772 : ∃ x w y : ℕ, 0 < y ∧ (772 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 772 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨3, 26, 5, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_773 : ∃ x w y : ℕ, 0 < y ∧ (773 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 773 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨2, 27, 7, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_774 : ∃ x w y : ℕ, 0 < y ∧ (774 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 774 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨0, 27, 9, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_775 : ∃ x w y : ℕ, 0 < y ∧ (775 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 775 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨1, 27, 9, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_776 : ∃ x w y : ℕ, 0 < y ∧ (776 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 776 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨2, 23, 21, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_777 : ∃ x w y : ℕ, 0 < y ∧ (777 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 777 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨0, 6, 38, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_778 : ∃ x w y : ℕ, 0 < y ∧ (778 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 778 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨0, 25, 17, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_779 : ∃ x w y : ℕ, 0 < y ∧ (779 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 779 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨1, 25, 17, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_780 : ∃ x w y : ℕ, 0 < y ∧ (780 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 780 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨0, 0, 39, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_781 : ∃ x w y : ℕ, 0 < y ∧ (781 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 781 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨0, 26, 14, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_782 : ∃ x w y : ℕ, 0 < y ∧ (782 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 782 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨0, 23, 22, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_783 : ∃ x w y : ℕ, 0 < y ∧ (783 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 783 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨1, 23, 22, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_784 : ∃ x w y : ℕ, 0 < y ∧ (784 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 784 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨0, 27, 10, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_785 : ∃ x w y : ℕ, 0 < y ∧ (785 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 785 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨0, 28, 1, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_786 : ∃ x w y : ℕ, 0 < y ∧ (786 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 786 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨0, 24, 20, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_787 : ∃ x w y : ℕ, 0 < y ∧ (787 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 787 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨0, 28, 2, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_788 : ∃ x w y : ℕ, 0 < y ∧ (788 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 788 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨1, 28, 2, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_789 : ∃ x w y : ℕ, 0 < y ∧ (789 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 789 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨0, 18, 30, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_790 : ∃ x w y : ℕ, 0 < y ∧ (790 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 790 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨0, 28, 3, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_791 : ∃ x w y : ℕ, 0 < y ∧ (791 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 791 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨0, 14, 34, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_792 : ∃ x w y : ℕ, 0 < y ∧ (792 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 792 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨0, 21, 26, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_793 : ∃ x w y : ℕ, 0 < y ∧ (793 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 793 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨1, 21, 26, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_794 : ∃ x w y : ℕ, 0 < y ∧ (794 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 794 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨0, 28, 4, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_795 : ∃ x w y : ℕ, 0 < y ∧ (795 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 795 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨0, 27, 11, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_796 : ∃ x w y : ℕ, 0 < y ∧ (796 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 796 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨0, 26, 15, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_797 : ∃ x w y : ℕ, 0 < y ∧ (797 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 797 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨1, 26, 15, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_798 : ∃ x w y : ℕ, 0 < y ∧ (798 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 798 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨2, 23, 22, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_799 : ∃ x w y : ℕ, 0 < y ∧ (799 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 799 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨0, 28, 5, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_800 : ∃ x w y : ℕ, 0 < y ∧ (800 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 800 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨1, 28, 5, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_801 : ∃ x w y : ℕ, 0 < y ∧ (801 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 801 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨2, 28, 1, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_802 : ∃ x w y : ℕ, 0 < y ∧ (802 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 802 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨2, 24, 20, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_803 : ∃ x w y : ℕ, 0 < y ∧ (803 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 803 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨0, 10, 37, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_804 : ∃ x w y : ℕ, 0 < y ∧ (804 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 804 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨1, 10, 37, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_805 : ∃ x w y : ℕ, 0 < y ∧ (805 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 805 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨0, 28, 6, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_806 : ∃ x w y : ℕ, 0 < y ∧ (806 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 806 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨0, 20, 28, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_807 : ∃ x w y : ℕ, 0 < y ∧ (807 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 807 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨0, 27, 12, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_808 : ∃ x w y : ℕ, 0 < y ∧ (808 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 808 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨1, 27, 12, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_809 : ∃ x w y : ℕ, 0 < y ∧ (809 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 809 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨0, 22, 25, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_810 : ∃ x w y : ℕ, 0 < y ∧ (810 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 810 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨0, 12, 36, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_811 : ∃ x w y : ℕ, 0 < y ∧ (811 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 811 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨1, 12, 36, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_812 : ∃ x w y : ℕ, 0 < y ∧ (812 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 812 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨0, 28, 7, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_813 : ∃ x w y : ℕ, 0 < y ∧ (813 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 813 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨1, 28, 7, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_814 : ∃ x w y : ℕ, 0 < y ∧ (814 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 814 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨5, 12, 9, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_815 : ∃ x w y : ℕ, 0 < y ∧ (815 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 815 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨0, 25, 19, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_816 : ∃ x w y : ℕ, 0 < y ∧ (816 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 816 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨0, 6, 39, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_817 : ∃ x w y : ℕ, 0 < y ∧ (817 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 817 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨0, 17, 32, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_818 : ∃ x w y : ℕ, 0 < y ∧ (818 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 818 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨1, 17, 32, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_819 : ∃ x w y : ℕ, 0 < y ∧ (819 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 819 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨0, 21, 27, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_820 : ∃ x w y : ℕ, 0 < y ∧ (820 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 820 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨0, 28, 8, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_821 : ∃ x w y : ℕ, 0 < y ∧ (821 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 821 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨0, 1, 40, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_822 : ∃ x w y : ℕ, 0 < y ∧ (822 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 822 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨0, 9, 38, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_823 : ∃ x w y : ℕ, 0 < y ∧ (823 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 823 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨1, 9, 38, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_824 : ∃ x w y : ℕ, 0 < y ∧ (824 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 824 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨0, 11, 37, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_825 : ∃ x w y : ℕ, 0 < y ∧ (825 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 825 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨1, 11, 37, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_826 : ∃ x w y : ℕ, 0 < y ∧ (826 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 826 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨0, 19, 30, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_827 : ∃ x w y : ℕ, 0 < y ∧ (827 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 827 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨1, 19, 30, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_828 : ∃ x w y : ℕ, 0 < y ∧ (828 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 828 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨2, 28, 7, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_829 : ∃ x w y : ℕ, 0 < y ∧ (829 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 829 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨0, 28, 9, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_830 : ∃ x w y : ℕ, 0 < y ∧ (830 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 830 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨1, 28, 9, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_831 : ∃ x w y : ℕ, 0 < y ∧ (831 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 831 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨2, 25, 19, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_832 : ∃ x w y : ℕ, 0 < y ∧ (832 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 832 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨2, 6, 39, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_833 : ∃ x w y : ℕ, 0 < y ∧ (833 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 833 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨2, 17, 32, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_834 : ∃ x w y : ℕ, 0 < y ∧ (834 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 834 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨0, 27, 14, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_835 : ∃ x w y : ℕ, 0 < y ∧ (835 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 835 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨0, 25, 20, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_836 : ∃ x w y : ℕ, 0 < y ∧ (836 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 836 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨0, 4, 40, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_837 : ∃ x w y : ℕ, 0 < y ∧ (837 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 837 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨1, 4, 40, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_838 : ∃ x w y : ℕ, 0 < y ∧ (838 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 838 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨2, 9, 38, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_839 : ∃ x w y : ℕ, 0 < y ∧ (839 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 839 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨0, 28, 10, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_840 : ∃ x w y : ℕ, 0 < y ∧ (840 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 840 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨1, 28, 10, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_841 : ∃ x w y : ℕ, 0 < y ∧ (841 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 841 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨0, 10, 38, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_842 : ∃ x w y : ℕ, 0 < y ∧ (842 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 842 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨0, 29, 1, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_843 : ∃ x w y : ℕ, 0 < y ∧ (843 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 843 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨1, 29, 1, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_844 : ∃ x w y : ℕ, 0 < y ∧ (844 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 844 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨0, 29, 2, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_845 : ∃ x w y : ℕ, 0 < y ∧ (845 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 845 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨0, 5, 40, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_846 : ∃ x w y : ℕ, 0 < y ∧ (846 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 846 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨1, 5, 40, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_847 : ∃ x w y : ℕ, 0 < y ∧ (847 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 847 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨0, 29, 3, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_848 : ∃ x w y : ℕ, 0 < y ∧ (848 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 848 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨1, 29, 3, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_849 : ∃ x w y : ℕ, 0 < y ∧ (849 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 849 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨0, 27, 15, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_850 : ∃ x w y : ℕ, 0 < y ∧ (850 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 850 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨0, 28, 11, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_851 : ∃ x w y : ℕ, 0 < y ∧ (851 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 851 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨0, 29, 4, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_852 : ∃ x w y : ℕ, 0 < y ∧ (852 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 852 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨0, 24, 23, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_853 : ∃ x w y : ℕ, 0 < y ∧ (853 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 853 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨1, 24, 23, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_854 : ∃ x w y : ℕ, 0 < y ∧ (854 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 854 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨0, 23, 25, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_855 : ∃ x w y : ℕ, 0 < y ∧ (855 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 855 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨0, 15, 35, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_856 : ∃ x w y : ℕ, 0 < y ∧ (856 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 856 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨0, 29, 5, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_857 : ∃ x w y : ℕ, 0 < y ∧ (857 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 857 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨0, 19, 31, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_858 : ∃ x w y : ℕ, 0 < y ∧ (858 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 858 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨1, 19, 31, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_859 : ∃ x w y : ℕ, 0 < y ∧ (859 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 859 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨3, 25, 17, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_860 : ∃ x w y : ℕ, 0 < y ∧ (860 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 860 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨2, 29, 2, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_861 : ∃ x w y : ℕ, 0 < y ∧ (861 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 861 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨0, 9, 39, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_862 : ∃ x w y : ℕ, 0 < y ∧ (862 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 862 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨0, 29, 6, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_863 : ∃ x w y : ℕ, 0 < y ∧ (863 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 863 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨1, 29, 6, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_864 : ∃ x w y : ℕ, 0 < y ∧ (864 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 864 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨5, 7, 19, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_865 : ∃ x w y : ℕ, 0 < y ∧ (865 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 865 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨0, 27, 16, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_866 : ∃ x w y : ℕ, 0 < y ∧ (866 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 866 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨0, 26, 19, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_867 : ∃ x w y : ℕ, 0 < y ∧ (867 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 867 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨1, 26, 19, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_868 : ∃ x w y : ℕ, 0 < y ∧ (868 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 868 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨2, 24, 23, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_869 : ∃ x w y : ℕ, 0 < y ∧ (869 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 869 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨0, 29, 7, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_870 : ∃ x w y : ℕ, 0 < y ∧ (870 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 870 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨0, 3, 41, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_871 : ∃ x w y : ℕ, 0 < y ∧ (871 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 871 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨1, 3, 41, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_872 : ∃ x w y : ℕ, 0 < y ∧ (872 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 872 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨0, 13, 37, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_873 : ∃ x w y : ℕ, 0 < y ∧ (873 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 873 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨1, 13, 37, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_874 : ∃ x w y : ℕ, 0 < y ∧ (874 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 874 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨5, 12, 14, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_875 : ∃ x w y : ℕ, 0 < y ∧ (875 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 875 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨0, 28, 13, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_876 : ∃ x w y : ℕ, 0 < y ∧ (876 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 876 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨0, 24, 24, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_877 : ∃ x w y : ℕ, 0 < y ∧ (877 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 877 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨0, 29, 8, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_878 : ∃ x w y : ℕ, 0 < y ∧ (878 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 878 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨0, 25, 22, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_879 : ∃ x w y : ℕ, 0 < y ∧ (879 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 879 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨1, 25, 22, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_880 : ∃ x w y : ℕ, 0 < y ∧ (880 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 880 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨0, 23, 26, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_881 : ∃ x w y : ℕ, 0 < y ∧ (881 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 881 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨1, 23, 26, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_882 : ∃ x w y : ℕ, 0 < y ∧ (882 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 882 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨0, 27, 17, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_883 : ∃ x w y : ℕ, 0 < y ∧ (883 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 883 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨1, 27, 17, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_884 : ∃ x w y : ℕ, 0 < y ∧ (884 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 884 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨0, 17, 34, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_885 : ∃ x w y : ℕ, 0 < y ∧ (885 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 885 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨0, 18, 33, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_886 : ∃ x w y : ℕ, 0 < y ∧ (886 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 886 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨0, 29, 9, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_887 : ∃ x w y : ℕ, 0 < y ∧ (887 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 887 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨1, 29, 9, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_888 : ∃ x w y : ℕ, 0 < y ∧ (888 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 888 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨2, 13, 37, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_889 : ∃ x w y : ℕ, 0 < y ∧ (889 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 889 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨0, 28, 14, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_890 : ∃ x w y : ℕ, 0 < y ∧ (890 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 890 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨0, 22, 28, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_891 : ∃ x w y : ℕ, 0 < y ∧ (891 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 891 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨0, 15, 36, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_892 : ∃ x w y : ℕ, 0 < y ∧ (892 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 892 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨1, 15, 36, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_893 : ∃ x w y : ℕ, 0 < y ∧ (893 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 893 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨2, 29, 8, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_894 : ∃ x w y : ℕ, 0 < y ∧ (894 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 894 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨2, 25, 22, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_895 : ∃ x w y : ℕ, 0 < y ∧ (895 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 895 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨4, 3, 35, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_896 : ∃ x w y : ℕ, 0 < y ∧ (896 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 896 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨0, 29, 10, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_897 : ∃ x w y : ℕ, 0 < y ∧ (897 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 897 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨0, 6, 41, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_898 : ∃ x w y : ℕ, 0 < y ∧ (898 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 898 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨1, 6, 41, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_899 : ∃ x w y : ℕ, 0 < y ∧ (899 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 899 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨0, 14, 37, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_900 : ∃ x w y : ℕ, 0 < y ∧ (900 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 900 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨0, 27, 18, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_901 : ∃ x w y : ℕ, 0 < y ∧ (901 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 901 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨0, 30, 1, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_902 : ∃ x w y : ℕ, 0 < y ∧ (902 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 902 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨1, 30, 1, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_903 : ∃ x w y : ℕ, 0 < y ∧ (903 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 903 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨0, 30, 2, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_904 : ∃ x w y : ℕ, 0 < y ∧ (904 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 904 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨0, 28, 15, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_905 : ∃ x w y : ℕ, 0 < y ∧ (905 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 905 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨1, 28, 15, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_906 : ∃ x w y : ℕ, 0 < y ∧ (906 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 906 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨0, 30, 3, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_907 : ∃ x w y : ℕ, 0 < y ∧ (907 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 907 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨0, 29, 11, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_908 : ∃ x w y : ℕ, 0 < y ∧ (908 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 908 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨1, 29, 11, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_909 : ∃ x w y : ℕ, 0 < y ∧ (909 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 909 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨4, 25, 7, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_910 : ∃ x w y : ℕ, 0 < y ∧ (910 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 910 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨0, 30, 4, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_911 : ∃ x w y : ℕ, 0 < y ∧ (911 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 911 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨1, 30, 4, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_912 : ∃ x w y : ℕ, 0 < y ∧ (912 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 912 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨0, 3, 42, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_913 : ∃ x w y : ℕ, 0 < y ∧ (913 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 913 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨1, 3, 42, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_914 : ∃ x w y : ℕ, 0 < y ∧ (914 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 914 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨5, 13, 15, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_915 : ∃ x w y : ℕ, 0 < y ∧ (915 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 915 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨0, 30, 5, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_916 : ∃ x w y : ℕ, 0 < y ∧ (916 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 916 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨1, 30, 5, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_917 : ∃ x w y : ℕ, 0 < y ∧ (917 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 917 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨2, 30, 1, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_918 : ∃ x w y : ℕ, 0 < y ∧ (918 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 918 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨4, 16, 28, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_919 : ∃ x w y : ℕ, 0 < y ∧ (919 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 919 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨0, 29, 12, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_920 : ∃ x w y : ℕ, 0 < y ∧ (920 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 920 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨0, 28, 16, by norm_num, Or.inl (by norm_num)⟩

private theorem block_771_795 (n : ℕ) (hlo : 771 ≤ n) (hhi : n ≤ 795) (h0 : 0 < n) :
    ∃ x w y : ℕ, 0 < y ∧ (n = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ n + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) := by
  interval_cases n
  · exact exists_771
  · exact exists_772
  · exact exists_773
  · exact exists_774
  · exact exists_775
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
private theorem block_796_820 (n : ℕ) (hlo : 796 ≤ n) (hhi : n ≤ 820) (h0 : 0 < n) :
    ∃ x w y : ℕ, 0 < y ∧ (n = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ n + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) := by
  interval_cases n
  · exact exists_796
  · exact exists_797
  · exact exists_798
  · exact exists_799
  · exact exists_800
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
private theorem block_821_845 (n : ℕ) (hlo : 821 ≤ n) (hhi : n ≤ 845) (h0 : 0 < n) :
    ∃ x w y : ℕ, 0 < y ∧ (n = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ n + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) := by
  interval_cases n
  · exact exists_821
  · exact exists_822
  · exact exists_823
  · exact exists_824
  · exact exists_825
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
private theorem block_846_870 (n : ℕ) (hlo : 846 ≤ n) (hhi : n ≤ 870) (h0 : 0 < n) :
    ∃ x w y : ℕ, 0 < y ∧ (n = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ n + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) := by
  interval_cases n
  · exact exists_846
  · exact exists_847
  · exact exists_848
  · exact exists_849
  · exact exists_850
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
private theorem block_871_895 (n : ℕ) (hlo : 871 ≤ n) (hhi : n ≤ 895) (h0 : 0 < n) :
    ∃ x w y : ℕ, 0 < y ∧ (n = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ n + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) := by
  interval_cases n
  · exact exists_871
  · exact exists_872
  · exact exists_873
  · exact exists_874
  · exact exists_875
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
private theorem block_896_920 (n : ℕ) (hlo : 896 ≤ n) (hhi : n ≤ 920) (h0 : 0 < n) :
    ∃ x w y : ℕ, 0 < y ∧ (n = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ n + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) := by
  interval_cases n
  · exact exists_896
  · exact exists_897
  · exact exists_898
  · exact exists_899
  · exact exists_900
  · exact exists_901
  · exact exists_902
  · exact exists_903
  · exact exists_904
  · exact exists_905
  · exact exists_906
  · exact exists_907
  · exact exists_908
  · exact exists_909
  · exact exists_910
  · exact exists_911
  · exact exists_912
  · exact exists_913
  · exact exists_914
  · exact exists_915
  · exact exists_916
  · exact exists_917
  · exact exists_918
  · exact exists_919
  · exact exists_920

private theorem of_range (n : ℕ) (hlo : 771 ≤ n) (hN : n ≤ 920) (h0 : 0 < n) :
    ∃ x w y : ℕ, 0 < y ∧ (n = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ n + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) := by
  rcases Nat.lt_or_ge n 796 with h796 | h796
  · exact block_771_795 n hlo (Nat.lt_succ_iff.mp h796) h0
  rcases Nat.lt_or_ge n 821 with h821 | h821
  · exact block_796_820 n h796 (Nat.lt_succ_iff.mp h821) h0
  rcases Nat.lt_or_ge n 846 with h846 | h846
  · exact block_821_845 n h821 (Nat.lt_succ_iff.mp h846) h0
  rcases Nat.lt_or_ge n 871 with h871 | h871
  · exact block_846_870 n h846 (Nat.lt_succ_iff.mp h871) h0
  rcases Nat.lt_or_ge n 896 with h896 | h896
  · exact block_871_895 n h871 (Nat.lt_succ_iff.mp h896) h0
  exact block_896_920 n h896 hN h0

def H1 : Prop := ∀ n : ℕ, 770 < n → n ≤ 920 → 0 < n → ∃ x w y : ℕ, 0 < y ∧ (n = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ n + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2)

def H2 : Prop := ∀ n : ℕ, 920 < n → 0 < n → ∃ x w y : ℕ, 0 < y ∧ (n = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ n + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2)

theorem H1_holds : H1 := by
  intro n hlo hhi h0
  have hl : 771 ≤ n := by omega
  exact of_range n hl hhi h0

theorem main : H1 → H2 → OMA.R_oeis_a262956_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 n hlo a0
  by_cases hle : n ≤ 920
  · exact h1 n hlo hle a0
  · exact h2 n (by omega) a0

end OMA.R_oeis_a262956_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

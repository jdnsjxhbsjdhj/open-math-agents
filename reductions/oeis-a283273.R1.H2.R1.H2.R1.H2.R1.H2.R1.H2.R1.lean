import OMAReductions.R_oeis_a283273_R1_H2_R1_H2_R1_H2_R1_H2_R1
import Mathlib

/-! Threshold split for H2 of oeis-a283273.R1.H2.R1.H2.R1.H2.R1.H2.R1 at n = 950 (cases in [801, 950]). -/

namespace OMA.R_oeis_a283273_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

private theorem exists_801 (hr : 801 % 8 = 2 ∨ 801 % 8 = 6) : ∃ (x y : ℤ) (z : ℕ), (801 : ℤ) = x ^ 2 + y ^ 2 + (z : ℤ) ^ 2 ∧ ∃ t : ℤ, x + 2 * y + 3 * z = t ^ 2 ∨ x + 2 * y + 3 * z = 2 * t ^ 2 :=
  by omega
private theorem exists_802 (hr : 802 % 8 = 2 ∨ 802 % 8 = 6) : ∃ (x y : ℤ) (z : ℕ), (802 : ℤ) = x ^ 2 + y ^ 2 + (z : ℤ) ^ 2 ∧ ∃ t : ℤ, x + 2 * y + 3 * z = t ^ 2 ∨ x + 2 * y + 3 * z = 2 * t ^ 2 :=
  ⟨(-24 : ℤ), 15, 1, by norm_num, (-3 : ℤ), Or.inl (by norm_num)⟩
private theorem exists_803 (hr : 803 % 8 = 2 ∨ 803 % 8 = 6) : ∃ (x y : ℤ) (z : ℕ), (803 : ℤ) = x ^ 2 + y ^ 2 + (z : ℤ) ^ 2 ∧ ∃ t : ℤ, x + 2 * y + 3 * z = t ^ 2 ∨ x + 2 * y + 3 * z = 2 * t ^ 2 :=
  by omega
private theorem exists_804 (hr : 804 % 8 = 2 ∨ 804 % 8 = 6) : ∃ (x y : ℤ) (z : ℕ), (804 : ℤ) = x ^ 2 + y ^ 2 + (z : ℤ) ^ 2 ∧ ∃ t : ℤ, x + 2 * y + 3 * z = t ^ 2 ∨ x + 2 * y + 3 * z = 2 * t ^ 2 :=
  by omega
private theorem exists_805 (hr : 805 % 8 = 2 ∨ 805 % 8 = 6) : ∃ (x y : ℤ) (z : ℕ), (805 : ℤ) = x ^ 2 + y ^ 2 + (z : ℤ) ^ 2 ∧ ∃ t : ℤ, x + 2 * y + 3 * z = t ^ 2 ∨ x + 2 * y + 3 * z = 2 * t ^ 2 :=
  by omega
private theorem exists_806 (hr : 806 % 8 = 2 ∨ 806 % 8 = 6) : ∃ (x y : ℤ) (z : ℕ), (806 : ℤ) = x ^ 2 + y ^ 2 + (z : ℤ) ^ 2 ∧ ∃ t : ℤ, x + 2 * y + 3 * z = t ^ 2 ∨ x + 2 * y + 3 * z = 2 * t ^ 2 :=
  ⟨(-11 : ℤ), 26, 3, by norm_num, (-5 : ℤ), Or.inr (by norm_num)⟩
private theorem exists_807 (hr : 807 % 8 = 2 ∨ 807 % 8 = 6) : ∃ (x y : ℤ) (z : ℕ), (807 : ℤ) = x ^ 2 + y ^ 2 + (z : ℤ) ^ 2 ∧ ∃ t : ℤ, x + 2 * y + 3 * z = t ^ 2 ∨ x + 2 * y + 3 * z = 2 * t ^ 2 :=
  by omega
private theorem exists_808 (hr : 808 % 8 = 2 ∨ 808 % 8 = 6) : ∃ (x y : ℤ) (z : ℕ), (808 : ℤ) = x ^ 2 + y ^ 2 + (z : ℤ) ^ 2 ∧ ∃ t : ℤ, x + 2 * y + 3 * z = t ^ 2 ∨ x + 2 * y + 3 * z = 2 * t ^ 2 :=
  by omega
private theorem exists_809 (hr : 809 % 8 = 2 ∨ 809 % 8 = 6) : ∃ (x y : ℤ) (z : ℕ), (809 : ℤ) = x ^ 2 + y ^ 2 + (z : ℤ) ^ 2 ∧ ∃ t : ℤ, x + 2 * y + 3 * z = t ^ 2 ∨ x + 2 * y + 3 * z = 2 * t ^ 2 :=
  by omega
private theorem exists_810 (hr : 810 % 8 = 2 ∨ 810 % 8 = 6) : ∃ (x y : ℤ) (z : ℕ), (810 : ℤ) = x ^ 2 + y ^ 2 + (z : ℤ) ^ 2 ∧ ∃ t : ℤ, x + 2 * y + 3 * z = t ^ 2 ∨ x + 2 * y + 3 * z = 2 * t ^ 2 :=
  ⟨27, (-9 : ℤ), 0, by norm_num, (-3 : ℤ), Or.inl (by norm_num)⟩
private theorem exists_811 (hr : 811 % 8 = 2 ∨ 811 % 8 = 6) : ∃ (x y : ℤ) (z : ℕ), (811 : ℤ) = x ^ 2 + y ^ 2 + (z : ℤ) ^ 2 ∧ ∃ t : ℤ, x + 2 * y + 3 * z = t ^ 2 ∨ x + 2 * y + 3 * z = 2 * t ^ 2 :=
  by omega
private theorem exists_812 (hr : 812 % 8 = 2 ∨ 812 % 8 = 6) : ∃ (x y : ℤ) (z : ℕ), (812 : ℤ) = x ^ 2 + y ^ 2 + (z : ℤ) ^ 2 ∧ ∃ t : ℤ, x + 2 * y + 3 * z = t ^ 2 ∨ x + 2 * y + 3 * z = 2 * t ^ 2 :=
  by omega
private theorem exists_813 (hr : 813 % 8 = 2 ∨ 813 % 8 = 6) : ∃ (x y : ℤ) (z : ℕ), (813 : ℤ) = x ^ 2 + y ^ 2 + (z : ℤ) ^ 2 ∧ ∃ t : ℤ, x + 2 * y + 3 * z = t ^ 2 ∨ x + 2 * y + 3 * z = 2 * t ^ 2 :=
  by omega
private theorem exists_814 (hr : 814 % 8 = 2 ∨ 814 % 8 = 6) : ∃ (x y : ℤ) (z : ℕ), (814 : ℤ) = x ^ 2 + y ^ 2 + (z : ℤ) ^ 2 ∧ ∃ t : ℤ, x + 2 * y + 3 * z = t ^ 2 ∨ x + 2 * y + 3 * z = 2 * t ^ 2 :=
  ⟨(-21 : ℤ), 18, 7, by norm_num, (-6 : ℤ), Or.inl (by norm_num)⟩
private theorem exists_815 (hr : 815 % 8 = 2 ∨ 815 % 8 = 6) : ∃ (x y : ℤ) (z : ℕ), (815 : ℤ) = x ^ 2 + y ^ 2 + (z : ℤ) ^ 2 ∧ ∃ t : ℤ, x + 2 * y + 3 * z = t ^ 2 ∨ x + 2 * y + 3 * z = 2 * t ^ 2 :=
  by omega
private theorem exists_816 (hr : 816 % 8 = 2 ∨ 816 % 8 = 6) : ∃ (x y : ℤ) (z : ℕ), (816 : ℤ) = x ^ 2 + y ^ 2 + (z : ℤ) ^ 2 ∧ ∃ t : ℤ, x + 2 * y + 3 * z = t ^ 2 ∨ x + 2 * y + 3 * z = 2 * t ^ 2 :=
  by omega
private theorem exists_817 (hr : 817 % 8 = 2 ∨ 817 % 8 = 6) : ∃ (x y : ℤ) (z : ℕ), (817 : ℤ) = x ^ 2 + y ^ 2 + (z : ℤ) ^ 2 ∧ ∃ t : ℤ, x + 2 * y + 3 * z = t ^ 2 ∨ x + 2 * y + 3 * z = 2 * t ^ 2 :=
  by omega
private theorem exists_818 (hr : 818 % 8 = 2 ∨ 818 % 8 = 6) : ∃ (x y : ℤ) (z : ℕ), (818 : ℤ) = x ^ 2 + y ^ 2 + (z : ℤ) ^ 2 ∧ ∃ t : ℤ, x + 2 * y + 3 * z = t ^ 2 ∨ x + 2 * y + 3 * z = 2 * t ^ 2 :=
  ⟨(-27 : ℤ), 8, 5, by norm_num, (-2 : ℤ), Or.inl (by norm_num)⟩
private theorem exists_819 (hr : 819 % 8 = 2 ∨ 819 % 8 = 6) : ∃ (x y : ℤ) (z : ℕ), (819 : ℤ) = x ^ 2 + y ^ 2 + (z : ℤ) ^ 2 ∧ ∃ t : ℤ, x + 2 * y + 3 * z = t ^ 2 ∨ x + 2 * y + 3 * z = 2 * t ^ 2 :=
  by omega
private theorem exists_820 (hr : 820 % 8 = 2 ∨ 820 % 8 = 6) : ∃ (x y : ℤ) (z : ℕ), (820 : ℤ) = x ^ 2 + y ^ 2 + (z : ℤ) ^ 2 ∧ ∃ t : ℤ, x + 2 * y + 3 * z = t ^ 2 ∨ x + 2 * y + 3 * z = 2 * t ^ 2 :=
  by omega
private theorem exists_821 (hr : 821 % 8 = 2 ∨ 821 % 8 = 6) : ∃ (x y : ℤ) (z : ℕ), (821 : ℤ) = x ^ 2 + y ^ 2 + (z : ℤ) ^ 2 ∧ ∃ t : ℤ, x + 2 * y + 3 * z = t ^ 2 ∨ x + 2 * y + 3 * z = 2 * t ^ 2 :=
  by omega
private theorem exists_822 (hr : 822 % 8 = 2 ∨ 822 % 8 = 6) : ∃ (x y : ℤ) (z : ℕ), (822 : ℤ) = x ^ 2 + y ^ 2 + (z : ℤ) ^ 2 ∧ ∃ t : ℤ, x + 2 * y + 3 * z = t ^ 2 ∨ x + 2 * y + 3 * z = 2 * t ^ 2 :=
  ⟨25, (-14 : ℤ), 1, by norm_num, 0, Or.inl (by norm_num)⟩
private theorem exists_823 (hr : 823 % 8 = 2 ∨ 823 % 8 = 6) : ∃ (x y : ℤ) (z : ℕ), (823 : ℤ) = x ^ 2 + y ^ 2 + (z : ℤ) ^ 2 ∧ ∃ t : ℤ, x + 2 * y + 3 * z = t ^ 2 ∨ x + 2 * y + 3 * z = 2 * t ^ 2 :=
  by omega
private theorem exists_824 (hr : 824 % 8 = 2 ∨ 824 % 8 = 6) : ∃ (x y : ℤ) (z : ℕ), (824 : ℤ) = x ^ 2 + y ^ 2 + (z : ℤ) ^ 2 ∧ ∃ t : ℤ, x + 2 * y + 3 * z = t ^ 2 ∨ x + 2 * y + 3 * z = 2 * t ^ 2 :=
  by omega
private theorem exists_825 (hr : 825 % 8 = 2 ∨ 825 % 8 = 6) : ∃ (x y : ℤ) (z : ℕ), (825 : ℤ) = x ^ 2 + y ^ 2 + (z : ℤ) ^ 2 ∧ ∃ t : ℤ, x + 2 * y + 3 * z = t ^ 2 ∨ x + 2 * y + 3 * z = 2 * t ^ 2 :=
  by omega
private theorem exists_826 (hr : 826 % 8 = 2 ∨ 826 % 8 = 6) : ∃ (x y : ℤ) (z : ℕ), (826 : ℤ) = x ^ 2 + y ^ 2 + (z : ℤ) ^ 2 ∧ ∃ t : ℤ, x + 2 * y + 3 * z = t ^ 2 ∨ x + 2 * y + 3 * z = 2 * t ^ 2 :=
  ⟨24, (-15 : ℤ), 5, by norm_num, (-3 : ℤ), Or.inl (by norm_num)⟩
private theorem exists_827 (hr : 827 % 8 = 2 ∨ 827 % 8 = 6) : ∃ (x y : ℤ) (z : ℕ), (827 : ℤ) = x ^ 2 + y ^ 2 + (z : ℤ) ^ 2 ∧ ∃ t : ℤ, x + 2 * y + 3 * z = t ^ 2 ∨ x + 2 * y + 3 * z = 2 * t ^ 2 :=
  by omega
private theorem exists_828 (hr : 828 % 8 = 2 ∨ 828 % 8 = 6) : ∃ (x y : ℤ) (z : ℕ), (828 : ℤ) = x ^ 2 + y ^ 2 + (z : ℤ) ^ 2 ∧ ∃ t : ℤ, x + 2 * y + 3 * z = t ^ 2 ∨ x + 2 * y + 3 * z = 2 * t ^ 2 :=
  by omega
private theorem exists_829 (hr : 829 % 8 = 2 ∨ 829 % 8 = 6) : ∃ (x y : ℤ) (z : ℕ), (829 : ℤ) = x ^ 2 + y ^ 2 + (z : ℤ) ^ 2 ∧ ∃ t : ℤ, x + 2 * y + 3 * z = t ^ 2 ∨ x + 2 * y + 3 * z = 2 * t ^ 2 :=
  by omega
private theorem exists_830 (hr : 830 % 8 = 2 ∨ 830 % 8 = 6) : ∃ (x y : ℤ) (z : ℕ), (830 : ℤ) = x ^ 2 + y ^ 2 + (z : ℤ) ^ 2 ∧ ∃ t : ℤ, x + 2 * y + 3 * z = t ^ 2 ∨ x + 2 * y + 3 * z = 2 * t ^ 2 :=
  ⟨27, 10, 1, by norm_num, (-5 : ℤ), Or.inr (by norm_num)⟩
private theorem exists_831 (hr : 831 % 8 = 2 ∨ 831 % 8 = 6) : ∃ (x y : ℤ) (z : ℕ), (831 : ℤ) = x ^ 2 + y ^ 2 + (z : ℤ) ^ 2 ∧ ∃ t : ℤ, x + 2 * y + 3 * z = t ^ 2 ∨ x + 2 * y + 3 * z = 2 * t ^ 2 :=
  by omega
private theorem exists_832 (hr : 832 % 8 = 2 ∨ 832 % 8 = 6) : ∃ (x y : ℤ) (z : ℕ), (832 : ℤ) = x ^ 2 + y ^ 2 + (z : ℤ) ^ 2 ∧ ∃ t : ℤ, x + 2 * y + 3 * z = t ^ 2 ∨ x + 2 * y + 3 * z = 2 * t ^ 2 :=
  by omega
private theorem exists_833 (hr : 833 % 8 = 2 ∨ 833 % 8 = 6) : ∃ (x y : ℤ) (z : ℕ), (833 : ℤ) = x ^ 2 + y ^ 2 + (z : ℤ) ^ 2 ∧ ∃ t : ℤ, x + 2 * y + 3 * z = t ^ 2 ∨ x + 2 * y + 3 * z = 2 * t ^ 2 :=
  by omega
private theorem exists_834 (hr : 834 % 8 = 2 ∨ 834 % 8 = 6) : ∃ (x y : ℤ) (z : ℕ), (834 : ℤ) = x ^ 2 + y ^ 2 + (z : ℤ) ^ 2 ∧ ∃ t : ℤ, x + 2 * y + 3 * z = t ^ 2 ∨ x + 2 * y + 3 * z = 2 * t ^ 2 :=
  ⟨23, (-17 : ℤ), 4, by norm_num, (-1 : ℤ), Or.inl (by norm_num)⟩
private theorem exists_835 (hr : 835 % 8 = 2 ∨ 835 % 8 = 6) : ∃ (x y : ℤ) (z : ℕ), (835 : ℤ) = x ^ 2 + y ^ 2 + (z : ℤ) ^ 2 ∧ ∃ t : ℤ, x + 2 * y + 3 * z = t ^ 2 ∨ x + 2 * y + 3 * z = 2 * t ^ 2 :=
  by omega
private theorem exists_836 (hr : 836 % 8 = 2 ∨ 836 % 8 = 6) : ∃ (x y : ℤ) (z : ℕ), (836 : ℤ) = x ^ 2 + y ^ 2 + (z : ℤ) ^ 2 ∧ ∃ t : ℤ, x + 2 * y + 3 * z = t ^ 2 ∨ x + 2 * y + 3 * z = 2 * t ^ 2 :=
  by omega
private theorem exists_837 (hr : 837 % 8 = 2 ∨ 837 % 8 = 6) : ∃ (x y : ℤ) (z : ℕ), (837 : ℤ) = x ^ 2 + y ^ 2 + (z : ℤ) ^ 2 ∧ ∃ t : ℤ, x + 2 * y + 3 * z = t ^ 2 ∨ x + 2 * y + 3 * z = 2 * t ^ 2 :=
  by omega
private theorem exists_838 (hr : 838 % 8 = 2 ∨ 838 % 8 = 6) : ∃ (x y : ℤ) (z : ℕ), (838 : ℤ) = x ^ 2 + y ^ 2 + (z : ℤ) ^ 2 ∧ ∃ t : ℤ, x + 2 * y + 3 * z = t ^ 2 ∨ x + 2 * y + 3 * z = 2 * t ^ 2 :=
  ⟨(-27 : ℤ), 10, 3, by norm_num, (-1 : ℤ), Or.inr (by norm_num)⟩
private theorem exists_839 (hr : 839 % 8 = 2 ∨ 839 % 8 = 6) : ∃ (x y : ℤ) (z : ℕ), (839 : ℤ) = x ^ 2 + y ^ 2 + (z : ℤ) ^ 2 ∧ ∃ t : ℤ, x + 2 * y + 3 * z = t ^ 2 ∨ x + 2 * y + 3 * z = 2 * t ^ 2 :=
  by omega
private theorem exists_840 (hr : 840 % 8 = 2 ∨ 840 % 8 = 6) : ∃ (x y : ℤ) (z : ℕ), (840 : ℤ) = x ^ 2 + y ^ 2 + (z : ℤ) ^ 2 ∧ ∃ t : ℤ, x + 2 * y + 3 * z = t ^ 2 ∨ x + 2 * y + 3 * z = 2 * t ^ 2 :=
  by omega
private theorem exists_841 (hr : 841 % 8 = 2 ∨ 841 % 8 = 6) : ∃ (x y : ℤ) (z : ℕ), (841 : ℤ) = x ^ 2 + y ^ 2 + (z : ℤ) ^ 2 ∧ ∃ t : ℤ, x + 2 * y + 3 * z = t ^ 2 ∨ x + 2 * y + 3 * z = 2 * t ^ 2 :=
  by omega
private theorem exists_842 (hr : 842 % 8 = 2 ∨ 842 % 8 = 6) : ∃ (x y : ℤ) (z : ℕ), (842 : ℤ) = x ^ 2 + y ^ 2 + (z : ℤ) ^ 2 ∧ ∃ t : ℤ, x + 2 * y + 3 * z = t ^ 2 ∨ x + 2 * y + 3 * z = 2 * t ^ 2 :=
  ⟨(-20 : ℤ), 21, 1, by norm_num, (-5 : ℤ), Or.inl (by norm_num)⟩
private theorem exists_843 (hr : 843 % 8 = 2 ∨ 843 % 8 = 6) : ∃ (x y : ℤ) (z : ℕ), (843 : ℤ) = x ^ 2 + y ^ 2 + (z : ℤ) ^ 2 ∧ ∃ t : ℤ, x + 2 * y + 3 * z = t ^ 2 ∨ x + 2 * y + 3 * z = 2 * t ^ 2 :=
  by omega
private theorem exists_844 (hr : 844 % 8 = 2 ∨ 844 % 8 = 6) : ∃ (x y : ℤ) (z : ℕ), (844 : ℤ) = x ^ 2 + y ^ 2 + (z : ℤ) ^ 2 ∧ ∃ t : ℤ, x + 2 * y + 3 * z = t ^ 2 ∨ x + 2 * y + 3 * z = 2 * t ^ 2 :=
  by omega
private theorem exists_845 (hr : 845 % 8 = 2 ∨ 845 % 8 = 6) : ∃ (x y : ℤ) (z : ℕ), (845 : ℤ) = x ^ 2 + y ^ 2 + (z : ℤ) ^ 2 ∧ ∃ t : ℤ, x + 2 * y + 3 * z = t ^ 2 ∨ x + 2 * y + 3 * z = 2 * t ^ 2 :=
  by omega
private theorem exists_846 (hr : 846 % 8 = 2 ∨ 846 % 8 = 6) : ∃ (x y : ℤ) (z : ℕ), (846 : ℤ) = x ^ 2 + y ^ 2 + (z : ℤ) ^ 2 ∧ ∃ t : ℤ, x + 2 * y + 3 * z = t ^ 2 ∨ x + 2 * y + 3 * z = 2 * t ^ 2 :=
  ⟨29, 2, 1, by norm_num, (-6 : ℤ), Or.inl (by norm_num)⟩
private theorem exists_847 (hr : 847 % 8 = 2 ∨ 847 % 8 = 6) : ∃ (x y : ℤ) (z : ℕ), (847 : ℤ) = x ^ 2 + y ^ 2 + (z : ℤ) ^ 2 ∧ ∃ t : ℤ, x + 2 * y + 3 * z = t ^ 2 ∨ x + 2 * y + 3 * z = 2 * t ^ 2 :=
  by omega
private theorem exists_848 (hr : 848 % 8 = 2 ∨ 848 % 8 = 6) : ∃ (x y : ℤ) (z : ℕ), (848 : ℤ) = x ^ 2 + y ^ 2 + (z : ℤ) ^ 2 ∧ ∃ t : ℤ, x + 2 * y + 3 * z = t ^ 2 ∨ x + 2 * y + 3 * z = 2 * t ^ 2 :=
  by omega
private theorem exists_849 (hr : 849 % 8 = 2 ∨ 849 % 8 = 6) : ∃ (x y : ℤ) (z : ℕ), (849 : ℤ) = x ^ 2 + y ^ 2 + (z : ℤ) ^ 2 ∧ ∃ t : ℤ, x + 2 * y + 3 * z = t ^ 2 ∨ x + 2 * y + 3 * z = 2 * t ^ 2 :=
  by omega
private theorem exists_850 (hr : 850 % 8 = 2 ∨ 850 % 8 = 6) : ∃ (x y : ℤ) (z : ℕ), (850 : ℤ) = x ^ 2 + y ^ 2 + (z : ℤ) ^ 2 ∧ ∃ t : ℤ, x + 2 * y + 3 * z = t ^ 2 ∨ x + 2 * y + 3 * z = 2 * t ^ 2 :=
  ⟨27, 11, 0, by norm_num, (-7 : ℤ), Or.inl (by norm_num)⟩
private theorem exists_851 (hr : 851 % 8 = 2 ∨ 851 % 8 = 6) : ∃ (x y : ℤ) (z : ℕ), (851 : ℤ) = x ^ 2 + y ^ 2 + (z : ℤ) ^ 2 ∧ ∃ t : ℤ, x + 2 * y + 3 * z = t ^ 2 ∨ x + 2 * y + 3 * z = 2 * t ^ 2 :=
  by omega
private theorem exists_852 (hr : 852 % 8 = 2 ∨ 852 % 8 = 6) : ∃ (x y : ℤ) (z : ℕ), (852 : ℤ) = x ^ 2 + y ^ 2 + (z : ℤ) ^ 2 ∧ ∃ t : ℤ, x + 2 * y + 3 * z = t ^ 2 ∨ x + 2 * y + 3 * z = 2 * t ^ 2 :=
  by omega
private theorem exists_853 (hr : 853 % 8 = 2 ∨ 853 % 8 = 6) : ∃ (x y : ℤ) (z : ℕ), (853 : ℤ) = x ^ 2 + y ^ 2 + (z : ℤ) ^ 2 ∧ ∃ t : ℤ, x + 2 * y + 3 * z = t ^ 2 ∨ x + 2 * y + 3 * z = 2 * t ^ 2 :=
  by omega
private theorem exists_854 (hr : 854 % 8 = 2 ∨ 854 % 8 = 6) : ∃ (x y : ℤ) (z : ℕ), (854 : ℤ) = x ^ 2 + y ^ 2 + (z : ℤ) ^ 2 ∧ ∃ t : ℤ, x + 2 * y + 3 * z = t ^ 2 ∨ x + 2 * y + 3 * z = 2 * t ^ 2 :=
  ⟨(-23 : ℤ), 18, 1, by norm_num, (-4 : ℤ), Or.inl (by norm_num)⟩
private theorem exists_855 (hr : 855 % 8 = 2 ∨ 855 % 8 = 6) : ∃ (x y : ℤ) (z : ℕ), (855 : ℤ) = x ^ 2 + y ^ 2 + (z : ℤ) ^ 2 ∧ ∃ t : ℤ, x + 2 * y + 3 * z = t ^ 2 ∨ x + 2 * y + 3 * z = 2 * t ^ 2 :=
  by omega
private theorem exists_856 (hr : 856 % 8 = 2 ∨ 856 % 8 = 6) : ∃ (x y : ℤ) (z : ℕ), (856 : ℤ) = x ^ 2 + y ^ 2 + (z : ℤ) ^ 2 ∧ ∃ t : ℤ, x + 2 * y + 3 * z = t ^ 2 ∨ x + 2 * y + 3 * z = 2 * t ^ 2 :=
  by omega
private theorem exists_857 (hr : 857 % 8 = 2 ∨ 857 % 8 = 6) : ∃ (x y : ℤ) (z : ℕ), (857 : ℤ) = x ^ 2 + y ^ 2 + (z : ℤ) ^ 2 ∧ ∃ t : ℤ, x + 2 * y + 3 * z = t ^ 2 ∨ x + 2 * y + 3 * z = 2 * t ^ 2 :=
  by omega
private theorem exists_858 (hr : 858 % 8 = 2 ∨ 858 % 8 = 6) : ∃ (x y : ℤ) (z : ℕ), (858 : ℤ) = x ^ 2 + y ^ 2 + (z : ℤ) ^ 2 ∧ ∃ t : ℤ, x + 2 * y + 3 * z = t ^ 2 ∨ x + 2 * y + 3 * z = 2 * t ^ 2 :=
  ⟨(-28 : ℤ), 7, 5, by norm_num, (-1 : ℤ), Or.inl (by norm_num)⟩
private theorem exists_859 (hr : 859 % 8 = 2 ∨ 859 % 8 = 6) : ∃ (x y : ℤ) (z : ℕ), (859 : ℤ) = x ^ 2 + y ^ 2 + (z : ℤ) ^ 2 ∧ ∃ t : ℤ, x + 2 * y + 3 * z = t ^ 2 ∨ x + 2 * y + 3 * z = 2 * t ^ 2 :=
  by omega
private theorem exists_860 (hr : 860 % 8 = 2 ∨ 860 % 8 = 6) : ∃ (x y : ℤ) (z : ℕ), (860 : ℤ) = x ^ 2 + y ^ 2 + (z : ℤ) ^ 2 ∧ ∃ t : ℤ, x + 2 * y + 3 * z = t ^ 2 ∨ x + 2 * y + 3 * z = 2 * t ^ 2 :=
  by omega
private theorem exists_861 (hr : 861 % 8 = 2 ∨ 861 % 8 = 6) : ∃ (x y : ℤ) (z : ℕ), (861 : ℤ) = x ^ 2 + y ^ 2 + (z : ℤ) ^ 2 ∧ ∃ t : ℤ, x + 2 * y + 3 * z = t ^ 2 ∨ x + 2 * y + 3 * z = 2 * t ^ 2 :=
  by omega
private theorem exists_862 (hr : 862 % 8 = 2 ∨ 862 % 8 = 6) : ∃ (x y : ℤ) (z : ℕ), (862 : ℤ) = x ^ 2 + y ^ 2 + (z : ℤ) ^ 2 ∧ ∃ t : ℤ, x + 2 * y + 3 * z = t ^ 2 ∨ x + 2 * y + 3 * z = 2 * t ^ 2 :=
  ⟨(-23 : ℤ), (-3 : ℤ), 18, by norm_num, (-5 : ℤ), Or.inl (by norm_num)⟩
private theorem exists_863 (hr : 863 % 8 = 2 ∨ 863 % 8 = 6) : ∃ (x y : ℤ) (z : ℕ), (863 : ℤ) = x ^ 2 + y ^ 2 + (z : ℤ) ^ 2 ∧ ∃ t : ℤ, x + 2 * y + 3 * z = t ^ 2 ∨ x + 2 * y + 3 * z = 2 * t ^ 2 :=
  by omega
private theorem exists_864 (hr : 864 % 8 = 2 ∨ 864 % 8 = 6) : ∃ (x y : ℤ) (z : ℕ), (864 : ℤ) = x ^ 2 + y ^ 2 + (z : ℤ) ^ 2 ∧ ∃ t : ℤ, x + 2 * y + 3 * z = t ^ 2 ∨ x + 2 * y + 3 * z = 2 * t ^ 2 :=
  by omega
private theorem exists_865 (hr : 865 % 8 = 2 ∨ 865 % 8 = 6) : ∃ (x y : ℤ) (z : ℕ), (865 : ℤ) = x ^ 2 + y ^ 2 + (z : ℤ) ^ 2 ∧ ∃ t : ℤ, x + 2 * y + 3 * z = t ^ 2 ∨ x + 2 * y + 3 * z = 2 * t ^ 2 :=
  by omega
private theorem exists_866 (hr : 866 % 8 = 2 ∨ 866 % 8 = 6) : ∃ (x y : ℤ) (z : ℕ), (866 : ℤ) = x ^ 2 + y ^ 2 + (z : ℤ) ^ 2 ∧ ∃ t : ℤ, x + 2 * y + 3 * z = t ^ 2 ∨ x + 2 * y + 3 * z = 2 * t ^ 2 :=
  ⟨(-9 : ℤ), 28, 1, by norm_num, (-5 : ℤ), Or.inr (by norm_num)⟩
private theorem exists_867 (hr : 867 % 8 = 2 ∨ 867 % 8 = 6) : ∃ (x y : ℤ) (z : ℕ), (867 : ℤ) = x ^ 2 + y ^ 2 + (z : ℤ) ^ 2 ∧ ∃ t : ℤ, x + 2 * y + 3 * z = t ^ 2 ∨ x + 2 * y + 3 * z = 2 * t ^ 2 :=
  by omega
private theorem exists_868 (hr : 868 % 8 = 2 ∨ 868 % 8 = 6) : ∃ (x y : ℤ) (z : ℕ), (868 : ℤ) = x ^ 2 + y ^ 2 + (z : ℤ) ^ 2 ∧ ∃ t : ℤ, x + 2 * y + 3 * z = t ^ 2 ∨ x + 2 * y + 3 * z = 2 * t ^ 2 :=
  by omega
private theorem exists_869 (hr : 869 % 8 = 2 ∨ 869 % 8 = 6) : ∃ (x y : ℤ) (z : ℕ), (869 : ℤ) = x ^ 2 + y ^ 2 + (z : ℤ) ^ 2 ∧ ∃ t : ℤ, x + 2 * y + 3 * z = t ^ 2 ∨ x + 2 * y + 3 * z = 2 * t ^ 2 :=
  by omega
private theorem exists_870 (hr : 870 % 8 = 2 ∨ 870 % 8 = 6) : ∃ (x y : ℤ) (z : ℕ), (870 : ℤ) = x ^ 2 + y ^ 2 + (z : ℤ) ^ 2 ∧ ∃ t : ℤ, x + 2 * y + 3 * z = t ^ 2 ∨ x + 2 * y + 3 * z = 2 * t ^ 2 :=
  ⟨29, (-5 : ℤ), 2, by norm_num, (-5 : ℤ), Or.inl (by norm_num)⟩
private theorem exists_871 (hr : 871 % 8 = 2 ∨ 871 % 8 = 6) : ∃ (x y : ℤ) (z : ℕ), (871 : ℤ) = x ^ 2 + y ^ 2 + (z : ℤ) ^ 2 ∧ ∃ t : ℤ, x + 2 * y + 3 * z = t ^ 2 ∨ x + 2 * y + 3 * z = 2 * t ^ 2 :=
  by omega
private theorem exists_872 (hr : 872 % 8 = 2 ∨ 872 % 8 = 6) : ∃ (x y : ℤ) (z : ℕ), (872 : ℤ) = x ^ 2 + y ^ 2 + (z : ℤ) ^ 2 ∧ ∃ t : ℤ, x + 2 * y + 3 * z = t ^ 2 ∨ x + 2 * y + 3 * z = 2 * t ^ 2 :=
  by omega
private theorem exists_873 (hr : 873 % 8 = 2 ∨ 873 % 8 = 6) : ∃ (x y : ℤ) (z : ℕ), (873 : ℤ) = x ^ 2 + y ^ 2 + (z : ℤ) ^ 2 ∧ ∃ t : ℤ, x + 2 * y + 3 * z = t ^ 2 ∨ x + 2 * y + 3 * z = 2 * t ^ 2 :=
  by omega
private theorem exists_874 (hr : 874 % 8 = 2 ∨ 874 % 8 = 6) : ∃ (x y : ℤ) (z : ℕ), (874 : ℤ) = x ^ 2 + y ^ 2 + (z : ℤ) ^ 2 ∧ ∃ t : ℤ, x + 2 * y + 3 * z = t ^ 2 ∨ x + 2 * y + 3 * z = 2 * t ^ 2 :=
  ⟨(-27 : ℤ), 12, 1, by norm_num, 0, Or.inl (by norm_num)⟩
private theorem exists_875 (hr : 875 % 8 = 2 ∨ 875 % 8 = 6) : ∃ (x y : ℤ) (z : ℕ), (875 : ℤ) = x ^ 2 + y ^ 2 + (z : ℤ) ^ 2 ∧ ∃ t : ℤ, x + 2 * y + 3 * z = t ^ 2 ∨ x + 2 * y + 3 * z = 2 * t ^ 2 :=
  by omega
private theorem exists_876 (hr : 876 % 8 = 2 ∨ 876 % 8 = 6) : ∃ (x y : ℤ) (z : ℕ), (876 : ℤ) = x ^ 2 + y ^ 2 + (z : ℤ) ^ 2 ∧ ∃ t : ℤ, x + 2 * y + 3 * z = t ^ 2 ∨ x + 2 * y + 3 * z = 2 * t ^ 2 :=
  by omega
private theorem exists_877 (hr : 877 % 8 = 2 ∨ 877 % 8 = 6) : ∃ (x y : ℤ) (z : ℕ), (877 : ℤ) = x ^ 2 + y ^ 2 + (z : ℤ) ^ 2 ∧ ∃ t : ℤ, x + 2 * y + 3 * z = t ^ 2 ∨ x + 2 * y + 3 * z = 2 * t ^ 2 :=
  by omega
private theorem exists_878 (hr : 878 % 8 = 2 ∨ 878 % 8 = 6) : ∃ (x y : ℤ) (z : ℕ), (878 : ℤ) = x ^ 2 + y ^ 2 + (z : ℤ) ^ 2 ∧ ∃ t : ℤ, x + 2 * y + 3 * z = t ^ 2 ∨ x + 2 * y + 3 * z = 2 * t ^ 2 :=
  ⟨23, (-18 : ℤ), 5, by norm_num, (-1 : ℤ), Or.inr (by norm_num)⟩
private theorem exists_879 (hr : 879 % 8 = 2 ∨ 879 % 8 = 6) : ∃ (x y : ℤ) (z : ℕ), (879 : ℤ) = x ^ 2 + y ^ 2 + (z : ℤ) ^ 2 ∧ ∃ t : ℤ, x + 2 * y + 3 * z = t ^ 2 ∨ x + 2 * y + 3 * z = 2 * t ^ 2 :=
  by omega
private theorem exists_880 (hr : 880 % 8 = 2 ∨ 880 % 8 = 6) : ∃ (x y : ℤ) (z : ℕ), (880 : ℤ) = x ^ 2 + y ^ 2 + (z : ℤ) ^ 2 ∧ ∃ t : ℤ, x + 2 * y + 3 * z = t ^ 2 ∨ x + 2 * y + 3 * z = 2 * t ^ 2 :=
  by omega
private theorem exists_881 (hr : 881 % 8 = 2 ∨ 881 % 8 = 6) : ∃ (x y : ℤ) (z : ℕ), (881 : ℤ) = x ^ 2 + y ^ 2 + (z : ℤ) ^ 2 ∧ ∃ t : ℤ, x + 2 * y + 3 * z = t ^ 2 ∨ x + 2 * y + 3 * z = 2 * t ^ 2 :=
  by omega
private theorem exists_882 (hr : 882 % 8 = 2 ∨ 882 % 8 = 6) : ∃ (x y : ℤ) (z : ℕ), (882 : ℤ) = x ^ 2 + y ^ 2 + (z : ℤ) ^ 2 ∧ ∃ t : ℤ, x + 2 * y + 3 * z = t ^ 2 ∨ x + 2 * y + 3 * z = 2 * t ^ 2 :=
  ⟨29, (-4 : ℤ), 5, by norm_num, (-6 : ℤ), Or.inl (by norm_num)⟩
private theorem exists_883 (hr : 883 % 8 = 2 ∨ 883 % 8 = 6) : ∃ (x y : ℤ) (z : ℕ), (883 : ℤ) = x ^ 2 + y ^ 2 + (z : ℤ) ^ 2 ∧ ∃ t : ℤ, x + 2 * y + 3 * z = t ^ 2 ∨ x + 2 * y + 3 * z = 2 * t ^ 2 :=
  by omega
private theorem exists_884 (hr : 884 % 8 = 2 ∨ 884 % 8 = 6) : ∃ (x y : ℤ) (z : ℕ), (884 : ℤ) = x ^ 2 + y ^ 2 + (z : ℤ) ^ 2 ∧ ∃ t : ℤ, x + 2 * y + 3 * z = t ^ 2 ∨ x + 2 * y + 3 * z = 2 * t ^ 2 :=
  by omega
private theorem exists_885 (hr : 885 % 8 = 2 ∨ 885 % 8 = 6) : ∃ (x y : ℤ) (z : ℕ), (885 : ℤ) = x ^ 2 + y ^ 2 + (z : ℤ) ^ 2 ∧ ∃ t : ℤ, x + 2 * y + 3 * z = t ^ 2 ∨ x + 2 * y + 3 * z = 2 * t ^ 2 :=
  by omega
private theorem exists_886 (hr : 886 % 8 = 2 ∨ 886 % 8 = 6) : ∃ (x y : ℤ) (z : ℕ), (886 : ℤ) = x ^ 2 + y ^ 2 + (z : ℤ) ^ 2 ∧ ∃ t : ℤ, x + 2 * y + 3 * z = t ^ 2 ∨ x + 2 * y + 3 * z = 2 * t ^ 2 :=
  ⟨29, 6, 3, by norm_num, (-5 : ℤ), Or.inr (by norm_num)⟩
private theorem exists_887 (hr : 887 % 8 = 2 ∨ 887 % 8 = 6) : ∃ (x y : ℤ) (z : ℕ), (887 : ℤ) = x ^ 2 + y ^ 2 + (z : ℤ) ^ 2 ∧ ∃ t : ℤ, x + 2 * y + 3 * z = t ^ 2 ∨ x + 2 * y + 3 * z = 2 * t ^ 2 :=
  by omega
private theorem exists_888 (hr : 888 % 8 = 2 ∨ 888 % 8 = 6) : ∃ (x y : ℤ) (z : ℕ), (888 : ℤ) = x ^ 2 + y ^ 2 + (z : ℤ) ^ 2 ∧ ∃ t : ℤ, x + 2 * y + 3 * z = t ^ 2 ∨ x + 2 * y + 3 * z = 2 * t ^ 2 :=
  by omega
private theorem exists_889 (hr : 889 % 8 = 2 ∨ 889 % 8 = 6) : ∃ (x y : ℤ) (z : ℕ), (889 : ℤ) = x ^ 2 + y ^ 2 + (z : ℤ) ^ 2 ∧ ∃ t : ℤ, x + 2 * y + 3 * z = t ^ 2 ∨ x + 2 * y + 3 * z = 2 * t ^ 2 :=
  by omega
private theorem exists_890 (hr : 890 % 8 = 2 ∨ 890 % 8 = 6) : ∃ (x y : ℤ) (z : ℕ), (890 : ℤ) = x ^ 2 + y ^ 2 + (z : ℤ) ^ 2 ∧ ∃ t : ℤ, x + 2 * y + 3 * z = t ^ 2 ∨ x + 2 * y + 3 * z = 2 * t ^ 2 :=
  ⟨(-25 : ℤ), 16, 3, by norm_num, (-4 : ℤ), Or.inl (by norm_num)⟩
private theorem exists_891 (hr : 891 % 8 = 2 ∨ 891 % 8 = 6) : ∃ (x y : ℤ) (z : ℕ), (891 : ℤ) = x ^ 2 + y ^ 2 + (z : ℤ) ^ 2 ∧ ∃ t : ℤ, x + 2 * y + 3 * z = t ^ 2 ∨ x + 2 * y + 3 * z = 2 * t ^ 2 :=
  by omega
private theorem exists_892 (hr : 892 % 8 = 2 ∨ 892 % 8 = 6) : ∃ (x y : ℤ) (z : ℕ), (892 : ℤ) = x ^ 2 + y ^ 2 + (z : ℤ) ^ 2 ∧ ∃ t : ℤ, x + 2 * y + 3 * z = t ^ 2 ∨ x + 2 * y + 3 * z = 2 * t ^ 2 :=
  by omega
private theorem exists_893 (hr : 893 % 8 = 2 ∨ 893 % 8 = 6) : ∃ (x y : ℤ) (z : ℕ), (893 : ℤ) = x ^ 2 + y ^ 2 + (z : ℤ) ^ 2 ∧ ∃ t : ℤ, x + 2 * y + 3 * z = t ^ 2 ∨ x + 2 * y + 3 * z = 2 * t ^ 2 :=
  by omega
private theorem exists_894 (hr : 894 % 8 = 2 ∨ 894 % 8 = 6) : ∃ (x y : ℤ) (z : ℕ), (894 : ℤ) = x ^ 2 + y ^ 2 + (z : ℤ) ^ 2 ∧ ∃ t : ℤ, x + 2 * y + 3 * z = t ^ 2 ∨ x + 2 * y + 3 * z = 2 * t ^ 2 :=
  ⟨29, 7, 2, by norm_num, (-7 : ℤ), Or.inl (by norm_num)⟩
private theorem exists_895 (hr : 895 % 8 = 2 ∨ 895 % 8 = 6) : ∃ (x y : ℤ) (z : ℕ), (895 : ℤ) = x ^ 2 + y ^ 2 + (z : ℤ) ^ 2 ∧ ∃ t : ℤ, x + 2 * y + 3 * z = t ^ 2 ∨ x + 2 * y + 3 * z = 2 * t ^ 2 :=
  by omega
private theorem exists_896 (hr : 896 % 8 = 2 ∨ 896 % 8 = 6) : ∃ (x y : ℤ) (z : ℕ), (896 : ℤ) = x ^ 2 + y ^ 2 + (z : ℤ) ^ 2 ∧ ∃ t : ℤ, x + 2 * y + 3 * z = t ^ 2 ∨ x + 2 * y + 3 * z = 2 * t ^ 2 :=
  by omega
private theorem exists_897 (hr : 897 % 8 = 2 ∨ 897 % 8 = 6) : ∃ (x y : ℤ) (z : ℕ), (897 : ℤ) = x ^ 2 + y ^ 2 + (z : ℤ) ^ 2 ∧ ∃ t : ℤ, x + 2 * y + 3 * z = t ^ 2 ∨ x + 2 * y + 3 * z = 2 * t ^ 2 :=
  by omega
private theorem exists_898 (hr : 898 % 8 = 2 ∨ 898 % 8 = 6) : ∃ (x y : ℤ) (z : ℕ), (898 : ℤ) = x ^ 2 + y ^ 2 + (z : ℤ) ^ 2 ∧ ∃ t : ℤ, x + 2 * y + 3 * z = t ^ 2 ∨ x + 2 * y + 3 * z = 2 * t ^ 2 :=
  ⟨27, (-13 : ℤ), 0, by norm_num, (-1 : ℤ), Or.inl (by norm_num)⟩
private theorem exists_899 (hr : 899 % 8 = 2 ∨ 899 % 8 = 6) : ∃ (x y : ℤ) (z : ℕ), (899 : ℤ) = x ^ 2 + y ^ 2 + (z : ℤ) ^ 2 ∧ ∃ t : ℤ, x + 2 * y + 3 * z = t ^ 2 ∨ x + 2 * y + 3 * z = 2 * t ^ 2 :=
  by omega
private theorem exists_900 (hr : 900 % 8 = 2 ∨ 900 % 8 = 6) : ∃ (x y : ℤ) (z : ℕ), (900 : ℤ) = x ^ 2 + y ^ 2 + (z : ℤ) ^ 2 ∧ ∃ t : ℤ, x + 2 * y + 3 * z = t ^ 2 ∨ x + 2 * y + 3 * z = 2 * t ^ 2 :=
  by omega
private theorem exists_901 (hr : 901 % 8 = 2 ∨ 901 % 8 = 6) : ∃ (x y : ℤ) (z : ℕ), (901 : ℤ) = x ^ 2 + y ^ 2 + (z : ℤ) ^ 2 ∧ ∃ t : ℤ, x + 2 * y + 3 * z = t ^ 2 ∨ x + 2 * y + 3 * z = 2 * t ^ 2 :=
  by omega
private theorem exists_902 (hr : 902 % 8 = 2 ∨ 902 % 8 = 6) : ∃ (x y : ℤ) (z : ℕ), (902 : ℤ) = x ^ 2 + y ^ 2 + (z : ℤ) ^ 2 ∧ ∃ t : ℤ, x + 2 * y + 3 * z = t ^ 2 ∨ x + 2 * y + 3 * z = 2 * t ^ 2 :=
  ⟨1, 30, 1, by norm_num, (-8 : ℤ), Or.inl (by norm_num)⟩
private theorem exists_903 (hr : 903 % 8 = 2 ∨ 903 % 8 = 6) : ∃ (x y : ℤ) (z : ℕ), (903 : ℤ) = x ^ 2 + y ^ 2 + (z : ℤ) ^ 2 ∧ ∃ t : ℤ, x + 2 * y + 3 * z = t ^ 2 ∨ x + 2 * y + 3 * z = 2 * t ^ 2 :=
  by omega
private theorem exists_904 (hr : 904 % 8 = 2 ∨ 904 % 8 = 6) : ∃ (x y : ℤ) (z : ℕ), (904 : ℤ) = x ^ 2 + y ^ 2 + (z : ℤ) ^ 2 ∧ ∃ t : ℤ, x + 2 * y + 3 * z = t ^ 2 ∨ x + 2 * y + 3 * z = 2 * t ^ 2 :=
  by omega
private theorem exists_905 (hr : 905 % 8 = 2 ∨ 905 % 8 = 6) : ∃ (x y : ℤ) (z : ℕ), (905 : ℤ) = x ^ 2 + y ^ 2 + (z : ℤ) ^ 2 ∧ ∃ t : ℤ, x + 2 * y + 3 * z = t ^ 2 ∨ x + 2 * y + 3 * z = 2 * t ^ 2 :=
  by omega
private theorem exists_906 (hr : 906 % 8 = 2 ∨ 906 % 8 = 6) : ∃ (x y : ℤ) (z : ℕ), (906 : ℤ) = x ^ 2 + y ^ 2 + (z : ℤ) ^ 2 ∧ ∃ t : ℤ, x + 2 * y + 3 * z = t ^ 2 ∨ x + 2 * y + 3 * z = 2 * t ^ 2 :=
  ⟨28, (-11 : ℤ), 1, by norm_num, (-3 : ℤ), Or.inl (by norm_num)⟩
private theorem exists_907 (hr : 907 % 8 = 2 ∨ 907 % 8 = 6) : ∃ (x y : ℤ) (z : ℕ), (907 : ℤ) = x ^ 2 + y ^ 2 + (z : ℤ) ^ 2 ∧ ∃ t : ℤ, x + 2 * y + 3 * z = t ^ 2 ∨ x + 2 * y + 3 * z = 2 * t ^ 2 :=
  by omega
private theorem exists_908 (hr : 908 % 8 = 2 ∨ 908 % 8 = 6) : ∃ (x y : ℤ) (z : ℕ), (908 : ℤ) = x ^ 2 + y ^ 2 + (z : ℤ) ^ 2 ∧ ∃ t : ℤ, x + 2 * y + 3 * z = t ^ 2 ∨ x + 2 * y + 3 * z = 2 * t ^ 2 :=
  by omega
private theorem exists_909 (hr : 909 % 8 = 2 ∨ 909 % 8 = 6) : ∃ (x y : ℤ) (z : ℕ), (909 : ℤ) = x ^ 2 + y ^ 2 + (z : ℤ) ^ 2 ∧ ∃ t : ℤ, x + 2 * y + 3 * z = t ^ 2 ∨ x + 2 * y + 3 * z = 2 * t ^ 2 :=
  by omega
private theorem exists_910 (hr : 910 % 8 = 2 ∨ 910 % 8 = 6) : ∃ (x y : ℤ) (z : ℕ), (910 : ℤ) = x ^ 2 + y ^ 2 + (z : ℤ) ^ 2 ∧ ∃ t : ℤ, x + 2 * y + 3 * z = t ^ 2 ∨ x + 2 * y + 3 * z = 2 * t ^ 2 :=
  ⟨(-26 : ℤ), 3, 15, by norm_num, (-5 : ℤ), Or.inl (by norm_num)⟩
private theorem exists_911 (hr : 911 % 8 = 2 ∨ 911 % 8 = 6) : ∃ (x y : ℤ) (z : ℕ), (911 : ℤ) = x ^ 2 + y ^ 2 + (z : ℤ) ^ 2 ∧ ∃ t : ℤ, x + 2 * y + 3 * z = t ^ 2 ∨ x + 2 * y + 3 * z = 2 * t ^ 2 :=
  by omega
private theorem exists_912 (hr : 912 % 8 = 2 ∨ 912 % 8 = 6) : ∃ (x y : ℤ) (z : ℕ), (912 : ℤ) = x ^ 2 + y ^ 2 + (z : ℤ) ^ 2 ∧ ∃ t : ℤ, x + 2 * y + 3 * z = t ^ 2 ∨ x + 2 * y + 3 * z = 2 * t ^ 2 :=
  by omega
private theorem exists_913 (hr : 913 % 8 = 2 ∨ 913 % 8 = 6) : ∃ (x y : ℤ) (z : ℕ), (913 : ℤ) = x ^ 2 + y ^ 2 + (z : ℤ) ^ 2 ∧ ∃ t : ℤ, x + 2 * y + 3 * z = t ^ 2 ∨ x + 2 * y + 3 * z = 2 * t ^ 2 :=
  by omega
private theorem exists_914 (hr : 914 % 8 = 2 ∨ 914 % 8 = 6) : ∃ (x y : ℤ) (z : ℕ), (914 : ℤ) = x ^ 2 + y ^ 2 + (z : ℤ) ^ 2 ∧ ∃ t : ℤ, x + 2 * y + 3 * z = t ^ 2 ∨ x + 2 * y + 3 * z = 2 * t ^ 2 :=
  ⟨(-25 : ℤ), 17, 0, by norm_num, (-3 : ℤ), Or.inl (by norm_num)⟩
private theorem exists_915 (hr : 915 % 8 = 2 ∨ 915 % 8 = 6) : ∃ (x y : ℤ) (z : ℕ), (915 : ℤ) = x ^ 2 + y ^ 2 + (z : ℤ) ^ 2 ∧ ∃ t : ℤ, x + 2 * y + 3 * z = t ^ 2 ∨ x + 2 * y + 3 * z = 2 * t ^ 2 :=
  by omega
private theorem exists_916 (hr : 916 % 8 = 2 ∨ 916 % 8 = 6) : ∃ (x y : ℤ) (z : ℕ), (916 : ℤ) = x ^ 2 + y ^ 2 + (z : ℤ) ^ 2 ∧ ∃ t : ℤ, x + 2 * y + 3 * z = t ^ 2 ∨ x + 2 * y + 3 * z = 2 * t ^ 2 :=
  by omega
private theorem exists_917 (hr : 917 % 8 = 2 ∨ 917 % 8 = 6) : ∃ (x y : ℤ) (z : ℕ), (917 : ℤ) = x ^ 2 + y ^ 2 + (z : ℤ) ^ 2 ∧ ∃ t : ℤ, x + 2 * y + 3 * z = t ^ 2 ∨ x + 2 * y + 3 * z = 2 * t ^ 2 :=
  by omega
private theorem exists_918 (hr : 918 % 8 = 2 ∨ 918 % 8 = 6) : ∃ (x y : ℤ) (z : ℕ), (918 : ℤ) = x ^ 2 + y ^ 2 + (z : ℤ) ^ 2 ∧ ∃ t : ℤ, x + 2 * y + 3 * z = t ^ 2 ∨ x + 2 * y + 3 * z = 2 * t ^ 2 :=
  ⟨3, 30, 3, by norm_num, (-6 : ℤ), Or.inr (by norm_num)⟩
private theorem exists_919 (hr : 919 % 8 = 2 ∨ 919 % 8 = 6) : ∃ (x y : ℤ) (z : ℕ), (919 : ℤ) = x ^ 2 + y ^ 2 + (z : ℤ) ^ 2 ∧ ∃ t : ℤ, x + 2 * y + 3 * z = t ^ 2 ∨ x + 2 * y + 3 * z = 2 * t ^ 2 :=
  by omega
private theorem exists_920 (hr : 920 % 8 = 2 ∨ 920 % 8 = 6) : ∃ (x y : ℤ) (z : ℕ), (920 : ℤ) = x ^ 2 + y ^ 2 + (z : ℤ) ^ 2 ∧ ∃ t : ℤ, x + 2 * y + 3 * z = t ^ 2 ∨ x + 2 * y + 3 * z = 2 * t ^ 2 :=
  by omega
private theorem exists_921 (hr : 921 % 8 = 2 ∨ 921 % 8 = 6) : ∃ (x y : ℤ) (z : ℕ), (921 : ℤ) = x ^ 2 + y ^ 2 + (z : ℤ) ^ 2 ∧ ∃ t : ℤ, x + 2 * y + 3 * z = t ^ 2 ∨ x + 2 * y + 3 * z = 2 * t ^ 2 :=
  by omega
private theorem exists_922 (hr : 922 % 8 = 2 ∨ 922 % 8 = 6) : ∃ (x y : ℤ) (z : ℕ), (922 : ℤ) = x ^ 2 + y ^ 2 + (z : ℤ) ^ 2 ∧ ∃ t : ℤ, x + 2 * y + 3 * z = t ^ 2 ∨ x + 2 * y + 3 * z = 2 * t ^ 2 :=
  ⟨(-9 : ℤ), 29, 0, by norm_num, (-7 : ℤ), Or.inl (by norm_num)⟩
private theorem exists_923 (hr : 923 % 8 = 2 ∨ 923 % 8 = 6) : ∃ (x y : ℤ) (z : ℕ), (923 : ℤ) = x ^ 2 + y ^ 2 + (z : ℤ) ^ 2 ∧ ∃ t : ℤ, x + 2 * y + 3 * z = t ^ 2 ∨ x + 2 * y + 3 * z = 2 * t ^ 2 :=
  by omega
private theorem exists_924 (hr : 924 % 8 = 2 ∨ 924 % 8 = 6) : ∃ (x y : ℤ) (z : ℕ), (924 : ℤ) = x ^ 2 + y ^ 2 + (z : ℤ) ^ 2 ∧ ∃ t : ℤ, x + 2 * y + 3 * z = t ^ 2 ∨ x + 2 * y + 3 * z = 2 * t ^ 2 :=
  by omega
private theorem exists_925 (hr : 925 % 8 = 2 ∨ 925 % 8 = 6) : ∃ (x y : ℤ) (z : ℕ), (925 : ℤ) = x ^ 2 + y ^ 2 + (z : ℤ) ^ 2 ∧ ∃ t : ℤ, x + 2 * y + 3 * z = t ^ 2 ∨ x + 2 * y + 3 * z = 2 * t ^ 2 :=
  by omega
private theorem exists_926 (hr : 926 % 8 = 2 ∨ 926 % 8 = 6) : ∃ (x y : ℤ) (z : ℕ), (926 : ℤ) = x ^ 2 + y ^ 2 + (z : ℤ) ^ 2 ∧ ∃ t : ℤ, x + 2 * y + 3 * z = t ^ 2 ∨ x + 2 * y + 3 * z = 2 * t ^ 2 :=
  ⟨(-27 : ℤ), 14, 1, by norm_num, (-2 : ℤ), Or.inl (by norm_num)⟩
private theorem exists_927 (hr : 927 % 8 = 2 ∨ 927 % 8 = 6) : ∃ (x y : ℤ) (z : ℕ), (927 : ℤ) = x ^ 2 + y ^ 2 + (z : ℤ) ^ 2 ∧ ∃ t : ℤ, x + 2 * y + 3 * z = t ^ 2 ∨ x + 2 * y + 3 * z = 2 * t ^ 2 :=
  by omega
private theorem exists_928 (hr : 928 % 8 = 2 ∨ 928 % 8 = 6) : ∃ (x y : ℤ) (z : ℕ), (928 : ℤ) = x ^ 2 + y ^ 2 + (z : ℤ) ^ 2 ∧ ∃ t : ℤ, x + 2 * y + 3 * z = t ^ 2 ∨ x + 2 * y + 3 * z = 2 * t ^ 2 :=
  by omega
private theorem exists_929 (hr : 929 % 8 = 2 ∨ 929 % 8 = 6) : ∃ (x y : ℤ) (z : ℕ), (929 : ℤ) = x ^ 2 + y ^ 2 + (z : ℤ) ^ 2 ∧ ∃ t : ℤ, x + 2 * y + 3 * z = t ^ 2 ∨ x + 2 * y + 3 * z = 2 * t ^ 2 :=
  by omega
private theorem exists_930 (hr : 930 % 8 = 2 ∨ 930 % 8 = 6) : ∃ (x y : ℤ) (z : ℕ), (930 : ℤ) = x ^ 2 + y ^ 2 + (z : ℤ) ^ 2 ∧ ∃ t : ℤ, x + 2 * y + 3 * z = t ^ 2 ∨ x + 2 * y + 3 * z = 2 * t ^ 2 :=
  ⟨(-29 : ℤ), 8, 5, by norm_num, (-1 : ℤ), Or.inr (by norm_num)⟩
private theorem exists_931 (hr : 931 % 8 = 2 ∨ 931 % 8 = 6) : ∃ (x y : ℤ) (z : ℕ), (931 : ℤ) = x ^ 2 + y ^ 2 + (z : ℤ) ^ 2 ∧ ∃ t : ℤ, x + 2 * y + 3 * z = t ^ 2 ∨ x + 2 * y + 3 * z = 2 * t ^ 2 :=
  by omega
private theorem exists_932 (hr : 932 % 8 = 2 ∨ 932 % 8 = 6) : ∃ (x y : ℤ) (z : ℕ), (932 : ℤ) = x ^ 2 + y ^ 2 + (z : ℤ) ^ 2 ∧ ∃ t : ℤ, x + 2 * y + 3 * z = t ^ 2 ∨ x + 2 * y + 3 * z = 2 * t ^ 2 :=
  by omega
private theorem exists_933 (hr : 933 % 8 = 2 ∨ 933 % 8 = 6) : ∃ (x y : ℤ) (z : ℕ), (933 : ℤ) = x ^ 2 + y ^ 2 + (z : ℤ) ^ 2 ∧ ∃ t : ℤ, x + 2 * y + 3 * z = t ^ 2 ∨ x + 2 * y + 3 * z = 2 * t ^ 2 :=
  by omega
private theorem exists_934 (hr : 934 % 8 = 2 ∨ 934 % 8 = 6) : ∃ (x y : ℤ) (z : ℕ), (934 : ℤ) = x ^ 2 + y ^ 2 + (z : ℤ) ^ 2 ∧ ∃ t : ℤ, x + 2 * y + 3 * z = t ^ 2 ∨ x + 2 * y + 3 * z = 2 * t ^ 2 :=
  ⟨(-21 : ℤ), 22, 3, by norm_num, (-4 : ℤ), Or.inr (by norm_num)⟩
private theorem exists_935 (hr : 935 % 8 = 2 ∨ 935 % 8 = 6) : ∃ (x y : ℤ) (z : ℕ), (935 : ℤ) = x ^ 2 + y ^ 2 + (z : ℤ) ^ 2 ∧ ∃ t : ℤ, x + 2 * y + 3 * z = t ^ 2 ∨ x + 2 * y + 3 * z = 2 * t ^ 2 :=
  by omega
private theorem exists_936 (hr : 936 % 8 = 2 ∨ 936 % 8 = 6) : ∃ (x y : ℤ) (z : ℕ), (936 : ℤ) = x ^ 2 + y ^ 2 + (z : ℤ) ^ 2 ∧ ∃ t : ℤ, x + 2 * y + 3 * z = t ^ 2 ∨ x + 2 * y + 3 * z = 2 * t ^ 2 :=
  by omega
private theorem exists_937 (hr : 937 % 8 = 2 ∨ 937 % 8 = 6) : ∃ (x y : ℤ) (z : ℕ), (937 : ℤ) = x ^ 2 + y ^ 2 + (z : ℤ) ^ 2 ∧ ∃ t : ℤ, x + 2 * y + 3 * z = t ^ 2 ∨ x + 2 * y + 3 * z = 2 * t ^ 2 :=
  by omega
private theorem exists_938 (hr : 938 % 8 = 2 ∨ 938 % 8 = 6) : ∃ (x y : ℤ) (z : ℕ), (938 : ℤ) = x ^ 2 + y ^ 2 + (z : ℤ) ^ 2 ∧ ∃ t : ℤ, x + 2 * y + 3 * z = t ^ 2 ∨ x + 2 * y + 3 * z = 2 * t ^ 2 :=
  ⟨(-19 : ℤ), 24, 1, by norm_num, (-4 : ℤ), Or.inr (by norm_num)⟩
private theorem exists_939 (hr : 939 % 8 = 2 ∨ 939 % 8 = 6) : ∃ (x y : ℤ) (z : ℕ), (939 : ℤ) = x ^ 2 + y ^ 2 + (z : ℤ) ^ 2 ∧ ∃ t : ℤ, x + 2 * y + 3 * z = t ^ 2 ∨ x + 2 * y + 3 * z = 2 * t ^ 2 :=
  by omega
private theorem exists_940 (hr : 940 % 8 = 2 ∨ 940 % 8 = 6) : ∃ (x y : ℤ) (z : ℕ), (940 : ℤ) = x ^ 2 + y ^ 2 + (z : ℤ) ^ 2 ∧ ∃ t : ℤ, x + 2 * y + 3 * z = t ^ 2 ∨ x + 2 * y + 3 * z = 2 * t ^ 2 :=
  by omega
private theorem exists_941 (hr : 941 % 8 = 2 ∨ 941 % 8 = 6) : ∃ (x y : ℤ) (z : ℕ), (941 : ℤ) = x ^ 2 + y ^ 2 + (z : ℤ) ^ 2 ∧ ∃ t : ℤ, x + 2 * y + 3 * z = t ^ 2 ∨ x + 2 * y + 3 * z = 2 * t ^ 2 :=
  by omega
private theorem exists_942 (hr : 942 % 8 = 2 ∨ 942 % 8 = 6) : ∃ (x y : ℤ) (z : ℕ), (942 : ℤ) = x ^ 2 + y ^ 2 + (z : ℤ) ^ 2 ∧ ∃ t : ℤ, x + 2 * y + 3 * z = t ^ 2 ∨ x + 2 * y + 3 * z = 2 * t ^ 2 :=
  ⟨(-25 : ℤ), 14, 11, by norm_num, (-6 : ℤ), Or.inl (by norm_num)⟩
private theorem exists_943 (hr : 943 % 8 = 2 ∨ 943 % 8 = 6) : ∃ (x y : ℤ) (z : ℕ), (943 : ℤ) = x ^ 2 + y ^ 2 + (z : ℤ) ^ 2 ∧ ∃ t : ℤ, x + 2 * y + 3 * z = t ^ 2 ∨ x + 2 * y + 3 * z = 2 * t ^ 2 :=
  by omega
private theorem exists_944 (hr : 944 % 8 = 2 ∨ 944 % 8 = 6) : ∃ (x y : ℤ) (z : ℕ), (944 : ℤ) = x ^ 2 + y ^ 2 + (z : ℤ) ^ 2 ∧ ∃ t : ℤ, x + 2 * y + 3 * z = t ^ 2 ∨ x + 2 * y + 3 * z = 2 * t ^ 2 :=
  by omega
private theorem exists_945 (hr : 945 % 8 = 2 ∨ 945 % 8 = 6) : ∃ (x y : ℤ) (z : ℕ), (945 : ℤ) = x ^ 2 + y ^ 2 + (z : ℤ) ^ 2 ∧ ∃ t : ℤ, x + 2 * y + 3 * z = t ^ 2 ∨ x + 2 * y + 3 * z = 2 * t ^ 2 :=
  by omega
private theorem exists_946 (hr : 946 % 8 = 2 ∨ 946 % 8 = 6) : ∃ (x y : ℤ) (z : ℕ), (946 : ℤ) = x ^ 2 + y ^ 2 + (z : ℤ) ^ 2 ∧ ∃ t : ℤ, x + 2 * y + 3 * z = t ^ 2 ∨ x + 2 * y + 3 * z = 2 * t ^ 2 :=
  ⟨(-24 : ℤ), (-9 : ℤ), 17, by norm_num, (-3 : ℤ), Or.inl (by norm_num)⟩
private theorem exists_947 (hr : 947 % 8 = 2 ∨ 947 % 8 = 6) : ∃ (x y : ℤ) (z : ℕ), (947 : ℤ) = x ^ 2 + y ^ 2 + (z : ℤ) ^ 2 ∧ ∃ t : ℤ, x + 2 * y + 3 * z = t ^ 2 ∨ x + 2 * y + 3 * z = 2 * t ^ 2 :=
  by omega
private theorem exists_948 (hr : 948 % 8 = 2 ∨ 948 % 8 = 6) : ∃ (x y : ℤ) (z : ℕ), (948 : ℤ) = x ^ 2 + y ^ 2 + (z : ℤ) ^ 2 ∧ ∃ t : ℤ, x + 2 * y + 3 * z = t ^ 2 ∨ x + 2 * y + 3 * z = 2 * t ^ 2 :=
  by omega
private theorem exists_949 (hr : 949 % 8 = 2 ∨ 949 % 8 = 6) : ∃ (x y : ℤ) (z : ℕ), (949 : ℤ) = x ^ 2 + y ^ 2 + (z : ℤ) ^ 2 ∧ ∃ t : ℤ, x + 2 * y + 3 * z = t ^ 2 ∨ x + 2 * y + 3 * z = 2 * t ^ 2 :=
  by omega
private theorem exists_950 (hr : 950 % 8 = 2 ∨ 950 % 8 = 6) : ∃ (x y : ℤ) (z : ℕ), (950 : ℤ) = x ^ 2 + y ^ 2 + (z : ℤ) ^ 2 ∧ ∃ t : ℤ, x + 2 * y + 3 * z = t ^ 2 ∨ x + 2 * y + 3 * z = 2 * t ^ 2 :=
  ⟨25, 18, 1, by norm_num, (-8 : ℤ), Or.inl (by norm_num)⟩

private theorem block_801_825 (n : ℕ) (hlo : 801 ≤ n) (hhi : n ≤ 825) (h0 : n % 8 = 2 ∨ n % 8 = 6) :
    ∃ (x y : ℤ) (z : ℕ), (n : ℤ) = x ^ 2 + y ^ 2 + (z : ℤ) ^ 2 ∧ ∃ t : ℤ, x + 2 * y + 3 * z = t ^ 2 ∨ x + 2 * y + 3 * z = 2 * t ^ 2 := by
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
private theorem block_826_850 (n : ℕ) (hlo : 826 ≤ n) (hhi : n ≤ 850) (h0 : n % 8 = 2 ∨ n % 8 = 6) :
    ∃ (x y : ℤ) (z : ℕ), (n : ℤ) = x ^ 2 + y ^ 2 + (z : ℤ) ^ 2 ∧ ∃ t : ℤ, x + 2 * y + 3 * z = t ^ 2 ∨ x + 2 * y + 3 * z = 2 * t ^ 2 := by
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
private theorem block_851_875 (n : ℕ) (hlo : 851 ≤ n) (hhi : n ≤ 875) (h0 : n % 8 = 2 ∨ n % 8 = 6) :
    ∃ (x y : ℤ) (z : ℕ), (n : ℤ) = x ^ 2 + y ^ 2 + (z : ℤ) ^ 2 ∧ ∃ t : ℤ, x + 2 * y + 3 * z = t ^ 2 ∨ x + 2 * y + 3 * z = 2 * t ^ 2 := by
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
private theorem block_876_900 (n : ℕ) (hlo : 876 ≤ n) (hhi : n ≤ 900) (h0 : n % 8 = 2 ∨ n % 8 = 6) :
    ∃ (x y : ℤ) (z : ℕ), (n : ℤ) = x ^ 2 + y ^ 2 + (z : ℤ) ^ 2 ∧ ∃ t : ℤ, x + 2 * y + 3 * z = t ^ 2 ∨ x + 2 * y + 3 * z = 2 * t ^ 2 := by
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
private theorem block_901_925 (n : ℕ) (hlo : 901 ≤ n) (hhi : n ≤ 925) (h0 : n % 8 = 2 ∨ n % 8 = 6) :
    ∃ (x y : ℤ) (z : ℕ), (n : ℤ) = x ^ 2 + y ^ 2 + (z : ℤ) ^ 2 ∧ ∃ t : ℤ, x + 2 * y + 3 * z = t ^ 2 ∨ x + 2 * y + 3 * z = 2 * t ^ 2 := by
  interval_cases n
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
  · exact exists_922 h0
  · exact exists_923 h0
  · exact exists_924 h0
  · exact exists_925 h0
private theorem block_926_950 (n : ℕ) (hlo : 926 ≤ n) (hhi : n ≤ 950) (h0 : n % 8 = 2 ∨ n % 8 = 6) :
    ∃ (x y : ℤ) (z : ℕ), (n : ℤ) = x ^ 2 + y ^ 2 + (z : ℤ) ^ 2 ∧ ∃ t : ℤ, x + 2 * y + 3 * z = t ^ 2 ∨ x + 2 * y + 3 * z = 2 * t ^ 2 := by
  interval_cases n
  · exact exists_926 h0
  · exact exists_927 h0
  · exact exists_928 h0
  · exact exists_929 h0
  · exact exists_930 h0
  · exact exists_931 h0
  · exact exists_932 h0
  · exact exists_933 h0
  · exact exists_934 h0
  · exact exists_935 h0
  · exact exists_936 h0
  · exact exists_937 h0
  · exact exists_938 h0
  · exact exists_939 h0
  · exact exists_940 h0
  · exact exists_941 h0
  · exact exists_942 h0
  · exact exists_943 h0
  · exact exists_944 h0
  · exact exists_945 h0
  · exact exists_946 h0
  · exact exists_947 h0
  · exact exists_948 h0
  · exact exists_949 h0
  · exact exists_950 h0

private theorem of_range (n : ℕ) (hlo : 801 ≤ n) (hN : n ≤ 950) (h0 : n % 8 = 2 ∨ n % 8 = 6) :
    ∃ (x y : ℤ) (z : ℕ), (n : ℤ) = x ^ 2 + y ^ 2 + (z : ℤ) ^ 2 ∧ ∃ t : ℤ, x + 2 * y + 3 * z = t ^ 2 ∨ x + 2 * y + 3 * z = 2 * t ^ 2 := by
  rcases Nat.lt_or_ge n 826 with h826 | h826
  · exact block_801_825 n hlo (Nat.lt_succ_iff.mp h826) h0
  rcases Nat.lt_or_ge n 851 with h851 | h851
  · exact block_826_850 n h826 (Nat.lt_succ_iff.mp h851) h0
  rcases Nat.lt_or_ge n 876 with h876 | h876
  · exact block_851_875 n h851 (Nat.lt_succ_iff.mp h876) h0
  rcases Nat.lt_or_ge n 901 with h901 | h901
  · exact block_876_900 n h876 (Nat.lt_succ_iff.mp h901) h0
  rcases Nat.lt_or_ge n 926 with h926 | h926
  · exact block_901_925 n h901 (Nat.lt_succ_iff.mp h926) h0
  exact block_926_950 n h926 hN h0

def H1 : Prop := ∀ n : ℕ, 800 < n → n ≤ 950 → n % 8 = 2 ∨ n % 8 = 6 → ∃ (x y : ℤ) (z : ℕ), (n : ℤ) = x ^ 2 + y ^ 2 + (z : ℤ) ^ 2 ∧ ∃ t : ℤ, x + 2 * y + 3 * z = t ^ 2 ∨ x + 2 * y + 3 * z = 2 * t ^ 2

def H2 : Prop := ∀ n : ℕ, 950 < n → n % 8 = 2 ∨ n % 8 = 6 → ∃ (x y : ℤ) (z : ℕ), (n : ℤ) = x ^ 2 + y ^ 2 + (z : ℤ) ^ 2 ∧ ∃ t : ℤ, x + 2 * y + 3 * z = t ^ 2 ∨ x + 2 * y + 3 * z = 2 * t ^ 2

theorem H1_holds : H1 := by
  intro n hlo hhi h0
  have hl : 801 ≤ n := by omega
  exact of_range n hl hhi h0

theorem main : H1 → H2 → OMA.R_oeis_a283273_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 n hlo a0
  by_cases hle : n ≤ 950
  · exact h1 n hlo hle a0
  · exact h2 n (by omega) a0

end OMA.R_oeis_a283273_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

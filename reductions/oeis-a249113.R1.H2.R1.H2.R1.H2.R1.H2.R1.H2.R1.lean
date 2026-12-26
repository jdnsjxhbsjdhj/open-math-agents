import OMAReductions.R_oeis_a249113_R1_H2_R1_H2_R1_H2_R1_H2_R1
import Mathlib

/-! Threshold split for H2 of oeis-a249113.R1.H2.R1.H2.R1.H2.R1.H2.R1 at n = 920 (cases in [771, 920]). -/

namespace OMA.R_oeis_a249113_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

private theorem exists_771 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (771 + k₁ * (k₁ + 1) / 2).Prime ∧ (771 + k₂ * (k₂ + 1) / 2).Prime ∧ (771 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨16, 55, 64, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_772 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (772 + k₁ * (k₁ + 1) / 2).Prime ∧ (772 + k₂ * (k₂ + 1) / 2).Prime ∧ (772 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨1, 5, 10, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_773 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (773 + k₁ * (k₁ + 1) / 2).Prime ∧ (773 + k₂ * (k₂ + 1) / 2).Prime ∧ (773 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨8, 11, 20, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_774 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (774 + k₁ * (k₁ + 1) / 2).Prime ∧ (774 + k₂ * (k₂ + 1) / 2).Prime ∧ (774 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨10, 49, 70, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_775 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (775 + k₁ * (k₁ + 1) / 2).Prime ∧ (775 + k₂ * (k₂ + 1) / 2).Prime ∧ (775 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨8, 12, 16, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_776 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (776 + k₁ * (k₁ + 1) / 2).Prime ∧ (776 + k₂ * (k₂ + 1) / 2).Prime ∧ (776 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨6, 9, 14, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_777 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (777 + k₁ * (k₁ + 1) / 2).Prime ∧ (777 + k₂ * (k₂ + 1) / 2).Prime ∧ (777 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨4, 19, 40, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_778 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (778 + k₁ * (k₁ + 1) / 2).Prime ∧ (778 + k₂ * (k₂ + 1) / 2).Prime ∧ (778 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨9, 14, 21, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_779 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (779 + k₁ * (k₁ + 1) / 2).Prime ∧ (779 + k₂ * (k₂ + 1) / 2).Prime ∧ (779 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨12, 32, 35, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_780 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (780 + k₁ * (k₁ + 1) / 2).Prime ∧ (780 + k₂ * (k₂ + 1) / 2).Prime ∧ (780 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨22, 37, 46, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_781 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (781 + k₁ * (k₁ + 1) / 2).Prime ∧ (781 + k₂ * (k₂ + 1) / 2).Prime ∧ (781 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨3, 7, 12, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_782 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (782 + k₁ * (k₁ + 1) / 2).Prime ∧ (782 + k₂ * (k₂ + 1) / 2).Prime ∧ (782 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨5, 9, 14, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_783 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (783 + k₁ * (k₁ + 1) / 2).Prime ∧ (783 + k₂ * (k₂ + 1) / 2).Prime ∧ (783 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨7, 16, 31, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_784 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (784 + k₁ * (k₁ + 1) / 2).Prime ∧ (784 + k₂ * (k₂ + 1) / 2).Prime ∧ (784 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨2, 9, 10, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_785 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (785 + k₁ * (k₁ + 1) / 2).Prime ∧ (785 + k₂ * (k₂ + 1) / 2).Prime ∧ (785 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨8, 12, 23, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_786 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (786 + k₁ * (k₁ + 1) / 2).Prime ∧ (786 + k₂ * (k₂ + 1) / 2).Prime ∧ (786 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨1, 13, 22, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_787 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (787 + k₁ * (k₁ + 1) / 2).Prime ∧ (787 + k₂ * (k₂ + 1) / 2).Prime ∧ (787 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨4, 8, 11, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_788 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (788 + k₁ * (k₁ + 1) / 2).Prime ∧ (788 + k₂ * (k₂ + 1) / 2).Prime ∧ (788 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨6, 17, 21, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_789 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (789 + k₁ * (k₁ + 1) / 2).Prime ∧ (789 + k₂ * (k₂ + 1) / 2).Prime ∧ (789 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨40, 67, 100, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_790 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (790 + k₁ * (k₁ + 1) / 2).Prime ∧ (790 + k₂ * (k₂ + 1) / 2).Prime ∧ (790 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨6, 13, 21, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_791 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (791 + k₁ * (k₁ + 1) / 2).Prime ∧ (791 + k₂ * (k₂ + 1) / 2).Prime ∧ (791 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨3, 8, 11, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_792 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (792 + k₁ * (k₁ + 1) / 2).Prime ∧ (792 + k₂ * (k₂ + 1) / 2).Prime ∧ (792 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨13, 25, 46, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_793 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (793 + k₁ * (k₁ + 1) / 2).Prime ∧ (793 + k₂ * (k₂ + 1) / 2).Prime ∧ (793 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨7, 8, 11, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_794 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (794 + k₁ * (k₁ + 1) / 2).Prime ∧ (794 + k₂ * (k₂ + 1) / 2).Prime ∧ (794 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨2, 5, 9, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_795 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (795 + k₁ * (k₁ + 1) / 2).Prime ∧ (795 + k₂ * (k₂ + 1) / 2).Prime ∧ (795 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨7, 28, 31, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_796 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (796 + k₁ * (k₁ + 1) / 2).Prime ∧ (796 + k₂ * (k₂ + 1) / 2).Prime ∧ (796 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨1, 5, 13, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_797 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (797 + k₁ * (k₁ + 1) / 2).Prime ∧ (797 + k₂ * (k₂ + 1) / 2).Prime ∧ (797 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨11, 24, 35, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_798 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (798 + k₁ * (k₁ + 1) / 2).Prime ∧ (798 + k₂ * (k₂ + 1) / 2).Prime ∧ (798 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨10, 22, 25, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_799 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (799 + k₁ * (k₁ + 1) / 2).Prime ∧ (799 + k₂ * (k₂ + 1) / 2).Prime ∧ (799 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨4, 7, 12, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_800 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (800 + k₁ * (k₁ + 1) / 2).Prime ∧ (800 + k₂ * (k₂ + 1) / 2).Prime ∧ (800 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨6, 17, 18, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_801 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (801 + k₁ * (k₁ + 1) / 2).Prime ∧ (801 + k₂ * (k₂ + 1) / 2).Prime ∧ (801 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨4, 7, 16, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_802 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (802 + k₁ * (k₁ + 1) / 2).Prime ∧ (802 + k₂ * (k₂ + 1) / 2).Prime ∧ (802 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨6, 10, 14, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_803 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (803 + k₁ * (k₁ + 1) / 2).Prime ∧ (803 + k₂ * (k₂ + 1) / 2).Prime ∧ (803 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨3, 8, 12, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_804 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (804 + k₁ * (k₁ + 1) / 2).Prime ∧ (804 + k₂ * (k₂ + 1) / 2).Prime ∧ (804 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨10, 25, 34, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_805 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (805 + k₁ * (k₁ + 1) / 2).Prime ∧ (805 + k₂ * (k₂ + 1) / 2).Prime ∧ (805 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨3, 12, 16, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_806 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (806 + k₁ * (k₁ + 1) / 2).Prime ∧ (806 + k₂ * (k₂ + 1) / 2).Prime ∧ (806 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨2, 5, 6, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_807 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (807 + k₁ * (k₁ + 1) / 2).Prime ∧ (807 + k₂ * (k₂ + 1) / 2).Prime ∧ (807 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨19, 28, 31, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_808 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (808 + k₁ * (k₁ + 1) / 2).Prime ∧ (808 + k₂ * (k₂ + 1) / 2).Prime ∧ (808 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨1, 2, 5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_809 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (809 + k₁ * (k₁ + 1) / 2).Prime ∧ (809 + k₂ * (k₂ + 1) / 2).Prime ∧ (809 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨12, 15, 20, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_810 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (810 + k₁ * (k₁ + 1) / 2).Prime ∧ (810 + k₂ * (k₂ + 1) / 2).Prime ∧ (810 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨1, 22, 58, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_811 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (811 + k₁ * (k₁ + 1) / 2).Prime ∧ (811 + k₂ * (k₂ + 1) / 2).Prime ∧ (811 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨4, 7, 11, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_812 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (812 + k₁ * (k₁ + 1) / 2).Prime ∧ (812 + k₂ * (k₂ + 1) / 2).Prime ∧ (812 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨5, 9, 18, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_813 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (813 + k₁ * (k₁ + 1) / 2).Prime ∧ (813 + k₂ * (k₂ + 1) / 2).Prime ∧ (813 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨4, 43, 76, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_814 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (814 + k₁ * (k₁ + 1) / 2).Prime ∧ (814 + k₂ * (k₂ + 1) / 2).Prime ∧ (814 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨5, 9, 14, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_815 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (815 + k₁ * (k₁ + 1) / 2).Prime ∧ (815 + k₂ * (k₂ + 1) / 2).Prime ∧ (815 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨3, 11, 23, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_816 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (816 + k₁ * (k₁ + 1) / 2).Prime ∧ (816 + k₂ * (k₂ + 1) / 2).Prime ∧ (816 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨13, 22, 61, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_817 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (817 + k₁ * (k₁ + 1) / 2).Prime ∧ (817 + k₂ * (k₂ + 1) / 2).Prime ∧ (817 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨3, 4, 8, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_818 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (818 + k₁ * (k₁ + 1) / 2).Prime ∧ (818 + k₂ * (k₂ + 1) / 2).Prime ∧ (818 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨2, 6, 9, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_819 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (819 + k₁ * (k₁ + 1) / 2).Prime ∧ (819 + k₂ * (k₂ + 1) / 2).Prime ∧ (819 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨4, 19, 100, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_820 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (820 + k₁ * (k₁ + 1) / 2).Prime ∧ (820 + k₂ * (k₂ + 1) / 2).Prime ∧ (820 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨1, 2, 13, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_821 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (821 + k₁ * (k₁ + 1) / 2).Prime ∧ (821 + k₂ * (k₂ + 1) / 2).Prime ∧ (821 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨3, 8, 11, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_822 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (822 + k₁ * (k₁ + 1) / 2).Prime ∧ (822 + k₂ * (k₂ + 1) / 2).Prime ∧ (822 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨1, 10, 61, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_823 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (823 + k₁ * (k₁ + 1) / 2).Prime ∧ (823 + k₂ * (k₂ + 1) / 2).Prime ∧ (823 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨3, 8, 19, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_824 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (824 + k₁ * (k₁ + 1) / 2).Prime ∧ (824 + k₂ * (k₂ + 1) / 2).Prime ∧ (824 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨2, 5, 14, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_825 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (825 + k₁ * (k₁ + 1) / 2).Prime ∧ (825 + k₂ * (k₂ + 1) / 2).Prime ∧ (825 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨7, 28, 31, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_826 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (826 + k₁ * (k₁ + 1) / 2).Prime ∧ (826 + k₂ * (k₂ + 1) / 2).Prime ∧ (826 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨1, 2, 10, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_827 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (827 + k₁ * (k₁ + 1) / 2).Prime ∧ (827 + k₂ * (k₂ + 1) / 2).Prime ∧ (827 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨8, 15, 23, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_828 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (828 + k₁ * (k₁ + 1) / 2).Prime ∧ (828 + k₂ * (k₂ + 1) / 2).Prime ∧ (828 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨1, 10, 13, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_829 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (829 + k₁ * (k₁ + 1) / 2).Prime ∧ (829 + k₂ * (k₂ + 1) / 2).Prime ∧ (829 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨4, 7, 12, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_830 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (830 + k₁ * (k₁ + 1) / 2).Prime ∧ (830 + k₂ * (k₂ + 1) / 2).Prime ∧ (830 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨17, 21, 26, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_831 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (831 + k₁ * (k₁ + 1) / 2).Prime ∧ (831 + k₂ * (k₂ + 1) / 2).Prime ∧ (831 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨7, 16, 19, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_832 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (832 + k₁ * (k₁ + 1) / 2).Prime ∧ (832 + k₂ * (k₂ + 1) / 2).Prime ∧ (832 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨6, 9, 10, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_833 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (833 + k₁ * (k₁ + 1) / 2).Prime ∧ (833 + k₂ * (k₂ + 1) / 2).Prime ∧ (833 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨3, 12, 15, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_834 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (834 + k₁ * (k₁ + 1) / 2).Prime ∧ (834 + k₂ * (k₂ + 1) / 2).Prime ∧ (834 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨22, 34, 70, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_835 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (835 + k₁ * (k₁ + 1) / 2).Prime ∧ (835 + k₂ * (k₂ + 1) / 2).Prime ∧ (835 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨7, 16, 27, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_836 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (836 + k₁ * (k₁ + 1) / 2).Prime ∧ (836 + k₂ * (k₂ + 1) / 2).Prime ∧ (836 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨2, 6, 9, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_837 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (837 + k₁ * (k₁ + 1) / 2).Prime ∧ (837 + k₂ * (k₂ + 1) / 2).Prime ∧ (837 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨40, 43, 55, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_838 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (838 + k₁ * (k₁ + 1) / 2).Prime ∧ (838 + k₂ * (k₂ + 1) / 2).Prime ∧ (838 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨1, 5, 6, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_839 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (839 + k₁ * (k₁ + 1) / 2).Prime ∧ (839 + k₂ * (k₂ + 1) / 2).Prime ∧ (839 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨20, 27, 32, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_840 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (840 + k₁ * (k₁ + 1) / 2).Prime ∧ (840 + k₂ * (k₂ + 1) / 2).Prime ∧ (840 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨22, 37, 58, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_841 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (841 + k₁ * (k₁ + 1) / 2).Prime ∧ (841 + k₂ * (k₂ + 1) / 2).Prime ∧ (841 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨8, 11, 12, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_842 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (842 + k₁ * (k₁ + 1) / 2).Prime ∧ (842 + k₂ * (k₂ + 1) / 2).Prime ∧ (842 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨5, 6, 9, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_843 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (843 + k₁ * (k₁ + 1) / 2).Prime ∧ (843 + k₂ * (k₂ + 1) / 2).Prime ∧ (843 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨4, 19, 28, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_844 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (844 + k₁ * (k₁ + 1) / 2).Prime ∧ (844 + k₂ * (k₂ + 1) / 2).Prime ∧ (844 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨5, 17, 22, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_845 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (845 + k₁ * (k₁ + 1) / 2).Prime ∧ (845 + k₂ * (k₂ + 1) / 2).Prime ∧ (845 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨8, 11, 27, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_846 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (846 + k₁ * (k₁ + 1) / 2).Prime ∧ (846 + k₂ * (k₂ + 1) / 2).Prime ∧ (846 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨13, 25, 37, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_847 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (847 + k₁ * (k₁ + 1) / 2).Prime ∧ (847 + k₂ * (k₂ + 1) / 2).Prime ∧ (847 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨3, 4, 8, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_848 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (848 + k₁ * (k₁ + 1) / 2).Prime ∧ (848 + k₂ * (k₂ + 1) / 2).Prime ∧ (848 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨5, 14, 18, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_849 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (849 + k₁ * (k₁ + 1) / 2).Prime ∧ (849 + k₂ * (k₂ + 1) / 2).Prime ∧ (849 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨4, 7, 19, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_850 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (850 + k₁ * (k₁ + 1) / 2).Prime ∧ (850 + k₂ * (k₂ + 1) / 2).Prime ∧ (850 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨2, 13, 18, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_851 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (851 + k₁ * (k₁ + 1) / 2).Prime ∧ (851 + k₂ * (k₂ + 1) / 2).Prime ∧ (851 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨3, 8, 12, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_852 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (852 + k₁ * (k₁ + 1) / 2).Prime ∧ (852 + k₂ * (k₂ + 1) / 2).Prime ∧ (852 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨1, 10, 34, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_853 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (853 + k₁ * (k₁ + 1) / 2).Prime ∧ (853 + k₂ * (k₂ + 1) / 2).Prime ∧ (853 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨3, 4, 7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_854 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (854 + k₁ * (k₁ + 1) / 2).Prime ∧ (854 + k₂ * (k₂ + 1) / 2).Prime ∧ (854 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨2, 29, 30, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_855 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (855 + k₁ * (k₁ + 1) / 2).Prime ∧ (855 + k₂ * (k₂ + 1) / 2).Prime ∧ (855 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨7, 16, 43, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_856 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (856 + k₁ * (k₁ + 1) / 2).Prime ∧ (856 + k₂ * (k₂ + 1) / 2).Prime ∧ (856 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨1, 2, 6, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_857 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (857 + k₁ * (k₁ + 1) / 2).Prime ∧ (857 + k₂ * (k₂ + 1) / 2).Prime ∧ (857 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨3, 15, 35, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_858 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (858 + k₁ * (k₁ + 1) / 2).Prime ∧ (858 + k₂ * (k₂ + 1) / 2).Prime ∧ (858 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨1, 34, 49, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_859 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (859 + k₁ * (k₁ + 1) / 2).Prime ∧ (859 + k₂ * (k₂ + 1) / 2).Prime ∧ (859 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨7, 12, 19, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_860 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (860 + k₁ * (k₁ + 1) / 2).Prime ∧ (860 + k₂ * (k₂ + 1) / 2).Prime ∧ (860 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨2, 6, 17, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_861 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (861 + k₁ * (k₁ + 1) / 2).Prime ∧ (861 + k₂ * (k₂ + 1) / 2).Prime ∧ (861 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨16, 19, 52, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_862 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (862 + k₁ * (k₁ + 1) / 2).Prime ∧ (862 + k₂ * (k₂ + 1) / 2).Prime ∧ (862 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨1, 5, 6, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_863 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (863 + k₁ * (k₁ + 1) / 2).Prime ∧ (863 + k₂ * (k₂ + 1) / 2).Prime ∧ (863 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨11, 12, 15, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_864 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (864 + k₁ * (k₁ + 1) / 2).Prime ∧ (864 + k₂ * (k₂ + 1) / 2).Prime ∧ (864 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨10, 22, 34, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_865 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (865 + k₁ * (k₁ + 1) / 2).Prime ∧ (865 + k₂ * (k₂ + 1) / 2).Prime ∧ (865 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨31, 36, 43, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_866 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (866 + k₁ * (k₁ + 1) / 2).Prime ∧ (866 + k₂ * (k₂ + 1) / 2).Prime ∧ (866 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨5, 6, 9, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_867 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (867 + k₁ * (k₁ + 1) / 2).Prime ∧ (867 + k₂ * (k₂ + 1) / 2).Prime ∧ (867 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨4, 76, 79, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_868 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (868 + k₁ * (k₁ + 1) / 2).Prime ∧ (868 + k₂ * (k₂ + 1) / 2).Prime ∧ (868 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨5, 17, 18, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_869 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (869 + k₁ * (k₁ + 1) / 2).Prime ∧ (869 + k₂ * (k₂ + 1) / 2).Prime ∧ (869 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨12, 35, 47, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_870 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (870 + k₁ * (k₁ + 1) / 2).Prime ∧ (870 + k₂ * (k₂ + 1) / 2).Prime ∧ (870 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨22, 46, 73, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_871 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (871 + k₁ * (k₁ + 1) / 2).Prime ∧ (871 + k₂ * (k₂ + 1) / 2).Prime ∧ (871 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨3, 4, 8, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_872 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (872 + k₁ * (k₁ + 1) / 2).Prime ∧ (872 + k₂ * (k₂ + 1) / 2).Prime ∧ (872 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨5, 14, 21, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_873 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (873 + k₁ * (k₁ + 1) / 2).Prime ∧ (873 + k₂ * (k₂ + 1) / 2).Prime ∧ (873 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨4, 16, 19, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_874 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (874 + k₁ * (k₁ + 1) / 2).Prime ∧ (874 + k₂ * (k₂ + 1) / 2).Prime ∧ (874 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨2, 9, 10, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_875 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (875 + k₁ * (k₁ + 1) / 2).Prime ∧ (875 + k₂ * (k₂ + 1) / 2).Prime ∧ (875 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨3, 8, 11, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_876 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (876 + k₁ * (k₁ + 1) / 2).Prime ∧ (876 + k₂ * (k₂ + 1) / 2).Prime ∧ (876 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨1, 13, 22, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_877 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (877 + k₁ * (k₁ + 1) / 2).Prime ∧ (877 + k₂ * (k₂ + 1) / 2).Prime ∧ (877 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨3, 4, 15, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_878 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (878 + k₁ * (k₁ + 1) / 2).Prime ∧ (878 + k₂ * (k₂ + 1) / 2).Prime ∧ (878 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨2, 14, 17, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_879 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (879 + k₁ * (k₁ + 1) / 2).Prime ∧ (879 + k₂ * (k₂ + 1) / 2).Prime ∧ (879 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨7, 19, 40, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_880 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (880 + k₁ * (k₁ + 1) / 2).Prime ∧ (880 + k₂ * (k₂ + 1) / 2).Prime ∧ (880 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨1, 2, 13, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_881 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (881 + k₁ * (k₁ + 1) / 2).Prime ∧ (881 + k₂ * (k₂ + 1) / 2).Prime ∧ (881 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨3, 11, 20, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_882 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (882 + k₁ * (k₁ + 1) / 2).Prime ∧ (882 + k₂ * (k₂ + 1) / 2).Prime ∧ (882 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨1, 10, 58, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_883 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (883 + k₁ * (k₁ + 1) / 2).Prime ∧ (883 + k₂ * (k₂ + 1) / 2).Prime ∧ (883 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨7, 8, 16, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_884 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (884 + k₁ * (k₁ + 1) / 2).Prime ∧ (884 + k₂ * (k₂ + 1) / 2).Prime ∧ (884 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨2, 9, 29, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_885 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (885 + k₁ * (k₁ + 1) / 2).Prime ∧ (885 + k₂ * (k₂ + 1) / 2).Prime ∧ (885 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨16, 28, 31, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_886 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (886 + k₁ * (k₁ + 1) / 2).Prime ∧ (886 + k₂ * (k₂ + 1) / 2).Prime ∧ (886 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨1, 6, 10, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_887 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (887 + k₁ * (k₁ + 1) / 2).Prime ∧ (887 + k₂ * (k₂ + 1) / 2).Prime ∧ (887 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨11, 20, 23, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_888 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (888 + k₁ * (k₁ + 1) / 2).Prime ∧ (888 + k₂ * (k₂ + 1) / 2).Prime ∧ (888 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨25, 34, 49, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_889 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (889 + k₁ * (k₁ + 1) / 2).Prime ∧ (889 + k₂ * (k₂ + 1) / 2).Prime ∧ (889 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨12, 15, 39, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_890 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (890 + k₁ * (k₁ + 1) / 2).Prime ∧ (890 + k₂ * (k₂ + 1) / 2).Prime ∧ (890 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨6, 18, 33, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_891 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (891 + k₁ * (k₁ + 1) / 2).Prime ∧ (891 + k₂ * (k₂ + 1) / 2).Prime ∧ (891 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨7, 28, 52, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_892 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (892 + k₁ * (k₁ + 1) / 2).Prime ∧ (892 + k₂ * (k₂ + 1) / 2).Prime ∧ (892 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨5, 9, 10, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_893 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (893 + k₁ * (k₁ + 1) / 2).Prime ∧ (893 + k₂ * (k₂ + 1) / 2).Prime ∧ (893 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨8, 12, 15, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_894 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (894 + k₁ * (k₁ + 1) / 2).Prime ∧ (894 + k₂ * (k₂ + 1) / 2).Prime ∧ (894 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨34, 37, 82, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_895 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (895 + k₁ * (k₁ + 1) / 2).Prime ∧ (895 + k₂ * (k₂ + 1) / 2).Prime ∧ (895 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨16, 23, 28, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_896 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (896 + k₁ * (k₁ + 1) / 2).Prime ∧ (896 + k₂ * (k₂ + 1) / 2).Prime ∧ (896 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨5, 9, 17, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_897 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (897 + k₁ * (k₁ + 1) / 2).Prime ∧ (897 + k₂ * (k₂ + 1) / 2).Prime ∧ (897 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨4, 16, 19, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_898 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (898 + k₁ * (k₁ + 1) / 2).Prime ∧ (898 + k₂ * (k₂ + 1) / 2).Prime ∧ (898 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨6, 10, 17, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_899 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (899 + k₁ * (k₁ + 1) / 2).Prime ∧ (899 + k₂ * (k₂ + 1) / 2).Prime ∧ (899 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨12, 15, 20, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_900 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (900 + k₁ * (k₁ + 1) / 2).Prime ∧ (900 + k₂ * (k₂ + 1) / 2).Prime ∧ (900 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨13, 22, 61, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_901 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (901 + k₁ * (k₁ + 1) / 2).Prime ∧ (901 + k₂ * (k₂ + 1) / 2).Prime ∧ (901 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨3, 4, 7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_902 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (902 + k₁ * (k₁ + 1) / 2).Prime ∧ (902 + k₂ * (k₂ + 1) / 2).Prime ∧ (902 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨9, 30, 53, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_903 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (903 + k₁ * (k₁ + 1) / 2).Prime ∧ (903 + k₂ * (k₂ + 1) / 2).Prime ∧ (903 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨16, 19, 31, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_904 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (904 + k₁ * (k₁ + 1) / 2).Prime ∧ (904 + k₂ * (k₂ + 1) / 2).Prime ∧ (904 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨2, 5, 14, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_905 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (905 + k₁ * (k₁ + 1) / 2).Prime ∧ (905 + k₂ * (k₂ + 1) / 2).Prime ∧ (905 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨3, 8, 11, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_906 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (906 + k₁ * (k₁ + 1) / 2).Prime ∧ (906 + k₂ * (k₂ + 1) / 2).Prime ∧ (906 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨1, 13, 25, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_907 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (907 + k₁ * (k₁ + 1) / 2).Prime ∧ (907 + k₂ * (k₂ + 1) / 2).Prime ∧ (907 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨19, 20, 48, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_908 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (908 + k₁ * (k₁ + 1) / 2).Prime ∧ (908 + k₂ * (k₂ + 1) / 2).Prime ∧ (908 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨2, 6, 9, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_909 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (909 + k₁ * (k₁ + 1) / 2).Prime ∧ (909 + k₂ * (k₂ + 1) / 2).Prime ∧ (909 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨4, 7, 52, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_910 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (910 + k₁ * (k₁ + 1) / 2).Prime ∧ (910 + k₂ * (k₂ + 1) / 2).Prime ∧ (910 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨1, 17, 22, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_911 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (911 + k₁ * (k₁ + 1) / 2).Prime ∧ (911 + k₂ * (k₂ + 1) / 2).Prime ∧ (911 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨8, 11, 15, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_912 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (912 + k₁ * (k₁ + 1) / 2).Prime ∧ (912 + k₂ * (k₂ + 1) / 2).Prime ∧ (912 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨10, 25, 46, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_913 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (913 + k₁ * (k₁ + 1) / 2).Prime ∧ (913 + k₂ * (k₂ + 1) / 2).Prime ∧ (913 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨3, 7, 12, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_914 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (914 + k₁ * (k₁ + 1) / 2).Prime ∧ (914 + k₂ * (k₂ + 1) / 2).Prime ∧ (914 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨5, 14, 45, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_915 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (915 + k₁ * (k₁ + 1) / 2).Prime ∧ (915 + k₂ * (k₂ + 1) / 2).Prime ∧ (915 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨16, 28, 43, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_916 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (916 + k₁ * (k₁ + 1) / 2).Prime ∧ (916 + k₂ * (k₂ + 1) / 2).Prime ∧ (916 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨2, 6, 10, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_917 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (917 + k₁ * (k₁ + 1) / 2).Prime ∧ (917 + k₂ * (k₂ + 1) / 2).Prime ∧ (917 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨8, 11, 23, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_918 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (918 + k₁ * (k₁ + 1) / 2).Prime ∧ (918 + k₂ * (k₂ + 1) / 2).Prime ∧ (918 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨1, 13, 22, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_919 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (919 + k₁ * (k₁ + 1) / 2).Prime ∧ (919 + k₂ * (k₂ + 1) / 2).Prime ∧ (919 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨4, 7, 12, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_920 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (920 + k₁ * (k₁ + 1) / 2).Prime ∧ (920 + k₂ * (k₂ + 1) / 2).Prime ∧ (920 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨6, 18, 21, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private theorem block_771_795 (n : ℕ) (hlo : 771 ≤ n) (hhi : n ≤ 795) (h0 : 1 ≤ n) :
    ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (n + k₁ * (k₁ + 1) / 2).Prime ∧ (n + k₂ * (k₂ + 1) / 2).Prime ∧ (n + k₃ * (k₃ + 1) / 2).Prime := by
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
private theorem block_796_820 (n : ℕ) (hlo : 796 ≤ n) (hhi : n ≤ 820) (h0 : 1 ≤ n) :
    ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (n + k₁ * (k₁ + 1) / 2).Prime ∧ (n + k₂ * (k₂ + 1) / 2).Prime ∧ (n + k₃ * (k₃ + 1) / 2).Prime := by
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
private theorem block_821_845 (n : ℕ) (hlo : 821 ≤ n) (hhi : n ≤ 845) (h0 : 1 ≤ n) :
    ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (n + k₁ * (k₁ + 1) / 2).Prime ∧ (n + k₂ * (k₂ + 1) / 2).Prime ∧ (n + k₃ * (k₃ + 1) / 2).Prime := by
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
private theorem block_846_870 (n : ℕ) (hlo : 846 ≤ n) (hhi : n ≤ 870) (h0 : 1 ≤ n) :
    ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (n + k₁ * (k₁ + 1) / 2).Prime ∧ (n + k₂ * (k₂ + 1) / 2).Prime ∧ (n + k₃ * (k₃ + 1) / 2).Prime := by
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
private theorem block_871_895 (n : ℕ) (hlo : 871 ≤ n) (hhi : n ≤ 895) (h0 : 1 ≤ n) :
    ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (n + k₁ * (k₁ + 1) / 2).Prime ∧ (n + k₂ * (k₂ + 1) / 2).Prime ∧ (n + k₃ * (k₃ + 1) / 2).Prime := by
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
private theorem block_896_920 (n : ℕ) (hlo : 896 ≤ n) (hhi : n ≤ 920) (h0 : 1 ≤ n) :
    ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (n + k₁ * (k₁ + 1) / 2).Prime ∧ (n + k₂ * (k₂ + 1) / 2).Prime ∧ (n + k₃ * (k₃ + 1) / 2).Prime := by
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

private theorem of_range (n : ℕ) (hlo : 771 ≤ n) (hN : n ≤ 920) (h0 : 1 ≤ n) :
    ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (n + k₁ * (k₁ + 1) / 2).Prime ∧ (n + k₂ * (k₂ + 1) / 2).Prime ∧ (n + k₃ * (k₃ + 1) / 2).Prime := by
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

def H1 : Prop := ∀ n : ℕ, 770 < n → n ≤ 920 → 1 ≤ n → ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (n + k₁ * (k₁ + 1) / 2).Prime ∧ (n + k₂ * (k₂ + 1) / 2).Prime ∧ (n + k₃ * (k₃ + 1) / 2).Prime

def H2 : Prop := ∀ n : ℕ, 920 < n → 1 ≤ n → ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (n + k₁ * (k₁ + 1) / 2).Prime ∧ (n + k₂ * (k₂ + 1) / 2).Prime ∧ (n + k₃ * (k₃ + 1) / 2).Prime

theorem H1_holds : H1 := by
  intro n hlo hhi h0
  have hl : 771 ≤ n := by omega
  exact of_range n hl hhi h0

theorem main : H1 → H2 → OMA.R_oeis_a249113_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 n hlo a0
  by_cases hle : n ≤ 920
  · exact h1 n hlo hle a0
  · exact h2 n (by omega) a0

end OMA.R_oeis_a249113_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

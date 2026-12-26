import OMAReductions.R_oeis_a155114_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
import Mathlib

/-! Threshold split for H2 of oeis-a155114.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1 at m = 900 (cases in [751, 900]). -/

namespace OMA.R_oeis_a155114_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

private lemma fib_1 : Nat.fib 1 = 1 := by decide
private lemma fib_3 : Nat.fib 3 = 2 := by decide
private lemma fib_4 : Nat.fib 4 = 3 := by decide
private lemma fib_5 : Nat.fib 5 = 5 := by decide
private lemma fib_6 : Nat.fib 6 = 8 := by decide
private lemma fib_7 : Nat.fib 7 = 13 := by decide
private lemma fib_8 : Nat.fib 8 = 21 := by decide
private lemma fib_9 : Nat.fib 9 = 34 := by decide
private lemma fib_10 : Nat.fib 10 = 55 := by decide
private lemma fib_11 : Nat.fib 11 = 89 := by decide
private lemma fib_12 : Nat.fib 12 = 144 := by decide
private lemma fib_14 : Nat.fib 14 = 377 := by decide

private theorem exists_751 :
    ∃ k j : ℕ, ∃ r : Fin 2, 0 < j ∧ (2 * (751 - (Nat.fib (3 * k + (r : ℕ) + 1) / 2 + Nat.fib j)) + 1).Prime :=
  ⟨0, 3, ⟨0, by decide⟩, by norm_num, by simp only [show 3 * 0 + (⟨0, by decide⟩ : Fin 2).val + 1 = 1 by rfl, fib_1, fib_3]; norm_num⟩
private theorem exists_752 :
    ∃ k j : ℕ, ∃ r : Fin 2, 0 < j ∧ (2 * (752 - (Nat.fib (3 * k + (r : ℕ) + 1) / 2 + Nat.fib j)) + 1).Prime :=
  ⟨0, 4, ⟨0, by decide⟩, by norm_num, by simp only [show 3 * 0 + (⟨0, by decide⟩ : Fin 2).val + 1 = 1 by rfl, fib_1, fib_4]; norm_num⟩
private theorem exists_753 :
    ∃ k j : ℕ, ∃ r : Fin 2, 0 < j ∧ (2 * (753 - (Nat.fib (3 * k + (r : ℕ) + 1) / 2 + Nat.fib j)) + 1).Prime :=
  ⟨0, 7, ⟨0, by decide⟩, by norm_num, by simp only [show 3 * 0 + (⟨0, by decide⟩ : Fin 2).val + 1 = 1 by rfl, fib_1, fib_7]; norm_num⟩
private theorem exists_754 :
    ∃ k j : ℕ, ∃ r : Fin 2, 0 < j ∧ (2 * (754 - (Nat.fib (3 * k + (r : ℕ) + 1) / 2 + Nat.fib j)) + 1).Prime :=
  ⟨0, 5, ⟨0, by decide⟩, by norm_num, by simp only [show 3 * 0 + (⟨0, by decide⟩ : Fin 2).val + 1 = 1 by rfl, fib_1, fib_5]; norm_num⟩
private theorem exists_755 :
    ∃ k j : ℕ, ∃ r : Fin 2, 0 < j ∧ (2 * (755 - (Nat.fib (3 * k + (r : ℕ) + 1) / 2 + Nat.fib j)) + 1).Prime :=
  ⟨0, 12, ⟨0, by decide⟩, by norm_num, by simp only [show 3 * 0 + (⟨0, by decide⟩ : Fin 2).val + 1 = 1 by rfl, fib_1, fib_12]; norm_num⟩
private theorem exists_756 :
    ∃ k j : ℕ, ∃ r : Fin 2, 0 < j ∧ (2 * (756 - (Nat.fib (3 * k + (r : ℕ) + 1) / 2 + Nat.fib j)) + 1).Prime :=
  ⟨0, 1, ⟨0, by decide⟩, by norm_num, by simp only [show 3 * 0 + (⟨0, by decide⟩ : Fin 2).val + 1 = 1 by rfl, fib_1, fib_1]; norm_num⟩
private theorem exists_757 :
    ∃ k j : ℕ, ∃ r : Fin 2, 0 < j ∧ (2 * (757 - (Nat.fib (3 * k + (r : ℕ) + 1) / 2 + Nat.fib j)) + 1).Prime :=
  ⟨0, 3, ⟨0, by decide⟩, by norm_num, by simp only [show 3 * 0 + (⟨0, by decide⟩ : Fin 2).val + 1 = 1 by rfl, fib_1, fib_3]; norm_num⟩
private theorem exists_758 :
    ∃ k j : ℕ, ∃ r : Fin 2, 0 < j ∧ (2 * (758 - (Nat.fib (3 * k + (r : ℕ) + 1) / 2 + Nat.fib j)) + 1).Prime :=
  ⟨0, 4, ⟨0, by decide⟩, by norm_num, by simp only [show 3 * 0 + (⟨0, by decide⟩ : Fin 2).val + 1 = 1 by rfl, fib_1, fib_4]; norm_num⟩
private theorem exists_759 :
    ∃ k j : ℕ, ∃ r : Fin 2, 0 < j ∧ (2 * (759 - (Nat.fib (3 * k + (r : ℕ) + 1) / 2 + Nat.fib j)) + 1).Prime :=
  ⟨0, 7, ⟨0, by decide⟩, by norm_num, by simp only [show 3 * 0 + (⟨0, by decide⟩ : Fin 2).val + 1 = 1 by rfl, fib_1, fib_7]; norm_num⟩
private theorem exists_760 :
    ∃ k j : ℕ, ∃ r : Fin 2, 0 < j ∧ (2 * (760 - (Nat.fib (3 * k + (r : ℕ) + 1) / 2 + Nat.fib j)) + 1).Prime :=
  ⟨0, 5, ⟨0, by decide⟩, by norm_num, by simp only [show 3 * 0 + (⟨0, by decide⟩ : Fin 2).val + 1 = 1 by rfl, fib_1, fib_5]; norm_num⟩
private theorem exists_761 :
    ∃ k j : ℕ, ∃ r : Fin 2, 0 < j ∧ (2 * (761 - (Nat.fib (3 * k + (r : ℕ) + 1) / 2 + Nat.fib j)) + 1).Prime :=
  ⟨0, 8, ⟨0, by decide⟩, by norm_num, by simp only [show 3 * 0 + (⟨0, by decide⟩ : Fin 2).val + 1 = 1 by rfl, fib_1, fib_8]; norm_num⟩
private theorem exists_762 :
    ∃ k j : ℕ, ∃ r : Fin 2, 0 < j ∧ (2 * (762 - (Nat.fib (3 * k + (r : ℕ) + 1) / 2 + Nat.fib j)) + 1).Prime :=
  ⟨0, 1, ⟨0, by decide⟩, by norm_num, by simp only [show 3 * 0 + (⟨0, by decide⟩ : Fin 2).val + 1 = 1 by rfl, fib_1, fib_1]; norm_num⟩
private theorem exists_763 :
    ∃ k j : ℕ, ∃ r : Fin 2, 0 < j ∧ (2 * (763 - (Nat.fib (3 * k + (r : ℕ) + 1) / 2 + Nat.fib j)) + 1).Prime :=
  ⟨0, 3, ⟨0, by decide⟩, by norm_num, by simp only [show 3 * 0 + (⟨0, by decide⟩ : Fin 2).val + 1 = 1 by rfl, fib_1, fib_3]; norm_num⟩
private theorem exists_764 :
    ∃ k j : ℕ, ∃ r : Fin 2, 0 < j ∧ (2 * (764 - (Nat.fib (3 * k + (r : ℕ) + 1) / 2 + Nat.fib j)) + 1).Prime :=
  ⟨0, 4, ⟨0, by decide⟩, by norm_num, by simp only [show 3 * 0 + (⟨0, by decide⟩ : Fin 2).val + 1 = 1 by rfl, fib_1, fib_4]; norm_num⟩
private theorem exists_765 :
    ∃ k j : ℕ, ∃ r : Fin 2, 0 < j ∧ (2 * (765 - (Nat.fib (3 * k + (r : ℕ) + 1) / 2 + Nat.fib j)) + 1).Prime :=
  ⟨0, 8, ⟨0, by decide⟩, by norm_num, by simp only [show 3 * 0 + (⟨0, by decide⟩ : Fin 2).val + 1 = 1 by rfl, fib_1, fib_8]; norm_num⟩
private theorem exists_766 :
    ∃ k j : ℕ, ∃ r : Fin 2, 0 < j ∧ (2 * (766 - (Nat.fib (3 * k + (r : ℕ) + 1) / 2 + Nat.fib j)) + 1).Prime :=
  ⟨0, 1, ⟨0, by decide⟩, by norm_num, by simp only [show 3 * 0 + (⟨0, by decide⟩ : Fin 2).val + 1 = 1 by rfl, fib_1, fib_1]; norm_num⟩
private theorem exists_767 :
    ∃ k j : ℕ, ∃ r : Fin 2, 0 < j ∧ (2 * (767 - (Nat.fib (3 * k + (r : ℕ) + 1) / 2 + Nat.fib j)) + 1).Prime :=
  ⟨0, 3, ⟨0, by decide⟩, by norm_num, by simp only [show 3 * 0 + (⟨0, by decide⟩ : Fin 2).val + 1 = 1 by rfl, fib_1, fib_3]; norm_num⟩
private theorem exists_768 :
    ∃ k j : ℕ, ∃ r : Fin 2, 0 < j ∧ (2 * (768 - (Nat.fib (3 * k + (r : ℕ) + 1) / 2 + Nat.fib j)) + 1).Prime :=
  ⟨0, 4, ⟨0, by decide⟩, by norm_num, by simp only [show 3 * 0 + (⟨0, by decide⟩ : Fin 2).val + 1 = 1 by rfl, fib_1, fib_4]; norm_num⟩
private theorem exists_769 :
    ∃ k j : ℕ, ∃ r : Fin 2, 0 < j ∧ (2 * (769 - (Nat.fib (3 * k + (r : ℕ) + 1) / 2 + Nat.fib j)) + 1).Prime :=
  ⟨0, 6, ⟨0, by decide⟩, by norm_num, by simp only [show 3 * 0 + (⟨0, by decide⟩ : Fin 2).val + 1 = 1 by rfl, fib_1, fib_6]; norm_num⟩
private theorem exists_770 :
    ∃ k j : ℕ, ∃ r : Fin 2, 0 < j ∧ (2 * (770 - (Nat.fib (3 * k + (r : ℕ) + 1) / 2 + Nat.fib j)) + 1).Prime :=
  ⟨0, 5, ⟨0, by decide⟩, by norm_num, by simp only [show 3 * 0 + (⟨0, by decide⟩ : Fin 2).val + 1 = 1 by rfl, fib_1, fib_5]; norm_num⟩
private theorem exists_771 :
    ∃ k j : ℕ, ∃ r : Fin 2, 0 < j ∧ (2 * (771 - (Nat.fib (3 * k + (r : ℕ) + 1) / 2 + Nat.fib j)) + 1).Prime :=
  ⟨0, 10, ⟨0, by decide⟩, by norm_num, by simp only [show 3 * 0 + (⟨0, by decide⟩ : Fin 2).val + 1 = 1 by rfl, fib_1, fib_10]; norm_num⟩
private theorem exists_772 :
    ∃ k j : ℕ, ∃ r : Fin 2, 0 < j ∧ (2 * (772 - (Nat.fib (3 * k + (r : ℕ) + 1) / 2 + Nat.fib j)) + 1).Prime :=
  ⟨0, 1, ⟨0, by decide⟩, by norm_num, by simp only [show 3 * 0 + (⟨0, by decide⟩ : Fin 2).val + 1 = 1 by rfl, fib_1, fib_1]; norm_num⟩
private theorem exists_773 :
    ∃ k j : ℕ, ∃ r : Fin 2, 0 < j ∧ (2 * (773 - (Nat.fib (3 * k + (r : ℕ) + 1) / 2 + Nat.fib j)) + 1).Prime :=
  ⟨0, 3, ⟨0, by decide⟩, by norm_num, by simp only [show 3 * 0 + (⟨0, by decide⟩ : Fin 2).val + 1 = 1 by rfl, fib_1, fib_3]; norm_num⟩
private theorem exists_774 :
    ∃ k j : ℕ, ∃ r : Fin 2, 0 < j ∧ (2 * (774 - (Nat.fib (3 * k + (r : ℕ) + 1) / 2 + Nat.fib j)) + 1).Prime :=
  ⟨0, 4, ⟨0, by decide⟩, by norm_num, by simp only [show 3 * 0 + (⟨0, by decide⟩ : Fin 2).val + 1 = 1 by rfl, fib_1, fib_4]; norm_num⟩
private theorem exists_775 :
    ∃ k j : ℕ, ∃ r : Fin 2, 0 < j ∧ (2 * (775 - (Nat.fib (3 * k + (r : ℕ) + 1) / 2 + Nat.fib j)) + 1).Prime :=
  ⟨0, 1, ⟨0, by decide⟩, by norm_num, by simp only [show 3 * 0 + (⟨0, by decide⟩ : Fin 2).val + 1 = 1 by rfl, fib_1, fib_1]; norm_num⟩
private theorem exists_776 :
    ∃ k j : ℕ, ∃ r : Fin 2, 0 < j ∧ (2 * (776 - (Nat.fib (3 * k + (r : ℕ) + 1) / 2 + Nat.fib j)) + 1).Prime :=
  ⟨0, 3, ⟨0, by decide⟩, by norm_num, by simp only [show 3 * 0 + (⟨0, by decide⟩ : Fin 2).val + 1 = 1 by rfl, fib_1, fib_3]; norm_num⟩
private theorem exists_777 :
    ∃ k j : ℕ, ∃ r : Fin 2, 0 < j ∧ (2 * (777 - (Nat.fib (3 * k + (r : ℕ) + 1) / 2 + Nat.fib j)) + 1).Prime :=
  ⟨0, 1, ⟨0, by decide⟩, by norm_num, by simp only [show 3 * 0 + (⟨0, by decide⟩ : Fin 2).val + 1 = 1 by rfl, fib_1, fib_1]; norm_num⟩
private theorem exists_778 :
    ∃ k j : ℕ, ∃ r : Fin 2, 0 < j ∧ (2 * (778 - (Nat.fib (3 * k + (r : ℕ) + 1) / 2 + Nat.fib j)) + 1).Prime :=
  ⟨0, 3, ⟨0, by decide⟩, by norm_num, by simp only [show 3 * 0 + (⟨0, by decide⟩ : Fin 2).val + 1 = 1 by rfl, fib_1, fib_3]; norm_num⟩
private theorem exists_779 :
    ∃ k j : ℕ, ∃ r : Fin 2, 0 < j ∧ (2 * (779 - (Nat.fib (3 * k + (r : ℕ) + 1) / 2 + Nat.fib j)) + 1).Prime :=
  ⟨0, 4, ⟨0, by decide⟩, by norm_num, by simp only [show 3 * 0 + (⟨0, by decide⟩ : Fin 2).val + 1 = 1 by rfl, fib_1, fib_4]; norm_num⟩
private theorem exists_780 :
    ∃ k j : ℕ, ∃ r : Fin 2, 0 < j ∧ (2 * (780 - (Nat.fib (3 * k + (r : ℕ) + 1) / 2 + Nat.fib j)) + 1).Prime :=
  ⟨0, 1, ⟨0, by decide⟩, by norm_num, by simp only [show 3 * 0 + (⟨0, by decide⟩ : Fin 2).val + 1 = 1 by rfl, fib_1, fib_1]; norm_num⟩
private theorem exists_781 :
    ∃ k j : ℕ, ∃ r : Fin 2, 0 < j ∧ (2 * (781 - (Nat.fib (3 * k + (r : ℕ) + 1) / 2 + Nat.fib j)) + 1).Prime :=
  ⟨0, 3, ⟨0, by decide⟩, by norm_num, by simp only [show 3 * 0 + (⟨0, by decide⟩ : Fin 2).val + 1 = 1 by rfl, fib_1, fib_3]; norm_num⟩
private theorem exists_782 :
    ∃ k j : ℕ, ∃ r : Fin 2, 0 < j ∧ (2 * (782 - (Nat.fib (3 * k + (r : ℕ) + 1) / 2 + Nat.fib j)) + 1).Prime :=
  ⟨0, 4, ⟨0, by decide⟩, by norm_num, by simp only [show 3 * 0 + (⟨0, by decide⟩ : Fin 2).val + 1 = 1 by rfl, fib_1, fib_4]; norm_num⟩
private theorem exists_783 :
    ∃ k j : ℕ, ∃ r : Fin 2, 0 < j ∧ (2 * (783 - (Nat.fib (3 * k + (r : ℕ) + 1) / 2 + Nat.fib j)) + 1).Prime :=
  ⟨0, 9, ⟨0, by decide⟩, by norm_num, by simp only [show 3 * 0 + (⟨0, by decide⟩ : Fin 2).val + 1 = 1 by rfl, fib_1, fib_9]; norm_num⟩
private theorem exists_784 :
    ∃ k j : ℕ, ∃ r : Fin 2, 0 < j ∧ (2 * (784 - (Nat.fib (3 * k + (r : ℕ) + 1) / 2 + Nat.fib j)) + 1).Prime :=
  ⟨0, 1, ⟨0, by decide⟩, by norm_num, by simp only [show 3 * 0 + (⟨0, by decide⟩ : Fin 2).val + 1 = 1 by rfl, fib_1, fib_1]; norm_num⟩
private theorem exists_785 :
    ∃ k j : ℕ, ∃ r : Fin 2, 0 < j ∧ (2 * (785 - (Nat.fib (3 * k + (r : ℕ) + 1) / 2 + Nat.fib j)) + 1).Prime :=
  ⟨0, 3, ⟨0, by decide⟩, by norm_num, by simp only [show 3 * 0 + (⟨0, by decide⟩ : Fin 2).val + 1 = 1 by rfl, fib_1, fib_3]; norm_num⟩
private theorem exists_786 :
    ∃ k j : ℕ, ∃ r : Fin 2, 0 < j ∧ (2 * (786 - (Nat.fib (3 * k + (r : ℕ) + 1) / 2 + Nat.fib j)) + 1).Prime :=
  ⟨0, 1, ⟨0, by decide⟩, by norm_num, by simp only [show 3 * 0 + (⟨0, by decide⟩ : Fin 2).val + 1 = 1 by rfl, fib_1, fib_1]; norm_num⟩
private theorem exists_787 :
    ∃ k j : ℕ, ∃ r : Fin 2, 0 < j ∧ (2 * (787 - (Nat.fib (3 * k + (r : ℕ) + 1) / 2 + Nat.fib j)) + 1).Prime :=
  ⟨0, 3, ⟨0, by decide⟩, by norm_num, by simp only [show 3 * 0 + (⟨0, by decide⟩ : Fin 2).val + 1 = 1 by rfl, fib_1, fib_3]; norm_num⟩
private theorem exists_788 :
    ∃ k j : ℕ, ∃ r : Fin 2, 0 < j ∧ (2 * (788 - (Nat.fib (3 * k + (r : ℕ) + 1) / 2 + Nat.fib j)) + 1).Prime :=
  ⟨0, 4, ⟨0, by decide⟩, by norm_num, by simp only [show 3 * 0 + (⟨0, by decide⟩ : Fin 2).val + 1 = 1 by rfl, fib_1, fib_4]; norm_num⟩
private theorem exists_789 :
    ∃ k j : ℕ, ∃ r : Fin 2, 0 < j ∧ (2 * (789 - (Nat.fib (3 * k + (r : ℕ) + 1) / 2 + Nat.fib j)) + 1).Prime :=
  ⟨0, 7, ⟨0, by decide⟩, by norm_num, by simp only [show 3 * 0 + (⟨0, by decide⟩ : Fin 2).val + 1 = 1 by rfl, fib_1, fib_7]; norm_num⟩
private theorem exists_790 :
    ∃ k j : ℕ, ∃ r : Fin 2, 0 < j ∧ (2 * (790 - (Nat.fib (3 * k + (r : ℕ) + 1) / 2 + Nat.fib j)) + 1).Prime :=
  ⟨0, 1, ⟨0, by decide⟩, by norm_num, by simp only [show 3 * 0 + (⟨0, by decide⟩ : Fin 2).val + 1 = 1 by rfl, fib_1, fib_1]; norm_num⟩
private theorem exists_791 :
    ∃ k j : ℕ, ∃ r : Fin 2, 0 < j ∧ (2 * (791 - (Nat.fib (3 * k + (r : ℕ) + 1) / 2 + Nat.fib j)) + 1).Prime :=
  ⟨0, 3, ⟨0, by decide⟩, by norm_num, by simp only [show 3 * 0 + (⟨0, by decide⟩ : Fin 2).val + 1 = 1 by rfl, fib_1, fib_3]; norm_num⟩
private theorem exists_792 :
    ∃ k j : ℕ, ∃ r : Fin 2, 0 < j ∧ (2 * (792 - (Nat.fib (3 * k + (r : ℕ) + 1) / 2 + Nat.fib j)) + 1).Prime :=
  ⟨0, 1, ⟨0, by decide⟩, by norm_num, by simp only [show 3 * 0 + (⟨0, by decide⟩ : Fin 2).val + 1 = 1 by rfl, fib_1, fib_1]; norm_num⟩
private theorem exists_793 :
    ∃ k j : ℕ, ∃ r : Fin 2, 0 < j ∧ (2 * (793 - (Nat.fib (3 * k + (r : ℕ) + 1) / 2 + Nat.fib j)) + 1).Prime :=
  ⟨0, 3, ⟨0, by decide⟩, by norm_num, by simp only [show 3 * 0 + (⟨0, by decide⟩ : Fin 2).val + 1 = 1 by rfl, fib_1, fib_3]; norm_num⟩
private theorem exists_794 :
    ∃ k j : ℕ, ∃ r : Fin 2, 0 < j ∧ (2 * (794 - (Nat.fib (3 * k + (r : ℕ) + 1) / 2 + Nat.fib j)) + 1).Prime :=
  ⟨0, 4, ⟨0, by decide⟩, by norm_num, by simp only [show 3 * 0 + (⟨0, by decide⟩ : Fin 2).val + 1 = 1 by rfl, fib_1, fib_4]; norm_num⟩
private theorem exists_795 :
    ∃ k j : ℕ, ∃ r : Fin 2, 0 < j ∧ (2 * (795 - (Nat.fib (3 * k + (r : ℕ) + 1) / 2 + Nat.fib j)) + 1).Prime :=
  ⟨0, 8, ⟨0, by decide⟩, by norm_num, by simp only [show 3 * 0 + (⟨0, by decide⟩ : Fin 2).val + 1 = 1 by rfl, fib_1, fib_8]; norm_num⟩
private theorem exists_796 :
    ∃ k j : ℕ, ∃ r : Fin 2, 0 < j ∧ (2 * (796 - (Nat.fib (3 * k + (r : ℕ) + 1) / 2 + Nat.fib j)) + 1).Prime :=
  ⟨0, 5, ⟨0, by decide⟩, by norm_num, by simp only [show 3 * 0 + (⟨0, by decide⟩ : Fin 2).val + 1 = 1 by rfl, fib_1, fib_5]; norm_num⟩
private theorem exists_797 :
    ∃ k j : ℕ, ∃ r : Fin 2, 0 < j ∧ (2 * (797 - (Nat.fib (3 * k + (r : ℕ) + 1) / 2 + Nat.fib j)) + 1).Prime :=
  ⟨0, 6, ⟨0, by decide⟩, by norm_num, by simp only [show 3 * 0 + (⟨0, by decide⟩ : Fin 2).val + 1 = 1 by rfl, fib_1, fib_6]; norm_num⟩
private theorem exists_798 :
    ∃ k j : ℕ, ∃ r : Fin 2, 0 < j ∧ (2 * (798 - (Nat.fib (3 * k + (r : ℕ) + 1) / 2 + Nat.fib j)) + 1).Prime :=
  ⟨0, 7, ⟨0, by decide⟩, by norm_num, by simp only [show 3 * 0 + (⟨0, by decide⟩ : Fin 2).val + 1 = 1 by rfl, fib_1, fib_7]; norm_num⟩
private theorem exists_799 :
    ∃ k j : ℕ, ∃ r : Fin 2, 0 < j ∧ (2 * (799 - (Nat.fib (3 * k + (r : ℕ) + 1) / 2 + Nat.fib j)) + 1).Prime :=
  ⟨0, 1, ⟨0, by decide⟩, by norm_num, by simp only [show 3 * 0 + (⟨0, by decide⟩ : Fin 2).val + 1 = 1 by rfl, fib_1, fib_1]; norm_num⟩
private theorem exists_800 :
    ∃ k j : ℕ, ∃ r : Fin 2, 0 < j ∧ (2 * (800 - (Nat.fib (3 * k + (r : ℕ) + 1) / 2 + Nat.fib j)) + 1).Prime :=
  ⟨0, 3, ⟨0, by decide⟩, by norm_num, by simp only [show 3 * 0 + (⟨0, by decide⟩ : Fin 2).val + 1 = 1 by rfl, fib_1, fib_3]; norm_num⟩
private theorem exists_801 :
    ∃ k j : ℕ, ∃ r : Fin 2, 0 < j ∧ (2 * (801 - (Nat.fib (3 * k + (r : ℕ) + 1) / 2 + Nat.fib j)) + 1).Prime :=
  ⟨0, 1, ⟨0, by decide⟩, by norm_num, by simp only [show 3 * 0 + (⟨0, by decide⟩ : Fin 2).val + 1 = 1 by rfl, fib_1, fib_1]; norm_num⟩
private theorem exists_802 :
    ∃ k j : ℕ, ∃ r : Fin 2, 0 < j ∧ (2 * (802 - (Nat.fib (3 * k + (r : ℕ) + 1) / 2 + Nat.fib j)) + 1).Prime :=
  ⟨0, 3, ⟨0, by decide⟩, by norm_num, by simp only [show 3 * 0 + (⟨0, by decide⟩ : Fin 2).val + 1 = 1 by rfl, fib_1, fib_3]; norm_num⟩
private theorem exists_803 :
    ∃ k j : ℕ, ∃ r : Fin 2, 0 < j ∧ (2 * (803 - (Nat.fib (3 * k + (r : ℕ) + 1) / 2 + Nat.fib j)) + 1).Prime :=
  ⟨0, 4, ⟨0, by decide⟩, by norm_num, by simp only [show 3 * 0 + (⟨0, by decide⟩ : Fin 2).val + 1 = 1 by rfl, fib_1, fib_4]; norm_num⟩
private theorem exists_804 :
    ∃ k j : ℕ, ∃ r : Fin 2, 0 < j ∧ (2 * (804 - (Nat.fib (3 * k + (r : ℕ) + 1) / 2 + Nat.fib j)) + 1).Prime :=
  ⟨0, 1, ⟨0, by decide⟩, by norm_num, by simp only [show 3 * 0 + (⟨0, by decide⟩ : Fin 2).val + 1 = 1 by rfl, fib_1, fib_1]; norm_num⟩
private theorem exists_805 :
    ∃ k j : ℕ, ∃ r : Fin 2, 0 < j ∧ (2 * (805 - (Nat.fib (3 * k + (r : ℕ) + 1) / 2 + Nat.fib j)) + 1).Prime :=
  ⟨0, 1, ⟨0, by decide⟩, by norm_num, by simp only [show 3 * 0 + (⟨0, by decide⟩ : Fin 2).val + 1 = 1 by rfl, fib_1, fib_1]; norm_num⟩
private theorem exists_806 :
    ∃ k j : ℕ, ∃ r : Fin 2, 0 < j ∧ (2 * (806 - (Nat.fib (3 * k + (r : ℕ) + 1) / 2 + Nat.fib j)) + 1).Prime :=
  ⟨0, 3, ⟨0, by decide⟩, by norm_num, by simp only [show 3 * 0 + (⟨0, by decide⟩ : Fin 2).val + 1 = 1 by rfl, fib_1, fib_3]; norm_num⟩
private theorem exists_807 :
    ∃ k j : ℕ, ∃ r : Fin 2, 0 < j ∧ (2 * (807 - (Nat.fib (3 * k + (r : ℕ) + 1) / 2 + Nat.fib j)) + 1).Prime :=
  ⟨0, 1, ⟨0, by decide⟩, by norm_num, by simp only [show 3 * 0 + (⟨0, by decide⟩ : Fin 2).val + 1 = 1 by rfl, fib_1, fib_1]; norm_num⟩
private theorem exists_808 :
    ∃ k j : ℕ, ∃ r : Fin 2, 0 < j ∧ (2 * (808 - (Nat.fib (3 * k + (r : ℕ) + 1) / 2 + Nat.fib j)) + 1).Prime :=
  ⟨0, 3, ⟨0, by decide⟩, by norm_num, by simp only [show 3 * 0 + (⟨0, by decide⟩ : Fin 2).val + 1 = 1 by rfl, fib_1, fib_3]; norm_num⟩
private theorem exists_809 :
    ∃ k j : ℕ, ∃ r : Fin 2, 0 < j ∧ (2 * (809 - (Nat.fib (3 * k + (r : ℕ) + 1) / 2 + Nat.fib j)) + 1).Prime :=
  ⟨0, 4, ⟨0, by decide⟩, by norm_num, by simp only [show 3 * 0 + (⟨0, by decide⟩ : Fin 2).val + 1 = 1 by rfl, fib_1, fib_4]; norm_num⟩
private theorem exists_810 :
    ∃ k j : ℕ, ∃ r : Fin 2, 0 < j ∧ (2 * (810 - (Nat.fib (3 * k + (r : ℕ) + 1) / 2 + Nat.fib j)) + 1).Prime :=
  ⟨0, 1, ⟨0, by decide⟩, by norm_num, by simp only [show 3 * 0 + (⟨0, by decide⟩ : Fin 2).val + 1 = 1 by rfl, fib_1, fib_1]; norm_num⟩
private theorem exists_811 :
    ∃ k j : ℕ, ∃ r : Fin 2, 0 < j ∧ (2 * (811 - (Nat.fib (3 * k + (r : ℕ) + 1) / 2 + Nat.fib j)) + 1).Prime :=
  ⟨0, 1, ⟨0, by decide⟩, by norm_num, by simp only [show 3 * 0 + (⟨0, by decide⟩ : Fin 2).val + 1 = 1 by rfl, fib_1, fib_1]; norm_num⟩
private theorem exists_812 :
    ∃ k j : ℕ, ∃ r : Fin 2, 0 < j ∧ (2 * (812 - (Nat.fib (3 * k + (r : ℕ) + 1) / 2 + Nat.fib j)) + 1).Prime :=
  ⟨0, 3, ⟨0, by decide⟩, by norm_num, by simp only [show 3 * 0 + (⟨0, by decide⟩ : Fin 2).val + 1 = 1 by rfl, fib_1, fib_3]; norm_num⟩
private theorem exists_813 :
    ∃ k j : ℕ, ∃ r : Fin 2, 0 < j ∧ (2 * (813 - (Nat.fib (3 * k + (r : ℕ) + 1) / 2 + Nat.fib j)) + 1).Prime :=
  ⟨0, 4, ⟨0, by decide⟩, by norm_num, by simp only [show 3 * 0 + (⟨0, by decide⟩ : Fin 2).val + 1 = 1 by rfl, fib_1, fib_4]; norm_num⟩
private theorem exists_814 :
    ∃ k j : ℕ, ∃ r : Fin 2, 0 < j ∧ (2 * (814 - (Nat.fib (3 * k + (r : ℕ) + 1) / 2 + Nat.fib j)) + 1).Prime :=
  ⟨0, 1, ⟨0, by decide⟩, by norm_num, by simp only [show 3 * 0 + (⟨0, by decide⟩ : Fin 2).val + 1 = 1 by rfl, fib_1, fib_1]; norm_num⟩
private theorem exists_815 :
    ∃ k j : ℕ, ∃ r : Fin 2, 0 < j ∧ (2 * (815 - (Nat.fib (3 * k + (r : ℕ) + 1) / 2 + Nat.fib j)) + 1).Prime :=
  ⟨0, 3, ⟨0, by decide⟩, by norm_num, by simp only [show 3 * 0 + (⟨0, by decide⟩ : Fin 2).val + 1 = 1 by rfl, fib_1, fib_3]; norm_num⟩
private theorem exists_816 :
    ∃ k j : ℕ, ∃ r : Fin 2, 0 < j ∧ (2 * (816 - (Nat.fib (3 * k + (r : ℕ) + 1) / 2 + Nat.fib j)) + 1).Prime :=
  ⟨0, 4, ⟨0, by decide⟩, by norm_num, by simp only [show 3 * 0 + (⟨0, by decide⟩ : Fin 2).val + 1 = 1 by rfl, fib_1, fib_4]; norm_num⟩
private theorem exists_817 :
    ∃ k j : ℕ, ∃ r : Fin 2, 0 < j ∧ (2 * (817 - (Nat.fib (3 * k + (r : ℕ) + 1) / 2 + Nat.fib j)) + 1).Prime :=
  ⟨0, 6, ⟨0, by decide⟩, by norm_num, by simp only [show 3 * 0 + (⟨0, by decide⟩ : Fin 2).val + 1 = 1 by rfl, fib_1, fib_6]; norm_num⟩
private theorem exists_818 :
    ∃ k j : ℕ, ∃ r : Fin 2, 0 < j ∧ (2 * (818 - (Nat.fib (3 * k + (r : ℕ) + 1) / 2 + Nat.fib j)) + 1).Prime :=
  ⟨0, 5, ⟨0, by decide⟩, by norm_num, by simp only [show 3 * 0 + (⟨0, by decide⟩ : Fin 2).val + 1 = 1 by rfl, fib_1, fib_5]; norm_num⟩
private theorem exists_819 :
    ∃ k j : ℕ, ∃ r : Fin 2, 0 < j ∧ (2 * (819 - (Nat.fib (3 * k + (r : ℕ) + 1) / 2 + Nat.fib j)) + 1).Prime :=
  ⟨0, 1, ⟨0, by decide⟩, by norm_num, by simp only [show 3 * 0 + (⟨0, by decide⟩ : Fin 2).val + 1 = 1 by rfl, fib_1, fib_1]; norm_num⟩
private theorem exists_820 :
    ∃ k j : ℕ, ∃ r : Fin 2, 0 < j ∧ (2 * (820 - (Nat.fib (3 * k + (r : ℕ) + 1) / 2 + Nat.fib j)) + 1).Prime :=
  ⟨0, 3, ⟨0, by decide⟩, by norm_num, by simp only [show 3 * 0 + (⟨0, by decide⟩ : Fin 2).val + 1 = 1 by rfl, fib_1, fib_3]; norm_num⟩
private theorem exists_821 :
    ∃ k j : ℕ, ∃ r : Fin 2, 0 < j ∧ (2 * (821 - (Nat.fib (3 * k + (r : ℕ) + 1) / 2 + Nat.fib j)) + 1).Prime :=
  ⟨0, 4, ⟨0, by decide⟩, by norm_num, by simp only [show 3 * 0 + (⟨0, by decide⟩ : Fin 2).val + 1 = 1 by rfl, fib_1, fib_4]; norm_num⟩
private theorem exists_822 :
    ∃ k j : ℕ, ∃ r : Fin 2, 0 < j ∧ (2 * (822 - (Nat.fib (3 * k + (r : ℕ) + 1) / 2 + Nat.fib j)) + 1).Prime :=
  ⟨0, 7, ⟨0, by decide⟩, by norm_num, by simp only [show 3 * 0 + (⟨0, by decide⟩ : Fin 2).val + 1 = 1 by rfl, fib_1, fib_7]; norm_num⟩
private theorem exists_823 :
    ∃ k j : ℕ, ∃ r : Fin 2, 0 < j ∧ (2 * (823 - (Nat.fib (3 * k + (r : ℕ) + 1) / 2 + Nat.fib j)) + 1).Prime :=
  ⟨0, 5, ⟨0, by decide⟩, by norm_num, by simp only [show 3 * 0 + (⟨0, by decide⟩ : Fin 2).val + 1 = 1 by rfl, fib_1, fib_5]; norm_num⟩
private theorem exists_824 :
    ∃ k j : ℕ, ∃ r : Fin 2, 0 < j ∧ (2 * (824 - (Nat.fib (3 * k + (r : ℕ) + 1) / 2 + Nat.fib j)) + 1).Prime :=
  ⟨0, 8, ⟨0, by decide⟩, by norm_num, by simp only [show 3 * 0 + (⟨0, by decide⟩ : Fin 2).val + 1 = 1 by rfl, fib_1, fib_8]; norm_num⟩
private theorem exists_825 :
    ∃ k j : ℕ, ∃ r : Fin 2, 0 < j ∧ (2 * (825 - (Nat.fib (3 * k + (r : ℕ) + 1) / 2 + Nat.fib j)) + 1).Prime :=
  ⟨0, 8, ⟨0, by decide⟩, by norm_num, by simp only [show 3 * 0 + (⟨0, by decide⟩ : Fin 2).val + 1 = 1 by rfl, fib_1, fib_8]; norm_num⟩
private theorem exists_826 :
    ∃ k j : ℕ, ∃ r : Fin 2, 0 < j ∧ (2 * (826 - (Nat.fib (3 * k + (r : ℕ) + 1) / 2 + Nat.fib j)) + 1).Prime :=
  ⟨0, 6, ⟨0, by decide⟩, by norm_num, by simp only [show 3 * 0 + (⟨0, by decide⟩ : Fin 2).val + 1 = 1 by rfl, fib_1, fib_6]; norm_num⟩
private theorem exists_827 :
    ∃ k j : ℕ, ∃ r : Fin 2, 0 < j ∧ (2 * (827 - (Nat.fib (3 * k + (r : ℕ) + 1) / 2 + Nat.fib j)) + 1).Prime :=
  ⟨0, 8, ⟨0, by decide⟩, by norm_num, by simp only [show 3 * 0 + (⟨0, by decide⟩ : Fin 2).val + 1 = 1 by rfl, fib_1, fib_8]; norm_num⟩
private theorem exists_828 :
    ∃ k j : ℕ, ∃ r : Fin 2, 0 < j ∧ (2 * (828 - (Nat.fib (3 * k + (r : ℕ) + 1) / 2 + Nat.fib j)) + 1).Prime :=
  ⟨1, 8, ⟨0, by decide⟩, by norm_num, by simp only [show 3 * 1 + (⟨0, by decide⟩ : Fin 2).val + 1 = 4 by rfl, fib_4, fib_8]; norm_num⟩
private theorem exists_829 :
    ∃ k j : ℕ, ∃ r : Fin 2, 0 < j ∧ (2 * (829 - (Nat.fib (3 * k + (r : ℕ) + 1) / 2 + Nat.fib j)) + 1).Prime :=
  ⟨0, 1, ⟨0, by decide⟩, by norm_num, by simp only [show 3 * 0 + (⟨0, by decide⟩ : Fin 2).val + 1 = 1 by rfl, fib_1, fib_1]; norm_num⟩
private theorem exists_830 :
    ∃ k j : ℕ, ∃ r : Fin 2, 0 < j ∧ (2 * (830 - (Nat.fib (3 * k + (r : ℕ) + 1) / 2 + Nat.fib j)) + 1).Prime :=
  ⟨0, 3, ⟨0, by decide⟩, by norm_num, by simp only [show 3 * 0 + (⟨0, by decide⟩ : Fin 2).val + 1 = 1 by rfl, fib_1, fib_3]; norm_num⟩
private theorem exists_831 :
    ∃ k j : ℕ, ∃ r : Fin 2, 0 < j ∧ (2 * (831 - (Nat.fib (3 * k + (r : ℕ) + 1) / 2 + Nat.fib j)) + 1).Prime :=
  ⟨0, 4, ⟨0, by decide⟩, by norm_num, by simp only [show 3 * 0 + (⟨0, by decide⟩ : Fin 2).val + 1 = 1 by rfl, fib_1, fib_4]; norm_num⟩
private theorem exists_832 :
    ∃ k j : ℕ, ∃ r : Fin 2, 0 < j ∧ (2 * (832 - (Nat.fib (3 * k + (r : ℕ) + 1) / 2 + Nat.fib j)) + 1).Prime :=
  ⟨0, 1, ⟨0, by decide⟩, by norm_num, by simp only [show 3 * 0 + (⟨0, by decide⟩ : Fin 2).val + 1 = 1 by rfl, fib_1, fib_1]; norm_num⟩
private theorem exists_833 :
    ∃ k j : ℕ, ∃ r : Fin 2, 0 < j ∧ (2 * (833 - (Nat.fib (3 * k + (r : ℕ) + 1) / 2 + Nat.fib j)) + 1).Prime :=
  ⟨0, 3, ⟨0, by decide⟩, by norm_num, by simp only [show 3 * 0 + (⟨0, by decide⟩ : Fin 2).val + 1 = 1 by rfl, fib_1, fib_3]; norm_num⟩
private theorem exists_834 :
    ∃ k j : ℕ, ∃ r : Fin 2, 0 < j ∧ (2 * (834 - (Nat.fib (3 * k + (r : ℕ) + 1) / 2 + Nat.fib j)) + 1).Prime :=
  ⟨0, 1, ⟨0, by decide⟩, by norm_num, by simp only [show 3 * 0 + (⟨0, by decide⟩ : Fin 2).val + 1 = 1 by rfl, fib_1, fib_1]; norm_num⟩
private theorem exists_835 :
    ∃ k j : ℕ, ∃ r : Fin 2, 0 < j ∧ (2 * (835 - (Nat.fib (3 * k + (r : ℕ) + 1) / 2 + Nat.fib j)) + 1).Prime :=
  ⟨0, 1, ⟨0, by decide⟩, by norm_num, by simp only [show 3 * 0 + (⟨0, by decide⟩ : Fin 2).val + 1 = 1 by rfl, fib_1, fib_1]; norm_num⟩
private theorem exists_836 :
    ∃ k j : ℕ, ∃ r : Fin 2, 0 < j ∧ (2 * (836 - (Nat.fib (3 * k + (r : ℕ) + 1) / 2 + Nat.fib j)) + 1).Prime :=
  ⟨0, 3, ⟨0, by decide⟩, by norm_num, by simp only [show 3 * 0 + (⟨0, by decide⟩ : Fin 2).val + 1 = 1 by rfl, fib_1, fib_3]; norm_num⟩
private theorem exists_837 :
    ∃ k j : ℕ, ∃ r : Fin 2, 0 < j ∧ (2 * (837 - (Nat.fib (3 * k + (r : ℕ) + 1) / 2 + Nat.fib j)) + 1).Prime :=
  ⟨0, 4, ⟨0, by decide⟩, by norm_num, by simp only [show 3 * 0 + (⟨0, by decide⟩ : Fin 2).val + 1 = 1 by rfl, fib_1, fib_4]; norm_num⟩
private theorem exists_838 :
    ∃ k j : ℕ, ∃ r : Fin 2, 0 < j ∧ (2 * (838 - (Nat.fib (3 * k + (r : ℕ) + 1) / 2 + Nat.fib j)) + 1).Prime :=
  ⟨0, 5, ⟨0, by decide⟩, by norm_num, by simp only [show 3 * 0 + (⟨0, by decide⟩ : Fin 2).val + 1 = 1 by rfl, fib_1, fib_5]; norm_num⟩
private theorem exists_839 :
    ∃ k j : ℕ, ∃ r : Fin 2, 0 < j ∧ (2 * (839 - (Nat.fib (3 * k + (r : ℕ) + 1) / 2 + Nat.fib j)) + 1).Prime :=
  ⟨0, 5, ⟨0, by decide⟩, by norm_num, by simp only [show 3 * 0 + (⟨0, by decide⟩ : Fin 2).val + 1 = 1 by rfl, fib_1, fib_5]; norm_num⟩
private theorem exists_840 :
    ∃ k j : ℕ, ∃ r : Fin 2, 0 < j ∧ (2 * (840 - (Nat.fib (3 * k + (r : ℕ) + 1) / 2 + Nat.fib j)) + 1).Prime :=
  ⟨0, 9, ⟨0, by decide⟩, by norm_num, by simp only [show 3 * 0 + (⟨0, by decide⟩ : Fin 2).val + 1 = 1 by rfl, fib_1, fib_9]; norm_num⟩
private theorem exists_841 :
    ∃ k j : ℕ, ∃ r : Fin 2, 0 < j ∧ (2 * (841 - (Nat.fib (3 * k + (r : ℕ) + 1) / 2 + Nat.fib j)) + 1).Prime :=
  ⟨0, 6, ⟨0, by decide⟩, by norm_num, by simp only [show 3 * 0 + (⟨0, by decide⟩ : Fin 2).val + 1 = 1 by rfl, fib_1, fib_6]; norm_num⟩
private theorem exists_842 :
    ∃ k j : ℕ, ∃ r : Fin 2, 0 < j ∧ (2 * (842 - (Nat.fib (3 * k + (r : ℕ) + 1) / 2 + Nat.fib j)) + 1).Prime :=
  ⟨0, 6, ⟨0, by decide⟩, by norm_num, by simp only [show 3 * 0 + (⟨0, by decide⟩ : Fin 2).val + 1 = 1 by rfl, fib_1, fib_6]; norm_num⟩
private theorem exists_843 :
    ∃ k j : ℕ, ∃ r : Fin 2, 0 < j ∧ (2 * (843 - (Nat.fib (3 * k + (r : ℕ) + 1) / 2 + Nat.fib j)) + 1).Prime :=
  ⟨0, 9, ⟨0, by decide⟩, by norm_num, by simp only [show 3 * 0 + (⟨0, by decide⟩ : Fin 2).val + 1 = 1 by rfl, fib_1, fib_9]; norm_num⟩
private theorem exists_844 :
    ∃ k j : ℕ, ∃ r : Fin 2, 0 < j ∧ (2 * (844 - (Nat.fib (3 * k + (r : ℕ) + 1) / 2 + Nat.fib j)) + 1).Prime :=
  ⟨0, 7, ⟨0, by decide⟩, by norm_num, by simp only [show 3 * 0 + (⟨0, by decide⟩ : Fin 2).val + 1 = 1 by rfl, fib_1, fib_7]; norm_num⟩
private theorem exists_845 :
    ∃ k j : ℕ, ∃ r : Fin 2, 0 < j ∧ (2 * (845 - (Nat.fib (3 * k + (r : ℕ) + 1) / 2 + Nat.fib j)) + 1).Prime :=
  ⟨0, 14, ⟨0, by decide⟩, by norm_num, by simp only [show 3 * 0 + (⟨0, by decide⟩ : Fin 2).val + 1 = 1 by rfl, fib_1, fib_14]; norm_num⟩
private theorem exists_846 :
    ∃ k j : ℕ, ∃ r : Fin 2, 0 < j ∧ (2 * (846 - (Nat.fib (3 * k + (r : ℕ) + 1) / 2 + Nat.fib j)) + 1).Prime :=
  ⟨0, 7, ⟨0, by decide⟩, by norm_num, by simp only [show 3 * 0 + (⟨0, by decide⟩ : Fin 2).val + 1 = 1 by rfl, fib_1, fib_7]; norm_num⟩
private theorem exists_847 :
    ∃ k j : ℕ, ∃ r : Fin 2, 0 < j ∧ (2 * (847 - (Nat.fib (3 * k + (r : ℕ) + 1) / 2 + Nat.fib j)) + 1).Prime :=
  ⟨0, 1, ⟨0, by decide⟩, by norm_num, by simp only [show 3 * 0 + (⟨0, by decide⟩ : Fin 2).val + 1 = 1 by rfl, fib_1, fib_1]; norm_num⟩
private theorem exists_848 :
    ∃ k j : ℕ, ∃ r : Fin 2, 0 < j ∧ (2 * (848 - (Nat.fib (3 * k + (r : ℕ) + 1) / 2 + Nat.fib j)) + 1).Prime :=
  ⟨0, 3, ⟨0, by decide⟩, by norm_num, by simp only [show 3 * 0 + (⟨0, by decide⟩ : Fin 2).val + 1 = 1 by rfl, fib_1, fib_3]; norm_num⟩
private theorem exists_849 :
    ∃ k j : ℕ, ∃ r : Fin 2, 0 < j ∧ (2 * (849 - (Nat.fib (3 * k + (r : ℕ) + 1) / 2 + Nat.fib j)) + 1).Prime :=
  ⟨0, 1, ⟨0, by decide⟩, by norm_num, by simp only [show 3 * 0 + (⟨0, by decide⟩ : Fin 2).val + 1 = 1 by rfl, fib_1, fib_1]; norm_num⟩
private theorem exists_850 :
    ∃ k j : ℕ, ∃ r : Fin 2, 0 < j ∧ (2 * (850 - (Nat.fib (3 * k + (r : ℕ) + 1) / 2 + Nat.fib j)) + 1).Prime :=
  ⟨0, 1, ⟨0, by decide⟩, by norm_num, by simp only [show 3 * 0 + (⟨0, by decide⟩ : Fin 2).val + 1 = 1 by rfl, fib_1, fib_1]; norm_num⟩
private theorem exists_851 :
    ∃ k j : ℕ, ∃ r : Fin 2, 0 < j ∧ (2 * (851 - (Nat.fib (3 * k + (r : ℕ) + 1) / 2 + Nat.fib j)) + 1).Prime :=
  ⟨0, 3, ⟨0, by decide⟩, by norm_num, by simp only [show 3 * 0 + (⟨0, by decide⟩ : Fin 2).val + 1 = 1 by rfl, fib_1, fib_3]; norm_num⟩
private theorem exists_852 :
    ∃ k j : ℕ, ∃ r : Fin 2, 0 < j ∧ (2 * (852 - (Nat.fib (3 * k + (r : ℕ) + 1) / 2 + Nat.fib j)) + 1).Prime :=
  ⟨0, 4, ⟨0, by decide⟩, by norm_num, by simp only [show 3 * 0 + (⟨0, by decide⟩ : Fin 2).val + 1 = 1 by rfl, fib_1, fib_4]; norm_num⟩
private theorem exists_853 :
    ∃ k j : ℕ, ∃ r : Fin 2, 0 < j ∧ (2 * (853 - (Nat.fib (3 * k + (r : ℕ) + 1) / 2 + Nat.fib j)) + 1).Prime :=
  ⟨0, 5, ⟨0, by decide⟩, by norm_num, by simp only [show 3 * 0 + (⟨0, by decide⟩ : Fin 2).val + 1 = 1 by rfl, fib_1, fib_5]; norm_num⟩
private theorem exists_854 :
    ∃ k j : ℕ, ∃ r : Fin 2, 0 < j ∧ (2 * (854 - (Nat.fib (3 * k + (r : ℕ) + 1) / 2 + Nat.fib j)) + 1).Prime :=
  ⟨0, 5, ⟨0, by decide⟩, by norm_num, by simp only [show 3 * 0 + (⟨0, by decide⟩ : Fin 2).val + 1 = 1 by rfl, fib_1, fib_5]; norm_num⟩
private theorem exists_855 :
    ∃ k j : ℕ, ∃ r : Fin 2, 0 < j ∧ (2 * (855 - (Nat.fib (3 * k + (r : ℕ) + 1) / 2 + Nat.fib j)) + 1).Prime :=
  ⟨0, 1, ⟨0, by decide⟩, by norm_num, by simp only [show 3 * 0 + (⟨0, by decide⟩ : Fin 2).val + 1 = 1 by rfl, fib_1, fib_1]; norm_num⟩
private theorem exists_856 :
    ∃ k j : ℕ, ∃ r : Fin 2, 0 < j ∧ (2 * (856 - (Nat.fib (3 * k + (r : ℕ) + 1) / 2 + Nat.fib j)) + 1).Prime :=
  ⟨0, 3, ⟨0, by decide⟩, by norm_num, by simp only [show 3 * 0 + (⟨0, by decide⟩ : Fin 2).val + 1 = 1 by rfl, fib_1, fib_3]; norm_num⟩
private theorem exists_857 :
    ∃ k j : ℕ, ∃ r : Fin 2, 0 < j ∧ (2 * (857 - (Nat.fib (3 * k + (r : ℕ) + 1) / 2 + Nat.fib j)) + 1).Prime :=
  ⟨0, 4, ⟨0, by decide⟩, by norm_num, by simp only [show 3 * 0 + (⟨0, by decide⟩ : Fin 2).val + 1 = 1 by rfl, fib_1, fib_4]; norm_num⟩
private theorem exists_858 :
    ∃ k j : ℕ, ∃ r : Fin 2, 0 < j ∧ (2 * (858 - (Nat.fib (3 * k + (r : ℕ) + 1) / 2 + Nat.fib j)) + 1).Prime :=
  ⟨0, 10, ⟨0, by decide⟩, by norm_num, by simp only [show 3 * 0 + (⟨0, by decide⟩ : Fin 2).val + 1 = 1 by rfl, fib_1, fib_10]; norm_num⟩
private theorem exists_859 :
    ∃ k j : ℕ, ∃ r : Fin 2, 0 < j ∧ (2 * (859 - (Nat.fib (3 * k + (r : ℕ) + 1) / 2 + Nat.fib j)) + 1).Prime :=
  ⟨0, 5, ⟨0, by decide⟩, by norm_num, by simp only [show 3 * 0 + (⟨0, by decide⟩ : Fin 2).val + 1 = 1 by rfl, fib_1, fib_5]; norm_num⟩
private theorem exists_860 :
    ∃ k j : ℕ, ∃ r : Fin 2, 0 < j ∧ (2 * (860 - (Nat.fib (3 * k + (r : ℕ) + 1) / 2 + Nat.fib j)) + 1).Prime :=
  ⟨0, 11, ⟨0, by decide⟩, by norm_num, by simp only [show 3 * 0 + (⟨0, by decide⟩ : Fin 2).val + 1 = 1 by rfl, fib_1, fib_11]; norm_num⟩
private theorem exists_861 :
    ∃ k j : ℕ, ∃ r : Fin 2, 0 < j ∧ (2 * (861 - (Nat.fib (3 * k + (r : ℕ) + 1) / 2 + Nat.fib j)) + 1).Prime :=
  ⟨0, 1, ⟨0, by decide⟩, by norm_num, by simp only [show 3 * 0 + (⟨0, by decide⟩ : Fin 2).val + 1 = 1 by rfl, fib_1, fib_1]; norm_num⟩
private theorem exists_862 :
    ∃ k j : ℕ, ∃ r : Fin 2, 0 < j ∧ (2 * (862 - (Nat.fib (3 * k + (r : ℕ) + 1) / 2 + Nat.fib j)) + 1).Prime :=
  ⟨0, 1, ⟨0, by decide⟩, by norm_num, by simp only [show 3 * 0 + (⟨0, by decide⟩ : Fin 2).val + 1 = 1 by rfl, fib_1, fib_1]; norm_num⟩
private theorem exists_863 :
    ∃ k j : ℕ, ∃ r : Fin 2, 0 < j ∧ (2 * (863 - (Nat.fib (3 * k + (r : ℕ) + 1) / 2 + Nat.fib j)) + 1).Prime :=
  ⟨0, 3, ⟨0, by decide⟩, by norm_num, by simp only [show 3 * 0 + (⟨0, by decide⟩ : Fin 2).val + 1 = 1 by rfl, fib_1, fib_3]; norm_num⟩
private theorem exists_864 :
    ∃ k j : ℕ, ∃ r : Fin 2, 0 < j ∧ (2 * (864 - (Nat.fib (3 * k + (r : ℕ) + 1) / 2 + Nat.fib j)) + 1).Prime :=
  ⟨0, 4, ⟨0, by decide⟩, by norm_num, by simp only [show 3 * 0 + (⟨0, by decide⟩ : Fin 2).val + 1 = 1 by rfl, fib_1, fib_4]; norm_num⟩
private theorem exists_865 :
    ∃ k j : ℕ, ∃ r : Fin 2, 0 < j ∧ (2 * (865 - (Nat.fib (3 * k + (r : ℕ) + 1) / 2 + Nat.fib j)) + 1).Prime :=
  ⟨0, 5, ⟨0, by decide⟩, by norm_num, by simp only [show 3 * 0 + (⟨0, by decide⟩ : Fin 2).val + 1 = 1 by rfl, fib_1, fib_5]; norm_num⟩
private theorem exists_866 :
    ∃ k j : ℕ, ∃ r : Fin 2, 0 < j ∧ (2 * (866 - (Nat.fib (3 * k + (r : ℕ) + 1) / 2 + Nat.fib j)) + 1).Prime :=
  ⟨0, 5, ⟨0, by decide⟩, by norm_num, by simp only [show 3 * 0 + (⟨0, by decide⟩ : Fin 2).val + 1 = 1 by rfl, fib_1, fib_5]; norm_num⟩
private theorem exists_867 :
    ∃ k j : ℕ, ∃ r : Fin 2, 0 < j ∧ (2 * (867 - (Nat.fib (3 * k + (r : ℕ) + 1) / 2 + Nat.fib j)) + 1).Prime :=
  ⟨0, 1, ⟨0, by decide⟩, by norm_num, by simp only [show 3 * 0 + (⟨0, by decide⟩ : Fin 2).val + 1 = 1 by rfl, fib_1, fib_1]; norm_num⟩
private theorem exists_868 :
    ∃ k j : ℕ, ∃ r : Fin 2, 0 < j ∧ (2 * (868 - (Nat.fib (3 * k + (r : ℕ) + 1) / 2 + Nat.fib j)) + 1).Prime :=
  ⟨0, 3, ⟨0, by decide⟩, by norm_num, by simp only [show 3 * 0 + (⟨0, by decide⟩ : Fin 2).val + 1 = 1 by rfl, fib_1, fib_3]; norm_num⟩
private theorem exists_869 :
    ∃ k j : ℕ, ∃ r : Fin 2, 0 < j ∧ (2 * (869 - (Nat.fib (3 * k + (r : ℕ) + 1) / 2 + Nat.fib j)) + 1).Prime :=
  ⟨0, 4, ⟨0, by decide⟩, by norm_num, by simp only [show 3 * 0 + (⟨0, by decide⟩ : Fin 2).val + 1 = 1 by rfl, fib_1, fib_4]; norm_num⟩
private theorem exists_870 :
    ∃ k j : ℕ, ∃ r : Fin 2, 0 < j ∧ (2 * (870 - (Nat.fib (3 * k + (r : ℕ) + 1) / 2 + Nat.fib j)) + 1).Prime :=
  ⟨0, 8, ⟨0, by decide⟩, by norm_num, by simp only [show 3 * 0 + (⟨0, by decide⟩ : Fin 2).val + 1 = 1 by rfl, fib_1, fib_8]; norm_num⟩
private theorem exists_871 :
    ∃ k j : ℕ, ∃ r : Fin 2, 0 < j ∧ (2 * (871 - (Nat.fib (3 * k + (r : ℕ) + 1) / 2 + Nat.fib j)) + 1).Prime :=
  ⟨0, 1, ⟨0, by decide⟩, by norm_num, by simp only [show 3 * 0 + (⟨0, by decide⟩ : Fin 2).val + 1 = 1 by rfl, fib_1, fib_1]; norm_num⟩
private theorem exists_872 :
    ∃ k j : ℕ, ∃ r : Fin 2, 0 < j ∧ (2 * (872 - (Nat.fib (3 * k + (r : ℕ) + 1) / 2 + Nat.fib j)) + 1).Prime :=
  ⟨0, 3, ⟨0, by decide⟩, by norm_num, by simp only [show 3 * 0 + (⟨0, by decide⟩ : Fin 2).val + 1 = 1 by rfl, fib_1, fib_3]; norm_num⟩
private theorem exists_873 :
    ∃ k j : ℕ, ∃ r : Fin 2, 0 < j ∧ (2 * (873 - (Nat.fib (3 * k + (r : ℕ) + 1) / 2 + Nat.fib j)) + 1).Prime :=
  ⟨0, 4, ⟨0, by decide⟩, by norm_num, by simp only [show 3 * 0 + (⟨0, by decide⟩ : Fin 2).val + 1 = 1 by rfl, fib_1, fib_4]; norm_num⟩
private theorem exists_874 :
    ∃ k j : ℕ, ∃ r : Fin 2, 0 < j ∧ (2 * (874 - (Nat.fib (3 * k + (r : ℕ) + 1) / 2 + Nat.fib j)) + 1).Prime :=
  ⟨0, 1, ⟨0, by decide⟩, by norm_num, by simp only [show 3 * 0 + (⟨0, by decide⟩ : Fin 2).val + 1 = 1 by rfl, fib_1, fib_1]; norm_num⟩
private theorem exists_875 :
    ∃ k j : ℕ, ∃ r : Fin 2, 0 < j ∧ (2 * (875 - (Nat.fib (3 * k + (r : ℕ) + 1) / 2 + Nat.fib j)) + 1).Prime :=
  ⟨0, 3, ⟨0, by decide⟩, by norm_num, by simp only [show 3 * 0 + (⟨0, by decide⟩ : Fin 2).val + 1 = 1 by rfl, fib_1, fib_3]; norm_num⟩
private theorem exists_876 :
    ∃ k j : ℕ, ∃ r : Fin 2, 0 < j ∧ (2 * (876 - (Nat.fib (3 * k + (r : ℕ) + 1) / 2 + Nat.fib j)) + 1).Prime :=
  ⟨0, 4, ⟨0, by decide⟩, by norm_num, by simp only [show 3 * 0 + (⟨0, by decide⟩ : Fin 2).val + 1 = 1 by rfl, fib_1, fib_4]; norm_num⟩
private theorem exists_877 :
    ∃ k j : ℕ, ∃ r : Fin 2, 0 < j ∧ (2 * (877 - (Nat.fib (3 * k + (r : ℕ) + 1) / 2 + Nat.fib j)) + 1).Prime :=
  ⟨0, 1, ⟨0, by decide⟩, by norm_num, by simp only [show 3 * 0 + (⟨0, by decide⟩ : Fin 2).val + 1 = 1 by rfl, fib_1, fib_1]; norm_num⟩
private theorem exists_878 :
    ∃ k j : ℕ, ∃ r : Fin 2, 0 < j ∧ (2 * (878 - (Nat.fib (3 * k + (r : ℕ) + 1) / 2 + Nat.fib j)) + 1).Prime :=
  ⟨0, 3, ⟨0, by decide⟩, by norm_num, by simp only [show 3 * 0 + (⟨0, by decide⟩ : Fin 2).val + 1 = 1 by rfl, fib_1, fib_3]; norm_num⟩
private theorem exists_879 :
    ∃ k j : ℕ, ∃ r : Fin 2, 0 < j ∧ (2 * (879 - (Nat.fib (3 * k + (r : ℕ) + 1) / 2 + Nat.fib j)) + 1).Prime :=
  ⟨0, 4, ⟨0, by decide⟩, by norm_num, by simp only [show 3 * 0 + (⟨0, by decide⟩ : Fin 2).val + 1 = 1 by rfl, fib_1, fib_4]; norm_num⟩
private theorem exists_880 :
    ∃ k j : ℕ, ∃ r : Fin 2, 0 < j ∧ (2 * (880 - (Nat.fib (3 * k + (r : ℕ) + 1) / 2 + Nat.fib j)) + 1).Prime :=
  ⟨0, 1, ⟨0, by decide⟩, by norm_num, by simp only [show 3 * 0 + (⟨0, by decide⟩ : Fin 2).val + 1 = 1 by rfl, fib_1, fib_1]; norm_num⟩
private theorem exists_881 :
    ∃ k j : ℕ, ∃ r : Fin 2, 0 < j ∧ (2 * (881 - (Nat.fib (3 * k + (r : ℕ) + 1) / 2 + Nat.fib j)) + 1).Prime :=
  ⟨0, 3, ⟨0, by decide⟩, by norm_num, by simp only [show 3 * 0 + (⟨0, by decide⟩ : Fin 2).val + 1 = 1 by rfl, fib_1, fib_3]; norm_num⟩
private theorem exists_882 :
    ∃ k j : ℕ, ∃ r : Fin 2, 0 < j ∧ (2 * (882 - (Nat.fib (3 * k + (r : ℕ) + 1) / 2 + Nat.fib j)) + 1).Prime :=
  ⟨0, 4, ⟨0, by decide⟩, by norm_num, by simp only [show 3 * 0 + (⟨0, by decide⟩ : Fin 2).val + 1 = 1 by rfl, fib_1, fib_4]; norm_num⟩
private theorem exists_883 :
    ∃ k j : ℕ, ∃ r : Fin 2, 0 < j ∧ (2 * (883 - (Nat.fib (3 * k + (r : ℕ) + 1) / 2 + Nat.fib j)) + 1).Prime :=
  ⟨0, 7, ⟨0, by decide⟩, by norm_num, by simp only [show 3 * 0 + (⟨0, by decide⟩ : Fin 2).val + 1 = 1 by rfl, fib_1, fib_7]; norm_num⟩
private theorem exists_884 :
    ∃ k j : ℕ, ∃ r : Fin 2, 0 < j ∧ (2 * (884 - (Nat.fib (3 * k + (r : ℕ) + 1) / 2 + Nat.fib j)) + 1).Prime :=
  ⟨0, 5, ⟨0, by decide⟩, by norm_num, by simp only [show 3 * 0 + (⟨0, by decide⟩ : Fin 2).val + 1 = 1 by rfl, fib_1, fib_5]; norm_num⟩
private theorem exists_885 :
    ∃ k j : ℕ, ∃ r : Fin 2, 0 < j ∧ (2 * (885 - (Nat.fib (3 * k + (r : ℕ) + 1) / 2 + Nat.fib j)) + 1).Prime :=
  ⟨0, 12, ⟨0, by decide⟩, by norm_num, by simp only [show 3 * 0 + (⟨0, by decide⟩ : Fin 2).val + 1 = 1 by rfl, fib_1, fib_12]; norm_num⟩
private theorem exists_886 :
    ∃ k j : ℕ, ∃ r : Fin 2, 0 < j ∧ (2 * (886 - (Nat.fib (3 * k + (r : ℕ) + 1) / 2 + Nat.fib j)) + 1).Prime :=
  ⟨0, 7, ⟨0, by decide⟩, by norm_num, by simp only [show 3 * 0 + (⟨0, by decide⟩ : Fin 2).val + 1 = 1 by rfl, fib_1, fib_7]; norm_num⟩
private theorem exists_887 :
    ∃ k j : ℕ, ∃ r : Fin 2, 0 < j ∧ (2 * (887 - (Nat.fib (3 * k + (r : ℕ) + 1) / 2 + Nat.fib j)) + 1).Prime :=
  ⟨0, 6, ⟨0, by decide⟩, by norm_num, by simp only [show 3 * 0 + (⟨0, by decide⟩ : Fin 2).val + 1 = 1 by rfl, fib_1, fib_6]; norm_num⟩
private theorem exists_888 :
    ∃ k j : ℕ, ∃ r : Fin 2, 0 < j ∧ (2 * (888 - (Nat.fib (3 * k + (r : ℕ) + 1) / 2 + Nat.fib j)) + 1).Prime :=
  ⟨0, 9, ⟨0, by decide⟩, by norm_num, by simp only [show 3 * 0 + (⟨0, by decide⟩ : Fin 2).val + 1 = 1 by rfl, fib_1, fib_9]; norm_num⟩
private theorem exists_889 :
    ∃ k j : ℕ, ∃ r : Fin 2, 0 < j ∧ (2 * (889 - (Nat.fib (3 * k + (r : ℕ) + 1) / 2 + Nat.fib j)) + 1).Prime :=
  ⟨0, 1, ⟨0, by decide⟩, by norm_num, by simp only [show 3 * 0 + (⟨0, by decide⟩ : Fin 2).val + 1 = 1 by rfl, fib_1, fib_1]; norm_num⟩
private theorem exists_890 :
    ∃ k j : ℕ, ∃ r : Fin 2, 0 < j ∧ (2 * (890 - (Nat.fib (3 * k + (r : ℕ) + 1) / 2 + Nat.fib j)) + 1).Prime :=
  ⟨0, 3, ⟨0, by decide⟩, by norm_num, by simp only [show 3 * 0 + (⟨0, by decide⟩ : Fin 2).val + 1 = 1 by rfl, fib_1, fib_3]; norm_num⟩
private theorem exists_891 :
    ∃ k j : ℕ, ∃ r : Fin 2, 0 < j ∧ (2 * (891 - (Nat.fib (3 * k + (r : ℕ) + 1) / 2 + Nat.fib j)) + 1).Prime :=
  ⟨0, 4, ⟨0, by decide⟩, by norm_num, by simp only [show 3 * 0 + (⟨0, by decide⟩ : Fin 2).val + 1 = 1 by rfl, fib_1, fib_4]; norm_num⟩
private theorem exists_892 :
    ∃ k j : ℕ, ∃ r : Fin 2, 0 < j ∧ (2 * (892 - (Nat.fib (3 * k + (r : ℕ) + 1) / 2 + Nat.fib j)) + 1).Prime :=
  ⟨0, 1, ⟨0, by decide⟩, by norm_num, by simp only [show 3 * 0 + (⟨0, by decide⟩ : Fin 2).val + 1 = 1 by rfl, fib_1, fib_1]; norm_num⟩
private theorem exists_893 :
    ∃ k j : ℕ, ∃ r : Fin 2, 0 < j ∧ (2 * (893 - (Nat.fib (3 * k + (r : ℕ) + 1) / 2 + Nat.fib j)) + 1).Prime :=
  ⟨0, 3, ⟨0, by decide⟩, by norm_num, by simp only [show 3 * 0 + (⟨0, by decide⟩ : Fin 2).val + 1 = 1 by rfl, fib_1, fib_3]; norm_num⟩
private theorem exists_894 :
    ∃ k j : ℕ, ∃ r : Fin 2, 0 < j ∧ (2 * (894 - (Nat.fib (3 * k + (r : ℕ) + 1) / 2 + Nat.fib j)) + 1).Prime :=
  ⟨0, 1, ⟨0, by decide⟩, by norm_num, by simp only [show 3 * 0 + (⟨0, by decide⟩ : Fin 2).val + 1 = 1 by rfl, fib_1, fib_1]; norm_num⟩
private theorem exists_895 :
    ∃ k j : ℕ, ∃ r : Fin 2, 0 < j ∧ (2 * (895 - (Nat.fib (3 * k + (r : ℕ) + 1) / 2 + Nat.fib j)) + 1).Prime :=
  ⟨0, 1, ⟨0, by decide⟩, by norm_num, by simp only [show 3 * 0 + (⟨0, by decide⟩ : Fin 2).val + 1 = 1 by rfl, fib_1, fib_1]; norm_num⟩
private theorem exists_896 :
    ∃ k j : ℕ, ∃ r : Fin 2, 0 < j ∧ (2 * (896 - (Nat.fib (3 * k + (r : ℕ) + 1) / 2 + Nat.fib j)) + 1).Prime :=
  ⟨0, 3, ⟨0, by decide⟩, by norm_num, by simp only [show 3 * 0 + (⟨0, by decide⟩ : Fin 2).val + 1 = 1 by rfl, fib_1, fib_3]; norm_num⟩
private theorem exists_897 :
    ∃ k j : ℕ, ∃ r : Fin 2, 0 < j ∧ (2 * (897 - (Nat.fib (3 * k + (r : ℕ) + 1) / 2 + Nat.fib j)) + 1).Prime :=
  ⟨0, 4, ⟨0, by decide⟩, by norm_num, by simp only [show 3 * 0 + (⟨0, by decide⟩ : Fin 2).val + 1 = 1 by rfl, fib_1, fib_4]; norm_num⟩
private theorem exists_898 :
    ∃ k j : ℕ, ∃ r : Fin 2, 0 < j ∧ (2 * (898 - (Nat.fib (3 * k + (r : ℕ) + 1) / 2 + Nat.fib j)) + 1).Prime :=
  ⟨0, 5, ⟨0, by decide⟩, by norm_num, by simp only [show 3 * 0 + (⟨0, by decide⟩ : Fin 2).val + 1 = 1 by rfl, fib_1, fib_5]; norm_num⟩
private theorem exists_899 :
    ∃ k j : ℕ, ∃ r : Fin 2, 0 < j ∧ (2 * (899 - (Nat.fib (3 * k + (r : ℕ) + 1) / 2 + Nat.fib j)) + 1).Prime :=
  ⟨0, 5, ⟨0, by decide⟩, by norm_num, by simp only [show 3 * 0 + (⟨0, by decide⟩ : Fin 2).val + 1 = 1 by rfl, fib_1, fib_5]; norm_num⟩
private theorem exists_900 :
    ∃ k j : ℕ, ∃ r : Fin 2, 0 < j ∧ (2 * (900 - (Nat.fib (3 * k + (r : ℕ) + 1) / 2 + Nat.fib j)) + 1).Prime :=
  ⟨0, 8, ⟨0, by decide⟩, by norm_num, by simp only [show 3 * 0 + (⟨0, by decide⟩ : Fin 2).val + 1 = 1 by rfl, fib_1, fib_8]; norm_num⟩

private theorem block_751_775 (m : ℕ) (hlo : 751 ≤ m) (hhi : m ≤ 775) :
    ∃ k j : ℕ, ∃ r : Fin 2, 0 < j ∧ (2 * (m - (Nat.fib (3 * k + (r : ℕ) + 1) / 2 + Nat.fib j)) + 1).Prime := by
  interval_cases m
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
private theorem block_776_800 (m : ℕ) (hlo : 776 ≤ m) (hhi : m ≤ 800) :
    ∃ k j : ℕ, ∃ r : Fin 2, 0 < j ∧ (2 * (m - (Nat.fib (3 * k + (r : ℕ) + 1) / 2 + Nat.fib j)) + 1).Prime := by
  interval_cases m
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
private theorem block_801_825 (m : ℕ) (hlo : 801 ≤ m) (hhi : m ≤ 825) :
    ∃ k j : ℕ, ∃ r : Fin 2, 0 < j ∧ (2 * (m - (Nat.fib (3 * k + (r : ℕ) + 1) / 2 + Nat.fib j)) + 1).Prime := by
  interval_cases m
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
private theorem block_826_850 (m : ℕ) (hlo : 826 ≤ m) (hhi : m ≤ 850) :
    ∃ k j : ℕ, ∃ r : Fin 2, 0 < j ∧ (2 * (m - (Nat.fib (3 * k + (r : ℕ) + 1) / 2 + Nat.fib j)) + 1).Prime := by
  interval_cases m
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
private theorem block_851_875 (m : ℕ) (hlo : 851 ≤ m) (hhi : m ≤ 875) :
    ∃ k j : ℕ, ∃ r : Fin 2, 0 < j ∧ (2 * (m - (Nat.fib (3 * k + (r : ℕ) + 1) / 2 + Nat.fib j)) + 1).Prime := by
  interval_cases m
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
private theorem block_876_900 (m : ℕ) (hlo : 876 ≤ m) (hhi : m ≤ 900) :
    ∃ k j : ℕ, ∃ r : Fin 2, 0 < j ∧ (2 * (m - (Nat.fib (3 * k + (r : ℕ) + 1) / 2 + Nat.fib j)) + 1).Prime := by
  interval_cases m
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

private theorem of_range (m : ℕ) (hlo : 751 ≤ m) (hN : m ≤ 900) :
    ∃ k j : ℕ, ∃ r : Fin 2, 0 < j ∧ (2 * (m - (Nat.fib (3 * k + (r : ℕ) + 1) / 2 + Nat.fib j)) + 1).Prime := by
  rcases Nat.lt_or_ge m 776 with h776 | h776
  · exact block_751_775 m hlo (Nat.lt_succ_iff.mp h776)
  rcases Nat.lt_or_ge m 801 with h801 | h801
  · exact block_776_800 m h776 (Nat.lt_succ_iff.mp h801)
  rcases Nat.lt_or_ge m 826 with h826 | h826
  · exact block_801_825 m h801 (Nat.lt_succ_iff.mp h826)
  rcases Nat.lt_or_ge m 851 with h851 | h851
  · exact block_826_850 m h826 (Nat.lt_succ_iff.mp h851)
  rcases Nat.lt_or_ge m 876 with h876 | h876
  · exact block_851_875 m h851 (Nat.lt_succ_iff.mp h876)
  exact block_876_900 m h876 hN

def H1 : Prop := ∀ m : ℕ, 750 < m → m ≤ 900 → ∃ k j : ℕ, ∃ r : Fin 2, 0 < j ∧ (2 * (m - (Nat.fib (3 * k + (r : ℕ) + 1) / 2 + Nat.fib j)) + 1).Prime

def H2 : Prop := ∀ m : ℕ, 900 < m → ∃ k j : ℕ, ∃ r : Fin 2, 0 < j ∧ (2 * (m - (Nat.fib (3 * k + (r : ℕ) + 1) / 2 + Nat.fib j)) + 1).Prime

theorem H1_holds : H1 := by
  intro m hlo hhi
  have hl : 751 ≤ m := by omega
  exact of_range m hl hhi

theorem main : H1 → H2 → OMA.R_oeis_a155114_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 m hlo
  by_cases hle : m ≤ 900
  · exact h1 m hlo hle
  · exact h2 m (by omega)

end OMA.R_oeis_a155114_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

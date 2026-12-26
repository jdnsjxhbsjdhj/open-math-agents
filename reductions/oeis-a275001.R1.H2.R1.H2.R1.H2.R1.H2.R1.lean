import OMAReductions.R_oeis_a275001_R1_H2_R1_H2_R1_H2_R1
import Mathlib

/-! Threshold split for H2 of oeis-a275001.R1.H2.R1.H2.R1.H2.R1 at n = 900 (cases in [751, 900]). -/

namespace OMA.R_oeis_a275001_R1_H2_R1_H2_R1_H2_R1_H2_R1

private theorem exists_751 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 751 :=
  ⟨4, by norm_num, ![2, 5, 19, 19], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_752 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 752 :=
  ⟨5, by norm_num, ![2, 5, 5, 13, 23], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_753 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 753 :=
  ⟨6, by norm_num, ![2, 3, 3, 3, 19, 19], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_754 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 754 :=
  ⟨7, by norm_num, ![2, 3, 3, 3, 5, 13, 23], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_755 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 755 :=
  ⟨5, by norm_num, ![2, 2, 5, 19, 19], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_756 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 756 :=
  ⟨4, by norm_num, ![3, 5, 19, 19], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_757 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 757 :=
  ⟨5, by norm_num, ![3, 5, 5, 13, 23], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_758 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 758 :=
  ⟨6, by norm_num, ![3, 3, 3, 3, 19, 19], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_759 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 759 :=
  ⟨6, by norm_num, ![2, 2, 2, 5, 19, 19], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_760 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 760 :=
  ⟨5, by norm_num, ![2, 3, 5, 19, 19], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_761 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 761 :=
  ⟨6, by norm_num, ![2, 3, 5, 5, 13, 23], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_762 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 762 :=
  ⟨7, by norm_num, ![2, 3, 3, 3, 3, 19, 19], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_763 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 763 :=
  ⟨7, by norm_num, ![2, 2, 2, 2, 5, 19, 19], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_764 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 764 :=
  ⟨6, by norm_num, ![2, 2, 3, 5, 19, 19], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_765 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 765 :=
  ⟨5, by norm_num, ![3, 3, 5, 19, 19], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_766 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 766 :=
  ⟨6, by norm_num, ![3, 3, 5, 5, 13, 23], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_767 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 767 :=
  ⟨7, by norm_num, ![3, 3, 3, 3, 3, 19, 19], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_768 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 768 :=
  ⟨7, by norm_num, ![2, 2, 2, 3, 5, 19, 19], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_769 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 769 :=
  ⟨6, by norm_num, ![2, 3, 3, 5, 19, 19], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_770 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 770 :=
  ⟨7, by norm_num, ![2, 3, 3, 5, 5, 13, 23], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_771 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 771 :=
  ⟨3, by norm_num, ![7, 19, 19], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_772 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 772 :=
  ⟨4, by norm_num, ![5, 5, 19, 19], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_773 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 773 :=
  ⟨5, by norm_num, ![5, 5, 5, 13, 23], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_774 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 774 :=
  ⟨6, by norm_num, ![3, 3, 3, 5, 19, 19], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_775 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 775 :=
  ⟨4, by norm_num, ![2, 7, 19, 19], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_776 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 776 :=
  ⟨5, by norm_num, ![2, 5, 5, 19, 19], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_777 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 777 :=
  ⟨6, by norm_num, ![2, 5, 5, 5, 13, 23], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_778 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 778 :=
  ⟨7, by norm_num, ![2, 3, 3, 3, 5, 19, 19], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_779 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 779 :=
  ⟨5, by norm_num, ![2, 2, 7, 19, 19], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_780 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 780 :=
  ⟨4, by norm_num, ![3, 7, 19, 19], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_781 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 781 :=
  ⟨5, by norm_num, ![3, 5, 5, 19, 19], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_782 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 782 :=
  ⟨6, by norm_num, ![3, 5, 5, 5, 13, 23], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_783 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 783 :=
  ⟨6, by norm_num, ![2, 2, 2, 7, 19, 19], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_784 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 784 :=
  ⟨5, by norm_num, ![2, 3, 7, 19, 19], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_785 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 785 :=
  ⟨6, by norm_num, ![2, 3, 5, 5, 19, 19], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_786 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 786 :=
  ⟨7, by norm_num, ![2, 3, 5, 5, 5, 13, 23], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_787 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 787 :=
  ⟨7, by norm_num, ![2, 2, 2, 2, 7, 19, 19], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_788 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 788 :=
  ⟨6, by norm_num, ![2, 2, 3, 7, 19, 19], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_789 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 789 :=
  ⟨5, by norm_num, ![3, 3, 7, 19, 19], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_790 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 790 :=
  ⟨6, by norm_num, ![3, 3, 5, 5, 19, 19], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_791 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 791 :=
  ⟨7, by norm_num, ![3, 3, 5, 5, 5, 13, 23], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_792 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 792 :=
  ⟨7, by norm_num, ![2, 2, 2, 3, 7, 19, 19], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_793 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 793 :=
  ⟨6, by norm_num, ![2, 3, 3, 7, 19, 19], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_794 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 794 :=
  ⟨7, by norm_num, ![2, 3, 3, 5, 5, 19, 19], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_795 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 795 :=
  ⟨8, by norm_num, ![2, 3, 3, 5, 5, 5, 13, 23], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_796 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 796 :=
  ⟨4, by norm_num, ![5, 7, 19, 19], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_797 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 797 :=
  ⟨5, by norm_num, ![5, 5, 5, 19, 19], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_798 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 798 :=
  ⟨6, by norm_num, ![3, 3, 3, 7, 19, 19], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_799 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 799 :=
  ⟨7, by norm_num, ![3, 3, 3, 5, 5, 19, 19], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_800 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 800 :=
  ⟨5, by norm_num, ![2, 5, 7, 19, 19], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_801 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 801 :=
  ⟨6, by norm_num, ![2, 5, 5, 5, 19, 19], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_802 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 802 :=
  ⟨7, by norm_num, ![2, 3, 3, 3, 7, 19, 19], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_803 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 803 :=
  ⟨8, by norm_num, ![2, 3, 3, 3, 5, 5, 19, 19], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_804 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 804 :=
  ⟨6, by norm_num, ![2, 2, 5, 7, 19, 19], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_805 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 805 :=
  ⟨5, by norm_num, ![3, 5, 7, 19, 19], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_806 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 806 :=
  ⟨6, by norm_num, ![3, 5, 5, 5, 19, 19], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_807 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 807 :=
  ⟨7, by norm_num, ![3, 3, 3, 3, 7, 19, 19], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_808 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 808 :=
  ⟨7, by norm_num, ![2, 2, 2, 5, 7, 19, 19], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_809 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 809 :=
  ⟨6, by norm_num, ![2, 3, 5, 7, 19, 19], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_810 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 810 :=
  ⟨7, by norm_num, ![2, 3, 5, 5, 5, 19, 19], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_811 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 811 :=
  ⟨8, by norm_num, ![2, 3, 3, 3, 3, 7, 19, 19], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_812 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 812 :=
  ⟨8, by norm_num, ![2, 2, 2, 2, 5, 7, 19, 19], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_813 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 813 :=
  ⟨7, by norm_num, ![2, 2, 3, 5, 7, 19, 19], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_814 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 814 :=
  ⟨6, by norm_num, ![3, 3, 5, 7, 19, 19], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_815 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 815 :=
  ⟨7, by norm_num, ![3, 3, 5, 5, 5, 19, 19], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_816 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 816 :=
  ⟨8, by norm_num, ![3, 3, 3, 3, 3, 7, 19, 19], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_817 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 817 :=
  ⟨8, by norm_num, ![2, 2, 2, 3, 5, 7, 19, 19], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_818 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 818 :=
  ⟨2, by norm_num, ![17, 23], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_819 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 819 :=
  ⟨3, by norm_num, ![11, 13, 23], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_820 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 820 :=
  ⟨4, by norm_num, ![7, 7, 19, 19], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_821 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 821 :=
  ⟨5, by norm_num, ![5, 5, 7, 19, 19], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_822 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 822 :=
  ⟨3, by norm_num, ![2, 17, 23], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_823 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 823 :=
  ⟨4, by norm_num, ![2, 11, 13, 23], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_824 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 824 :=
  ⟨5, by norm_num, ![2, 7, 7, 19, 19], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_825 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 825 :=
  ⟨6, by norm_num, ![2, 5, 5, 7, 19, 19], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_826 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 826 :=
  ⟨4, by norm_num, ![2, 2, 17, 23], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_827 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 827 :=
  ⟨3, by norm_num, ![3, 17, 23], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_828 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 828 :=
  ⟨4, by norm_num, ![3, 11, 13, 23], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_829 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 829 :=
  ⟨5, by norm_num, ![3, 7, 7, 19, 19], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_830 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 830 :=
  ⟨5, by norm_num, ![2, 2, 2, 17, 23], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_831 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 831 :=
  ⟨4, by norm_num, ![2, 3, 17, 23], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_832 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 832 :=
  ⟨5, by norm_num, ![2, 3, 11, 13, 23], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_833 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 833 :=
  ⟨6, by norm_num, ![2, 3, 7, 7, 19, 19], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_834 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 834 :=
  ⟨6, by norm_num, ![2, 2, 2, 2, 17, 23], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_835 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 835 :=
  ⟨5, by norm_num, ![2, 2, 3, 17, 23], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_836 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 836 :=
  ⟨4, by norm_num, ![3, 3, 17, 23], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_837 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 837 :=
  ⟨5, by norm_num, ![3, 3, 11, 13, 23], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_838 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 838 :=
  ⟨6, by norm_num, ![3, 3, 7, 7, 19, 19], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_839 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 839 :=
  ⟨6, by norm_num, ![2, 2, 2, 3, 17, 23], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_840 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 840 :=
  ⟨5, by norm_num, ![2, 3, 3, 17, 23], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_841 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 841 :=
  ⟨1, by norm_num, ![29], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_842 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 842 :=
  ⟨7, by norm_num, ![2, 3, 3, 7, 7, 19, 19], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_843 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 843 :=
  ⟨3, by norm_num, ![5, 17, 23], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_844 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 844 :=
  ⟨4, by norm_num, ![5, 11, 13, 23], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_845 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 845 :=
  ⟨2, by norm_num, ![2, 29], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_846 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 846 :=
  ⟨6, by norm_num, ![3, 3, 3, 11, 13, 23], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_847 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 847 :=
  ⟨4, by norm_num, ![2, 5, 17, 23], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_848 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 848 :=
  ⟨5, by norm_num, ![2, 5, 11, 13, 23], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_849 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 849 :=
  ⟨3, by norm_num, ![2, 2, 29], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_850 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 850 :=
  ⟨2, by norm_num, ![3, 29], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_851 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 851 :=
  ⟨5, by norm_num, ![2, 2, 5, 17, 23], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_852 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 852 :=
  ⟨4, by norm_num, ![3, 5, 17, 23], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_853 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 853 :=
  ⟨4, by norm_num, ![2, 2, 2, 29], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_854 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 854 :=
  ⟨3, by norm_num, ![2, 3, 29], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_855 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 855 :=
  ⟨6, by norm_num, ![2, 2, 2, 5, 17, 23], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_856 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 856 :=
  ⟨5, by norm_num, ![2, 3, 5, 17, 23], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_857 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 857 :=
  ⟨5, by norm_num, ![2, 2, 2, 2, 29], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_858 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 858 :=
  ⟨4, by norm_num, ![2, 2, 3, 29], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_859 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 859 :=
  ⟨3, by norm_num, ![3, 3, 29], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_860 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 860 :=
  ⟨6, by norm_num, ![2, 2, 3, 5, 17, 23], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_861 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 861 :=
  ⟨5, by norm_num, ![3, 3, 5, 17, 23], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_862 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 862 :=
  ⟨5, by norm_num, ![2, 2, 2, 3, 29], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_863 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 863 :=
  ⟨4, by norm_num, ![2, 3, 3, 29], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_864 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 864 :=
  ⟨7, by norm_num, ![2, 2, 2, 3, 5, 17, 23], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_865 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 865 :=
  ⟨6, by norm_num, ![2, 3, 3, 5, 17, 23], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_866 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 866 :=
  ⟨2, by norm_num, ![5, 29], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_867 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 867 :=
  ⟨3, by norm_num, ![7, 17, 23], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_868 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 868 :=
  ⟨4, by norm_num, ![3, 3, 3, 29], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_869 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 869 :=
  ⟨5, by norm_num, ![5, 5, 11, 13, 23], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_870 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 870 :=
  ⟨3, by norm_num, ![2, 5, 29], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_871 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 871 :=
  ⟨4, by norm_num, ![2, 7, 17, 23], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_872 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 872 :=
  ⟨5, by norm_num, ![2, 3, 3, 3, 29], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_873 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 873 :=
  ⟨6, by norm_num, ![2, 5, 5, 11, 13, 23], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_874 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 874 :=
  ⟨4, by norm_num, ![2, 2, 5, 29], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_875 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 875 :=
  ⟨3, by norm_num, ![3, 5, 29], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_876 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 876 :=
  ⟨4, by norm_num, ![3, 7, 17, 23], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_877 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 877 :=
  ⟨5, by norm_num, ![3, 3, 3, 3, 29], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_878 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 878 :=
  ⟨5, by norm_num, ![2, 2, 2, 5, 29], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_879 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 879 :=
  ⟨4, by norm_num, ![2, 3, 5, 29], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_880 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 880 :=
  ⟨5, by norm_num, ![2, 3, 7, 17, 23], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_881 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 881 :=
  ⟨6, by norm_num, ![2, 3, 3, 3, 3, 29], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_882 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 882 :=
  ⟨6, by norm_num, ![2, 2, 2, 2, 5, 29], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_883 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 883 :=
  ⟨5, by norm_num, ![2, 2, 3, 5, 29], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_884 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 884 :=
  ⟨4, by norm_num, ![3, 3, 5, 29], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_885 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 885 :=
  ⟨5, by norm_num, ![3, 3, 7, 17, 23], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_886 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 886 :=
  ⟨6, by norm_num, ![3, 3, 3, 3, 3, 29], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_887 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 887 :=
  ⟨6, by norm_num, ![2, 2, 2, 3, 5, 29], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_888 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 888 :=
  ⟨5, by norm_num, ![2, 3, 3, 5, 29], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_889 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 889 :=
  ⟨6, by norm_num, ![2, 3, 3, 7, 17, 23], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_890 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 890 :=
  ⟨2, by norm_num, ![7, 29], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_891 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 891 :=
  ⟨3, by norm_num, ![5, 5, 29], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_892 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 892 :=
  ⟨4, by norm_num, ![5, 7, 17, 23], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_893 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 893 :=
  ⟨5, by norm_num, ![3, 3, 3, 5, 29], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_894 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 894 :=
  ⟨3, by norm_num, ![2, 7, 29], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_895 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 895 :=
  ⟨4, by norm_num, ![2, 5, 5, 29], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_896 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 896 :=
  ⟨5, by norm_num, ![2, 5, 7, 17, 23], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_897 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 897 :=
  ⟨6, by norm_num, ![2, 3, 3, 3, 5, 29], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_898 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 898 :=
  ⟨4, by norm_num, ![2, 2, 7, 29], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_899 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 899 :=
  ⟨3, by norm_num, ![3, 7, 29], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_900 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 900 :=
  ⟨4, by norm_num, ![3, 5, 5, 29], by decide, by simp [Fin.sum_univ_succ]⟩

private theorem block_751_775 (n : ℕ) (hlo : 751 ≤ n) (hhi : n ≤ 775) :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = n := by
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
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = n := by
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
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = n := by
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
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = n := by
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
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = n := by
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
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = n := by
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
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = n := by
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

def H1 : Prop := ∀ n : ℕ, 750 < n → n ≤ 900 → ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = n

def H2 : Prop := ∀ n : ℕ, 900 < n → ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = n

theorem H1_holds : H1 := by
  intro n hlo hhi
  have hl : 751 ≤ n := by omega
  exact of_range n hl hhi

theorem main : H1 → H2 → OMA.R_oeis_a275001_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 n hlo
  by_cases hle : n ≤ 900
  · exact h1 n hlo hle
  · exact h2 n (by omega)

end OMA.R_oeis_a275001_R1_H2_R1_H2_R1_H2_R1_H2_R1

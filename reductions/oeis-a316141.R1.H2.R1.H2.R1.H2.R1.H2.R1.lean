import OMAReductions.R_oeis_a316141_R1_H2_R1_H2_R1_H2_R1
import Mathlib

/-! Threshold split for H2 of oeis-a316141.R1.H2.R1.H2.R1.H2.R1 at n = 900 (cases in [751, 900]). -/

namespace OMA.R_oeis_a316141_R1_H2_R1_H2_R1_H2_R1_H2_R1

open OMA.S_oeis_a316141

private theorem exists_751 :
    ∃ p k m : ℕ, Nat.Prime p ∧ p ≠ 2 ∧ 0 < k ∧ 0 < m ∧ p + Nat.fib k * lucas m = 751 :=
  ⟨733, 1, 6, by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩
private theorem exists_752 :
    ∃ p k m : ℕ, Nat.Prime p ∧ p ≠ 2 ∧ 0 < k ∧ 0 < m ∧ p + Nat.fib k * lucas m = 752 :=
  ⟨751, 1, 1, by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩
private theorem exists_753 :
    ∃ p k m : ℕ, Nat.Prime p ∧ p ≠ 2 ∧ 0 < k ∧ 0 < m ∧ p + Nat.fib k * lucas m = 753 :=
  ⟨677, 1, 9, by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩
private theorem exists_754 :
    ∃ p k m : ℕ, Nat.Prime p ∧ p ≠ 2 ∧ 0 < k ∧ 0 < m ∧ p + Nat.fib k * lucas m = 754 :=
  ⟨751, 1, 2, by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩
private theorem exists_755 :
    ∃ p k m : ℕ, Nat.Prime p ∧ p ≠ 2 ∧ 0 < k ∧ 0 < m ∧ p + Nat.fib k * lucas m = 755 :=
  ⟨751, 1, 3, by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩
private theorem exists_756 :
    ∃ p k m : ℕ, Nat.Prime p ∧ p ≠ 2 ∧ 0 < k ∧ 0 < m ∧ p + Nat.fib k * lucas m = 756 :=
  ⟨727, 1, 7, by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩
private theorem exists_757 :
    ∃ p k m : ℕ, Nat.Prime p ∧ p ≠ 2 ∧ 0 < k ∧ 0 < m ∧ p + Nat.fib k * lucas m = 757 :=
  ⟨739, 1, 6, by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩
private theorem exists_758 :
    ∃ p k m : ℕ, Nat.Prime p ∧ p ≠ 2 ∧ 0 < k ∧ 0 < m ∧ p + Nat.fib k * lucas m = 758 :=
  ⟨757, 1, 1, by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩
private theorem exists_759 :
    ∃ p k m : ℕ, Nat.Prime p ∧ p ≠ 2 ∧ 0 < k ∧ 0 < m ∧ p + Nat.fib k * lucas m = 759 :=
  ⟨683, 1, 9, by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩
private theorem exists_760 :
    ∃ p k m : ℕ, Nat.Prime p ∧ p ≠ 2 ∧ 0 < k ∧ 0 < m ∧ p + Nat.fib k * lucas m = 760 :=
  ⟨757, 1, 2, by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩
private theorem exists_761 :
    ∃ p k m : ℕ, Nat.Prime p ∧ p ≠ 2 ∧ 0 < k ∧ 0 < m ∧ p + Nat.fib k * lucas m = 761 :=
  ⟨757, 1, 3, by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩
private theorem exists_762 :
    ∃ p k m : ℕ, Nat.Prime p ∧ p ≠ 2 ∧ 0 < k ∧ 0 < m ∧ p + Nat.fib k * lucas m = 762 :=
  ⟨761, 1, 1, by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩
private theorem exists_763 :
    ∃ p k m : ℕ, Nat.Prime p ∧ p ≠ 2 ∧ 0 < k ∧ 0 < m ∧ p + Nat.fib k * lucas m = 763 :=
  ⟨761, 3, 1, by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩
private theorem exists_764 :
    ∃ p k m : ℕ, Nat.Prime p ∧ p ≠ 2 ∧ 0 < k ∧ 0 < m ∧ p + Nat.fib k * lucas m = 764 :=
  ⟨761, 1, 2, by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩
private theorem exists_765 :
    ∃ p k m : ℕ, Nat.Prime p ∧ p ≠ 2 ∧ 0 < k ∧ 0 < m ∧ p + Nat.fib k * lucas m = 765 :=
  ⟨761, 1, 3, by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩
private theorem exists_766 :
    ∃ p k m : ℕ, Nat.Prime p ∧ p ≠ 2 ∧ 0 < k ∧ 0 < m ∧ p + Nat.fib k * lucas m = 766 :=
  ⟨719, 1, 8, by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩
private theorem exists_767 :
    ∃ p k m : ℕ, Nat.Prime p ∧ p ≠ 2 ∧ 0 < k ∧ 0 < m ∧ p + Nat.fib k * lucas m = 767 :=
  ⟨691, 1, 9, by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩
private theorem exists_768 :
    ∃ p k m : ℕ, Nat.Prime p ∧ p ≠ 2 ∧ 0 < k ∧ 0 < m ∧ p + Nat.fib k * lucas m = 768 :=
  ⟨761, 1, 4, by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩
private theorem exists_769 :
    ∃ p k m : ℕ, Nat.Prime p ∧ p ≠ 2 ∧ 0 < k ∧ 0 < m ∧ p + Nat.fib k * lucas m = 769 :=
  ⟨751, 1, 6, by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩
private theorem exists_770 :
    ∃ p k m : ℕ, Nat.Prime p ∧ p ≠ 2 ∧ 0 < k ∧ 0 < m ∧ p + Nat.fib k * lucas m = 770 :=
  ⟨769, 1, 1, by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩
private theorem exists_771 :
    ∃ p k m : ℕ, Nat.Prime p ∧ p ≠ 2 ∧ 0 < k ∧ 0 < m ∧ p + Nat.fib k * lucas m = 771 :=
  ⟨449, 1, 12, by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩
private theorem exists_772 :
    ∃ p k m : ℕ, Nat.Prime p ∧ p ≠ 2 ∧ 0 < k ∧ 0 < m ∧ p + Nat.fib k * lucas m = 772 :=
  ⟨769, 1, 2, by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩
private theorem exists_773 :
    ∃ p k m : ℕ, Nat.Prime p ∧ p ≠ 2 ∧ 0 < k ∧ 0 < m ∧ p + Nat.fib k * lucas m = 773 :=
  ⟨769, 1, 3, by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩
private theorem exists_774 :
    ∃ p k m : ℕ, Nat.Prime p ∧ p ≠ 2 ∧ 0 < k ∧ 0 < m ∧ p + Nat.fib k * lucas m = 774 :=
  ⟨773, 1, 1, by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩
private theorem exists_775 :
    ∃ p k m : ℕ, Nat.Prime p ∧ p ≠ 2 ∧ 0 < k ∧ 0 < m ∧ p + Nat.fib k * lucas m = 775 :=
  ⟨757, 1, 6, by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩
private theorem exists_776 :
    ∃ p k m : ℕ, Nat.Prime p ∧ p ≠ 2 ∧ 0 < k ∧ 0 < m ∧ p + Nat.fib k * lucas m = 776 :=
  ⟨773, 1, 2, by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩
private theorem exists_777 :
    ∃ p k m : ℕ, Nat.Prime p ∧ p ≠ 2 ∧ 0 < k ∧ 0 < m ∧ p + Nat.fib k * lucas m = 777 :=
  ⟨773, 1, 3, by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩
private theorem exists_778 :
    ∃ p k m : ℕ, Nat.Prime p ∧ p ≠ 2 ∧ 0 < k ∧ 0 < m ∧ p + Nat.fib k * lucas m = 778 :=
  ⟨257, 1, 13, by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩
private theorem exists_779 :
    ∃ p k m : ℕ, Nat.Prime p ∧ p ≠ 2 ∧ 0 < k ∧ 0 < m ∧ p + Nat.fib k * lucas m = 779 :=
  ⟨761, 1, 6, by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩
private theorem exists_780 :
    ∃ p k m : ℕ, Nat.Prime p ∧ p ≠ 2 ∧ 0 < k ∧ 0 < m ∧ p + Nat.fib k * lucas m = 780 :=
  ⟨773, 1, 4, by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩
private theorem exists_781 :
    ∃ p k m : ℕ, Nat.Prime p ∧ p ≠ 2 ∧ 0 < k ∧ 0 < m ∧ p + Nat.fib k * lucas m = 781 :=
  ⟨773, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩
private theorem exists_782 :
    ∃ p k m : ℕ, Nat.Prime p ∧ p ≠ 2 ∧ 0 < k ∧ 0 < m ∧ p + Nat.fib k * lucas m = 782 :=
  ⟨659, 1, 10, by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩
private theorem exists_783 :
    ∃ p k m : ℕ, Nat.Prime p ∧ p ≠ 2 ∧ 0 < k ∧ 0 < m ∧ p + Nat.fib k * lucas m = 783 :=
  ⟨461, 1, 12, by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩
private theorem exists_784 :
    ∃ p k m : ℕ, Nat.Prime p ∧ p ≠ 2 ∧ 0 < k ∧ 0 < m ∧ p + Nat.fib k * lucas m = 784 :=
  ⟨773, 1, 5, by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩
private theorem exists_785 :
    ∃ p k m : ℕ, Nat.Prime p ∧ p ≠ 2 ∧ 0 < k ∧ 0 < m ∧ p + Nat.fib k * lucas m = 785 :=
  ⟨709, 1, 9, by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩
private theorem exists_786 :
    ∃ p k m : ℕ, Nat.Prime p ∧ p ≠ 2 ∧ 0 < k ∧ 0 < m ∧ p + Nat.fib k * lucas m = 786 :=
  ⟨757, 1, 7, by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩
private theorem exists_787 :
    ∃ p k m : ℕ, Nat.Prime p ∧ p ≠ 2 ∧ 0 < k ∧ 0 < m ∧ p + Nat.fib k * lucas m = 787 :=
  ⟨769, 1, 6, by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩
private theorem exists_788 :
    ∃ p k m : ℕ, Nat.Prime p ∧ p ≠ 2 ∧ 0 < k ∧ 0 < m ∧ p + Nat.fib k * lucas m = 788 :=
  ⟨787, 1, 1, by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩
private theorem exists_789 :
    ∃ p k m : ℕ, Nat.Prime p ∧ p ≠ 2 ∧ 0 < k ∧ 0 < m ∧ p + Nat.fib k * lucas m = 789 :=
  ⟨467, 1, 12, by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩
private theorem exists_790 :
    ∃ p k m : ℕ, Nat.Prime p ∧ p ≠ 2 ∧ 0 < k ∧ 0 < m ∧ p + Nat.fib k * lucas m = 790 :=
  ⟨787, 1, 2, by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩
private theorem exists_791 :
    ∃ p k m : ℕ, Nat.Prime p ∧ p ≠ 2 ∧ 0 < k ∧ 0 < m ∧ p + Nat.fib k * lucas m = 791 :=
  ⟨787, 1, 3, by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩
private theorem exists_792 :
    ∃ p k m : ℕ, Nat.Prime p ∧ p ≠ 2 ∧ 0 < k ∧ 0 < m ∧ p + Nat.fib k * lucas m = 792 :=
  ⟨593, 1, 11, by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩
private theorem exists_793 :
    ∃ p k m : ℕ, Nat.Prime p ∧ p ≠ 2 ∧ 0 < k ∧ 0 < m ∧ p + Nat.fib k * lucas m = 793 :=
  ⟨787, 3, 2, by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩
private theorem exists_794 :
    ∃ p k m : ℕ, Nat.Prime p ∧ p ≠ 2 ∧ 0 < k ∧ 0 < m ∧ p + Nat.fib k * lucas m = 794 :=
  ⟨787, 1, 4, by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩
private theorem exists_795 :
    ∃ p k m : ℕ, Nat.Prime p ∧ p ≠ 2 ∧ 0 < k ∧ 0 < m ∧ p + Nat.fib k * lucas m = 795 :=
  ⟨719, 1, 9, by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩
private theorem exists_796 :
    ∃ p k m : ℕ, Nat.Prime p ∧ p ≠ 2 ∧ 0 < k ∧ 0 < m ∧ p + Nat.fib k * lucas m = 796 :=
  ⟨673, 1, 10, by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩
private theorem exists_797 :
    ∃ p k m : ℕ, Nat.Prime p ∧ p ≠ 2 ∧ 0 < k ∧ 0 < m ∧ p + Nat.fib k * lucas m = 797 :=
  ⟨761, 3, 6, by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩
private theorem exists_798 :
    ∃ p k m : ℕ, Nat.Prime p ∧ p ≠ 2 ∧ 0 < k ∧ 0 < m ∧ p + Nat.fib k * lucas m = 798 :=
  ⟨797, 1, 1, by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩
private theorem exists_799 :
    ∃ p k m : ℕ, Nat.Prime p ∧ p ≠ 2 ∧ 0 < k ∧ 0 < m ∧ p + Nat.fib k * lucas m = 799 :=
  ⟨797, 3, 1, by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩
private theorem exists_800 :
    ∃ p k m : ℕ, Nat.Prime p ∧ p ≠ 2 ∧ 0 < k ∧ 0 < m ∧ p + Nat.fib k * lucas m = 800 :=
  ⟨797, 1, 2, by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩
private theorem exists_801 :
    ∃ p k m : ℕ, Nat.Prime p ∧ p ≠ 2 ∧ 0 < k ∧ 0 < m ∧ p + Nat.fib k * lucas m = 801 :=
  ⟨797, 1, 3, by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩
private theorem exists_802 :
    ∃ p k m : ℕ, Nat.Prime p ∧ p ≠ 2 ∧ 0 < k ∧ 0 < m ∧ p + Nat.fib k * lucas m = 802 :=
  ⟨773, 1, 7, by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩
private theorem exists_803 :
    ∃ p k m : ℕ, Nat.Prime p ∧ p ≠ 2 ∧ 0 < k ∧ 0 < m ∧ p + Nat.fib k * lucas m = 803 :=
  ⟨727, 1, 9, by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩
private theorem exists_804 :
    ∃ p k m : ℕ, Nat.Prime p ∧ p ≠ 2 ∧ 0 < k ∧ 0 < m ∧ p + Nat.fib k * lucas m = 804 :=
  ⟨797, 1, 4, by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩
private theorem exists_805 :
    ∃ p k m : ℕ, Nat.Prime p ∧ p ≠ 2 ∧ 0 < k ∧ 0 < m ∧ p + Nat.fib k * lucas m = 805 :=
  ⟨787, 1, 6, by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩
private theorem exists_806 :
    ∃ p k m : ℕ, Nat.Prime p ∧ p ≠ 2 ∧ 0 < k ∧ 0 < m ∧ p + Nat.fib k * lucas m = 806 :=
  ⟨683, 1, 10, by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩
private theorem exists_807 :
    ∃ p k m : ℕ, Nat.Prime p ∧ p ≠ 2 ∧ 0 < k ∧ 0 < m ∧ p + Nat.fib k * lucas m = 807 :=
  ⟨409, 3, 11, by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩
private theorem exists_808 :
    ∃ p k m : ℕ, Nat.Prime p ∧ p ≠ 2 ∧ 0 < k ∧ 0 < m ∧ p + Nat.fib k * lucas m = 808 :=
  ⟨797, 1, 5, by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩
private theorem exists_809 :
    ∃ p k m : ℕ, Nat.Prime p ∧ p ≠ 2 ∧ 0 < k ∧ 0 < m ∧ p + Nat.fib k * lucas m = 809 :=
  ⟨733, 1, 9, by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩
private theorem exists_810 :
    ∃ p k m : ℕ, Nat.Prime p ∧ p ≠ 2 ∧ 0 < k ∧ 0 < m ∧ p + Nat.fib k * lucas m = 810 :=
  ⟨809, 1, 1, by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩
private theorem exists_811 :
    ∃ p k m : ℕ, Nat.Prime p ∧ p ≠ 2 ∧ 0 < k ∧ 0 < m ∧ p + Nat.fib k * lucas m = 811 :=
  ⟨809, 3, 1, by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩
private theorem exists_812 :
    ∃ p k m : ℕ, Nat.Prime p ∧ p ≠ 2 ∧ 0 < k ∧ 0 < m ∧ p + Nat.fib k * lucas m = 812 :=
  ⟨811, 1, 1, by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩
private theorem exists_813 :
    ∃ p k m : ℕ, Nat.Prime p ∧ p ≠ 2 ∧ 0 < k ∧ 0 < m ∧ p + Nat.fib k * lucas m = 813 :=
  ⟨809, 1, 3, by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩
private theorem exists_814 :
    ∃ p k m : ℕ, Nat.Prime p ∧ p ≠ 2 ∧ 0 < k ∧ 0 < m ∧ p + Nat.fib k * lucas m = 814 :=
  ⟨811, 1, 2, by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩
private theorem exists_815 :
    ∃ p k m : ℕ, Nat.Prime p ∧ p ≠ 2 ∧ 0 < k ∧ 0 < m ∧ p + Nat.fib k * lucas m = 815 :=
  ⟨811, 1, 3, by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩
private theorem exists_816 :
    ∃ p k m : ℕ, Nat.Prime p ∧ p ≠ 2 ∧ 0 < k ∧ 0 < m ∧ p + Nat.fib k * lucas m = 816 :=
  ⟨809, 1, 4, by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩
private theorem exists_817 :
    ∃ p k m : ℕ, Nat.Prime p ∧ p ≠ 2 ∧ 0 < k ∧ 0 < m ∧ p + Nat.fib k * lucas m = 817 :=
  ⟨811, 3, 2, by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩
private theorem exists_818 :
    ∃ p k m : ℕ, Nat.Prime p ∧ p ≠ 2 ∧ 0 < k ∧ 0 < m ∧ p + Nat.fib k * lucas m = 818 :=
  ⟨811, 1, 4, by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩
private theorem exists_819 :
    ∃ p k m : ℕ, Nat.Prime p ∧ p ≠ 2 ∧ 0 < k ∧ 0 < m ∧ p + Nat.fib k * lucas m = 819 :=
  ⟨743, 1, 9, by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩
private theorem exists_820 :
    ∃ p k m : ℕ, Nat.Prime p ∧ p ≠ 2 ∧ 0 < k ∧ 0 < m ∧ p + Nat.fib k * lucas m = 820 :=
  ⟨809, 1, 5, by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩
private theorem exists_821 :
    ∃ p k m : ℕ, Nat.Prime p ∧ p ≠ 2 ∧ 0 < k ∧ 0 < m ∧ p + Nat.fib k * lucas m = 821 :=
  ⟨499, 1, 12, by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩
private theorem exists_822 :
    ∃ p k m : ℕ, Nat.Prime p ∧ p ≠ 2 ∧ 0 < k ∧ 0 < m ∧ p + Nat.fib k * lucas m = 822 :=
  ⟨821, 1, 1, by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩
private theorem exists_823 :
    ∃ p k m : ℕ, Nat.Prime p ∧ p ≠ 2 ∧ 0 < k ∧ 0 < m ∧ p + Nat.fib k * lucas m = 823 :=
  ⟨821, 3, 1, by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩
private theorem exists_824 :
    ∃ p k m : ℕ, Nat.Prime p ∧ p ≠ 2 ∧ 0 < k ∧ 0 < m ∧ p + Nat.fib k * lucas m = 824 :=
  ⟨823, 1, 1, by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩
private theorem exists_825 :
    ∃ p k m : ℕ, Nat.Prime p ∧ p ≠ 2 ∧ 0 < k ∧ 0 < m ∧ p + Nat.fib k * lucas m = 825 :=
  ⟨821, 1, 3, by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩
private theorem exists_826 :
    ∃ p k m : ℕ, Nat.Prime p ∧ p ≠ 2 ∧ 0 < k ∧ 0 < m ∧ p + Nat.fib k * lucas m = 826 :=
  ⟨823, 1, 2, by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩
private theorem exists_827 :
    ∃ p k m : ℕ, Nat.Prime p ∧ p ≠ 2 ∧ 0 < k ∧ 0 < m ∧ p + Nat.fib k * lucas m = 827 :=
  ⟨823, 1, 3, by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩
private theorem exists_828 :
    ∃ p k m : ℕ, Nat.Prime p ∧ p ≠ 2 ∧ 0 < k ∧ 0 < m ∧ p + Nat.fib k * lucas m = 828 :=
  ⟨827, 1, 1, by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩
private theorem exists_829 :
    ∃ p k m : ℕ, Nat.Prime p ∧ p ≠ 2 ∧ 0 < k ∧ 0 < m ∧ p + Nat.fib k * lucas m = 829 :=
  ⟨811, 1, 6, by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩
private theorem exists_830 :
    ∃ p k m : ℕ, Nat.Prime p ∧ p ≠ 2 ∧ 0 < k ∧ 0 < m ∧ p + Nat.fib k * lucas m = 830 :=
  ⟨829, 1, 1, by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩
private theorem exists_831 :
    ∃ p k m : ℕ, Nat.Prime p ∧ p ≠ 2 ∧ 0 < k ∧ 0 < m ∧ p + Nat.fib k * lucas m = 831 :=
  ⟨827, 1, 3, by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩
private theorem exists_832 :
    ∃ p k m : ℕ, Nat.Prime p ∧ p ≠ 2 ∧ 0 < k ∧ 0 < m ∧ p + Nat.fib k * lucas m = 832 :=
  ⟨829, 1, 2, by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩
private theorem exists_833 :
    ∃ p k m : ℕ, Nat.Prime p ∧ p ≠ 2 ∧ 0 < k ∧ 0 < m ∧ p + Nat.fib k * lucas m = 833 :=
  ⟨829, 1, 3, by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩
private theorem exists_834 :
    ∃ p k m : ℕ, Nat.Prime p ∧ p ≠ 2 ∧ 0 < k ∧ 0 < m ∧ p + Nat.fib k * lucas m = 834 :=
  ⟨827, 1, 4, by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩
private theorem exists_835 :
    ∃ p k m : ℕ, Nat.Prime p ∧ p ≠ 2 ∧ 0 < k ∧ 0 < m ∧ p + Nat.fib k * lucas m = 835 :=
  ⟨829, 3, 2, by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩
private theorem exists_836 :
    ∃ p k m : ℕ, Nat.Prime p ∧ p ≠ 2 ∧ 0 < k ∧ 0 < m ∧ p + Nat.fib k * lucas m = 836 :=
  ⟨829, 1, 4, by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩
private theorem exists_837 :
    ∃ p k m : ℕ, Nat.Prime p ∧ p ≠ 2 ∧ 0 < k ∧ 0 < m ∧ p + Nat.fib k * lucas m = 837 :=
  ⟨761, 1, 9, by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩
private theorem exists_838 :
    ∃ p k m : ℕ, Nat.Prime p ∧ p ≠ 2 ∧ 0 < k ∧ 0 < m ∧ p + Nat.fib k * lucas m = 838 :=
  ⟨827, 1, 5, by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩
private theorem exists_839 :
    ∃ p k m : ℕ, Nat.Prime p ∧ p ≠ 2 ∧ 0 < k ∧ 0 < m ∧ p + Nat.fib k * lucas m = 839 :=
  ⟨821, 1, 6, by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩
private theorem exists_840 :
    ∃ p k m : ℕ, Nat.Prime p ∧ p ≠ 2 ∧ 0 < k ∧ 0 < m ∧ p + Nat.fib k * lucas m = 840 :=
  ⟨839, 1, 1, by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩
private theorem exists_841 :
    ∃ p k m : ℕ, Nat.Prime p ∧ p ≠ 2 ∧ 0 < k ∧ 0 < m ∧ p + Nat.fib k * lucas m = 841 :=
  ⟨823, 1, 6, by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩
private theorem exists_842 :
    ∃ p k m : ℕ, Nat.Prime p ∧ p ≠ 2 ∧ 0 < k ∧ 0 < m ∧ p + Nat.fib k * lucas m = 842 :=
  ⟨839, 1, 2, by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩
private theorem exists_843 :
    ∃ p k m : ℕ, Nat.Prime p ∧ p ≠ 2 ∧ 0 < k ∧ 0 < m ∧ p + Nat.fib k * lucas m = 843 :=
  ⟨839, 1, 3, by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩
private theorem exists_844 :
    ∃ p k m : ℕ, Nat.Prime p ∧ p ≠ 2 ∧ 0 < k ∧ 0 < m ∧ p + Nat.fib k * lucas m = 844 :=
  ⟨797, 1, 8, by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩
private theorem exists_845 :
    ∃ p k m : ℕ, Nat.Prime p ∧ p ≠ 2 ∧ 0 < k ∧ 0 < m ∧ p + Nat.fib k * lucas m = 845 :=
  ⟨827, 1, 6, by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩
private theorem exists_846 :
    ∃ p k m : ℕ, Nat.Prime p ∧ p ≠ 2 ∧ 0 < k ∧ 0 < m ∧ p + Nat.fib k * lucas m = 846 :=
  ⟨839, 1, 4, by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩
private theorem exists_847 :
    ∃ p k m : ℕ, Nat.Prime p ∧ p ≠ 2 ∧ 0 < k ∧ 0 < m ∧ p + Nat.fib k * lucas m = 847 :=
  ⟨829, 1, 6, by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩
private theorem exists_848 :
    ∃ p k m : ℕ, Nat.Prime p ∧ p ≠ 2 ∧ 0 < k ∧ 0 < m ∧ p + Nat.fib k * lucas m = 848 :=
  ⟨5, 1, 14, by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩
private theorem exists_849 :
    ∃ p k m : ℕ, Nat.Prime p ∧ p ≠ 2 ∧ 0 < k ∧ 0 < m ∧ p + Nat.fib k * lucas m = 849 :=
  ⟨773, 1, 9, by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩
private theorem exists_850 :
    ∃ p k m : ℕ, Nat.Prime p ∧ p ≠ 2 ∧ 0 < k ∧ 0 < m ∧ p + Nat.fib k * lucas m = 850 :=
  ⟨839, 1, 5, by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩
private theorem exists_851 :
    ∃ p k m : ℕ, Nat.Prime p ∧ p ≠ 2 ∧ 0 < k ∧ 0 < m ∧ p + Nat.fib k * lucas m = 851 :=
  ⟨829, 3, 5, by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩
private theorem exists_852 :
    ∃ p k m : ℕ, Nat.Prime p ∧ p ≠ 2 ∧ 0 < k ∧ 0 < m ∧ p + Nat.fib k * lucas m = 852 :=
  ⟨823, 1, 7, by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩
private theorem exists_853 :
    ∃ p k m : ℕ, Nat.Prime p ∧ p ≠ 2 ∧ 0 < k ∧ 0 < m ∧ p + Nat.fib k * lucas m = 853 :=
  ⟨839, 3, 4, by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩
private theorem exists_854 :
    ∃ p k m : ℕ, Nat.Prime p ∧ p ≠ 2 ∧ 0 < k ∧ 0 < m ∧ p + Nat.fib k * lucas m = 854 :=
  ⟨853, 1, 1, by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩
private theorem exists_855 :
    ∃ p k m : ℕ, Nat.Prime p ∧ p ≠ 2 ∧ 0 < k ∧ 0 < m ∧ p + Nat.fib k * lucas m = 855 :=
  ⟨853, 3, 1, by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩
private theorem exists_856 :
    ∃ p k m : ℕ, Nat.Prime p ∧ p ≠ 2 ∧ 0 < k ∧ 0 < m ∧ p + Nat.fib k * lucas m = 856 :=
  ⟨853, 1, 2, by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩
private theorem exists_857 :
    ∃ p k m : ℕ, Nat.Prime p ∧ p ≠ 2 ∧ 0 < k ∧ 0 < m ∧ p + Nat.fib k * lucas m = 857 :=
  ⟨853, 1, 3, by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩
private theorem exists_858 :
    ∃ p k m : ℕ, Nat.Prime p ∧ p ≠ 2 ∧ 0 < k ∧ 0 < m ∧ p + Nat.fib k * lucas m = 858 :=
  ⟨857, 1, 1, by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩
private theorem exists_859 :
    ∃ p k m : ℕ, Nat.Prime p ∧ p ≠ 2 ∧ 0 < k ∧ 0 < m ∧ p + Nat.fib k * lucas m = 859 :=
  ⟨857, 3, 1, by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩
private theorem exists_860 :
    ∃ p k m : ℕ, Nat.Prime p ∧ p ≠ 2 ∧ 0 < k ∧ 0 < m ∧ p + Nat.fib k * lucas m = 860 :=
  ⟨859, 1, 1, by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩
private theorem exists_861 :
    ∃ p k m : ℕ, Nat.Prime p ∧ p ≠ 2 ∧ 0 < k ∧ 0 < m ∧ p + Nat.fib k * lucas m = 861 :=
  ⟨857, 1, 3, by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩
private theorem exists_862 :
    ∃ p k m : ℕ, Nat.Prime p ∧ p ≠ 2 ∧ 0 < k ∧ 0 < m ∧ p + Nat.fib k * lucas m = 862 :=
  ⟨859, 1, 2, by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩
private theorem exists_863 :
    ∃ p k m : ℕ, Nat.Prime p ∧ p ≠ 2 ∧ 0 < k ∧ 0 < m ∧ p + Nat.fib k * lucas m = 863 :=
  ⟨859, 1, 3, by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩
private theorem exists_864 :
    ∃ p k m : ℕ, Nat.Prime p ∧ p ≠ 2 ∧ 0 < k ∧ 0 < m ∧ p + Nat.fib k * lucas m = 864 :=
  ⟨863, 1, 1, by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩
private theorem exists_865 :
    ∃ p k m : ℕ, Nat.Prime p ∧ p ≠ 2 ∧ 0 < k ∧ 0 < m ∧ p + Nat.fib k * lucas m = 865 :=
  ⟨863, 3, 1, by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩
private theorem exists_866 :
    ∃ p k m : ℕ, Nat.Prime p ∧ p ≠ 2 ∧ 0 < k ∧ 0 < m ∧ p + Nat.fib k * lucas m = 866 :=
  ⟨863, 1, 2, by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩
private theorem exists_867 :
    ∃ p k m : ℕ, Nat.Prime p ∧ p ≠ 2 ∧ 0 < k ∧ 0 < m ∧ p + Nat.fib k * lucas m = 867 :=
  ⟨863, 1, 3, by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩
private theorem exists_868 :
    ∃ p k m : ℕ, Nat.Prime p ∧ p ≠ 2 ∧ 0 < k ∧ 0 < m ∧ p + Nat.fib k * lucas m = 868 :=
  ⟨857, 1, 5, by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩
private theorem exists_869 :
    ∃ p k m : ℕ, Nat.Prime p ∧ p ≠ 2 ∧ 0 < k ∧ 0 < m ∧ p + Nat.fib k * lucas m = 869 :=
  ⟨547, 1, 12, by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩
private theorem exists_870 :
    ∃ p k m : ℕ, Nat.Prime p ∧ p ≠ 2 ∧ 0 < k ∧ 0 < m ∧ p + Nat.fib k * lucas m = 870 :=
  ⟨863, 1, 4, by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩
private theorem exists_871 :
    ∃ p k m : ℕ, Nat.Prime p ∧ p ≠ 2 ∧ 0 < k ∧ 0 < m ∧ p + Nat.fib k * lucas m = 871 :=
  ⟨853, 1, 6, by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩
private theorem exists_872 :
    ∃ p k m : ℕ, Nat.Prime p ∧ p ≠ 2 ∧ 0 < k ∧ 0 < m ∧ p + Nat.fib k * lucas m = 872 :=
  ⟨673, 1, 11, by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩
private theorem exists_873 :
    ∃ p k m : ℕ, Nat.Prime p ∧ p ≠ 2 ∧ 0 < k ∧ 0 < m ∧ p + Nat.fib k * lucas m = 873 :=
  ⟨797, 1, 9, by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩
private theorem exists_874 :
    ∃ p k m : ℕ, Nat.Prime p ∧ p ≠ 2 ∧ 0 < k ∧ 0 < m ∧ p + Nat.fib k * lucas m = 874 :=
  ⟨863, 1, 5, by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩
private theorem exists_875 :
    ∃ p k m : ℕ, Nat.Prime p ∧ p ≠ 2 ∧ 0 < k ∧ 0 < m ∧ p + Nat.fib k * lucas m = 875 :=
  ⟨857, 1, 6, by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩
private theorem exists_876 :
    ∃ p k m : ℕ, Nat.Prime p ∧ p ≠ 2 ∧ 0 < k ∧ 0 < m ∧ p + Nat.fib k * lucas m = 876 :=
  ⟨829, 1, 8, by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩
private theorem exists_877 :
    ∃ p k m : ℕ, Nat.Prime p ∧ p ≠ 2 ∧ 0 < k ∧ 0 < m ∧ p + Nat.fib k * lucas m = 877 :=
  ⟨859, 1, 6, by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩
private theorem exists_878 :
    ∃ p k m : ℕ, Nat.Prime p ∧ p ≠ 2 ∧ 0 < k ∧ 0 < m ∧ p + Nat.fib k * lucas m = 878 :=
  ⟨877, 1, 1, by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩
private theorem exists_879 :
    ∃ p k m : ℕ, Nat.Prime p ∧ p ≠ 2 ∧ 0 < k ∧ 0 < m ∧ p + Nat.fib k * lucas m = 879 :=
  ⟨557, 1, 12, by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩
private theorem exists_880 :
    ∃ p k m : ℕ, Nat.Prime p ∧ p ≠ 2 ∧ 0 < k ∧ 0 < m ∧ p + Nat.fib k * lucas m = 880 :=
  ⟨877, 1, 2, by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩
private theorem exists_881 :
    ∃ p k m : ℕ, Nat.Prime p ∧ p ≠ 2 ∧ 0 < k ∧ 0 < m ∧ p + Nat.fib k * lucas m = 881 :=
  ⟨877, 1, 3, by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩
private theorem exists_882 :
    ∃ p k m : ℕ, Nat.Prime p ∧ p ≠ 2 ∧ 0 < k ∧ 0 < m ∧ p + Nat.fib k * lucas m = 882 :=
  ⟨881, 1, 1, by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩
private theorem exists_883 :
    ∃ p k m : ℕ, Nat.Prime p ∧ p ≠ 2 ∧ 0 < k ∧ 0 < m ∧ p + Nat.fib k * lucas m = 883 :=
  ⟨881, 3, 1, by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩
private theorem exists_884 :
    ∃ p k m : ℕ, Nat.Prime p ∧ p ≠ 2 ∧ 0 < k ∧ 0 < m ∧ p + Nat.fib k * lucas m = 884 :=
  ⟨883, 1, 1, by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩
private theorem exists_885 :
    ∃ p k m : ℕ, Nat.Prime p ∧ p ≠ 2 ∧ 0 < k ∧ 0 < m ∧ p + Nat.fib k * lucas m = 885 :=
  ⟨881, 1, 3, by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩
private theorem exists_886 :
    ∃ p k m : ℕ, Nat.Prime p ∧ p ≠ 2 ∧ 0 < k ∧ 0 < m ∧ p + Nat.fib k * lucas m = 886 :=
  ⟨883, 1, 2, by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩
private theorem exists_887 :
    ∃ p k m : ℕ, Nat.Prime p ∧ p ≠ 2 ∧ 0 < k ∧ 0 < m ∧ p + Nat.fib k * lucas m = 887 :=
  ⟨883, 1, 3, by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩
private theorem exists_888 :
    ∃ p k m : ℕ, Nat.Prime p ∧ p ≠ 2 ∧ 0 < k ∧ 0 < m ∧ p + Nat.fib k * lucas m = 888 :=
  ⟨887, 1, 1, by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩
private theorem exists_889 :
    ∃ p k m : ℕ, Nat.Prime p ∧ p ≠ 2 ∧ 0 < k ∧ 0 < m ∧ p + Nat.fib k * lucas m = 889 :=
  ⟨887, 3, 1, by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩
private theorem exists_890 :
    ∃ p k m : ℕ, Nat.Prime p ∧ p ≠ 2 ∧ 0 < k ∧ 0 < m ∧ p + Nat.fib k * lucas m = 890 :=
  ⟨887, 1, 2, by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩
private theorem exists_891 :
    ∃ p k m : ℕ, Nat.Prime p ∧ p ≠ 2 ∧ 0 < k ∧ 0 < m ∧ p + Nat.fib k * lucas m = 891 :=
  ⟨887, 1, 3, by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩
private theorem exists_892 :
    ∃ p k m : ℕ, Nat.Prime p ∧ p ≠ 2 ∧ 0 < k ∧ 0 < m ∧ p + Nat.fib k * lucas m = 892 :=
  ⟨881, 1, 5, by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩
private theorem exists_893 :
    ∃ p k m : ℕ, Nat.Prime p ∧ p ≠ 2 ∧ 0 < k ∧ 0 < m ∧ p + Nat.fib k * lucas m = 893 :=
  ⟨571, 1, 12, by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩
private theorem exists_894 :
    ∃ p k m : ℕ, Nat.Prime p ∧ p ≠ 2 ∧ 0 < k ∧ 0 < m ∧ p + Nat.fib k * lucas m = 894 :=
  ⟨887, 1, 4, by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩
private theorem exists_895 :
    ∃ p k m : ℕ, Nat.Prime p ∧ p ≠ 2 ∧ 0 < k ∧ 0 < m ∧ p + Nat.fib k * lucas m = 895 :=
  ⟨877, 1, 6, by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩
private theorem exists_896 :
    ∃ p k m : ℕ, Nat.Prime p ∧ p ≠ 2 ∧ 0 < k ∧ 0 < m ∧ p + Nat.fib k * lucas m = 896 :=
  ⟨773, 1, 10, by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩
private theorem exists_897 :
    ∃ p k m : ℕ, Nat.Prime p ∧ p ≠ 2 ∧ 0 < k ∧ 0 < m ∧ p + Nat.fib k * lucas m = 897 :=
  ⟨821, 1, 9, by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩
private theorem exists_898 :
    ∃ p k m : ℕ, Nat.Prime p ∧ p ≠ 2 ∧ 0 < k ∧ 0 < m ∧ p + Nat.fib k * lucas m = 898 :=
  ⟨887, 1, 5, by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩
private theorem exists_899 :
    ∃ p k m : ℕ, Nat.Prime p ∧ p ≠ 2 ∧ 0 < k ∧ 0 < m ∧ p + Nat.fib k * lucas m = 899 :=
  ⟨881, 1, 6, by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩
private theorem exists_900 :
    ∃ p k m : ℕ, Nat.Prime p ∧ p ≠ 2 ∧ 0 < k ∧ 0 < m ∧ p + Nat.fib k * lucas m = 900 :=
  ⟨853, 1, 8, by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩

private theorem block_751_775 (n : ℕ) (hlo : 751 ≤ n) (hhi : n ≤ 775) :
    ∃ p k m : ℕ, Nat.Prime p ∧ p ≠ 2 ∧ 0 < k ∧ 0 < m ∧ p + Nat.fib k * lucas m = n := by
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
    ∃ p k m : ℕ, Nat.Prime p ∧ p ≠ 2 ∧ 0 < k ∧ 0 < m ∧ p + Nat.fib k * lucas m = n := by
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
    ∃ p k m : ℕ, Nat.Prime p ∧ p ≠ 2 ∧ 0 < k ∧ 0 < m ∧ p + Nat.fib k * lucas m = n := by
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
    ∃ p k m : ℕ, Nat.Prime p ∧ p ≠ 2 ∧ 0 < k ∧ 0 < m ∧ p + Nat.fib k * lucas m = n := by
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
    ∃ p k m : ℕ, Nat.Prime p ∧ p ≠ 2 ∧ 0 < k ∧ 0 < m ∧ p + Nat.fib k * lucas m = n := by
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
    ∃ p k m : ℕ, Nat.Prime p ∧ p ≠ 2 ∧ 0 < k ∧ 0 < m ∧ p + Nat.fib k * lucas m = n := by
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
    ∃ p k m : ℕ, Nat.Prime p ∧ p ≠ 2 ∧ 0 < k ∧ 0 < m ∧ p + Nat.fib k * lucas m = n := by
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

def H1 : Prop := ∀ n : ℕ, 750 < n → n ≤ 900 → ∃ p k m : ℕ, Nat.Prime p ∧ p ≠ 2 ∧ 0 < k ∧ 0 < m ∧ p + Nat.fib k * lucas m = n

def H2 : Prop := ∀ n : ℕ, 900 < n → ∃ p k m : ℕ, Nat.Prime p ∧ p ≠ 2 ∧ 0 < k ∧ 0 < m ∧ p + Nat.fib k * lucas m = n

theorem H1_holds : H1 := by
  intro n hlo hhi
  have hl : 751 ≤ n := by omega
  exact of_range n hl hhi

theorem main : H1 → H2 → OMA.R_oeis_a316141_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 n hlo
  by_cases hle : n ≤ 900
  · exact h1 n hlo hle
  · exact h2 n (by omega)

end OMA.R_oeis_a316141_R1_H2_R1_H2_R1_H2_R1_H2_R1

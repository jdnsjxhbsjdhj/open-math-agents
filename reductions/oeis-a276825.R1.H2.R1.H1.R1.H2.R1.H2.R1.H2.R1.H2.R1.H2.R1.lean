import OMAReductions.R_oeis_a276825_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1
import Mathlib

/-! Threshold split for H2 of oeis-a276825.R1.H2.R1.H1.R1.H2.R1.H2.R1.H2.R1.H2.R1 at k = 906 (cases in [757, 906]). -/

namespace OMA.R_oeis_a276825_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

private theorem exists_757 :
    ∃ x : ℕ, 0 < x ∧ x < 757 ∧ let q := 757 ^ 2 + 757 * x + x ^ 2; (757 - x = 1 ∧ q.primeFactorsList.length ≤ 2) ∨ (Nat.Prime (757 - x) ∧ Nat.Prime q) :=
  ⟨6, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
private theorem exists_758 :
    ∃ x : ℕ, 0 < x ∧ x < 758 ∧ let q := 758 ^ 2 + 758 * x + x ^ 2; (758 - x = 1 ∧ q.primeFactorsList.length ≤ 2) ∨ (Nat.Prime (758 - x) ∧ Nat.Prime q) :=
  ⟨19, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
private theorem exists_759 :
    ∃ x : ℕ, 0 < x ∧ x < 759 ∧ let q := 759 ^ 2 + 759 * x + x ^ 2; (759 - x = 1 ∧ q.primeFactorsList.length ≤ 2) ∨ (Nat.Prime (759 - x) ∧ Nat.Prime q) :=
  ⟨16, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
private theorem exists_760 :
    ∃ x : ℕ, 0 < x ∧ x < 760 ∧ let q := 760 ^ 2 + 760 * x + x ^ 2; (760 - x = 1 ∧ q.primeFactorsList.length ≤ 2) ∨ (Nat.Prime (760 - x) ∧ Nat.Prime q) :=
  ⟨17, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
private theorem exists_761 :
    ∃ x : ℕ, 0 < x ∧ x < 761 ∧ let q := 761 ^ 2 + 761 * x + x ^ 2; (761 - x = 1 ∧ q.primeFactorsList.length ≤ 2) ∨ (Nat.Prime (761 - x) ∧ Nat.Prime q) :=
  ⟨4, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
private theorem exists_762 :
    ∃ x : ℕ, 0 < x ∧ x < 762 ∧ let q := 762 ^ 2 + 762 * x + x ^ 2; (762 - x = 1 ∧ q.primeFactorsList.length ≤ 2) ∨ (Nat.Prime (762 - x) ∧ Nat.Prime q) :=
  ⟨1, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
private theorem exists_763 :
    ∃ x : ℕ, 0 < x ∧ x < 763 ∧ let q := 763 ^ 2 + 763 * x + x ^ 2; (763 - x = 1 ∧ q.primeFactorsList.length ≤ 2) ∨ (Nat.Prime (763 - x) ∧ Nat.Prime q) :=
  ⟨12, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
private theorem exists_764 :
    ∃ x : ℕ, 0 < x ∧ x < 764 ∧ let q := 764 ^ 2 + 764 * x + x ^ 2; (764 - x = 1 ∧ q.primeFactorsList.length ≤ 2) ∨ (Nat.Prime (764 - x) ∧ Nat.Prime q) :=
  ⟨3, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
private theorem exists_765 :
    ∃ x : ℕ, 0 < x ∧ x < 765 ∧ let q := 765 ^ 2 + 765 * x + x ^ 2; (765 - x = 1 ∧ q.primeFactorsList.length ≤ 2) ∨ (Nat.Prime (765 - x) ∧ Nat.Prime q) :=
  ⟨38, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
private theorem exists_766 :
    ∃ x : ℕ, 0 < x ∧ x < 766 ∧ let q := 766 ^ 2 + 766 * x + x ^ 2; (766 - x = 1 ∧ q.primeFactorsList.length ≤ 2) ∨ (Nat.Prime (766 - x) ∧ Nat.Prime q) :=
  ⟨57, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
private theorem exists_767 :
    ∃ x : ℕ, 0 < x ∧ x < 767 ∧ let q := 767 ^ 2 + 767 * x + x ^ 2; (767 - x = 1 ∧ q.primeFactorsList.length ≤ 2) ∨ (Nat.Prime (767 - x) ∧ Nat.Prime q) :=
  ⟨10, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
private theorem exists_768 :
    ∃ x : ℕ, 0 < x ∧ x < 768 ∧ let q := 768 ^ 2 + 768 * x + x ^ 2; (768 - x = 1 ∧ q.primeFactorsList.length ≤ 2) ∨ (Nat.Prime (768 - x) ∧ Nat.Prime q) :=
  ⟨49, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
private theorem exists_769 :
    ∃ x : ℕ, 0 < x ∧ x < 769 ∧ let q := 769 ^ 2 + 769 * x + x ^ 2; (769 - x = 1 ∧ q.primeFactorsList.length ≤ 2) ∨ (Nat.Prime (769 - x) ∧ Nat.Prime q) :=
  ⟨8, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
private theorem exists_770 :
    ∃ x : ℕ, 0 < x ∧ x < 770 ∧ let q := 770 ^ 2 + 770 * x + x ^ 2; (770 - x = 1 ∧ q.primeFactorsList.length ≤ 2) ∨ (Nat.Prime (770 - x) ∧ Nat.Prime q) :=
  ⟨31, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
private theorem exists_771 :
    ∃ x : ℕ, 0 < x ∧ x < 771 ∧ let q := 771 ^ 2 + 771 * x + x ^ 2; (771 - x = 1 ∧ q.primeFactorsList.length ≤ 2) ∨ (Nat.Prime (771 - x) ∧ Nat.Prime q) :=
  ⟨70, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
private theorem exists_772 :
    ∃ x : ℕ, 0 < x ∧ x < 772 ∧ let q := 772 ^ 2 + 772 * x + x ^ 2; (772 - x = 1 ∧ q.primeFactorsList.length ≤ 2) ∨ (Nat.Prime (772 - x) ∧ Nat.Prime q) :=
  ⟨21, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
private theorem exists_773 :
    ∃ x : ℕ, 0 < x ∧ x < 773 ∧ let q := 773 ^ 2 + 773 * x + x ^ 2; (773 - x = 1 ∧ q.primeFactorsList.length ≤ 2) ∨ (Nat.Prime (773 - x) ∧ Nat.Prime q) :=
  ⟨22, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
private theorem exists_774 :
    ∃ x : ℕ, 0 < x ∧ x < 774 ∧ let q := 774 ^ 2 + 774 * x + x ^ 2; (774 - x = 1 ∧ q.primeFactorsList.length ≤ 2) ∨ (Nat.Prime (774 - x) ∧ Nat.Prime q) :=
  ⟨5, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
private theorem exists_775 :
    ∃ x : ℕ, 0 < x ∧ x < 775 ∧ let q := 775 ^ 2 + 775 * x + x ^ 2; (775 - x = 1 ∧ q.primeFactorsList.length ≤ 2) ∨ (Nat.Prime (775 - x) ∧ Nat.Prime q) :=
  ⟨2, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
private theorem exists_776 :
    ∃ x : ℕ, 0 < x ∧ x < 776 ∧ let q := 776 ^ 2 + 776 * x + x ^ 2; (776 - x = 1 ∧ q.primeFactorsList.length ≤ 2) ∨ (Nat.Prime (776 - x) ∧ Nat.Prime q) :=
  ⟨15, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
private theorem exists_777 :
    ∃ x : ℕ, 0 < x ∧ x < 777 ∧ let q := 777 ^ 2 + 777 * x + x ^ 2; (777 - x = 1 ∧ q.primeFactorsList.length ≤ 2) ∨ (Nat.Prime (777 - x) ∧ Nat.Prime q) :=
  ⟨20, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
private theorem exists_778 :
    ∃ x : ℕ, 0 < x ∧ x < 778 ∧ let q := 778 ^ 2 + 778 * x + x ^ 2; (778 - x = 1 ∧ q.primeFactorsList.length ≤ 2) ∨ (Nat.Prime (778 - x) ∧ Nat.Prime q) :=
  ⟨5, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
private theorem exists_779 :
    ∃ x : ℕ, 0 < x ∧ x < 779 ∧ let q := 779 ^ 2 + 779 * x + x ^ 2; (779 - x = 1 ∧ q.primeFactorsList.length ≤ 2) ∨ (Nat.Prime (779 - x) ∧ Nat.Prime q) :=
  ⟨6, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
private theorem exists_780 :
    ∃ x : ℕ, 0 < x ∧ x < 780 ∧ let q := 780 ^ 2 + 780 * x + x ^ 2; (780 - x = 1 ∧ q.primeFactorsList.length ≤ 2) ∨ (Nat.Prime (780 - x) ∧ Nat.Prime q) :=
  ⟨29, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
private theorem exists_781 :
    ∃ x : ℕ, 0 < x ∧ x < 781 ∧ let q := 781 ^ 2 + 781 * x + x ^ 2; (781 - x = 1 ∧ q.primeFactorsList.length ≤ 2) ∨ (Nat.Prime (781 - x) ∧ Nat.Prime q) :=
  ⟨12, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
private theorem exists_782 :
    ∃ x : ℕ, 0 < x ∧ x < 782 ∧ let q := 782 ^ 2 + 782 * x + x ^ 2; (782 - x = 1 ∧ q.primeFactorsList.length ≤ 2) ∨ (Nat.Prime (782 - x) ∧ Nat.Prime q) :=
  ⟨9, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
private theorem exists_783 :
    ∃ x : ℕ, 0 < x ∧ x < 783 ∧ let q := 783 ^ 2 + 783 * x + x ^ 2; (783 - x = 1 ∧ q.primeFactorsList.length ≤ 2) ∨ (Nat.Prime (783 - x) ∧ Nat.Prime q) :=
  ⟨32, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
private theorem exists_784 :
    ∃ x : ℕ, 0 < x ∧ x < 784 ∧ let q := 784 ^ 2 + 784 * x + x ^ 2; (784 - x = 1 ∧ q.primeFactorsList.length ≤ 2) ∨ (Nat.Prime (784 - x) ∧ Nat.Prime q) :=
  ⟨11, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
private theorem exists_785 :
    ∃ x : ℕ, 0 < x ∧ x < 785 ∧ let q := 785 ^ 2 + 785 * x + x ^ 2; (785 - x = 1 ∧ q.primeFactorsList.length ≤ 2) ∨ (Nat.Prime (785 - x) ∧ Nat.Prime q) :=
  ⟨12, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
private theorem exists_786 :
    ∃ x : ℕ, 0 < x ∧ x < 786 ∧ let q := 786 ^ 2 + 786 * x + x ^ 2; (786 - x = 1 ∧ q.primeFactorsList.length ≤ 2) ∨ (Nat.Prime (786 - x) ∧ Nat.Prime q) :=
  ⟨13, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
private theorem exists_787 :
    ∃ x : ℕ, 0 < x ∧ x < 787 ∧ let q := 787 ^ 2 + 787 * x + x ^ 2; (787 - x = 1 ∧ q.primeFactorsList.length ≤ 2) ∨ (Nat.Prime (787 - x) ∧ Nat.Prime q) :=
  ⟨14, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
private theorem exists_788 :
    ∃ x : ℕ, 0 < x ∧ x < 788 ∧ let q := 788 ^ 2 + 788 * x + x ^ 2; (788 - x = 1 ∧ q.primeFactorsList.length ≤ 2) ∨ (Nat.Prime (788 - x) ∧ Nat.Prime q) :=
  ⟨19, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
private theorem exists_789 :
    ∃ x : ℕ, 0 < x ∧ x < 789 ∧ let q := 789 ^ 2 + 789 * x + x ^ 2; (789 - x = 1 ∧ q.primeFactorsList.length ≤ 2) ∨ (Nat.Prime (789 - x) ∧ Nat.Prime q) :=
  ⟨28, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
private theorem exists_790 :
    ∃ x : ℕ, 0 < x ∧ x < 790 ∧ let q := 790 ^ 2 + 790 * x + x ^ 2; (790 - x = 1 ∧ q.primeFactorsList.length ≤ 2) ∨ (Nat.Prime (790 - x) ∧ Nat.Prime q) :=
  ⟨21, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
private theorem exists_791 :
    ∃ x : ℕ, 0 < x ∧ x < 791 ∧ let q := 791 ^ 2 + 791 * x + x ^ 2; (791 - x = 1 ∧ q.primeFactorsList.length ≤ 2) ∨ (Nat.Prime (791 - x) ∧ Nat.Prime q) :=
  ⟨4, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
private theorem exists_792 :
    ∃ x : ℕ, 0 < x ∧ x < 792 ∧ let q := 792 ^ 2 + 792 * x + x ^ 2; (792 - x = 1 ∧ q.primeFactorsList.length ≤ 2) ∨ (Nat.Prime (792 - x) ∧ Nat.Prime q) :=
  ⟨5, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
private theorem exists_793 :
    ∃ x : ℕ, 0 < x ∧ x < 793 ∧ let q := 793 ^ 2 + 793 * x + x ^ 2; (793 - x = 1 ∧ q.primeFactorsList.length ≤ 2) ∨ (Nat.Prime (793 - x) ∧ Nat.Prime q) :=
  ⟨84, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
private theorem exists_794 :
    ∃ x : ℕ, 0 < x ∧ x < 794 ∧ let q := 794 ^ 2 + 794 * x + x ^ 2; (794 - x = 1 ∧ q.primeFactorsList.length ≤ 2) ∨ (Nat.Prime (794 - x) ∧ Nat.Prime q) :=
  ⟨7, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
private theorem exists_795 :
    ∃ x : ℕ, 0 < x ∧ x < 795 ∧ let q := 795 ^ 2 + 795 * x + x ^ 2; (795 - x = 1 ∧ q.primeFactorsList.length ≤ 2) ∨ (Nat.Prime (795 - x) ∧ Nat.Prime q) :=
  ⟨52, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
private theorem exists_796 :
    ∃ x : ℕ, 0 < x ∧ x < 796 ∧ let q := 796 ^ 2 + 796 * x + x ^ 2; (796 - x = 1 ∧ q.primeFactorsList.length ≤ 2) ∨ (Nat.Prime (796 - x) ∧ Nat.Prime q) :=
  ⟨23, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
private theorem exists_797 :
    ∃ x : ℕ, 0 < x ∧ x < 797 ∧ let q := 797 ^ 2 + 797 * x + x ^ 2; (797 - x = 1 ∧ q.primeFactorsList.length ≤ 2) ∨ (Nat.Prime (797 - x) ∧ Nat.Prime q) :=
  ⟨28, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
private theorem exists_798 :
    ∃ x : ℕ, 0 < x ∧ x < 798 ∧ let q := 798 ^ 2 + 798 * x + x ^ 2; (798 - x = 1 ∧ q.primeFactorsList.length ≤ 2) ∨ (Nat.Prime (798 - x) ∧ Nat.Prime q) :=
  ⟨1, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
private theorem exists_799 :
    ∃ x : ℕ, 0 < x ∧ x < 799 ∧ let q := 799 ^ 2 + 799 * x + x ^ 2; (799 - x = 1 ∧ q.primeFactorsList.length ≤ 2) ∨ (Nat.Prime (799 - x) ∧ Nat.Prime q) :=
  ⟨12, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
private theorem exists_800 :
    ∃ x : ℕ, 0 < x ∧ x < 800 ∧ let q := 800 ^ 2 + 800 * x + x ^ 2; (800 - x = 1 ∧ q.primeFactorsList.length ≤ 2) ∨ (Nat.Prime (800 - x) ∧ Nat.Prime q) :=
  ⟨31, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
private theorem exists_801 :
    ∃ x : ℕ, 0 < x ∧ x < 801 ∧ let q := 801 ^ 2 + 801 * x + x ^ 2; (801 - x = 1 ∧ q.primeFactorsList.length ≤ 2) ∨ (Nat.Prime (801 - x) ∧ Nat.Prime q) :=
  ⟨140, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
private theorem exists_802 :
    ∃ x : ℕ, 0 < x ∧ x < 802 ∧ let q := 802 ^ 2 + 802 * x + x ^ 2; (802 - x = 1 ∧ q.primeFactorsList.length ≤ 2) ∨ (Nat.Prime (802 - x) ∧ Nat.Prime q) :=
  ⟨41, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
private theorem exists_803 :
    ∃ x : ℕ, 0 < x ∧ x < 803 ∧ let q := 803 ^ 2 + 803 * x + x ^ 2; (803 - x = 1 ∧ q.primeFactorsList.length ≤ 2) ∨ (Nat.Prime (803 - x) ∧ Nat.Prime q) :=
  ⟨42, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
private theorem exists_804 :
    ∃ x : ℕ, 0 < x ∧ x < 804 ∧ let q := 804 ^ 2 + 804 * x + x ^ 2; (804 - x = 1 ∧ q.primeFactorsList.length ≤ 2) ∨ (Nat.Prime (804 - x) ∧ Nat.Prime q) :=
  ⟨35, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
private theorem exists_805 :
    ∃ x : ℕ, 0 < x ∧ x < 805 ∧ let q := 805 ^ 2 + 805 * x + x ^ 2; (805 - x = 1 ∧ q.primeFactorsList.length ≤ 2) ∨ (Nat.Prime (805 - x) ∧ Nat.Prime q) :=
  ⟨8, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
private theorem exists_806 :
    ∃ x : ℕ, 0 < x ∧ x < 806 ∧ let q := 806 ^ 2 + 806 * x + x ^ 2; (806 - x = 1 ∧ q.primeFactorsList.length ≤ 2) ∨ (Nat.Prime (806 - x) ∧ Nat.Prime q) :=
  ⟨19, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
private theorem exists_807 :
    ∃ x : ℕ, 0 < x ∧ x < 807 ∧ let q := 807 ^ 2 + 807 * x + x ^ 2; (807 - x = 1 ∧ q.primeFactorsList.length ≤ 2) ∨ (Nat.Prime (807 - x) ∧ Nat.Prime q) :=
  ⟨10, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
private theorem exists_808 :
    ∃ x : ℕ, 0 < x ∧ x < 808 ∧ let q := 808 ^ 2 + 808 * x + x ^ 2; (808 - x = 1 ∧ q.primeFactorsList.length ≤ 2) ∨ (Nat.Prime (808 - x) ∧ Nat.Prime q) :=
  ⟨11, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
private theorem exists_809 :
    ∃ x : ℕ, 0 < x ∧ x < 809 ∧ let q := 809 ^ 2 + 809 * x + x ^ 2; (809 - x = 1 ∧ q.primeFactorsList.length ≤ 2) ∨ (Nat.Prime (809 - x) ∧ Nat.Prime q) :=
  ⟨52, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
private theorem exists_810 :
    ∃ x : ℕ, 0 < x ∧ x < 810 ∧ let q := 810 ^ 2 + 810 * x + x ^ 2; (810 - x = 1 ∧ q.primeFactorsList.length ≤ 2) ∨ (Nat.Prime (810 - x) ∧ Nat.Prime q) :=
  ⟨109, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
private theorem exists_811 :
    ∃ x : ℕ, 0 < x ∧ x < 811 ∧ let q := 811 ^ 2 + 811 * x + x ^ 2; (811 - x = 1 ∧ q.primeFactorsList.length ≤ 2) ∨ (Nat.Prime (811 - x) ∧ Nat.Prime q) :=
  ⟨14, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
private theorem exists_812 :
    ∃ x : ℕ, 0 < x ∧ x < 812 ∧ let q := 812 ^ 2 + 812 * x + x ^ 2; (812 - x = 1 ∧ q.primeFactorsList.length ≤ 2) ∨ (Nat.Prime (812 - x) ∧ Nat.Prime q) :=
  ⟨1, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
private theorem exists_813 :
    ∃ x : ℕ, 0 < x ∧ x < 813 ∧ let q := 813 ^ 2 + 813 * x + x ^ 2; (813 - x = 1 ∧ q.primeFactorsList.length ≤ 2) ∨ (Nat.Prime (813 - x) ∧ Nat.Prime q) :=
  ⟨40, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
private theorem exists_814 :
    ∃ x : ℕ, 0 < x ∧ x < 814 ∧ let q := 814 ^ 2 + 814 * x + x ^ 2; (814 - x = 1 ∧ q.primeFactorsList.length ≤ 2) ∨ (Nat.Prime (814 - x) ∧ Nat.Prime q) :=
  ⟨3, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
private theorem exists_815 :
    ∃ x : ℕ, 0 < x ∧ x < 815 ∧ let q := 815 ^ 2 + 815 * x + x ^ 2; (815 - x = 1 ∧ q.primeFactorsList.length ≤ 2) ∨ (Nat.Prime (815 - x) ∧ Nat.Prime q) :=
  ⟨4, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
private theorem exists_816 :
    ∃ x : ℕ, 0 < x ∧ x < 816 ∧ let q := 816 ^ 2 + 816 * x + x ^ 2; (816 - x = 1 ∧ q.primeFactorsList.length ≤ 2) ∨ (Nat.Prime (816 - x) ∧ Nat.Prime q) :=
  ⟨47, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
private theorem exists_817 :
    ∃ x : ℕ, 0 < x ∧ x < 817 ∧ let q := 817 ^ 2 + 817 * x + x ^ 2; (817 - x = 1 ∧ q.primeFactorsList.length ≤ 2) ∨ (Nat.Prime (817 - x) ∧ Nat.Prime q) :=
  ⟨84, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
private theorem exists_818 :
    ∃ x : ℕ, 0 < x ∧ x < 818 ∧ let q := 818 ^ 2 + 818 * x + x ^ 2; (818 - x = 1 ∧ q.primeFactorsList.length ≤ 2) ∨ (Nat.Prime (818 - x) ∧ Nat.Prime q) :=
  ⟨57, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
private theorem exists_819 :
    ∃ x : ℕ, 0 < x ∧ x < 819 ∧ let q := 819 ^ 2 + 819 * x + x ^ 2; (819 - x = 1 ∧ q.primeFactorsList.length ≤ 2) ∨ (Nat.Prime (819 - x) ∧ Nat.Prime q) :=
  ⟨10, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
private theorem exists_820 :
    ∃ x : ℕ, 0 < x ∧ x < 820 ∧ let q := 820 ^ 2 + 820 * x + x ^ 2; (820 - x = 1 ∧ q.primeFactorsList.length ≤ 2) ∨ (Nat.Prime (820 - x) ∧ Nat.Prime q) :=
  ⟨47, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
private theorem exists_821 :
    ∃ x : ℕ, 0 < x ∧ x < 821 ∧ let q := 821 ^ 2 + 821 * x + x ^ 2; (821 - x = 1 ∧ q.primeFactorsList.length ≤ 2) ∨ (Nat.Prime (821 - x) ∧ Nat.Prime q) :=
  ⟨12, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
private theorem exists_822 :
    ∃ x : ℕ, 0 < x ∧ x < 822 ∧ let q := 822 ^ 2 + 822 * x + x ^ 2; (822 - x = 1 ∧ q.primeFactorsList.length ≤ 2) ∨ (Nat.Prime (822 - x) ∧ Nat.Prime q) :=
  ⟨65, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
private theorem exists_823 :
    ∃ x : ℕ, 0 < x ∧ x < 823 ∧ let q := 823 ^ 2 + 823 * x + x ^ 2; (823 - x = 1 ∧ q.primeFactorsList.length ≤ 2) ∨ (Nat.Prime (823 - x) ∧ Nat.Prime q) :=
  ⟨132, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
private theorem exists_824 :
    ∃ x : ℕ, 0 < x ∧ x < 824 ∧ let q := 824 ^ 2 + 824 * x + x ^ 2; (824 - x = 1 ∧ q.primeFactorsList.length ≤ 2) ∨ (Nat.Prime (824 - x) ∧ Nat.Prime q) :=
  ⟨51, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
private theorem exists_825 :
    ∃ x : ℕ, 0 < x ∧ x < 825 ∧ let q := 825 ^ 2 + 825 * x + x ^ 2; (825 - x = 1 ∧ q.primeFactorsList.length ≤ 2) ∨ (Nat.Prime (825 - x) ∧ Nat.Prime q) :=
  ⟨14, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
private theorem exists_826 :
    ∃ x : ℕ, 0 < x ∧ x < 826 ∧ let q := 826 ^ 2 + 826 * x + x ^ 2; (826 - x = 1 ∧ q.primeFactorsList.length ≤ 2) ∨ (Nat.Prime (826 - x) ∧ Nat.Prime q) :=
  ⟨17, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
private theorem exists_827 :
    ∃ x : ℕ, 0 < x ∧ x < 827 ∧ let q := 827 ^ 2 + 827 * x + x ^ 2; (827 - x = 1 ∧ q.primeFactorsList.length ≤ 2) ∨ (Nat.Prime (827 - x) ∧ Nat.Prime q) :=
  ⟨54, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
private theorem exists_828 :
    ∃ x : ℕ, 0 < x ∧ x < 828 ∧ let q := 828 ^ 2 + 828 * x + x ^ 2; (828 - x = 1 ∧ q.primeFactorsList.length ≤ 2) ∨ (Nat.Prime (828 - x) ∧ Nat.Prime q) :=
  ⟨41, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
private theorem exists_829 :
    ∃ x : ℕ, 0 < x ∧ x < 829 ∧ let q := 829 ^ 2 + 829 * x + x ^ 2; (829 - x = 1 ∧ q.primeFactorsList.length ≤ 2) ∨ (Nat.Prime (829 - x) ∧ Nat.Prime q) :=
  ⟨42, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
private theorem exists_830 :
    ∃ x : ℕ, 0 < x ∧ x < 830 ∧ let q := 830 ^ 2 + 830 * x + x ^ 2; (830 - x = 1 ∧ q.primeFactorsList.length ≤ 2) ∨ (Nat.Prime (830 - x) ∧ Nat.Prime q) :=
  ⟨3, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
private theorem exists_831 :
    ∃ x : ℕ, 0 < x ∧ x < 831 ∧ let q := 831 ^ 2 + 831 * x + x ^ 2; (831 - x = 1 ∧ q.primeFactorsList.length ≤ 2) ∨ (Nat.Prime (831 - x) ∧ Nat.Prime q) :=
  ⟨70, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
private theorem exists_832 :
    ∃ x : ℕ, 0 < x ∧ x < 832 ∧ let q := 832 ^ 2 + 832 * x + x ^ 2; (832 - x = 1 ∧ q.primeFactorsList.length ≤ 2) ∨ (Nat.Prime (832 - x) ∧ Nat.Prime q) :=
  ⟨9, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
private theorem exists_833 :
    ∃ x : ℕ, 0 < x ∧ x < 833 ∧ let q := 833 ^ 2 + 833 * x + x ^ 2; (833 - x = 1 ∧ q.primeFactorsList.length ≤ 2) ∨ (Nat.Prime (833 - x) ∧ Nat.Prime q) :=
  ⟨6, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
private theorem exists_834 :
    ∃ x : ℕ, 0 < x ∧ x < 834 ∧ let q := 834 ^ 2 + 834 * x + x ^ 2; (834 - x = 1 ∧ q.primeFactorsList.length ≤ 2) ∨ (Nat.Prime (834 - x) ∧ Nat.Prime q) :=
  ⟨7, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
private theorem exists_835 :
    ∃ x : ℕ, 0 < x ∧ x < 835 ∧ let q := 835 ^ 2 + 835 * x + x ^ 2; (835 - x = 1 ∧ q.primeFactorsList.length ≤ 2) ∨ (Nat.Prime (835 - x) ∧ Nat.Prime q) :=
  ⟨24, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
private theorem exists_836 :
    ∃ x : ℕ, 0 < x ∧ x < 836 ∧ let q := 836 ^ 2 + 836 * x + x ^ 2; (836 - x = 1 ∧ q.primeFactorsList.length ≤ 2) ∨ (Nat.Prime (836 - x) ∧ Nat.Prime q) :=
  ⟨7, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
private theorem exists_837 :
    ∃ x : ℕ, 0 < x ∧ x < 837 ∧ let q := 837 ^ 2 + 837 * x + x ^ 2; (837 - x = 1 ∧ q.primeFactorsList.length ≤ 2) ∨ (Nat.Prime (837 - x) ∧ Nat.Prime q) :=
  ⟨14, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
private theorem exists_838 :
    ∃ x : ℕ, 0 < x ∧ x < 838 ∧ let q := 838 ^ 2 + 838 * x + x ^ 2; (838 - x = 1 ∧ q.primeFactorsList.length ≤ 2) ∨ (Nat.Prime (838 - x) ∧ Nat.Prime q) :=
  ⟨11, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
private theorem exists_839 :
    ∃ x : ℕ, 0 < x ∧ x < 839 ∧ let q := 839 ^ 2 + 839 * x + x ^ 2; (839 - x = 1 ∧ q.primeFactorsList.length ≤ 2) ∨ (Nat.Prime (839 - x) ∧ Nat.Prime q) :=
  ⟨30, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
private theorem exists_840 :
    ∃ x : ℕ, 0 < x ∧ x < 840 ∧ let q := 840 ^ 2 + 840 * x + x ^ 2; (840 - x = 1 ∧ q.primeFactorsList.length ≤ 2) ∨ (Nat.Prime (840 - x) ∧ Nat.Prime q) :=
  ⟨19, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
private theorem exists_841 :
    ∃ x : ℕ, 0 < x ∧ x < 841 ∧ let q := 841 ^ 2 + 841 * x + x ^ 2; (841 - x = 1 ∧ q.primeFactorsList.length ≤ 2) ∨ (Nat.Prime (841 - x) ∧ Nat.Prime q) :=
  ⟨80, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
private theorem exists_842 :
    ∃ x : ℕ, 0 < x ∧ x < 842 ∧ let q := 842 ^ 2 + 842 * x + x ^ 2; (842 - x = 1 ∧ q.primeFactorsList.length ≤ 2) ∨ (Nat.Prime (842 - x) ∧ Nat.Prime q) :=
  ⟨3, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
private theorem exists_843 :
    ∃ x : ℕ, 0 < x ∧ x < 843 ∧ let q := 843 ^ 2 + 843 * x + x ^ 2; (843 - x = 1 ∧ q.primeFactorsList.length ≤ 2) ∨ (Nat.Prime (843 - x) ∧ Nat.Prime q) :=
  ⟨4, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
private theorem exists_844 :
    ∃ x : ℕ, 0 < x ∧ x < 844 ∧ let q := 844 ^ 2 + 844 * x + x ^ 2; (844 - x = 1 ∧ q.primeFactorsList.length ≤ 2) ∨ (Nat.Prime (844 - x) ∧ Nat.Prime q) :=
  ⟨5, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
private theorem exists_845 :
    ∃ x : ℕ, 0 < x ∧ x < 845 ∧ let q := 845 ^ 2 + 845 * x + x ^ 2; (845 - x = 1 ∧ q.primeFactorsList.length ≤ 2) ∨ (Nat.Prime (845 - x) ∧ Nat.Prime q) :=
  ⟨18, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
private theorem exists_846 :
    ∃ x : ℕ, 0 < x ∧ x < 846 ∧ let q := 846 ^ 2 + 846 * x + x ^ 2; (846 - x = 1 ∧ q.primeFactorsList.length ≤ 2) ∨ (Nat.Prime (846 - x) ∧ Nat.Prime q) :=
  ⟨7, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
private theorem exists_847 :
    ∃ x : ℕ, 0 < x ∧ x < 847 ∧ let q := 847 ^ 2 + 847 * x + x ^ 2; (847 - x = 1 ∧ q.primeFactorsList.length ≤ 2) ∨ (Nat.Prime (847 - x) ∧ Nat.Prime q) :=
  ⟨24, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
private theorem exists_848 :
    ∃ x : ℕ, 0 < x ∧ x < 848 ∧ let q := 848 ^ 2 + 848 * x + x ^ 2; (848 - x = 1 ∧ q.primeFactorsList.length ≤ 2) ∨ (Nat.Prime (848 - x) ∧ Nat.Prime q) :=
  ⟨21, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
private theorem exists_849 :
    ∃ x : ℕ, 0 < x ∧ x < 849 ∧ let q := 849 ^ 2 + 849 * x + x ^ 2; (849 - x = 1 ∧ q.primeFactorsList.length ≤ 2) ∨ (Nat.Prime (849 - x) ∧ Nat.Prime q) :=
  ⟨26, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
private theorem exists_850 :
    ∃ x : ℕ, 0 < x ∧ x < 850 ∧ let q := 850 ^ 2 + 850 * x + x ^ 2; (850 - x = 1 ∧ q.primeFactorsList.length ≤ 2) ∨ (Nat.Prime (850 - x) ∧ Nat.Prime q) :=
  ⟨23, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
private theorem exists_851 :
    ∃ x : ℕ, 0 < x ∧ x < 851 ∧ let q := 851 ^ 2 + 851 * x + x ^ 2; (851 - x = 1 ∧ q.primeFactorsList.length ≤ 2) ∨ (Nat.Prime (851 - x) ∧ Nat.Prime q) :=
  ⟨12, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
private theorem exists_852 :
    ∃ x : ℕ, 0 < x ∧ x < 852 ∧ let q := 852 ^ 2 + 852 * x + x ^ 2; (852 - x = 1 ∧ q.primeFactorsList.length ≤ 2) ∨ (Nat.Prime (852 - x) ∧ Nat.Prime q) :=
  ⟨25, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
private theorem exists_853 :
    ∃ x : ℕ, 0 < x ∧ x < 853 ∧ let q := 853 ^ 2 + 853 * x + x ^ 2; (853 - x = 1 ∧ q.primeFactorsList.length ≤ 2) ∨ (Nat.Prime (853 - x) ∧ Nat.Prime q) :=
  ⟨30, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
private theorem exists_854 :
    ∃ x : ℕ, 0 < x ∧ x < 854 ∧ let q := 854 ^ 2 + 854 * x + x ^ 2; (854 - x = 1 ∧ q.primeFactorsList.length ≤ 2) ∨ (Nat.Prime (854 - x) ∧ Nat.Prime q) :=
  ⟨15, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
private theorem exists_855 :
    ∃ x : ℕ, 0 < x ∧ x < 855 ∧ let q := 855 ^ 2 + 855 * x + x ^ 2; (855 - x = 1 ∧ q.primeFactorsList.length ≤ 2) ∨ (Nat.Prime (855 - x) ∧ Nat.Prime q) :=
  ⟨26, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
private theorem exists_856 :
    ∃ x : ℕ, 0 < x ∧ x < 856 ∧ let q := 856 ^ 2 + 856 * x + x ^ 2; (856 - x = 1 ∧ q.primeFactorsList.length ≤ 2) ∨ (Nat.Prime (856 - x) ∧ Nat.Prime q) :=
  ⟨35, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
private theorem exists_857 :
    ∃ x : ℕ, 0 < x ∧ x < 857 ∧ let q := 857 ^ 2 + 857 * x + x ^ 2; (857 - x = 1 ∧ q.primeFactorsList.length ≤ 2) ∨ (Nat.Prime (857 - x) ∧ Nat.Prime q) :=
  ⟨28, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
private theorem exists_858 :
    ∃ x : ℕ, 0 < x ∧ x < 858 ∧ let q := 858 ^ 2 + 858 * x + x ^ 2; (858 - x = 1 ∧ q.primeFactorsList.length ≤ 2) ∨ (Nat.Prime (858 - x) ∧ Nat.Prime q) :=
  ⟨47, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
private theorem exists_859 :
    ∃ x : ℕ, 0 < x ∧ x < 859 ∧ let q := 859 ^ 2 + 859 * x + x ^ 2; (859 - x = 1 ∧ q.primeFactorsList.length ≤ 2) ∨ (Nat.Prime (859 - x) ∧ Nat.Prime q) :=
  ⟨2, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
private theorem exists_860 :
    ∃ x : ℕ, 0 < x ∧ x < 860 ∧ let q := 860 ^ 2 + 860 * x + x ^ 2; (860 - x = 1 ∧ q.primeFactorsList.length ≤ 2) ∨ (Nat.Prime (860 - x) ∧ Nat.Prime q) :=
  ⟨1, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
private theorem exists_861 :
    ∃ x : ℕ, 0 < x ∧ x < 861 ∧ let q := 861 ^ 2 + 861 * x + x ^ 2; (861 - x = 1 ∧ q.primeFactorsList.length ≤ 2) ∨ (Nat.Prime (861 - x) ∧ Nat.Prime q) :=
  ⟨2, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
private theorem exists_862 :
    ∃ x : ℕ, 0 < x ∧ x < 862 ∧ let q := 862 ^ 2 + 862 * x + x ^ 2; (862 - x = 1 ∧ q.primeFactorsList.length ≤ 2) ∨ (Nat.Prime (862 - x) ∧ Nat.Prime q) :=
  ⟨35, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
private theorem exists_863 :
    ∃ x : ℕ, 0 < x ∧ x < 863 ∧ let q := 863 ^ 2 + 863 * x + x ^ 2; (863 - x = 1 ∧ q.primeFactorsList.length ≤ 2) ∨ (Nat.Prime (863 - x) ∧ Nat.Prime q) :=
  ⟨10, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
private theorem exists_864 :
    ∃ x : ℕ, 0 < x ∧ x < 864 ∧ let q := 864 ^ 2 + 864 * x + x ^ 2; (864 - x = 1 ∧ q.primeFactorsList.length ≤ 2) ∨ (Nat.Prime (864 - x) ∧ Nat.Prime q) :=
  ⟨1, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
private theorem exists_865 :
    ∃ x : ℕ, 0 < x ∧ x < 865 ∧ let q := 865 ^ 2 + 865 * x + x ^ 2; (865 - x = 1 ∧ q.primeFactorsList.length ≤ 2) ∨ (Nat.Prime (865 - x) ∧ Nat.Prime q) :=
  ⟨38, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
private theorem exists_866 :
    ∃ x : ℕ, 0 < x ∧ x < 866 ∧ let q := 866 ^ 2 + 866 * x + x ^ 2; (866 - x = 1 ∧ q.primeFactorsList.length ≤ 2) ∨ (Nat.Prime (866 - x) ∧ Nat.Prime q) :=
  ⟨127, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
private theorem exists_867 :
    ∃ x : ℕ, 0 < x ∧ x < 867 ∧ let q := 867 ^ 2 + 867 * x + x ^ 2; (867 - x = 1 ∧ q.primeFactorsList.length ≤ 2) ∨ (Nat.Prime (867 - x) ∧ Nat.Prime q) :=
  ⟨4, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
private theorem exists_868 :
    ∃ x : ℕ, 0 < x ∧ x < 868 ∧ let q := 868 ^ 2 + 868 * x + x ^ 2; (868 - x = 1 ∧ q.primeFactorsList.length ≤ 2) ∨ (Nat.Prime (868 - x) ∧ Nat.Prime q) :=
  ⟨11, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
private theorem exists_869 :
    ∃ x : ℕ, 0 < x ∧ x < 869 ∧ let q := 869 ^ 2 + 869 * x + x ^ 2; (869 - x = 1 ∧ q.primeFactorsList.length ≤ 2) ∨ (Nat.Prime (869 - x) ∧ Nat.Prime q) :=
  ⟨6, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
private theorem exists_870 :
    ∃ x : ℕ, 0 < x ∧ x < 870 ∧ let q := 870 ^ 2 + 870 * x + x ^ 2; (870 - x = 1 ∧ q.primeFactorsList.length ≤ 2) ∨ (Nat.Prime (870 - x) ∧ Nat.Prime q) :=
  ⟨7, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
private theorem exists_871 :
    ∃ x : ℕ, 0 < x ∧ x < 871 ∧ let q := 871 ^ 2 + 871 * x + x ^ 2; (871 - x = 1 ∧ q.primeFactorsList.length ≤ 2) ∨ (Nat.Prime (871 - x) ∧ Nat.Prime q) :=
  ⟨8, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
private theorem exists_872 :
    ∃ x : ℕ, 0 < x ∧ x < 872 ∧ let q := 872 ^ 2 + 872 * x + x ^ 2; (872 - x = 1 ∧ q.primeFactorsList.length ≤ 2) ∨ (Nat.Prime (872 - x) ∧ Nat.Prime q) :=
  ⟨13, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
private theorem exists_873 :
    ∃ x : ℕ, 0 < x ∧ x < 873 ∧ let q := 873 ^ 2 + 873 * x + x ^ 2; (873 - x = 1 ∧ q.primeFactorsList.length ≤ 2) ∨ (Nat.Prime (873 - x) ∧ Nat.Prime q) :=
  ⟨86, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
private theorem exists_874 :
    ∃ x : ℕ, 0 < x ∧ x < 874 ∧ let q := 874 ^ 2 + 874 * x + x ^ 2; (874 - x = 1 ∧ q.primeFactorsList.length ≤ 2) ∨ (Nat.Prime (874 - x) ∧ Nat.Prime q) :=
  ⟨11, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
private theorem exists_875 :
    ∃ x : ℕ, 0 < x ∧ x < 875 ∧ let q := 875 ^ 2 + 875 * x + x ^ 2; (875 - x = 1 ∧ q.primeFactorsList.length ≤ 2) ∨ (Nat.Prime (875 - x) ∧ Nat.Prime q) :=
  ⟨48, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
private theorem exists_876 :
    ∃ x : ℕ, 0 < x ∧ x < 876 ∧ let q := 876 ^ 2 + 876 * x + x ^ 2; (876 - x = 1 ∧ q.primeFactorsList.length ≤ 2) ∨ (Nat.Prime (876 - x) ∧ Nat.Prime q) :=
  ⟨13, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
private theorem exists_877 :
    ∃ x : ℕ, 0 < x ∧ x < 877 ∧ let q := 877 ^ 2 + 877 * x + x ^ 2; (877 - x = 1 ∧ q.primeFactorsList.length ≤ 2) ∨ (Nat.Prime (877 - x) ∧ Nat.Prime q) :=
  ⟨20, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
private theorem exists_878 :
    ∃ x : ℕ, 0 < x ∧ x < 878 ∧ let q := 878 ^ 2 + 878 * x + x ^ 2; (878 - x = 1 ∧ q.primeFactorsList.length ≤ 2) ∨ (Nat.Prime (878 - x) ∧ Nat.Prime q) :=
  ⟨1, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
private theorem exists_879 :
    ∃ x : ℕ, 0 < x ∧ x < 879 ∧ let q := 879 ^ 2 + 879 * x + x ^ 2; (879 - x = 1 ∧ q.primeFactorsList.length ≤ 2) ∨ (Nat.Prime (879 - x) ∧ Nat.Prime q) :=
  ⟨26, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
private theorem exists_880 :
    ∃ x : ℕ, 0 < x ∧ x < 880 ∧ let q := 880 ^ 2 + 880 * x + x ^ 2; (880 - x = 1 ∧ q.primeFactorsList.length ≤ 2) ∨ (Nat.Prime (880 - x) ∧ Nat.Prime q) :=
  ⟨57, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
private theorem exists_881 :
    ∃ x : ℕ, 0 < x ∧ x < 881 ∧ let q := 881 ^ 2 + 881 * x + x ^ 2; (881 - x = 1 ∧ q.primeFactorsList.length ≤ 2) ∨ (Nat.Prime (881 - x) ∧ Nat.Prime q) :=
  ⟨42, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
private theorem exists_882 :
    ∃ x : ℕ, 0 < x ∧ x < 882 ∧ let q := 882 ^ 2 + 882 * x + x ^ 2; (882 - x = 1 ∧ q.primeFactorsList.length ≤ 2) ∨ (Nat.Prime (882 - x) ∧ Nat.Prime q) :=
  ⟨25, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
private theorem exists_883 :
    ∃ x : ℕ, 0 < x ∧ x < 883 ∧ let q := 883 ^ 2 + 883 * x + x ^ 2; (883 - x = 1 ∧ q.primeFactorsList.length ≤ 2) ∨ (Nat.Prime (883 - x) ∧ Nat.Prime q) :=
  ⟨26, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
private theorem exists_884 :
    ∃ x : ℕ, 0 < x ∧ x < 884 ∧ let q := 884 ^ 2 + 884 * x + x ^ 2; (884 - x = 1 ∧ q.primeFactorsList.length ≤ 2) ∨ (Nat.Prime (884 - x) ∧ Nat.Prime q) :=
  ⟨3, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
private theorem exists_885 :
    ∃ x : ℕ, 0 < x ∧ x < 885 ∧ let q := 885 ^ 2 + 885 * x + x ^ 2; (885 - x = 1 ∧ q.primeFactorsList.length ≤ 2) ∨ (Nat.Prime (885 - x) ∧ Nat.Prime q) :=
  ⟨8, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
private theorem exists_886 :
    ∃ x : ℕ, 0 < x ∧ x < 886 ∧ let q := 886 ^ 2 + 886 * x + x ^ 2; (886 - x = 1 ∧ q.primeFactorsList.length ≤ 2) ∨ (Nat.Prime (886 - x) ∧ Nat.Prime q) :=
  ⟨89, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
private theorem exists_887 :
    ∃ x : ℕ, 0 < x ∧ x < 887 ∧ let q := 887 ^ 2 + 887 * x + x ^ 2; (887 - x = 1 ∧ q.primeFactorsList.length ≤ 2) ∨ (Nat.Prime (887 - x) ∧ Nat.Prime q) :=
  ⟨4, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
private theorem exists_888 :
    ∃ x : ℕ, 0 < x ∧ x < 888 ∧ let q := 888 ^ 2 + 888 * x + x ^ 2; (888 - x = 1 ∧ q.primeFactorsList.length ≤ 2) ∨ (Nat.Prime (888 - x) ∧ Nat.Prime q) :=
  ⟨119, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
private theorem exists_889 :
    ∃ x : ℕ, 0 < x ∧ x < 889 ∧ let q := 889 ^ 2 + 889 * x + x ^ 2; (889 - x = 1 ∧ q.primeFactorsList.length ≤ 2) ∨ (Nat.Prime (889 - x) ∧ Nat.Prime q) :=
  ⟨8, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
private theorem exists_890 :
    ∃ x : ℕ, 0 < x ∧ x < 890 ∧ let q := 890 ^ 2 + 890 * x + x ^ 2; (890 - x = 1 ∧ q.primeFactorsList.length ≤ 2) ∨ (Nat.Prime (890 - x) ∧ Nat.Prime q) :=
  ⟨3, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
private theorem exists_891 :
    ∃ x : ℕ, 0 < x ∧ x < 891 ∧ let q := 891 ^ 2 + 891 * x + x ^ 2; (891 - x = 1 ∧ q.primeFactorsList.length ≤ 2) ∨ (Nat.Prime (891 - x) ∧ Nat.Prime q) :=
  ⟨68, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
private theorem exists_892 :
    ∃ x : ℕ, 0 < x ∧ x < 892 ∧ let q := 892 ^ 2 + 892 * x + x ^ 2; (892 - x = 1 ∧ q.primeFactorsList.length ≤ 2) ∨ (Nat.Prime (892 - x) ∧ Nat.Prime q) :=
  ⟨15, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
private theorem exists_893 :
    ∃ x : ℕ, 0 < x ∧ x < 893 ∧ let q := 893 ^ 2 + 893 * x + x ^ 2; (893 - x = 1 ∧ q.primeFactorsList.length ≤ 2) ∨ (Nat.Prime (893 - x) ∧ Nat.Prime q) :=
  ⟨12, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
private theorem exists_894 :
    ∃ x : ℕ, 0 < x ∧ x < 894 ∧ let q := 894 ^ 2 + 894 * x + x ^ 2; (894 - x = 1 ∧ q.primeFactorsList.length ≤ 2) ∨ (Nat.Prime (894 - x) ∧ Nat.Prime q) :=
  ⟨35, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
private theorem exists_895 :
    ∃ x : ℕ, 0 < x ∧ x < 895 ∧ let q := 895 ^ 2 + 895 * x + x ^ 2; (895 - x = 1 ∧ q.primeFactorsList.length ≤ 2) ∨ (Nat.Prime (895 - x) ∧ Nat.Prime q) :=
  ⟨74, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
private theorem exists_896 :
    ∃ x : ℕ, 0 < x ∧ x < 896 ∧ let q := 896 ^ 2 + 896 * x + x ^ 2; (896 - x = 1 ∧ q.primeFactorsList.length ≤ 2) ∨ (Nat.Prime (896 - x) ∧ Nat.Prime q) :=
  ⟨9, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
private theorem exists_897 :
    ∃ x : ℕ, 0 < x ∧ x < 897 ∧ let q := 897 ^ 2 + 897 * x + x ^ 2; (897 - x = 1 ∧ q.primeFactorsList.length ≤ 2) ∨ (Nat.Prime (897 - x) ∧ Nat.Prime q) :=
  ⟨20, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
private theorem exists_898 :
    ∃ x : ℕ, 0 < x ∧ x < 898 ∧ let q := 898 ^ 2 + 898 * x + x ^ 2; (898 - x = 1 ∧ q.primeFactorsList.length ≤ 2) ∨ (Nat.Prime (898 - x) ∧ Nat.Prime q) :=
  ⟨41, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
private theorem exists_899 :
    ∃ x : ℕ, 0 < x ∧ x < 899 ∧ let q := 899 ^ 2 + 899 * x + x ^ 2; (899 - x = 1 ∧ q.primeFactorsList.length ≤ 2) ∨ (Nat.Prime (899 - x) ∧ Nat.Prime q) :=
  ⟨46, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
private theorem exists_900 :
    ∃ x : ℕ, 0 < x ∧ x < 900 ∧ let q := 900 ^ 2 + 900 * x + x ^ 2; (900 - x = 1 ∧ q.primeFactorsList.length ≤ 2) ∨ (Nat.Prime (900 - x) ∧ Nat.Prime q) :=
  ⟨13, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
private theorem exists_901 :
    ∃ x : ℕ, 0 < x ∧ x < 901 ∧ let q := 901 ^ 2 + 901 * x + x ^ 2; (901 - x = 1 ∧ q.primeFactorsList.length ≤ 2) ∨ (Nat.Prime (901 - x) ∧ Nat.Prime q) :=
  ⟨78, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
private theorem exists_902 :
    ∃ x : ℕ, 0 < x ∧ x < 902 ∧ let q := 902 ^ 2 + 902 * x + x ^ 2; (902 - x = 1 ∧ q.primeFactorsList.length ≤ 2) ∨ (Nat.Prime (902 - x) ∧ Nat.Prime q) :=
  ⟨21, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
private theorem exists_903 :
    ∃ x : ℕ, 0 < x ∧ x < 903 ∧ let q := 903 ^ 2 + 903 * x + x ^ 2; (903 - x = 1 ∧ q.primeFactorsList.length ≤ 2) ∨ (Nat.Prime (903 - x) ∧ Nat.Prime q) :=
  ⟨22, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
private theorem exists_904 :
    ∃ x : ℕ, 0 < x ∧ x < 904 ∧ let q := 904 ^ 2 + 904 * x + x ^ 2; (904 - x = 1 ∧ q.primeFactorsList.length ≤ 2) ∨ (Nat.Prime (904 - x) ∧ Nat.Prime q) :=
  ⟨27, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
private theorem exists_905 :
    ∃ x : ℕ, 0 < x ∧ x < 905 ∧ let q := 905 ^ 2 + 905 * x + x ^ 2; (905 - x = 1 ∧ q.primeFactorsList.length ≤ 2) ∨ (Nat.Prime (905 - x) ∧ Nat.Prime q) :=
  ⟨66, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
private theorem exists_906 :
    ∃ x : ℕ, 0 < x ∧ x < 906 ∧ let q := 906 ^ 2 + 906 * x + x ^ 2; (906 - x = 1 ∧ q.primeFactorsList.length ≤ 2) ∨ (Nat.Prime (906 - x) ∧ Nat.Prime q) :=
  ⟨23, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩

private theorem block_757_781 (k : ℕ) (hlo : 757 ≤ k) (hhi : k ≤ 781) :
    ∃ x : ℕ, 0 < x ∧ x < k ∧ let q := k ^ 2 + k * x + x ^ 2; (k - x = 1 ∧ q.primeFactorsList.length ≤ 2) ∨ (Nat.Prime (k - x) ∧ Nat.Prime q) := by
  interval_cases k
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
  · exact exists_777
  · exact exists_778
  · exact exists_779
  · exact exists_780
  · exact exists_781
private theorem block_782_806 (k : ℕ) (hlo : 782 ≤ k) (hhi : k ≤ 806) :
    ∃ x : ℕ, 0 < x ∧ x < k ∧ let q := k ^ 2 + k * x + x ^ 2; (k - x = 1 ∧ q.primeFactorsList.length ≤ 2) ∨ (Nat.Prime (k - x) ∧ Nat.Prime q) := by
  interval_cases k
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
  · exact exists_802
  · exact exists_803
  · exact exists_804
  · exact exists_805
  · exact exists_806
private theorem block_807_831 (k : ℕ) (hlo : 807 ≤ k) (hhi : k ≤ 831) :
    ∃ x : ℕ, 0 < x ∧ x < k ∧ let q := k ^ 2 + k * x + x ^ 2; (k - x = 1 ∧ q.primeFactorsList.length ≤ 2) ∨ (Nat.Prime (k - x) ∧ Nat.Prime q) := by
  interval_cases k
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
  · exact exists_827
  · exact exists_828
  · exact exists_829
  · exact exists_830
  · exact exists_831
private theorem block_832_856 (k : ℕ) (hlo : 832 ≤ k) (hhi : k ≤ 856) :
    ∃ x : ℕ, 0 < x ∧ x < k ∧ let q := k ^ 2 + k * x + x ^ 2; (k - x = 1 ∧ q.primeFactorsList.length ≤ 2) ∨ (Nat.Prime (k - x) ∧ Nat.Prime q) := by
  interval_cases k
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
  · exact exists_852
  · exact exists_853
  · exact exists_854
  · exact exists_855
  · exact exists_856
private theorem block_857_881 (k : ℕ) (hlo : 857 ≤ k) (hhi : k ≤ 881) :
    ∃ x : ℕ, 0 < x ∧ x < k ∧ let q := k ^ 2 + k * x + x ^ 2; (k - x = 1 ∧ q.primeFactorsList.length ≤ 2) ∨ (Nat.Prime (k - x) ∧ Nat.Prime q) := by
  interval_cases k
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
  · exact exists_877
  · exact exists_878
  · exact exists_879
  · exact exists_880
  · exact exists_881
private theorem block_882_906 (k : ℕ) (hlo : 882 ≤ k) (hhi : k ≤ 906) :
    ∃ x : ℕ, 0 < x ∧ x < k ∧ let q := k ^ 2 + k * x + x ^ 2; (k - x = 1 ∧ q.primeFactorsList.length ≤ 2) ∨ (Nat.Prime (k - x) ∧ Nat.Prime q) := by
  interval_cases k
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
  · exact exists_902
  · exact exists_903
  · exact exists_904
  · exact exists_905
  · exact exists_906

private theorem of_range (k : ℕ) (hlo : 757 ≤ k) (hN : k ≤ 906) :
    ∃ x : ℕ, 0 < x ∧ x < k ∧ let q := k ^ 2 + k * x + x ^ 2; (k - x = 1 ∧ q.primeFactorsList.length ≤ 2) ∨ (Nat.Prime (k - x) ∧ Nat.Prime q) := by
  rcases Nat.lt_or_ge k 782 with h782 | h782
  · exact block_757_781 k hlo (Nat.lt_succ_iff.mp h782)
  rcases Nat.lt_or_ge k 807 with h807 | h807
  · exact block_782_806 k h782 (Nat.lt_succ_iff.mp h807)
  rcases Nat.lt_or_ge k 832 with h832 | h832
  · exact block_807_831 k h807 (Nat.lt_succ_iff.mp h832)
  rcases Nat.lt_or_ge k 857 with h857 | h857
  · exact block_832_856 k h832 (Nat.lt_succ_iff.mp h857)
  rcases Nat.lt_or_ge k 882 with h882 | h882
  · exact block_857_881 k h857 (Nat.lt_succ_iff.mp h882)
  exact block_882_906 k h882 hN

def H1 : Prop := ∀ k : ℕ, 756 < k → k ≤ 906 → ∃ x : ℕ, 0 < x ∧ x < k ∧ let q := k ^ 2 + k * x + x ^ 2; (k - x = 1 ∧ q.primeFactorsList.length ≤ 2) ∨ (Nat.Prime (k - x) ∧ Nat.Prime q)

def H2 : Prop := ∀ k : ℕ, 906 < k → ∃ x : ℕ, 0 < x ∧ x < k ∧ let q := k ^ 2 + k * x + x ^ 2; (k - x = 1 ∧ q.primeFactorsList.length ≤ 2) ∨ (Nat.Prime (k - x) ∧ Nat.Prime q)

theorem H1_holds : H1 := by
  intro k hlo hhi
  have hl : 757 ≤ k := by omega
  exact of_range k hl hhi

theorem main : H1 → H2 → OMA.R_oeis_a276825_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 k hlo
  by_cases hle : k ≤ 906
  · exact h1 k hlo hle
  · exact h2 k (by omega)

end OMA.R_oeis_a276825_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

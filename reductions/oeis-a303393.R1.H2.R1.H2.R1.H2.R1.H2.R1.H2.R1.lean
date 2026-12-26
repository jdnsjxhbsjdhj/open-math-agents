import OMAReductions.R_oeis_a303393_R1_H2_R1_H2_R1_H2_R1_H2_R1
import Mathlib

/-! Threshold split for H2 of oeis-a303393.R1.H2.R1.H2.R1.H2.R1.H2.R1 at n = 900 (cases in [751, 900]). -/

namespace OMA.R_oeis_a303393_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

open OMA.S_oeis_a303393

private theorem exists_751 (_h5 : ¬ 5 ∣ 4 * 751 + 1) :
    ∃ i j m : ℕ, 751 = 5 ^ i + 5 ^ j + m ∧
    ∀ q ∈ (4 * m + 1).primeFactors, q % 4 = 3 → Even (padicValNat q (4 * m + 1)) :=
  absurd (by decide) _h5
private theorem exists_752 (_h5 : ¬ 5 ∣ 4 * 752 + 1) :
    ∃ i j m : ℕ, 752 = 5 ^ i + 5 ^ j + m ∧
    ∀ q ∈ (4 * m + 1).primeFactors, q % 4 = 3 → Even (padicValNat q (4 * m + 1)) :=
by
  refine ⟨0, 0, 750, by norm_num, ?_⟩
  apply Nat.eq_sq_add_sq_iff.mp
  exact ⟨20, 51, by norm_num⟩
private theorem exists_753 (_h5 : ¬ 5 ∣ 4 * 753 + 1) :
    ∃ i j m : ℕ, 753 = 5 ^ i + 5 ^ j + m ∧
    ∀ q ∈ (4 * m + 1).primeFactors, q % 4 = 3 → Even (padicValNat q (4 * m + 1)) :=
by
  refine ⟨0, 0, 751, by norm_num, ?_⟩
  apply Nat.eq_sq_add_sq_iff.mp
  exact ⟨14, 53, by norm_num⟩
private theorem exists_754 (_h5 : ¬ 5 ∣ 4 * 754 + 1) :
    ∃ i j m : ℕ, 754 = 5 ^ i + 5 ^ j + m ∧
    ∀ q ∈ (4 * m + 1).primeFactors, q % 4 = 3 → Even (padicValNat q (4 * m + 1)) :=
by
  refine ⟨0, 1, 748, by norm_num, ?_⟩
  apply Nat.eq_sq_add_sq_iff.mp
  exact ⟨17, 52, by norm_num⟩
private theorem exists_755 (_h5 : ¬ 5 ∣ 4 * 755 + 1) :
    ∃ i j m : ℕ, 755 = 5 ^ i + 5 ^ j + m ∧
    ∀ q ∈ (4 * m + 1).primeFactors, q % 4 = 3 → Even (padicValNat q (4 * m + 1)) :=
by
  refine ⟨0, 1, 749, by norm_num, ?_⟩
  apply Nat.eq_sq_add_sq_iff.mp
  exact ⟨9, 54, by norm_num⟩
private theorem exists_756 (_h5 : ¬ 5 ∣ 4 * 756 + 1) :
    ∃ i j m : ℕ, 756 = 5 ^ i + 5 ^ j + m ∧
    ∀ q ∈ (4 * m + 1).primeFactors, q % 4 = 3 → Even (padicValNat q (4 * m + 1)) :=
  absurd (by decide) _h5
private theorem exists_757 (_h5 : ¬ 5 ∣ 4 * 757 + 1) :
    ∃ i j m : ℕ, 757 = 5 ^ i + 5 ^ j + m ∧
    ∀ q ∈ (4 * m + 1).primeFactors, q % 4 = 3 → Even (padicValNat q (4 * m + 1)) :=
by
  refine ⟨0, 1, 751, by norm_num, ?_⟩
  apply Nat.eq_sq_add_sq_iff.mp
  exact ⟨14, 53, by norm_num⟩
private theorem exists_758 (_h5 : ¬ 5 ∣ 4 * 758 + 1) :
    ∃ i j m : ℕ, 758 = 5 ^ i + 5 ^ j + m ∧
    ∀ q ∈ (4 * m + 1).primeFactors, q % 4 = 3 → Even (padicValNat q (4 * m + 1)) :=
by
  refine ⟨0, 0, 756, by norm_num, ?_⟩
  apply Nat.eq_sq_add_sq_iff.mp
  exact ⟨0, 55, by norm_num⟩
private theorem exists_759 (_h5 : ¬ 5 ∣ 4 * 759 + 1) :
    ∃ i j m : ℕ, 759 = 5 ^ i + 5 ^ j + m ∧
    ∀ q ∈ (4 * m + 1).primeFactors, q % 4 = 3 → Even (padicValNat q (4 * m + 1)) :=
by
  refine ⟨0, 0, 757, by norm_num, ?_⟩
  apply Nat.eq_sq_add_sq_iff.mp
  exact ⟨2, 55, by norm_num⟩
private theorem exists_760 (_h5 : ¬ 5 ∣ 4 * 760 + 1) :
    ∃ i j m : ℕ, 760 = 5 ^ i + 5 ^ j + m ∧
    ∀ q ∈ (4 * m + 1).primeFactors, q % 4 = 3 → Even (padicValNat q (4 * m + 1)) :=
by
  refine ⟨0, 0, 758, by norm_num, ?_⟩
  apply Nat.eq_sq_add_sq_iff.mp
  exact ⟨27, 48, by norm_num⟩
private theorem exists_761 (_h5 : ¬ 5 ∣ 4 * 761 + 1) :
    ∃ i j m : ℕ, 761 = 5 ^ i + 5 ^ j + m ∧
    ∀ q ∈ (4 * m + 1).primeFactors, q % 4 = 3 → Even (padicValNat q (4 * m + 1)) :=
  absurd (by decide) _h5
private theorem exists_762 (_h5 : ¬ 5 ∣ 4 * 762 + 1) :
    ∃ i j m : ℕ, 762 = 5 ^ i + 5 ^ j + m ∧
    ∀ q ∈ (4 * m + 1).primeFactors, q % 4 = 3 → Even (padicValNat q (4 * m + 1)) :=
by
  refine ⟨0, 0, 760, by norm_num, ?_⟩
  apply Nat.eq_sq_add_sq_iff.mp
  exact ⟨4, 55, by norm_num⟩
private theorem exists_763 (_h5 : ¬ 5 ∣ 4 * 763 + 1) :
    ∃ i j m : ℕ, 763 = 5 ^ i + 5 ^ j + m ∧
    ∀ q ∈ (4 * m + 1).primeFactors, q % 4 = 3 → Even (padicValNat q (4 * m + 1)) :=
by
  refine ⟨0, 1, 757, by norm_num, ?_⟩
  apply Nat.eq_sq_add_sq_iff.mp
  exact ⟨2, 55, by norm_num⟩
private theorem exists_764 (_h5 : ¬ 5 ∣ 4 * 764 + 1) :
    ∃ i j m : ℕ, 764 = 5 ^ i + 5 ^ j + m ∧
    ∀ q ∈ (4 * m + 1).primeFactors, q % 4 = 3 → Even (padicValNat q (4 * m + 1)) :=
by
  refine ⟨0, 0, 762, by norm_num, ?_⟩
  apply Nat.eq_sq_add_sq_iff.mp
  exact ⟨32, 45, by norm_num⟩
private theorem exists_765 (_h5 : ¬ 5 ∣ 4 * 765 + 1) :
    ∃ i j m : ℕ, 765 = 5 ^ i + 5 ^ j + m ∧
    ∀ q ∈ (4 * m + 1).primeFactors, q % 4 = 3 → Even (padicValNat q (4 * m + 1)) :=
by
  refine ⟨0, 1, 759, by norm_num, ?_⟩
  apply Nat.eq_sq_add_sq_iff.mp
  exact ⟨11, 54, by norm_num⟩
private theorem exists_766 (_h5 : ¬ 5 ∣ 4 * 766 + 1) :
    ∃ i j m : ℕ, 766 = 5 ^ i + 5 ^ j + m ∧
    ∀ q ∈ (4 * m + 1).primeFactors, q % 4 = 3 → Even (padicValNat q (4 * m + 1)) :=
  absurd (by decide) _h5
private theorem exists_767 (_h5 : ¬ 5 ∣ 4 * 767 + 1) :
    ∃ i j m : ℕ, 767 = 5 ^ i + 5 ^ j + m ∧
    ∀ q ∈ (4 * m + 1).primeFactors, q % 4 = 3 → Even (padicValNat q (4 * m + 1)) :=
by
  refine ⟨0, 0, 765, by norm_num, ?_⟩
  apply Nat.eq_sq_add_sq_iff.mp
  exact ⟨6, 55, by norm_num⟩
private theorem exists_768 (_h5 : ¬ 5 ∣ 4 * 768 + 1) :
    ∃ i j m : ℕ, 768 = 5 ^ i + 5 ^ j + m ∧
    ∀ q ∈ (4 * m + 1).primeFactors, q % 4 = 3 → Even (padicValNat q (4 * m + 1)) :=
by
  refine ⟨0, 0, 766, by norm_num, ?_⟩
  apply Nat.eq_sq_add_sq_iff.mp
  exact ⟨16, 53, by norm_num⟩
private theorem exists_769 (_h5 : ¬ 5 ∣ 4 * 769 + 1) :
    ∃ i j m : ℕ, 769 = 5 ^ i + 5 ^ j + m ∧
    ∀ q ∈ (4 * m + 1).primeFactors, q % 4 = 3 → Even (padicValNat q (4 * m + 1)) :=
by
  refine ⟨1, 1, 759, by norm_num, ?_⟩
  apply Nat.eq_sq_add_sq_iff.mp
  exact ⟨11, 54, by norm_num⟩
private theorem exists_770 (_h5 : ¬ 5 ∣ 4 * 770 + 1) :
    ∃ i j m : ℕ, 770 = 5 ^ i + 5 ^ j + m ∧
    ∀ q ∈ (4 * m + 1).primeFactors, q % 4 = 3 → Even (padicValNat q (4 * m + 1)) :=
by
  refine ⟨0, 2, 744, by norm_num, ?_⟩
  apply Nat.eq_sq_add_sq_iff.mp
  exact ⟨24, 49, by norm_num⟩
private theorem exists_771 (_h5 : ¬ 5 ∣ 4 * 771 + 1) :
    ∃ i j m : ℕ, 771 = 5 ^ i + 5 ^ j + m ∧
    ∀ q ∈ (4 * m + 1).primeFactors, q % 4 = 3 → Even (padicValNat q (4 * m + 1)) :=
  absurd (by decide) _h5
private theorem exists_772 (_h5 : ¬ 5 ∣ 4 * 772 + 1) :
    ∃ i j m : ℕ, 772 = 5 ^ i + 5 ^ j + m ∧
    ∀ q ∈ (4 * m + 1).primeFactors, q % 4 = 3 → Even (padicValNat q (4 * m + 1)) :=
by
  refine ⟨0, 1, 766, by norm_num, ?_⟩
  apply Nat.eq_sq_add_sq_iff.mp
  exact ⟨16, 53, by norm_num⟩
private theorem exists_773 (_h5 : ¬ 5 ∣ 4 * 773 + 1) :
    ∃ i j m : ℕ, 773 = 5 ^ i + 5 ^ j + m ∧
    ∀ q ∈ (4 * m + 1).primeFactors, q % 4 = 3 → Even (padicValNat q (4 * m + 1)) :=
by
  refine ⟨0, 0, 771, by norm_num, ?_⟩
  apply Nat.eq_sq_add_sq_iff.mp
  exact ⟨13, 54, by norm_num⟩
private theorem exists_774 (_h5 : ¬ 5 ∣ 4 * 774 + 1) :
    ∃ i j m : ℕ, 774 = 5 ^ i + 5 ^ j + m ∧
    ∀ q ∈ (4 * m + 1).primeFactors, q % 4 = 3 → Even (padicValNat q (4 * m + 1)) :=
by
  refine ⟨0, 0, 772, by norm_num, ?_⟩
  apply Nat.eq_sq_add_sq_iff.mp
  exact ⟨8, 55, by norm_num⟩
private theorem exists_775 (_h5 : ¬ 5 ∣ 4 * 775 + 1) :
    ∃ i j m : ℕ, 775 = 5 ^ i + 5 ^ j + m ∧
    ∀ q ∈ (4 * m + 1).primeFactors, q % 4 = 3 → Even (padicValNat q (4 * m + 1)) :=
by
  refine ⟨0, 1, 769, by norm_num, ?_⟩
  apply Nat.eq_sq_add_sq_iff.mp
  exact ⟨26, 49, by norm_num⟩
private theorem exists_776 (_h5 : ¬ 5 ∣ 4 * 776 + 1) :
    ∃ i j m : ℕ, 776 = 5 ^ i + 5 ^ j + m ∧
    ∀ q ∈ (4 * m + 1).primeFactors, q % 4 = 3 → Even (padicValNat q (4 * m + 1)) :=
  absurd (by decide) _h5
private theorem exists_777 (_h5 : ¬ 5 ∣ 4 * 777 + 1) :
    ∃ i j m : ℕ, 777 = 5 ^ i + 5 ^ j + m ∧
    ∀ q ∈ (4 * m + 1).primeFactors, q % 4 = 3 → Even (padicValNat q (4 * m + 1)) :=
by
  refine ⟨0, 1, 771, by norm_num, ?_⟩
  apply Nat.eq_sq_add_sq_iff.mp
  exact ⟨13, 54, by norm_num⟩
private theorem exists_778 (_h5 : ¬ 5 ∣ 4 * 778 + 1) :
    ∃ i j m : ℕ, 778 = 5 ^ i + 5 ^ j + m ∧
    ∀ q ∈ (4 * m + 1).primeFactors, q % 4 = 3 → Even (padicValNat q (4 * m + 1)) :=
by
  refine ⟨0, 1, 772, by norm_num, ?_⟩
  apply Nat.eq_sq_add_sq_iff.mp
  exact ⟨8, 55, by norm_num⟩
private theorem exists_779 (_h5 : ¬ 5 ∣ 4 * 779 + 1) :
    ∃ i j m : ℕ, 779 = 5 ^ i + 5 ^ j + m ∧
    ∀ q ∈ (4 * m + 1).primeFactors, q % 4 = 3 → Even (padicValNat q (4 * m + 1)) :=
by
  refine ⟨0, 0, 777, by norm_num, ?_⟩
  apply Nat.eq_sq_add_sq_iff.mp
  exact ⟨30, 47, by norm_num⟩
private theorem exists_780 (_h5 : ¬ 5 ∣ 4 * 780 + 1) :
    ∃ i j m : ℕ, 780 = 5 ^ i + 5 ^ j + m ∧
    ∀ q ∈ (4 * m + 1).primeFactors, q % 4 = 3 → Even (padicValNat q (4 * m + 1)) :=
by
  refine ⟨0, 3, 654, by norm_num, ?_⟩
  apply Nat.eq_sq_add_sq_iff.mp
  exact ⟨4, 51, by norm_num⟩
private theorem exists_781 (_h5 : ¬ 5 ∣ 4 * 781 + 1) :
    ∃ i j m : ℕ, 781 = 5 ^ i + 5 ^ j + m ∧
    ∀ q ∈ (4 * m + 1).primeFactors, q % 4 = 3 → Even (padicValNat q (4 * m + 1)) :=
  absurd (by decide) _h5
private theorem exists_782 (_h5 : ¬ 5 ∣ 4 * 782 + 1) :
    ∃ i j m : ℕ, 782 = 5 ^ i + 5 ^ j + m ∧
    ∀ q ∈ (4 * m + 1).primeFactors, q % 4 = 3 → Even (padicValNat q (4 * m + 1)) :=
by
  refine ⟨0, 0, 780, by norm_num, ?_⟩
  apply Nat.eq_sq_add_sq_iff.mp
  exact ⟨39, 40, by norm_num⟩
private theorem exists_783 (_h5 : ¬ 5 ∣ 4 * 783 + 1) :
    ∃ i j m : ℕ, 783 = 5 ^ i + 5 ^ j + m ∧
    ∀ q ∈ (4 * m + 1).primeFactors, q % 4 = 3 → Even (padicValNat q (4 * m + 1)) :=
by
  refine ⟨0, 0, 781, by norm_num, ?_⟩
  apply Nat.eq_sq_add_sq_iff.mp
  exact ⟨10, 55, by norm_num⟩
private theorem exists_784 (_h5 : ¬ 5 ∣ 4 * 784 + 1) :
    ∃ i j m : ℕ, 784 = 5 ^ i + 5 ^ j + m ∧
    ∀ q ∈ (4 * m + 1).primeFactors, q % 4 = 3 → Even (padicValNat q (4 * m + 1)) :=
by
  refine ⟨0, 2, 758, by norm_num, ?_⟩
  apply Nat.eq_sq_add_sq_iff.mp
  exact ⟨27, 48, by norm_num⟩
private theorem exists_785 (_h5 : ¬ 5 ∣ 4 * 785 + 1) :
    ∃ i j m : ℕ, 785 = 5 ^ i + 5 ^ j + m ∧
    ∀ q ∈ (4 * m + 1).primeFactors, q % 4 = 3 → Even (padicValNat q (4 * m + 1)) :=
by
  refine ⟨0, 0, 783, by norm_num, ?_⟩
  apply Nat.eq_sq_add_sq_iff.mp
  exact ⟨18, 53, by norm_num⟩
private theorem exists_786 (_h5 : ¬ 5 ∣ 4 * 786 + 1) :
    ∃ i j m : ℕ, 786 = 5 ^ i + 5 ^ j + m ∧
    ∀ q ∈ (4 * m + 1).primeFactors, q % 4 = 3 → Even (padicValNat q (4 * m + 1)) :=
  absurd (by decide) _h5
private theorem exists_787 (_h5 : ¬ 5 ∣ 4 * 787 + 1) :
    ∃ i j m : ℕ, 787 = 5 ^ i + 5 ^ j + m ∧
    ∀ q ∈ (4 * m + 1).primeFactors, q % 4 = 3 → Even (padicValNat q (4 * m + 1)) :=
by
  refine ⟨0, 0, 785, by norm_num, ?_⟩
  apply Nat.eq_sq_add_sq_iff.mp
  exact ⟨15, 54, by norm_num⟩
private theorem exists_788 (_h5 : ¬ 5 ∣ 4 * 788 + 1) :
    ∃ i j m : ℕ, 788 = 5 ^ i + 5 ^ j + m ∧
    ∀ q ∈ (4 * m + 1).primeFactors, q % 4 = 3 → Even (padicValNat q (4 * m + 1)) :=
by
  refine ⟨0, 0, 786, by norm_num, ?_⟩
  apply Nat.eq_sq_add_sq_iff.mp
  exact ⟨3, 56, by norm_num⟩
private theorem exists_789 (_h5 : ¬ 5 ∣ 4 * 789 + 1) :
    ∃ i j m : ℕ, 789 = 5 ^ i + 5 ^ j + m ∧
    ∀ q ∈ (4 * m + 1).primeFactors, q % 4 = 3 → Even (padicValNat q (4 * m + 1)) :=
by
  refine ⟨0, 1, 783, by norm_num, ?_⟩
  apply Nat.eq_sq_add_sq_iff.mp
  exact ⟨18, 53, by norm_num⟩
private theorem exists_790 (_h5 : ¬ 5 ∣ 4 * 790 + 1) :
    ∃ i j m : ℕ, 790 = 5 ^ i + 5 ^ j + m ∧
    ∀ q ∈ (4 * m + 1).primeFactors, q % 4 = 3 → Even (padicValNat q (4 * m + 1)) :=
by
  refine ⟨0, 1, 784, by norm_num, ?_⟩
  apply Nat.eq_sq_add_sq_iff.mp
  exact ⟨1, 56, by norm_num⟩
private theorem exists_791 (_h5 : ¬ 5 ∣ 4 * 791 + 1) :
    ∃ i j m : ℕ, 791 = 5 ^ i + 5 ^ j + m ∧
    ∀ q ∈ (4 * m + 1).primeFactors, q % 4 = 3 → Even (padicValNat q (4 * m + 1)) :=
  absurd (by decide) _h5
private theorem exists_792 (_h5 : ¬ 5 ∣ 4 * 792 + 1) :
    ∃ i j m : ℕ, 792 = 5 ^ i + 5 ^ j + m ∧
    ∀ q ∈ (4 * m + 1).primeFactors, q % 4 = 3 → Even (padicValNat q (4 * m + 1)) :=
by
  refine ⟨0, 0, 790, by norm_num, ?_⟩
  apply Nat.eq_sq_add_sq_iff.mp
  exact ⟨5, 56, by norm_num⟩
private theorem exists_793 (_h5 : ¬ 5 ∣ 4 * 793 + 1) :
    ∃ i j m : ℕ, 793 = 5 ^ i + 5 ^ j + m ∧
    ∀ q ∈ (4 * m + 1).primeFactors, q % 4 = 3 → Even (padicValNat q (4 * m + 1)) :=
by
  refine ⟨0, 3, 667, by norm_num, ?_⟩
  apply Nat.eq_sq_add_sq_iff.mp
  exact ⟨13, 50, by norm_num⟩
private theorem exists_794 (_h5 : ¬ 5 ∣ 4 * 794 + 1) :
    ∃ i j m : ℕ, 794 = 5 ^ i + 5 ^ j + m ∧
    ∀ q ∈ (4 * m + 1).primeFactors, q % 4 = 3 → Even (padicValNat q (4 * m + 1)) :=
by
  refine ⟨0, 0, 792, by norm_num, ?_⟩
  apply Nat.eq_sq_add_sq_iff.mp
  exact ⟨12, 55, by norm_num⟩
private theorem exists_795 (_h5 : ¬ 5 ∣ 4 * 795 + 1) :
    ∃ i j m : ℕ, 795 = 5 ^ i + 5 ^ j + m ∧
    ∀ q ∈ (4 * m + 1).primeFactors, q % 4 = 3 → Even (padicValNat q (4 * m + 1)) :=
by
  refine ⟨0, 2, 769, by norm_num, ?_⟩
  apply Nat.eq_sq_add_sq_iff.mp
  exact ⟨26, 49, by norm_num⟩
private theorem exists_796 (_h5 : ¬ 5 ∣ 4 * 796 + 1) :
    ∃ i j m : ℕ, 796 = 5 ^ i + 5 ^ j + m ∧
    ∀ q ∈ (4 * m + 1).primeFactors, q % 4 = 3 → Even (padicValNat q (4 * m + 1)) :=
  absurd (by decide) _h5
private theorem exists_797 (_h5 : ¬ 5 ∣ 4 * 797 + 1) :
    ∃ i j m : ℕ, 797 = 5 ^ i + 5 ^ j + m ∧
    ∀ q ∈ (4 * m + 1).primeFactors, q % 4 = 3 → Even (padicValNat q (4 * m + 1)) :=
by
  refine ⟨0, 0, 795, by norm_num, ?_⟩
  apply Nat.eq_sq_add_sq_iff.mp
  exact ⟨34, 45, by norm_num⟩
private theorem exists_798 (_h5 : ¬ 5 ∣ 4 * 798 + 1) :
    ∃ i j m : ℕ, 798 = 5 ^ i + 5 ^ j + m ∧
    ∀ q ∈ (4 * m + 1).primeFactors, q % 4 = 3 → Even (padicValNat q (4 * m + 1)) :=
by
  refine ⟨0, 0, 796, by norm_num, ?_⟩
  apply Nat.eq_sq_add_sq_iff.mp
  exact ⟨7, 56, by norm_num⟩
private theorem exists_799 (_h5 : ¬ 5 ∣ 4 * 799 + 1) :
    ∃ i j m : ℕ, 799 = 5 ^ i + 5 ^ j + m ∧
    ∀ q ∈ (4 * m + 1).primeFactors, q % 4 = 3 → Even (padicValNat q (4 * m + 1)) :=
by
  refine ⟨0, 3, 673, by norm_num, ?_⟩
  apply Nat.eq_sq_add_sq_iff.mp
  exact ⟨22, 47, by norm_num⟩
private theorem exists_800 (_h5 : ¬ 5 ∣ 4 * 800 + 1) :
    ∃ i j m : ℕ, 800 = 5 ^ i + 5 ^ j + m ∧
    ∀ q ∈ (4 * m + 1).primeFactors, q % 4 = 3 → Even (padicValNat q (4 * m + 1)) :=
by
  refine ⟨0, 1, 794, by norm_num, ?_⟩
  apply Nat.eq_sq_add_sq_iff.mp
  exact ⟨24, 51, by norm_num⟩
private theorem exists_801 (_h5 : ¬ 5 ∣ 4 * 801 + 1) :
    ∃ i j m : ℕ, 801 = 5 ^ i + 5 ^ j + m ∧
    ∀ q ∈ (4 * m + 1).primeFactors, q % 4 = 3 → Even (padicValNat q (4 * m + 1)) :=
  absurd (by decide) _h5
private theorem exists_802 (_h5 : ¬ 5 ∣ 4 * 802 + 1) :
    ∃ i j m : ℕ, 802 = 5 ^ i + 5 ^ j + m ∧
    ∀ q ∈ (4 * m + 1).primeFactors, q % 4 = 3 → Even (padicValNat q (4 * m + 1)) :=
by
  refine ⟨0, 1, 796, by norm_num, ?_⟩
  apply Nat.eq_sq_add_sq_iff.mp
  exact ⟨7, 56, by norm_num⟩
private theorem exists_803 (_h5 : ¬ 5 ∣ 4 * 803 + 1) :
    ∃ i j m : ℕ, 803 = 5 ^ i + 5 ^ j + m ∧
    ∀ q ∈ (4 * m + 1).primeFactors, q % 4 = 3 → Even (padicValNat q (4 * m + 1)) :=
by
  refine ⟨0, 0, 801, by norm_num, ?_⟩
  apply Nat.eq_sq_add_sq_iff.mp
  exact ⟨17, 54, by norm_num⟩
private theorem exists_804 (_h5 : ¬ 5 ∣ 4 * 804 + 1) :
    ∃ i j m : ℕ, 804 = 5 ^ i + 5 ^ j + m ∧
    ∀ q ∈ (4 * m + 1).primeFactors, q % 4 = 3 → Even (padicValNat q (4 * m + 1)) :=
by
  refine ⟨0, 0, 802, by norm_num, ?_⟩
  apply Nat.eq_sq_add_sq_iff.mp
  exact ⟨20, 53, by norm_num⟩
private theorem exists_805 (_h5 : ¬ 5 ∣ 4 * 805 + 1) :
    ∃ i j m : ℕ, 805 = 5 ^ i + 5 ^ j + m ∧
    ∀ q ∈ (4 * m + 1).primeFactors, q % 4 = 3 → Even (padicValNat q (4 * m + 1)) :=
by
  refine ⟨1, 1, 795, by norm_num, ?_⟩
  apply Nat.eq_sq_add_sq_iff.mp
  exact ⟨34, 45, by norm_num⟩
private theorem exists_806 (_h5 : ¬ 5 ∣ 4 * 806 + 1) :
    ∃ i j m : ℕ, 806 = 5 ^ i + 5 ^ j + m ∧
    ∀ q ∈ (4 * m + 1).primeFactors, q % 4 = 3 → Even (padicValNat q (4 * m + 1)) :=
  absurd (by decide) _h5
private theorem exists_807 (_h5 : ¬ 5 ∣ 4 * 807 + 1) :
    ∃ i j m : ℕ, 807 = 5 ^ i + 5 ^ j + m ∧
    ∀ q ∈ (4 * m + 1).primeFactors, q % 4 = 3 → Even (padicValNat q (4 * m + 1)) :=
by
  refine ⟨0, 0, 805, by norm_num, ?_⟩
  apply Nat.eq_sq_add_sq_iff.mp
  exact ⟨14, 55, by norm_num⟩
private theorem exists_808 (_h5 : ¬ 5 ∣ 4 * 808 + 1) :
    ∃ i j m : ℕ, 808 = 5 ^ i + 5 ^ j + m ∧
    ∀ q ∈ (4 * m + 1).primeFactors, q % 4 = 3 → Even (padicValNat q (4 * m + 1)) :=
by
  refine ⟨0, 1, 802, by norm_num, ?_⟩
  apply Nat.eq_sq_add_sq_iff.mp
  exact ⟨20, 53, by norm_num⟩
private theorem exists_809 (_h5 : ¬ 5 ∣ 4 * 809 + 1) :
    ∃ i j m : ℕ, 809 = 5 ^ i + 5 ^ j + m ∧
    ∀ q ∈ (4 * m + 1).primeFactors, q % 4 = 3 → Even (padicValNat q (4 * m + 1)) :=
by
  refine ⟨0, 0, 807, by norm_num, ?_⟩
  apply Nat.eq_sq_add_sq_iff.mp
  exact ⟨27, 50, by norm_num⟩
private theorem exists_810 (_h5 : ¬ 5 ∣ 4 * 810 + 1) :
    ∃ i j m : ℕ, 810 = 5 ^ i + 5 ^ j + m ∧
    ∀ q ∈ (4 * m + 1).primeFactors, q % 4 = 3 → Even (padicValNat q (4 * m + 1)) :=
by
  refine ⟨0, 0, 808, by norm_num, ?_⟩
  apply Nat.eq_sq_add_sq_iff.mp
  exact ⟨23, 52, by norm_num⟩
private theorem exists_811 (_h5 : ¬ 5 ∣ 4 * 811 + 1) :
    ∃ i j m : ℕ, 811 = 5 ^ i + 5 ^ j + m ∧
    ∀ q ∈ (4 * m + 1).primeFactors, q % 4 = 3 → Even (padicValNat q (4 * m + 1)) :=
  absurd (by decide) _h5
private theorem exists_812 (_h5 : ¬ 5 ∣ 4 * 812 + 1) :
    ∃ i j m : ℕ, 812 = 5 ^ i + 5 ^ j + m ∧
    ∀ q ∈ (4 * m + 1).primeFactors, q % 4 = 3 → Even (padicValNat q (4 * m + 1)) :=
by
  refine ⟨0, 2, 786, by norm_num, ?_⟩
  apply Nat.eq_sq_add_sq_iff.mp
  exact ⟨3, 56, by norm_num⟩
private theorem exists_813 (_h5 : ¬ 5 ∣ 4 * 813 + 1) :
    ∃ i j m : ℕ, 813 = 5 ^ i + 5 ^ j + m ∧
    ∀ q ∈ (4 * m + 1).primeFactors, q % 4 = 3 → Even (padicValNat q (4 * m + 1)) :=
by
  refine ⟨0, 1, 807, by norm_num, ?_⟩
  apply Nat.eq_sq_add_sq_iff.mp
  exact ⟨27, 50, by norm_num⟩
private theorem exists_814 (_h5 : ¬ 5 ∣ 4 * 814 + 1) :
    ∃ i j m : ℕ, 814 = 5 ^ i + 5 ^ j + m ∧
    ∀ q ∈ (4 * m + 1).primeFactors, q % 4 = 3 → Even (padicValNat q (4 * m + 1)) :=
by
  refine ⟨0, 0, 812, by norm_num, ?_⟩
  apply Nat.eq_sq_add_sq_iff.mp
  exact ⟨0, 57, by norm_num⟩
private theorem exists_815 (_h5 : ¬ 5 ∣ 4 * 815 + 1) :
    ∃ i j m : ℕ, 815 = 5 ^ i + 5 ^ j + m ∧
    ∀ q ∈ (4 * m + 1).primeFactors, q % 4 = 3 → Even (padicValNat q (4 * m + 1)) :=
by
  refine ⟨0, 0, 813, by norm_num, ?_⟩
  apply Nat.eq_sq_add_sq_iff.mp
  exact ⟨2, 57, by norm_num⟩
private theorem exists_816 (_h5 : ¬ 5 ∣ 4 * 816 + 1) :
    ∃ i j m : ℕ, 816 = 5 ^ i + 5 ^ j + m ∧
    ∀ q ∈ (4 * m + 1).primeFactors, q % 4 = 3 → Even (padicValNat q (4 * m + 1)) :=
  absurd (by decide) _h5
private theorem exists_817 (_h5 : ¬ 5 ∣ 4 * 817 + 1) :
    ∃ i j m : ℕ, 817 = 5 ^ i + 5 ^ j + m ∧
    ∀ q ∈ (4 * m + 1).primeFactors, q % 4 = 3 → Even (padicValNat q (4 * m + 1)) :=
by
  refine ⟨0, 4, 191, by norm_num, ?_⟩
  apply Nat.eq_sq_add_sq_iff.mp
  exact ⟨6, 27, by norm_num⟩
private theorem exists_818 (_h5 : ¬ 5 ∣ 4 * 818 + 1) :
    ∃ i j m : ℕ, 818 = 5 ^ i + 5 ^ j + m ∧
    ∀ q ∈ (4 * m + 1).primeFactors, q % 4 = 3 → Even (padicValNat q (4 * m + 1)) :=
by
  refine ⟨0, 0, 816, by norm_num, ?_⟩
  apply Nat.eq_sq_add_sq_iff.mp
  exact ⟨4, 57, by norm_num⟩
private theorem exists_819 (_h5 : ¬ 5 ∣ 4 * 819 + 1) :
    ∃ i j m : ℕ, 819 = 5 ^ i + 5 ^ j + m ∧
    ∀ q ∈ (4 * m + 1).primeFactors, q % 4 = 3 → Even (padicValNat q (4 * m + 1)) :=
by
  refine ⟨0, 1, 813, by norm_num, ?_⟩
  apply Nat.eq_sq_add_sq_iff.mp
  exact ⟨2, 57, by norm_num⟩
private theorem exists_820 (_h5 : ¬ 5 ∣ 4 * 820 + 1) :
    ∃ i j m : ℕ, 820 = 5 ^ i + 5 ^ j + m ∧
    ∀ q ∈ (4 * m + 1).primeFactors, q % 4 = 3 → Even (padicValNat q (4 * m + 1)) :=
by
  refine ⟨0, 1, 814, by norm_num, ?_⟩
  apply Nat.eq_sq_add_sq_iff.mp
  exact ⟨11, 56, by norm_num⟩
private theorem exists_821 (_h5 : ¬ 5 ∣ 4 * 821 + 1) :
    ∃ i j m : ℕ, 821 = 5 ^ i + 5 ^ j + m ∧
    ∀ q ∈ (4 * m + 1).primeFactors, q % 4 = 3 → Even (padicValNat q (4 * m + 1)) :=
  absurd (by decide) _h5
private theorem exists_822 (_h5 : ¬ 5 ∣ 4 * 822 + 1) :
    ∃ i j m : ℕ, 822 = 5 ^ i + 5 ^ j + m ∧
    ∀ q ∈ (4 * m + 1).primeFactors, q % 4 = 3 → Even (padicValNat q (4 * m + 1)) :=
by
  refine ⟨0, 0, 820, by norm_num, ?_⟩
  apply Nat.eq_sq_add_sq_iff.mp
  exact ⟨16, 55, by norm_num⟩
private theorem exists_823 (_h5 : ¬ 5 ∣ 4 * 823 + 1) :
    ∃ i j m : ℕ, 823 = 5 ^ i + 5 ^ j + m ∧
    ∀ q ∈ (4 * m + 1).primeFactors, q % 4 = 3 → Even (padicValNat q (4 * m + 1)) :=
by
  refine ⟨0, 0, 821, by norm_num, ?_⟩
  apply Nat.eq_sq_add_sq_iff.mp
  exact ⟨6, 57, by norm_num⟩
private theorem exists_824 (_h5 : ¬ 5 ∣ 4 * 824 + 1) :
    ∃ i j m : ℕ, 824 = 5 ^ i + 5 ^ j + m ∧
    ∀ q ∈ (4 * m + 1).primeFactors, q % 4 = 3 → Even (padicValNat q (4 * m + 1)) :=
by
  refine ⟨0, 4, 198, by norm_num, ?_⟩
  apply Nat.eq_sq_add_sq_iff.mp
  exact ⟨3, 28, by norm_num⟩
private theorem exists_825 (_h5 : ¬ 5 ∣ 4 * 825 + 1) :
    ∃ i j m : ℕ, 825 = 5 ^ i + 5 ^ j + m ∧
    ∀ q ∈ (4 * m + 1).primeFactors, q % 4 = 3 → Even (padicValNat q (4 * m + 1)) :=
by
  refine ⟨0, 0, 823, by norm_num, ?_⟩
  apply Nat.eq_sq_add_sq_iff.mp
  exact ⟨22, 53, by norm_num⟩
private theorem exists_826 (_h5 : ¬ 5 ∣ 4 * 826 + 1) :
    ∃ i j m : ℕ, 826 = 5 ^ i + 5 ^ j + m ∧
    ∀ q ∈ (4 * m + 1).primeFactors, q % 4 = 3 → Even (padicValNat q (4 * m + 1)) :=
  absurd (by decide) _h5
private theorem exists_827 (_h5 : ¬ 5 ∣ 4 * 827 + 1) :
    ∃ i j m : ℕ, 827 = 5 ^ i + 5 ^ j + m ∧
    ∀ q ∈ (4 * m + 1).primeFactors, q % 4 = 3 → Even (padicValNat q (4 * m + 1)) :=
by
  refine ⟨0, 0, 825, by norm_num, ?_⟩
  apply Nat.eq_sq_add_sq_iff.mp
  exact ⟨30, 49, by norm_num⟩
private theorem exists_828 (_h5 : ¬ 5 ∣ 4 * 828 + 1) :
    ∃ i j m : ℕ, 828 = 5 ^ i + 5 ^ j + m ∧
    ∀ q ∈ (4 * m + 1).primeFactors, q % 4 = 3 → Even (padicValNat q (4 * m + 1)) :=
by
  refine ⟨0, 0, 826, by norm_num, ?_⟩
  apply Nat.eq_sq_add_sq_iff.mp
  exact ⟨13, 56, by norm_num⟩
private theorem exists_829 (_h5 : ¬ 5 ∣ 4 * 829 + 1) :
    ∃ i j m : ℕ, 829 = 5 ^ i + 5 ^ j + m ∧
    ∀ q ∈ (4 * m + 1).primeFactors, q % 4 = 3 → Even (padicValNat q (4 * m + 1)) :=
by
  refine ⟨0, 1, 823, by norm_num, ?_⟩
  apply Nat.eq_sq_add_sq_iff.mp
  exact ⟨22, 53, by norm_num⟩
private theorem exists_830 (_h5 : ¬ 5 ∣ 4 * 830 + 1) :
    ∃ i j m : ℕ, 830 = 5 ^ i + 5 ^ j + m ∧
    ∀ q ∈ (4 * m + 1).primeFactors, q % 4 = 3 → Even (padicValNat q (4 * m + 1)) :=
by
  refine ⟨0, 0, 828, by norm_num, ?_⟩
  apply Nat.eq_sq_add_sq_iff.mp
  exact ⟨8, 57, by norm_num⟩
private theorem exists_831 (_h5 : ¬ 5 ∣ 4 * 831 + 1) :
    ∃ i j m : ℕ, 831 = 5 ^ i + 5 ^ j + m ∧
    ∀ q ∈ (4 * m + 1).primeFactors, q % 4 = 3 → Even (padicValNat q (4 * m + 1)) :=
  absurd (by decide) _h5
private theorem exists_832 (_h5 : ¬ 5 ∣ 4 * 832 + 1) :
    ∃ i j m : ℕ, 832 = 5 ^ i + 5 ^ j + m ∧
    ∀ q ∈ (4 * m + 1).primeFactors, q % 4 = 3 → Even (padicValNat q (4 * m + 1)) :=
by
  refine ⟨0, 0, 830, by norm_num, ?_⟩
  apply Nat.eq_sq_add_sq_iff.mp
  exact ⟨36, 45, by norm_num⟩
private theorem exists_833 (_h5 : ¬ 5 ∣ 4 * 833 + 1) :
    ∃ i j m : ℕ, 833 = 5 ^ i + 5 ^ j + m ∧
    ∀ q ∈ (4 * m + 1).primeFactors, q % 4 = 3 → Even (padicValNat q (4 * m + 1)) :=
by
  refine ⟨0, 2, 807, by norm_num, ?_⟩
  apply Nat.eq_sq_add_sq_iff.mp
  exact ⟨27, 50, by norm_num⟩
private theorem exists_834 (_h5 : ¬ 5 ∣ 4 * 834 + 1) :
    ∃ i j m : ℕ, 834 = 5 ^ i + 5 ^ j + m ∧
    ∀ q ∈ (4 * m + 1).primeFactors, q % 4 = 3 → Even (padicValNat q (4 * m + 1)) :=
by
  refine ⟨0, 0, 832, by norm_num, ?_⟩
  apply Nat.eq_sq_add_sq_iff.mp
  exact ⟨25, 52, by norm_num⟩
private theorem exists_835 (_h5 : ¬ 5 ∣ 4 * 835 + 1) :
    ∃ i j m : ℕ, 835 = 5 ^ i + 5 ^ j + m ∧
    ∀ q ∈ (4 * m + 1).primeFactors, q % 4 = 3 → Even (padicValNat q (4 * m + 1)) :=
by
  refine ⟨0, 3, 709, by norm_num, ?_⟩
  apply Nat.eq_sq_add_sq_iff.mp
  exact ⟨34, 41, by norm_num⟩
private theorem exists_836 (_h5 : ¬ 5 ∣ 4 * 836 + 1) :
    ∃ i j m : ℕ, 836 = 5 ^ i + 5 ^ j + m ∧
    ∀ q ∈ (4 * m + 1).primeFactors, q % 4 = 3 → Even (padicValNat q (4 * m + 1)) :=
  absurd (by decide) _h5
private theorem exists_837 (_h5 : ¬ 5 ∣ 4 * 837 + 1) :
    ∃ i j m : ℕ, 837 = 5 ^ i + 5 ^ j + m ∧
    ∀ q ∈ (4 * m + 1).primeFactors, q % 4 = 3 → Even (padicValNat q (4 * m + 1)) :=
by
  refine ⟨0, 0, 835, by norm_num, ?_⟩
  apply Nat.eq_sq_add_sq_iff.mp
  exact ⟨29, 50, by norm_num⟩
private theorem exists_838 (_h5 : ¬ 5 ∣ 4 * 838 + 1) :
    ∃ i j m : ℕ, 838 = 5 ^ i + 5 ^ j + m ∧
    ∀ q ∈ (4 * m + 1).primeFactors, q % 4 = 3 → Even (padicValNat q (4 * m + 1)) :=
by
  refine ⟨0, 1, 832, by norm_num, ?_⟩
  apply Nat.eq_sq_add_sq_iff.mp
  exact ⟨25, 52, by norm_num⟩
private theorem exists_839 (_h5 : ¬ 5 ∣ 4 * 839 + 1) :
    ∃ i j m : ℕ, 839 = 5 ^ i + 5 ^ j + m ∧
    ∀ q ∈ (4 * m + 1).primeFactors, q % 4 = 3 → Even (padicValNat q (4 * m + 1)) :=
by
  refine ⟨0, 0, 837, by norm_num, ?_⟩
  apply Nat.eq_sq_add_sq_iff.mp
  exact ⟨10, 57, by norm_num⟩
private theorem exists_840 (_h5 : ¬ 5 ∣ 4 * 840 + 1) :
    ∃ i j m : ℕ, 840 = 5 ^ i + 5 ^ j + m ∧
    ∀ q ∈ (4 * m + 1).primeFactors, q % 4 = 3 → Even (padicValNat q (4 * m + 1)) :=
by
  refine ⟨0, 2, 814, by norm_num, ?_⟩
  apply Nat.eq_sq_add_sq_iff.mp
  exact ⟨11, 56, by norm_num⟩
private theorem exists_841 (_h5 : ¬ 5 ∣ 4 * 841 + 1) :
    ∃ i j m : ℕ, 841 = 5 ^ i + 5 ^ j + m ∧
    ∀ q ∈ (4 * m + 1).primeFactors, q % 4 = 3 → Even (padicValNat q (4 * m + 1)) :=
  absurd (by decide) _h5
private theorem exists_842 (_h5 : ¬ 5 ∣ 4 * 842 + 1) :
    ∃ i j m : ℕ, 842 = 5 ^ i + 5 ^ j + m ∧
    ∀ q ∈ (4 * m + 1).primeFactors, q % 4 = 3 → Even (padicValNat q (4 * m + 1)) :=
by
  refine ⟨0, 0, 840, by norm_num, ?_⟩
  apply Nat.eq_sq_add_sq_iff.mp
  exact ⟨15, 56, by norm_num⟩
private theorem exists_843 (_h5 : ¬ 5 ∣ 4 * 843 + 1) :
    ∃ i j m : ℕ, 843 = 5 ^ i + 5 ^ j + m ∧
    ∀ q ∈ (4 * m + 1).primeFactors, q % 4 = 3 → Even (padicValNat q (4 * m + 1)) :=
by
  refine ⟨0, 0, 841, by norm_num, ?_⟩
  apply Nat.eq_sq_add_sq_iff.mp
  exact ⟨1, 58, by norm_num⟩
private theorem exists_844 (_h5 : ¬ 5 ∣ 4 * 844 + 1) :
    ∃ i j m : ℕ, 844 = 5 ^ i + 5 ^ j + m ∧
    ∀ q ∈ (4 * m + 1).primeFactors, q % 4 = 3 → Even (padicValNat q (4 * m + 1)) :=
by
  refine ⟨0, 3, 718, by norm_num, ?_⟩
  apply Nat.eq_sq_add_sq_iff.mp
  exact ⟨8, 53, by norm_num⟩
private theorem exists_845 (_h5 : ¬ 5 ∣ 4 * 845 + 1) :
    ∃ i j m : ℕ, 845 = 5 ^ i + 5 ^ j + m ∧
    ∀ q ∈ (4 * m + 1).primeFactors, q % 4 = 3 → Even (padicValNat q (4 * m + 1)) :=
by
  refine ⟨0, 0, 843, by norm_num, ?_⟩
  apply Nat.eq_sq_add_sq_iff.mp
  exact ⟨3, 58, by norm_num⟩
private theorem exists_846 (_h5 : ¬ 5 ∣ 4 * 846 + 1) :
    ∃ i j m : ℕ, 846 = 5 ^ i + 5 ^ j + m ∧
    ∀ q ∈ (4 * m + 1).primeFactors, q % 4 = 3 → Even (padicValNat q (4 * m + 1)) :=
  absurd (by decide) _h5
private theorem exists_847 (_h5 : ¬ 5 ∣ 4 * 847 + 1) :
    ∃ i j m : ℕ, 847 = 5 ^ i + 5 ^ j + m ∧
    ∀ q ∈ (4 * m + 1).primeFactors, q % 4 = 3 → Even (padicValNat q (4 * m + 1)) :=
by
  refine ⟨0, 1, 841, by norm_num, ?_⟩
  apply Nat.eq_sq_add_sq_iff.mp
  exact ⟨1, 58, by norm_num⟩
private theorem exists_848 (_h5 : ¬ 5 ∣ 4 * 848 + 1) :
    ∃ i j m : ℕ, 848 = 5 ^ i + 5 ^ j + m ∧
    ∀ q ∈ (4 * m + 1).primeFactors, q % 4 = 3 → Even (padicValNat q (4 * m + 1)) :=
by
  refine ⟨0, 0, 846, by norm_num, ?_⟩
  apply Nat.eq_sq_add_sq_iff.mp
  exact ⟨24, 53, by norm_num⟩
private theorem exists_849 (_h5 : ¬ 5 ∣ 4 * 849 + 1) :
    ∃ i j m : ℕ, 849 = 5 ^ i + 5 ^ j + m ∧
    ∀ q ∈ (4 * m + 1).primeFactors, q % 4 = 3 → Even (padicValNat q (4 * m + 1)) :=
by
  refine ⟨0, 0, 847, by norm_num, ?_⟩
  apply Nat.eq_sq_add_sq_iff.mp
  exact ⟨5, 58, by norm_num⟩
private theorem exists_850 (_h5 : ¬ 5 ∣ 4 * 850 + 1) :
    ∃ i j m : ℕ, 850 = 5 ^ i + 5 ^ j + m ∧
    ∀ q ∈ (4 * m + 1).primeFactors, q % 4 = 3 → Even (padicValNat q (4 * m + 1)) :=
by
  refine ⟨0, 0, 848, by norm_num, ?_⟩
  apply Nat.eq_sq_add_sq_iff.mp
  exact ⟨12, 57, by norm_num⟩
private theorem exists_851 (_h5 : ¬ 5 ∣ 4 * 851 + 1) :
    ∃ i j m : ℕ, 851 = 5 ^ i + 5 ^ j + m ∧
    ∀ q ∈ (4 * m + 1).primeFactors, q % 4 = 3 → Even (padicValNat q (4 * m + 1)) :=
  absurd (by decide) _h5
private theorem exists_852 (_h5 : ¬ 5 ∣ 4 * 852 + 1) :
    ∃ i j m : ℕ, 852 = 5 ^ i + 5 ^ j + m ∧
    ∀ q ∈ (4 * m + 1).primeFactors, q % 4 = 3 → Even (padicValNat q (4 * m + 1)) :=
by
  refine ⟨0, 1, 846, by norm_num, ?_⟩
  apply Nat.eq_sq_add_sq_iff.mp
  exact ⟨24, 53, by norm_num⟩
private theorem exists_853 (_h5 : ¬ 5 ∣ 4 * 853 + 1) :
    ∃ i j m : ℕ, 853 = 5 ^ i + 5 ^ j + m ∧
    ∀ q ∈ (4 * m + 1).primeFactors, q % 4 = 3 → Even (padicValNat q (4 * m + 1)) :=
by
  refine ⟨0, 1, 847, by norm_num, ?_⟩
  apply Nat.eq_sq_add_sq_iff.mp
  exact ⟨5, 58, by norm_num⟩
private theorem exists_854 (_h5 : ¬ 5 ∣ 4 * 854 + 1) :
    ∃ i j m : ℕ, 854 = 5 ^ i + 5 ^ j + m ∧
    ∀ q ∈ (4 * m + 1).primeFactors, q % 4 = 3 → Even (padicValNat q (4 * m + 1)) :=
by
  refine ⟨0, 1, 848, by norm_num, ?_⟩
  apply Nat.eq_sq_add_sq_iff.mp
  exact ⟨12, 57, by norm_num⟩
private theorem exists_855 (_h5 : ¬ 5 ∣ 4 * 855 + 1) :
    ∃ i j m : ℕ, 855 = 5 ^ i + 5 ^ j + m ∧
    ∀ q ∈ (4 * m + 1).primeFactors, q % 4 = 3 → Even (padicValNat q (4 * m + 1)) :=
by
  refine ⟨0, 0, 853, by norm_num, ?_⟩
  apply Nat.eq_sq_add_sq_iff.mp
  exact ⟨7, 58, by norm_num⟩
private theorem exists_856 (_h5 : ¬ 5 ∣ 4 * 856 + 1) :
    ∃ i j m : ℕ, 856 = 5 ^ i + 5 ^ j + m ∧
    ∀ q ∈ (4 * m + 1).primeFactors, q % 4 = 3 → Even (padicValNat q (4 * m + 1)) :=
  absurd (by decide) _h5
private theorem exists_857 (_h5 : ¬ 5 ∣ 4 * 857 + 1) :
    ∃ i j m : ℕ, 857 = 5 ^ i + 5 ^ j + m ∧
    ∀ q ∈ (4 * m + 1).primeFactors, q % 4 = 3 → Even (padicValNat q (4 * m + 1)) :=
by
  refine ⟨0, 3, 731, by norm_num, ?_⟩
  apply Nat.eq_sq_add_sq_iff.mp
  exact ⟨3, 54, by norm_num⟩
private theorem exists_858 (_h5 : ¬ 5 ∣ 4 * 858 + 1) :
    ∃ i j m : ℕ, 858 = 5 ^ i + 5 ^ j + m ∧
    ∀ q ∈ (4 * m + 1).primeFactors, q % 4 = 3 → Even (padicValNat q (4 * m + 1)) :=
by
  refine ⟨0, 0, 856, by norm_num, ?_⟩
  apply Nat.eq_sq_add_sq_iff.mp
  exact ⟨17, 56, by norm_num⟩
private theorem exists_859 (_h5 : ¬ 5 ∣ 4 * 859 + 1) :
    ∃ i j m : ℕ, 859 = 5 ^ i + 5 ^ j + m ∧
    ∀ q ∈ (4 * m + 1).primeFactors, q % 4 = 3 → Even (padicValNat q (4 * m + 1)) :=
by
  refine ⟨0, 1, 853, by norm_num, ?_⟩
  apply Nat.eq_sq_add_sq_iff.mp
  exact ⟨7, 58, by norm_num⟩
private theorem exists_860 (_h5 : ¬ 5 ∣ 4 * 860 + 1) :
    ∃ i j m : ℕ, 860 = 5 ^ i + 5 ^ j + m ∧
    ∀ q ∈ (4 * m + 1).primeFactors, q % 4 = 3 → Even (padicValNat q (4 * m + 1)) :=
by
  refine ⟨0, 0, 858, by norm_num, ?_⟩
  apply Nat.eq_sq_add_sq_iff.mp
  exact ⟨27, 52, by norm_num⟩
private theorem exists_861 (_h5 : ¬ 5 ∣ 4 * 861 + 1) :
    ∃ i j m : ℕ, 861 = 5 ^ i + 5 ^ j + m ∧
    ∀ q ∈ (4 * m + 1).primeFactors, q % 4 = 3 → Even (padicValNat q (4 * m + 1)) :=
  absurd (by decide) _h5
private theorem exists_862 (_h5 : ¬ 5 ∣ 4 * 862 + 1) :
    ∃ i j m : ℕ, 862 = 5 ^ i + 5 ^ j + m ∧
    ∀ q ∈ (4 * m + 1).primeFactors, q % 4 = 3 → Even (padicValNat q (4 * m + 1)) :=
by
  refine ⟨0, 1, 856, by norm_num, ?_⟩
  apply Nat.eq_sq_add_sq_iff.mp
  exact ⟨17, 56, by norm_num⟩
private theorem exists_863 (_h5 : ¬ 5 ∣ 4 * 863 + 1) :
    ∃ i j m : ℕ, 863 = 5 ^ i + 5 ^ j + m ∧
    ∀ q ∈ (4 * m + 1).primeFactors, q % 4 = 3 → Even (padicValNat q (4 * m + 1)) :=
by
  refine ⟨0, 0, 861, by norm_num, ?_⟩
  apply Nat.eq_sq_add_sq_iff.mp
  exact ⟨9, 58, by norm_num⟩
private theorem exists_864 (_h5 : ¬ 5 ∣ 4 * 864 + 1) :
    ∃ i j m : ℕ, 864 = 5 ^ i + 5 ^ j + m ∧
    ∀ q ∈ (4 * m + 1).primeFactors, q % 4 = 3 → Even (padicValNat q (4 * m + 1)) :=
by
  refine ⟨0, 0, 862, by norm_num, ?_⟩
  apply Nat.eq_sq_add_sq_iff.mp
  exact ⟨40, 43, by norm_num⟩
private theorem exists_865 (_h5 : ¬ 5 ∣ 4 * 865 + 1) :
    ∃ i j m : ℕ, 865 = 5 ^ i + 5 ^ j + m ∧
    ∀ q ∈ (4 * m + 1).primeFactors, q % 4 = 3 → Even (padicValNat q (4 * m + 1)) :=
by
  refine ⟨0, 2, 839, by norm_num, ?_⟩
  apply Nat.eq_sq_add_sq_iff.mp
  exact ⟨21, 54, by norm_num⟩
private theorem exists_866 (_h5 : ¬ 5 ∣ 4 * 866 + 1) :
    ∃ i j m : ℕ, 866 = 5 ^ i + 5 ^ j + m ∧
    ∀ q ∈ (4 * m + 1).primeFactors, q % 4 = 3 → Even (padicValNat q (4 * m + 1)) :=
  absurd (by decide) _h5
private theorem exists_867 (_h5 : ¬ 5 ∣ 4 * 867 + 1) :
    ∃ i j m : ℕ, 867 = 5 ^ i + 5 ^ j + m ∧
    ∀ q ∈ (4 * m + 1).primeFactors, q % 4 = 3 → Even (padicValNat q (4 * m + 1)) :=
by
  refine ⟨0, 0, 865, by norm_num, ?_⟩
  apply Nat.eq_sq_add_sq_iff.mp
  exact ⟨31, 50, by norm_num⟩
private theorem exists_868 (_h5 : ¬ 5 ∣ 4 * 868 + 1) :
    ∃ i j m : ℕ, 868 = 5 ^ i + 5 ^ j + m ∧
    ∀ q ∈ (4 * m + 1).primeFactors, q % 4 = 3 → Even (padicValNat q (4 * m + 1)) :=
by
  refine ⟨0, 1, 862, by norm_num, ?_⟩
  apply Nat.eq_sq_add_sq_iff.mp
  exact ⟨40, 43, by norm_num⟩
private theorem exists_869 (_h5 : ¬ 5 ∣ 4 * 869 + 1) :
    ∃ i j m : ℕ, 869 = 5 ^ i + 5 ^ j + m ∧
    ∀ q ∈ (4 * m + 1).primeFactors, q % 4 = 3 → Even (padicValNat q (4 * m + 1)) :=
by
  refine ⟨0, 0, 867, by norm_num, ?_⟩
  apply Nat.eq_sq_add_sq_iff.mp
  exact ⟨38, 45, by norm_num⟩
private theorem exists_870 (_h5 : ¬ 5 ∣ 4 * 870 + 1) :
    ∃ i j m : ℕ, 870 = 5 ^ i + 5 ^ j + m ∧
    ∀ q ∈ (4 * m + 1).primeFactors, q % 4 = 3 → Even (padicValNat q (4 * m + 1)) :=
by
  refine ⟨0, 1, 864, by norm_num, ?_⟩
  apply Nat.eq_sq_add_sq_iff.mp
  exact ⟨39, 44, by norm_num⟩
private theorem exists_871 (_h5 : ¬ 5 ∣ 4 * 871 + 1) :
    ∃ i j m : ℕ, 871 = 5 ^ i + 5 ^ j + m ∧
    ∀ q ∈ (4 * m + 1).primeFactors, q % 4 = 3 → Even (padicValNat q (4 * m + 1)) :=
  absurd (by decide) _h5
private theorem exists_872 (_h5 : ¬ 5 ∣ 4 * 872 + 1) :
    ∃ i j m : ℕ, 872 = 5 ^ i + 5 ^ j + m ∧
    ∀ q ∈ (4 * m + 1).primeFactors, q % 4 = 3 → Even (padicValNat q (4 * m + 1)) :=
by
  refine ⟨0, 0, 870, by norm_num, ?_⟩
  apply Nat.eq_sq_add_sq_iff.mp
  exact ⟨0, 59, by norm_num⟩
private theorem exists_873 (_h5 : ¬ 5 ∣ 4 * 873 + 1) :
    ∃ i j m : ℕ, 873 = 5 ^ i + 5 ^ j + m ∧
    ∀ q ∈ (4 * m + 1).primeFactors, q % 4 = 3 → Even (padicValNat q (4 * m + 1)) :=
by
  refine ⟨0, 0, 871, by norm_num, ?_⟩
  apply Nat.eq_sq_add_sq_iff.mp
  exact ⟨2, 59, by norm_num⟩
private theorem exists_874 (_h5 : ¬ 5 ∣ 4 * 874 + 1) :
    ∃ i j m : ℕ, 874 = 5 ^ i + 5 ^ j + m ∧
    ∀ q ∈ (4 * m + 1).primeFactors, q % 4 = 3 → Even (padicValNat q (4 * m + 1)) :=
by
  refine ⟨0, 2, 848, by norm_num, ?_⟩
  apply Nat.eq_sq_add_sq_iff.mp
  exact ⟨12, 57, by norm_num⟩
private theorem exists_875 (_h5 : ¬ 5 ∣ 4 * 875 + 1) :
    ∃ i j m : ℕ, 875 = 5 ^ i + 5 ^ j + m ∧
    ∀ q ∈ (4 * m + 1).primeFactors, q % 4 = 3 → Even (padicValNat q (4 * m + 1)) :=
by
  refine ⟨0, 3, 749, by norm_num, ?_⟩
  apply Nat.eq_sq_add_sq_iff.mp
  exact ⟨9, 54, by norm_num⟩
private theorem exists_876 (_h5 : ¬ 5 ∣ 4 * 876 + 1) :
    ∃ i j m : ℕ, 876 = 5 ^ i + 5 ^ j + m ∧
    ∀ q ∈ (4 * m + 1).primeFactors, q % 4 = 3 → Even (padicValNat q (4 * m + 1)) :=
  absurd (by decide) _h5
private theorem exists_877 (_h5 : ¬ 5 ∣ 4 * 877 + 1) :
    ∃ i j m : ℕ, 877 = 5 ^ i + 5 ^ j + m ∧
    ∀ q ∈ (4 * m + 1).primeFactors, q % 4 = 3 → Even (padicValNat q (4 * m + 1)) :=
by
  refine ⟨0, 0, 875, by norm_num, ?_⟩
  apply Nat.eq_sq_add_sq_iff.mp
  exact ⟨30, 51, by norm_num⟩
private theorem exists_878 (_h5 : ¬ 5 ∣ 4 * 878 + 1) :
    ∃ i j m : ℕ, 878 = 5 ^ i + 5 ^ j + m ∧
    ∀ q ∈ (4 * m + 1).primeFactors, q % 4 = 3 → Even (padicValNat q (4 * m + 1)) :=
by
  refine ⟨0, 0, 876, by norm_num, ?_⟩
  apply Nat.eq_sq_add_sq_iff.mp
  exact ⟨16, 57, by norm_num⟩
private theorem exists_879 (_h5 : ¬ 5 ∣ 4 * 879 + 1) :
    ∃ i j m : ℕ, 879 = 5 ^ i + 5 ^ j + m ∧
    ∀ q ∈ (4 * m + 1).primeFactors, q % 4 = 3 → Even (padicValNat q (4 * m + 1)) :=
by
  refine ⟨0, 0, 877, by norm_num, ?_⟩
  apply Nat.eq_sq_add_sq_iff.mp
  exact ⟨22, 55, by norm_num⟩
private theorem exists_880 (_h5 : ¬ 5 ∣ 4 * 880 + 1) :
    ∃ i j m : ℕ, 880 = 5 ^ i + 5 ^ j + m ∧
    ∀ q ∈ (4 * m + 1).primeFactors, q % 4 = 3 → Even (padicValNat q (4 * m + 1)) :=
by
  refine ⟨0, 1, 874, by norm_num, ?_⟩
  apply Nat.eq_sq_add_sq_iff.mp
  exact ⟨4, 59, by norm_num⟩
private theorem exists_881 (_h5 : ¬ 5 ∣ 4 * 881 + 1) :
    ∃ i j m : ℕ, 881 = 5 ^ i + 5 ^ j + m ∧
    ∀ q ∈ (4 * m + 1).primeFactors, q % 4 = 3 → Even (padicValNat q (4 * m + 1)) :=
  absurd (by decide) _h5
private theorem exists_882 (_h5 : ¬ 5 ∣ 4 * 882 + 1) :
    ∃ i j m : ℕ, 882 = 5 ^ i + 5 ^ j + m ∧
    ∀ q ∈ (4 * m + 1).primeFactors, q % 4 = 3 → Even (padicValNat q (4 * m + 1)) :=
by
  refine ⟨0, 1, 876, by norm_num, ?_⟩
  apply Nat.eq_sq_add_sq_iff.mp
  exact ⟨16, 57, by norm_num⟩
private theorem exists_883 (_h5 : ¬ 5 ∣ 4 * 883 + 1) :
    ∃ i j m : ℕ, 883 = 5 ^ i + 5 ^ j + m ∧
    ∀ q ∈ (4 * m + 1).primeFactors, q % 4 = 3 → Even (padicValNat q (4 * m + 1)) :=
by
  refine ⟨0, 1, 877, by norm_num, ?_⟩
  apply Nat.eq_sq_add_sq_iff.mp
  exact ⟨22, 55, by norm_num⟩
private theorem exists_884 (_h5 : ¬ 5 ∣ 4 * 884 + 1) :
    ∃ i j m : ℕ, 884 = 5 ^ i + 5 ^ j + m ∧
    ∀ q ∈ (4 * m + 1).primeFactors, q % 4 = 3 → Even (padicValNat q (4 * m + 1)) :=
by
  refine ⟨0, 0, 882, by norm_num, ?_⟩
  apply Nat.eq_sq_add_sq_iff.mp
  exact ⟨35, 48, by norm_num⟩
private theorem exists_885 (_h5 : ¬ 5 ∣ 4 * 885 + 1) :
    ∃ i j m : ℕ, 885 = 5 ^ i + 5 ^ j + m ∧
    ∀ q ∈ (4 * m + 1).primeFactors, q % 4 = 3 → Even (padicValNat q (4 * m + 1)) :=
by
  refine ⟨0, 0, 883, by norm_num, ?_⟩
  apply Nat.eq_sq_add_sq_iff.mp
  exact ⟨13, 58, by norm_num⟩
private theorem exists_886 (_h5 : ¬ 5 ∣ 4 * 886 + 1) :
    ∃ i j m : ℕ, 886 = 5 ^ i + 5 ^ j + m ∧
    ∀ q ∈ (4 * m + 1).primeFactors, q % 4 = 3 → Even (padicValNat q (4 * m + 1)) :=
  absurd (by decide) _h5
private theorem exists_887 (_h5 : ¬ 5 ∣ 4 * 887 + 1) :
    ∃ i j m : ℕ, 887 = 5 ^ i + 5 ^ j + m ∧
    ∀ q ∈ (4 * m + 1).primeFactors, q % 4 = 3 → Even (padicValNat q (4 * m + 1)) :=
by
  refine ⟨0, 0, 885, by norm_num, ?_⟩
  apply Nat.eq_sq_add_sq_iff.mp
  exact ⟨25, 54, by norm_num⟩
private theorem exists_888 (_h5 : ¬ 5 ∣ 4 * 888 + 1) :
    ∃ i j m : ℕ, 888 = 5 ^ i + 5 ^ j + m ∧
    ∀ q ∈ (4 * m + 1).primeFactors, q % 4 = 3 → Even (padicValNat q (4 * m + 1)) :=
by
  refine ⟨0, 0, 886, by norm_num, ?_⟩
  apply Nat.eq_sq_add_sq_iff.mp
  exact ⟨8, 59, by norm_num⟩
private theorem exists_889 (_h5 : ¬ 5 ∣ 4 * 889 + 1) :
    ∃ i j m : ℕ, 889 = 5 ^ i + 5 ^ j + m ∧
    ∀ q ∈ (4 * m + 1).primeFactors, q % 4 = 3 → Even (padicValNat q (4 * m + 1)) :=
by
  refine ⟨0, 1, 883, by norm_num, ?_⟩
  apply Nat.eq_sq_add_sq_iff.mp
  exact ⟨13, 58, by norm_num⟩
private theorem exists_890 (_h5 : ¬ 5 ∣ 4 * 890 + 1) :
    ∃ i j m : ℕ, 890 = 5 ^ i + 5 ^ j + m ∧
    ∀ q ∈ (4 * m + 1).primeFactors, q % 4 = 3 → Even (padicValNat q (4 * m + 1)) :=
by
  refine ⟨0, 2, 864, by norm_num, ?_⟩
  apply Nat.eq_sq_add_sq_iff.mp
  exact ⟨39, 44, by norm_num⟩
private theorem exists_891 (_h5 : ¬ 5 ∣ 4 * 891 + 1) :
    ∃ i j m : ℕ, 891 = 5 ^ i + 5 ^ j + m ∧
    ∀ q ∈ (4 * m + 1).primeFactors, q % 4 = 3 → Even (padicValNat q (4 * m + 1)) :=
  absurd (by decide) _h5
private theorem exists_892 (_h5 : ¬ 5 ∣ 4 * 892 + 1) :
    ∃ i j m : ℕ, 892 = 5 ^ i + 5 ^ j + m ∧
    ∀ q ∈ (4 * m + 1).primeFactors, q % 4 = 3 → Even (padicValNat q (4 * m + 1)) :=
by
  refine ⟨0, 1, 886, by norm_num, ?_⟩
  apply Nat.eq_sq_add_sq_iff.mp
  exact ⟨8, 59, by norm_num⟩
private theorem exists_893 (_h5 : ¬ 5 ∣ 4 * 893 + 1) :
    ∃ i j m : ℕ, 893 = 5 ^ i + 5 ^ j + m ∧
    ∀ q ∈ (4 * m + 1).primeFactors, q % 4 = 3 → Even (padicValNat q (4 * m + 1)) :=
by
  refine ⟨0, 2, 867, by norm_num, ?_⟩
  apply Nat.eq_sq_add_sq_iff.mp
  exact ⟨38, 45, by norm_num⟩
private theorem exists_894 (_h5 : ¬ 5 ∣ 4 * 894 + 1) :
    ∃ i j m : ℕ, 894 = 5 ^ i + 5 ^ j + m ∧
    ∀ q ∈ (4 * m + 1).primeFactors, q % 4 = 3 → Even (padicValNat q (4 * m + 1)) :=
by
  refine ⟨0, 4, 268, by norm_num, ?_⟩
  apply Nat.eq_sq_add_sq_iff.mp
  exact ⟨7, 32, by norm_num⟩
private theorem exists_895 (_h5 : ¬ 5 ∣ 4 * 895 + 1) :
    ∃ i j m : ℕ, 895 = 5 ^ i + 5 ^ j + m ∧
    ∀ q ∈ (4 * m + 1).primeFactors, q % 4 = 3 → Even (padicValNat q (4 * m + 1)) :=
by
  refine ⟨0, 0, 893, by norm_num, ?_⟩
  apply Nat.eq_sq_add_sq_iff.mp
  exact ⟨18, 57, by norm_num⟩
private theorem exists_896 (_h5 : ¬ 5 ∣ 4 * 896 + 1) :
    ∃ i j m : ℕ, 896 = 5 ^ i + 5 ^ j + m ∧
    ∀ q ∈ (4 * m + 1).primeFactors, q % 4 = 3 → Even (padicValNat q (4 * m + 1)) :=
  absurd (by decide) _h5
private theorem exists_897 (_h5 : ¬ 5 ∣ 4 * 897 + 1) :
    ∃ i j m : ℕ, 897 = 5 ^ i + 5 ^ j + m ∧
    ∀ q ∈ (4 * m + 1).primeFactors, q % 4 = 3 → Even (padicValNat q (4 * m + 1)) :=
by
  refine ⟨0, 0, 895, by norm_num, ?_⟩
  apply Nat.eq_sq_add_sq_iff.mp
  exact ⟨10, 59, by norm_num⟩
private theorem exists_898 (_h5 : ¬ 5 ∣ 4 * 898 + 1) :
    ∃ i j m : ℕ, 898 = 5 ^ i + 5 ^ j + m ∧
    ∀ q ∈ (4 * m + 1).primeFactors, q % 4 = 3 → Even (padicValNat q (4 * m + 1)) :=
by
  refine ⟨0, 3, 772, by norm_num, ?_⟩
  apply Nat.eq_sq_add_sq_iff.mp
  exact ⟨8, 55, by norm_num⟩
private theorem exists_899 (_h5 : ¬ 5 ∣ 4 * 899 + 1) :
    ∃ i j m : ℕ, 899 = 5 ^ i + 5 ^ j + m ∧
    ∀ q ∈ (4 * m + 1).primeFactors, q % 4 = 3 → Even (padicValNat q (4 * m + 1)) :=
by
  refine ⟨0, 0, 897, by norm_num, ?_⟩
  apply Nat.eq_sq_add_sq_iff.mp
  exact ⟨15, 58, by norm_num⟩
private theorem exists_900 (_h5 : ¬ 5 ∣ 4 * 900 + 1) :
    ∃ i j m : ℕ, 900 = 5 ^ i + 5 ^ j + m ∧
    ∀ q ∈ (4 * m + 1).primeFactors, q % 4 = 3 → Even (padicValNat q (4 * m + 1)) :=
by
  refine ⟨0, 0, 898, by norm_num, ?_⟩
  apply Nat.eq_sq_add_sq_iff.mp
  exact ⟨28, 53, by norm_num⟩

private theorem block_751_775 (n : ℕ) (hlo : 751 ≤ n) (hhi : n ≤ 775) (h0 : ¬ 5 ∣ 4 * n + 1) :
    ∃ i j m : ℕ, n = 5 ^ i + 5 ^ j + m ∧
    ∀ q ∈ (4 * m + 1).primeFactors, q % 4 = 3 → Even (padicValNat q (4 * m + 1)) := by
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
private theorem block_776_800 (n : ℕ) (hlo : 776 ≤ n) (hhi : n ≤ 800) (h0 : ¬ 5 ∣ 4 * n + 1) :
    ∃ i j m : ℕ, n = 5 ^ i + 5 ^ j + m ∧
    ∀ q ∈ (4 * m + 1).primeFactors, q % 4 = 3 → Even (padicValNat q (4 * m + 1)) := by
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
private theorem block_801_825 (n : ℕ) (hlo : 801 ≤ n) (hhi : n ≤ 825) (h0 : ¬ 5 ∣ 4 * n + 1) :
    ∃ i j m : ℕ, n = 5 ^ i + 5 ^ j + m ∧
    ∀ q ∈ (4 * m + 1).primeFactors, q % 4 = 3 → Even (padicValNat q (4 * m + 1)) := by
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
private theorem block_826_850 (n : ℕ) (hlo : 826 ≤ n) (hhi : n ≤ 850) (h0 : ¬ 5 ∣ 4 * n + 1) :
    ∃ i j m : ℕ, n = 5 ^ i + 5 ^ j + m ∧
    ∀ q ∈ (4 * m + 1).primeFactors, q % 4 = 3 → Even (padicValNat q (4 * m + 1)) := by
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
private theorem block_851_875 (n : ℕ) (hlo : 851 ≤ n) (hhi : n ≤ 875) (h0 : ¬ 5 ∣ 4 * n + 1) :
    ∃ i j m : ℕ, n = 5 ^ i + 5 ^ j + m ∧
    ∀ q ∈ (4 * m + 1).primeFactors, q % 4 = 3 → Even (padicValNat q (4 * m + 1)) := by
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
private theorem block_876_900 (n : ℕ) (hlo : 876 ≤ n) (hhi : n ≤ 900) (h0 : ¬ 5 ∣ 4 * n + 1) :
    ∃ i j m : ℕ, n = 5 ^ i + 5 ^ j + m ∧
    ∀ q ∈ (4 * m + 1).primeFactors, q % 4 = 3 → Even (padicValNat q (4 * m + 1)) := by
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

private theorem of_range (n : ℕ) (hlo : 751 ≤ n) (hN : n ≤ 900) (h0 : ¬ 5 ∣ 4 * n + 1) :
    ∃ i j m : ℕ, n = 5 ^ i + 5 ^ j + m ∧
    ∀ q ∈ (4 * m + 1).primeFactors, q % 4 = 3 → Even (padicValNat q (4 * m + 1)) := by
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

def H1 : Prop := ∀ n : ℕ, 750 < n → n ≤ 900 → ¬ 5 ∣ 4 * n + 1 → ∃ i j m : ℕ, n = 5 ^ i + 5 ^ j + m ∧
    ∀ q ∈ (4 * m + 1).primeFactors, q % 4 = 3 → Even (padicValNat q (4 * m + 1))

def H2 : Prop := ∀ n : ℕ, 900 < n → ¬ 5 ∣ 4 * n + 1 → ∃ i j m : ℕ, n = 5 ^ i + 5 ^ j + m ∧
    ∀ q ∈ (4 * m + 1).primeFactors, q % 4 = 3 → Even (padicValNat q (4 * m + 1))

theorem H1_holds : H1 := by
  intro n hlo hhi h0
  have hl : 751 ≤ n := by omega
  exact of_range n hl hhi h0

theorem main : H1 → H2 → OMA.R_oeis_a303393_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 n hlo a0
  by_cases hle : n ≤ 900
  · exact h1 n hlo hle a0
  · exact h2 n (by omega) a0

end OMA.R_oeis_a303393_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

import OMAReductions.R_oeis_a154940_R1_H2_R1_H2_R1_H2_R1
import Mathlib

/-! Threshold split for H2 of oeis-a154940.R1.H2.R1.H2.R1.H2.R1 at n = 900 (cases in [751, 900]). -/

namespace OMA.R_oeis_a154940_R1_H2_R1_H2_R1_H2_R1_H2_R1

open OMA.S_oeis_a154940

private theorem exists_751 (_h5 : 5 ≤ 751) :
    ∃ p s t : ℕ, p.Prime ∧ Odd p ∧ p + lucas s + catalan t = 751 := by
  refine ⟨743, 4, 0, by norm_num, by decide, ?_⟩
  rw [show lucas 4 = 7 by decide, show catalan 0 = 1 by rw [catalan_eq_centralBinom_div]; decide]
private theorem exists_752 (_h5 : 5 ≤ 752) :
    ∃ p s t : ℕ, p.Prime ∧ Odd p ∧ p + lucas s + catalan t = 752 := by
  refine ⟨733, 6, 0, by norm_num, by decide, ?_⟩
  rw [show lucas 6 = 18 by decide, show catalan 0 = 1 by rw [catalan_eq_centralBinom_div]; decide]
private theorem exists_753 (_h5 : 5 ≤ 753) :
    ∃ p s t : ℕ, p.Prime ∧ Odd p ∧ p + lucas s + catalan t = 753 := by
  refine ⟨751, 1, 0, by norm_num, by decide, ?_⟩
  rw [show lucas 1 = 1 by decide, show catalan 0 = 1 by rw [catalan_eq_centralBinom_div]; decide]
private theorem exists_754 (_h5 : 5 ≤ 754) :
    ∃ p s t : ℕ, p.Prime ∧ Odd p ∧ p + lucas s + catalan t = 754 := by
  refine ⟨751, 0, 0, by norm_num, by decide, ?_⟩
  rw [show lucas 0 = 2 by decide, show catalan 0 = 1 by rw [catalan_eq_centralBinom_div]; decide]
private theorem exists_755 (_h5 : 5 ≤ 755) :
    ∃ p s t : ℕ, p.Prime ∧ Odd p ∧ p + lucas s + catalan t = 755 := by
  refine ⟨751, 2, 0, by norm_num, by decide, ?_⟩
  rw [show lucas 2 = 3 by decide, show catalan 0 = 1 by rw [catalan_eq_centralBinom_div]; decide]
private theorem exists_756 (_h5 : 5 ≤ 756) :
    ∃ p s t : ℕ, p.Prime ∧ Odd p ∧ p + lucas s + catalan t = 756 := by
  refine ⟨751, 3, 0, by norm_num, by decide, ?_⟩
  rw [show lucas 3 = 4 by decide, show catalan 0 = 1 by rw [catalan_eq_centralBinom_div]; decide]
private theorem exists_757 (_h5 : 5 ≤ 757) :
    ∃ p s t : ℕ, p.Prime ∧ Odd p ∧ p + lucas s + catalan t = 757 := by
  refine ⟨727, 7, 0, by norm_num, by decide, ?_⟩
  rw [show lucas 7 = 29 by decide, show catalan 0 = 1 by rw [catalan_eq_centralBinom_div]; decide]
private theorem exists_758 (_h5 : 5 ≤ 758) :
    ∃ p s t : ℕ, p.Prime ∧ Odd p ∧ p + lucas s + catalan t = 758 := by
  refine ⟨739, 6, 0, by norm_num, by decide, ?_⟩
  rw [show lucas 6 = 18 by decide, show catalan 0 = 1 by rw [catalan_eq_centralBinom_div]; decide]
private theorem exists_759 (_h5 : 5 ≤ 759) :
    ∃ p s t : ℕ, p.Prime ∧ Odd p ∧ p + lucas s + catalan t = 759 := by
  refine ⟨757, 1, 0, by norm_num, by decide, ?_⟩
  rw [show lucas 1 = 1 by decide, show catalan 0 = 1 by rw [catalan_eq_centralBinom_div]; decide]
private theorem exists_760 (_h5 : 5 ≤ 760) :
    ∃ p s t : ℕ, p.Prime ∧ Odd p ∧ p + lucas s + catalan t = 760 := by
  refine ⟨757, 0, 0, by norm_num, by decide, ?_⟩
  rw [show lucas 0 = 2 by decide, show catalan 0 = 1 by rw [catalan_eq_centralBinom_div]; decide]
private theorem exists_761 (_h5 : 5 ≤ 761) :
    ∃ p s t : ℕ, p.Prime ∧ Odd p ∧ p + lucas s + catalan t = 761 := by
  refine ⟨757, 2, 0, by norm_num, by decide, ?_⟩
  rw [show lucas 2 = 3 by decide, show catalan 0 = 1 by rw [catalan_eq_centralBinom_div]; decide]
private theorem exists_762 (_h5 : 5 ≤ 762) :
    ∃ p s t : ℕ, p.Prime ∧ Odd p ∧ p + lucas s + catalan t = 762 := by
  refine ⟨757, 3, 0, by norm_num, by decide, ?_⟩
  rw [show lucas 3 = 4 by decide, show catalan 0 = 1 by rw [catalan_eq_centralBinom_div]; decide]
private theorem exists_763 (_h5 : 5 ≤ 763) :
    ∃ p s t : ℕ, p.Prime ∧ Odd p ∧ p + lucas s + catalan t = 763 := by
  refine ⟨761, 1, 0, by norm_num, by decide, ?_⟩
  rw [show lucas 1 = 1 by decide, show catalan 0 = 1 by rw [catalan_eq_centralBinom_div]; decide]
private theorem exists_764 (_h5 : 5 ≤ 764) :
    ∃ p s t : ℕ, p.Prime ∧ Odd p ∧ p + lucas s + catalan t = 764 := by
  refine ⟨761, 0, 0, by norm_num, by decide, ?_⟩
  rw [show lucas 0 = 2 by decide, show catalan 0 = 1 by rw [catalan_eq_centralBinom_div]; decide]
private theorem exists_765 (_h5 : 5 ≤ 765) :
    ∃ p s t : ℕ, p.Prime ∧ Odd p ∧ p + lucas s + catalan t = 765 := by
  refine ⟨761, 2, 0, by norm_num, by decide, ?_⟩
  rw [show lucas 2 = 3 by decide, show catalan 0 = 1 by rw [catalan_eq_centralBinom_div]; decide]
private theorem exists_766 (_h5 : 5 ≤ 766) :
    ∃ p s t : ℕ, p.Prime ∧ Odd p ∧ p + lucas s + catalan t = 766 := by
  refine ⟨761, 3, 0, by norm_num, by decide, ?_⟩
  rw [show lucas 3 = 4 by decide, show catalan 0 = 1 by rw [catalan_eq_centralBinom_div]; decide]
private theorem exists_767 (_h5 : 5 ≤ 767) :
    ∃ p s t : ℕ, p.Prime ∧ Odd p ∧ p + lucas s + catalan t = 767 := by
  refine ⟨719, 8, 0, by norm_num, by decide, ?_⟩
  rw [show lucas 8 = 47 by decide, show catalan 0 = 1 by rw [catalan_eq_centralBinom_div]; decide]
private theorem exists_768 (_h5 : 5 ≤ 768) :
    ∃ p s t : ℕ, p.Prime ∧ Odd p ∧ p + lucas s + catalan t = 768 := by
  refine ⟨691, 9, 0, by norm_num, by decide, ?_⟩
  rw [show lucas 9 = 76 by decide, show catalan 0 = 1 by rw [catalan_eq_centralBinom_div]; decide]
private theorem exists_769 (_h5 : 5 ≤ 769) :
    ∃ p s t : ℕ, p.Prime ∧ Odd p ∧ p + lucas s + catalan t = 769 := by
  refine ⟨761, 4, 0, by norm_num, by decide, ?_⟩
  rw [show lucas 4 = 7 by decide, show catalan 0 = 1 by rw [catalan_eq_centralBinom_div]; decide]
private theorem exists_770 (_h5 : 5 ≤ 770) :
    ∃ p s t : ℕ, p.Prime ∧ Odd p ∧ p + lucas s + catalan t = 770 := by
  refine ⟨751, 6, 0, by norm_num, by decide, ?_⟩
  rw [show lucas 6 = 18 by decide, show catalan 0 = 1 by rw [catalan_eq_centralBinom_div]; decide]
private theorem exists_771 (_h5 : 5 ≤ 771) :
    ∃ p s t : ℕ, p.Prime ∧ Odd p ∧ p + lucas s + catalan t = 771 := by
  refine ⟨769, 1, 0, by norm_num, by decide, ?_⟩
  rw [show lucas 1 = 1 by decide, show catalan 0 = 1 by rw [catalan_eq_centralBinom_div]; decide]
private theorem exists_772 (_h5 : 5 ≤ 772) :
    ∃ p s t : ℕ, p.Prime ∧ Odd p ∧ p + lucas s + catalan t = 772 := by
  refine ⟨769, 0, 0, by norm_num, by decide, ?_⟩
  rw [show lucas 0 = 2 by decide, show catalan 0 = 1 by rw [catalan_eq_centralBinom_div]; decide]
private theorem exists_773 (_h5 : 5 ≤ 773) :
    ∃ p s t : ℕ, p.Prime ∧ Odd p ∧ p + lucas s + catalan t = 773 := by
  refine ⟨769, 2, 0, by norm_num, by decide, ?_⟩
  rw [show lucas 2 = 3 by decide, show catalan 0 = 1 by rw [catalan_eq_centralBinom_div]; decide]
private theorem exists_774 (_h5 : 5 ≤ 774) :
    ∃ p s t : ℕ, p.Prime ∧ Odd p ∧ p + lucas s + catalan t = 774 := by
  refine ⟨769, 3, 0, by norm_num, by decide, ?_⟩
  rw [show lucas 3 = 4 by decide, show catalan 0 = 1 by rw [catalan_eq_centralBinom_div]; decide]
private theorem exists_775 (_h5 : 5 ≤ 775) :
    ∃ p s t : ℕ, p.Prime ∧ Odd p ∧ p + lucas s + catalan t = 775 := by
  refine ⟨773, 1, 0, by norm_num, by decide, ?_⟩
  rw [show lucas 1 = 1 by decide, show catalan 0 = 1 by rw [catalan_eq_centralBinom_div]; decide]
private theorem exists_776 (_h5 : 5 ≤ 776) :
    ∃ p s t : ℕ, p.Prime ∧ Odd p ∧ p + lucas s + catalan t = 776 := by
  refine ⟨773, 0, 0, by norm_num, by decide, ?_⟩
  rw [show lucas 0 = 2 by decide, show catalan 0 = 1 by rw [catalan_eq_centralBinom_div]; decide]
private theorem exists_777 (_h5 : 5 ≤ 777) :
    ∃ p s t : ℕ, p.Prime ∧ Odd p ∧ p + lucas s + catalan t = 777 := by
  refine ⟨773, 2, 0, by norm_num, by decide, ?_⟩
  rw [show lucas 2 = 3 by decide, show catalan 0 = 1 by rw [catalan_eq_centralBinom_div]; decide]
private theorem exists_778 (_h5 : 5 ≤ 778) :
    ∃ p s t : ℕ, p.Prime ∧ Odd p ∧ p + lucas s + catalan t = 778 := by
  refine ⟨773, 3, 0, by norm_num, by decide, ?_⟩
  rw [show lucas 3 = 4 by decide, show catalan 0 = 1 by rw [catalan_eq_centralBinom_div]; decide]
private theorem exists_779 (_h5 : 5 ≤ 779) :
    ∃ p s t : ℕ, p.Prime ∧ Odd p ∧ p + lucas s + catalan t = 779 := by
  refine ⟨257, 13, 0, by norm_num, by decide, ?_⟩
  rw [show lucas 13 = 521 by decide, show catalan 0 = 1 by rw [catalan_eq_centralBinom_div]; decide]
private theorem exists_780 (_h5 : 5 ≤ 780) :
    ∃ p s t : ℕ, p.Prime ∧ Odd p ∧ p + lucas s + catalan t = 780 := by
  refine ⟨761, 6, 0, by norm_num, by decide, ?_⟩
  rw [show lucas 6 = 18 by decide, show catalan 0 = 1 by rw [catalan_eq_centralBinom_div]; decide]
private theorem exists_781 (_h5 : 5 ≤ 781) :
    ∃ p s t : ℕ, p.Prime ∧ Odd p ∧ p + lucas s + catalan t = 781 := by
  refine ⟨773, 4, 0, by norm_num, by decide, ?_⟩
  rw [show lucas 4 = 7 by decide, show catalan 0 = 1 by rw [catalan_eq_centralBinom_div]; decide]
private theorem exists_782 (_h5 : 5 ≤ 782) :
    ∃ p s t : ℕ, p.Prime ∧ Odd p ∧ p + lucas s + catalan t = 782 := by
  refine ⟨773, 4, 2, by norm_num, by decide, ?_⟩
  rw [show lucas 4 = 7 by decide, show catalan 2 = 2 by rw [catalan_eq_centralBinom_div]; decide]
private theorem exists_783 (_h5 : 5 ≤ 783) :
    ∃ p s t : ℕ, p.Prime ∧ Odd p ∧ p + lucas s + catalan t = 783 := by
  refine ⟨659, 10, 0, by norm_num, by decide, ?_⟩
  rw [show lucas 10 = 123 by decide, show catalan 0 = 1 by rw [catalan_eq_centralBinom_div]; decide]
private theorem exists_784 (_h5 : 5 ≤ 784) :
    ∃ p s t : ℕ, p.Prime ∧ Odd p ∧ p + lucas s + catalan t = 784 := by
  refine ⟨461, 12, 0, by norm_num, by decide, ?_⟩
  rw [show lucas 12 = 322 by decide, show catalan 0 = 1 by rw [catalan_eq_centralBinom_div]; decide]
private theorem exists_785 (_h5 : 5 ≤ 785) :
    ∃ p s t : ℕ, p.Prime ∧ Odd p ∧ p + lucas s + catalan t = 785 := by
  refine ⟨773, 5, 0, by norm_num, by decide, ?_⟩
  rw [show lucas 5 = 11 by decide, show catalan 0 = 1 by rw [catalan_eq_centralBinom_div]; decide]
private theorem exists_786 (_h5 : 5 ≤ 786) :
    ∃ p s t : ℕ, p.Prime ∧ Odd p ∧ p + lucas s + catalan t = 786 := by
  refine ⟨709, 9, 0, by norm_num, by decide, ?_⟩
  rw [show lucas 9 = 76 by decide, show catalan 0 = 1 by rw [catalan_eq_centralBinom_div]; decide]
private theorem exists_787 (_h5 : 5 ≤ 787) :
    ∃ p s t : ℕ, p.Prime ∧ Odd p ∧ p + lucas s + catalan t = 787 := by
  refine ⟨757, 7, 0, by norm_num, by decide, ?_⟩
  rw [show lucas 7 = 29 by decide, show catalan 0 = 1 by rw [catalan_eq_centralBinom_div]; decide]
private theorem exists_788 (_h5 : 5 ≤ 788) :
    ∃ p s t : ℕ, p.Prime ∧ Odd p ∧ p + lucas s + catalan t = 788 := by
  refine ⟨769, 6, 0, by norm_num, by decide, ?_⟩
  rw [show lucas 6 = 18 by decide, show catalan 0 = 1 by rw [catalan_eq_centralBinom_div]; decide]
private theorem exists_789 (_h5 : 5 ≤ 789) :
    ∃ p s t : ℕ, p.Prime ∧ Odd p ∧ p + lucas s + catalan t = 789 := by
  refine ⟨787, 1, 0, by norm_num, by decide, ?_⟩
  rw [show lucas 1 = 1 by decide, show catalan 0 = 1 by rw [catalan_eq_centralBinom_div]; decide]
private theorem exists_790 (_h5 : 5 ≤ 790) :
    ∃ p s t : ℕ, p.Prime ∧ Odd p ∧ p + lucas s + catalan t = 790 := by
  refine ⟨787, 0, 0, by norm_num, by decide, ?_⟩
  rw [show lucas 0 = 2 by decide, show catalan 0 = 1 by rw [catalan_eq_centralBinom_div]; decide]
private theorem exists_791 (_h5 : 5 ≤ 791) :
    ∃ p s t : ℕ, p.Prime ∧ Odd p ∧ p + lucas s + catalan t = 791 := by
  refine ⟨787, 2, 0, by norm_num, by decide, ?_⟩
  rw [show lucas 2 = 3 by decide, show catalan 0 = 1 by rw [catalan_eq_centralBinom_div]; decide]
private theorem exists_792 (_h5 : 5 ≤ 792) :
    ∃ p s t : ℕ, p.Prime ∧ Odd p ∧ p + lucas s + catalan t = 792 := by
  refine ⟨787, 3, 0, by norm_num, by decide, ?_⟩
  rw [show lucas 3 = 4 by decide, show catalan 0 = 1 by rw [catalan_eq_centralBinom_div]; decide]
private theorem exists_793 (_h5 : 5 ≤ 793) :
    ∃ p s t : ℕ, p.Prime ∧ Odd p ∧ p + lucas s + catalan t = 793 := by
  refine ⟨593, 11, 0, by norm_num, by decide, ?_⟩
  rw [show lucas 11 = 199 by decide, show catalan 0 = 1 by rw [catalan_eq_centralBinom_div]; decide]
private theorem exists_794 (_h5 : 5 ≤ 794) :
    ∃ p s t : ℕ, p.Prime ∧ Odd p ∧ p + lucas s + catalan t = 794 := by
  refine ⟨593, 11, 2, by norm_num, by decide, ?_⟩
  rw [show lucas 11 = 199 by decide, show catalan 2 = 2 by rw [catalan_eq_centralBinom_div]; decide]
private theorem exists_795 (_h5 : 5 ≤ 795) :
    ∃ p s t : ℕ, p.Prime ∧ Odd p ∧ p + lucas s + catalan t = 795 := by
  refine ⟨787, 4, 0, by norm_num, by decide, ?_⟩
  rw [show lucas 4 = 7 by decide, show catalan 0 = 1 by rw [catalan_eq_centralBinom_div]; decide]
private theorem exists_796 (_h5 : 5 ≤ 796) :
    ∃ p s t : ℕ, p.Prime ∧ Odd p ∧ p + lucas s + catalan t = 796 := by
  refine ⟨719, 9, 0, by norm_num, by decide, ?_⟩
  rw [show lucas 9 = 76 by decide, show catalan 0 = 1 by rw [catalan_eq_centralBinom_div]; decide]
private theorem exists_797 (_h5 : 5 ≤ 797) :
    ∃ p s t : ℕ, p.Prime ∧ Odd p ∧ p + lucas s + catalan t = 797 := by
  refine ⟨673, 10, 0, by norm_num, by decide, ?_⟩
  rw [show lucas 10 = 123 by decide, show catalan 0 = 1 by rw [catalan_eq_centralBinom_div]; decide]
private theorem exists_798 (_h5 : 5 ≤ 798) :
    ∃ p s t : ℕ, p.Prime ∧ Odd p ∧ p + lucas s + catalan t = 798 := by
  refine ⟨673, 10, 2, by norm_num, by decide, ?_⟩
  rw [show lucas 10 = 123 by decide, show catalan 2 = 2 by rw [catalan_eq_centralBinom_div]; decide]
private theorem exists_799 (_h5 : 5 ≤ 799) :
    ∃ p s t : ℕ, p.Prime ∧ Odd p ∧ p + lucas s + catalan t = 799 := by
  refine ⟨797, 1, 0, by norm_num, by decide, ?_⟩
  rw [show lucas 1 = 1 by decide, show catalan 0 = 1 by rw [catalan_eq_centralBinom_div]; decide]
private theorem exists_800 (_h5 : 5 ≤ 800) :
    ∃ p s t : ℕ, p.Prime ∧ Odd p ∧ p + lucas s + catalan t = 800 := by
  refine ⟨797, 0, 0, by norm_num, by decide, ?_⟩
  rw [show lucas 0 = 2 by decide, show catalan 0 = 1 by rw [catalan_eq_centralBinom_div]; decide]
private theorem exists_801 (_h5 : 5 ≤ 801) :
    ∃ p s t : ℕ, p.Prime ∧ Odd p ∧ p + lucas s + catalan t = 801 := by
  refine ⟨797, 2, 0, by norm_num, by decide, ?_⟩
  rw [show lucas 2 = 3 by decide, show catalan 0 = 1 by rw [catalan_eq_centralBinom_div]; decide]
private theorem exists_802 (_h5 : 5 ≤ 802) :
    ∃ p s t : ℕ, p.Prime ∧ Odd p ∧ p + lucas s + catalan t = 802 := by
  refine ⟨797, 3, 0, by norm_num, by decide, ?_⟩
  rw [show lucas 3 = 4 by decide, show catalan 0 = 1 by rw [catalan_eq_centralBinom_div]; decide]
private theorem exists_803 (_h5 : 5 ≤ 803) :
    ∃ p s t : ℕ, p.Prime ∧ Odd p ∧ p + lucas s + catalan t = 803 := by
  refine ⟨773, 7, 0, by norm_num, by decide, ?_⟩
  rw [show lucas 7 = 29 by decide, show catalan 0 = 1 by rw [catalan_eq_centralBinom_div]; decide]
private theorem exists_804 (_h5 : 5 ≤ 804) :
    ∃ p s t : ℕ, p.Prime ∧ Odd p ∧ p + lucas s + catalan t = 804 := by
  refine ⟨727, 9, 0, by norm_num, by decide, ?_⟩
  rw [show lucas 9 = 76 by decide, show catalan 0 = 1 by rw [catalan_eq_centralBinom_div]; decide]
private theorem exists_805 (_h5 : 5 ≤ 805) :
    ∃ p s t : ℕ, p.Prime ∧ Odd p ∧ p + lucas s + catalan t = 805 := by
  refine ⟨797, 4, 0, by norm_num, by decide, ?_⟩
  rw [show lucas 4 = 7 by decide, show catalan 0 = 1 by rw [catalan_eq_centralBinom_div]; decide]
private theorem exists_806 (_h5 : 5 ≤ 806) :
    ∃ p s t : ℕ, p.Prime ∧ Odd p ∧ p + lucas s + catalan t = 806 := by
  refine ⟨787, 6, 0, by norm_num, by decide, ?_⟩
  rw [show lucas 6 = 18 by decide, show catalan 0 = 1 by rw [catalan_eq_centralBinom_div]; decide]
private theorem exists_807 (_h5 : 5 ≤ 807) :
    ∃ p s t : ℕ, p.Prime ∧ Odd p ∧ p + lucas s + catalan t = 807 := by
  refine ⟨683, 10, 0, by norm_num, by decide, ?_⟩
  rw [show lucas 10 = 123 by decide, show catalan 0 = 1 by rw [catalan_eq_centralBinom_div]; decide]
private theorem exists_808 (_h5 : 5 ≤ 808) :
    ∃ p s t : ℕ, p.Prime ∧ Odd p ∧ p + lucas s + catalan t = 808 := by
  refine ⟨683, 10, 2, by norm_num, by decide, ?_⟩
  rw [show lucas 10 = 123 by decide, show catalan 2 = 2 by rw [catalan_eq_centralBinom_div]; decide]
private theorem exists_809 (_h5 : 5 ≤ 809) :
    ∃ p s t : ℕ, p.Prime ∧ Odd p ∧ p + lucas s + catalan t = 809 := by
  refine ⟨797, 5, 0, by norm_num, by decide, ?_⟩
  rw [show lucas 5 = 11 by decide, show catalan 0 = 1 by rw [catalan_eq_centralBinom_div]; decide]
private theorem exists_810 (_h5 : 5 ≤ 810) :
    ∃ p s t : ℕ, p.Prime ∧ Odd p ∧ p + lucas s + catalan t = 810 := by
  refine ⟨733, 9, 0, by norm_num, by decide, ?_⟩
  rw [show lucas 9 = 76 by decide, show catalan 0 = 1 by rw [catalan_eq_centralBinom_div]; decide]
private theorem exists_811 (_h5 : 5 ≤ 811) :
    ∃ p s t : ℕ, p.Prime ∧ Odd p ∧ p + lucas s + catalan t = 811 := by
  refine ⟨809, 1, 0, by norm_num, by decide, ?_⟩
  rw [show lucas 1 = 1 by decide, show catalan 0 = 1 by rw [catalan_eq_centralBinom_div]; decide]
private theorem exists_812 (_h5 : 5 ≤ 812) :
    ∃ p s t : ℕ, p.Prime ∧ Odd p ∧ p + lucas s + catalan t = 812 := by
  refine ⟨809, 0, 0, by norm_num, by decide, ?_⟩
  rw [show lucas 0 = 2 by decide, show catalan 0 = 1 by rw [catalan_eq_centralBinom_div]; decide]
private theorem exists_813 (_h5 : 5 ≤ 813) :
    ∃ p s t : ℕ, p.Prime ∧ Odd p ∧ p + lucas s + catalan t = 813 := by
  refine ⟨811, 1, 0, by norm_num, by decide, ?_⟩
  rw [show lucas 1 = 1 by decide, show catalan 0 = 1 by rw [catalan_eq_centralBinom_div]; decide]
private theorem exists_814 (_h5 : 5 ≤ 814) :
    ∃ p s t : ℕ, p.Prime ∧ Odd p ∧ p + lucas s + catalan t = 814 := by
  refine ⟨811, 0, 0, by norm_num, by decide, ?_⟩
  rw [show lucas 0 = 2 by decide, show catalan 0 = 1 by rw [catalan_eq_centralBinom_div]; decide]
private theorem exists_815 (_h5 : 5 ≤ 815) :
    ∃ p s t : ℕ, p.Prime ∧ Odd p ∧ p + lucas s + catalan t = 815 := by
  refine ⟨811, 2, 0, by norm_num, by decide, ?_⟩
  rw [show lucas 2 = 3 by decide, show catalan 0 = 1 by rw [catalan_eq_centralBinom_div]; decide]
private theorem exists_816 (_h5 : 5 ≤ 816) :
    ∃ p s t : ℕ, p.Prime ∧ Odd p ∧ p + lucas s + catalan t = 816 := by
  refine ⟨811, 3, 0, by norm_num, by decide, ?_⟩
  rw [show lucas 3 = 4 by decide, show catalan 0 = 1 by rw [catalan_eq_centralBinom_div]; decide]
private theorem exists_817 (_h5 : 5 ≤ 817) :
    ∃ p s t : ℕ, p.Prime ∧ Odd p ∧ p + lucas s + catalan t = 817 := by
  refine ⟨809, 4, 0, by norm_num, by decide, ?_⟩
  rw [show lucas 4 = 7 by decide, show catalan 0 = 1 by rw [catalan_eq_centralBinom_div]; decide]
private theorem exists_818 (_h5 : 5 ≤ 818) :
    ∃ p s t : ℕ, p.Prime ∧ Odd p ∧ p + lucas s + catalan t = 818 := by
  refine ⟨809, 4, 2, by norm_num, by decide, ?_⟩
  rw [show lucas 4 = 7 by decide, show catalan 2 = 2 by rw [catalan_eq_centralBinom_div]; decide]
private theorem exists_819 (_h5 : 5 ≤ 819) :
    ∃ p s t : ℕ, p.Prime ∧ Odd p ∧ p + lucas s + catalan t = 819 := by
  refine ⟨811, 4, 0, by norm_num, by decide, ?_⟩
  rw [show lucas 4 = 7 by decide, show catalan 0 = 1 by rw [catalan_eq_centralBinom_div]; decide]
private theorem exists_820 (_h5 : 5 ≤ 820) :
    ∃ p s t : ℕ, p.Prime ∧ Odd p ∧ p + lucas s + catalan t = 820 := by
  refine ⟨743, 9, 0, by norm_num, by decide, ?_⟩
  rw [show lucas 9 = 76 by decide, show catalan 0 = 1 by rw [catalan_eq_centralBinom_div]; decide]
private theorem exists_821 (_h5 : 5 ≤ 821) :
    ∃ p s t : ℕ, p.Prime ∧ Odd p ∧ p + lucas s + catalan t = 821 := by
  refine ⟨809, 5, 0, by norm_num, by decide, ?_⟩
  rw [show lucas 5 = 11 by decide, show catalan 0 = 1 by rw [catalan_eq_centralBinom_div]; decide]
private theorem exists_822 (_h5 : 5 ≤ 822) :
    ∃ p s t : ℕ, p.Prime ∧ Odd p ∧ p + lucas s + catalan t = 822 := by
  refine ⟨499, 12, 0, by norm_num, by decide, ?_⟩
  rw [show lucas 12 = 322 by decide, show catalan 0 = 1 by rw [catalan_eq_centralBinom_div]; decide]
private theorem exists_823 (_h5 : 5 ≤ 823) :
    ∃ p s t : ℕ, p.Prime ∧ Odd p ∧ p + lucas s + catalan t = 823 := by
  refine ⟨821, 1, 0, by norm_num, by decide, ?_⟩
  rw [show lucas 1 = 1 by decide, show catalan 0 = 1 by rw [catalan_eq_centralBinom_div]; decide]
private theorem exists_824 (_h5 : 5 ≤ 824) :
    ∃ p s t : ℕ, p.Prime ∧ Odd p ∧ p + lucas s + catalan t = 824 := by
  refine ⟨821, 0, 0, by norm_num, by decide, ?_⟩
  rw [show lucas 0 = 2 by decide, show catalan 0 = 1 by rw [catalan_eq_centralBinom_div]; decide]
private theorem exists_825 (_h5 : 5 ≤ 825) :
    ∃ p s t : ℕ, p.Prime ∧ Odd p ∧ p + lucas s + catalan t = 825 := by
  refine ⟨823, 1, 0, by norm_num, by decide, ?_⟩
  rw [show lucas 1 = 1 by decide, show catalan 0 = 1 by rw [catalan_eq_centralBinom_div]; decide]
private theorem exists_826 (_h5 : 5 ≤ 826) :
    ∃ p s t : ℕ, p.Prime ∧ Odd p ∧ p + lucas s + catalan t = 826 := by
  refine ⟨823, 0, 0, by norm_num, by decide, ?_⟩
  rw [show lucas 0 = 2 by decide, show catalan 0 = 1 by rw [catalan_eq_centralBinom_div]; decide]
private theorem exists_827 (_h5 : 5 ≤ 827) :
    ∃ p s t : ℕ, p.Prime ∧ Odd p ∧ p + lucas s + catalan t = 827 := by
  refine ⟨823, 2, 0, by norm_num, by decide, ?_⟩
  rw [show lucas 2 = 3 by decide, show catalan 0 = 1 by rw [catalan_eq_centralBinom_div]; decide]
private theorem exists_828 (_h5 : 5 ≤ 828) :
    ∃ p s t : ℕ, p.Prime ∧ Odd p ∧ p + lucas s + catalan t = 828 := by
  refine ⟨823, 3, 0, by norm_num, by decide, ?_⟩
  rw [show lucas 3 = 4 by decide, show catalan 0 = 1 by rw [catalan_eq_centralBinom_div]; decide]
private theorem exists_829 (_h5 : 5 ≤ 829) :
    ∃ p s t : ℕ, p.Prime ∧ Odd p ∧ p + lucas s + catalan t = 829 := by
  refine ⟨827, 1, 0, by norm_num, by decide, ?_⟩
  rw [show lucas 1 = 1 by decide, show catalan 0 = 1 by rw [catalan_eq_centralBinom_div]; decide]
private theorem exists_830 (_h5 : 5 ≤ 830) :
    ∃ p s t : ℕ, p.Prime ∧ Odd p ∧ p + lucas s + catalan t = 830 := by
  refine ⟨827, 0, 0, by norm_num, by decide, ?_⟩
  rw [show lucas 0 = 2 by decide, show catalan 0 = 1 by rw [catalan_eq_centralBinom_div]; decide]
private theorem exists_831 (_h5 : 5 ≤ 831) :
    ∃ p s t : ℕ, p.Prime ∧ Odd p ∧ p + lucas s + catalan t = 831 := by
  refine ⟨829, 1, 0, by norm_num, by decide, ?_⟩
  rw [show lucas 1 = 1 by decide, show catalan 0 = 1 by rw [catalan_eq_centralBinom_div]; decide]
private theorem exists_832 (_h5 : 5 ≤ 832) :
    ∃ p s t : ℕ, p.Prime ∧ Odd p ∧ p + lucas s + catalan t = 832 := by
  refine ⟨829, 0, 0, by norm_num, by decide, ?_⟩
  rw [show lucas 0 = 2 by decide, show catalan 0 = 1 by rw [catalan_eq_centralBinom_div]; decide]
private theorem exists_833 (_h5 : 5 ≤ 833) :
    ∃ p s t : ℕ, p.Prime ∧ Odd p ∧ p + lucas s + catalan t = 833 := by
  refine ⟨829, 2, 0, by norm_num, by decide, ?_⟩
  rw [show lucas 2 = 3 by decide, show catalan 0 = 1 by rw [catalan_eq_centralBinom_div]; decide]
private theorem exists_834 (_h5 : 5 ≤ 834) :
    ∃ p s t : ℕ, p.Prime ∧ Odd p ∧ p + lucas s + catalan t = 834 := by
  refine ⟨829, 3, 0, by norm_num, by decide, ?_⟩
  rw [show lucas 3 = 4 by decide, show catalan 0 = 1 by rw [catalan_eq_centralBinom_div]; decide]
private theorem exists_835 (_h5 : 5 ≤ 835) :
    ∃ p s t : ℕ, p.Prime ∧ Odd p ∧ p + lucas s + catalan t = 835 := by
  refine ⟨827, 4, 0, by norm_num, by decide, ?_⟩
  rw [show lucas 4 = 7 by decide, show catalan 0 = 1 by rw [catalan_eq_centralBinom_div]; decide]
private theorem exists_836 (_h5 : 5 ≤ 836) :
    ∃ p s t : ℕ, p.Prime ∧ Odd p ∧ p + lucas s + catalan t = 836 := by
  refine ⟨827, 4, 2, by norm_num, by decide, ?_⟩
  rw [show lucas 4 = 7 by decide, show catalan 2 = 2 by rw [catalan_eq_centralBinom_div]; decide]
private theorem exists_837 (_h5 : 5 ≤ 837) :
    ∃ p s t : ℕ, p.Prime ∧ Odd p ∧ p + lucas s + catalan t = 837 := by
  refine ⟨829, 4, 0, by norm_num, by decide, ?_⟩
  rw [show lucas 4 = 7 by decide, show catalan 0 = 1 by rw [catalan_eq_centralBinom_div]; decide]
private theorem exists_838 (_h5 : 5 ≤ 838) :
    ∃ p s t : ℕ, p.Prime ∧ Odd p ∧ p + lucas s + catalan t = 838 := by
  refine ⟨761, 9, 0, by norm_num, by decide, ?_⟩
  rw [show lucas 9 = 76 by decide, show catalan 0 = 1 by rw [catalan_eq_centralBinom_div]; decide]
private theorem exists_839 (_h5 : 5 ≤ 839) :
    ∃ p s t : ℕ, p.Prime ∧ Odd p ∧ p + lucas s + catalan t = 839 := by
  refine ⟨827, 5, 0, by norm_num, by decide, ?_⟩
  rw [show lucas 5 = 11 by decide, show catalan 0 = 1 by rw [catalan_eq_centralBinom_div]; decide]
private theorem exists_840 (_h5 : 5 ≤ 840) :
    ∃ p s t : ℕ, p.Prime ∧ Odd p ∧ p + lucas s + catalan t = 840 := by
  refine ⟨821, 6, 0, by norm_num, by decide, ?_⟩
  rw [show lucas 6 = 18 by decide, show catalan 0 = 1 by rw [catalan_eq_centralBinom_div]; decide]
private theorem exists_841 (_h5 : 5 ≤ 841) :
    ∃ p s t : ℕ, p.Prime ∧ Odd p ∧ p + lucas s + catalan t = 841 := by
  refine ⟨839, 1, 0, by norm_num, by decide, ?_⟩
  rw [show lucas 1 = 1 by decide, show catalan 0 = 1 by rw [catalan_eq_centralBinom_div]; decide]
private theorem exists_842 (_h5 : 5 ≤ 842) :
    ∃ p s t : ℕ, p.Prime ∧ Odd p ∧ p + lucas s + catalan t = 842 := by
  refine ⟨839, 0, 0, by norm_num, by decide, ?_⟩
  rw [show lucas 0 = 2 by decide, show catalan 0 = 1 by rw [catalan_eq_centralBinom_div]; decide]
private theorem exists_843 (_h5 : 5 ≤ 843) :
    ∃ p s t : ℕ, p.Prime ∧ Odd p ∧ p + lucas s + catalan t = 843 := by
  refine ⟨839, 2, 0, by norm_num, by decide, ?_⟩
  rw [show lucas 2 = 3 by decide, show catalan 0 = 1 by rw [catalan_eq_centralBinom_div]; decide]
private theorem exists_844 (_h5 : 5 ≤ 844) :
    ∃ p s t : ℕ, p.Prime ∧ Odd p ∧ p + lucas s + catalan t = 844 := by
  refine ⟨839, 3, 0, by norm_num, by decide, ?_⟩
  rw [show lucas 3 = 4 by decide, show catalan 0 = 1 by rw [catalan_eq_centralBinom_div]; decide]
private theorem exists_845 (_h5 : 5 ≤ 845) :
    ∃ p s t : ℕ, p.Prime ∧ Odd p ∧ p + lucas s + catalan t = 845 := by
  refine ⟨797, 8, 0, by norm_num, by decide, ?_⟩
  rw [show lucas 8 = 47 by decide, show catalan 0 = 1 by rw [catalan_eq_centralBinom_div]; decide]
private theorem exists_846 (_h5 : 5 ≤ 846) :
    ∃ p s t : ℕ, p.Prime ∧ Odd p ∧ p + lucas s + catalan t = 846 := by
  refine ⟨827, 6, 0, by norm_num, by decide, ?_⟩
  rw [show lucas 6 = 18 by decide, show catalan 0 = 1 by rw [catalan_eq_centralBinom_div]; decide]
private theorem exists_847 (_h5 : 5 ≤ 847) :
    ∃ p s t : ℕ, p.Prime ∧ Odd p ∧ p + lucas s + catalan t = 847 := by
  refine ⟨839, 4, 0, by norm_num, by decide, ?_⟩
  rw [show lucas 4 = 7 by decide, show catalan 0 = 1 by rw [catalan_eq_centralBinom_div]; decide]
private theorem exists_848 (_h5 : 5 ≤ 848) :
    ∃ p s t : ℕ, p.Prime ∧ Odd p ∧ p + lucas s + catalan t = 848 := by
  refine ⟨829, 6, 0, by norm_num, by decide, ?_⟩
  rw [show lucas 6 = 18 by decide, show catalan 0 = 1 by rw [catalan_eq_centralBinom_div]; decide]
private theorem exists_849 (_h5 : 5 ≤ 849) :
    ∃ p s t : ℕ, p.Prime ∧ Odd p ∧ p + lucas s + catalan t = 849 := by
  refine ⟨5, 14, 0, by norm_num, by decide, ?_⟩
  rw [show lucas 14 = 843 by decide, show catalan 0 = 1 by rw [catalan_eq_centralBinom_div]; decide]
private theorem exists_850 (_h5 : 5 ≤ 850) :
    ∃ p s t : ℕ, p.Prime ∧ Odd p ∧ p + lucas s + catalan t = 850 := by
  refine ⟨773, 9, 0, by norm_num, by decide, ?_⟩
  rw [show lucas 9 = 76 by decide, show catalan 0 = 1 by rw [catalan_eq_centralBinom_div]; decide]
private theorem exists_851 (_h5 : 5 ≤ 851) :
    ∃ p s t : ℕ, p.Prime ∧ Odd p ∧ p + lucas s + catalan t = 851 := by
  refine ⟨839, 5, 0, by norm_num, by decide, ?_⟩
  rw [show lucas 5 = 11 by decide, show catalan 0 = 1 by rw [catalan_eq_centralBinom_div]; decide]
private theorem exists_852 (_h5 : 5 ≤ 852) :
    ∃ p s t : ℕ, p.Prime ∧ Odd p ∧ p + lucas s + catalan t = 852 := by
  refine ⟨839, 5, 2, by norm_num, by decide, ?_⟩
  rw [show lucas 5 = 11 by decide, show catalan 2 = 2 by rw [catalan_eq_centralBinom_div]; decide]
private theorem exists_853 (_h5 : 5 ≤ 853) :
    ∃ p s t : ℕ, p.Prime ∧ Odd p ∧ p + lucas s + catalan t = 853 := by
  refine ⟨823, 7, 0, by norm_num, by decide, ?_⟩
  rw [show lucas 7 = 29 by decide, show catalan 0 = 1 by rw [catalan_eq_centralBinom_div]; decide]
private theorem exists_854 (_h5 : 5 ≤ 854) :
    ∃ p s t : ℕ, p.Prime ∧ Odd p ∧ p + lucas s + catalan t = 854 := by
  refine ⟨823, 7, 2, by norm_num, by decide, ?_⟩
  rw [show lucas 7 = 29 by decide, show catalan 2 = 2 by rw [catalan_eq_centralBinom_div]; decide]
private theorem exists_855 (_h5 : 5 ≤ 855) :
    ∃ p s t : ℕ, p.Prime ∧ Odd p ∧ p + lucas s + catalan t = 855 := by
  refine ⟨853, 1, 0, by norm_num, by decide, ?_⟩
  rw [show lucas 1 = 1 by decide, show catalan 0 = 1 by rw [catalan_eq_centralBinom_div]; decide]
private theorem exists_856 (_h5 : 5 ≤ 856) :
    ∃ p s t : ℕ, p.Prime ∧ Odd p ∧ p + lucas s + catalan t = 856 := by
  refine ⟨853, 0, 0, by norm_num, by decide, ?_⟩
  rw [show lucas 0 = 2 by decide, show catalan 0 = 1 by rw [catalan_eq_centralBinom_div]; decide]
private theorem exists_857 (_h5 : 5 ≤ 857) :
    ∃ p s t : ℕ, p.Prime ∧ Odd p ∧ p + lucas s + catalan t = 857 := by
  refine ⟨853, 2, 0, by norm_num, by decide, ?_⟩
  rw [show lucas 2 = 3 by decide, show catalan 0 = 1 by rw [catalan_eq_centralBinom_div]; decide]
private theorem exists_858 (_h5 : 5 ≤ 858) :
    ∃ p s t : ℕ, p.Prime ∧ Odd p ∧ p + lucas s + catalan t = 858 := by
  refine ⟨853, 3, 0, by norm_num, by decide, ?_⟩
  rw [show lucas 3 = 4 by decide, show catalan 0 = 1 by rw [catalan_eq_centralBinom_div]; decide]
private theorem exists_859 (_h5 : 5 ≤ 859) :
    ∃ p s t : ℕ, p.Prime ∧ Odd p ∧ p + lucas s + catalan t = 859 := by
  refine ⟨857, 1, 0, by norm_num, by decide, ?_⟩
  rw [show lucas 1 = 1 by decide, show catalan 0 = 1 by rw [catalan_eq_centralBinom_div]; decide]
private theorem exists_860 (_h5 : 5 ≤ 860) :
    ∃ p s t : ℕ, p.Prime ∧ Odd p ∧ p + lucas s + catalan t = 860 := by
  refine ⟨857, 0, 0, by norm_num, by decide, ?_⟩
  rw [show lucas 0 = 2 by decide, show catalan 0 = 1 by rw [catalan_eq_centralBinom_div]; decide]
private theorem exists_861 (_h5 : 5 ≤ 861) :
    ∃ p s t : ℕ, p.Prime ∧ Odd p ∧ p + lucas s + catalan t = 861 := by
  refine ⟨859, 1, 0, by norm_num, by decide, ?_⟩
  rw [show lucas 1 = 1 by decide, show catalan 0 = 1 by rw [catalan_eq_centralBinom_div]; decide]
private theorem exists_862 (_h5 : 5 ≤ 862) :
    ∃ p s t : ℕ, p.Prime ∧ Odd p ∧ p + lucas s + catalan t = 862 := by
  refine ⟨859, 0, 0, by norm_num, by decide, ?_⟩
  rw [show lucas 0 = 2 by decide, show catalan 0 = 1 by rw [catalan_eq_centralBinom_div]; decide]
private theorem exists_863 (_h5 : 5 ≤ 863) :
    ∃ p s t : ℕ, p.Prime ∧ Odd p ∧ p + lucas s + catalan t = 863 := by
  refine ⟨859, 2, 0, by norm_num, by decide, ?_⟩
  rw [show lucas 2 = 3 by decide, show catalan 0 = 1 by rw [catalan_eq_centralBinom_div]; decide]
private theorem exists_864 (_h5 : 5 ≤ 864) :
    ∃ p s t : ℕ, p.Prime ∧ Odd p ∧ p + lucas s + catalan t = 864 := by
  refine ⟨859, 3, 0, by norm_num, by decide, ?_⟩
  rw [show lucas 3 = 4 by decide, show catalan 0 = 1 by rw [catalan_eq_centralBinom_div]; decide]
private theorem exists_865 (_h5 : 5 ≤ 865) :
    ∃ p s t : ℕ, p.Prime ∧ Odd p ∧ p + lucas s + catalan t = 865 := by
  refine ⟨863, 1, 0, by norm_num, by decide, ?_⟩
  rw [show lucas 1 = 1 by decide, show catalan 0 = 1 by rw [catalan_eq_centralBinom_div]; decide]
private theorem exists_866 (_h5 : 5 ≤ 866) :
    ∃ p s t : ℕ, p.Prime ∧ Odd p ∧ p + lucas s + catalan t = 866 := by
  refine ⟨863, 0, 0, by norm_num, by decide, ?_⟩
  rw [show lucas 0 = 2 by decide, show catalan 0 = 1 by rw [catalan_eq_centralBinom_div]; decide]
private theorem exists_867 (_h5 : 5 ≤ 867) :
    ∃ p s t : ℕ, p.Prime ∧ Odd p ∧ p + lucas s + catalan t = 867 := by
  refine ⟨863, 2, 0, by norm_num, by decide, ?_⟩
  rw [show lucas 2 = 3 by decide, show catalan 0 = 1 by rw [catalan_eq_centralBinom_div]; decide]
private theorem exists_868 (_h5 : 5 ≤ 868) :
    ∃ p s t : ℕ, p.Prime ∧ Odd p ∧ p + lucas s + catalan t = 868 := by
  refine ⟨863, 3, 0, by norm_num, by decide, ?_⟩
  rw [show lucas 3 = 4 by decide, show catalan 0 = 1 by rw [catalan_eq_centralBinom_div]; decide]
private theorem exists_869 (_h5 : 5 ≤ 869) :
    ∃ p s t : ℕ, p.Prime ∧ Odd p ∧ p + lucas s + catalan t = 869 := by
  refine ⟨857, 5, 0, by norm_num, by decide, ?_⟩
  rw [show lucas 5 = 11 by decide, show catalan 0 = 1 by rw [catalan_eq_centralBinom_div]; decide]
private theorem exists_870 (_h5 : 5 ≤ 870) :
    ∃ p s t : ℕ, p.Prime ∧ Odd p ∧ p + lucas s + catalan t = 870 := by
  refine ⟨547, 12, 0, by norm_num, by decide, ?_⟩
  rw [show lucas 12 = 322 by decide, show catalan 0 = 1 by rw [catalan_eq_centralBinom_div]; decide]
private theorem exists_871 (_h5 : 5 ≤ 871) :
    ∃ p s t : ℕ, p.Prime ∧ Odd p ∧ p + lucas s + catalan t = 871 := by
  refine ⟨863, 4, 0, by norm_num, by decide, ?_⟩
  rw [show lucas 4 = 7 by decide, show catalan 0 = 1 by rw [catalan_eq_centralBinom_div]; decide]
private theorem exists_872 (_h5 : 5 ≤ 872) :
    ∃ p s t : ℕ, p.Prime ∧ Odd p ∧ p + lucas s + catalan t = 872 := by
  refine ⟨853, 6, 0, by norm_num, by decide, ?_⟩
  rw [show lucas 6 = 18 by decide, show catalan 0 = 1 by rw [catalan_eq_centralBinom_div]; decide]
private theorem exists_873 (_h5 : 5 ≤ 873) :
    ∃ p s t : ℕ, p.Prime ∧ Odd p ∧ p + lucas s + catalan t = 873 := by
  refine ⟨673, 11, 0, by norm_num, by decide, ?_⟩
  rw [show lucas 11 = 199 by decide, show catalan 0 = 1 by rw [catalan_eq_centralBinom_div]; decide]
private theorem exists_874 (_h5 : 5 ≤ 874) :
    ∃ p s t : ℕ, p.Prime ∧ Odd p ∧ p + lucas s + catalan t = 874 := by
  refine ⟨797, 9, 0, by norm_num, by decide, ?_⟩
  rw [show lucas 9 = 76 by decide, show catalan 0 = 1 by rw [catalan_eq_centralBinom_div]; decide]
private theorem exists_875 (_h5 : 5 ≤ 875) :
    ∃ p s t : ℕ, p.Prime ∧ Odd p ∧ p + lucas s + catalan t = 875 := by
  refine ⟨863, 5, 0, by norm_num, by decide, ?_⟩
  rw [show lucas 5 = 11 by decide, show catalan 0 = 1 by rw [catalan_eq_centralBinom_div]; decide]
private theorem exists_876 (_h5 : 5 ≤ 876) :
    ∃ p s t : ℕ, p.Prime ∧ Odd p ∧ p + lucas s + catalan t = 876 := by
  refine ⟨857, 6, 0, by norm_num, by decide, ?_⟩
  rw [show lucas 6 = 18 by decide, show catalan 0 = 1 by rw [catalan_eq_centralBinom_div]; decide]
private theorem exists_877 (_h5 : 5 ≤ 877) :
    ∃ p s t : ℕ, p.Prime ∧ Odd p ∧ p + lucas s + catalan t = 877 := by
  refine ⟨829, 8, 0, by norm_num, by decide, ?_⟩
  rw [show lucas 8 = 47 by decide, show catalan 0 = 1 by rw [catalan_eq_centralBinom_div]; decide]
private theorem exists_878 (_h5 : 5 ≤ 878) :
    ∃ p s t : ℕ, p.Prime ∧ Odd p ∧ p + lucas s + catalan t = 878 := by
  refine ⟨859, 6, 0, by norm_num, by decide, ?_⟩
  rw [show lucas 6 = 18 by decide, show catalan 0 = 1 by rw [catalan_eq_centralBinom_div]; decide]
private theorem exists_879 (_h5 : 5 ≤ 879) :
    ∃ p s t : ℕ, p.Prime ∧ Odd p ∧ p + lucas s + catalan t = 879 := by
  refine ⟨877, 1, 0, by norm_num, by decide, ?_⟩
  rw [show lucas 1 = 1 by decide, show catalan 0 = 1 by rw [catalan_eq_centralBinom_div]; decide]
private theorem exists_880 (_h5 : 5 ≤ 880) :
    ∃ p s t : ℕ, p.Prime ∧ Odd p ∧ p + lucas s + catalan t = 880 := by
  refine ⟨877, 0, 0, by norm_num, by decide, ?_⟩
  rw [show lucas 0 = 2 by decide, show catalan 0 = 1 by rw [catalan_eq_centralBinom_div]; decide]
private theorem exists_881 (_h5 : 5 ≤ 881) :
    ∃ p s t : ℕ, p.Prime ∧ Odd p ∧ p + lucas s + catalan t = 881 := by
  refine ⟨877, 2, 0, by norm_num, by decide, ?_⟩
  rw [show lucas 2 = 3 by decide, show catalan 0 = 1 by rw [catalan_eq_centralBinom_div]; decide]
private theorem exists_882 (_h5 : 5 ≤ 882) :
    ∃ p s t : ℕ, p.Prime ∧ Odd p ∧ p + lucas s + catalan t = 882 := by
  refine ⟨877, 3, 0, by norm_num, by decide, ?_⟩
  rw [show lucas 3 = 4 by decide, show catalan 0 = 1 by rw [catalan_eq_centralBinom_div]; decide]
private theorem exists_883 (_h5 : 5 ≤ 883) :
    ∃ p s t : ℕ, p.Prime ∧ Odd p ∧ p + lucas s + catalan t = 883 := by
  refine ⟨881, 1, 0, by norm_num, by decide, ?_⟩
  rw [show lucas 1 = 1 by decide, show catalan 0 = 1 by rw [catalan_eq_centralBinom_div]; decide]
private theorem exists_884 (_h5 : 5 ≤ 884) :
    ∃ p s t : ℕ, p.Prime ∧ Odd p ∧ p + lucas s + catalan t = 884 := by
  refine ⟨881, 0, 0, by norm_num, by decide, ?_⟩
  rw [show lucas 0 = 2 by decide, show catalan 0 = 1 by rw [catalan_eq_centralBinom_div]; decide]
private theorem exists_885 (_h5 : 5 ≤ 885) :
    ∃ p s t : ℕ, p.Prime ∧ Odd p ∧ p + lucas s + catalan t = 885 := by
  refine ⟨883, 1, 0, by norm_num, by decide, ?_⟩
  rw [show lucas 1 = 1 by decide, show catalan 0 = 1 by rw [catalan_eq_centralBinom_div]; decide]
private theorem exists_886 (_h5 : 5 ≤ 886) :
    ∃ p s t : ℕ, p.Prime ∧ Odd p ∧ p + lucas s + catalan t = 886 := by
  refine ⟨883, 0, 0, by norm_num, by decide, ?_⟩
  rw [show lucas 0 = 2 by decide, show catalan 0 = 1 by rw [catalan_eq_centralBinom_div]; decide]
private theorem exists_887 (_h5 : 5 ≤ 887) :
    ∃ p s t : ℕ, p.Prime ∧ Odd p ∧ p + lucas s + catalan t = 887 := by
  refine ⟨883, 2, 0, by norm_num, by decide, ?_⟩
  rw [show lucas 2 = 3 by decide, show catalan 0 = 1 by rw [catalan_eq_centralBinom_div]; decide]
private theorem exists_888 (_h5 : 5 ≤ 888) :
    ∃ p s t : ℕ, p.Prime ∧ Odd p ∧ p + lucas s + catalan t = 888 := by
  refine ⟨883, 3, 0, by norm_num, by decide, ?_⟩
  rw [show lucas 3 = 4 by decide, show catalan 0 = 1 by rw [catalan_eq_centralBinom_div]; decide]
private theorem exists_889 (_h5 : 5 ≤ 889) :
    ∃ p s t : ℕ, p.Prime ∧ Odd p ∧ p + lucas s + catalan t = 889 := by
  refine ⟨887, 1, 0, by norm_num, by decide, ?_⟩
  rw [show lucas 1 = 1 by decide, show catalan 0 = 1 by rw [catalan_eq_centralBinom_div]; decide]
private theorem exists_890 (_h5 : 5 ≤ 890) :
    ∃ p s t : ℕ, p.Prime ∧ Odd p ∧ p + lucas s + catalan t = 890 := by
  refine ⟨887, 0, 0, by norm_num, by decide, ?_⟩
  rw [show lucas 0 = 2 by decide, show catalan 0 = 1 by rw [catalan_eq_centralBinom_div]; decide]
private theorem exists_891 (_h5 : 5 ≤ 891) :
    ∃ p s t : ℕ, p.Prime ∧ Odd p ∧ p + lucas s + catalan t = 891 := by
  refine ⟨887, 2, 0, by norm_num, by decide, ?_⟩
  rw [show lucas 2 = 3 by decide, show catalan 0 = 1 by rw [catalan_eq_centralBinom_div]; decide]
private theorem exists_892 (_h5 : 5 ≤ 892) :
    ∃ p s t : ℕ, p.Prime ∧ Odd p ∧ p + lucas s + catalan t = 892 := by
  refine ⟨887, 3, 0, by norm_num, by decide, ?_⟩
  rw [show lucas 3 = 4 by decide, show catalan 0 = 1 by rw [catalan_eq_centralBinom_div]; decide]
private theorem exists_893 (_h5 : 5 ≤ 893) :
    ∃ p s t : ℕ, p.Prime ∧ Odd p ∧ p + lucas s + catalan t = 893 := by
  refine ⟨881, 5, 0, by norm_num, by decide, ?_⟩
  rw [show lucas 5 = 11 by decide, show catalan 0 = 1 by rw [catalan_eq_centralBinom_div]; decide]
private theorem exists_894 (_h5 : 5 ≤ 894) :
    ∃ p s t : ℕ, p.Prime ∧ Odd p ∧ p + lucas s + catalan t = 894 := by
  refine ⟨571, 12, 0, by norm_num, by decide, ?_⟩
  rw [show lucas 12 = 322 by decide, show catalan 0 = 1 by rw [catalan_eq_centralBinom_div]; decide]
private theorem exists_895 (_h5 : 5 ≤ 895) :
    ∃ p s t : ℕ, p.Prime ∧ Odd p ∧ p + lucas s + catalan t = 895 := by
  refine ⟨887, 4, 0, by norm_num, by decide, ?_⟩
  rw [show lucas 4 = 7 by decide, show catalan 0 = 1 by rw [catalan_eq_centralBinom_div]; decide]
private theorem exists_896 (_h5 : 5 ≤ 896) :
    ∃ p s t : ℕ, p.Prime ∧ Odd p ∧ p + lucas s + catalan t = 896 := by
  refine ⟨877, 6, 0, by norm_num, by decide, ?_⟩
  rw [show lucas 6 = 18 by decide, show catalan 0 = 1 by rw [catalan_eq_centralBinom_div]; decide]
private theorem exists_897 (_h5 : 5 ≤ 897) :
    ∃ p s t : ℕ, p.Prime ∧ Odd p ∧ p + lucas s + catalan t = 897 := by
  refine ⟨773, 10, 0, by norm_num, by decide, ?_⟩
  rw [show lucas 10 = 123 by decide, show catalan 0 = 1 by rw [catalan_eq_centralBinom_div]; decide]
private theorem exists_898 (_h5 : 5 ≤ 898) :
    ∃ p s t : ℕ, p.Prime ∧ Odd p ∧ p + lucas s + catalan t = 898 := by
  refine ⟨821, 9, 0, by norm_num, by decide, ?_⟩
  rw [show lucas 9 = 76 by decide, show catalan 0 = 1 by rw [catalan_eq_centralBinom_div]; decide]
private theorem exists_899 (_h5 : 5 ≤ 899) :
    ∃ p s t : ℕ, p.Prime ∧ Odd p ∧ p + lucas s + catalan t = 899 := by
  refine ⟨887, 5, 0, by norm_num, by decide, ?_⟩
  rw [show lucas 5 = 11 by decide, show catalan 0 = 1 by rw [catalan_eq_centralBinom_div]; decide]
private theorem exists_900 (_h5 : 5 ≤ 900) :
    ∃ p s t : ℕ, p.Prime ∧ Odd p ∧ p + lucas s + catalan t = 900 := by
  refine ⟨881, 6, 0, by norm_num, by decide, ?_⟩
  rw [show lucas 6 = 18 by decide, show catalan 0 = 1 by rw [catalan_eq_centralBinom_div]; decide]

private theorem block_751_775 (n : ℕ) (hlo : 751 ≤ n) (hhi : n ≤ 775) (h0 : 5 ≤ n) :
    ∃ p s t : ℕ, p.Prime ∧ Odd p ∧ p + lucas s + catalan t = n := by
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
private theorem block_776_800 (n : ℕ) (hlo : 776 ≤ n) (hhi : n ≤ 800) (h0 : 5 ≤ n) :
    ∃ p s t : ℕ, p.Prime ∧ Odd p ∧ p + lucas s + catalan t = n := by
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
private theorem block_801_825 (n : ℕ) (hlo : 801 ≤ n) (hhi : n ≤ 825) (h0 : 5 ≤ n) :
    ∃ p s t : ℕ, p.Prime ∧ Odd p ∧ p + lucas s + catalan t = n := by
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
private theorem block_826_850 (n : ℕ) (hlo : 826 ≤ n) (hhi : n ≤ 850) (h0 : 5 ≤ n) :
    ∃ p s t : ℕ, p.Prime ∧ Odd p ∧ p + lucas s + catalan t = n := by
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
private theorem block_851_875 (n : ℕ) (hlo : 851 ≤ n) (hhi : n ≤ 875) (h0 : 5 ≤ n) :
    ∃ p s t : ℕ, p.Prime ∧ Odd p ∧ p + lucas s + catalan t = n := by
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
private theorem block_876_900 (n : ℕ) (hlo : 876 ≤ n) (hhi : n ≤ 900) (h0 : 5 ≤ n) :
    ∃ p s t : ℕ, p.Prime ∧ Odd p ∧ p + lucas s + catalan t = n := by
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

private theorem of_range (n : ℕ) (hlo : 751 ≤ n) (hN : n ≤ 900) (h0 : 5 ≤ n) :
    ∃ p s t : ℕ, p.Prime ∧ Odd p ∧ p + lucas s + catalan t = n := by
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

def H1 : Prop := ∀ n : ℕ, 750 < n → n ≤ 900 → 5 ≤ n → ∃ p s t : ℕ, p.Prime ∧ Odd p ∧ p + lucas s + catalan t = n

def H2 : Prop := ∀ n : ℕ, 900 < n → 5 ≤ n → ∃ p s t : ℕ, p.Prime ∧ Odd p ∧ p + lucas s + catalan t = n

theorem H1_holds : H1 := by
  intro n hlo hhi h0
  have hl : 751 ≤ n := by omega
  exact of_range n hl hhi h0

theorem main : H1 → H2 → OMA.R_oeis_a154940_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 n hlo a0
  by_cases hle : n ≤ 900
  · exact h1 n hlo hle a0
  · exact h2 n (by omega) a0

end OMA.R_oeis_a154940_R1_H2_R1_H2_R1_H2_R1_H2_R1

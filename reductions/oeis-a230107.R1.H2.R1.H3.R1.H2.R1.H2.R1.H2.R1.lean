import OMAReductions.R_oeis_a230107_R1_H2_R1_H3_R1_H2_R1_H2_R1
import Mathlib

/-! Threshold split for H2 of oeis-a230107.R1.H2.R1.H3.R1.H2.R1.H2.R1 at n = 900 (cases in [751, 900]). -/

namespace OMA.R_oeis_a230107_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1

open OMA.S_oeis_a230107

private lemma step_trans {k1 k2 x y z : ℕ} (h1 : step^[k1] x = y) (h2 : step^[k2] y = z) :
    step^[k1 + k2] x = z := by
  rw [add_comm, Function.iterate_add_apply, h1, h2]

private theorem exists_751 (h3 : 300 < 751) (hr : 751 % 9 = 6) (hs : ∀ y : ℕ, step y ≠ 751) :
    ∃ m : ℕ, 0 < m ∧ m < 751 ∧ 3 ∣ m ∧ ¬ 9 ∣ m ∧ ∃ i j : ℕ, step^[i] 751 = step^[j] m :=
  absurd hr (by decide)
private theorem exists_752 (h3 : 300 < 752) (hr : 752 % 9 = 6) (hs : ∀ y : ℕ, step y ≠ 752) :
    ∃ m : ℕ, 0 < m ∧ m < 752 ∧ 3 ∣ m ∧ ¬ 9 ∣ m ∧ ∃ i j : ℕ, step^[i] 752 = step^[j] m :=
  absurd hr (by decide)
private theorem exists_753 (h3 : 300 < 753) (hr : 753 % 9 = 6) (hs : ∀ y : ℕ, step y ≠ 753) :
    ∃ m : ℕ, 0 < m ∧ m < 753 ∧ 3 ∣ m ∧ ¬ 9 ∣ m ∧ ∃ i j : ℕ, step^[i] 753 = step^[j] m :=
  by exact absurd (show step 741 = 753 by decide) (hs 741)
private theorem exists_754 (h3 : 300 < 754) (hr : 754 % 9 = 6) (hs : ∀ y : ℕ, step y ≠ 754) :
    ∃ m : ℕ, 0 < m ∧ m < 754 ∧ 3 ∣ m ∧ ¬ 9 ∣ m ∧ ∃ i j : ℕ, step^[i] 754 = step^[j] m :=
  absurd hr (by decide)
private theorem exists_755 (h3 : 300 < 755) (hr : 755 % 9 = 6) (hs : ∀ y : ℕ, step y ≠ 755) :
    ∃ m : ℕ, 0 < m ∧ m < 755 ∧ 3 ∣ m ∧ ¬ 9 ∣ m ∧ ∃ i j : ℕ, step^[i] 755 = step^[j] m :=
  absurd hr (by decide)
private theorem exists_756 (h3 : 300 < 756) (hr : 756 % 9 = 6) (hs : ∀ y : ℕ, step y ≠ 756) :
    ∃ m : ℕ, 0 < m ∧ m < 756 ∧ 3 ∣ m ∧ ¬ 9 ∣ m ∧ ∃ i j : ℕ, step^[i] 756 = step^[j] m :=
  absurd hr (by decide)
private theorem exists_757 (h3 : 300 < 757) (hr : 757 % 9 = 6) (hs : ∀ y : ℕ, step y ≠ 757) :
    ∃ m : ℕ, 0 < m ∧ m < 757 ∧ 3 ∣ m ∧ ¬ 9 ∣ m ∧ ∃ i j : ℕ, step^[i] 757 = step^[j] m :=
  absurd hr (by decide)
private theorem exists_758 (h3 : 300 < 758) (hr : 758 % 9 = 6) (hs : ∀ y : ℕ, step y ≠ 758) :
    ∃ m : ℕ, 0 < m ∧ m < 758 ∧ 3 ∣ m ∧ ¬ 9 ∣ m ∧ ∃ i j : ℕ, step^[i] 758 = step^[j] m :=
  absurd hr (by decide)
private theorem exists_759 (h3 : 300 < 759) (hr : 759 % 9 = 6) (hs : ∀ y : ℕ, step y ≠ 759) :
    ∃ m : ℕ, 0 < m ∧ m < 759 ∧ 3 ∣ m ∧ ¬ 9 ∣ m ∧ ∃ i j : ℕ, step^[i] 759 = step^[j] m :=
  absurd hr (by decide)
private theorem exists_760 (h3 : 300 < 760) (hr : 760 % 9 = 6) (hs : ∀ y : ℕ, step y ≠ 760) :
    ∃ m : ℕ, 0 < m ∧ m < 760 ∧ 3 ∣ m ∧ ¬ 9 ∣ m ∧ ∃ i j : ℕ, step^[i] 760 = step^[j] m :=
  absurd hr (by decide)
private theorem exists_761 (h3 : 300 < 761) (hr : 761 % 9 = 6) (hs : ∀ y : ℕ, step y ≠ 761) :
    ∃ m : ℕ, 0 < m ∧ m < 761 ∧ 3 ∣ m ∧ ¬ 9 ∣ m ∧ ∃ i j : ℕ, step^[i] 761 = step^[j] m :=
  absurd hr (by decide)
private theorem exists_762 (h3 : 300 < 762) (hr : 762 % 9 = 6) (hs : ∀ y : ℕ, step y ≠ 762) :
    ∃ m : ℕ, 0 < m ∧ m < 762 ∧ 3 ∣ m ∧ ¬ 9 ∣ m ∧ ∃ i j : ℕ, step^[i] 762 = step^[j] m :=
  by exact absurd (show step 750 = 762 by decide) (hs 750)
private theorem exists_763 (h3 : 300 < 763) (hr : 763 % 9 = 6) (hs : ∀ y : ℕ, step y ≠ 763) :
    ∃ m : ℕ, 0 < m ∧ m < 763 ∧ 3 ∣ m ∧ ¬ 9 ∣ m ∧ ∃ i j : ℕ, step^[i] 763 = step^[j] m :=
  absurd hr (by decide)
private theorem exists_764 (h3 : 300 < 764) (hr : 764 % 9 = 6) (hs : ∀ y : ℕ, step y ≠ 764) :
    ∃ m : ℕ, 0 < m ∧ m < 764 ∧ 3 ∣ m ∧ ¬ 9 ∣ m ∧ ∃ i j : ℕ, step^[i] 764 = step^[j] m :=
  absurd hr (by decide)
private theorem exists_765 (h3 : 300 < 765) (hr : 765 % 9 = 6) (hs : ∀ y : ℕ, step y ≠ 765) :
    ∃ m : ℕ, 0 < m ∧ m < 765 ∧ 3 ∣ m ∧ ¬ 9 ∣ m ∧ ∃ i j : ℕ, step^[i] 765 = step^[j] m :=
  absurd hr (by decide)
private theorem exists_766 (h3 : 300 < 766) (hr : 766 % 9 = 6) (hs : ∀ y : ℕ, step y ≠ 766) :
    ∃ m : ℕ, 0 < m ∧ m < 766 ∧ 3 ∣ m ∧ ¬ 9 ∣ m ∧ ∃ i j : ℕ, step^[i] 766 = step^[j] m :=
  absurd hr (by decide)
private theorem exists_767 (h3 : 300 < 767) (hr : 767 % 9 = 6) (hs : ∀ y : ℕ, step y ≠ 767) :
    ∃ m : ℕ, 0 < m ∧ m < 767 ∧ 3 ∣ m ∧ ¬ 9 ∣ m ∧ ∃ i j : ℕ, step^[i] 767 = step^[j] m :=
  absurd hr (by decide)
private theorem exists_768 (h3 : 300 < 768) (hr : 768 % 9 = 6) (hs : ∀ y : ℕ, step y ≠ 768) :
    ∃ m : ℕ, 0 < m ∧ m < 768 ∧ 3 ∣ m ∧ ¬ 9 ∣ m ∧ ∃ i j : ℕ, step^[i] 768 = step^[j] m :=
  absurd hr (by decide)
private theorem exists_769 (h3 : 300 < 769) (hr : 769 % 9 = 6) (hs : ∀ y : ℕ, step y ≠ 769) :
    ∃ m : ℕ, 0 < m ∧ m < 769 ∧ 3 ∣ m ∧ ¬ 9 ∣ m ∧ ∃ i j : ℕ, step^[i] 769 = step^[j] m :=
  absurd hr (by decide)
private theorem exists_770 (h3 : 300 < 770) (hr : 770 % 9 = 6) (hs : ∀ y : ℕ, step y ≠ 770) :
    ∃ m : ℕ, 0 < m ∧ m < 770 ∧ 3 ∣ m ∧ ¬ 9 ∣ m ∧ ∃ i j : ℕ, step^[i] 770 = step^[j] m :=
  absurd hr (by decide)
private theorem exists_771 (h3 : 300 < 771) (hr : 771 % 9 = 6) (hs : ∀ y : ℕ, step y ≠ 771) :
    ∃ m : ℕ, 0 < m ∧ m < 771 ∧ 3 ∣ m ∧ ¬ 9 ∣ m ∧ ∃ i j : ℕ, step^[i] 771 = step^[j] m :=
  by
  refine ⟨3, by norm_num, by norm_num, by norm_num, by norm_num, 3, 72, ?_⟩
  exact ((by decide : step^[3] 771 = 822)).trans ((step_trans (step_trans (step_trans (by decide : step^[15] 3 = 114) (by decide : step^[15] 114 = 237)) (step_trans (by decide : step^[15] 237 = 420) (by decide : step^[15] 420 = 624))) (by decide : step^[12] 624 = 822))).symm
private theorem exists_772 (h3 : 300 < 772) (hr : 772 % 9 = 6) (hs : ∀ y : ℕ, step y ≠ 772) :
    ∃ m : ℕ, 0 < m ∧ m < 772 ∧ 3 ∣ m ∧ ¬ 9 ∣ m ∧ ∃ i j : ℕ, step^[i] 772 = step^[j] m :=
  absurd hr (by decide)
private theorem exists_773 (h3 : 300 < 773) (hr : 773 % 9 = 6) (hs : ∀ y : ℕ, step y ≠ 773) :
    ∃ m : ℕ, 0 < m ∧ m < 773 ∧ 3 ∣ m ∧ ¬ 9 ∣ m ∧ ∃ i j : ℕ, step^[i] 773 = step^[j] m :=
  absurd hr (by decide)
private theorem exists_774 (h3 : 300 < 774) (hr : 774 % 9 = 6) (hs : ∀ y : ℕ, step y ≠ 774) :
    ∃ m : ℕ, 0 < m ∧ m < 774 ∧ 3 ∣ m ∧ ¬ 9 ∣ m ∧ ∃ i j : ℕ, step^[i] 774 = step^[j] m :=
  absurd hr (by decide)
private theorem exists_775 (h3 : 300 < 775) (hr : 775 % 9 = 6) (hs : ∀ y : ℕ, step y ≠ 775) :
    ∃ m : ℕ, 0 < m ∧ m < 775 ∧ 3 ∣ m ∧ ¬ 9 ∣ m ∧ ∃ i j : ℕ, step^[i] 775 = step^[j] m :=
  absurd hr (by decide)
private theorem exists_776 (h3 : 300 < 776) (hr : 776 % 9 = 6) (hs : ∀ y : ℕ, step y ≠ 776) :
    ∃ m : ℕ, 0 < m ∧ m < 776 ∧ 3 ∣ m ∧ ¬ 9 ∣ m ∧ ∃ i j : ℕ, step^[i] 776 = step^[j] m :=
  absurd hr (by decide)
private theorem exists_777 (h3 : 300 < 777) (hr : 777 % 9 = 6) (hs : ∀ y : ℕ, step y ≠ 777) :
    ∃ m : ℕ, 0 < m ∧ m < 777 ∧ 3 ∣ m ∧ ¬ 9 ∣ m ∧ ∃ i j : ℕ, step^[i] 777 = step^[j] m :=
  absurd hr (by decide)
private theorem exists_778 (h3 : 300 < 778) (hr : 778 % 9 = 6) (hs : ∀ y : ℕ, step y ≠ 778) :
    ∃ m : ℕ, 0 < m ∧ m < 778 ∧ 3 ∣ m ∧ ¬ 9 ∣ m ∧ ∃ i j : ℕ, step^[i] 778 = step^[j] m :=
  absurd hr (by decide)
private theorem exists_779 (h3 : 300 < 779) (hr : 779 % 9 = 6) (hs : ∀ y : ℕ, step y ≠ 779) :
    ∃ m : ℕ, 0 < m ∧ m < 779 ∧ 3 ∣ m ∧ ¬ 9 ∣ m ∧ ∃ i j : ℕ, step^[i] 779 = step^[j] m :=
  absurd hr (by decide)
private theorem exists_780 (h3 : 300 < 780) (hr : 780 % 9 = 6) (hs : ∀ y : ℕ, step y ≠ 780) :
    ∃ m : ℕ, 0 < m ∧ m < 780 ∧ 3 ∣ m ∧ ¬ 9 ∣ m ∧ ∃ i j : ℕ, step^[i] 780 = step^[j] m :=
  by exact absurd (show step 759 = 780 by decide) (hs 759)
private theorem exists_781 (h3 : 300 < 781) (hr : 781 % 9 = 6) (hs : ∀ y : ℕ, step y ≠ 781) :
    ∃ m : ℕ, 0 < m ∧ m < 781 ∧ 3 ∣ m ∧ ¬ 9 ∣ m ∧ ∃ i j : ℕ, step^[i] 781 = step^[j] m :=
  absurd hr (by decide)
private theorem exists_782 (h3 : 300 < 782) (hr : 782 % 9 = 6) (hs : ∀ y : ℕ, step y ≠ 782) :
    ∃ m : ℕ, 0 < m ∧ m < 782 ∧ 3 ∣ m ∧ ¬ 9 ∣ m ∧ ∃ i j : ℕ, step^[i] 782 = step^[j] m :=
  absurd hr (by decide)
private theorem exists_783 (h3 : 300 < 783) (hr : 783 % 9 = 6) (hs : ∀ y : ℕ, step y ≠ 783) :
    ∃ m : ℕ, 0 < m ∧ m < 783 ∧ 3 ∣ m ∧ ¬ 9 ∣ m ∧ ∃ i j : ℕ, step^[i] 783 = step^[j] m :=
  absurd hr (by decide)
private theorem exists_784 (h3 : 300 < 784) (hr : 784 % 9 = 6) (hs : ∀ y : ℕ, step y ≠ 784) :
    ∃ m : ℕ, 0 < m ∧ m < 784 ∧ 3 ∣ m ∧ ¬ 9 ∣ m ∧ ∃ i j : ℕ, step^[i] 784 = step^[j] m :=
  absurd hr (by decide)
private theorem exists_785 (h3 : 300 < 785) (hr : 785 % 9 = 6) (hs : ∀ y : ℕ, step y ≠ 785) :
    ∃ m : ℕ, 0 < m ∧ m < 785 ∧ 3 ∣ m ∧ ¬ 9 ∣ m ∧ ∃ i j : ℕ, step^[i] 785 = step^[j] m :=
  absurd hr (by decide)
private theorem exists_786 (h3 : 300 < 786) (hr : 786 % 9 = 6) (hs : ∀ y : ℕ, step y ≠ 786) :
    ∃ m : ℕ, 0 < m ∧ m < 786 ∧ 3 ∣ m ∧ ¬ 9 ∣ m ∧ ∃ i j : ℕ, step^[i] 786 = step^[j] m :=
  absurd hr (by decide)
private theorem exists_787 (h3 : 300 < 787) (hr : 787 % 9 = 6) (hs : ∀ y : ℕ, step y ≠ 787) :
    ∃ m : ℕ, 0 < m ∧ m < 787 ∧ 3 ∣ m ∧ ¬ 9 ∣ m ∧ ∃ i j : ℕ, step^[i] 787 = step^[j] m :=
  absurd hr (by decide)
private theorem exists_788 (h3 : 300 < 788) (hr : 788 % 9 = 6) (hs : ∀ y : ℕ, step y ≠ 788) :
    ∃ m : ℕ, 0 < m ∧ m < 788 ∧ 3 ∣ m ∧ ¬ 9 ∣ m ∧ ∃ i j : ℕ, step^[i] 788 = step^[j] m :=
  absurd hr (by decide)
private theorem exists_789 (h3 : 300 < 789) (hr : 789 % 9 = 6) (hs : ∀ y : ℕ, step y ≠ 789) :
    ∃ m : ℕ, 0 < m ∧ m < 789 ∧ 3 ∣ m ∧ ¬ 9 ∣ m ∧ ∃ i j : ℕ, step^[i] 789 = step^[j] m :=
  by exact absurd (show step 768 = 789 by decide) (hs 768)
private theorem exists_790 (h3 : 300 < 790) (hr : 790 % 9 = 6) (hs : ∀ y : ℕ, step y ≠ 790) :
    ∃ m : ℕ, 0 < m ∧ m < 790 ∧ 3 ∣ m ∧ ¬ 9 ∣ m ∧ ∃ i j : ℕ, step^[i] 790 = step^[j] m :=
  absurd hr (by decide)
private theorem exists_791 (h3 : 300 < 791) (hr : 791 % 9 = 6) (hs : ∀ y : ℕ, step y ≠ 791) :
    ∃ m : ℕ, 0 < m ∧ m < 791 ∧ 3 ∣ m ∧ ¬ 9 ∣ m ∧ ∃ i j : ℕ, step^[i] 791 = step^[j] m :=
  absurd hr (by decide)
private theorem exists_792 (h3 : 300 < 792) (hr : 792 % 9 = 6) (hs : ∀ y : ℕ, step y ≠ 792) :
    ∃ m : ℕ, 0 < m ∧ m < 792 ∧ 3 ∣ m ∧ ¬ 9 ∣ m ∧ ∃ i j : ℕ, step^[i] 792 = step^[j] m :=
  absurd hr (by decide)
private theorem exists_793 (h3 : 300 < 793) (hr : 793 % 9 = 6) (hs : ∀ y : ℕ, step y ≠ 793) :
    ∃ m : ℕ, 0 < m ∧ m < 793 ∧ 3 ∣ m ∧ ¬ 9 ∣ m ∧ ∃ i j : ℕ, step^[i] 793 = step^[j] m :=
  absurd hr (by decide)
private theorem exists_794 (h3 : 300 < 794) (hr : 794 % 9 = 6) (hs : ∀ y : ℕ, step y ≠ 794) :
    ∃ m : ℕ, 0 < m ∧ m < 794 ∧ 3 ∣ m ∧ ¬ 9 ∣ m ∧ ∃ i j : ℕ, step^[i] 794 = step^[j] m :=
  absurd hr (by decide)
private theorem exists_795 (h3 : 300 < 795) (hr : 795 % 9 = 6) (hs : ∀ y : ℕ, step y ≠ 795) :
    ∃ m : ℕ, 0 < m ∧ m < 795 ∧ 3 ∣ m ∧ ¬ 9 ∣ m ∧ ∃ i j : ℕ, step^[i] 795 = step^[j] m :=
  absurd hr (by decide)
private theorem exists_796 (h3 : 300 < 796) (hr : 796 % 9 = 6) (hs : ∀ y : ℕ, step y ≠ 796) :
    ∃ m : ℕ, 0 < m ∧ m < 796 ∧ 3 ∣ m ∧ ¬ 9 ∣ m ∧ ∃ i j : ℕ, step^[i] 796 = step^[j] m :=
  absurd hr (by decide)
private theorem exists_797 (h3 : 300 < 797) (hr : 797 % 9 = 6) (hs : ∀ y : ℕ, step y ≠ 797) :
    ∃ m : ℕ, 0 < m ∧ m < 797 ∧ 3 ∣ m ∧ ¬ 9 ∣ m ∧ ∃ i j : ℕ, step^[i] 797 = step^[j] m :=
  absurd hr (by decide)
private theorem exists_798 (h3 : 300 < 798) (hr : 798 % 9 = 6) (hs : ∀ y : ℕ, step y ≠ 798) :
    ∃ m : ℕ, 0 < m ∧ m < 798 ∧ 3 ∣ m ∧ ¬ 9 ∣ m ∧ ∃ i j : ℕ, step^[i] 798 = step^[j] m :=
  by exact absurd (show step 777 = 798 by decide) (hs 777)
private theorem exists_799 (h3 : 300 < 799) (hr : 799 % 9 = 6) (hs : ∀ y : ℕ, step y ≠ 799) :
    ∃ m : ℕ, 0 < m ∧ m < 799 ∧ 3 ∣ m ∧ ¬ 9 ∣ m ∧ ∃ i j : ℕ, step^[i] 799 = step^[j] m :=
  absurd hr (by decide)
private theorem exists_800 (h3 : 300 < 800) (hr : 800 % 9 = 6) (hs : ∀ y : ℕ, step y ≠ 800) :
    ∃ m : ℕ, 0 < m ∧ m < 800 ∧ 3 ∣ m ∧ ¬ 9 ∣ m ∧ ∃ i j : ℕ, step^[i] 800 = step^[j] m :=
  absurd hr (by decide)
private theorem exists_801 (h3 : 300 < 801) (hr : 801 % 9 = 6) (hs : ∀ y : ℕ, step y ≠ 801) :
    ∃ m : ℕ, 0 < m ∧ m < 801 ∧ 3 ∣ m ∧ ¬ 9 ∣ m ∧ ∃ i j : ℕ, step^[i] 801 = step^[j] m :=
  absurd hr (by decide)
private theorem exists_802 (h3 : 300 < 802) (hr : 802 % 9 = 6) (hs : ∀ y : ℕ, step y ≠ 802) :
    ∃ m : ℕ, 0 < m ∧ m < 802 ∧ 3 ∣ m ∧ ¬ 9 ∣ m ∧ ∃ i j : ℕ, step^[i] 802 = step^[j] m :=
  absurd hr (by decide)
private theorem exists_803 (h3 : 300 < 803) (hr : 803 % 9 = 6) (hs : ∀ y : ℕ, step y ≠ 803) :
    ∃ m : ℕ, 0 < m ∧ m < 803 ∧ 3 ∣ m ∧ ¬ 9 ∣ m ∧ ∃ i j : ℕ, step^[i] 803 = step^[j] m :=
  absurd hr (by decide)
private theorem exists_804 (h3 : 300 < 804) (hr : 804 % 9 = 6) (hs : ∀ y : ℕ, step y ≠ 804) :
    ∃ m : ℕ, 0 < m ∧ m < 804 ∧ 3 ∣ m ∧ ¬ 9 ∣ m ∧ ∃ i j : ℕ, step^[i] 804 = step^[j] m :=
  absurd hr (by decide)
private theorem exists_805 (h3 : 300 < 805) (hr : 805 % 9 = 6) (hs : ∀ y : ℕ, step y ≠ 805) :
    ∃ m : ℕ, 0 < m ∧ m < 805 ∧ 3 ∣ m ∧ ¬ 9 ∣ m ∧ ∃ i j : ℕ, step^[i] 805 = step^[j] m :=
  absurd hr (by decide)
private theorem exists_806 (h3 : 300 < 806) (hr : 806 % 9 = 6) (hs : ∀ y : ℕ, step y ≠ 806) :
    ∃ m : ℕ, 0 < m ∧ m < 806 ∧ 3 ∣ m ∧ ¬ 9 ∣ m ∧ ∃ i j : ℕ, step^[i] 806 = step^[j] m :=
  absurd hr (by decide)
private theorem exists_807 (h3 : 300 < 807) (hr : 807 % 9 = 6) (hs : ∀ y : ℕ, step y ≠ 807) :
    ∃ m : ℕ, 0 < m ∧ m < 807 ∧ 3 ∣ m ∧ ¬ 9 ∣ m ∧ ∃ i j : ℕ, step^[i] 807 = step^[j] m :=
  by exact absurd (show step 786 = 807 by decide) (hs 786)
private theorem exists_808 (h3 : 300 < 808) (hr : 808 % 9 = 6) (hs : ∀ y : ℕ, step y ≠ 808) :
    ∃ m : ℕ, 0 < m ∧ m < 808 ∧ 3 ∣ m ∧ ¬ 9 ∣ m ∧ ∃ i j : ℕ, step^[i] 808 = step^[j] m :=
  absurd hr (by decide)
private theorem exists_809 (h3 : 300 < 809) (hr : 809 % 9 = 6) (hs : ∀ y : ℕ, step y ≠ 809) :
    ∃ m : ℕ, 0 < m ∧ m < 809 ∧ 3 ∣ m ∧ ¬ 9 ∣ m ∧ ∃ i j : ℕ, step^[i] 809 = step^[j] m :=
  absurd hr (by decide)
private theorem exists_810 (h3 : 300 < 810) (hr : 810 % 9 = 6) (hs : ∀ y : ℕ, step y ≠ 810) :
    ∃ m : ℕ, 0 < m ∧ m < 810 ∧ 3 ∣ m ∧ ¬ 9 ∣ m ∧ ∃ i j : ℕ, step^[i] 810 = step^[j] m :=
  absurd hr (by decide)
private theorem exists_811 (h3 : 300 < 811) (hr : 811 % 9 = 6) (hs : ∀ y : ℕ, step y ≠ 811) :
    ∃ m : ℕ, 0 < m ∧ m < 811 ∧ 3 ∣ m ∧ ¬ 9 ∣ m ∧ ∃ i j : ℕ, step^[i] 811 = step^[j] m :=
  absurd hr (by decide)
private theorem exists_812 (h3 : 300 < 812) (hr : 812 % 9 = 6) (hs : ∀ y : ℕ, step y ≠ 812) :
    ∃ m : ℕ, 0 < m ∧ m < 812 ∧ 3 ∣ m ∧ ¬ 9 ∣ m ∧ ∃ i j : ℕ, step^[i] 812 = step^[j] m :=
  absurd hr (by decide)
private theorem exists_813 (h3 : 300 < 813) (hr : 813 % 9 = 6) (hs : ∀ y : ℕ, step y ≠ 813) :
    ∃ m : ℕ, 0 < m ∧ m < 813 ∧ 3 ∣ m ∧ ¬ 9 ∣ m ∧ ∃ i j : ℕ, step^[i] 813 = step^[j] m :=
  absurd hr (by decide)
private theorem exists_814 (h3 : 300 < 814) (hr : 814 % 9 = 6) (hs : ∀ y : ℕ, step y ≠ 814) :
    ∃ m : ℕ, 0 < m ∧ m < 814 ∧ 3 ∣ m ∧ ¬ 9 ∣ m ∧ ∃ i j : ℕ, step^[i] 814 = step^[j] m :=
  absurd hr (by decide)
private theorem exists_815 (h3 : 300 < 815) (hr : 815 % 9 = 6) (hs : ∀ y : ℕ, step y ≠ 815) :
    ∃ m : ℕ, 0 < m ∧ m < 815 ∧ 3 ∣ m ∧ ¬ 9 ∣ m ∧ ∃ i j : ℕ, step^[i] 815 = step^[j] m :=
  absurd hr (by decide)
private theorem exists_816 (h3 : 300 < 816) (hr : 816 % 9 = 6) (hs : ∀ y : ℕ, step y ≠ 816) :
    ∃ m : ℕ, 0 < m ∧ m < 816 ∧ 3 ∣ m ∧ ¬ 9 ∣ m ∧ ∃ i j : ℕ, step^[i] 816 = step^[j] m :=
  by exact absurd (show step 795 = 816 by decide) (hs 795)
private theorem exists_817 (h3 : 300 < 817) (hr : 817 % 9 = 6) (hs : ∀ y : ℕ, step y ≠ 817) :
    ∃ m : ℕ, 0 < m ∧ m < 817 ∧ 3 ∣ m ∧ ¬ 9 ∣ m ∧ ∃ i j : ℕ, step^[i] 817 = step^[j] m :=
  absurd hr (by decide)
private theorem exists_818 (h3 : 300 < 818) (hr : 818 % 9 = 6) (hs : ∀ y : ℕ, step y ≠ 818) :
    ∃ m : ℕ, 0 < m ∧ m < 818 ∧ 3 ∣ m ∧ ¬ 9 ∣ m ∧ ∃ i j : ℕ, step^[i] 818 = step^[j] m :=
  absurd hr (by decide)
private theorem exists_819 (h3 : 300 < 819) (hr : 819 % 9 = 6) (hs : ∀ y : ℕ, step y ≠ 819) :
    ∃ m : ℕ, 0 < m ∧ m < 819 ∧ 3 ∣ m ∧ ¬ 9 ∣ m ∧ ∃ i j : ℕ, step^[i] 819 = step^[j] m :=
  absurd hr (by decide)
private theorem exists_820 (h3 : 300 < 820) (hr : 820 % 9 = 6) (hs : ∀ y : ℕ, step y ≠ 820) :
    ∃ m : ℕ, 0 < m ∧ m < 820 ∧ 3 ∣ m ∧ ¬ 9 ∣ m ∧ ∃ i j : ℕ, step^[i] 820 = step^[j] m :=
  absurd hr (by decide)
private theorem exists_821 (h3 : 300 < 821) (hr : 821 % 9 = 6) (hs : ∀ y : ℕ, step y ≠ 821) :
    ∃ m : ℕ, 0 < m ∧ m < 821 ∧ 3 ∣ m ∧ ¬ 9 ∣ m ∧ ∃ i j : ℕ, step^[i] 821 = step^[j] m :=
  absurd hr (by decide)
private theorem exists_822 (h3 : 300 < 822) (hr : 822 % 9 = 6) (hs : ∀ y : ℕ, step y ≠ 822) :
    ∃ m : ℕ, 0 < m ∧ m < 822 ∧ 3 ∣ m ∧ ¬ 9 ∣ m ∧ ∃ i j : ℕ, step^[i] 822 = step^[j] m :=
  absurd hr (by decide)
private theorem exists_823 (h3 : 300 < 823) (hr : 823 % 9 = 6) (hs : ∀ y : ℕ, step y ≠ 823) :
    ∃ m : ℕ, 0 < m ∧ m < 823 ∧ 3 ∣ m ∧ ¬ 9 ∣ m ∧ ∃ i j : ℕ, step^[i] 823 = step^[j] m :=
  absurd hr (by decide)
private theorem exists_824 (h3 : 300 < 824) (hr : 824 % 9 = 6) (hs : ∀ y : ℕ, step y ≠ 824) :
    ∃ m : ℕ, 0 < m ∧ m < 824 ∧ 3 ∣ m ∧ ¬ 9 ∣ m ∧ ∃ i j : ℕ, step^[i] 824 = step^[j] m :=
  absurd hr (by decide)
private theorem exists_825 (h3 : 300 < 825) (hr : 825 % 9 = 6) (hs : ∀ y : ℕ, step y ≠ 825) :
    ∃ m : ℕ, 0 < m ∧ m < 825 ∧ 3 ∣ m ∧ ¬ 9 ∣ m ∧ ∃ i j : ℕ, step^[i] 825 = step^[j] m :=
  by exact absurd (show step 813 = 825 by decide) (hs 813)
private theorem exists_826 (h3 : 300 < 826) (hr : 826 % 9 = 6) (hs : ∀ y : ℕ, step y ≠ 826) :
    ∃ m : ℕ, 0 < m ∧ m < 826 ∧ 3 ∣ m ∧ ¬ 9 ∣ m ∧ ∃ i j : ℕ, step^[i] 826 = step^[j] m :=
  absurd hr (by decide)
private theorem exists_827 (h3 : 300 < 827) (hr : 827 % 9 = 6) (hs : ∀ y : ℕ, step y ≠ 827) :
    ∃ m : ℕ, 0 < m ∧ m < 827 ∧ 3 ∣ m ∧ ¬ 9 ∣ m ∧ ∃ i j : ℕ, step^[i] 827 = step^[j] m :=
  absurd hr (by decide)
private theorem exists_828 (h3 : 300 < 828) (hr : 828 % 9 = 6) (hs : ∀ y : ℕ, step y ≠ 828) :
    ∃ m : ℕ, 0 < m ∧ m < 828 ∧ 3 ∣ m ∧ ¬ 9 ∣ m ∧ ∃ i j : ℕ, step^[i] 828 = step^[j] m :=
  absurd hr (by decide)
private theorem exists_829 (h3 : 300 < 829) (hr : 829 % 9 = 6) (hs : ∀ y : ℕ, step y ≠ 829) :
    ∃ m : ℕ, 0 < m ∧ m < 829 ∧ 3 ∣ m ∧ ¬ 9 ∣ m ∧ ∃ i j : ℕ, step^[i] 829 = step^[j] m :=
  absurd hr (by decide)
private theorem exists_830 (h3 : 300 < 830) (hr : 830 % 9 = 6) (hs : ∀ y : ℕ, step y ≠ 830) :
    ∃ m : ℕ, 0 < m ∧ m < 830 ∧ 3 ∣ m ∧ ¬ 9 ∣ m ∧ ∃ i j : ℕ, step^[i] 830 = step^[j] m :=
  absurd hr (by decide)
private theorem exists_831 (h3 : 300 < 831) (hr : 831 % 9 = 6) (hs : ∀ y : ℕ, step y ≠ 831) :
    ∃ m : ℕ, 0 < m ∧ m < 831 ∧ 3 ∣ m ∧ ¬ 9 ∣ m ∧ ∃ i j : ℕ, step^[i] 831 = step^[j] m :=
  absurd hr (by decide)
private theorem exists_832 (h3 : 300 < 832) (hr : 832 % 9 = 6) (hs : ∀ y : ℕ, step y ≠ 832) :
    ∃ m : ℕ, 0 < m ∧ m < 832 ∧ 3 ∣ m ∧ ¬ 9 ∣ m ∧ ∃ i j : ℕ, step^[i] 832 = step^[j] m :=
  absurd hr (by decide)
private theorem exists_833 (h3 : 300 < 833) (hr : 833 % 9 = 6) (hs : ∀ y : ℕ, step y ≠ 833) :
    ∃ m : ℕ, 0 < m ∧ m < 833 ∧ 3 ∣ m ∧ ¬ 9 ∣ m ∧ ∃ i j : ℕ, step^[i] 833 = step^[j] m :=
  absurd hr (by decide)
private theorem exists_834 (h3 : 300 < 834) (hr : 834 % 9 = 6) (hs : ∀ y : ℕ, step y ≠ 834) :
    ∃ m : ℕ, 0 < m ∧ m < 834 ∧ 3 ∣ m ∧ ¬ 9 ∣ m ∧ ∃ i j : ℕ, step^[i] 834 = step^[j] m :=
  by exact absurd (show step 822 = 834 by decide) (hs 822)
private theorem exists_835 (h3 : 300 < 835) (hr : 835 % 9 = 6) (hs : ∀ y : ℕ, step y ≠ 835) :
    ∃ m : ℕ, 0 < m ∧ m < 835 ∧ 3 ∣ m ∧ ¬ 9 ∣ m ∧ ∃ i j : ℕ, step^[i] 835 = step^[j] m :=
  absurd hr (by decide)
private theorem exists_836 (h3 : 300 < 836) (hr : 836 % 9 = 6) (hs : ∀ y : ℕ, step y ≠ 836) :
    ∃ m : ℕ, 0 < m ∧ m < 836 ∧ 3 ∣ m ∧ ¬ 9 ∣ m ∧ ∃ i j : ℕ, step^[i] 836 = step^[j] m :=
  absurd hr (by decide)
private theorem exists_837 (h3 : 300 < 837) (hr : 837 % 9 = 6) (hs : ∀ y : ℕ, step y ≠ 837) :
    ∃ m : ℕ, 0 < m ∧ m < 837 ∧ 3 ∣ m ∧ ¬ 9 ∣ m ∧ ∃ i j : ℕ, step^[i] 837 = step^[j] m :=
  absurd hr (by decide)
private theorem exists_838 (h3 : 300 < 838) (hr : 838 % 9 = 6) (hs : ∀ y : ℕ, step y ≠ 838) :
    ∃ m : ℕ, 0 < m ∧ m < 838 ∧ 3 ∣ m ∧ ¬ 9 ∣ m ∧ ∃ i j : ℕ, step^[i] 838 = step^[j] m :=
  absurd hr (by decide)
private theorem exists_839 (h3 : 300 < 839) (hr : 839 % 9 = 6) (hs : ∀ y : ℕ, step y ≠ 839) :
    ∃ m : ℕ, 0 < m ∧ m < 839 ∧ 3 ∣ m ∧ ¬ 9 ∣ m ∧ ∃ i j : ℕ, step^[i] 839 = step^[j] m :=
  absurd hr (by decide)
private theorem exists_840 (h3 : 300 < 840) (hr : 840 % 9 = 6) (hs : ∀ y : ℕ, step y ≠ 840) :
    ∃ m : ℕ, 0 < m ∧ m < 840 ∧ 3 ∣ m ∧ ¬ 9 ∣ m ∧ ∃ i j : ℕ, step^[i] 840 = step^[j] m :=
  absurd hr (by decide)
private theorem exists_841 (h3 : 300 < 841) (hr : 841 % 9 = 6) (hs : ∀ y : ℕ, step y ≠ 841) :
    ∃ m : ℕ, 0 < m ∧ m < 841 ∧ 3 ∣ m ∧ ¬ 9 ∣ m ∧ ∃ i j : ℕ, step^[i] 841 = step^[j] m :=
  absurd hr (by decide)
private theorem exists_842 (h3 : 300 < 842) (hr : 842 % 9 = 6) (hs : ∀ y : ℕ, step y ≠ 842) :
    ∃ m : ℕ, 0 < m ∧ m < 842 ∧ 3 ∣ m ∧ ¬ 9 ∣ m ∧ ∃ i j : ℕ, step^[i] 842 = step^[j] m :=
  absurd hr (by decide)
private theorem exists_843 (h3 : 300 < 843) (hr : 843 % 9 = 6) (hs : ∀ y : ℕ, step y ≠ 843) :
    ∃ m : ℕ, 0 < m ∧ m < 843 ∧ 3 ∣ m ∧ ¬ 9 ∣ m ∧ ∃ i j : ℕ, step^[i] 843 = step^[j] m :=
  by exact absurd (show step 831 = 843 by decide) (hs 831)
private theorem exists_844 (h3 : 300 < 844) (hr : 844 % 9 = 6) (hs : ∀ y : ℕ, step y ≠ 844) :
    ∃ m : ℕ, 0 < m ∧ m < 844 ∧ 3 ∣ m ∧ ¬ 9 ∣ m ∧ ∃ i j : ℕ, step^[i] 844 = step^[j] m :=
  absurd hr (by decide)
private theorem exists_845 (h3 : 300 < 845) (hr : 845 % 9 = 6) (hs : ∀ y : ℕ, step y ≠ 845) :
    ∃ m : ℕ, 0 < m ∧ m < 845 ∧ 3 ∣ m ∧ ¬ 9 ∣ m ∧ ∃ i j : ℕ, step^[i] 845 = step^[j] m :=
  absurd hr (by decide)
private theorem exists_846 (h3 : 300 < 846) (hr : 846 % 9 = 6) (hs : ∀ y : ℕ, step y ≠ 846) :
    ∃ m : ℕ, 0 < m ∧ m < 846 ∧ 3 ∣ m ∧ ¬ 9 ∣ m ∧ ∃ i j : ℕ, step^[i] 846 = step^[j] m :=
  absurd hr (by decide)
private theorem exists_847 (h3 : 300 < 847) (hr : 847 % 9 = 6) (hs : ∀ y : ℕ, step y ≠ 847) :
    ∃ m : ℕ, 0 < m ∧ m < 847 ∧ 3 ∣ m ∧ ¬ 9 ∣ m ∧ ∃ i j : ℕ, step^[i] 847 = step^[j] m :=
  absurd hr (by decide)
private theorem exists_848 (h3 : 300 < 848) (hr : 848 % 9 = 6) (hs : ∀ y : ℕ, step y ≠ 848) :
    ∃ m : ℕ, 0 < m ∧ m < 848 ∧ 3 ∣ m ∧ ¬ 9 ∣ m ∧ ∃ i j : ℕ, step^[i] 848 = step^[j] m :=
  absurd hr (by decide)
private theorem exists_849 (h3 : 300 < 849) (hr : 849 % 9 = 6) (hs : ∀ y : ℕ, step y ≠ 849) :
    ∃ m : ℕ, 0 < m ∧ m < 849 ∧ 3 ∣ m ∧ ¬ 9 ∣ m ∧ ∃ i j : ℕ, step^[i] 849 = step^[j] m :=
  absurd hr (by decide)
private theorem exists_850 (h3 : 300 < 850) (hr : 850 % 9 = 6) (hs : ∀ y : ℕ, step y ≠ 850) :
    ∃ m : ℕ, 0 < m ∧ m < 850 ∧ 3 ∣ m ∧ ¬ 9 ∣ m ∧ ∃ i j : ℕ, step^[i] 850 = step^[j] m :=
  absurd hr (by decide)
private theorem exists_851 (h3 : 300 < 851) (hr : 851 % 9 = 6) (hs : ∀ y : ℕ, step y ≠ 851) :
    ∃ m : ℕ, 0 < m ∧ m < 851 ∧ 3 ∣ m ∧ ¬ 9 ∣ m ∧ ∃ i j : ℕ, step^[i] 851 = step^[j] m :=
  absurd hr (by decide)
private theorem exists_852 (h3 : 300 < 852) (hr : 852 % 9 = 6) (hs : ∀ y : ℕ, step y ≠ 852) :
    ∃ m : ℕ, 0 < m ∧ m < 852 ∧ 3 ∣ m ∧ ¬ 9 ∣ m ∧ ∃ i j : ℕ, step^[i] 852 = step^[j] m :=
  by exact absurd (show step 840 = 852 by decide) (hs 840)
private theorem exists_853 (h3 : 300 < 853) (hr : 853 % 9 = 6) (hs : ∀ y : ℕ, step y ≠ 853) :
    ∃ m : ℕ, 0 < m ∧ m < 853 ∧ 3 ∣ m ∧ ¬ 9 ∣ m ∧ ∃ i j : ℕ, step^[i] 853 = step^[j] m :=
  absurd hr (by decide)
private theorem exists_854 (h3 : 300 < 854) (hr : 854 % 9 = 6) (hs : ∀ y : ℕ, step y ≠ 854) :
    ∃ m : ℕ, 0 < m ∧ m < 854 ∧ 3 ∣ m ∧ ¬ 9 ∣ m ∧ ∃ i j : ℕ, step^[i] 854 = step^[j] m :=
  absurd hr (by decide)
private theorem exists_855 (h3 : 300 < 855) (hr : 855 % 9 = 6) (hs : ∀ y : ℕ, step y ≠ 855) :
    ∃ m : ℕ, 0 < m ∧ m < 855 ∧ 3 ∣ m ∧ ¬ 9 ∣ m ∧ ∃ i j : ℕ, step^[i] 855 = step^[j] m :=
  absurd hr (by decide)
private theorem exists_856 (h3 : 300 < 856) (hr : 856 % 9 = 6) (hs : ∀ y : ℕ, step y ≠ 856) :
    ∃ m : ℕ, 0 < m ∧ m < 856 ∧ 3 ∣ m ∧ ¬ 9 ∣ m ∧ ∃ i j : ℕ, step^[i] 856 = step^[j] m :=
  absurd hr (by decide)
private theorem exists_857 (h3 : 300 < 857) (hr : 857 % 9 = 6) (hs : ∀ y : ℕ, step y ≠ 857) :
    ∃ m : ℕ, 0 < m ∧ m < 857 ∧ 3 ∣ m ∧ ¬ 9 ∣ m ∧ ∃ i j : ℕ, step^[i] 857 = step^[j] m :=
  absurd hr (by decide)
private theorem exists_858 (h3 : 300 < 858) (hr : 858 % 9 = 6) (hs : ∀ y : ℕ, step y ≠ 858) :
    ∃ m : ℕ, 0 < m ∧ m < 858 ∧ 3 ∣ m ∧ ¬ 9 ∣ m ∧ ∃ i j : ℕ, step^[i] 858 = step^[j] m :=
  absurd hr (by decide)
private theorem exists_859 (h3 : 300 < 859) (hr : 859 % 9 = 6) (hs : ∀ y : ℕ, step y ≠ 859) :
    ∃ m : ℕ, 0 < m ∧ m < 859 ∧ 3 ∣ m ∧ ¬ 9 ∣ m ∧ ∃ i j : ℕ, step^[i] 859 = step^[j] m :=
  absurd hr (by decide)
private theorem exists_860 (h3 : 300 < 860) (hr : 860 % 9 = 6) (hs : ∀ y : ℕ, step y ≠ 860) :
    ∃ m : ℕ, 0 < m ∧ m < 860 ∧ 3 ∣ m ∧ ¬ 9 ∣ m ∧ ∃ i j : ℕ, step^[i] 860 = step^[j] m :=
  absurd hr (by decide)
private theorem exists_861 (h3 : 300 < 861) (hr : 861 % 9 = 6) (hs : ∀ y : ℕ, step y ≠ 861) :
    ∃ m : ℕ, 0 < m ∧ m < 861 ∧ 3 ∣ m ∧ ¬ 9 ∣ m ∧ ∃ i j : ℕ, step^[i] 861 = step^[j] m :=
  by
  refine ⟨3, by norm_num, by norm_num, by norm_num, by norm_num, 3, 78, ?_⟩
  exact ((by decide : step^[3] 861 = 921)).trans ((step_trans (step_trans (step_trans (by decide : step^[15] 3 = 114) (by decide : step^[15] 114 = 237)) (step_trans (by decide : step^[15] 237 = 420) (by decide : step^[15] 420 = 624))) (step_trans (by decide : step^[15] 624 = 870) (by decide : step^[3] 870 = 921)))).symm
private theorem exists_862 (h3 : 300 < 862) (hr : 862 % 9 = 6) (hs : ∀ y : ℕ, step y ≠ 862) :
    ∃ m : ℕ, 0 < m ∧ m < 862 ∧ 3 ∣ m ∧ ¬ 9 ∣ m ∧ ∃ i j : ℕ, step^[i] 862 = step^[j] m :=
  absurd hr (by decide)
private theorem exists_863 (h3 : 300 < 863) (hr : 863 % 9 = 6) (hs : ∀ y : ℕ, step y ≠ 863) :
    ∃ m : ℕ, 0 < m ∧ m < 863 ∧ 3 ∣ m ∧ ¬ 9 ∣ m ∧ ∃ i j : ℕ, step^[i] 863 = step^[j] m :=
  absurd hr (by decide)
private theorem exists_864 (h3 : 300 < 864) (hr : 864 % 9 = 6) (hs : ∀ y : ℕ, step y ≠ 864) :
    ∃ m : ℕ, 0 < m ∧ m < 864 ∧ 3 ∣ m ∧ ¬ 9 ∣ m ∧ ∃ i j : ℕ, step^[i] 864 = step^[j] m :=
  absurd hr (by decide)
private theorem exists_865 (h3 : 300 < 865) (hr : 865 % 9 = 6) (hs : ∀ y : ℕ, step y ≠ 865) :
    ∃ m : ℕ, 0 < m ∧ m < 865 ∧ 3 ∣ m ∧ ¬ 9 ∣ m ∧ ∃ i j : ℕ, step^[i] 865 = step^[j] m :=
  absurd hr (by decide)
private theorem exists_866 (h3 : 300 < 866) (hr : 866 % 9 = 6) (hs : ∀ y : ℕ, step y ≠ 866) :
    ∃ m : ℕ, 0 < m ∧ m < 866 ∧ 3 ∣ m ∧ ¬ 9 ∣ m ∧ ∃ i j : ℕ, step^[i] 866 = step^[j] m :=
  absurd hr (by decide)
private theorem exists_867 (h3 : 300 < 867) (hr : 867 % 9 = 6) (hs : ∀ y : ℕ, step y ≠ 867) :
    ∃ m : ℕ, 0 < m ∧ m < 867 ∧ 3 ∣ m ∧ ¬ 9 ∣ m ∧ ∃ i j : ℕ, step^[i] 867 = step^[j] m :=
  absurd hr (by decide)
private theorem exists_868 (h3 : 300 < 868) (hr : 868 % 9 = 6) (hs : ∀ y : ℕ, step y ≠ 868) :
    ∃ m : ℕ, 0 < m ∧ m < 868 ∧ 3 ∣ m ∧ ¬ 9 ∣ m ∧ ∃ i j : ℕ, step^[i] 868 = step^[j] m :=
  absurd hr (by decide)
private theorem exists_869 (h3 : 300 < 869) (hr : 869 % 9 = 6) (hs : ∀ y : ℕ, step y ≠ 869) :
    ∃ m : ℕ, 0 < m ∧ m < 869 ∧ 3 ∣ m ∧ ¬ 9 ∣ m ∧ ∃ i j : ℕ, step^[i] 869 = step^[j] m :=
  absurd hr (by decide)
private theorem exists_870 (h3 : 300 < 870) (hr : 870 % 9 = 6) (hs : ∀ y : ℕ, step y ≠ 870) :
    ∃ m : ℕ, 0 < m ∧ m < 870 ∧ 3 ∣ m ∧ ¬ 9 ∣ m ∧ ∃ i j : ℕ, step^[i] 870 = step^[j] m :=
  by exact absurd (show step 849 = 870 by decide) (hs 849)
private theorem exists_871 (h3 : 300 < 871) (hr : 871 % 9 = 6) (hs : ∀ y : ℕ, step y ≠ 871) :
    ∃ m : ℕ, 0 < m ∧ m < 871 ∧ 3 ∣ m ∧ ¬ 9 ∣ m ∧ ∃ i j : ℕ, step^[i] 871 = step^[j] m :=
  absurd hr (by decide)
private theorem exists_872 (h3 : 300 < 872) (hr : 872 % 9 = 6) (hs : ∀ y : ℕ, step y ≠ 872) :
    ∃ m : ℕ, 0 < m ∧ m < 872 ∧ 3 ∣ m ∧ ¬ 9 ∣ m ∧ ∃ i j : ℕ, step^[i] 872 = step^[j] m :=
  absurd hr (by decide)
private theorem exists_873 (h3 : 300 < 873) (hr : 873 % 9 = 6) (hs : ∀ y : ℕ, step y ≠ 873) :
    ∃ m : ℕ, 0 < m ∧ m < 873 ∧ 3 ∣ m ∧ ¬ 9 ∣ m ∧ ∃ i j : ℕ, step^[i] 873 = step^[j] m :=
  absurd hr (by decide)
private theorem exists_874 (h3 : 300 < 874) (hr : 874 % 9 = 6) (hs : ∀ y : ℕ, step y ≠ 874) :
    ∃ m : ℕ, 0 < m ∧ m < 874 ∧ 3 ∣ m ∧ ¬ 9 ∣ m ∧ ∃ i j : ℕ, step^[i] 874 = step^[j] m :=
  absurd hr (by decide)
private theorem exists_875 (h3 : 300 < 875) (hr : 875 % 9 = 6) (hs : ∀ y : ℕ, step y ≠ 875) :
    ∃ m : ℕ, 0 < m ∧ m < 875 ∧ 3 ∣ m ∧ ¬ 9 ∣ m ∧ ∃ i j : ℕ, step^[i] 875 = step^[j] m :=
  absurd hr (by decide)
private theorem exists_876 (h3 : 300 < 876) (hr : 876 % 9 = 6) (hs : ∀ y : ℕ, step y ≠ 876) :
    ∃ m : ℕ, 0 < m ∧ m < 876 ∧ 3 ∣ m ∧ ¬ 9 ∣ m ∧ ∃ i j : ℕ, step^[i] 876 = step^[j] m :=
  absurd hr (by decide)
private theorem exists_877 (h3 : 300 < 877) (hr : 877 % 9 = 6) (hs : ∀ y : ℕ, step y ≠ 877) :
    ∃ m : ℕ, 0 < m ∧ m < 877 ∧ 3 ∣ m ∧ ¬ 9 ∣ m ∧ ∃ i j : ℕ, step^[i] 877 = step^[j] m :=
  absurd hr (by decide)
private theorem exists_878 (h3 : 300 < 878) (hr : 878 % 9 = 6) (hs : ∀ y : ℕ, step y ≠ 878) :
    ∃ m : ℕ, 0 < m ∧ m < 878 ∧ 3 ∣ m ∧ ¬ 9 ∣ m ∧ ∃ i j : ℕ, step^[i] 878 = step^[j] m :=
  absurd hr (by decide)
private theorem exists_879 (h3 : 300 < 879) (hr : 879 % 9 = 6) (hs : ∀ y : ℕ, step y ≠ 879) :
    ∃ m : ℕ, 0 < m ∧ m < 879 ∧ 3 ∣ m ∧ ¬ 9 ∣ m ∧ ∃ i j : ℕ, step^[i] 879 = step^[j] m :=
  by exact absurd (show step 858 = 879 by decide) (hs 858)
private theorem exists_880 (h3 : 300 < 880) (hr : 880 % 9 = 6) (hs : ∀ y : ℕ, step y ≠ 880) :
    ∃ m : ℕ, 0 < m ∧ m < 880 ∧ 3 ∣ m ∧ ¬ 9 ∣ m ∧ ∃ i j : ℕ, step^[i] 880 = step^[j] m :=
  absurd hr (by decide)
private theorem exists_881 (h3 : 300 < 881) (hr : 881 % 9 = 6) (hs : ∀ y : ℕ, step y ≠ 881) :
    ∃ m : ℕ, 0 < m ∧ m < 881 ∧ 3 ∣ m ∧ ¬ 9 ∣ m ∧ ∃ i j : ℕ, step^[i] 881 = step^[j] m :=
  absurd hr (by decide)
private theorem exists_882 (h3 : 300 < 882) (hr : 882 % 9 = 6) (hs : ∀ y : ℕ, step y ≠ 882) :
    ∃ m : ℕ, 0 < m ∧ m < 882 ∧ 3 ∣ m ∧ ¬ 9 ∣ m ∧ ∃ i j : ℕ, step^[i] 882 = step^[j] m :=
  absurd hr (by decide)
private theorem exists_883 (h3 : 300 < 883) (hr : 883 % 9 = 6) (hs : ∀ y : ℕ, step y ≠ 883) :
    ∃ m : ℕ, 0 < m ∧ m < 883 ∧ 3 ∣ m ∧ ¬ 9 ∣ m ∧ ∃ i j : ℕ, step^[i] 883 = step^[j] m :=
  absurd hr (by decide)
private theorem exists_884 (h3 : 300 < 884) (hr : 884 % 9 = 6) (hs : ∀ y : ℕ, step y ≠ 884) :
    ∃ m : ℕ, 0 < m ∧ m < 884 ∧ 3 ∣ m ∧ ¬ 9 ∣ m ∧ ∃ i j : ℕ, step^[i] 884 = step^[j] m :=
  absurd hr (by decide)
private theorem exists_885 (h3 : 300 < 885) (hr : 885 % 9 = 6) (hs : ∀ y : ℕ, step y ≠ 885) :
    ∃ m : ℕ, 0 < m ∧ m < 885 ∧ 3 ∣ m ∧ ¬ 9 ∣ m ∧ ∃ i j : ℕ, step^[i] 885 = step^[j] m :=
  absurd hr (by decide)
private theorem exists_886 (h3 : 300 < 886) (hr : 886 % 9 = 6) (hs : ∀ y : ℕ, step y ≠ 886) :
    ∃ m : ℕ, 0 < m ∧ m < 886 ∧ 3 ∣ m ∧ ¬ 9 ∣ m ∧ ∃ i j : ℕ, step^[i] 886 = step^[j] m :=
  absurd hr (by decide)
private theorem exists_887 (h3 : 300 < 887) (hr : 887 % 9 = 6) (hs : ∀ y : ℕ, step y ≠ 887) :
    ∃ m : ℕ, 0 < m ∧ m < 887 ∧ 3 ∣ m ∧ ¬ 9 ∣ m ∧ ∃ i j : ℕ, step^[i] 887 = step^[j] m :=
  absurd hr (by decide)
private theorem exists_888 (h3 : 300 < 888) (hr : 888 % 9 = 6) (hs : ∀ y : ℕ, step y ≠ 888) :
    ∃ m : ℕ, 0 < m ∧ m < 888 ∧ 3 ∣ m ∧ ¬ 9 ∣ m ∧ ∃ i j : ℕ, step^[i] 888 = step^[j] m :=
  by exact absurd (show step 867 = 888 by decide) (hs 867)
private theorem exists_889 (h3 : 300 < 889) (hr : 889 % 9 = 6) (hs : ∀ y : ℕ, step y ≠ 889) :
    ∃ m : ℕ, 0 < m ∧ m < 889 ∧ 3 ∣ m ∧ ¬ 9 ∣ m ∧ ∃ i j : ℕ, step^[i] 889 = step^[j] m :=
  absurd hr (by decide)
private theorem exists_890 (h3 : 300 < 890) (hr : 890 % 9 = 6) (hs : ∀ y : ℕ, step y ≠ 890) :
    ∃ m : ℕ, 0 < m ∧ m < 890 ∧ 3 ∣ m ∧ ¬ 9 ∣ m ∧ ∃ i j : ℕ, step^[i] 890 = step^[j] m :=
  absurd hr (by decide)
private theorem exists_891 (h3 : 300 < 891) (hr : 891 % 9 = 6) (hs : ∀ y : ℕ, step y ≠ 891) :
    ∃ m : ℕ, 0 < m ∧ m < 891 ∧ 3 ∣ m ∧ ¬ 9 ∣ m ∧ ∃ i j : ℕ, step^[i] 891 = step^[j] m :=
  absurd hr (by decide)
private theorem exists_892 (h3 : 300 < 892) (hr : 892 % 9 = 6) (hs : ∀ y : ℕ, step y ≠ 892) :
    ∃ m : ℕ, 0 < m ∧ m < 892 ∧ 3 ∣ m ∧ ¬ 9 ∣ m ∧ ∃ i j : ℕ, step^[i] 892 = step^[j] m :=
  absurd hr (by decide)
private theorem exists_893 (h3 : 300 < 893) (hr : 893 % 9 = 6) (hs : ∀ y : ℕ, step y ≠ 893) :
    ∃ m : ℕ, 0 < m ∧ m < 893 ∧ 3 ∣ m ∧ ¬ 9 ∣ m ∧ ∃ i j : ℕ, step^[i] 893 = step^[j] m :=
  absurd hr (by decide)
private theorem exists_894 (h3 : 300 < 894) (hr : 894 % 9 = 6) (hs : ∀ y : ℕ, step y ≠ 894) :
    ∃ m : ℕ, 0 < m ∧ m < 894 ∧ 3 ∣ m ∧ ¬ 9 ∣ m ∧ ∃ i j : ℕ, step^[i] 894 = step^[j] m :=
  absurd hr (by decide)
private theorem exists_895 (h3 : 300 < 895) (hr : 895 % 9 = 6) (hs : ∀ y : ℕ, step y ≠ 895) :
    ∃ m : ℕ, 0 < m ∧ m < 895 ∧ 3 ∣ m ∧ ¬ 9 ∣ m ∧ ∃ i j : ℕ, step^[i] 895 = step^[j] m :=
  absurd hr (by decide)
private theorem exists_896 (h3 : 300 < 896) (hr : 896 % 9 = 6) (hs : ∀ y : ℕ, step y ≠ 896) :
    ∃ m : ℕ, 0 < m ∧ m < 896 ∧ 3 ∣ m ∧ ¬ 9 ∣ m ∧ ∃ i j : ℕ, step^[i] 896 = step^[j] m :=
  absurd hr (by decide)
private theorem exists_897 (h3 : 300 < 897) (hr : 897 % 9 = 6) (hs : ∀ y : ℕ, step y ≠ 897) :
    ∃ m : ℕ, 0 < m ∧ m < 897 ∧ 3 ∣ m ∧ ¬ 9 ∣ m ∧ ∃ i j : ℕ, step^[i] 897 = step^[j] m :=
  by exact absurd (show step 876 = 897 by decide) (hs 876)
private theorem exists_898 (h3 : 300 < 898) (hr : 898 % 9 = 6) (hs : ∀ y : ℕ, step y ≠ 898) :
    ∃ m : ℕ, 0 < m ∧ m < 898 ∧ 3 ∣ m ∧ ¬ 9 ∣ m ∧ ∃ i j : ℕ, step^[i] 898 = step^[j] m :=
  absurd hr (by decide)
private theorem exists_899 (h3 : 300 < 899) (hr : 899 % 9 = 6) (hs : ∀ y : ℕ, step y ≠ 899) :
    ∃ m : ℕ, 0 < m ∧ m < 899 ∧ 3 ∣ m ∧ ¬ 9 ∣ m ∧ ∃ i j : ℕ, step^[i] 899 = step^[j] m :=
  absurd hr (by decide)
private theorem exists_900 (h3 : 300 < 900) (hr : 900 % 9 = 6) (hs : ∀ y : ℕ, step y ≠ 900) :
    ∃ m : ℕ, 0 < m ∧ m < 900 ∧ 3 ∣ m ∧ ¬ 9 ∣ m ∧ ∃ i j : ℕ, step^[i] 900 = step^[j] m :=
  absurd hr (by decide)

private theorem block_751_775 (n : ℕ) (hlo : 751 ≤ n) (hhi : n ≤ 775) (h0 : n % 9 = 6) (h1 : ∀ y : ℕ, step y ≠ n) :
    ∃ m : ℕ, 0 < m ∧ m < n ∧ 3 ∣ m ∧ ¬ 9 ∣ m ∧ ∃ i j : ℕ, step^[i] n = step^[j] m := by
  interval_cases n
  · exact exists_751 (by omega) h0 h1
  · exact exists_752 (by omega) h0 h1
  · exact exists_753 (by omega) h0 h1
  · exact exists_754 (by omega) h0 h1
  · exact exists_755 (by omega) h0 h1
  · exact exists_756 (by omega) h0 h1
  · exact exists_757 (by omega) h0 h1
  · exact exists_758 (by omega) h0 h1
  · exact exists_759 (by omega) h0 h1
  · exact exists_760 (by omega) h0 h1
  · exact exists_761 (by omega) h0 h1
  · exact exists_762 (by omega) h0 h1
  · exact exists_763 (by omega) h0 h1
  · exact exists_764 (by omega) h0 h1
  · exact exists_765 (by omega) h0 h1
  · exact exists_766 (by omega) h0 h1
  · exact exists_767 (by omega) h0 h1
  · exact exists_768 (by omega) h0 h1
  · exact exists_769 (by omega) h0 h1
  · exact exists_770 (by omega) h0 h1
  · exact exists_771 (by omega) h0 h1
  · exact exists_772 (by omega) h0 h1
  · exact exists_773 (by omega) h0 h1
  · exact exists_774 (by omega) h0 h1
  · exact exists_775 (by omega) h0 h1
private theorem block_776_800 (n : ℕ) (hlo : 776 ≤ n) (hhi : n ≤ 800) (h0 : n % 9 = 6) (h1 : ∀ y : ℕ, step y ≠ n) :
    ∃ m : ℕ, 0 < m ∧ m < n ∧ 3 ∣ m ∧ ¬ 9 ∣ m ∧ ∃ i j : ℕ, step^[i] n = step^[j] m := by
  interval_cases n
  · exact exists_776 (by omega) h0 h1
  · exact exists_777 (by omega) h0 h1
  · exact exists_778 (by omega) h0 h1
  · exact exists_779 (by omega) h0 h1
  · exact exists_780 (by omega) h0 h1
  · exact exists_781 (by omega) h0 h1
  · exact exists_782 (by omega) h0 h1
  · exact exists_783 (by omega) h0 h1
  · exact exists_784 (by omega) h0 h1
  · exact exists_785 (by omega) h0 h1
  · exact exists_786 (by omega) h0 h1
  · exact exists_787 (by omega) h0 h1
  · exact exists_788 (by omega) h0 h1
  · exact exists_789 (by omega) h0 h1
  · exact exists_790 (by omega) h0 h1
  · exact exists_791 (by omega) h0 h1
  · exact exists_792 (by omega) h0 h1
  · exact exists_793 (by omega) h0 h1
  · exact exists_794 (by omega) h0 h1
  · exact exists_795 (by omega) h0 h1
  · exact exists_796 (by omega) h0 h1
  · exact exists_797 (by omega) h0 h1
  · exact exists_798 (by omega) h0 h1
  · exact exists_799 (by omega) h0 h1
  · exact exists_800 (by omega) h0 h1
private theorem block_801_825 (n : ℕ) (hlo : 801 ≤ n) (hhi : n ≤ 825) (h0 : n % 9 = 6) (h1 : ∀ y : ℕ, step y ≠ n) :
    ∃ m : ℕ, 0 < m ∧ m < n ∧ 3 ∣ m ∧ ¬ 9 ∣ m ∧ ∃ i j : ℕ, step^[i] n = step^[j] m := by
  interval_cases n
  · exact exists_801 (by omega) h0 h1
  · exact exists_802 (by omega) h0 h1
  · exact exists_803 (by omega) h0 h1
  · exact exists_804 (by omega) h0 h1
  · exact exists_805 (by omega) h0 h1
  · exact exists_806 (by omega) h0 h1
  · exact exists_807 (by omega) h0 h1
  · exact exists_808 (by omega) h0 h1
  · exact exists_809 (by omega) h0 h1
  · exact exists_810 (by omega) h0 h1
  · exact exists_811 (by omega) h0 h1
  · exact exists_812 (by omega) h0 h1
  · exact exists_813 (by omega) h0 h1
  · exact exists_814 (by omega) h0 h1
  · exact exists_815 (by omega) h0 h1
  · exact exists_816 (by omega) h0 h1
  · exact exists_817 (by omega) h0 h1
  · exact exists_818 (by omega) h0 h1
  · exact exists_819 (by omega) h0 h1
  · exact exists_820 (by omega) h0 h1
  · exact exists_821 (by omega) h0 h1
  · exact exists_822 (by omega) h0 h1
  · exact exists_823 (by omega) h0 h1
  · exact exists_824 (by omega) h0 h1
  · exact exists_825 (by omega) h0 h1
private theorem block_826_850 (n : ℕ) (hlo : 826 ≤ n) (hhi : n ≤ 850) (h0 : n % 9 = 6) (h1 : ∀ y : ℕ, step y ≠ n) :
    ∃ m : ℕ, 0 < m ∧ m < n ∧ 3 ∣ m ∧ ¬ 9 ∣ m ∧ ∃ i j : ℕ, step^[i] n = step^[j] m := by
  interval_cases n
  · exact exists_826 (by omega) h0 h1
  · exact exists_827 (by omega) h0 h1
  · exact exists_828 (by omega) h0 h1
  · exact exists_829 (by omega) h0 h1
  · exact exists_830 (by omega) h0 h1
  · exact exists_831 (by omega) h0 h1
  · exact exists_832 (by omega) h0 h1
  · exact exists_833 (by omega) h0 h1
  · exact exists_834 (by omega) h0 h1
  · exact exists_835 (by omega) h0 h1
  · exact exists_836 (by omega) h0 h1
  · exact exists_837 (by omega) h0 h1
  · exact exists_838 (by omega) h0 h1
  · exact exists_839 (by omega) h0 h1
  · exact exists_840 (by omega) h0 h1
  · exact exists_841 (by omega) h0 h1
  · exact exists_842 (by omega) h0 h1
  · exact exists_843 (by omega) h0 h1
  · exact exists_844 (by omega) h0 h1
  · exact exists_845 (by omega) h0 h1
  · exact exists_846 (by omega) h0 h1
  · exact exists_847 (by omega) h0 h1
  · exact exists_848 (by omega) h0 h1
  · exact exists_849 (by omega) h0 h1
  · exact exists_850 (by omega) h0 h1
private theorem block_851_875 (n : ℕ) (hlo : 851 ≤ n) (hhi : n ≤ 875) (h0 : n % 9 = 6) (h1 : ∀ y : ℕ, step y ≠ n) :
    ∃ m : ℕ, 0 < m ∧ m < n ∧ 3 ∣ m ∧ ¬ 9 ∣ m ∧ ∃ i j : ℕ, step^[i] n = step^[j] m := by
  interval_cases n
  · exact exists_851 (by omega) h0 h1
  · exact exists_852 (by omega) h0 h1
  · exact exists_853 (by omega) h0 h1
  · exact exists_854 (by omega) h0 h1
  · exact exists_855 (by omega) h0 h1
  · exact exists_856 (by omega) h0 h1
  · exact exists_857 (by omega) h0 h1
  · exact exists_858 (by omega) h0 h1
  · exact exists_859 (by omega) h0 h1
  · exact exists_860 (by omega) h0 h1
  · exact exists_861 (by omega) h0 h1
  · exact exists_862 (by omega) h0 h1
  · exact exists_863 (by omega) h0 h1
  · exact exists_864 (by omega) h0 h1
  · exact exists_865 (by omega) h0 h1
  · exact exists_866 (by omega) h0 h1
  · exact exists_867 (by omega) h0 h1
  · exact exists_868 (by omega) h0 h1
  · exact exists_869 (by omega) h0 h1
  · exact exists_870 (by omega) h0 h1
  · exact exists_871 (by omega) h0 h1
  · exact exists_872 (by omega) h0 h1
  · exact exists_873 (by omega) h0 h1
  · exact exists_874 (by omega) h0 h1
  · exact exists_875 (by omega) h0 h1
private theorem block_876_900 (n : ℕ) (hlo : 876 ≤ n) (hhi : n ≤ 900) (h0 : n % 9 = 6) (h1 : ∀ y : ℕ, step y ≠ n) :
    ∃ m : ℕ, 0 < m ∧ m < n ∧ 3 ∣ m ∧ ¬ 9 ∣ m ∧ ∃ i j : ℕ, step^[i] n = step^[j] m := by
  interval_cases n
  · exact exists_876 (by omega) h0 h1
  · exact exists_877 (by omega) h0 h1
  · exact exists_878 (by omega) h0 h1
  · exact exists_879 (by omega) h0 h1
  · exact exists_880 (by omega) h0 h1
  · exact exists_881 (by omega) h0 h1
  · exact exists_882 (by omega) h0 h1
  · exact exists_883 (by omega) h0 h1
  · exact exists_884 (by omega) h0 h1
  · exact exists_885 (by omega) h0 h1
  · exact exists_886 (by omega) h0 h1
  · exact exists_887 (by omega) h0 h1
  · exact exists_888 (by omega) h0 h1
  · exact exists_889 (by omega) h0 h1
  · exact exists_890 (by omega) h0 h1
  · exact exists_891 (by omega) h0 h1
  · exact exists_892 (by omega) h0 h1
  · exact exists_893 (by omega) h0 h1
  · exact exists_894 (by omega) h0 h1
  · exact exists_895 (by omega) h0 h1
  · exact exists_896 (by omega) h0 h1
  · exact exists_897 (by omega) h0 h1
  · exact exists_898 (by omega) h0 h1
  · exact exists_899 (by omega) h0 h1
  · exact exists_900 (by omega) h0 h1

private theorem of_range (n : ℕ) (hlo : 751 ≤ n) (hN : n ≤ 900) (h0 : n % 9 = 6) (h1 : ∀ y : ℕ, step y ≠ n) :
    ∃ m : ℕ, 0 < m ∧ m < n ∧ 3 ∣ m ∧ ¬ 9 ∣ m ∧ ∃ i j : ℕ, step^[i] n = step^[j] m := by
  rcases Nat.lt_or_ge n 776 with h776 | h776
  · exact block_751_775 n hlo (Nat.lt_succ_iff.mp h776) h0 h1
  rcases Nat.lt_or_ge n 801 with h801 | h801
  · exact block_776_800 n h776 (Nat.lt_succ_iff.mp h801) h0 h1
  rcases Nat.lt_or_ge n 826 with h826 | h826
  · exact block_801_825 n h801 (Nat.lt_succ_iff.mp h826) h0 h1
  rcases Nat.lt_or_ge n 851 with h851 | h851
  · exact block_826_850 n h826 (Nat.lt_succ_iff.mp h851) h0 h1
  rcases Nat.lt_or_ge n 876 with h876 | h876
  · exact block_851_875 n h851 (Nat.lt_succ_iff.mp h876) h0 h1
  exact block_876_900 n h876 hN h0 h1

def H1 : Prop := ∀ n : ℕ, 750 < n → n ≤ 900 → n % 9 = 6 → (∀ y : ℕ, step y ≠ n) → ∃ m : ℕ, 0 < m ∧ m < n ∧ 3 ∣ m ∧ ¬ 9 ∣ m ∧ ∃ i j : ℕ, step^[i] n = step^[j] m

def H2 : Prop := ∀ n : ℕ, 900 < n → n % 9 = 6 → (∀ y : ℕ, step y ≠ n) → ∃ m : ℕ, 0 < m ∧ m < n ∧ 3 ∣ m ∧ ¬ 9 ∣ m ∧ ∃ i j : ℕ, step^[i] n = step^[j] m

theorem H1_holds : H1 := by
  intro n hlo hhi h0 h1
  have hl : 751 ≤ n := by omega
  exact of_range n hl hhi h0 h1

theorem main : H1 → H2 → OMA.R_oeis_a230107_R1_H2_R1_H3_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 n hlo a0 a1
  by_cases hle : n ≤ 900
  · exact h1 n hlo hle a0 a1
  · exact h2 n (by omega) a0 a1

end OMA.R_oeis_a230107_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1

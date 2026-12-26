import OMAReductions.R_oeis_a230107_R1_H2_R1_H2_R1_H2_R1_H2_R1
import Mathlib

/-! Threshold split for H2 of oeis-a230107.R1.H2.R1.H2.R1.H2.R1.H2.R1 at n = 900 (cases in [751, 900]). -/

namespace OMA.R_oeis_a230107_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

open OMA.S_oeis_a230107

private lemma step_trans {k1 k2 x y z : ℕ} (h1 : step^[k1] x = y) (h2 : step^[k2] y = z) :
    step^[k1 + k2] x = z := by
  rw [add_comm, Function.iterate_add_apply, h1, h2]

private theorem exists_751 (hr : 751 % 9 = 3) (hs : (∀ y : ℕ, step y ≠ 751)) :
    ∃ m : ℕ, 0 < m ∧ m < 751 ∧ 3 ∣ m ∧ ¬ 9 ∣ m ∧ ∃ i j : ℕ, step^[i] 751 = step^[j] m :=
  absurd hr (by decide)
private theorem exists_752 (hr : 752 % 9 = 3) (hs : (∀ y : ℕ, step y ≠ 752)) :
    ∃ m : ℕ, 0 < m ∧ m < 752 ∧ 3 ∣ m ∧ ¬ 9 ∣ m ∧ ∃ i j : ℕ, step^[i] 752 = step^[j] m :=
  absurd hr (by decide)
private theorem exists_753 (hr : 753 % 9 = 3) (hs : (∀ y : ℕ, step y ≠ 753)) :
    ∃ m : ℕ, 0 < m ∧ m < 753 ∧ 3 ∣ m ∧ ¬ 9 ∣ m ∧ ∃ i j : ℕ, step^[i] 753 = step^[j] m :=
  absurd hr (by decide)
private theorem exists_754 (hr : 754 % 9 = 3) (hs : (∀ y : ℕ, step y ≠ 754)) :
    ∃ m : ℕ, 0 < m ∧ m < 754 ∧ 3 ∣ m ∧ ¬ 9 ∣ m ∧ ∃ i j : ℕ, step^[i] 754 = step^[j] m :=
  absurd hr (by decide)
private theorem exists_755 (hr : 755 % 9 = 3) (hs : (∀ y : ℕ, step y ≠ 755)) :
    ∃ m : ℕ, 0 < m ∧ m < 755 ∧ 3 ∣ m ∧ ¬ 9 ∣ m ∧ ∃ i j : ℕ, step^[i] 755 = step^[j] m :=
  absurd hr (by decide)
private theorem exists_756 (hr : 756 % 9 = 3) (hs : (∀ y : ℕ, step y ≠ 756)) :
    ∃ m : ℕ, 0 < m ∧ m < 756 ∧ 3 ∣ m ∧ ¬ 9 ∣ m ∧ ∃ i j : ℕ, step^[i] 756 = step^[j] m :=
  absurd hr (by decide)
private theorem exists_757 (hr : 757 % 9 = 3) (hs : (∀ y : ℕ, step y ≠ 757)) :
    ∃ m : ℕ, 0 < m ∧ m < 757 ∧ 3 ∣ m ∧ ¬ 9 ∣ m ∧ ∃ i j : ℕ, step^[i] 757 = step^[j] m :=
  absurd hr (by decide)
private theorem exists_758 (hr : 758 % 9 = 3) (hs : (∀ y : ℕ, step y ≠ 758)) :
    ∃ m : ℕ, 0 < m ∧ m < 758 ∧ 3 ∣ m ∧ ¬ 9 ∣ m ∧ ∃ i j : ℕ, step^[i] 758 = step^[j] m :=
  absurd hr (by decide)
private theorem exists_759 (hr : 759 % 9 = 3) (hs : (∀ y : ℕ, step y ≠ 759)) :
    ∃ m : ℕ, 0 < m ∧ m < 759 ∧ 3 ∣ m ∧ ¬ 9 ∣ m ∧ ∃ i j : ℕ, step^[i] 759 = step^[j] m :=
  absurd (show step 744 = 759 by decide) (hs 744)
private theorem exists_760 (hr : 760 % 9 = 3) (hs : (∀ y : ℕ, step y ≠ 760)) :
    ∃ m : ℕ, 0 < m ∧ m < 760 ∧ 3 ∣ m ∧ ¬ 9 ∣ m ∧ ∃ i j : ℕ, step^[i] 760 = step^[j] m :=
  absurd hr (by decide)
private theorem exists_761 (hr : 761 % 9 = 3) (hs : (∀ y : ℕ, step y ≠ 761)) :
    ∃ m : ℕ, 0 < m ∧ m < 761 ∧ 3 ∣ m ∧ ¬ 9 ∣ m ∧ ∃ i j : ℕ, step^[i] 761 = step^[j] m :=
  absurd hr (by decide)
private theorem exists_762 (hr : 762 % 9 = 3) (hs : (∀ y : ℕ, step y ≠ 762)) :
    ∃ m : ℕ, 0 < m ∧ m < 762 ∧ 3 ∣ m ∧ ¬ 9 ∣ m ∧ ∃ i j : ℕ, step^[i] 762 = step^[j] m :=
  absurd hr (by decide)
private theorem exists_763 (hr : 763 % 9 = 3) (hs : (∀ y : ℕ, step y ≠ 763)) :
    ∃ m : ℕ, 0 < m ∧ m < 763 ∧ 3 ∣ m ∧ ¬ 9 ∣ m ∧ ∃ i j : ℕ, step^[i] 763 = step^[j] m :=
  absurd hr (by decide)
private theorem exists_764 (hr : 764 % 9 = 3) (hs : (∀ y : ℕ, step y ≠ 764)) :
    ∃ m : ℕ, 0 < m ∧ m < 764 ∧ 3 ∣ m ∧ ¬ 9 ∣ m ∧ ∃ i j : ℕ, step^[i] 764 = step^[j] m :=
  absurd hr (by decide)
private theorem exists_765 (hr : 765 % 9 = 3) (hs : (∀ y : ℕ, step y ≠ 765)) :
    ∃ m : ℕ, 0 < m ∧ m < 765 ∧ 3 ∣ m ∧ ¬ 9 ∣ m ∧ ∃ i j : ℕ, step^[i] 765 = step^[j] m :=
  absurd hr (by decide)
private theorem exists_766 (hr : 766 % 9 = 3) (hs : (∀ y : ℕ, step y ≠ 766)) :
    ∃ m : ℕ, 0 < m ∧ m < 766 ∧ 3 ∣ m ∧ ¬ 9 ∣ m ∧ ∃ i j : ℕ, step^[i] 766 = step^[j] m :=
  absurd hr (by decide)
private theorem exists_767 (hr : 767 % 9 = 3) (hs : (∀ y : ℕ, step y ≠ 767)) :
    ∃ m : ℕ, 0 < m ∧ m < 767 ∧ 3 ∣ m ∧ ¬ 9 ∣ m ∧ ∃ i j : ℕ, step^[i] 767 = step^[j] m :=
  absurd hr (by decide)
private theorem exists_768 (hr : 768 % 9 = 3) (hs : (∀ y : ℕ, step y ≠ 768)) :
    ∃ m : ℕ, 0 < m ∧ m < 768 ∧ 3 ∣ m ∧ ¬ 9 ∣ m ∧ ∃ i j : ℕ, step^[i] 768 = step^[j] m :=
  absurd (show step 753 = 768 by decide) (hs 753)
private theorem exists_769 (hr : 769 % 9 = 3) (hs : (∀ y : ℕ, step y ≠ 769)) :
    ∃ m : ℕ, 0 < m ∧ m < 769 ∧ 3 ∣ m ∧ ¬ 9 ∣ m ∧ ∃ i j : ℕ, step^[i] 769 = step^[j] m :=
  absurd hr (by decide)
private theorem exists_770 (hr : 770 % 9 = 3) (hs : (∀ y : ℕ, step y ≠ 770)) :
    ∃ m : ℕ, 0 < m ∧ m < 770 ∧ 3 ∣ m ∧ ¬ 9 ∣ m ∧ ∃ i j : ℕ, step^[i] 770 = step^[j] m :=
  absurd hr (by decide)
private theorem exists_771 (hr : 771 % 9 = 3) (hs : (∀ y : ℕ, step y ≠ 771)) :
    ∃ m : ℕ, 0 < m ∧ m < 771 ∧ 3 ∣ m ∧ ¬ 9 ∣ m ∧ ∃ i j : ℕ, step^[i] 771 = step^[j] m :=
  absurd hr (by decide)
private theorem exists_772 (hr : 772 % 9 = 3) (hs : (∀ y : ℕ, step y ≠ 772)) :
    ∃ m : ℕ, 0 < m ∧ m < 772 ∧ 3 ∣ m ∧ ¬ 9 ∣ m ∧ ∃ i j : ℕ, step^[i] 772 = step^[j] m :=
  absurd hr (by decide)
private theorem exists_773 (hr : 773 % 9 = 3) (hs : (∀ y : ℕ, step y ≠ 773)) :
    ∃ m : ℕ, 0 < m ∧ m < 773 ∧ 3 ∣ m ∧ ¬ 9 ∣ m ∧ ∃ i j : ℕ, step^[i] 773 = step^[j] m :=
  absurd hr (by decide)
private theorem exists_774 (hr : 774 % 9 = 3) (hs : (∀ y : ℕ, step y ≠ 774)) :
    ∃ m : ℕ, 0 < m ∧ m < 774 ∧ 3 ∣ m ∧ ¬ 9 ∣ m ∧ ∃ i j : ℕ, step^[i] 774 = step^[j] m :=
  absurd hr (by decide)
private theorem exists_775 (hr : 775 % 9 = 3) (hs : (∀ y : ℕ, step y ≠ 775)) :
    ∃ m : ℕ, 0 < m ∧ m < 775 ∧ 3 ∣ m ∧ ¬ 9 ∣ m ∧ ∃ i j : ℕ, step^[i] 775 = step^[j] m :=
  absurd hr (by decide)
private theorem exists_776 (hr : 776 % 9 = 3) (hs : (∀ y : ℕ, step y ≠ 776)) :
    ∃ m : ℕ, 0 < m ∧ m < 776 ∧ 3 ∣ m ∧ ¬ 9 ∣ m ∧ ∃ i j : ℕ, step^[i] 776 = step^[j] m :=
  absurd hr (by decide)
private theorem exists_777 (hr : 777 % 9 = 3) (hs : (∀ y : ℕ, step y ≠ 777)) :
    ∃ m : ℕ, 0 < m ∧ m < 777 ∧ 3 ∣ m ∧ ¬ 9 ∣ m ∧ ∃ i j : ℕ, step^[i] 777 = step^[j] m :=
  absurd (show step 762 = 777 by decide) (hs 762)
private theorem exists_778 (hr : 778 % 9 = 3) (hs : (∀ y : ℕ, step y ≠ 778)) :
    ∃ m : ℕ, 0 < m ∧ m < 778 ∧ 3 ∣ m ∧ ¬ 9 ∣ m ∧ ∃ i j : ℕ, step^[i] 778 = step^[j] m :=
  absurd hr (by decide)
private theorem exists_779 (hr : 779 % 9 = 3) (hs : (∀ y : ℕ, step y ≠ 779)) :
    ∃ m : ℕ, 0 < m ∧ m < 779 ∧ 3 ∣ m ∧ ¬ 9 ∣ m ∧ ∃ i j : ℕ, step^[i] 779 = step^[j] m :=
  absurd hr (by decide)
private theorem exists_780 (hr : 780 % 9 = 3) (hs : (∀ y : ℕ, step y ≠ 780)) :
    ∃ m : ℕ, 0 < m ∧ m < 780 ∧ 3 ∣ m ∧ ¬ 9 ∣ m ∧ ∃ i j : ℕ, step^[i] 780 = step^[j] m :=
  absurd hr (by decide)
private theorem exists_781 (hr : 781 % 9 = 3) (hs : (∀ y : ℕ, step y ≠ 781)) :
    ∃ m : ℕ, 0 < m ∧ m < 781 ∧ 3 ∣ m ∧ ¬ 9 ∣ m ∧ ∃ i j : ℕ, step^[i] 781 = step^[j] m :=
  absurd hr (by decide)
private theorem exists_782 (hr : 782 % 9 = 3) (hs : (∀ y : ℕ, step y ≠ 782)) :
    ∃ m : ℕ, 0 < m ∧ m < 782 ∧ 3 ∣ m ∧ ¬ 9 ∣ m ∧ ∃ i j : ℕ, step^[i] 782 = step^[j] m :=
  absurd hr (by decide)
private theorem exists_783 (hr : 783 % 9 = 3) (hs : (∀ y : ℕ, step y ≠ 783)) :
    ∃ m : ℕ, 0 < m ∧ m < 783 ∧ 3 ∣ m ∧ ¬ 9 ∣ m ∧ ∃ i j : ℕ, step^[i] 783 = step^[j] m :=
  absurd hr (by decide)
private theorem exists_784 (hr : 784 % 9 = 3) (hs : (∀ y : ℕ, step y ≠ 784)) :
    ∃ m : ℕ, 0 < m ∧ m < 784 ∧ 3 ∣ m ∧ ¬ 9 ∣ m ∧ ∃ i j : ℕ, step^[i] 784 = step^[j] m :=
  absurd hr (by decide)
private theorem exists_785 (hr : 785 % 9 = 3) (hs : (∀ y : ℕ, step y ≠ 785)) :
    ∃ m : ℕ, 0 < m ∧ m < 785 ∧ 3 ∣ m ∧ ¬ 9 ∣ m ∧ ∃ i j : ℕ, step^[i] 785 = step^[j] m :=
  absurd hr (by decide)
private theorem exists_786 (hr : 786 % 9 = 3) (hs : (∀ y : ℕ, step y ≠ 786)) :
    ∃ m : ℕ, 0 < m ∧ m < 786 ∧ 3 ∣ m ∧ ¬ 9 ∣ m ∧ ∃ i j : ℕ, step^[i] 786 = step^[j] m :=
  absurd (show step 771 = 786 by decide) (hs 771)
private theorem exists_787 (hr : 787 % 9 = 3) (hs : (∀ y : ℕ, step y ≠ 787)) :
    ∃ m : ℕ, 0 < m ∧ m < 787 ∧ 3 ∣ m ∧ ¬ 9 ∣ m ∧ ∃ i j : ℕ, step^[i] 787 = step^[j] m :=
  absurd hr (by decide)
private theorem exists_788 (hr : 788 % 9 = 3) (hs : (∀ y : ℕ, step y ≠ 788)) :
    ∃ m : ℕ, 0 < m ∧ m < 788 ∧ 3 ∣ m ∧ ¬ 9 ∣ m ∧ ∃ i j : ℕ, step^[i] 788 = step^[j] m :=
  absurd hr (by decide)
private theorem exists_789 (hr : 789 % 9 = 3) (hs : (∀ y : ℕ, step y ≠ 789)) :
    ∃ m : ℕ, 0 < m ∧ m < 789 ∧ 3 ∣ m ∧ ¬ 9 ∣ m ∧ ∃ i j : ℕ, step^[i] 789 = step^[j] m :=
  absurd hr (by decide)
private theorem exists_790 (hr : 790 % 9 = 3) (hs : (∀ y : ℕ, step y ≠ 790)) :
    ∃ m : ℕ, 0 < m ∧ m < 790 ∧ 3 ∣ m ∧ ¬ 9 ∣ m ∧ ∃ i j : ℕ, step^[i] 790 = step^[j] m :=
  absurd hr (by decide)
private theorem exists_791 (hr : 791 % 9 = 3) (hs : (∀ y : ℕ, step y ≠ 791)) :
    ∃ m : ℕ, 0 < m ∧ m < 791 ∧ 3 ∣ m ∧ ¬ 9 ∣ m ∧ ∃ i j : ℕ, step^[i] 791 = step^[j] m :=
  absurd hr (by decide)
private theorem exists_792 (hr : 792 % 9 = 3) (hs : (∀ y : ℕ, step y ≠ 792)) :
    ∃ m : ℕ, 0 < m ∧ m < 792 ∧ 3 ∣ m ∧ ¬ 9 ∣ m ∧ ∃ i j : ℕ, step^[i] 792 = step^[j] m :=
  absurd hr (by decide)
private theorem exists_793 (hr : 793 % 9 = 3) (hs : (∀ y : ℕ, step y ≠ 793)) :
    ∃ m : ℕ, 0 < m ∧ m < 793 ∧ 3 ∣ m ∧ ¬ 9 ∣ m ∧ ∃ i j : ℕ, step^[i] 793 = step^[j] m :=
  absurd hr (by decide)
private theorem exists_794 (hr : 794 % 9 = 3) (hs : (∀ y : ℕ, step y ≠ 794)) :
    ∃ m : ℕ, 0 < m ∧ m < 794 ∧ 3 ∣ m ∧ ¬ 9 ∣ m ∧ ∃ i j : ℕ, step^[i] 794 = step^[j] m :=
  absurd hr (by decide)
private theorem exists_795 (hr : 795 % 9 = 3) (hs : (∀ y : ℕ, step y ≠ 795)) :
    ∃ m : ℕ, 0 < m ∧ m < 795 ∧ 3 ∣ m ∧ ¬ 9 ∣ m ∧ ∃ i j : ℕ, step^[i] 795 = step^[j] m :=
  absurd (show step 780 = 795 by decide) (hs 780)
private theorem exists_796 (hr : 796 % 9 = 3) (hs : (∀ y : ℕ, step y ≠ 796)) :
    ∃ m : ℕ, 0 < m ∧ m < 796 ∧ 3 ∣ m ∧ ¬ 9 ∣ m ∧ ∃ i j : ℕ, step^[i] 796 = step^[j] m :=
  absurd hr (by decide)
private theorem exists_797 (hr : 797 % 9 = 3) (hs : (∀ y : ℕ, step y ≠ 797)) :
    ∃ m : ℕ, 0 < m ∧ m < 797 ∧ 3 ∣ m ∧ ¬ 9 ∣ m ∧ ∃ i j : ℕ, step^[i] 797 = step^[j] m :=
  absurd hr (by decide)
private theorem exists_798 (hr : 798 % 9 = 3) (hs : (∀ y : ℕ, step y ≠ 798)) :
    ∃ m : ℕ, 0 < m ∧ m < 798 ∧ 3 ∣ m ∧ ¬ 9 ∣ m ∧ ∃ i j : ℕ, step^[i] 798 = step^[j] m :=
  absurd hr (by decide)
private theorem exists_799 (hr : 799 % 9 = 3) (hs : (∀ y : ℕ, step y ≠ 799)) :
    ∃ m : ℕ, 0 < m ∧ m < 799 ∧ 3 ∣ m ∧ ¬ 9 ∣ m ∧ ∃ i j : ℕ, step^[i] 799 = step^[j] m :=
  absurd hr (by decide)
private theorem exists_800 (hr : 800 % 9 = 3) (hs : (∀ y : ℕ, step y ≠ 800)) :
    ∃ m : ℕ, 0 < m ∧ m < 800 ∧ 3 ∣ m ∧ ¬ 9 ∣ m ∧ ∃ i j : ℕ, step^[i] 800 = step^[j] m :=
  absurd hr (by decide)
private theorem exists_801 (hr : 801 % 9 = 3) (hs : (∀ y : ℕ, step y ≠ 801)) :
    ∃ m : ℕ, 0 < m ∧ m < 801 ∧ 3 ∣ m ∧ ¬ 9 ∣ m ∧ ∃ i j : ℕ, step^[i] 801 = step^[j] m :=
  absurd hr (by decide)
private theorem exists_802 (hr : 802 % 9 = 3) (hs : (∀ y : ℕ, step y ≠ 802)) :
    ∃ m : ℕ, 0 < m ∧ m < 802 ∧ 3 ∣ m ∧ ¬ 9 ∣ m ∧ ∃ i j : ℕ, step^[i] 802 = step^[j] m :=
  absurd hr (by decide)
private theorem exists_803 (hr : 803 % 9 = 3) (hs : (∀ y : ℕ, step y ≠ 803)) :
    ∃ m : ℕ, 0 < m ∧ m < 803 ∧ 3 ∣ m ∧ ¬ 9 ∣ m ∧ ∃ i j : ℕ, step^[i] 803 = step^[j] m :=
  absurd hr (by decide)
private theorem exists_804 (hr : 804 % 9 = 3) (hs : (∀ y : ℕ, step y ≠ 804)) :
    ∃ m : ℕ, 0 < m ∧ m < 804 ∧ 3 ∣ m ∧ ¬ 9 ∣ m ∧ ∃ i j : ℕ, step^[i] 804 = step^[j] m :=
  by
  refine ⟨3, by norm_num, by norm_num, by norm_num, by norm_num, 15, 83, ?_⟩
  exact ((by decide : step^[15] 804 = 1014)).trans ((step_trans (step_trans (step_trans (by decide : step^[15] 3 = 114) (by decide : step^[15] 114 = 237)) (step_trans (by decide : step^[15] 237 = 420) (by decide : step^[15] 420 = 624))) (step_trans (by decide : step^[15] 624 = 870) (by decide : step^[8] 870 = 1014)))).symm
private theorem exists_805 (hr : 805 % 9 = 3) (hs : (∀ y : ℕ, step y ≠ 805)) :
    ∃ m : ℕ, 0 < m ∧ m < 805 ∧ 3 ∣ m ∧ ¬ 9 ∣ m ∧ ∃ i j : ℕ, step^[i] 805 = step^[j] m :=
  absurd hr (by decide)
private theorem exists_806 (hr : 806 % 9 = 3) (hs : (∀ y : ℕ, step y ≠ 806)) :
    ∃ m : ℕ, 0 < m ∧ m < 806 ∧ 3 ∣ m ∧ ¬ 9 ∣ m ∧ ∃ i j : ℕ, step^[i] 806 = step^[j] m :=
  absurd hr (by decide)
private theorem exists_807 (hr : 807 % 9 = 3) (hs : (∀ y : ℕ, step y ≠ 807)) :
    ∃ m : ℕ, 0 < m ∧ m < 807 ∧ 3 ∣ m ∧ ¬ 9 ∣ m ∧ ∃ i j : ℕ, step^[i] 807 = step^[j] m :=
  absurd hr (by decide)
private theorem exists_808 (hr : 808 % 9 = 3) (hs : (∀ y : ℕ, step y ≠ 808)) :
    ∃ m : ℕ, 0 < m ∧ m < 808 ∧ 3 ∣ m ∧ ¬ 9 ∣ m ∧ ∃ i j : ℕ, step^[i] 808 = step^[j] m :=
  absurd hr (by decide)
private theorem exists_809 (hr : 809 % 9 = 3) (hs : (∀ y : ℕ, step y ≠ 809)) :
    ∃ m : ℕ, 0 < m ∧ m < 809 ∧ 3 ∣ m ∧ ¬ 9 ∣ m ∧ ∃ i j : ℕ, step^[i] 809 = step^[j] m :=
  absurd hr (by decide)
private theorem exists_810 (hr : 810 % 9 = 3) (hs : (∀ y : ℕ, step y ≠ 810)) :
    ∃ m : ℕ, 0 < m ∧ m < 810 ∧ 3 ∣ m ∧ ¬ 9 ∣ m ∧ ∃ i j : ℕ, step^[i] 810 = step^[j] m :=
  absurd hr (by decide)
private theorem exists_811 (hr : 811 % 9 = 3) (hs : (∀ y : ℕ, step y ≠ 811)) :
    ∃ m : ℕ, 0 < m ∧ m < 811 ∧ 3 ∣ m ∧ ¬ 9 ∣ m ∧ ∃ i j : ℕ, step^[i] 811 = step^[j] m :=
  absurd hr (by decide)
private theorem exists_812 (hr : 812 % 9 = 3) (hs : (∀ y : ℕ, step y ≠ 812)) :
    ∃ m : ℕ, 0 < m ∧ m < 812 ∧ 3 ∣ m ∧ ¬ 9 ∣ m ∧ ∃ i j : ℕ, step^[i] 812 = step^[j] m :=
  absurd hr (by decide)
private theorem exists_813 (hr : 813 % 9 = 3) (hs : (∀ y : ℕ, step y ≠ 813)) :
    ∃ m : ℕ, 0 < m ∧ m < 813 ∧ 3 ∣ m ∧ ¬ 9 ∣ m ∧ ∃ i j : ℕ, step^[i] 813 = step^[j] m :=
  absurd (show step 789 = 813 by decide) (hs 789)
private theorem exists_814 (hr : 814 % 9 = 3) (hs : (∀ y : ℕ, step y ≠ 814)) :
    ∃ m : ℕ, 0 < m ∧ m < 814 ∧ 3 ∣ m ∧ ¬ 9 ∣ m ∧ ∃ i j : ℕ, step^[i] 814 = step^[j] m :=
  absurd hr (by decide)
private theorem exists_815 (hr : 815 % 9 = 3) (hs : (∀ y : ℕ, step y ≠ 815)) :
    ∃ m : ℕ, 0 < m ∧ m < 815 ∧ 3 ∣ m ∧ ¬ 9 ∣ m ∧ ∃ i j : ℕ, step^[i] 815 = step^[j] m :=
  absurd hr (by decide)
private theorem exists_816 (hr : 816 % 9 = 3) (hs : (∀ y : ℕ, step y ≠ 816)) :
    ∃ m : ℕ, 0 < m ∧ m < 816 ∧ 3 ∣ m ∧ ¬ 9 ∣ m ∧ ∃ i j : ℕ, step^[i] 816 = step^[j] m :=
  absurd hr (by decide)
private theorem exists_817 (hr : 817 % 9 = 3) (hs : (∀ y : ℕ, step y ≠ 817)) :
    ∃ m : ℕ, 0 < m ∧ m < 817 ∧ 3 ∣ m ∧ ¬ 9 ∣ m ∧ ∃ i j : ℕ, step^[i] 817 = step^[j] m :=
  absurd hr (by decide)
private theorem exists_818 (hr : 818 % 9 = 3) (hs : (∀ y : ℕ, step y ≠ 818)) :
    ∃ m : ℕ, 0 < m ∧ m < 818 ∧ 3 ∣ m ∧ ¬ 9 ∣ m ∧ ∃ i j : ℕ, step^[i] 818 = step^[j] m :=
  absurd hr (by decide)
private theorem exists_819 (hr : 819 % 9 = 3) (hs : (∀ y : ℕ, step y ≠ 819)) :
    ∃ m : ℕ, 0 < m ∧ m < 819 ∧ 3 ∣ m ∧ ¬ 9 ∣ m ∧ ∃ i j : ℕ, step^[i] 819 = step^[j] m :=
  absurd hr (by decide)
private theorem exists_820 (hr : 820 % 9 = 3) (hs : (∀ y : ℕ, step y ≠ 820)) :
    ∃ m : ℕ, 0 < m ∧ m < 820 ∧ 3 ∣ m ∧ ¬ 9 ∣ m ∧ ∃ i j : ℕ, step^[i] 820 = step^[j] m :=
  absurd hr (by decide)
private theorem exists_821 (hr : 821 % 9 = 3) (hs : (∀ y : ℕ, step y ≠ 821)) :
    ∃ m : ℕ, 0 < m ∧ m < 821 ∧ 3 ∣ m ∧ ¬ 9 ∣ m ∧ ∃ i j : ℕ, step^[i] 821 = step^[j] m :=
  absurd hr (by decide)
private theorem exists_822 (hr : 822 % 9 = 3) (hs : (∀ y : ℕ, step y ≠ 822)) :
    ∃ m : ℕ, 0 < m ∧ m < 822 ∧ 3 ∣ m ∧ ¬ 9 ∣ m ∧ ∃ i j : ℕ, step^[i] 822 = step^[j] m :=
  absurd (show step 798 = 822 by decide) (hs 798)
private theorem exists_823 (hr : 823 % 9 = 3) (hs : (∀ y : ℕ, step y ≠ 823)) :
    ∃ m : ℕ, 0 < m ∧ m < 823 ∧ 3 ∣ m ∧ ¬ 9 ∣ m ∧ ∃ i j : ℕ, step^[i] 823 = step^[j] m :=
  absurd hr (by decide)
private theorem exists_824 (hr : 824 % 9 = 3) (hs : (∀ y : ℕ, step y ≠ 824)) :
    ∃ m : ℕ, 0 < m ∧ m < 824 ∧ 3 ∣ m ∧ ¬ 9 ∣ m ∧ ∃ i j : ℕ, step^[i] 824 = step^[j] m :=
  absurd hr (by decide)
private theorem exists_825 (hr : 825 % 9 = 3) (hs : (∀ y : ℕ, step y ≠ 825)) :
    ∃ m : ℕ, 0 < m ∧ m < 825 ∧ 3 ∣ m ∧ ¬ 9 ∣ m ∧ ∃ i j : ℕ, step^[i] 825 = step^[j] m :=
  absurd hr (by decide)
private theorem exists_826 (hr : 826 % 9 = 3) (hs : (∀ y : ℕ, step y ≠ 826)) :
    ∃ m : ℕ, 0 < m ∧ m < 826 ∧ 3 ∣ m ∧ ¬ 9 ∣ m ∧ ∃ i j : ℕ, step^[i] 826 = step^[j] m :=
  absurd hr (by decide)
private theorem exists_827 (hr : 827 % 9 = 3) (hs : (∀ y : ℕ, step y ≠ 827)) :
    ∃ m : ℕ, 0 < m ∧ m < 827 ∧ 3 ∣ m ∧ ¬ 9 ∣ m ∧ ∃ i j : ℕ, step^[i] 827 = step^[j] m :=
  absurd hr (by decide)
private theorem exists_828 (hr : 828 % 9 = 3) (hs : (∀ y : ℕ, step y ≠ 828)) :
    ∃ m : ℕ, 0 < m ∧ m < 828 ∧ 3 ∣ m ∧ ¬ 9 ∣ m ∧ ∃ i j : ℕ, step^[i] 828 = step^[j] m :=
  absurd hr (by decide)
private theorem exists_829 (hr : 829 % 9 = 3) (hs : (∀ y : ℕ, step y ≠ 829)) :
    ∃ m : ℕ, 0 < m ∧ m < 829 ∧ 3 ∣ m ∧ ¬ 9 ∣ m ∧ ∃ i j : ℕ, step^[i] 829 = step^[j] m :=
  absurd hr (by decide)
private theorem exists_830 (hr : 830 % 9 = 3) (hs : (∀ y : ℕ, step y ≠ 830)) :
    ∃ m : ℕ, 0 < m ∧ m < 830 ∧ 3 ∣ m ∧ ¬ 9 ∣ m ∧ ∃ i j : ℕ, step^[i] 830 = step^[j] m :=
  absurd hr (by decide)
private theorem exists_831 (hr : 831 % 9 = 3) (hs : (∀ y : ℕ, step y ≠ 831)) :
    ∃ m : ℕ, 0 < m ∧ m < 831 ∧ 3 ∣ m ∧ ¬ 9 ∣ m ∧ ∃ i j : ℕ, step^[i] 831 = step^[j] m :=
  absurd (show step 816 = 831 by decide) (hs 816)
private theorem exists_832 (hr : 832 % 9 = 3) (hs : (∀ y : ℕ, step y ≠ 832)) :
    ∃ m : ℕ, 0 < m ∧ m < 832 ∧ 3 ∣ m ∧ ¬ 9 ∣ m ∧ ∃ i j : ℕ, step^[i] 832 = step^[j] m :=
  absurd hr (by decide)
private theorem exists_833 (hr : 833 % 9 = 3) (hs : (∀ y : ℕ, step y ≠ 833)) :
    ∃ m : ℕ, 0 < m ∧ m < 833 ∧ 3 ∣ m ∧ ¬ 9 ∣ m ∧ ∃ i j : ℕ, step^[i] 833 = step^[j] m :=
  absurd hr (by decide)
private theorem exists_834 (hr : 834 % 9 = 3) (hs : (∀ y : ℕ, step y ≠ 834)) :
    ∃ m : ℕ, 0 < m ∧ m < 834 ∧ 3 ∣ m ∧ ¬ 9 ∣ m ∧ ∃ i j : ℕ, step^[i] 834 = step^[j] m :=
  absurd hr (by decide)
private theorem exists_835 (hr : 835 % 9 = 3) (hs : (∀ y : ℕ, step y ≠ 835)) :
    ∃ m : ℕ, 0 < m ∧ m < 835 ∧ 3 ∣ m ∧ ¬ 9 ∣ m ∧ ∃ i j : ℕ, step^[i] 835 = step^[j] m :=
  absurd hr (by decide)
private theorem exists_836 (hr : 836 % 9 = 3) (hs : (∀ y : ℕ, step y ≠ 836)) :
    ∃ m : ℕ, 0 < m ∧ m < 836 ∧ 3 ∣ m ∧ ¬ 9 ∣ m ∧ ∃ i j : ℕ, step^[i] 836 = step^[j] m :=
  absurd hr (by decide)
private theorem exists_837 (hr : 837 % 9 = 3) (hs : (∀ y : ℕ, step y ≠ 837)) :
    ∃ m : ℕ, 0 < m ∧ m < 837 ∧ 3 ∣ m ∧ ¬ 9 ∣ m ∧ ∃ i j : ℕ, step^[i] 837 = step^[j] m :=
  absurd hr (by decide)
private theorem exists_838 (hr : 838 % 9 = 3) (hs : (∀ y : ℕ, step y ≠ 838)) :
    ∃ m : ℕ, 0 < m ∧ m < 838 ∧ 3 ∣ m ∧ ¬ 9 ∣ m ∧ ∃ i j : ℕ, step^[i] 838 = step^[j] m :=
  absurd hr (by decide)
private theorem exists_839 (hr : 839 % 9 = 3) (hs : (∀ y : ℕ, step y ≠ 839)) :
    ∃ m : ℕ, 0 < m ∧ m < 839 ∧ 3 ∣ m ∧ ¬ 9 ∣ m ∧ ∃ i j : ℕ, step^[i] 839 = step^[j] m :=
  absurd hr (by decide)
private theorem exists_840 (hr : 840 % 9 = 3) (hs : (∀ y : ℕ, step y ≠ 840)) :
    ∃ m : ℕ, 0 < m ∧ m < 840 ∧ 3 ∣ m ∧ ¬ 9 ∣ m ∧ ∃ i j : ℕ, step^[i] 840 = step^[j] m :=
  absurd (show step 825 = 840 by decide) (hs 825)
private theorem exists_841 (hr : 841 % 9 = 3) (hs : (∀ y : ℕ, step y ≠ 841)) :
    ∃ m : ℕ, 0 < m ∧ m < 841 ∧ 3 ∣ m ∧ ¬ 9 ∣ m ∧ ∃ i j : ℕ, step^[i] 841 = step^[j] m :=
  absurd hr (by decide)
private theorem exists_842 (hr : 842 % 9 = 3) (hs : (∀ y : ℕ, step y ≠ 842)) :
    ∃ m : ℕ, 0 < m ∧ m < 842 ∧ 3 ∣ m ∧ ¬ 9 ∣ m ∧ ∃ i j : ℕ, step^[i] 842 = step^[j] m :=
  absurd hr (by decide)
private theorem exists_843 (hr : 843 % 9 = 3) (hs : (∀ y : ℕ, step y ≠ 843)) :
    ∃ m : ℕ, 0 < m ∧ m < 843 ∧ 3 ∣ m ∧ ¬ 9 ∣ m ∧ ∃ i j : ℕ, step^[i] 843 = step^[j] m :=
  absurd hr (by decide)
private theorem exists_844 (hr : 844 % 9 = 3) (hs : (∀ y : ℕ, step y ≠ 844)) :
    ∃ m : ℕ, 0 < m ∧ m < 844 ∧ 3 ∣ m ∧ ¬ 9 ∣ m ∧ ∃ i j : ℕ, step^[i] 844 = step^[j] m :=
  absurd hr (by decide)
private theorem exists_845 (hr : 845 % 9 = 3) (hs : (∀ y : ℕ, step y ≠ 845)) :
    ∃ m : ℕ, 0 < m ∧ m < 845 ∧ 3 ∣ m ∧ ¬ 9 ∣ m ∧ ∃ i j : ℕ, step^[i] 845 = step^[j] m :=
  absurd hr (by decide)
private theorem exists_846 (hr : 846 % 9 = 3) (hs : (∀ y : ℕ, step y ≠ 846)) :
    ∃ m : ℕ, 0 < m ∧ m < 846 ∧ 3 ∣ m ∧ ¬ 9 ∣ m ∧ ∃ i j : ℕ, step^[i] 846 = step^[j] m :=
  absurd hr (by decide)
private theorem exists_847 (hr : 847 % 9 = 3) (hs : (∀ y : ℕ, step y ≠ 847)) :
    ∃ m : ℕ, 0 < m ∧ m < 847 ∧ 3 ∣ m ∧ ¬ 9 ∣ m ∧ ∃ i j : ℕ, step^[i] 847 = step^[j] m :=
  absurd hr (by decide)
private theorem exists_848 (hr : 848 % 9 = 3) (hs : (∀ y : ℕ, step y ≠ 848)) :
    ∃ m : ℕ, 0 < m ∧ m < 848 ∧ 3 ∣ m ∧ ¬ 9 ∣ m ∧ ∃ i j : ℕ, step^[i] 848 = step^[j] m :=
  absurd hr (by decide)
private theorem exists_849 (hr : 849 % 9 = 3) (hs : (∀ y : ℕ, step y ≠ 849)) :
    ∃ m : ℕ, 0 < m ∧ m < 849 ∧ 3 ∣ m ∧ ¬ 9 ∣ m ∧ ∃ i j : ℕ, step^[i] 849 = step^[j] m :=
  absurd (show step 834 = 849 by decide) (hs 834)
private theorem exists_850 (hr : 850 % 9 = 3) (hs : (∀ y : ℕ, step y ≠ 850)) :
    ∃ m : ℕ, 0 < m ∧ m < 850 ∧ 3 ∣ m ∧ ¬ 9 ∣ m ∧ ∃ i j : ℕ, step^[i] 850 = step^[j] m :=
  absurd hr (by decide)
private theorem exists_851 (hr : 851 % 9 = 3) (hs : (∀ y : ℕ, step y ≠ 851)) :
    ∃ m : ℕ, 0 < m ∧ m < 851 ∧ 3 ∣ m ∧ ¬ 9 ∣ m ∧ ∃ i j : ℕ, step^[i] 851 = step^[j] m :=
  absurd hr (by decide)
private theorem exists_852 (hr : 852 % 9 = 3) (hs : (∀ y : ℕ, step y ≠ 852)) :
    ∃ m : ℕ, 0 < m ∧ m < 852 ∧ 3 ∣ m ∧ ¬ 9 ∣ m ∧ ∃ i j : ℕ, step^[i] 852 = step^[j] m :=
  absurd hr (by decide)
private theorem exists_853 (hr : 853 % 9 = 3) (hs : (∀ y : ℕ, step y ≠ 853)) :
    ∃ m : ℕ, 0 < m ∧ m < 853 ∧ 3 ∣ m ∧ ¬ 9 ∣ m ∧ ∃ i j : ℕ, step^[i] 853 = step^[j] m :=
  absurd hr (by decide)
private theorem exists_854 (hr : 854 % 9 = 3) (hs : (∀ y : ℕ, step y ≠ 854)) :
    ∃ m : ℕ, 0 < m ∧ m < 854 ∧ 3 ∣ m ∧ ¬ 9 ∣ m ∧ ∃ i j : ℕ, step^[i] 854 = step^[j] m :=
  absurd hr (by decide)
private theorem exists_855 (hr : 855 % 9 = 3) (hs : (∀ y : ℕ, step y ≠ 855)) :
    ∃ m : ℕ, 0 < m ∧ m < 855 ∧ 3 ∣ m ∧ ¬ 9 ∣ m ∧ ∃ i j : ℕ, step^[i] 855 = step^[j] m :=
  absurd hr (by decide)
private theorem exists_856 (hr : 856 % 9 = 3) (hs : (∀ y : ℕ, step y ≠ 856)) :
    ∃ m : ℕ, 0 < m ∧ m < 856 ∧ 3 ∣ m ∧ ¬ 9 ∣ m ∧ ∃ i j : ℕ, step^[i] 856 = step^[j] m :=
  absurd hr (by decide)
private theorem exists_857 (hr : 857 % 9 = 3) (hs : (∀ y : ℕ, step y ≠ 857)) :
    ∃ m : ℕ, 0 < m ∧ m < 857 ∧ 3 ∣ m ∧ ¬ 9 ∣ m ∧ ∃ i j : ℕ, step^[i] 857 = step^[j] m :=
  absurd hr (by decide)
private theorem exists_858 (hr : 858 % 9 = 3) (hs : (∀ y : ℕ, step y ≠ 858)) :
    ∃ m : ℕ, 0 < m ∧ m < 858 ∧ 3 ∣ m ∧ ¬ 9 ∣ m ∧ ∃ i j : ℕ, step^[i] 858 = step^[j] m :=
  absurd (show step 843 = 858 by decide) (hs 843)
private theorem exists_859 (hr : 859 % 9 = 3) (hs : (∀ y : ℕ, step y ≠ 859)) :
    ∃ m : ℕ, 0 < m ∧ m < 859 ∧ 3 ∣ m ∧ ¬ 9 ∣ m ∧ ∃ i j : ℕ, step^[i] 859 = step^[j] m :=
  absurd hr (by decide)
private theorem exists_860 (hr : 860 % 9 = 3) (hs : (∀ y : ℕ, step y ≠ 860)) :
    ∃ m : ℕ, 0 < m ∧ m < 860 ∧ 3 ∣ m ∧ ¬ 9 ∣ m ∧ ∃ i j : ℕ, step^[i] 860 = step^[j] m :=
  absurd hr (by decide)
private theorem exists_861 (hr : 861 % 9 = 3) (hs : (∀ y : ℕ, step y ≠ 861)) :
    ∃ m : ℕ, 0 < m ∧ m < 861 ∧ 3 ∣ m ∧ ¬ 9 ∣ m ∧ ∃ i j : ℕ, step^[i] 861 = step^[j] m :=
  absurd hr (by decide)
private theorem exists_862 (hr : 862 % 9 = 3) (hs : (∀ y : ℕ, step y ≠ 862)) :
    ∃ m : ℕ, 0 < m ∧ m < 862 ∧ 3 ∣ m ∧ ¬ 9 ∣ m ∧ ∃ i j : ℕ, step^[i] 862 = step^[j] m :=
  absurd hr (by decide)
private theorem exists_863 (hr : 863 % 9 = 3) (hs : (∀ y : ℕ, step y ≠ 863)) :
    ∃ m : ℕ, 0 < m ∧ m < 863 ∧ 3 ∣ m ∧ ¬ 9 ∣ m ∧ ∃ i j : ℕ, step^[i] 863 = step^[j] m :=
  absurd hr (by decide)
private theorem exists_864 (hr : 864 % 9 = 3) (hs : (∀ y : ℕ, step y ≠ 864)) :
    ∃ m : ℕ, 0 < m ∧ m < 864 ∧ 3 ∣ m ∧ ¬ 9 ∣ m ∧ ∃ i j : ℕ, step^[i] 864 = step^[j] m :=
  absurd hr (by decide)
private theorem exists_865 (hr : 865 % 9 = 3) (hs : (∀ y : ℕ, step y ≠ 865)) :
    ∃ m : ℕ, 0 < m ∧ m < 865 ∧ 3 ∣ m ∧ ¬ 9 ∣ m ∧ ∃ i j : ℕ, step^[i] 865 = step^[j] m :=
  absurd hr (by decide)
private theorem exists_866 (hr : 866 % 9 = 3) (hs : (∀ y : ℕ, step y ≠ 866)) :
    ∃ m : ℕ, 0 < m ∧ m < 866 ∧ 3 ∣ m ∧ ¬ 9 ∣ m ∧ ∃ i j : ℕ, step^[i] 866 = step^[j] m :=
  absurd hr (by decide)
private theorem exists_867 (hr : 867 % 9 = 3) (hs : (∀ y : ℕ, step y ≠ 867)) :
    ∃ m : ℕ, 0 < m ∧ m < 867 ∧ 3 ∣ m ∧ ¬ 9 ∣ m ∧ ∃ i j : ℕ, step^[i] 867 = step^[j] m :=
  absurd (show step 852 = 867 by decide) (hs 852)
private theorem exists_868 (hr : 868 % 9 = 3) (hs : (∀ y : ℕ, step y ≠ 868)) :
    ∃ m : ℕ, 0 < m ∧ m < 868 ∧ 3 ∣ m ∧ ¬ 9 ∣ m ∧ ∃ i j : ℕ, step^[i] 868 = step^[j] m :=
  absurd hr (by decide)
private theorem exists_869 (hr : 869 % 9 = 3) (hs : (∀ y : ℕ, step y ≠ 869)) :
    ∃ m : ℕ, 0 < m ∧ m < 869 ∧ 3 ∣ m ∧ ¬ 9 ∣ m ∧ ∃ i j : ℕ, step^[i] 869 = step^[j] m :=
  absurd hr (by decide)
private theorem exists_870 (hr : 870 % 9 = 3) (hs : (∀ y : ℕ, step y ≠ 870)) :
    ∃ m : ℕ, 0 < m ∧ m < 870 ∧ 3 ∣ m ∧ ¬ 9 ∣ m ∧ ∃ i j : ℕ, step^[i] 870 = step^[j] m :=
  absurd hr (by decide)
private theorem exists_871 (hr : 871 % 9 = 3) (hs : (∀ y : ℕ, step y ≠ 871)) :
    ∃ m : ℕ, 0 < m ∧ m < 871 ∧ 3 ∣ m ∧ ¬ 9 ∣ m ∧ ∃ i j : ℕ, step^[i] 871 = step^[j] m :=
  absurd hr (by decide)
private theorem exists_872 (hr : 872 % 9 = 3) (hs : (∀ y : ℕ, step y ≠ 872)) :
    ∃ m : ℕ, 0 < m ∧ m < 872 ∧ 3 ∣ m ∧ ¬ 9 ∣ m ∧ ∃ i j : ℕ, step^[i] 872 = step^[j] m :=
  absurd hr (by decide)
private theorem exists_873 (hr : 873 % 9 = 3) (hs : (∀ y : ℕ, step y ≠ 873)) :
    ∃ m : ℕ, 0 < m ∧ m < 873 ∧ 3 ∣ m ∧ ¬ 9 ∣ m ∧ ∃ i j : ℕ, step^[i] 873 = step^[j] m :=
  absurd hr (by decide)
private theorem exists_874 (hr : 874 % 9 = 3) (hs : (∀ y : ℕ, step y ≠ 874)) :
    ∃ m : ℕ, 0 < m ∧ m < 874 ∧ 3 ∣ m ∧ ¬ 9 ∣ m ∧ ∃ i j : ℕ, step^[i] 874 = step^[j] m :=
  absurd hr (by decide)
private theorem exists_875 (hr : 875 % 9 = 3) (hs : (∀ y : ℕ, step y ≠ 875)) :
    ∃ m : ℕ, 0 < m ∧ m < 875 ∧ 3 ∣ m ∧ ¬ 9 ∣ m ∧ ∃ i j : ℕ, step^[i] 875 = step^[j] m :=
  absurd hr (by decide)
private theorem exists_876 (hr : 876 % 9 = 3) (hs : (∀ y : ℕ, step y ≠ 876)) :
    ∃ m : ℕ, 0 < m ∧ m < 876 ∧ 3 ∣ m ∧ ¬ 9 ∣ m ∧ ∃ i j : ℕ, step^[i] 876 = step^[j] m :=
  absurd (show step 861 = 876 by decide) (hs 861)
private theorem exists_877 (hr : 877 % 9 = 3) (hs : (∀ y : ℕ, step y ≠ 877)) :
    ∃ m : ℕ, 0 < m ∧ m < 877 ∧ 3 ∣ m ∧ ¬ 9 ∣ m ∧ ∃ i j : ℕ, step^[i] 877 = step^[j] m :=
  absurd hr (by decide)
private theorem exists_878 (hr : 878 % 9 = 3) (hs : (∀ y : ℕ, step y ≠ 878)) :
    ∃ m : ℕ, 0 < m ∧ m < 878 ∧ 3 ∣ m ∧ ¬ 9 ∣ m ∧ ∃ i j : ℕ, step^[i] 878 = step^[j] m :=
  absurd hr (by decide)
private theorem exists_879 (hr : 879 % 9 = 3) (hs : (∀ y : ℕ, step y ≠ 879)) :
    ∃ m : ℕ, 0 < m ∧ m < 879 ∧ 3 ∣ m ∧ ¬ 9 ∣ m ∧ ∃ i j : ℕ, step^[i] 879 = step^[j] m :=
  absurd hr (by decide)
private theorem exists_880 (hr : 880 % 9 = 3) (hs : (∀ y : ℕ, step y ≠ 880)) :
    ∃ m : ℕ, 0 < m ∧ m < 880 ∧ 3 ∣ m ∧ ¬ 9 ∣ m ∧ ∃ i j : ℕ, step^[i] 880 = step^[j] m :=
  absurd hr (by decide)
private theorem exists_881 (hr : 881 % 9 = 3) (hs : (∀ y : ℕ, step y ≠ 881)) :
    ∃ m : ℕ, 0 < m ∧ m < 881 ∧ 3 ∣ m ∧ ¬ 9 ∣ m ∧ ∃ i j : ℕ, step^[i] 881 = step^[j] m :=
  absurd hr (by decide)
private theorem exists_882 (hr : 882 % 9 = 3) (hs : (∀ y : ℕ, step y ≠ 882)) :
    ∃ m : ℕ, 0 < m ∧ m < 882 ∧ 3 ∣ m ∧ ¬ 9 ∣ m ∧ ∃ i j : ℕ, step^[i] 882 = step^[j] m :=
  absurd hr (by decide)
private theorem exists_883 (hr : 883 % 9 = 3) (hs : (∀ y : ℕ, step y ≠ 883)) :
    ∃ m : ℕ, 0 < m ∧ m < 883 ∧ 3 ∣ m ∧ ¬ 9 ∣ m ∧ ∃ i j : ℕ, step^[i] 883 = step^[j] m :=
  absurd hr (by decide)
private theorem exists_884 (hr : 884 % 9 = 3) (hs : (∀ y : ℕ, step y ≠ 884)) :
    ∃ m : ℕ, 0 < m ∧ m < 884 ∧ 3 ∣ m ∧ ¬ 9 ∣ m ∧ ∃ i j : ℕ, step^[i] 884 = step^[j] m :=
  absurd hr (by decide)
private theorem exists_885 (hr : 885 % 9 = 3) (hs : (∀ y : ℕ, step y ≠ 885)) :
    ∃ m : ℕ, 0 < m ∧ m < 885 ∧ 3 ∣ m ∧ ¬ 9 ∣ m ∧ ∃ i j : ℕ, step^[i] 885 = step^[j] m :=
  absurd (show step 870 = 885 by decide) (hs 870)
private theorem exists_886 (hr : 886 % 9 = 3) (hs : (∀ y : ℕ, step y ≠ 886)) :
    ∃ m : ℕ, 0 < m ∧ m < 886 ∧ 3 ∣ m ∧ ¬ 9 ∣ m ∧ ∃ i j : ℕ, step^[i] 886 = step^[j] m :=
  absurd hr (by decide)
private theorem exists_887 (hr : 887 % 9 = 3) (hs : (∀ y : ℕ, step y ≠ 887)) :
    ∃ m : ℕ, 0 < m ∧ m < 887 ∧ 3 ∣ m ∧ ¬ 9 ∣ m ∧ ∃ i j : ℕ, step^[i] 887 = step^[j] m :=
  absurd hr (by decide)
private theorem exists_888 (hr : 888 % 9 = 3) (hs : (∀ y : ℕ, step y ≠ 888)) :
    ∃ m : ℕ, 0 < m ∧ m < 888 ∧ 3 ∣ m ∧ ¬ 9 ∣ m ∧ ∃ i j : ℕ, step^[i] 888 = step^[j] m :=
  absurd hr (by decide)
private theorem exists_889 (hr : 889 % 9 = 3) (hs : (∀ y : ℕ, step y ≠ 889)) :
    ∃ m : ℕ, 0 < m ∧ m < 889 ∧ 3 ∣ m ∧ ¬ 9 ∣ m ∧ ∃ i j : ℕ, step^[i] 889 = step^[j] m :=
  absurd hr (by decide)
private theorem exists_890 (hr : 890 % 9 = 3) (hs : (∀ y : ℕ, step y ≠ 890)) :
    ∃ m : ℕ, 0 < m ∧ m < 890 ∧ 3 ∣ m ∧ ¬ 9 ∣ m ∧ ∃ i j : ℕ, step^[i] 890 = step^[j] m :=
  absurd hr (by decide)
private theorem exists_891 (hr : 891 % 9 = 3) (hs : (∀ y : ℕ, step y ≠ 891)) :
    ∃ m : ℕ, 0 < m ∧ m < 891 ∧ 3 ∣ m ∧ ¬ 9 ∣ m ∧ ∃ i j : ℕ, step^[i] 891 = step^[j] m :=
  absurd hr (by decide)
private theorem exists_892 (hr : 892 % 9 = 3) (hs : (∀ y : ℕ, step y ≠ 892)) :
    ∃ m : ℕ, 0 < m ∧ m < 892 ∧ 3 ∣ m ∧ ¬ 9 ∣ m ∧ ∃ i j : ℕ, step^[i] 892 = step^[j] m :=
  absurd hr (by decide)
private theorem exists_893 (hr : 893 % 9 = 3) (hs : (∀ y : ℕ, step y ≠ 893)) :
    ∃ m : ℕ, 0 < m ∧ m < 893 ∧ 3 ∣ m ∧ ¬ 9 ∣ m ∧ ∃ i j : ℕ, step^[i] 893 = step^[j] m :=
  absurd hr (by decide)
private theorem exists_894 (hr : 894 % 9 = 3) (hs : (∀ y : ℕ, step y ≠ 894)) :
    ∃ m : ℕ, 0 < m ∧ m < 894 ∧ 3 ∣ m ∧ ¬ 9 ∣ m ∧ ∃ i j : ℕ, step^[i] 894 = step^[j] m :=
  by
  refine ⟨3, by norm_num, by norm_num, by norm_num, by norm_num, 9, 83, ?_⟩
  exact ((by decide : step^[9] 894 = 1014)).trans ((step_trans (step_trans (step_trans (by decide : step^[15] 3 = 114) (by decide : step^[15] 114 = 237)) (step_trans (by decide : step^[15] 237 = 420) (by decide : step^[15] 420 = 624))) (step_trans (by decide : step^[15] 624 = 870) (by decide : step^[8] 870 = 1014)))).symm
private theorem exists_895 (hr : 895 % 9 = 3) (hs : (∀ y : ℕ, step y ≠ 895)) :
    ∃ m : ℕ, 0 < m ∧ m < 895 ∧ 3 ∣ m ∧ ¬ 9 ∣ m ∧ ∃ i j : ℕ, step^[i] 895 = step^[j] m :=
  absurd hr (by decide)
private theorem exists_896 (hr : 896 % 9 = 3) (hs : (∀ y : ℕ, step y ≠ 896)) :
    ∃ m : ℕ, 0 < m ∧ m < 896 ∧ 3 ∣ m ∧ ¬ 9 ∣ m ∧ ∃ i j : ℕ, step^[i] 896 = step^[j] m :=
  absurd hr (by decide)
private theorem exists_897 (hr : 897 % 9 = 3) (hs : (∀ y : ℕ, step y ≠ 897)) :
    ∃ m : ℕ, 0 < m ∧ m < 897 ∧ 3 ∣ m ∧ ¬ 9 ∣ m ∧ ∃ i j : ℕ, step^[i] 897 = step^[j] m :=
  absurd hr (by decide)
private theorem exists_898 (hr : 898 % 9 = 3) (hs : (∀ y : ℕ, step y ≠ 898)) :
    ∃ m : ℕ, 0 < m ∧ m < 898 ∧ 3 ∣ m ∧ ¬ 9 ∣ m ∧ ∃ i j : ℕ, step^[i] 898 = step^[j] m :=
  absurd hr (by decide)
private theorem exists_899 (hr : 899 % 9 = 3) (hs : (∀ y : ℕ, step y ≠ 899)) :
    ∃ m : ℕ, 0 < m ∧ m < 899 ∧ 3 ∣ m ∧ ¬ 9 ∣ m ∧ ∃ i j : ℕ, step^[i] 899 = step^[j] m :=
  absurd hr (by decide)
private theorem exists_900 (hr : 900 % 9 = 3) (hs : (∀ y : ℕ, step y ≠ 900)) :
    ∃ m : ℕ, 0 < m ∧ m < 900 ∧ 3 ∣ m ∧ ¬ 9 ∣ m ∧ ∃ i j : ℕ, step^[i] 900 = step^[j] m :=
  absurd hr (by decide)

private theorem block_751_775 (n : ℕ) (hlo : 751 ≤ n) (hhi : n ≤ 775) (h0 : n % 9 = 3) (h1 : (∀ y : ℕ, step y ≠ n)) :
    ∃ m : ℕ, 0 < m ∧ m < n ∧ 3 ∣ m ∧ ¬ 9 ∣ m ∧ ∃ i j : ℕ, step^[i] n = step^[j] m := by
  interval_cases n
  · exact exists_751 h0 h1
  · exact exists_752 h0 h1
  · exact exists_753 h0 h1
  · exact exists_754 h0 h1
  · exact exists_755 h0 h1
  · exact exists_756 h0 h1
  · exact exists_757 h0 h1
  · exact exists_758 h0 h1
  · exact exists_759 h0 h1
  · exact exists_760 h0 h1
  · exact exists_761 h0 h1
  · exact exists_762 h0 h1
  · exact exists_763 h0 h1
  · exact exists_764 h0 h1
  · exact exists_765 h0 h1
  · exact exists_766 h0 h1
  · exact exists_767 h0 h1
  · exact exists_768 h0 h1
  · exact exists_769 h0 h1
  · exact exists_770 h0 h1
  · exact exists_771 h0 h1
  · exact exists_772 h0 h1
  · exact exists_773 h0 h1
  · exact exists_774 h0 h1
  · exact exists_775 h0 h1
private theorem block_776_800 (n : ℕ) (hlo : 776 ≤ n) (hhi : n ≤ 800) (h0 : n % 9 = 3) (h1 : (∀ y : ℕ, step y ≠ n)) :
    ∃ m : ℕ, 0 < m ∧ m < n ∧ 3 ∣ m ∧ ¬ 9 ∣ m ∧ ∃ i j : ℕ, step^[i] n = step^[j] m := by
  interval_cases n
  · exact exists_776 h0 h1
  · exact exists_777 h0 h1
  · exact exists_778 h0 h1
  · exact exists_779 h0 h1
  · exact exists_780 h0 h1
  · exact exists_781 h0 h1
  · exact exists_782 h0 h1
  · exact exists_783 h0 h1
  · exact exists_784 h0 h1
  · exact exists_785 h0 h1
  · exact exists_786 h0 h1
  · exact exists_787 h0 h1
  · exact exists_788 h0 h1
  · exact exists_789 h0 h1
  · exact exists_790 h0 h1
  · exact exists_791 h0 h1
  · exact exists_792 h0 h1
  · exact exists_793 h0 h1
  · exact exists_794 h0 h1
  · exact exists_795 h0 h1
  · exact exists_796 h0 h1
  · exact exists_797 h0 h1
  · exact exists_798 h0 h1
  · exact exists_799 h0 h1
  · exact exists_800 h0 h1
private theorem block_801_825 (n : ℕ) (hlo : 801 ≤ n) (hhi : n ≤ 825) (h0 : n % 9 = 3) (h1 : (∀ y : ℕ, step y ≠ n)) :
    ∃ m : ℕ, 0 < m ∧ m < n ∧ 3 ∣ m ∧ ¬ 9 ∣ m ∧ ∃ i j : ℕ, step^[i] n = step^[j] m := by
  interval_cases n
  · exact exists_801 h0 h1
  · exact exists_802 h0 h1
  · exact exists_803 h0 h1
  · exact exists_804 h0 h1
  · exact exists_805 h0 h1
  · exact exists_806 h0 h1
  · exact exists_807 h0 h1
  · exact exists_808 h0 h1
  · exact exists_809 h0 h1
  · exact exists_810 h0 h1
  · exact exists_811 h0 h1
  · exact exists_812 h0 h1
  · exact exists_813 h0 h1
  · exact exists_814 h0 h1
  · exact exists_815 h0 h1
  · exact exists_816 h0 h1
  · exact exists_817 h0 h1
  · exact exists_818 h0 h1
  · exact exists_819 h0 h1
  · exact exists_820 h0 h1
  · exact exists_821 h0 h1
  · exact exists_822 h0 h1
  · exact exists_823 h0 h1
  · exact exists_824 h0 h1
  · exact exists_825 h0 h1
private theorem block_826_850 (n : ℕ) (hlo : 826 ≤ n) (hhi : n ≤ 850) (h0 : n % 9 = 3) (h1 : (∀ y : ℕ, step y ≠ n)) :
    ∃ m : ℕ, 0 < m ∧ m < n ∧ 3 ∣ m ∧ ¬ 9 ∣ m ∧ ∃ i j : ℕ, step^[i] n = step^[j] m := by
  interval_cases n
  · exact exists_826 h0 h1
  · exact exists_827 h0 h1
  · exact exists_828 h0 h1
  · exact exists_829 h0 h1
  · exact exists_830 h0 h1
  · exact exists_831 h0 h1
  · exact exists_832 h0 h1
  · exact exists_833 h0 h1
  · exact exists_834 h0 h1
  · exact exists_835 h0 h1
  · exact exists_836 h0 h1
  · exact exists_837 h0 h1
  · exact exists_838 h0 h1
  · exact exists_839 h0 h1
  · exact exists_840 h0 h1
  · exact exists_841 h0 h1
  · exact exists_842 h0 h1
  · exact exists_843 h0 h1
  · exact exists_844 h0 h1
  · exact exists_845 h0 h1
  · exact exists_846 h0 h1
  · exact exists_847 h0 h1
  · exact exists_848 h0 h1
  · exact exists_849 h0 h1
  · exact exists_850 h0 h1
private theorem block_851_875 (n : ℕ) (hlo : 851 ≤ n) (hhi : n ≤ 875) (h0 : n % 9 = 3) (h1 : (∀ y : ℕ, step y ≠ n)) :
    ∃ m : ℕ, 0 < m ∧ m < n ∧ 3 ∣ m ∧ ¬ 9 ∣ m ∧ ∃ i j : ℕ, step^[i] n = step^[j] m := by
  interval_cases n
  · exact exists_851 h0 h1
  · exact exists_852 h0 h1
  · exact exists_853 h0 h1
  · exact exists_854 h0 h1
  · exact exists_855 h0 h1
  · exact exists_856 h0 h1
  · exact exists_857 h0 h1
  · exact exists_858 h0 h1
  · exact exists_859 h0 h1
  · exact exists_860 h0 h1
  · exact exists_861 h0 h1
  · exact exists_862 h0 h1
  · exact exists_863 h0 h1
  · exact exists_864 h0 h1
  · exact exists_865 h0 h1
  · exact exists_866 h0 h1
  · exact exists_867 h0 h1
  · exact exists_868 h0 h1
  · exact exists_869 h0 h1
  · exact exists_870 h0 h1
  · exact exists_871 h0 h1
  · exact exists_872 h0 h1
  · exact exists_873 h0 h1
  · exact exists_874 h0 h1
  · exact exists_875 h0 h1
private theorem block_876_900 (n : ℕ) (hlo : 876 ≤ n) (hhi : n ≤ 900) (h0 : n % 9 = 3) (h1 : (∀ y : ℕ, step y ≠ n)) :
    ∃ m : ℕ, 0 < m ∧ m < n ∧ 3 ∣ m ∧ ¬ 9 ∣ m ∧ ∃ i j : ℕ, step^[i] n = step^[j] m := by
  interval_cases n
  · exact exists_876 h0 h1
  · exact exists_877 h0 h1
  · exact exists_878 h0 h1
  · exact exists_879 h0 h1
  · exact exists_880 h0 h1
  · exact exists_881 h0 h1
  · exact exists_882 h0 h1
  · exact exists_883 h0 h1
  · exact exists_884 h0 h1
  · exact exists_885 h0 h1
  · exact exists_886 h0 h1
  · exact exists_887 h0 h1
  · exact exists_888 h0 h1
  · exact exists_889 h0 h1
  · exact exists_890 h0 h1
  · exact exists_891 h0 h1
  · exact exists_892 h0 h1
  · exact exists_893 h0 h1
  · exact exists_894 h0 h1
  · exact exists_895 h0 h1
  · exact exists_896 h0 h1
  · exact exists_897 h0 h1
  · exact exists_898 h0 h1
  · exact exists_899 h0 h1
  · exact exists_900 h0 h1

private theorem of_range (n : ℕ) (hlo : 751 ≤ n) (hN : n ≤ 900) (h0 : n % 9 = 3) (h1 : (∀ y : ℕ, step y ≠ n)) :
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

def H1 : Prop := ∀ n : ℕ, 750 < n → n ≤ 900 → n % 9 = 3 → (∀ y : ℕ, step y ≠ n) → ∃ m : ℕ, 0 < m ∧ m < n ∧ 3 ∣ m ∧ ¬ 9 ∣ m ∧ ∃ i j : ℕ, step^[i] n = step^[j] m

def H2 : Prop := ∀ n : ℕ, 900 < n → n % 9 = 3 → (∀ y : ℕ, step y ≠ n) → ∃ m : ℕ, 0 < m ∧ m < n ∧ 3 ∣ m ∧ ¬ 9 ∣ m ∧ ∃ i j : ℕ, step^[i] n = step^[j] m

theorem H1_holds : H1 := by
  intro n hlo hhi h0 h1
  have hl : 751 ≤ n := by omega
  exact of_range n hl hhi h0 h1

theorem main : H1 → H2 → OMA.R_oeis_a230107_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 n hlo a0 a1
  by_cases hle : n ≤ 900
  · exact h1 n hlo hle a0 a1
  · exact h2 n (by omega) a0 a1

end OMA.R_oeis_a230107_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

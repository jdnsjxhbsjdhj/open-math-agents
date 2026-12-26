import OMAReductions.R_oeis_a271778_R1_H2_R1_H1_R1_H2_R1
import Mathlib

/-! Threshold split for H2 of oeis-a271778.R1.H2.R1.H1.R1.H2.R1 at n = 900 (cases in [751, 900]). -/

namespace OMA.R_oeis_a271778_R1_H2_R1_H1_R1_H2_R1_H2_R1

private theorem exists_751 (ho : 751 % 2 = 1) :
    ∃ x y z w : ℕ, 751 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  ⟨1, 5, 25, 10, by norm_num, ⟨49, by norm_num⟩⟩
private theorem exists_752 (ho : 752 % 2 = 1) :
    ∃ x y z w : ℕ, 752 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_753 (ho : 753 % 2 = 1) :
    ∃ x y z w : ℕ, 753 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  ⟨2, 24, 2, 13, by norm_num, ⟨20, by norm_num⟩⟩
private theorem exists_754 (ho : 754 % 2 = 1) :
    ∃ x y z w : ℕ, 754 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_755 (ho : 755 % 2 = 1) :
    ∃ x y z w : ℕ, 755 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  ⟨0, 23, 15, 1, by norm_num, ⟨52, by norm_num⟩⟩
private theorem exists_756 (ho : 756 % 2 = 1) :
    ∃ x y z w : ℕ, 756 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_757 (ho : 757 % 2 = 1) :
    ∃ x y z w : ℕ, 757 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  ⟨1, 12, 24, 6, by norm_num, ⟨55, by norm_num⟩⟩
private theorem exists_758 (ho : 758 % 2 = 1) :
    ∃ x y z w : ℕ, 758 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_759 (ho : 759 % 2 = 1) :
    ∃ x y z w : ℕ, 759 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  ⟨1, 15, 22, 7, by norm_num, ⟨52, by norm_num⟩⟩
private theorem exists_760 (ho : 760 % 2 = 1) :
    ∃ x y z w : ℕ, 760 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_761 (ho : 761 % 2 = 1) :
    ∃ x y z w : ℕ, 761 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  ⟨0, 22, 9, 14, by norm_num, ⟨17, by norm_num⟩⟩
private theorem exists_762 (ho : 762 % 2 = 1) :
    ∃ x y z w : ℕ, 762 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_763 (ho : 763 % 2 = 1) :
    ∃ x y z w : ℕ, 763 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  ⟨4, 19, 19, 5, by norm_num, ⟨52, by norm_num⟩⟩
private theorem exists_764 (ho : 764 % 2 = 1) :
    ∃ x y z w : ℕ, 764 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_765 (ho : 765 % 2 = 1) :
    ∃ x y z w : ℕ, 765 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  ⟨6, 12, 21, 12, by norm_num, ⟨39, by norm_num⟩⟩
private theorem exists_766 (ho : 766 % 2 = 1) :
    ∃ x y z w : ℕ, 766 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_767 (ho : 767 % 2 = 1) :
    ∃ x y z w : ℕ, 767 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  ⟨6, 25, 9, 5, by norm_num, ⟨46, by norm_num⟩⟩
private theorem exists_768 (ho : 768 % 2 = 1) :
    ∃ x y z w : ℕ, 768 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_769 (ho : 769 % 2 = 1) :
    ∃ x y z w : ℕ, 769 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  ⟨0, 6, 27, 2, by norm_num, ⟨61, by norm_num⟩⟩
private theorem exists_770 (ho : 770 % 2 = 1) :
    ∃ x y z w : ℕ, 770 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_771 (ho : 771 % 2 = 1) :
    ∃ x y z w : ℕ, 771 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  ⟨1, 25, 1, 12, by norm_num, ⟨27, by norm_num⟩⟩
private theorem exists_772 (ho : 772 % 2 = 1) :
    ∃ x y z w : ℕ, 772 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_773 (ho : 773 % 2 = 1) :
    ∃ x y z w : ℕ, 773 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  ⟨6, 12, 23, 8, by norm_num, ⟨51, by norm_num⟩⟩
private theorem exists_774 (ho : 774 % 2 = 1) :
    ∃ x y z w : ℕ, 774 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_775 (ho : 775 % 2 = 1) :
    ∃ x y z w : ℕ, 775 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  ⟨1, 7, 23, 14, by norm_num, ⟨35, by norm_num⟩⟩
private theorem exists_776 (ho : 776 % 2 = 1) :
    ∃ x y z w : ℕ, 776 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_777 (ho : 777 % 2 = 1) :
    ∃ x y z w : ℕ, 777 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  ⟨2, 24, 1, 14, by norm_num, ⟨13, by norm_num⟩⟩
private theorem exists_778 (ho : 778 % 2 = 1) :
    ∃ x y z w : ℕ, 778 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_779 (ho : 779 % 2 = 1) :
    ∃ x y z w : ℕ, 779 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  ⟨3, 15, 17, 16, by norm_num, ⟨9, by norm_num⟩⟩
private theorem exists_780 (ho : 780 % 2 = 1) :
    ∃ x y z w : ℕ, 780 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_781 (ho : 781 % 2 = 1) :
    ∃ x y z w : ℕ, 781 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  ⟨1, 14, 22, 10, by norm_num, ⟨47, by norm_num⟩⟩
private theorem exists_782 (ho : 782 % 2 = 1) :
    ∃ x y z w : ℕ, 782 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_783 (ho : 783 % 2 = 1) :
    ∃ x y z w : ℕ, 783 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  ⟨1, 27, 7, 2, by norm_num, ⟨49, by norm_num⟩⟩
private theorem exists_784 (ho : 784 % 2 = 1) :
    ∃ x y z w : ℕ, 784 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_785 (ho : 785 % 2 = 1) :
    ∃ x y z w : ℕ, 785 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  ⟨3, 14, 18, 16, by norm_num, ⟨13, by norm_num⟩⟩
private theorem exists_786 (ho : 786 % 2 = 1) :
    ∃ x y z w : ℕ, 786 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_787 (ho : 787 % 2 = 1) :
    ∃ x y z w : ℕ, 787 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  ⟨7, 3, 27, 0, by norm_num, ⟨61, by norm_num⟩⟩
private theorem exists_788 (ho : 788 % 2 = 1) :
    ∃ x y z w : ℕ, 788 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_789 (ho : 789 % 2 = 1) :
    ∃ x y z w : ℕ, 789 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  ⟨2, 4, 25, 12, by norm_num, ⟨45, by norm_num⟩⟩
private theorem exists_790 (ho : 790 % 2 = 1) :
    ∃ x y z w : ℕ, 790 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_791 (ho : 791 % 2 = 1) :
    ∃ x y z w : ℕ, 791 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  ⟨1, 27, 5, 6, by norm_num, ⟨45, by norm_num⟩⟩
private theorem exists_792 (ho : 792 % 2 = 1) :
    ∃ x y z w : ℕ, 792 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_793 (ho : 793 % 2 = 1) :
    ∃ x y z w : ℕ, 793 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  ⟨1, 26, 10, 4, by norm_num, ⟨49, by norm_num⟩⟩
private theorem exists_794 (ho : 794 % 2 = 1) :
    ∃ x y z w : ℕ, 794 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_795 (ho : 795 % 2 = 1) :
    ∃ x y z w : ℕ, 795 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  ⟨0, 7, 25, 11, by norm_num, ⟨48, by norm_num⟩⟩
private theorem exists_796 (ho : 796 % 2 = 1) :
    ∃ x y z w : ℕ, 796 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_797 (ho : 797 % 2 = 1) :
    ∃ x y z w : ℕ, 797 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  ⟨2, 28, 3, 0, by norm_num, ⟨49, by norm_num⟩⟩
private theorem exists_798 (ho : 798 % 2 = 1) :
    ∃ x y z w : ℕ, 798 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_799 (ho : 799 % 2 = 1) :
    ∃ x y z w : ℕ, 799 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  ⟨2, 25, 7, 11, by norm_num, ⟨34, by norm_num⟩⟩
private theorem exists_800 (ho : 800 % 2 = 1) :
    ∃ x y z w : ℕ, 800 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_801 (ho : 801 % 2 = 1) :
    ∃ x y z w : ℕ, 801 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  ⟨0, 26, 11, 2, by norm_num, ⟨51, by norm_num⟩⟩
private theorem exists_802 (ho : 802 % 2 = 1) :
    ∃ x y z w : ℕ, 802 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_803 (ho : 803 % 2 = 1) :
    ∃ x y z w : ℕ, 803 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  ⟨4, 11, 21, 15, by norm_num, ⟨28, by norm_num⟩⟩
private theorem exists_804 (ho : 804 % 2 = 1) :
    ∃ x y z w : ℕ, 804 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_805 (ho : 805 % 2 = 1) :
    ∃ x y z w : ℕ, 805 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  ⟨0, 18, 15, 16, by norm_num, ⟨7, by norm_num⟩⟩
private theorem exists_806 (ho : 806 % 2 = 1) :
    ∃ x y z w : ℕ, 806 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_807 (ho : 807 % 2 = 1) :
    ∃ x y z w : ℕ, 807 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  ⟨2, 23, 7, 15, by norm_num, ⟨6, by norm_num⟩⟩
private theorem exists_808 (ho : 808 % 2 = 1) :
    ∃ x y z w : ℕ, 808 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_809 (ho : 809 % 2 = 1) :
    ∃ x y z w : ℕ, 809 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  ⟨6, 0, 22, 17, by norm_num, ⟨12, by norm_num⟩⟩
private theorem exists_810 (ho : 810 % 2 = 1) :
    ∃ x y z w : ℕ, 810 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_811 (ho : 811 % 2 = 1) :
    ∃ x y z w : ℕ, 811 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  ⟨5, 1, 23, 16, by norm_num, ⟨25, by norm_num⟩⟩
private theorem exists_812 (ho : 812 % 2 = 1) :
    ∃ x y z w : ℕ, 812 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_813 (ho : 813 % 2 = 1) :
    ∃ x y z w : ℕ, 813 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  ⟨11, 16, 20, 6, by norm_num, ⟨51, by norm_num⟩⟩
private theorem exists_814 (ho : 814 % 2 = 1) :
    ∃ x y z w : ℕ, 814 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_815 (ho : 815 % 2 = 1) :
    ∃ x y z w : ℕ, 815 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  ⟨6, 23, 9, 13, by norm_num, ⟨26, by norm_num⟩⟩
private theorem exists_816 (ho : 816 % 2 = 1) :
    ∃ x y z w : ℕ, 816 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_817 (ho : 817 % 2 = 1) :
    ∃ x y z w : ℕ, 817 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  ⟨4, 6, 27, 6, by norm_num, ⟨59, by norm_num⟩⟩
private theorem exists_818 (ho : 818 % 2 = 1) :
    ∃ x y z w : ℕ, 818 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_819 (ho : 819 % 2 = 1) :
    ∃ x y z w : ℕ, 819 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  ⟨0, 13, 19, 17, by norm_num, ⟨0, by norm_num⟩⟩
private theorem exists_820 (ho : 820 % 2 = 1) :
    ∃ x y z w : ℕ, 820 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_821 (ho : 821 % 2 = 1) :
    ∃ x y z w : ℕ, 821 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  ⟨8, 26, 0, 9, by norm_num, ⟨38, by norm_num⟩⟩
private theorem exists_822 (ho : 822 % 2 = 1) :
    ∃ x y z w : ℕ, 822 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_823 (ho : 823 % 2 = 1) :
    ∃ x y z w : ℕ, 823 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  ⟨1, 7, 22, 17, by norm_num, ⟨16, by norm_num⟩⟩
private theorem exists_824 (ho : 824 % 2 = 1) :
    ∃ x y z w : ℕ, 824 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_825 (ho : 825 % 2 = 1) :
    ∃ x y z w : ℕ, 825 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  ⟨7, 6, 22, 16, by norm_num, ⟨23, by norm_num⟩⟩
private theorem exists_826 (ho : 826 % 2 = 1) :
    ∃ x y z w : ℕ, 826 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_827 (ho : 827 % 2 = 1) :
    ∃ x y z w : ℕ, 827 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  ⟨1, 5, 24, 15, by norm_num, ⟨34, by norm_num⟩⟩
private theorem exists_828 (ho : 828 % 2 = 1) :
    ∃ x y z w : ℕ, 828 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_829 (ho : 829 % 2 = 1) :
    ∃ x y z w : ℕ, 829 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  ⟨2, 20, 13, 16, by norm_num, ⟨1, by norm_num⟩⟩
private theorem exists_830 (ho : 830 % 2 = 1) :
    ∃ x y z w : ℕ, 830 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_831 (ho : 831 % 2 = 1) :
    ∃ x y z w : ℕ, 831 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  ⟨5, 21, 13, 14, by norm_num, ⟨25, by norm_num⟩⟩
private theorem exists_832 (ho : 832 % 2 = 1) :
    ∃ x y z w : ℕ, 832 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_833 (ho : 833 % 2 = 1) :
    ∃ x y z w : ℕ, 833 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  ⟨0, 14, 21, 14, by norm_num, ⟨35, by norm_num⟩⟩
private theorem exists_834 (ho : 834 % 2 = 1) :
    ∃ x y z w : ℕ, 834 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_835 (ho : 835 % 2 = 1) :
    ∃ x y z w : ℕ, 835 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  ⟨3, 15, 24, 5, by norm_num, ⟨58, by norm_num⟩⟩
private theorem exists_836 (ho : 836 % 2 = 1) :
    ∃ x y z w : ℕ, 836 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_837 (ho : 837 % 2 = 1) :
    ∃ x y z w : ℕ, 837 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  ⟨2, 28, 7, 0, by norm_num, ⟨51, by norm_num⟩⟩
private theorem exists_838 (ho : 838 % 2 = 1) :
    ∃ x y z w : ℕ, 838 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_839 (ho : 839 % 2 = 1) :
    ∃ x y z w : ℕ, 839 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  ⟨2, 23, 9, 15, by norm_num, ⟨14, by norm_num⟩⟩
private theorem exists_840 (ho : 840 % 2 = 1) :
    ∃ x y z w : ℕ, 840 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_841 (ho : 841 % 2 = 1) :
    ∃ x y z w : ℕ, 841 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  ⟨3, 0, 24, 16, by norm_num, ⟨29, by norm_num⟩⟩
private theorem exists_842 (ho : 842 % 2 = 1) :
    ∃ x y z w : ℕ, 842 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_843 (ho : 843 % 2 = 1) :
    ∃ x y z w : ℕ, 843 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  ⟨1, 27, 8, 7, by norm_num, ⟨46, by norm_num⟩⟩
private theorem exists_844 (ho : 844 % 2 = 1) :
    ∃ x y z w : ℕ, 844 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_845 (ho : 845 % 2 = 1) :
    ∃ x y z w : ℕ, 845 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  ⟨0, 26, 0, 13, by norm_num, ⟨26, by norm_num⟩⟩
private theorem exists_846 (ho : 846 % 2 = 1) :
    ∃ x y z w : ℕ, 846 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_847 (ho : 847 % 2 = 1) :
    ∃ x y z w : ℕ, 847 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  ⟨1, 19, 17, 14, by norm_num, ⟨31, by norm_num⟩⟩
private theorem exists_848 (ho : 848 % 2 = 1) :
    ∃ x y z w : ℕ, 848 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_849 (ho : 849 % 2 = 1) :
    ∃ x y z w : ℕ, 849 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  ⟨0, 22, 13, 14, by norm_num, ⟨27, by norm_num⟩⟩
private theorem exists_850 (ho : 850 % 2 = 1) :
    ∃ x y z w : ℕ, 850 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_851 (ho : 851 % 2 = 1) :
    ∃ x y z w : ℕ, 851 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  ⟨0, 11, 21, 17, by norm_num, ⟨16, by norm_num⟩⟩
private theorem exists_852 (ho : 852 % 2 = 1) :
    ∃ x y z w : ℕ, 852 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_853 (ho : 853 % 2 = 1) :
    ∃ x y z w : ℕ, 853 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  ⟨2, 28, 1, 8, by norm_num, ⟨43, by norm_num⟩⟩
private theorem exists_854 (ho : 854 % 2 = 1) :
    ∃ x y z w : ℕ, 854 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_855 (ho : 855 % 2 = 1) :
    ∃ x y z w : ℕ, 855 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  ⟨3, 21, 18, 9, by norm_num, ⟨48, by norm_num⟩⟩
private theorem exists_856 (ho : 856 % 2 = 1) :
    ∃ x y z w : ℕ, 856 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_857 (ho : 857 % 2 = 1) :
    ∃ x y z w : ℕ, 857 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  ⟨3, 28, 0, 8, by norm_num, ⟨43, by norm_num⟩⟩
private theorem exists_858 (ho : 858 % 2 = 1) :
    ∃ x y z w : ℕ, 858 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_859 (ho : 859 % 2 = 1) :
    ∃ x y z w : ℕ, 859 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  ⟨0, 3, 27, 11, by norm_num, ⟨52, by norm_num⟩⟩
private theorem exists_860 (ho : 860 % 2 = 1) :
    ∃ x y z w : ℕ, 860 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_861 (ho : 861 % 2 = 1) :
    ∃ x y z w : ℕ, 861 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  ⟨0, 22, 11, 16, by norm_num, ⟨3, by norm_num⟩⟩
private theorem exists_862 (ho : 862 % 2 = 1) :
    ∃ x y z w : ℕ, 862 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_863 (ho : 863 % 2 = 1) :
    ∃ x y z w : ℕ, 863 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  ⟨1, 3, 23, 18, by norm_num, ⟨9, by norm_num⟩⟩
private theorem exists_864 (ho : 864 % 2 = 1) :
    ∃ x y z w : ℕ, 864 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_865 (ho : 865 % 2 = 1) :
    ∃ x y z w : ℕ, 865 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  ⟨2, 4, 29, 2, by norm_num, ⟨65, by norm_num⟩⟩
private theorem exists_866 (ho : 866 % 2 = 1) :
    ∃ x y z w : ℕ, 866 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_867 (ho : 867 % 2 = 1) :
    ∃ x y z w : ℕ, 867 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  ⟨0, 17, 17, 17, by norm_num, ⟨0, by norm_num⟩⟩
private theorem exists_868 (ho : 868 % 2 = 1) :
    ∃ x y z w : ℕ, 868 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_869 (ho : 869 % 2 = 1) :
    ∃ x y z w : ℕ, 869 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  ⟨5, 22, 18, 6, by norm_num, ⟨53, by norm_num⟩⟩
private theorem exists_870 (ho : 870 % 2 = 1) :
    ∃ x y z w : ℕ, 870 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_871 (ho : 871 % 2 = 1) :
    ∃ x y z w : ℕ, 871 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  ⟨2, 7, 23, 17, by norm_num, ⟨22, by norm_num⟩⟩
private theorem exists_872 (ho : 872 % 2 = 1) :
    ∃ x y z w : ℕ, 872 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_873 (ho : 873 % 2 = 1) :
    ∃ x y z w : ℕ, 873 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  ⟨1, 14, 26, 0, by norm_num, ⟨63, by norm_num⟩⟩
private theorem exists_874 (ho : 874 % 2 = 1) :
    ∃ x y z w : ℕ, 874 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_875 (ho : 875 % 2 = 1) :
    ∃ x y z w : ℕ, 875 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  ⟨0, 15, 25, 5, by norm_num, ⟨60, by norm_num⟩⟩
private theorem exists_876 (ho : 876 % 2 = 1) :
    ∃ x y z w : ℕ, 876 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_877 (ho : 877 % 2 = 1) :
    ∃ x y z w : ℕ, 877 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  ⟨2, 16, 19, 16, by norm_num, ⟨23, by norm_num⟩⟩
private theorem exists_878 (ho : 878 % 2 = 1) :
    ∃ x y z w : ℕ, 878 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_879 (ho : 879 % 2 = 1) :
    ∃ x y z w : ℕ, 879 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  ⟨5, 1, 23, 18, by norm_num, ⟨9, by norm_num⟩⟩
private theorem exists_880 (ho : 880 % 2 = 1) :
    ∃ x y z w : ℕ, 880 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_881 (ho : 881 % 2 = 1) :
    ∃ x y z w : ℕ, 881 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  ⟨15, 24, 4, 8, by norm_num, ⟨39, by norm_num⟩⟩
private theorem exists_882 (ho : 882 % 2 = 1) :
    ∃ x y z w : ℕ, 882 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_883 (ho : 883 % 2 = 1) :
    ∃ x y z w : ℕ, 883 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  ⟨1, 19, 20, 11, by norm_num, ⟨46, by norm_num⟩⟩
private theorem exists_884 (ho : 884 % 2 = 1) :
    ∃ x y z w : ℕ, 884 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_885 (ho : 885 % 2 = 1) :
    ∃ x y z w : ℕ, 885 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  ⟨0, 2, 25, 16, by norm_num, ⟨33, by norm_num⟩⟩
private theorem exists_886 (ho : 886 % 2 = 1) :
    ∃ x y z w : ℕ, 886 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_887 (ho : 887 % 2 = 1) :
    ∃ x y z w : ℕ, 887 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  ⟨1, 11, 27, 6, by norm_num, ⟨61, by norm_num⟩⟩
private theorem exists_888 (ho : 888 % 2 = 1) :
    ∃ x y z w : ℕ, 888 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_889 (ho : 889 % 2 = 1) :
    ∃ x y z w : ℕ, 889 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  ⟨5, 4, 28, 8, by norm_num, ⟨59, by norm_num⟩⟩
private theorem exists_890 (ho : 890 % 2 = 1) :
    ∃ x y z w : ℕ, 890 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_891 (ho : 891 % 2 = 1) :
    ∃ x y z w : ℕ, 891 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  ⟨3, 1, 25, 16, by norm_num, ⟨33, by norm_num⟩⟩
private theorem exists_892 (ho : 892 % 2 = 1) :
    ∃ x y z w : ℕ, 892 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_893 (ho : 893 % 2 = 1) :
    ∃ x y z w : ℕ, 893 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  ⟨0, 14, 24, 11, by norm_num, ⟨50, by norm_num⟩⟩
private theorem exists_894 (ho : 894 % 2 = 1) :
    ∃ x y z w : ℕ, 894 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_895 (ho : 895 % 2 = 1) :
    ∃ x y z w : ℕ, 895 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  ⟨1, 25, 10, 13, by norm_num, ⟨32, by norm_num⟩⟩
private theorem exists_896 (ho : 896 % 2 = 1) :
    ∃ x y z w : ℕ, 896 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_897 (ho : 897 % 2 = 1) :
    ∃ x y z w : ℕ, 897 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  ⟨1, 24, 8, 16, by norm_num, ⟨1, by norm_num⟩⟩
private theorem exists_898 (ho : 898 % 2 = 1) :
    ∃ x y z w : ℕ, 898 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_899 (ho : 899 % 2 = 1) :
    ∃ x y z w : ℕ, 899 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  ⟨0, 9, 23, 17, by norm_num, ⟨24, by norm_num⟩⟩
private theorem exists_900 (ho : 900 % 2 = 1) :
    ∃ x y z w : ℕ, 900 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)

private theorem block_751_775 (n : ℕ) (hlo : 751 ≤ n) (hhi : n ≤ 775) (h0 : n % 2 = 1) :
    ∃ x y z w : ℕ, n = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) := by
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
private theorem block_776_800 (n : ℕ) (hlo : 776 ≤ n) (hhi : n ≤ 800) (h0 : n % 2 = 1) :
    ∃ x y z w : ℕ, n = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) := by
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
private theorem block_801_825 (n : ℕ) (hlo : 801 ≤ n) (hhi : n ≤ 825) (h0 : n % 2 = 1) :
    ∃ x y z w : ℕ, n = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) := by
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
private theorem block_826_850 (n : ℕ) (hlo : 826 ≤ n) (hhi : n ≤ 850) (h0 : n % 2 = 1) :
    ∃ x y z w : ℕ, n = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) := by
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
private theorem block_851_875 (n : ℕ) (hlo : 851 ≤ n) (hhi : n ≤ 875) (h0 : n % 2 = 1) :
    ∃ x y z w : ℕ, n = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) := by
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
private theorem block_876_900 (n : ℕ) (hlo : 876 ≤ n) (hhi : n ≤ 900) (h0 : n % 2 = 1) :
    ∃ x y z w : ℕ, n = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) := by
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

private theorem of_range (n : ℕ) (hlo : 751 ≤ n) (hN : n ≤ 900) (h0 : n % 2 = 1) :
    ∃ x y z w : ℕ, n = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) := by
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

def H1 : Prop := ∀ n : ℕ, 750 < n → n ≤ 900 → n % 2 = 1 → ∃ x y z w : ℕ, n = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ)

def H2 : Prop := ∀ n : ℕ, 900 < n → n % 2 = 1 → ∃ x y z w : ℕ, n = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ)

theorem H1_holds : H1 := by
  intro n hlo hhi h0
  have hl : 751 ≤ n := by omega
  exact of_range n hl hhi h0

theorem main : H1 → H2 → OMA.R_oeis_a271778_R1_H2_R1_H1_R1_H2_R1.H2 := by
  intro h1 h2 n hlo a0
  by_cases hle : n ≤ 900
  · exact h1 n hlo hle a0
  · exact h2 n (by omega) a0

end OMA.R_oeis_a271778_R1_H2_R1_H1_R1_H2_R1_H2_R1

import OMAReductions.R_oeis_a306606_R1_H2_R1_H2_R1_H2_R1
import Mathlib

/-! Threshold split for H2 of oeis-a306606.R1.H2.R1.H2.R1.H2.R1 at n = 900 (cases in [751, 900]). -/

namespace OMA.R_oeis_a306606_R1_H2_R1_H2_R1_H2_R1_H2_R1

open OMA.S_oeis_a306606

private theorem exists_751 (h0 : 0 < 751) :
    ∃ w x : ℕ, ∃ y z : ℤ, 0 < w ∧
    (w : ℤ) ^ 2 + T (x : ℤ) ^ 2 + Pen y ^ 2 + 2 * Pen z ^ 2 = (751 : ℤ) :=
  ⟨4, 2, (-4 : ℤ), (2 : ℤ), by norm_num, by decide⟩
private theorem exists_752 (h0 : 0 < 752) :
    ∃ w x : ℕ, ∃ y z : ℤ, 0 < w ∧
    (w : ℤ) ^ 2 + T (x : ℤ) ^ 2 + Pen y ^ 2 + 2 * Pen z ^ 2 = (752 : ℤ) :=
  ⟨5, 1, (-4 : ℤ), (2 : ℤ), by norm_num, by decide⟩
private theorem exists_753 (h0 : 0 < 753) :
    ∃ w x : ℕ, ∃ y z : ℤ, 0 < w ∧
    (w : ℤ) ^ 2 + T (x : ℤ) ^ 2 + Pen y ^ 2 + 2 * Pen z ^ 2 = (753 : ℤ) :=
  ⟨6, 5, (4 : ℤ), (-1 : ℤ), by norm_num, by decide⟩
private theorem exists_754 (h0 : 0 < 754) :
    ∃ w x : ℕ, ∃ y z : ℤ, 0 < w ∧
    (w : ℤ) ^ 2 + T (x : ℤ) ^ 2 + Pen y ^ 2 + 2 * Pen z ^ 2 = (754 : ℤ) :=
  ⟨4, 5, (-3 : ℤ), (3 : ℤ), by norm_num, by decide⟩
private theorem exists_755 (h0 : 0 < 755) :
    ∃ w x : ℕ, ∃ y z : ℤ, 0 < w ∧
    (w : ℤ) ^ 2 + T (x : ℤ) ^ 2 + Pen y ^ 2 + 2 * Pen z ^ 2 = (755 : ℤ) :=
  ⟨1, 6, (2 : ℤ), (3 : ℤ), by norm_num, by decide⟩
private theorem exists_756 (h0 : 0 < 756) :
    ∃ w x : ℕ, ∃ y z : ℤ, 0 < w ∧
    (w : ℤ) ^ 2 + T (x : ℤ) ^ 2 + Pen y ^ 2 + 2 * Pen z ^ 2 = (756 : ℤ) :=
  ⟨6, 3, (-4 : ℤ), (-1 : ℤ), by norm_num, by decide⟩
private theorem exists_757 (h0 : 0 < 757) :
    ∃ w x : ℕ, ∃ y z : ℤ, 0 < w ∧
    (w : ℤ) ^ 2 + T (x : ℤ) ^ 2 + Pen y ^ 2 + 2 * Pen z ^ 2 = (757 : ℤ) :=
  ⟨8, 2, (-4 : ℤ), (-1 : ℤ), by norm_num, by decide⟩
private theorem exists_758 (h0 : 0 < 758) :
    ∃ w x : ℕ, ∃ y z : ℤ, 0 < w ∧
    (w : ℤ) ^ 2 + T (x : ℤ) ^ 2 + Pen y ^ 2 + 2 * Pen z ^ 2 = (758 : ℤ) :=
  ⟨2, 6, (2 : ℤ), (3 : ℤ), by norm_num, by decide⟩
private theorem exists_759 (h0 : 0 < 759) :
    ∃ w x : ℕ, ∃ y z : ℤ, 0 < w ∧
    (w : ℤ) ^ 2 + T (x : ℤ) ^ 2 + Pen y ^ 2 + 2 * Pen z ^ 2 = (759 : ℤ) :=
  ⟨9, 0, (-4 : ℤ), (1 : ℤ), by norm_num, by decide⟩
private theorem exists_760 (h0 : 0 < 760) :
    ∃ w x : ℕ, ∃ y z : ℤ, 0 < w ∧
    (w : ℤ) ^ 2 + T (x : ℤ) ^ 2 + Pen y ^ 2 + 2 * Pen z ^ 2 = (760 : ℤ) :=
  ⟨1, 5, (4 : ℤ), (2 : ℤ), by norm_num, by decide⟩
private theorem exists_761 (h0 : 0 < 761) :
    ∃ w x : ℕ, ∃ y z : ℤ, 0 < w ∧
    (w : ℤ) ^ 2 + T (x : ℤ) ^ 2 + Pen y ^ 2 + 2 * Pen z ^ 2 = (761 : ℤ) :=
  ⟨7, 3, (-4 : ℤ), (0 : ℤ), by norm_num, by decide⟩
private theorem exists_762 (h0 : 0 < 762) :
    ∃ w x : ℕ, ∃ y z : ℤ, 0 < w ∧
    (w : ℤ) ^ 2 + T (x : ℤ) ^ 2 + Pen y ^ 2 + 2 * Pen z ^ 2 = (762 : ℤ) :=
  ⟨6, 0, (-4 : ℤ), (2 : ℤ), by norm_num, by decide⟩
private theorem exists_763 (h0 : 0 < 763) :
    ∃ w x : ℕ, ∃ y z : ℤ, 0 < w ∧
    (w : ℤ) ^ 2 + T (x : ℤ) ^ 2 + Pen y ^ 2 + 2 * Pen z ^ 2 = (763 : ℤ) :=
  ⟨1, 3, (-4 : ℤ), (2 : ℤ), by norm_num, by decide⟩
private theorem exists_764 (h0 : 0 < 764) :
    ∃ w x : ℕ, ∃ y z : ℤ, 0 < w ∧
    (w : ℤ) ^ 2 + T (x : ℤ) ^ 2 + Pen y ^ 2 + 2 * Pen z ^ 2 = (764 : ℤ) :=
  ⟨8, 5, (2 : ℤ), (-3 : ℤ), by norm_num, by decide⟩
private theorem exists_765 (h0 : 0 < 765) :
    ∃ w x : ℕ, ∃ y z : ℤ, 0 < w ∧
    (w : ℤ) ^ 2 + T (x : ℤ) ^ 2 + Pen y ^ 2 + 2 * Pen z ^ 2 = (765 : ℤ) :=
  ⟨1, 6, (-3 : ℤ), (-2 : ℤ), by norm_num, by decide⟩
private theorem exists_766 (h0 : 0 < 766) :
    ∃ w x : ℕ, ∃ y z : ℤ, 0 < w ∧
    (w : ℤ) ^ 2 + T (x : ℤ) ^ 2 + Pen y ^ 2 + 2 * Pen z ^ 2 = (766 : ℤ) :=
  ⟨2, 3, (-4 : ℤ), (2 : ℤ), by norm_num, by decide⟩
private theorem exists_767 (h0 : 0 < 767) :
    ∃ w x : ℕ, ∃ y z : ℤ, 0 < w ∧
    (w : ℤ) ^ 2 + T (x : ℤ) ^ 2 + Pen y ^ 2 + 2 * Pen z ^ 2 = (767 : ℤ) :=
  ⟨16, 3, (2 : ℤ), (-3 : ℤ), by norm_num, by decide⟩
private theorem exists_768 (h0 : 0 < 768) :
    ∃ w x : ℕ, ∃ y z : ℤ, 0 < w ∧
    (w : ℤ) ^ 2 + T (x : ℤ) ^ 2 + Pen y ^ 2 + 2 * Pen z ^ 2 = (768 : ℤ) :=
  ⟨2, 6, (-3 : ℤ), (-2 : ℤ), by norm_num, by decide⟩
private theorem exists_769 (h0 : 0 < 769) :
    ∃ w x : ℕ, ∃ y z : ℤ, 0 < w ∧
    (w : ℤ) ^ 2 + T (x : ℤ) ^ 2 + Pen y ^ 2 + 2 * Pen z ^ 2 = (769 : ℤ) :=
  ⟨6, 6, (-1 : ℤ), (3 : ℤ), by norm_num, by decide⟩
private theorem exists_770 (h0 : 0 < 770) :
    ∃ w x : ℕ, ∃ y z : ℤ, 0 < w ∧
    (w : ℤ) ^ 2 + T (x : ℤ) ^ 2 + Pen y ^ 2 + 2 * Pen z ^ 2 = (770 : ℤ) :=
  ⟨4, 6, (2 : ℤ), (3 : ℤ), by norm_num, by decide⟩
private theorem exists_771 (h0 : 0 < 771) :
    ∃ w x : ℕ, ∃ y z : ℤ, 0 < w ∧
    (w : ℤ) ^ 2 + T (x : ℤ) ^ 2 + Pen y ^ 2 + 2 * Pen z ^ 2 = (771 : ℤ) :=
  ⟨3, 3, (-4 : ℤ), (2 : ℤ), by norm_num, by decide⟩
private theorem exists_772 (h0 : 0 < 772) :
    ∃ w x : ℕ, ∃ y z : ℤ, 0 < w ∧
    (w : ℤ) ^ 2 + T (x : ℤ) ^ 2 + Pen y ^ 2 + 2 * Pen z ^ 2 = (772 : ℤ) :=
  ⟨13, 2, (3 : ℤ), (-3 : ℤ), by norm_num, by decide⟩
private theorem exists_773 (h0 : 0 < 773) :
    ∃ w x : ℕ, ∃ y z : ℤ, 0 < w ∧
    (w : ℤ) ^ 2 + T (x : ℤ) ^ 2 + Pen y ^ 2 + 2 * Pen z ^ 2 = (773 : ℤ) :=
  ⟨1, 0, (4 : ℤ), (3 : ℤ), by norm_num, by decide⟩
private theorem exists_774 (h0 : 0 < 774) :
    ∃ w x : ℕ, ∃ y z : ℤ, 0 < w ∧
    (w : ℤ) ^ 2 + T (x : ℤ) ^ 2 + Pen y ^ 2 + 2 * Pen z ^ 2 = (774 : ℤ) :=
  ⟨1, 1, (4 : ℤ), (3 : ℤ), by norm_num, by decide⟩
private theorem exists_775 (h0 : 0 < 775) :
    ∃ w x : ℕ, ∃ y z : ℤ, 0 < w ∧
    (w : ℤ) ^ 2 + T (x : ℤ) ^ 2 + Pen y ^ 2 + 2 * Pen z ^ 2 = (775 : ℤ) :=
  ⟨1, 0, (-4 : ℤ), (-2 : ℤ), by norm_num, by decide⟩
private theorem exists_776 (h0 : 0 < 776) :
    ∃ w x : ℕ, ∃ y z : ℤ, 0 < w ∧
    (w : ℤ) ^ 2 + T (x : ℤ) ^ 2 + Pen y ^ 2 + 2 * Pen z ^ 2 = (776 : ℤ) :=
  ⟨1, 1, (-4 : ℤ), (-2 : ℤ), by norm_num, by decide⟩
private theorem exists_777 (h0 : 0 < 777) :
    ∃ w x : ℕ, ∃ y z : ℤ, 0 < w ∧
    (w : ℤ) ^ 2 + T (x : ℤ) ^ 2 + Pen y ^ 2 + 2 * Pen z ^ 2 = (777 : ℤ) :=
  ⟨1, 4, (-4 : ℤ), (0 : ℤ), by norm_num, by decide⟩
private theorem exists_778 (h0 : 0 < 778) :
    ∃ w x : ℕ, ∃ y z : ℤ, 0 < w ∧
    (w : ℤ) ^ 2 + T (x : ℤ) ^ 2 + Pen y ^ 2 + 2 * Pen z ^ 2 = (778 : ℤ) :=
  ⟨2, 0, (-4 : ℤ), (-2 : ℤ), by norm_num, by decide⟩
private theorem exists_779 (h0 : 0 < 779) :
    ∃ w x : ℕ, ∃ y z : ℤ, 0 < w ∧
    (w : ℤ) ^ 2 + T (x : ℤ) ^ 2 + Pen y ^ 2 + 2 * Pen z ^ 2 = (779 : ℤ) :=
  ⟨1, 4, (-4 : ℤ), (1 : ℤ), by norm_num, by decide⟩
private theorem exists_780 (h0 : 0 < 780) :
    ∃ w x : ℕ, ∃ y z : ℤ, 0 < w ∧
    (w : ℤ) ^ 2 + T (x : ℤ) ^ 2 + Pen y ^ 2 + 2 * Pen z ^ 2 = (780 : ℤ) :=
  ⟨2, 4, (-4 : ℤ), (0 : ℤ), by norm_num, by decide⟩
private theorem exists_781 (h0 : 0 < 781) :
    ∃ w x : ℕ, ∃ y z : ℤ, 0 < w ∧
    (w : ℤ) ^ 2 + T (x : ℤ) ^ 2 + Pen y ^ 2 + 2 * Pen z ^ 2 = (781 : ℤ) :=
  ⟨3, 0, (4 : ℤ), (3 : ℤ), by norm_num, by decide⟩
private theorem exists_782 (h0 : 0 < 782) :
    ∃ w x : ℕ, ∃ y z : ℤ, 0 < w ∧
    (w : ℤ) ^ 2 + T (x : ℤ) ^ 2 + Pen y ^ 2 + 2 * Pen z ^ 2 = (782 : ℤ) :=
  ⟨1, 2, (4 : ℤ), (3 : ℤ), by norm_num, by decide⟩
private theorem exists_783 (h0 : 0 < 783) :
    ∃ w x : ℕ, ∃ y z : ℤ, 0 < w ∧
    (w : ℤ) ^ 2 + T (x : ℤ) ^ 2 + Pen y ^ 2 + 2 * Pen z ^ 2 = (783 : ℤ) :=
  ⟨3, 0, (-4 : ℤ), (-2 : ℤ), by norm_num, by decide⟩
private theorem exists_784 (h0 : 0 < 784) :
    ∃ w x : ℕ, ∃ y z : ℤ, 0 < w ∧
    (w : ℤ) ^ 2 + T (x : ℤ) ^ 2 + Pen y ^ 2 + 2 * Pen z ^ 2 = (784 : ℤ) :=
  ⟨1, 2, (-4 : ℤ), (-2 : ℤ), by norm_num, by decide⟩
private theorem exists_785 (h0 : 0 < 785) :
    ∃ w x : ℕ, ∃ y z : ℤ, 0 < w ∧
    (w : ℤ) ^ 2 + T (x : ℤ) ^ 2 + Pen y ^ 2 + 2 * Pen z ^ 2 = (785 : ℤ) :=
  ⟨1, 4, (-4 : ℤ), (-1 : ℤ), by norm_num, by decide⟩
private theorem exists_786 (h0 : 0 < 786) :
    ∃ w x : ℕ, ∃ y z : ℤ, 0 < w ∧
    (w : ℤ) ^ 2 + T (x : ℤ) ^ 2 + Pen y ^ 2 + 2 * Pen z ^ 2 = (786 : ℤ) :=
  ⟨1, 7, (1 : ℤ), (0 : ℤ), by norm_num, by decide⟩
private theorem exists_787 (h0 : 0 < 787) :
    ∃ w x : ℕ, ∃ y z : ℤ, 0 < w ∧
    (w : ℤ) ^ 2 + T (x : ℤ) ^ 2 + Pen y ^ 2 + 2 * Pen z ^ 2 = (787 : ℤ) :=
  ⟨1, 7, (0 : ℤ), (1 : ℤ), by norm_num, by decide⟩
private theorem exists_788 (h0 : 0 < 788) :
    ∃ w x : ℕ, ∃ y z : ℤ, 0 < w ∧
    (w : ℤ) ^ 2 + T (x : ℤ) ^ 2 + Pen y ^ 2 + 2 * Pen z ^ 2 = (788 : ℤ) :=
  ⟨1, 7, (1 : ℤ), (1 : ℤ), by norm_num, by decide⟩
private theorem exists_789 (h0 : 0 < 789) :
    ∃ w x : ℕ, ∃ y z : ℤ, 0 < w ∧
    (w : ℤ) ^ 2 + T (x : ℤ) ^ 2 + Pen y ^ 2 + 2 * Pen z ^ 2 = (789 : ℤ) :=
  ⟨1, 7, (-1 : ℤ), (0 : ℤ), by norm_num, by decide⟩
private theorem exists_790 (h0 : 0 < 790) :
    ∃ w x : ℕ, ∃ y z : ℤ, 0 < w ∧
    (w : ℤ) ^ 2 + T (x : ℤ) ^ 2 + Pen y ^ 2 + 2 * Pen z ^ 2 = (790 : ℤ) :=
  ⟨2, 7, (0 : ℤ), (1 : ℤ), by norm_num, by decide⟩
private theorem exists_791 (h0 : 0 < 791) :
    ∃ w x : ℕ, ∃ y z : ℤ, 0 < w ∧
    (w : ℤ) ^ 2 + T (x : ℤ) ^ 2 + Pen y ^ 2 + 2 * Pen z ^ 2 = (791 : ℤ) :=
  ⟨1, 7, (-1 : ℤ), (1 : ℤ), by norm_num, by decide⟩
private theorem exists_792 (h0 : 0 < 792) :
    ∃ w x : ℕ, ∃ y z : ℤ, 0 < w ∧
    (w : ℤ) ^ 2 + T (x : ℤ) ^ 2 + Pen y ^ 2 + 2 * Pen z ^ 2 = (792 : ℤ) :=
  ⟨2, 7, (-1 : ℤ), (0 : ℤ), by norm_num, by decide⟩
private theorem exists_793 (h0 : 0 < 793) :
    ∃ w x : ℕ, ∃ y z : ℤ, 0 < w ∧
    (w : ℤ) ^ 2 + T (x : ℤ) ^ 2 + Pen y ^ 2 + 2 * Pen z ^ 2 = (793 : ℤ) :=
  ⟨1, 7, (0 : ℤ), (-1 : ℤ), by norm_num, by decide⟩
private theorem exists_794 (h0 : 0 < 794) :
    ∃ w x : ℕ, ∃ y z : ℤ, 0 < w ∧
    (w : ℤ) ^ 2 + T (x : ℤ) ^ 2 + Pen y ^ 2 + 2 * Pen z ^ 2 = (794 : ℤ) :=
  ⟨1, 7, (1 : ℤ), (-1 : ℤ), by norm_num, by decide⟩
private theorem exists_795 (h0 : 0 < 795) :
    ∃ w x : ℕ, ∃ y z : ℤ, 0 < w ∧
    (w : ℤ) ^ 2 + T (x : ℤ) ^ 2 + Pen y ^ 2 + 2 * Pen z ^ 2 = (795 : ℤ) :=
  ⟨3, 7, (0 : ℤ), (1 : ℤ), by norm_num, by decide⟩
private theorem exists_796 (h0 : 0 < 796) :
    ∃ w x : ℕ, ∃ y z : ℤ, 0 < w ∧
    (w : ℤ) ^ 2 + T (x : ℤ) ^ 2 + Pen y ^ 2 + 2 * Pen z ^ 2 = (796 : ℤ) :=
  ⟨2, 7, (0 : ℤ), (-1 : ℤ), by norm_num, by decide⟩
private theorem exists_797 (h0 : 0 < 797) :
    ∃ w x : ℕ, ∃ y z : ℤ, 0 < w ∧
    (w : ℤ) ^ 2 + T (x : ℤ) ^ 2 + Pen y ^ 2 + 2 * Pen z ^ 2 = (797 : ℤ) :=
  ⟨1, 7, (-1 : ℤ), (-1 : ℤ), by norm_num, by decide⟩
private theorem exists_798 (h0 : 0 < 798) :
    ∃ w x : ℕ, ∃ y z : ℤ, 0 < w ∧
    (w : ℤ) ^ 2 + T (x : ℤ) ^ 2 + Pen y ^ 2 + 2 * Pen z ^ 2 = (798 : ℤ) :=
  ⟨5, 1, (4 : ℤ), (3 : ℤ), by norm_num, by decide⟩
private theorem exists_799 (h0 : 0 < 799) :
    ∃ w x : ℕ, ∃ y z : ℤ, 0 < w ∧
    (w : ℤ) ^ 2 + T (x : ℤ) ^ 2 + Pen y ^ 2 + 2 * Pen z ^ 2 = (799 : ℤ) :=
  ⟨3, 7, (-1 : ℤ), (1 : ℤ), by norm_num, by decide⟩
private theorem exists_800 (h0 : 0 < 800) :
    ∃ w x : ℕ, ∃ y z : ℤ, 0 < w ∧
    (w : ℤ) ^ 2 + T (x : ℤ) ^ 2 + Pen y ^ 2 + 2 * Pen z ^ 2 = (800 : ℤ) :=
  ⟨2, 7, (-1 : ℤ), (-1 : ℤ), by norm_num, by decide⟩
private theorem exists_801 (h0 : 0 < 801) :
    ∃ w x : ℕ, ∃ y z : ℤ, 0 < w ∧
    (w : ℤ) ^ 2 + T (x : ℤ) ^ 2 + Pen y ^ 2 + 2 * Pen z ^ 2 = (801 : ℤ) :=
  ⟨3, 7, (0 : ℤ), (-1 : ℤ), by norm_num, by decide⟩
private theorem exists_802 (h0 : 0 < 802) :
    ∃ w x : ℕ, ∃ y z : ℤ, 0 < w ∧
    (w : ℤ) ^ 2 + T (x : ℤ) ^ 2 + Pen y ^ 2 + 2 * Pen z ^ 2 = (802 : ℤ) :=
  ⟨3, 7, (1 : ℤ), (-1 : ℤ), by norm_num, by decide⟩
private theorem exists_803 (h0 : 0 < 803) :
    ∃ w x : ℕ, ∃ y z : ℤ, 0 < w ∧
    (w : ℤ) ^ 2 + T (x : ℤ) ^ 2 + Pen y ^ 2 + 2 * Pen z ^ 2 = (803 : ℤ) :=
  ⟨4, 7, (1 : ℤ), (1 : ℤ), by norm_num, by decide⟩
private theorem exists_804 (h0 : 0 < 804) :
    ∃ w x : ℕ, ∃ y z : ℤ, 0 < w ∧
    (w : ℤ) ^ 2 + T (x : ℤ) ^ 2 + Pen y ^ 2 + 2 * Pen z ^ 2 = (804 : ℤ) :=
  ⟨4, 7, (-1 : ℤ), (0 : ℤ), by norm_num, by decide⟩
private theorem exists_805 (h0 : 0 < 805) :
    ∃ w x : ℕ, ∃ y z : ℤ, 0 < w ∧
    (w : ℤ) ^ 2 + T (x : ℤ) ^ 2 + Pen y ^ 2 + 2 * Pen z ^ 2 = (805 : ℤ) :=
  ⟨3, 7, (-1 : ℤ), (-1 : ℤ), by norm_num, by decide⟩
private theorem exists_806 (h0 : 0 < 806) :
    ∃ w x : ℕ, ∃ y z : ℤ, 0 < w ∧
    (w : ℤ) ^ 2 + T (x : ℤ) ^ 2 + Pen y ^ 2 + 2 * Pen z ^ 2 = (806 : ℤ) :=
  ⟨4, 7, (-1 : ℤ), (1 : ℤ), by norm_num, by decide⟩
private theorem exists_807 (h0 : 0 < 807) :
    ∃ w x : ℕ, ∃ y z : ℤ, 0 < w ∧
    (w : ℤ) ^ 2 + T (x : ℤ) ^ 2 + Pen y ^ 2 + 2 * Pen z ^ 2 = (807 : ℤ) :=
  ⟨9, 0, (-4 : ℤ), (2 : ℤ), by norm_num, by decide⟩
private theorem exists_808 (h0 : 0 < 808) :
    ∃ w x : ℕ, ∃ y z : ℤ, 0 < w ∧
    (w : ℤ) ^ 2 + T (x : ℤ) ^ 2 + Pen y ^ 2 + 2 * Pen z ^ 2 = (808 : ℤ) :=
  ⟨1, 5, (4 : ℤ), (-2 : ℤ), by norm_num, by decide⟩
private theorem exists_809 (h0 : 0 < 809) :
    ∃ w x : ℕ, ∃ y z : ℤ, 0 < w ∧
    (w : ℤ) ^ 2 + T (x : ℤ) ^ 2 + Pen y ^ 2 + 2 * Pen z ^ 2 = (809 : ℤ) :=
  ⟨1, 3, (4 : ℤ), (3 : ℤ), by norm_num, by decide⟩
private theorem exists_810 (h0 : 0 < 810) :
    ∃ w x : ℕ, ∃ y z : ℤ, 0 < w ∧
    (w : ℤ) ^ 2 + T (x : ℤ) ^ 2 + Pen y ^ 2 + 2 * Pen z ^ 2 = (810 : ℤ) :=
  ⟨1, 7, (2 : ℤ), (0 : ℤ), by norm_num, by decide⟩
private theorem exists_811 (h0 : 0 < 811) :
    ∃ w x : ℕ, ∃ y z : ℤ, 0 < w ∧
    (w : ℤ) ^ 2 + T (x : ℤ) ^ 2 + Pen y ^ 2 + 2 * Pen z ^ 2 = (811 : ℤ) :=
  ⟨1, 3, (-4 : ℤ), (-2 : ℤ), by norm_num, by decide⟩
private theorem exists_812 (h0 : 0 < 812) :
    ∃ w x : ℕ, ∃ y z : ℤ, 0 < w ∧
    (w : ℤ) ^ 2 + T (x : ℤ) ^ 2 + Pen y ^ 2 + 2 * Pen z ^ 2 = (812 : ℤ) :=
  ⟨1, 7, (2 : ℤ), (1 : ℤ), by norm_num, by decide⟩
private theorem exists_813 (h0 : 0 < 813) :
    ∃ w x : ℕ, ∃ y z : ℤ, 0 < w ∧
    (w : ℤ) ^ 2 + T (x : ℤ) ^ 2 + Pen y ^ 2 + 2 * Pen z ^ 2 = (813 : ℤ) :=
  ⟨2, 7, (2 : ℤ), (0 : ℤ), by norm_num, by decide⟩
private theorem exists_814 (h0 : 0 < 814) :
    ∃ w x : ℕ, ∃ y z : ℤ, 0 < w ∧
    (w : ℤ) ^ 2 + T (x : ℤ) ^ 2 + Pen y ^ 2 + 2 * Pen z ^ 2 = (814 : ℤ) :=
  ⟨2, 3, (-4 : ℤ), (-2 : ℤ), by norm_num, by decide⟩
private theorem exists_815 (h0 : 0 < 815) :
    ∃ w x : ℕ, ∃ y z : ℤ, 0 < w ∧
    (w : ℤ) ^ 2 + T (x : ℤ) ^ 2 + Pen y ^ 2 + 2 * Pen z ^ 2 = (815 : ℤ) :=
  ⟨2, 7, (2 : ℤ), (1 : ℤ), by norm_num, by decide⟩
private theorem exists_816 (h0 : 0 < 816) :
    ∃ w x : ℕ, ∃ y z : ℤ, 0 < w ∧
    (w : ℤ) ^ 2 + T (x : ℤ) ^ 2 + Pen y ^ 2 + 2 * Pen z ^ 2 = (816 : ℤ) :=
  ⟨3, 5, (4 : ℤ), (-2 : ℤ), by norm_num, by decide⟩
private theorem exists_817 (h0 : 0 < 817) :
    ∃ w x : ℕ, ∃ y z : ℤ, 0 < w ∧
    (w : ℤ) ^ 2 + T (x : ℤ) ^ 2 + Pen y ^ 2 + 2 * Pen z ^ 2 = (817 : ℤ) :=
  ⟨3, 3, (4 : ℤ), (3 : ℤ), by norm_num, by decide⟩
private theorem exists_818 (h0 : 0 < 818) :
    ∃ w x : ℕ, ∃ y z : ℤ, 0 < w ∧
    (w : ℤ) ^ 2 + T (x : ℤ) ^ 2 + Pen y ^ 2 + 2 * Pen z ^ 2 = (818 : ℤ) :=
  ⟨1, 7, (2 : ℤ), (-1 : ℤ), by norm_num, by decide⟩
private theorem exists_819 (h0 : 0 < 819) :
    ∃ w x : ℕ, ∃ y z : ℤ, 0 < w ∧
    (w : ℤ) ^ 2 + T (x : ℤ) ^ 2 + Pen y ^ 2 + 2 * Pen z ^ 2 = (819 : ℤ) :=
  ⟨3, 3, (-4 : ℤ), (-2 : ℤ), by norm_num, by decide⟩
private theorem exists_820 (h0 : 0 < 820) :
    ∃ w x : ℕ, ∃ y z : ℤ, 0 < w ∧
    (w : ℤ) ^ 2 + T (x : ℤ) ^ 2 + Pen y ^ 2 + 2 * Pen z ^ 2 = (820 : ℤ) :=
  ⟨1, 5, (3 : ℤ), (-3 : ℤ), by norm_num, by decide⟩
private theorem exists_821 (h0 : 0 < 821) :
    ∃ w x : ℕ, ∃ y z : ℤ, 0 < w ∧
    (w : ℤ) ^ 2 + T (x : ℤ) ^ 2 + Pen y ^ 2 + 2 * Pen z ^ 2 = (821 : ℤ) :=
  ⟨2, 7, (2 : ℤ), (-1 : ℤ), by norm_num, by decide⟩
private theorem exists_822 (h0 : 0 < 822) :
    ∃ w x : ℕ, ∃ y z : ℤ, 0 < w ∧
    (w : ℤ) ^ 2 + T (x : ℤ) ^ 2 + Pen y ^ 2 + 2 * Pen z ^ 2 = (822 : ℤ) :=
  ⟨6, 7, (0 : ℤ), (1 : ℤ), by norm_num, by decide⟩
private theorem exists_823 (h0 : 0 < 823) :
    ∃ w x : ℕ, ∃ y z : ℤ, 0 < w ∧
    (w : ℤ) ^ 2 + T (x : ℤ) ^ 2 + Pen y ^ 2 + 2 * Pen z ^ 2 = (823 : ℤ) :=
  ⟨2, 5, (3 : ℤ), (-3 : ℤ), by norm_num, by decide⟩
private theorem exists_824 (h0 : 0 < 824) :
    ∃ w x : ℕ, ∃ y z : ℤ, 0 < w ∧
    (w : ℤ) ^ 2 + T (x : ℤ) ^ 2 + Pen y ^ 2 + 2 * Pen z ^ 2 = (824 : ℤ) :=
  ⟨4, 3, (4 : ℤ), (3 : ℤ), by norm_num, by decide⟩
private theorem exists_825 (h0 : 0 < 825) :
    ∃ w x : ℕ, ∃ y z : ℤ, 0 < w ∧
    (w : ℤ) ^ 2 + T (x : ℤ) ^ 2 + Pen y ^ 2 + 2 * Pen z ^ 2 = (825 : ℤ) :=
  ⟨4, 7, (2 : ℤ), (0 : ℤ), by norm_num, by decide⟩
private theorem exists_826 (h0 : 0 < 826) :
    ∃ w x : ℕ, ∃ y z : ℤ, 0 < w ∧
    (w : ℤ) ^ 2 + T (x : ℤ) ^ 2 + Pen y ^ 2 + 2 * Pen z ^ 2 = (826 : ℤ) :=
  ⟨3, 7, (2 : ℤ), (-1 : ℤ), by norm_num, by decide⟩
private theorem exists_827 (h0 : 0 < 827) :
    ∃ w x : ℕ, ∃ y z : ℤ, 0 < w ∧
    (w : ℤ) ^ 2 + T (x : ℤ) ^ 2 + Pen y ^ 2 + 2 * Pen z ^ 2 = (827 : ℤ) :=
  ⟨1, 4, (-4 : ℤ), (2 : ℤ), by norm_num, by decide⟩
private theorem exists_828 (h0 : 0 < 828) :
    ∃ w x : ℕ, ∃ y z : ℤ, 0 < w ∧
    (w : ℤ) ^ 2 + T (x : ℤ) ^ 2 + Pen y ^ 2 + 2 * Pen z ^ 2 = (828 : ℤ) :=
  ⟨3, 5, (3 : ℤ), (-3 : ℤ), by norm_num, by decide⟩
private theorem exists_829 (h0 : 0 < 829) :
    ∃ w x : ℕ, ∃ y z : ℤ, 0 < w ∧
    (w : ℤ) ^ 2 + T (x : ℤ) ^ 2 + Pen y ^ 2 + 2 * Pen z ^ 2 = (829 : ℤ) :=
  ⟨6, 7, (1 : ℤ), (-1 : ℤ), by norm_num, by decide⟩
private theorem exists_830 (h0 : 0 < 830) :
    ∃ w x : ℕ, ∃ y z : ℤ, 0 < w ∧
    (w : ℤ) ^ 2 + T (x : ℤ) ^ 2 + Pen y ^ 2 + 2 * Pen z ^ 2 = (830 : ℤ) :=
  ⟨2, 4, (-4 : ℤ), (2 : ℤ), by norm_num, by decide⟩
private theorem exists_831 (h0 : 0 < 831) :
    ∃ w x : ℕ, ∃ y z : ℤ, 0 < w ∧
    (w : ℤ) ^ 2 + T (x : ℤ) ^ 2 + Pen y ^ 2 + 2 * Pen z ^ 2 = (831 : ℤ) :=
  ⟨12, 2, (-4 : ℤ), (1 : ℤ), by norm_num, by decide⟩
private theorem exists_832 (h0 : 0 < 832) :
    ∃ w x : ℕ, ∃ y z : ℤ, 0 < w ∧
    (w : ℤ) ^ 2 + T (x : ℤ) ^ 2 + Pen y ^ 2 + 2 * Pen z ^ 2 = (832 : ℤ) :=
  ⟨5, 5, (4 : ℤ), (-2 : ℤ), by norm_num, by decide⟩
private theorem exists_833 (h0 : 0 < 833) :
    ∃ w x : ℕ, ∃ y z : ℤ, 0 < w ∧
    (w : ℤ) ^ 2 + T (x : ℤ) ^ 2 + Pen y ^ 2 + 2 * Pen z ^ 2 = (833 : ℤ) :=
  ⟨4, 7, (2 : ℤ), (-1 : ℤ), by norm_num, by decide⟩
private theorem exists_834 (h0 : 0 < 834) :
    ∃ w x : ℕ, ∃ y z : ℤ, 0 < w ∧
    (w : ℤ) ^ 2 + T (x : ℤ) ^ 2 + Pen y ^ 2 + 2 * Pen z ^ 2 = (834 : ℤ) :=
  ⟨1, 7, (-2 : ℤ), (0 : ℤ), by norm_num, by decide⟩
private theorem exists_835 (h0 : 0 < 835) :
    ∃ w x : ℕ, ∃ y z : ℤ, 0 < w ∧
    (w : ℤ) ^ 2 + T (x : ℤ) ^ 2 + Pen y ^ 2 + 2 * Pen z ^ 2 = (835 : ℤ) :=
  ⟨1, 7, (0 : ℤ), (2 : ℤ), by norm_num, by decide⟩
private theorem exists_836 (h0 : 0 < 836) :
    ∃ w x : ℕ, ∃ y z : ℤ, 0 < w ∧
    (w : ℤ) ^ 2 + T (x : ℤ) ^ 2 + Pen y ^ 2 + 2 * Pen z ^ 2 = (836 : ℤ) :=
  ⟨1, 7, (-2 : ℤ), (1 : ℤ), by norm_num, by decide⟩
private theorem exists_837 (h0 : 0 < 837) :
    ∃ w x : ℕ, ∃ y z : ℤ, 0 < w ∧
    (w : ℤ) ^ 2 + T (x : ℤ) ^ 2 + Pen y ^ 2 + 2 * Pen z ^ 2 = (837 : ℤ) :=
  ⟨2, 7, (-2 : ℤ), (0 : ℤ), by norm_num, by decide⟩
private theorem exists_838 (h0 : 0 < 838) :
    ∃ w x : ℕ, ∃ y z : ℤ, 0 < w ∧
    (w : ℤ) ^ 2 + T (x : ℤ) ^ 2 + Pen y ^ 2 + 2 * Pen z ^ 2 = (838 : ℤ) :=
  ⟨2, 7, (0 : ℤ), (2 : ℤ), by norm_num, by decide⟩
private theorem exists_839 (h0 : 0 < 839) :
    ∃ w x : ℕ, ∃ y z : ℤ, 0 < w ∧
    (w : ℤ) ^ 2 + T (x : ℤ) ^ 2 + Pen y ^ 2 + 2 * Pen z ^ 2 = (839 : ℤ) :=
  ⟨1, 7, (-1 : ℤ), (2 : ℤ), by norm_num, by decide⟩
private theorem exists_840 (h0 : 0 < 840) :
    ∃ w x : ℕ, ∃ y z : ℤ, 0 < w ∧
    (w : ℤ) ^ 2 + T (x : ℤ) ^ 2 + Pen y ^ 2 + 2 * Pen z ^ 2 = (840 : ℤ) :=
  ⟨8, 4, (-4 : ℤ), (0 : ℤ), by norm_num, by decide⟩
private theorem exists_841 (h0 : 0 < 841) :
    ∃ w x : ℕ, ∃ y z : ℤ, 0 < w ∧
    (w : ℤ) ^ 2 + T (x : ℤ) ^ 2 + Pen y ^ 2 + 2 * Pen z ^ 2 = (841 : ℤ) :=
  ⟨7, 7, (0 : ℤ), (-1 : ℤ), by norm_num, by decide⟩
private theorem exists_842 (h0 : 0 < 842) :
    ∃ w x : ℕ, ∃ y z : ℤ, 0 < w ∧
    (w : ℤ) ^ 2 + T (x : ℤ) ^ 2 + Pen y ^ 2 + 2 * Pen z ^ 2 = (842 : ℤ) :=
  ⟨1, 7, (-2 : ℤ), (-1 : ℤ), by norm_num, by decide⟩
private theorem exists_843 (h0 : 0 < 843) :
    ∃ w x : ℕ, ∃ y z : ℤ, 0 < w ∧
    (w : ℤ) ^ 2 + T (x : ℤ) ^ 2 + Pen y ^ 2 + 2 * Pen z ^ 2 = (843 : ℤ) :=
  ⟨3, 7, (0 : ℤ), (2 : ℤ), by norm_num, by decide⟩
private theorem exists_844 (h0 : 0 < 844) :
    ∃ w x : ℕ, ∃ y z : ℤ, 0 < w ∧
    (w : ℤ) ^ 2 + T (x : ℤ) ^ 2 + Pen y ^ 2 + 2 * Pen z ^ 2 = (844 : ℤ) :=
  ⟨3, 7, (-2 : ℤ), (1 : ℤ), by norm_num, by decide⟩
private theorem exists_845 (h0 : 0 < 845) :
    ∃ w x : ℕ, ∃ y z : ℤ, 0 < w ∧
    (w : ℤ) ^ 2 + T (x : ℤ) ^ 2 + Pen y ^ 2 + 2 * Pen z ^ 2 = (845 : ℤ) :=
  ⟨2, 7, (-2 : ℤ), (-1 : ℤ), by norm_num, by decide⟩
private theorem exists_846 (h0 : 0 < 846) :
    ∃ w x : ℕ, ∃ y z : ℤ, 0 < w ∧
    (w : ℤ) ^ 2 + T (x : ℤ) ^ 2 + Pen y ^ 2 + 2 * Pen z ^ 2 = (846 : ℤ) :=
  ⟨6, 3, (-4 : ℤ), (-2 : ℤ), by norm_num, by decide⟩
private theorem exists_847 (h0 : 0 < 847) :
    ∃ w x : ℕ, ∃ y z : ℤ, 0 < w ∧
    (w : ℤ) ^ 2 + T (x : ℤ) ^ 2 + Pen y ^ 2 + 2 * Pen z ^ 2 = (847 : ℤ) :=
  ⟨3, 7, (-1 : ℤ), (2 : ℤ), by norm_num, by decide⟩
private theorem exists_848 (h0 : 0 < 848) :
    ∃ w x : ℕ, ∃ y z : ℤ, 0 < w ∧
    (w : ℤ) ^ 2 + T (x : ℤ) ^ 2 + Pen y ^ 2 + 2 * Pen z ^ 2 = (848 : ℤ) :=
  ⟨8, 4, (-4 : ℤ), (-1 : ℤ), by norm_num, by decide⟩
private theorem exists_849 (h0 : 0 < 849) :
    ∃ w x : ℕ, ∃ y z : ℤ, 0 < w ∧
    (w : ℤ) ^ 2 + T (x : ℤ) ^ 2 + Pen y ^ 2 + 2 * Pen z ^ 2 = (849 : ℤ) :=
  ⟨4, 7, (-2 : ℤ), (0 : ℤ), by norm_num, by decide⟩
private theorem exists_850 (h0 : 0 < 850) :
    ∃ w x : ℕ, ∃ y z : ℤ, 0 < w ∧
    (w : ℤ) ^ 2 + T (x : ℤ) ^ 2 + Pen y ^ 2 + 2 * Pen z ^ 2 = (850 : ℤ) :=
  ⟨3, 7, (-2 : ℤ), (-1 : ℤ), by norm_num, by decide⟩
private theorem exists_851 (h0 : 0 < 851) :
    ∃ w x : ℕ, ∃ y z : ℤ, 0 < w ∧
    (w : ℤ) ^ 2 + T (x : ℤ) ^ 2 + Pen y ^ 2 + 2 * Pen z ^ 2 = (851 : ℤ) :=
  ⟨4, 7, (-2 : ℤ), (1 : ℤ), by norm_num, by decide⟩
private theorem exists_852 (h0 : 0 < 852) :
    ∃ w x : ℕ, ∃ y z : ℤ, 0 < w ∧
    (w : ℤ) ^ 2 + T (x : ℤ) ^ 2 + Pen y ^ 2 + 2 * Pen z ^ 2 = (852 : ℤ) :=
  ⟨8, 7, (-1 : ℤ), (0 : ℤ), by norm_num, by decide⟩
private theorem exists_853 (h0 : 0 < 853) :
    ∃ w x : ℕ, ∃ y z : ℤ, 0 < w ∧
    (w : ℤ) ^ 2 + T (x : ℤ) ^ 2 + Pen y ^ 2 + 2 * Pen z ^ 2 = (853 : ℤ) :=
  ⟨6, 7, (2 : ℤ), (-1 : ℤ), by norm_num, by decide⟩
private theorem exists_854 (h0 : 0 < 854) :
    ∃ w x : ℕ, ∃ y z : ℤ, 0 < w ∧
    (w : ℤ) ^ 2 + T (x : ℤ) ^ 2 + Pen y ^ 2 + 2 * Pen z ^ 2 = (854 : ℤ) :=
  ⟨4, 7, (-1 : ℤ), (2 : ℤ), by norm_num, by decide⟩
private theorem exists_855 (h0 : 0 < 855) :
    ∃ w x : ℕ, ∃ y z : ℤ, 0 < w ∧
    (w : ℤ) ^ 2 + T (x : ℤ) ^ 2 + Pen y ^ 2 + 2 * Pen z ^ 2 = (855 : ℤ) :=
  ⟨6, 5, (3 : ℤ), (-3 : ℤ), by norm_num, by decide⟩
private theorem exists_856 (h0 : 0 < 856) :
    ∃ w x : ℕ, ∃ y z : ℤ, 0 < w ∧
    (w : ℤ) ^ 2 + T (x : ℤ) ^ 2 + Pen y ^ 2 + 2 * Pen z ^ 2 = (856 : ℤ) :=
  ⟨7, 5, (4 : ℤ), (-2 : ℤ), by norm_num, by decide⟩
private theorem exists_857 (h0 : 0 < 857) :
    ∃ w x : ℕ, ∃ y z : ℤ, 0 < w ∧
    (w : ℤ) ^ 2 + T (x : ℤ) ^ 2 + Pen y ^ 2 + 2 * Pen z ^ 2 = (857 : ℤ) :=
  ⟨4, 7, (-2 : ℤ), (-1 : ℤ), by norm_num, by decide⟩
private theorem exists_858 (h0 : 0 < 858) :
    ∃ w x : ℕ, ∃ y z : ℤ, 0 < w ∧
    (w : ℤ) ^ 2 + T (x : ℤ) ^ 2 + Pen y ^ 2 + 2 * Pen z ^ 2 = (858 : ℤ) :=
  ⟨5, 7, (-2 : ℤ), (0 : ℤ), by norm_num, by decide⟩
private theorem exists_859 (h0 : 0 < 859) :
    ∃ w x : ℕ, ∃ y z : ℤ, 0 < w ∧
    (w : ℤ) ^ 2 + T (x : ℤ) ^ 2 + Pen y ^ 2 + 2 * Pen z ^ 2 = (859 : ℤ) :=
  ⟨5, 7, (0 : ℤ), (2 : ℤ), by norm_num, by decide⟩
private theorem exists_860 (h0 : 0 < 860) :
    ∃ w x : ℕ, ∃ y z : ℤ, 0 < w ∧
    (w : ℤ) ^ 2 + T (x : ℤ) ^ 2 + Pen y ^ 2 + 2 * Pen z ^ 2 = (860 : ℤ) :=
  ⟨1, 7, (2 : ℤ), (2 : ℤ), by norm_num, by decide⟩
private theorem exists_861 (h0 : 0 < 861) :
    ∃ w x : ℕ, ∃ y z : ℤ, 0 < w ∧
    (w : ℤ) ^ 2 + T (x : ℤ) ^ 2 + Pen y ^ 2 + 2 * Pen z ^ 2 = (861 : ℤ) :=
  ⟨12, 5, (4 : ℤ), (-1 : ℤ), by norm_num, by decide⟩
private theorem exists_862 (h0 : 0 < 862) :
    ∃ w x : ℕ, ∃ y z : ℤ, 0 < w ∧
    (w : ℤ) ^ 2 + T (x : ℤ) ^ 2 + Pen y ^ 2 + 2 * Pen z ^ 2 = (862 : ℤ) :=
  ⟨6, 4, (-4 : ℤ), (2 : ℤ), by norm_num, by decide⟩
private theorem exists_863 (h0 : 0 < 863) :
    ∃ w x : ℕ, ∃ y z : ℤ, 0 < w ∧
    (w : ℤ) ^ 2 + T (x : ℤ) ^ 2 + Pen y ^ 2 + 2 * Pen z ^ 2 = (863 : ℤ) :=
  ⟨2, 7, (2 : ℤ), (2 : ℤ), by norm_num, by decide⟩
private theorem exists_864 (h0 : 0 < 864) :
    ∃ w x : ℕ, ∃ y z : ℤ, 0 < w ∧
    (w : ℤ) ^ 2 + T (x : ℤ) ^ 2 + Pen y ^ 2 + 2 * Pen z ^ 2 = (864 : ℤ) :=
  ⟨9, 2, (-4 : ℤ), (-2 : ℤ), by norm_num, by decide⟩
private theorem exists_865 (h0 : 0 < 865) :
    ∃ w x : ℕ, ∃ y z : ℤ, 0 < w ∧
    (w : ℤ) ^ 2 + T (x : ℤ) ^ 2 + Pen y ^ 2 + 2 * Pen z ^ 2 = (865 : ℤ) :=
  ⟨9, 4, (-4 : ℤ), (-1 : ℤ), by norm_num, by decide⟩
private theorem exists_866 (h0 : 0 < 866) :
    ∃ w x : ℕ, ∃ y z : ℤ, 0 < w ∧
    (w : ℤ) ^ 2 + T (x : ℤ) ^ 2 + Pen y ^ 2 + 2 * Pen z ^ 2 = (866 : ℤ) :=
  ⟨5, 7, (-2 : ℤ), (-1 : ℤ), by norm_num, by decide⟩
private theorem exists_867 (h0 : 0 < 867) :
    ∃ w x : ℕ, ∃ y z : ℤ, 0 < w ∧
    (w : ℤ) ^ 2 + T (x : ℤ) ^ 2 + Pen y ^ 2 + 2 * Pen z ^ 2 = (867 : ℤ) :=
  ⟨9, 7, (0 : ℤ), (1 : ℤ), by norm_num, by decide⟩
private theorem exists_868 (h0 : 0 < 868) :
    ∃ w x : ℕ, ∃ y z : ℤ, 0 < w ∧
    (w : ℤ) ^ 2 + T (x : ℤ) ^ 2 + Pen y ^ 2 + 2 * Pen z ^ 2 = (868 : ℤ) :=
  ⟨3, 7, (2 : ℤ), (2 : ℤ), by norm_num, by decide⟩
private theorem exists_869 (h0 : 0 < 869) :
    ∃ w x : ℕ, ∃ y z : ℤ, 0 < w ∧
    (w : ℤ) ^ 2 + T (x : ℤ) ^ 2 + Pen y ^ 2 + 2 * Pen z ^ 2 = (869 : ℤ) :=
  ⟨6, 7, (-2 : ℤ), (0 : ℤ), by norm_num, by decide⟩
private theorem exists_870 (h0 : 0 < 870) :
    ∃ w x : ℕ, ∃ y z : ℤ, 0 < w ∧
    (w : ℤ) ^ 2 + T (x : ℤ) ^ 2 + Pen y ^ 2 + 2 * Pen z ^ 2 = (870 : ℤ) :=
  ⟨6, 7, (0 : ℤ), (2 : ℤ), by norm_num, by decide⟩
private theorem exists_871 (h0 : 0 < 871) :
    ∃ w x : ℕ, ∃ y z : ℤ, 0 < w ∧
    (w : ℤ) ^ 2 + T (x : ℤ) ^ 2 + Pen y ^ 2 + 2 * Pen z ^ 2 = (871 : ℤ) :=
  ⟨6, 7, (-2 : ℤ), (1 : ℤ), by norm_num, by decide⟩
private theorem exists_872 (h0 : 0 < 872) :
    ∃ w x : ℕ, ∃ y z : ℤ, 0 < w ∧
    (w : ℤ) ^ 2 + T (x : ℤ) ^ 2 + Pen y ^ 2 + 2 * Pen z ^ 2 = (872 : ℤ) :=
  ⟨8, 3, (4 : ℤ), (3 : ℤ), by norm_num, by decide⟩
private theorem exists_873 (h0 : 0 < 873) :
    ∃ w x : ℕ, ∃ y z : ℤ, 0 < w ∧
    (w : ℤ) ^ 2 + T (x : ℤ) ^ 2 + Pen y ^ 2 + 2 * Pen z ^ 2 = (873 : ℤ) :=
  ⟨1, 4, (4 : ℤ), (3 : ℤ), by norm_num, by decide⟩
private theorem exists_874 (h0 : 0 < 874) :
    ∃ w x : ℕ, ∃ y z : ℤ, 0 < w ∧
    (w : ℤ) ^ 2 + T (x : ℤ) ^ 2 + Pen y ^ 2 + 2 * Pen z ^ 2 = (874 : ℤ) :=
  ⟨1, 6, (3 : ℤ), (3 : ℤ), by norm_num, by decide⟩
private theorem exists_875 (h0 : 0 < 875) :
    ∃ w x : ℕ, ∃ y z : ℤ, 0 < w ∧
    (w : ℤ) ^ 2 + T (x : ℤ) ^ 2 + Pen y ^ 2 + 2 * Pen z ^ 2 = (875 : ℤ) :=
  ⟨1, 4, (-4 : ℤ), (-2 : ℤ), by norm_num, by decide⟩
private theorem exists_876 (h0 : 0 < 876) :
    ∃ w x : ℕ, ∃ y z : ℤ, 0 < w ∧
    (w : ℤ) ^ 2 + T (x : ℤ) ^ 2 + Pen y ^ 2 + 2 * Pen z ^ 2 = (876 : ℤ) :=
  ⟨2, 4, (4 : ℤ), (3 : ℤ), by norm_num, by decide⟩
private theorem exists_877 (h0 : 0 < 877) :
    ∃ w x : ℕ, ∃ y z : ℤ, 0 < w ∧
    (w : ℤ) ^ 2 + T (x : ℤ) ^ 2 + Pen y ^ 2 + 2 * Pen z ^ 2 = (877 : ℤ) :=
  ⟨2, 6, (3 : ℤ), (3 : ℤ), by norm_num, by decide⟩
private theorem exists_878 (h0 : 0 < 878) :
    ∃ w x : ℕ, ∃ y z : ℤ, 0 < w ∧
    (w : ℤ) ^ 2 + T (x : ℤ) ^ 2 + Pen y ^ 2 + 2 * Pen z ^ 2 = (878 : ℤ) :=
  ⟨2, 4, (-4 : ℤ), (-2 : ℤ), by norm_num, by decide⟩
private theorem exists_879 (h0 : 0 < 879) :
    ∃ w x : ℕ, ∃ y z : ℤ, 0 < w ∧
    (w : ℤ) ^ 2 + T (x : ℤ) ^ 2 + Pen y ^ 2 + 2 * Pen z ^ 2 = (879 : ℤ) :=
  ⟨12, 2, (-4 : ℤ), (2 : ℤ), by norm_num, by decide⟩
private theorem exists_880 (h0 : 0 < 880) :
    ∃ w x : ℕ, ∃ y z : ℤ, 0 < w ∧
    (w : ℤ) ^ 2 + T (x : ℤ) ^ 2 + Pen y ^ 2 + 2 * Pen z ^ 2 = (880 : ℤ) :=
  ⟨11, 5, (4 : ℤ), (2 : ℤ), by norm_num, by decide⟩
private theorem exists_881 (h0 : 0 < 881) :
    ∃ w x : ℕ, ∃ y z : ℤ, 0 < w ∧
    (w : ℤ) ^ 2 + T (x : ℤ) ^ 2 + Pen y ^ 2 + 2 * Pen z ^ 2 = (881 : ℤ) :=
  ⟨3, 4, (4 : ℤ), (3 : ℤ), by norm_num, by decide⟩
private theorem exists_882 (h0 : 0 < 882) :
    ∃ w x : ℕ, ∃ y z : ℤ, 0 < w ∧
    (w : ℤ) ^ 2 + T (x : ℤ) ^ 2 + Pen y ^ 2 + 2 * Pen z ^ 2 = (882 : ℤ) :=
  ⟨3, 6, (3 : ℤ), (3 : ℤ), by norm_num, by decide⟩
private theorem exists_883 (h0 : 0 < 883) :
    ∃ w x : ℕ, ∃ y z : ℤ, 0 < w ∧
    (w : ℤ) ^ 2 + T (x : ℤ) ^ 2 + Pen y ^ 2 + 2 * Pen z ^ 2 = (883 : ℤ) :=
  ⟨1, 7, (0 : ℤ), (-2 : ℤ), by norm_num, by decide⟩
private theorem exists_884 (h0 : 0 < 884) :
    ∃ w x : ℕ, ∃ y z : ℤ, 0 < w ∧
    (w : ℤ) ^ 2 + T (x : ℤ) ^ 2 + Pen y ^ 2 + 2 * Pen z ^ 2 = (884 : ℤ) :=
  ⟨1, 7, (-2 : ℤ), (2 : ℤ), by norm_num, by decide⟩
private theorem exists_885 (h0 : 0 < 885) :
    ∃ w x : ℕ, ∃ y z : ℤ, 0 < w ∧
    (w : ℤ) ^ 2 + T (x : ℤ) ^ 2 + Pen y ^ 2 + 2 * Pen z ^ 2 = (885 : ℤ) :=
  ⟨10, 7, (1 : ℤ), (0 : ℤ), by norm_num, by decide⟩
private theorem exists_886 (h0 : 0 < 886) :
    ∃ w x : ℕ, ∃ y z : ℤ, 0 < w ∧
    (w : ℤ) ^ 2 + T (x : ℤ) ^ 2 + Pen y ^ 2 + 2 * Pen z ^ 2 = (886 : ℤ) :=
  ⟨2, 7, (0 : ℤ), (-2 : ℤ), by norm_num, by decide⟩
private theorem exists_887 (h0 : 0 < 887) :
    ∃ w x : ℕ, ∃ y z : ℤ, 0 < w ∧
    (w : ℤ) ^ 2 + T (x : ℤ) ^ 2 + Pen y ^ 2 + 2 * Pen z ^ 2 = (887 : ℤ) :=
  ⟨1, 7, (-1 : ℤ), (-2 : ℤ), by norm_num, by decide⟩
private theorem exists_888 (h0 : 0 < 888) :
    ∃ w x : ℕ, ∃ y z : ℤ, 0 < w ∧
    (w : ℤ) ^ 2 + T (x : ℤ) ^ 2 + Pen y ^ 2 + 2 * Pen z ^ 2 = (888 : ℤ) :=
  ⟨4, 4, (4 : ℤ), (3 : ℤ), by norm_num, by decide⟩
private theorem exists_889 (h0 : 0 < 889) :
    ∃ w x : ℕ, ∃ y z : ℤ, 0 < w ∧
    (w : ℤ) ^ 2 + T (x : ℤ) ^ 2 + Pen y ^ 2 + 2 * Pen z ^ 2 = (889 : ℤ) :=
  ⟨4, 6, (3 : ℤ), (3 : ℤ), by norm_num, by decide⟩
private theorem exists_890 (h0 : 0 < 890) :
    ∃ w x : ℕ, ∃ y z : ℤ, 0 < w ∧
    (w : ℤ) ^ 2 + T (x : ℤ) ^ 2 + Pen y ^ 2 + 2 * Pen z ^ 2 = (890 : ℤ) :=
  ⟨2, 7, (-1 : ℤ), (-2 : ℤ), by norm_num, by decide⟩
private theorem exists_891 (h0 : 0 < 891) :
    ∃ w x : ℕ, ∃ y z : ℤ, 0 < w ∧
    (w : ℤ) ^ 2 + T (x : ℤ) ^ 2 + Pen y ^ 2 + 2 * Pen z ^ 2 = (891 : ℤ) :=
  ⟨3, 7, (0 : ℤ), (-2 : ℤ), by norm_num, by decide⟩
private theorem exists_892 (h0 : 0 < 892) :
    ∃ w x : ℕ, ∃ y z : ℤ, 0 < w ∧
    (w : ℤ) ^ 2 + T (x : ℤ) ^ 2 + Pen y ^ 2 + 2 * Pen z ^ 2 = (892 : ℤ) :=
  ⟨1, 6, (0 : ℤ), (-3 : ℤ), by norm_num, by decide⟩
private theorem exists_893 (h0 : 0 < 893) :
    ∃ w x : ℕ, ∃ y z : ℤ, 0 < w ∧
    (w : ℤ) ^ 2 + T (x : ℤ) ^ 2 + Pen y ^ 2 + 2 * Pen z ^ 2 = (893 : ℤ) :=
  ⟨1, 6, (1 : ℤ), (-3 : ℤ), by norm_num, by decide⟩
private theorem exists_894 (h0 : 0 < 894) :
    ∃ w x : ℕ, ∃ y z : ℤ, 0 < w ∧
    (w : ℤ) ^ 2 + T (x : ℤ) ^ 2 + Pen y ^ 2 + 2 * Pen z ^ 2 = (894 : ℤ) :=
  ⟨11, 1, (4 : ℤ), (3 : ℤ), by norm_num, by decide⟩
private theorem exists_895 (h0 : 0 < 895) :
    ∃ w x : ℕ, ∃ y z : ℤ, 0 < w ∧
    (w : ℤ) ^ 2 + T (x : ℤ) ^ 2 + Pen y ^ 2 + 2 * Pen z ^ 2 = (895 : ℤ) :=
  ⟨2, 6, (0 : ℤ), (-3 : ℤ), by norm_num, by decide⟩
private theorem exists_896 (h0 : 0 < 896) :
    ∃ w x : ℕ, ∃ y z : ℤ, 0 < w ∧
    (w : ℤ) ^ 2 + T (x : ℤ) ^ 2 + Pen y ^ 2 + 2 * Pen z ^ 2 = (896 : ℤ) :=
  ⟨1, 6, (-1 : ℤ), (-3 : ℤ), by norm_num, by decide⟩
private theorem exists_897 (h0 : 0 < 897) :
    ∃ w x : ℕ, ∃ y z : ℤ, 0 < w ∧
    (w : ℤ) ^ 2 + T (x : ℤ) ^ 2 + Pen y ^ 2 + 2 * Pen z ^ 2 = (897 : ℤ) :=
  ⟨5, 4, (4 : ℤ), (3 : ℤ), by norm_num, by decide⟩
private theorem exists_898 (h0 : 0 < 898) :
    ∃ w x : ℕ, ∃ y z : ℤ, 0 < w ∧
    (w : ℤ) ^ 2 + T (x : ℤ) ^ 2 + Pen y ^ 2 + 2 * Pen z ^ 2 = (898 : ℤ) :=
  ⟨4, 7, (0 : ℤ), (-2 : ℤ), by norm_num, by decide⟩
private theorem exists_899 (h0 : 0 < 899) :
    ∃ w x : ℕ, ∃ y z : ℤ, 0 < w ∧
    (w : ℤ) ^ 2 + T (x : ℤ) ^ 2 + Pen y ^ 2 + 2 * Pen z ^ 2 = (899 : ℤ) :=
  ⟨2, 6, (-1 : ℤ), (-3 : ℤ), by norm_num, by decide⟩
private theorem exists_900 (h0 : 0 < 900) :
    ∃ w x : ℕ, ∃ y z : ℤ, 0 < w ∧
    (w : ℤ) ^ 2 + T (x : ℤ) ^ 2 + Pen y ^ 2 + 2 * Pen z ^ 2 = (900 : ℤ) :=
  ⟨3, 6, (0 : ℤ), (-3 : ℤ), by norm_num, by decide⟩

private theorem block_751_775 (n : ℕ) (hlo : 751 ≤ n) (hhi : n ≤ 775) (h0 : 0 < n) :
    ∃ w x : ℕ, ∃ y z : ℤ, 0 < w ∧
    (w : ℤ) ^ 2 + T (x : ℤ) ^ 2 + Pen y ^ 2 + 2 * Pen z ^ 2 = (n : ℤ) := by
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
private theorem block_776_800 (n : ℕ) (hlo : 776 ≤ n) (hhi : n ≤ 800) (h0 : 0 < n) :
    ∃ w x : ℕ, ∃ y z : ℤ, 0 < w ∧
    (w : ℤ) ^ 2 + T (x : ℤ) ^ 2 + Pen y ^ 2 + 2 * Pen z ^ 2 = (n : ℤ) := by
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
private theorem block_801_825 (n : ℕ) (hlo : 801 ≤ n) (hhi : n ≤ 825) (h0 : 0 < n) :
    ∃ w x : ℕ, ∃ y z : ℤ, 0 < w ∧
    (w : ℤ) ^ 2 + T (x : ℤ) ^ 2 + Pen y ^ 2 + 2 * Pen z ^ 2 = (n : ℤ) := by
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
private theorem block_826_850 (n : ℕ) (hlo : 826 ≤ n) (hhi : n ≤ 850) (h0 : 0 < n) :
    ∃ w x : ℕ, ∃ y z : ℤ, 0 < w ∧
    (w : ℤ) ^ 2 + T (x : ℤ) ^ 2 + Pen y ^ 2 + 2 * Pen z ^ 2 = (n : ℤ) := by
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
private theorem block_851_875 (n : ℕ) (hlo : 851 ≤ n) (hhi : n ≤ 875) (h0 : 0 < n) :
    ∃ w x : ℕ, ∃ y z : ℤ, 0 < w ∧
    (w : ℤ) ^ 2 + T (x : ℤ) ^ 2 + Pen y ^ 2 + 2 * Pen z ^ 2 = (n : ℤ) := by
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
private theorem block_876_900 (n : ℕ) (hlo : 876 ≤ n) (hhi : n ≤ 900) (h0 : 0 < n) :
    ∃ w x : ℕ, ∃ y z : ℤ, 0 < w ∧
    (w : ℤ) ^ 2 + T (x : ℤ) ^ 2 + Pen y ^ 2 + 2 * Pen z ^ 2 = (n : ℤ) := by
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

private theorem of_range (n : ℕ) (hlo : 751 ≤ n) (hN : n ≤ 900) (h0 : 0 < n) :
    ∃ w x : ℕ, ∃ y z : ℤ, 0 < w ∧
    (w : ℤ) ^ 2 + T (x : ℤ) ^ 2 + Pen y ^ 2 + 2 * Pen z ^ 2 = (n : ℤ) := by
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

def H1 : Prop := ∀ n : ℕ, 750 < n → n ≤ 900 → 0 < n → ∃ w x : ℕ, ∃ y z : ℤ, 0 < w ∧
    (w : ℤ) ^ 2 + T (x : ℤ) ^ 2 + Pen y ^ 2 + 2 * Pen z ^ 2 = (n : ℤ)

def H2 : Prop := ∀ n : ℕ, 900 < n → 0 < n → ∃ w x : ℕ, ∃ y z : ℤ, 0 < w ∧
    (w : ℤ) ^ 2 + T (x : ℤ) ^ 2 + Pen y ^ 2 + 2 * Pen z ^ 2 = (n : ℤ)

theorem H1_holds : H1 := by
  intro n hlo hhi h0
  have hl : 751 ≤ n := by omega
  exact of_range n hl hhi h0

theorem main : H1 → H2 → OMA.R_oeis_a306606_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 n hlo a0
  by_cases hle : n ≤ 900
  · exact h1 n hlo hle a0
  · exact h2 n (by omega) a0

end OMA.R_oeis_a306606_R1_H2_R1_H2_R1_H2_R1_H2_R1

import OMAReductions.R_oeis_a283196_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1
import Mathlib

/-! Threshold split for H2 of oeis-a283196.R1.H1.R1.H2.R1.H2.R1.H2.R1.H2.R1 at n = 900 (cases in [751, 900]). -/

namespace OMA.R_oeis_a283196_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

private theorem exists_751 : ∃ x y z w : ℤ, 0 < w ∧ |y| ≤ |z| ∧ IsSquare (2 * x + y) ∧ IsSquare (2 * x + z) ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 751 :=
  ⟨(-5 : ℤ), (11 : ℤ), (11 : ℤ), (22 : ℤ), by norm_num, by norm_num, ⟨1, by norm_num⟩, ⟨1, by norm_num⟩, by norm_num⟩
private theorem exists_752 : ∃ x y z w : ℤ, 0 < w ∧ |y| ≤ |z| ∧ IsSquare (2 * x + y) ∧ IsSquare (2 * x + z) ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 752 :=
  ⟨(-4 : ℤ), (12 : ℤ), (24 : ℤ), (4 : ℤ), by norm_num, by norm_num, ⟨2, by norm_num⟩, ⟨4, by norm_num⟩, by norm_num⟩
private theorem exists_753 : ∃ x y z w : ℤ, 0 < w ∧ |y| ≤ |z| ∧ IsSquare (2 * x + y) ∧ IsSquare (2 * x + z) ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 753 :=
  ⟨(-8 : ℤ), (16 : ℤ), (17 : ℤ), (12 : ℤ), by norm_num, by norm_num, ⟨0, by norm_num⟩, ⟨1, by norm_num⟩, by norm_num⟩
private theorem exists_754 : ∃ x y z w : ℤ, 0 < w ∧ |y| ≤ |z| ∧ IsSquare (2 * x + y) ∧ IsSquare (2 * x + z) ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 754 :=
  ⟨(-9 : ℤ), (18 : ℤ), (18 : ℤ), (5 : ℤ), by norm_num, by norm_num, ⟨0, by norm_num⟩, ⟨0, by norm_num⟩, by norm_num⟩
private theorem exists_755 : ∃ x y z w : ℤ, 0 < w ∧ |y| ≤ |z| ∧ IsSquare (2 * x + y) ∧ IsSquare (2 * x + z) ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 755 :=
  ⟨(-7 : ℤ), (15 : ℤ), (15 : ℤ), (16 : ℤ), by norm_num, by norm_num, ⟨1, by norm_num⟩, ⟨1, by norm_num⟩, by norm_num⟩
private theorem exists_756 : ∃ x y z w : ℤ, 0 < w ∧ |y| ≤ |z| ∧ IsSquare (2 * x + y) ∧ IsSquare (2 * x + z) ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 756 :=
  ⟨(-8 : ℤ), (16 : ℤ), (20 : ℤ), (6 : ℤ), by norm_num, by norm_num, ⟨0, by norm_num⟩, ⟨2, by norm_num⟩, by norm_num⟩
private theorem exists_757 : ∃ x y z w : ℤ, 0 < w ∧ |y| ≤ |z| ∧ IsSquare (2 * x + y) ∧ IsSquare (2 * x + z) ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 757 :=
  ⟨(-8 : ℤ), (17 : ℤ), (20 : ℤ), (2 : ℤ), by norm_num, by norm_num, ⟨1, by norm_num⟩, ⟨2, by norm_num⟩, by norm_num⟩
private theorem exists_758 : ∃ x y z w : ℤ, 0 < w ∧ |y| ≤ |z| ∧ IsSquare (2 * x + y) ∧ IsSquare (2 * x + z) ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 758 :=
  ⟨(-6 : ℤ), (16 : ℤ), (21 : ℤ), (5 : ℤ), by norm_num, by norm_num, ⟨2, by norm_num⟩, ⟨3, by norm_num⟩, by norm_num⟩
private theorem exists_759 : ∃ x y z w : ℤ, 0 < w ∧ |y| ≤ |z| ∧ IsSquare (2 * x + y) ∧ IsSquare (2 * x + z) ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 759 :=
  ⟨(-7 : ℤ), (14 : ℤ), (15 : ℤ), (17 : ℤ), by norm_num, by norm_num, ⟨0, by norm_num⟩, ⟨1, by norm_num⟩, by norm_num⟩
private theorem exists_760 : ∃ x y z w : ℤ, 0 < w ∧ |y| ≤ |z| ∧ IsSquare (2 * x + y) ∧ IsSquare (2 * x + z) ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 760 :=
  ⟨(-6 : ℤ), (12 : ℤ), (16 : ℤ), (18 : ℤ), by norm_num, by norm_num, ⟨0, by norm_num⟩, ⟨2, by norm_num⟩, by norm_num⟩
private theorem exists_761 : ∃ x y z w : ℤ, 0 < w ∧ |y| ≤ |z| ∧ IsSquare (2 * x + y) ∧ IsSquare (2 * x + z) ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 761 :=
  ⟨(-7 : ℤ), (18 : ℤ), (18 : ℤ), (8 : ℤ), by norm_num, by norm_num, ⟨2, by norm_num⟩, ⟨2, by norm_num⟩, by norm_num⟩
private theorem exists_762 : ∃ x y z w : ℤ, 0 < w ∧ |y| ≤ |z| ∧ IsSquare (2 * x + y) ∧ IsSquare (2 * x + z) ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 762 :=
  ⟨(-8 : ℤ), (17 : ℤ), (20 : ℤ), (3 : ℤ), by norm_num, by norm_num, ⟨1, by norm_num⟩, ⟨2, by norm_num⟩, by norm_num⟩
private theorem exists_763 : ∃ x y z w : ℤ, 0 < w ∧ |y| ≤ |z| ∧ IsSquare (2 * x + y) ∧ IsSquare (2 * x + z) ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 763 :=
  ⟨(-8 : ℤ), (17 : ℤ), (17 : ℤ), (11 : ℤ), by norm_num, by norm_num, ⟨1, by norm_num⟩, ⟨1, by norm_num⟩, by norm_num⟩
private theorem exists_764 : ∃ x y z w : ℤ, 0 < w ∧ |y| ≤ |z| ∧ IsSquare (2 * x + y) ∧ IsSquare (2 * x + z) ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 764 :=
  ⟨(-1 : ℤ), (3 : ℤ), (27 : ℤ), (5 : ℤ), by norm_num, by norm_num, ⟨1, by norm_num⟩, ⟨5, by norm_num⟩, by norm_num⟩
private theorem exists_765 : ∃ x y z w : ℤ, 0 < w ∧ |y| ≤ |z| ∧ IsSquare (2 * x + y) ∧ IsSquare (2 * x + z) ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 765 :=
  ⟨(-9 : ℤ), (18 : ℤ), (18 : ℤ), (6 : ℤ), by norm_num, by norm_num, ⟨0, by norm_num⟩, ⟨0, by norm_num⟩, by norm_num⟩
private theorem exists_766 : ∃ x y z w : ℤ, 0 < w ∧ |y| ≤ |z| ∧ IsSquare (2 * x + y) ∧ IsSquare (2 * x + z) ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 766 :=
  ⟨(-2 : ℤ), (8 : ℤ), (13 : ℤ), (23 : ℤ), by norm_num, by norm_num, ⟨2, by norm_num⟩, ⟨3, by norm_num⟩, by norm_num⟩
private theorem exists_767 : ∃ x y z w : ℤ, 0 < w ∧ |y| ≤ |z| ∧ IsSquare (2 * x + y) ∧ IsSquare (2 * x + z) ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 767 :=
  ⟨(-9 : ℤ), (18 : ℤ), (19 : ℤ), (1 : ℤ), by norm_num, by norm_num, ⟨0, by norm_num⟩, ⟨1, by norm_num⟩, by norm_num⟩
private theorem exists_768 : ∃ x y z w : ℤ, 0 < w ∧ |y| ≤ |z| ∧ IsSquare (2 * x + y) ∧ IsSquare (2 * x + z) ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 768 :=
  ⟨(0 : ℤ), (16 : ℤ), (16 : ℤ), (16 : ℤ), by norm_num, by norm_num, ⟨4, by norm_num⟩, ⟨4, by norm_num⟩, by norm_num⟩
private theorem exists_769 : ∃ x y z w : ℤ, 0 < w ∧ |y| ≤ |z| ∧ IsSquare (2 * x + y) ∧ IsSquare (2 * x + z) ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 769 :=
  ⟨(-8 : ℤ), (16 : ℤ), (20 : ℤ), (7 : ℤ), by norm_num, by norm_num, ⟨0, by norm_num⟩, ⟨2, by norm_num⟩, by norm_num⟩
private theorem exists_770 : ∃ x y z w : ℤ, 0 < w ∧ |y| ≤ |z| ∧ IsSquare (2 * x + y) ∧ IsSquare (2 * x + z) ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 770 :=
  ⟨(-9 : ℤ), (18 : ℤ), (19 : ℤ), (2 : ℤ), by norm_num, by norm_num, ⟨0, by norm_num⟩, ⟨1, by norm_num⟩, by norm_num⟩
private theorem exists_771 : ∃ x y z w : ℤ, 0 < w ∧ |y| ≤ |z| ∧ IsSquare (2 * x + y) ∧ IsSquare (2 * x + z) ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 771 :=
  ⟨(7 : ℤ), (-5 : ℤ), (11 : ℤ), (24 : ℤ), by norm_num, by norm_num, ⟨3, by norm_num⟩, ⟨5, by norm_num⟩, by norm_num⟩
private theorem exists_772 : ∃ x y z w : ℤ, 0 < w ∧ |y| ≤ |z| ∧ IsSquare (2 * x + y) ∧ IsSquare (2 * x + z) ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 772 :=
  ⟨(-8 : ℤ), (16 : ℤ), (16 : ℤ), (14 : ℤ), by norm_num, by norm_num, ⟨0, by norm_num⟩, ⟨0, by norm_num⟩, by norm_num⟩
private theorem exists_773 : ∃ x y z w : ℤ, 0 < w ∧ |y| ≤ |z| ∧ IsSquare (2 * x + y) ∧ IsSquare (2 * x + z) ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 773 :=
  ⟨(-6 : ℤ), (16 : ℤ), (16 : ℤ), (15 : ℤ), by norm_num, by norm_num, ⟨2, by norm_num⟩, ⟨2, by norm_num⟩, by norm_num⟩
private theorem exists_774 : ∃ x y z w : ℤ, 0 < w ∧ |y| ≤ |z| ∧ IsSquare (2 * x + y) ∧ IsSquare (2 * x + z) ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 774 :=
  ⟨(-6 : ℤ), (13 : ℤ), (13 : ℤ), (20 : ℤ), by norm_num, by norm_num, ⟨1, by norm_num⟩, ⟨1, by norm_num⟩, by norm_num⟩
private theorem exists_775 : ∃ x y z w : ℤ, 0 < w ∧ |y| ≤ |z| ∧ IsSquare (2 * x + y) ∧ IsSquare (2 * x + z) ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 775 :=
  ⟨(-9 : ℤ), (18 : ℤ), (19 : ℤ), (3 : ℤ), by norm_num, by norm_num, ⟨0, by norm_num⟩, ⟨1, by norm_num⟩, by norm_num⟩
private theorem exists_776 : ∃ x y z w : ℤ, 0 < w ∧ |y| ≤ |z| ∧ IsSquare (2 * x + y) ∧ IsSquare (2 * x + z) ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 776 :=
  ⟨(2 : ℤ), (12 : ℤ), (12 : ℤ), (22 : ℤ), by norm_num, by norm_num, ⟨4, by norm_num⟩, ⟨4, by norm_num⟩, by norm_num⟩
private theorem exists_777 : ∃ x y z w : ℤ, 0 < w ∧ |y| ≤ |z| ∧ IsSquare (2 * x + y) ∧ IsSquare (2 * x + z) ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 777 :=
  ⟨(-4 : ℤ), (8 : ℤ), (24 : ℤ), (11 : ℤ), by norm_num, by norm_num, ⟨0, by norm_num⟩, ⟨4, by norm_num⟩, by norm_num⟩
private theorem exists_778 : ∃ x y z w : ℤ, 0 < w ∧ |y| ≤ |z| ∧ IsSquare (2 * x + y) ∧ IsSquare (2 * x + z) ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 778 :=
  ⟨(-9 : ℤ), (18 : ℤ), (18 : ℤ), (7 : ℤ), by norm_num, by norm_num, ⟨0, by norm_num⟩, ⟨0, by norm_num⟩, by norm_num⟩
private theorem exists_779 : ∃ x y z w : ℤ, 0 < w ∧ |y| ≤ |z| ∧ IsSquare (2 * x + y) ∧ IsSquare (2 * x + z) ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 779 :=
  ⟨(3 : ℤ), (3 : ℤ), (19 : ℤ), (20 : ℤ), by norm_num, by norm_num, ⟨3, by norm_num⟩, ⟨5, by norm_num⟩, by norm_num⟩
private theorem exists_780 : ∃ x y z w : ℤ, 0 < w ∧ |y| ≤ |z| ∧ IsSquare (2 * x + y) ∧ IsSquare (2 * x + z) ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 780 :=
  ⟨(1 : ℤ), (-1 : ℤ), (7 : ℤ), (27 : ℤ), by norm_num, by norm_num, ⟨1, by norm_num⟩, ⟨3, by norm_num⟩, by norm_num⟩
private theorem exists_781 : ∃ x y z w : ℤ, 0 < w ∧ |y| ≤ |z| ∧ IsSquare (2 * x + y) ∧ IsSquare (2 * x + z) ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 781 :=
  ⟨(-2 : ℤ), (4 : ℤ), (20 : ℤ), (19 : ℤ), by norm_num, by norm_num, ⟨0, by norm_num⟩, ⟨4, by norm_num⟩, by norm_num⟩
private theorem exists_782 : ∃ x y z w : ℤ, 0 < w ∧ |y| ≤ |z| ∧ IsSquare (2 * x + y) ∧ IsSquare (2 * x + z) ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 782 :=
  ⟨(-9 : ℤ), (18 : ℤ), (19 : ℤ), (4 : ℤ), by norm_num, by norm_num, ⟨0, by norm_num⟩, ⟨1, by norm_num⟩, by norm_num⟩
private theorem exists_783 : ∃ x y z w : ℤ, 0 < w ∧ |y| ≤ |z| ∧ IsSquare (2 * x + y) ∧ IsSquare (2 * x + z) ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 783 :=
  ⟨(-7 : ℤ), (14 : ℤ), (23 : ℤ), (3 : ℤ), by norm_num, by norm_num, ⟨0, by norm_num⟩, ⟨3, by norm_num⟩, by norm_num⟩
private theorem exists_784 : ∃ x y z w : ℤ, 0 < w ∧ |y| ≤ |z| ∧ IsSquare (2 * x + y) ∧ IsSquare (2 * x + z) ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 784 :=
  ⟨(-8 : ℤ), (16 : ℤ), (20 : ℤ), (8 : ℤ), by norm_num, by norm_num, ⟨0, by norm_num⟩, ⟨2, by norm_num⟩, by norm_num⟩
private theorem exists_785 : ∃ x y z w : ℤ, 0 < w ∧ |y| ≤ |z| ∧ IsSquare (2 * x + y) ∧ IsSquare (2 * x + z) ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 785 :=
  ⟨(-6 : ℤ), (13 : ℤ), (16 : ℤ), (18 : ℤ), by norm_num, by norm_num, ⟨1, by norm_num⟩, ⟨2, by norm_num⟩, by norm_num⟩
private theorem exists_786 : ∃ x y z w : ℤ, 0 < w ∧ |y| ≤ |z| ∧ IsSquare (2 * x + y) ∧ IsSquare (2 * x + z) ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 786 :=
  ⟨(-8 : ℤ), (17 : ℤ), (17 : ℤ), (12 : ℤ), by norm_num, by norm_num, ⟨1, by norm_num⟩, ⟨1, by norm_num⟩, by norm_num⟩
private theorem exists_787 : ∃ x y z w : ℤ, 0 < w ∧ |y| ≤ |z| ∧ IsSquare (2 * x + y) ∧ IsSquare (2 * x + z) ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 787 :=
  ⟨(0 : ℤ), (9 : ℤ), (9 : ℤ), (25 : ℤ), by norm_num, by norm_num, ⟨3, by norm_num⟩, ⟨3, by norm_num⟩, by norm_num⟩
private theorem exists_788 : ∃ x y z w : ℤ, 0 < w ∧ |y| ≤ |z| ∧ IsSquare (2 * x + y) ∧ IsSquare (2 * x + z) ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 788 :=
  ⟨(-7 : ℤ), (15 : ℤ), (15 : ℤ), (17 : ℤ), by norm_num, by norm_num, ⟨1, by norm_num⟩, ⟨1, by norm_num⟩, by norm_num⟩
private theorem exists_789 : ∃ x y z w : ℤ, 0 < w ∧ |y| ≤ |z| ∧ IsSquare (2 * x + y) ∧ IsSquare (2 * x + z) ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 789 :=
  ⟨(-8 : ℤ), (17 : ℤ), (20 : ℤ), (6 : ℤ), by norm_num, by norm_num, ⟨1, by norm_num⟩, ⟨2, by norm_num⟩, by norm_num⟩
private theorem exists_790 : ∃ x y z w : ℤ, 0 < w ∧ |y| ≤ |z| ∧ IsSquare (2 * x + y) ∧ IsSquare (2 * x + z) ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 790 :=
  ⟨(-7 : ℤ), (14 : ℤ), (23 : ℤ), (4 : ℤ), by norm_num, by norm_num, ⟨0, by norm_num⟩, ⟨3, by norm_num⟩, by norm_num⟩
private theorem exists_791 : ∃ x y z w : ℤ, 0 < w ∧ |y| ≤ |z| ∧ IsSquare (2 * x + y) ∧ IsSquare (2 * x + z) ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 791 :=
  ⟨(-9 : ℤ), (18 : ℤ), (19 : ℤ), (5 : ℤ), by norm_num, by norm_num, ⟨0, by norm_num⟩, ⟨1, by norm_num⟩, by norm_num⟩
private theorem exists_792 : ∃ x y z w : ℤ, 0 < w ∧ |y| ≤ |z| ∧ IsSquare (2 * x + y) ∧ IsSquare (2 * x + z) ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 792 :=
  ⟨(-2 : ℤ), (8 : ℤ), (20 : ℤ), (18 : ℤ), by norm_num, by norm_num, ⟨2, by norm_num⟩, ⟨4, by norm_num⟩, by norm_num⟩
private theorem exists_793 : ∃ x y z w : ℤ, 0 < w ∧ |y| ≤ |z| ∧ IsSquare (2 * x + y) ∧ IsSquare (2 * x + z) ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 793 :=
  ⟨(-9 : ℤ), (18 : ℤ), (18 : ℤ), (8 : ℤ), by norm_num, by norm_num, ⟨0, by norm_num⟩, ⟨0, by norm_num⟩, by norm_num⟩
private theorem exists_794 : ∃ x y z w : ℤ, 0 < w ∧ |y| ≤ |z| ∧ IsSquare (2 * x + y) ∧ IsSquare (2 * x + z) ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 794 :=
  ⟨(-7 : ℤ), (14 : ℤ), (15 : ℤ), (18 : ℤ), by norm_num, by norm_num, ⟨0, by norm_num⟩, ⟨1, by norm_num⟩, by norm_num⟩
private theorem exists_795 : ∃ x y z w : ℤ, 0 < w ∧ |y| ≤ |z| ∧ IsSquare (2 * x + y) ∧ IsSquare (2 * x + z) ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 795 :=
  ⟨(0 : ℤ), (1 : ℤ), (25 : ℤ), (13 : ℤ), by norm_num, by norm_num, ⟨1, by norm_num⟩, ⟨5, by norm_num⟩, by norm_num⟩
private theorem exists_796 : ∃ x y z w : ℤ, 0 < w ∧ |y| ≤ |z| ∧ IsSquare (2 * x + y) ∧ IsSquare (2 * x + z) ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 796 :=
  ⟨(-5 : ℤ), (11 : ℤ), (11 : ℤ), (23 : ℤ), by norm_num, by norm_num, ⟨1, by norm_num⟩, ⟨1, by norm_num⟩, by norm_num⟩
private theorem exists_797 : ∃ x y z w : ℤ, 0 < w ∧ |y| ≤ |z| ∧ IsSquare (2 * x + y) ∧ IsSquare (2 * x + z) ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 797 :=
  ⟨(-7 : ℤ), (18 : ℤ), (18 : ℤ), (10 : ℤ), by norm_num, by norm_num, ⟨2, by norm_num⟩, ⟨2, by norm_num⟩, by norm_num⟩
private theorem exists_798 : ∃ x y z w : ℤ, 0 < w ∧ |y| ≤ |z| ∧ IsSquare (2 * x + y) ∧ IsSquare (2 * x + z) ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 798 :=
  ⟨(-3 : ℤ), (7 : ℤ), (22 : ℤ), (16 : ℤ), by norm_num, by norm_num, ⟨1, by norm_num⟩, ⟨4, by norm_num⟩, by norm_num⟩
private theorem exists_799 : ∃ x y z w : ℤ, 0 < w ∧ |y| ≤ |z| ∧ IsSquare (2 * x + y) ∧ IsSquare (2 * x + z) ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 799 :=
  ⟨(-7 : ℤ), (14 : ℤ), (23 : ℤ), (5 : ℤ), by norm_num, by norm_num, ⟨0, by norm_num⟩, ⟨3, by norm_num⟩, by norm_num⟩
private theorem exists_800 : ∃ x y z w : ℤ, 0 < w ∧ |y| ≤ |z| ∧ IsSquare (2 * x + y) ∧ IsSquare (2 * x + z) ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 800 :=
  ⟨(-4 : ℤ), (8 : ℤ), (12 : ℤ), (24 : ℤ), by norm_num, by norm_num, ⟨0, by norm_num⟩, ⟨2, by norm_num⟩, by norm_num⟩
private theorem exists_801 : ∃ x y z w : ℤ, 0 < w ∧ |y| ≤ |z| ∧ IsSquare (2 * x + y) ∧ IsSquare (2 * x + z) ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 801 :=
  ⟨(-8 : ℤ), (16 : ℤ), (16 : ℤ), (15 : ℤ), by norm_num, by norm_num, ⟨0, by norm_num⟩, ⟨0, by norm_num⟩, by norm_num⟩
private theorem exists_802 : ∃ x y z w : ℤ, 0 < w ∧ |y| ≤ |z| ∧ IsSquare (2 * x + y) ∧ IsSquare (2 * x + z) ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 802 :=
  ⟨(-9 : ℤ), (18 : ℤ), (19 : ℤ), (6 : ℤ), by norm_num, by norm_num, ⟨0, by norm_num⟩, ⟨1, by norm_num⟩, by norm_num⟩
private theorem exists_803 : ∃ x y z w : ℤ, 0 < w ∧ |y| ≤ |z| ∧ IsSquare (2 * x + y) ∧ IsSquare (2 * x + z) ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 803 :=
  ⟨(-4 : ℤ), (9 : ℤ), (9 : ℤ), (25 : ℤ), by norm_num, by norm_num, ⟨1, by norm_num⟩, ⟨1, by norm_num⟩, by norm_num⟩
private theorem exists_804 : ∃ x y z w : ℤ, 0 < w ∧ |y| ≤ |z| ∧ IsSquare (2 * x + y) ∧ IsSquare (2 * x + z) ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 804 :=
  ⟨(-9 : ℤ), (19 : ℤ), (19 : ℤ), (1 : ℤ), by norm_num, by norm_num, ⟨1, by norm_num⟩, ⟨1, by norm_num⟩, by norm_num⟩
private theorem exists_805 : ∃ x y z w : ℤ, 0 < w ∧ |y| ≤ |z| ∧ IsSquare (2 * x + y) ∧ IsSquare (2 * x + z) ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 805 :=
  ⟨(-8 : ℤ), (16 : ℤ), (17 : ℤ), (14 : ℤ), by norm_num, by norm_num, ⟨0, by norm_num⟩, ⟨1, by norm_num⟩, by norm_num⟩
private theorem exists_806 : ∃ x y z w : ℤ, 0 < w ∧ |y| ≤ |z| ∧ IsSquare (2 * x + y) ∧ IsSquare (2 * x + z) ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 806 :=
  ⟨(0 : ℤ), (9 : ℤ), (25 : ℤ), (10 : ℤ), by norm_num, by norm_num, ⟨3, by norm_num⟩, ⟨5, by norm_num⟩, by norm_num⟩
private theorem exists_807 : ∃ x y z w : ℤ, 0 < w ∧ |y| ≤ |z| ∧ IsSquare (2 * x + y) ∧ IsSquare (2 * x + z) ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 807 :=
  ⟨(-9 : ℤ), (19 : ℤ), (19 : ℤ), (2 : ℤ), by norm_num, by norm_num, ⟨1, by norm_num⟩, ⟨1, by norm_num⟩, by norm_num⟩
private theorem exists_808 : ∃ x y z w : ℤ, 0 < w ∧ |y| ≤ |z| ∧ IsSquare (2 * x + y) ∧ IsSquare (2 * x + z) ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 808 :=
  ⟨(-6 : ℤ), (12 : ℤ), (12 : ℤ), (22 : ℤ), by norm_num, by norm_num, ⟨0, by norm_num⟩, ⟨0, by norm_num⟩, by norm_num⟩
private theorem exists_809 : ∃ x y z w : ℤ, 0 < w ∧ |y| ≤ |z| ∧ IsSquare (2 * x + y) ∧ IsSquare (2 * x + z) ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 809 :=
  ⟨(9 : ℤ), (-2 : ℤ), (-18 : ℤ), (20 : ℤ), by norm_num, by norm_num, ⟨4, by norm_num⟩, ⟨0, by norm_num⟩, by norm_num⟩
private theorem exists_810 : ∃ x y z w : ℤ, 0 < w ∧ |y| ≤ |z| ∧ IsSquare (2 * x + y) ∧ IsSquare (2 * x + z) ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 810 :=
  ⟨(-9 : ℤ), (18 : ℤ), (18 : ℤ), (9 : ℤ), by norm_num, by norm_num, ⟨0, by norm_num⟩, ⟨0, by norm_num⟩, by norm_num⟩
private theorem exists_811 : ∃ x y z w : ℤ, 0 < w ∧ |y| ≤ |z| ∧ IsSquare (2 * x + y) ∧ IsSquare (2 * x + z) ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 811 :=
  ⟨(-8 : ℤ), (17 : ℤ), (17 : ℤ), (13 : ℤ), by norm_num, by norm_num, ⟨1, by norm_num⟩, ⟨1, by norm_num⟩, by norm_num⟩
private theorem exists_812 : ∃ x y z w : ℤ, 0 < w ∧ |y| ≤ |z| ∧ IsSquare (2 * x + y) ∧ IsSquare (2 * x + z) ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 812 :=
  ⟨(-9 : ℤ), (19 : ℤ), (19 : ℤ), (3 : ℤ), by norm_num, by norm_num, ⟨1, by norm_num⟩, ⟨1, by norm_num⟩, by norm_num⟩
private theorem exists_813 : ∃ x y z w : ℤ, 0 < w ∧ |y| ≤ |z| ∧ IsSquare (2 * x + y) ∧ IsSquare (2 * x + z) ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 813 :=
  ⟨(-2 : ℤ), (4 : ℤ), (8 : ℤ), (27 : ℤ), by norm_num, by norm_num, ⟨0, by norm_num⟩, ⟨2, by norm_num⟩, by norm_num⟩
private theorem exists_814 : ∃ x y z w : ℤ, 0 < w ∧ |y| ≤ |z| ∧ IsSquare (2 * x + y) ∧ IsSquare (2 * x + z) ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 814 :=
  ⟨(-6 : ℤ), (16 : ℤ), (21 : ℤ), (9 : ℤ), by norm_num, by norm_num, ⟨2, by norm_num⟩, ⟨3, by norm_num⟩, by norm_num⟩
private theorem exists_815 : ∃ x y z w : ℤ, 0 < w ∧ |y| ≤ |z| ∧ IsSquare (2 * x + y) ∧ IsSquare (2 * x + z) ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 815 :=
  ⟨(-9 : ℤ), (18 : ℤ), (19 : ℤ), (7 : ℤ), by norm_num, by norm_num, ⟨0, by norm_num⟩, ⟨1, by norm_num⟩, by norm_num⟩
private theorem exists_816 : ∃ x y z w : ℤ, 0 < w ∧ |y| ≤ |z| ∧ IsSquare (2 * x + y) ∧ IsSquare (2 * x + z) ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 816 :=
  ⟨(0 : ℤ), (4 : ℤ), (4 : ℤ), (28 : ℤ), by norm_num, by norm_num, ⟨2, by norm_num⟩, ⟨2, by norm_num⟩, by norm_num⟩
private theorem exists_817 : ∃ x y z w : ℤ, 0 < w ∧ |y| ≤ |z| ∧ IsSquare (2 * x + y) ∧ IsSquare (2 * x + z) ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 817 :=
  ⟨(-8 : ℤ), (17 : ℤ), (20 : ℤ), (8 : ℤ), by norm_num, by norm_num, ⟨1, by norm_num⟩, ⟨2, by norm_num⟩, by norm_num⟩
private theorem exists_818 : ∃ x y z w : ℤ, 0 < w ∧ |y| ≤ |z| ∧ IsSquare (2 * x + y) ∧ IsSquare (2 * x + z) ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 818 :=
  ⟨(-7 : ℤ), (18 : ℤ), (18 : ℤ), (11 : ℤ), by norm_num, by norm_num, ⟨2, by norm_num⟩, ⟨2, by norm_num⟩, by norm_num⟩
private theorem exists_819 : ∃ x y z w : ℤ, 0 < w ∧ |y| ≤ |z| ∧ IsSquare (2 * x + y) ∧ IsSquare (2 * x + z) ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 819 :=
  ⟨(-9 : ℤ), (19 : ℤ), (19 : ℤ), (4 : ℤ), by norm_num, by norm_num, ⟨1, by norm_num⟩, ⟨1, by norm_num⟩, by norm_num⟩
private theorem exists_820 : ∃ x y z w : ℤ, 0 < w ∧ |y| ≤ |z| ∧ IsSquare (2 * x + y) ∧ IsSquare (2 * x + z) ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 820 :=
  ⟨(-8 : ℤ), (16 : ℤ), (20 : ℤ), (10 : ℤ), by norm_num, by norm_num, ⟨0, by norm_num⟩, ⟨2, by norm_num⟩, by norm_num⟩
private theorem exists_821 : ∃ x y z w : ℤ, 0 < w ∧ |y| ≤ |z| ∧ IsSquare (2 * x + y) ∧ IsSquare (2 * x + z) ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 821 :=
  ⟨(-3 : ℤ), (6 : ℤ), (10 : ℤ), (26 : ℤ), by norm_num, by norm_num, ⟨0, by norm_num⟩, ⟨2, by norm_num⟩, by norm_num⟩
private theorem exists_822 : ∃ x y z w : ℤ, 0 < w ∧ |y| ≤ |z| ∧ IsSquare (2 * x + y) ∧ IsSquare (2 * x + z) ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 822 :=
  ⟨(-6 : ℤ), (13 : ℤ), (16 : ℤ), (19 : ℤ), by norm_num, by norm_num, ⟨1, by norm_num⟩, ⟨2, by norm_num⟩, by norm_num⟩
private theorem exists_823 : ∃ x y z w : ℤ, 0 < w ∧ |y| ≤ |z| ∧ IsSquare (2 * x + y) ∧ IsSquare (2 * x + z) ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 823 :=
  ⟨(-7 : ℤ), (14 : ℤ), (23 : ℤ), (7 : ℤ), by norm_num, by norm_num, ⟨0, by norm_num⟩, ⟨3, by norm_num⟩, by norm_num⟩
private theorem exists_824 : ∃ x y z w : ℤ, 0 < w ∧ |y| ≤ |z| ∧ IsSquare (2 * x + y) ∧ IsSquare (2 * x + z) ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 824 :=
  ⟨(2 : ℤ), (0 : ℤ), (12 : ℤ), (26 : ℤ), by norm_num, by norm_num, ⟨2, by norm_num⟩, ⟨4, by norm_num⟩, by norm_num⟩
private theorem exists_825 : ∃ x y z w : ℤ, 0 < w ∧ |y| ≤ |z| ∧ IsSquare (2 * x + y) ∧ IsSquare (2 * x + z) ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 825 :=
  ⟨(-7 : ℤ), (14 : ℤ), (18 : ℤ), (16 : ℤ), by norm_num, by norm_num, ⟨0, by norm_num⟩, ⟨2, by norm_num⟩, by norm_num⟩
private theorem exists_826 : ∃ x y z w : ℤ, 0 < w ∧ |y| ≤ |z| ∧ IsSquare (2 * x + y) ∧ IsSquare (2 * x + z) ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 826 :=
  ⟨(-5 : ℤ), (10 : ℤ), (26 : ℤ), (5 : ℤ), by norm_num, by norm_num, ⟨0, by norm_num⟩, ⟨4, by norm_num⟩, by norm_num⟩
private theorem exists_827 : ∃ x y z w : ℤ, 0 < w ∧ |y| ≤ |z| ∧ IsSquare (2 * x + y) ∧ IsSquare (2 * x + z) ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 827 :=
  ⟨(-4 : ℤ), (9 : ℤ), (17 : ℤ), (21 : ℤ), by norm_num, by norm_num, ⟨1, by norm_num⟩, ⟨3, by norm_num⟩, by norm_num⟩
private theorem exists_828 : ∃ x y z w : ℤ, 0 < w ∧ |y| ≤ |z| ∧ IsSquare (2 * x + y) ∧ IsSquare (2 * x + z) ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 828 :=
  ⟨(-9 : ℤ), (19 : ℤ), (19 : ℤ), (5 : ℤ), by norm_num, by norm_num, ⟨1, by norm_num⟩, ⟨1, by norm_num⟩, by norm_num⟩
private theorem exists_829 : ∃ x y z w : ℤ, 0 < w ∧ |y| ≤ |z| ∧ IsSquare (2 * x + y) ∧ IsSquare (2 * x + z) ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 829 :=
  ⟨(-9 : ℤ), (18 : ℤ), (18 : ℤ), (10 : ℤ), by norm_num, by norm_num, ⟨0, by norm_num⟩, ⟨0, by norm_num⟩, by norm_num⟩
private theorem exists_830 : ∃ x y z w : ℤ, 0 < w ∧ |y| ≤ |z| ∧ IsSquare (2 * x + y) ∧ IsSquare (2 * x + z) ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 830 :=
  ⟨(-9 : ℤ), (18 : ℤ), (19 : ℤ), (8 : ℤ), by norm_num, by norm_num, ⟨0, by norm_num⟩, ⟨1, by norm_num⟩, by norm_num⟩
private theorem exists_831 : ∃ x y z w : ℤ, 0 < w ∧ |y| ≤ |z| ∧ IsSquare (2 * x + y) ∧ IsSquare (2 * x + z) ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 831 :=
  ⟨(-7 : ℤ), (14 : ℤ), (15 : ℤ), (19 : ℤ), by norm_num, by norm_num, ⟨0, by norm_num⟩, ⟨1, by norm_num⟩, by norm_num⟩
private theorem exists_832 : ∃ x y z w : ℤ, 0 < w ∧ |y| ≤ |z| ∧ IsSquare (2 * x + y) ∧ IsSquare (2 * x + z) ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 832 :=
  ⟨(-8 : ℤ), (16 : ℤ), (16 : ℤ), (16 : ℤ), by norm_num, by norm_num, ⟨0, by norm_num⟩, ⟨0, by norm_num⟩, by norm_num⟩
private theorem exists_833 : ∃ x y z w : ℤ, 0 < w ∧ |y| ≤ |z| ∧ IsSquare (2 * x + y) ∧ IsSquare (2 * x + z) ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 833 :=
  ⟨(-6 : ℤ), (12 : ℤ), (13 : ℤ), (22 : ℤ), by norm_num, by norm_num, ⟨0, by norm_num⟩, ⟨1, by norm_num⟩, by norm_num⟩
private theorem exists_834 : ∃ x y z w : ℤ, 0 < w ∧ |y| ≤ |z| ∧ IsSquare (2 * x + y) ∧ IsSquare (2 * x + z) ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 834 :=
  ⟨(-8 : ℤ), (16 : ℤ), (17 : ℤ), (15 : ℤ), by norm_num, by norm_num, ⟨0, by norm_num⟩, ⟨1, by norm_num⟩, by norm_num⟩
private theorem exists_835 : ∃ x y z w : ℤ, 0 < w ∧ |y| ≤ |z| ∧ IsSquare (2 * x + y) ∧ IsSquare (2 * x + z) ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 835 :=
  ⟨(1 : ℤ), (-1 : ℤ), (7 : ℤ), (28 : ℤ), by norm_num, by norm_num, ⟨1, by norm_num⟩, ⟨3, by norm_num⟩, by norm_num⟩
private theorem exists_836 : ∃ x y z w : ℤ, 0 < w ∧ |y| ≤ |z| ∧ IsSquare (2 * x + y) ∧ IsSquare (2 * x + z) ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 836 :=
  ⟨(-6 : ℤ), (12 : ℤ), (16 : ℤ), (20 : ℤ), by norm_num, by norm_num, ⟨0, by norm_num⟩, ⟨2, by norm_num⟩, by norm_num⟩
private theorem exists_837 : ∃ x y z w : ℤ, 0 < w ∧ |y| ≤ |z| ∧ IsSquare (2 * x + y) ∧ IsSquare (2 * x + z) ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 837 :=
  ⟨(-6 : ℤ), (16 : ℤ), (16 : ℤ), (17 : ℤ), by norm_num, by norm_num, ⟨2, by norm_num⟩, ⟨2, by norm_num⟩, by norm_num⟩
private theorem exists_838 : ∃ x y z w : ℤ, 0 < w ∧ |y| ≤ |z| ∧ IsSquare (2 * x + y) ∧ IsSquare (2 * x + z) ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 838 :=
  ⟨(-8 : ℤ), (17 : ℤ), (17 : ℤ), (14 : ℤ), by norm_num, by norm_num, ⟨1, by norm_num⟩, ⟨1, by norm_num⟩, by norm_num⟩
private theorem exists_839 : ∃ x y z w : ℤ, 0 < w ∧ |y| ≤ |z| ∧ IsSquare (2 * x + y) ∧ IsSquare (2 * x + z) ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 839 :=
  ⟨(-9 : ℤ), (19 : ℤ), (19 : ℤ), (6 : ℤ), by norm_num, by norm_num, ⟨1, by norm_num⟩, ⟨1, by norm_num⟩, by norm_num⟩
private theorem exists_840 : ∃ x y z w : ℤ, 0 < w ∧ |y| ≤ |z| ∧ IsSquare (2 * x + y) ∧ IsSquare (2 * x + z) ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 840 :=
  ⟨(-2 : ℤ), (20 : ℤ), (20 : ℤ), (6 : ℤ), by norm_num, by norm_num, ⟨4, by norm_num⟩, ⟨4, by norm_num⟩, by norm_num⟩
private theorem exists_841 : ∃ x y z w : ℤ, 0 < w ∧ |y| ≤ |z| ∧ IsSquare (2 * x + y) ∧ IsSquare (2 * x + z) ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 841 :=
  ⟨(-8 : ℤ), (16 : ℤ), (20 : ℤ), (11 : ℤ), by norm_num, by norm_num, ⟨0, by norm_num⟩, ⟨2, by norm_num⟩, by norm_num⟩
private theorem exists_842 : ∃ x y z w : ℤ, 0 < w ∧ |y| ≤ |z| ∧ IsSquare (2 * x + y) ∧ IsSquare (2 * x + z) ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 842 :=
  ⟨(-6 : ℤ), (13 : ℤ), (21 : ℤ), (14 : ℤ), by norm_num, by norm_num, ⟨1, by norm_num⟩, ⟨3, by norm_num⟩, by norm_num⟩
private theorem exists_843 : ∃ x y z w : ℤ, 0 < w ∧ |y| ≤ |z| ∧ IsSquare (2 * x + y) ∧ IsSquare (2 * x + z) ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 843 :=
  ⟨(-5 : ℤ), (11 : ℤ), (11 : ℤ), (24 : ℤ), by norm_num, by norm_num, ⟨1, by norm_num⟩, ⟨1, by norm_num⟩, by norm_num⟩
private theorem exists_844 : ∃ x y z w : ℤ, 0 < w ∧ |y| ≤ |z| ∧ IsSquare (2 * x + y) ∧ IsSquare (2 * x + z) ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 844 :=
  ⟨(1 : ℤ), (-1 : ℤ), (-1 : ℤ), (29 : ℤ), by norm_num, by norm_num, ⟨1, by norm_num⟩, ⟨1, by norm_num⟩, by norm_num⟩
private theorem exists_845 : ∃ x y z w : ℤ, 0 < w ∧ |y| ≤ |z| ∧ IsSquare (2 * x + y) ∧ IsSquare (2 * x + z) ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 845 :=
  ⟨(-1 : ℤ), (6 : ℤ), (18 : ℤ), (22 : ℤ), by norm_num, by norm_num, ⟨2, by norm_num⟩, ⟨4, by norm_num⟩, by norm_num⟩
private theorem exists_846 : ∃ x y z w : ℤ, 0 < w ∧ |y| ≤ |z| ∧ IsSquare (2 * x + y) ∧ IsSquare (2 * x + z) ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 846 :=
  ⟨(-6 : ℤ), (12 : ℤ), (21 : ℤ), (15 : ℤ), by norm_num, by norm_num, ⟨0, by norm_num⟩, ⟨3, by norm_num⟩, by norm_num⟩
private theorem exists_847 : ∃ x y z w : ℤ, 0 < w ∧ |y| ≤ |z| ∧ IsSquare (2 * x + y) ∧ IsSquare (2 * x + z) ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 847 :=
  ⟨(-9 : ℤ), (18 : ℤ), (19 : ℤ), (9 : ℤ), by norm_num, by norm_num, ⟨0, by norm_num⟩, ⟨1, by norm_num⟩, by norm_num⟩
private theorem exists_848 : ∃ x y z w : ℤ, 0 < w ∧ |y| ≤ |z| ∧ IsSquare (2 * x + y) ∧ IsSquare (2 * x + z) ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 848 :=
  ⟨(0 : ℤ), (4 : ℤ), (16 : ℤ), (24 : ℤ), by norm_num, by norm_num, ⟨2, by norm_num⟩, ⟨4, by norm_num⟩, by norm_num⟩
private theorem exists_849 : ∃ x y z w : ℤ, 0 < w ∧ |y| ≤ |z| ∧ IsSquare (2 * x + y) ∧ IsSquare (2 * x + z) ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 849 :=
  ⟨(-4 : ℤ), (8 : ℤ), (12 : ℤ), (25 : ℤ), by norm_num, by norm_num, ⟨0, by norm_num⟩, ⟨2, by norm_num⟩, by norm_num⟩
private theorem exists_850 : ∃ x y z w : ℤ, 0 < w ∧ |y| ≤ |z| ∧ IsSquare (2 * x + y) ∧ IsSquare (2 * x + z) ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 850 :=
  ⟨(-9 : ℤ), (18 : ℤ), (18 : ℤ), (11 : ℤ), by norm_num, by norm_num, ⟨0, by norm_num⟩, ⟨0, by norm_num⟩, by norm_num⟩
private theorem exists_851 : ∃ x y z w : ℤ, 0 < w ∧ |y| ≤ |z| ∧ IsSquare (2 * x + y) ∧ IsSquare (2 * x + z) ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 851 :=
  ⟨(0 : ℤ), (1 : ℤ), (25 : ℤ), (15 : ℤ), by norm_num, by norm_num, ⟨1, by norm_num⟩, ⟨5, by norm_num⟩, by norm_num⟩
private theorem exists_852 : ∃ x y z w : ℤ, 0 < w ∧ |y| ≤ |z| ∧ IsSquare (2 * x + y) ∧ IsSquare (2 * x + z) ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 852 :=
  ⟨(-9 : ℤ), (19 : ℤ), (19 : ℤ), (7 : ℤ), by norm_num, by norm_num, ⟨1, by norm_num⟩, ⟨1, by norm_num⟩, by norm_num⟩
private theorem exists_853 : ∃ x y z w : ℤ, 0 < w ∧ |y| ≤ |z| ∧ IsSquare (2 * x + y) ∧ IsSquare (2 * x + z) ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 853 :=
  ⟨(-8 : ℤ), (17 : ℤ), (20 : ℤ), (10 : ℤ), by norm_num, by norm_num, ⟨1, by norm_num⟩, ⟨2, by norm_num⟩, by norm_num⟩
private theorem exists_854 : ∃ x y z w : ℤ, 0 < w ∧ |y| ≤ |z| ∧ IsSquare (2 * x + y) ∧ IsSquare (2 * x + z) ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 854 :=
  ⟨(-7 : ℤ), (15 : ℤ), (18 : ℤ), (16 : ℤ), by norm_num, by norm_num, ⟨1, by norm_num⟩, ⟨2, by norm_num⟩, by norm_num⟩
private theorem exists_855 : ∃ x y z w : ℤ, 0 < w ∧ |y| ≤ |z| ∧ IsSquare (2 * x + y) ∧ IsSquare (2 * x + z) ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 855 :=
  ⟨(-7 : ℤ), (14 : ℤ), (23 : ℤ), (9 : ℤ), by norm_num, by norm_num, ⟨0, by norm_num⟩, ⟨3, by norm_num⟩, by norm_num⟩
private theorem exists_856 : ∃ x y z w : ℤ, 0 < w ∧ |y| ≤ |z| ∧ IsSquare (2 * x + y) ∧ IsSquare (2 * x + z) ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 856 :=
  ⟨(6 : ℤ), (-12 : ℤ), (24 : ℤ), (10 : ℤ), by norm_num, by norm_num, ⟨0, by norm_num⟩, ⟨6, by norm_num⟩, by norm_num⟩
private theorem exists_857 : ∃ x y z w : ℤ, 0 < w ∧ |y| ≤ |z| ∧ IsSquare (2 * x + y) ∧ IsSquare (2 * x + z) ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 857 :=
  ⟨(-4 : ℤ), (12 : ℤ), (24 : ℤ), (11 : ℤ), by norm_num, by norm_num, ⟨2, by norm_num⟩, ⟨4, by norm_num⟩, by norm_num⟩
private theorem exists_858 : ∃ x y z w : ℤ, 0 < w ∧ |y| ≤ |z| ∧ IsSquare (2 * x + y) ∧ IsSquare (2 * x + z) ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 858 :=
  ⟨(-7 : ℤ), (14 : ℤ), (18 : ℤ), (17 : ℤ), by norm_num, by norm_num, ⟨0, by norm_num⟩, ⟨2, by norm_num⟩, by norm_num⟩
private theorem exists_859 : ∃ x y z w : ℤ, 0 < w ∧ |y| ≤ |z| ∧ IsSquare (2 * x + y) ∧ IsSquare (2 * x + z) ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 859 :=
  ⟨(-3 : ℤ), (7 : ℤ), (15 : ℤ), (24 : ℤ), by norm_num, by norm_num, ⟨1, by norm_num⟩, ⟨3, by norm_num⟩, by norm_num⟩
private theorem exists_860 : ∃ x y z w : ℤ, 0 < w ∧ |y| ≤ |z| ∧ IsSquare (2 * x + y) ∧ IsSquare (2 * x + z) ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 860 :=
  ⟨(-7 : ℤ), (15 : ℤ), (15 : ℤ), (19 : ℤ), by norm_num, by norm_num, ⟨1, by norm_num⟩, ⟨1, by norm_num⟩, by norm_num⟩
private theorem exists_861 : ∃ x y z w : ℤ, 0 < w ∧ |y| ≤ |z| ∧ IsSquare (2 * x + y) ∧ IsSquare (2 * x + z) ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 861 :=
  ⟨(-6 : ℤ), (13 : ℤ), (16 : ℤ), (20 : ℤ), by norm_num, by norm_num, ⟨1, by norm_num⟩, ⟨2, by norm_num⟩, by norm_num⟩
private theorem exists_862 : ∃ x y z w : ℤ, 0 < w ∧ |y| ≤ |z| ∧ IsSquare (2 * x + y) ∧ IsSquare (2 * x + z) ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 862 :=
  ⟨(-3 : ℤ), (15 : ℤ), (22 : ℤ), (12 : ℤ), by norm_num, by norm_num, ⟨3, by norm_num⟩, ⟨4, by norm_num⟩, by norm_num⟩
private theorem exists_863 : ∃ x y z w : ℤ, 0 < w ∧ |y| ≤ |z| ∧ IsSquare (2 * x + y) ∧ IsSquare (2 * x + z) ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 863 :=
  ⟨(-3 : ℤ), (10 : ℤ), (15 : ℤ), (23 : ℤ), by norm_num, by norm_num, ⟨2, by norm_num⟩, ⟨3, by norm_num⟩, by norm_num⟩
private theorem exists_864 : ∃ x y z w : ℤ, 0 < w ∧ |y| ≤ |z| ∧ IsSquare (2 * x + y) ∧ IsSquare (2 * x + z) ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 864 :=
  ⟨(-8 : ℤ), (16 : ℤ), (20 : ℤ), (12 : ℤ), by norm_num, by norm_num, ⟨0, by norm_num⟩, ⟨2, by norm_num⟩, by norm_num⟩
private theorem exists_865 : ∃ x y z w : ℤ, 0 < w ∧ |y| ≤ |z| ∧ IsSquare (2 * x + y) ∧ IsSquare (2 * x + z) ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 865 :=
  ⟨(-8 : ℤ), (16 : ℤ), (16 : ℤ), (17 : ℤ), by norm_num, by norm_num, ⟨0, by norm_num⟩, ⟨0, by norm_num⟩, by norm_num⟩
private theorem exists_866 : ∃ x y z w : ℤ, 0 < w ∧ |y| ≤ |z| ∧ IsSquare (2 * x + y) ∧ IsSquare (2 * x + z) ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 866 :=
  ⟨(-9 : ℤ), (18 : ℤ), (19 : ℤ), (10 : ℤ), by norm_num, by norm_num, ⟨0, by norm_num⟩, ⟨1, by norm_num⟩, by norm_num⟩
private theorem exists_867 : ∃ x y z w : ℤ, 0 < w ∧ |y| ≤ |z| ∧ IsSquare (2 * x + y) ∧ IsSquare (2 * x + z) ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 867 :=
  ⟨(-9 : ℤ), (19 : ℤ), (19 : ℤ), (8 : ℤ), by norm_num, by norm_num, ⟨1, by norm_num⟩, ⟨1, by norm_num⟩, by norm_num⟩
private theorem exists_868 : ∃ x y z w : ℤ, 0 < w ∧ |y| ≤ |z| ∧ IsSquare (2 * x + y) ∧ IsSquare (2 * x + z) ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 868 :=
  ⟨(-8 : ℤ), (20 : ℤ), (20 : ℤ), (2 : ℤ), by norm_num, by norm_num, ⟨2, by norm_num⟩, ⟨2, by norm_num⟩, by norm_num⟩
private theorem exists_869 : ∃ x y z w : ℤ, 0 < w ∧ |y| ≤ |z| ∧ IsSquare (2 * x + y) ∧ IsSquare (2 * x + z) ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 869 :=
  ⟨(-4 : ℤ), (9 : ℤ), (24 : ℤ), (14 : ℤ), by norm_num, by norm_num, ⟨1, by norm_num⟩, ⟨4, by norm_num⟩, by norm_num⟩
private theorem exists_870 : ∃ x y z w : ℤ, 0 < w ∧ |y| ≤ |z| ∧ IsSquare (2 * x + y) ∧ IsSquare (2 * x + z) ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 870 :=
  ⟨(-7 : ℤ), (14 : ℤ), (15 : ℤ), (20 : ℤ), by norm_num, by norm_num, ⟨0, by norm_num⟩, ⟨1, by norm_num⟩, by norm_num⟩
private theorem exists_871 : ∃ x y z w : ℤ, 0 < w ∧ |y| ≤ |z| ∧ IsSquare (2 * x + y) ∧ IsSquare (2 * x + z) ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 871 :=
  ⟨(-6 : ℤ), (13 : ℤ), (21 : ℤ), (15 : ℤ), by norm_num, by norm_num, ⟨1, by norm_num⟩, ⟨3, by norm_num⟩, by norm_num⟩
private theorem exists_872 : ∃ x y z w : ℤ, 0 < w ∧ |y| ≤ |z| ∧ IsSquare (2 * x + y) ∧ IsSquare (2 * x + z) ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 872 :=
  ⟨(-6 : ℤ), (16 : ℤ), (16 : ℤ), (18 : ℤ), by norm_num, by norm_num, ⟨2, by norm_num⟩, ⟨2, by norm_num⟩, by norm_num⟩
private theorem exists_873 : ∃ x y z w : ℤ, 0 < w ∧ |y| ≤ |z| ∧ IsSquare (2 * x + y) ∧ IsSquare (2 * x + z) ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 873 :=
  ⟨(-9 : ℤ), (18 : ℤ), (18 : ℤ), (12 : ℤ), by norm_num, by norm_num, ⟨0, by norm_num⟩, ⟨0, by norm_num⟩, by norm_num⟩
private theorem exists_874 : ∃ x y z w : ℤ, 0 < w ∧ |y| ≤ |z| ∧ IsSquare (2 * x + y) ∧ IsSquare (2 * x + z) ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 874 :=
  ⟨(-8 : ℤ), (17 : ℤ), (20 : ℤ), (11 : ℤ), by norm_num, by norm_num, ⟨1, by norm_num⟩, ⟨2, by norm_num⟩, by norm_num⟩
private theorem exists_875 : ∃ x y z w : ℤ, 0 < w ∧ |y| ≤ |z| ∧ IsSquare (2 * x + y) ∧ IsSquare (2 * x + z) ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 875 :=
  ⟨(0 : ℤ), (9 : ℤ), (25 : ℤ), (13 : ℤ), by norm_num, by norm_num, ⟨3, by norm_num⟩, ⟨5, by norm_num⟩, by norm_num⟩
private theorem exists_876 : ∃ x y z w : ℤ, 0 < w ∧ |y| ≤ |z| ∧ IsSquare (2 * x + y) ∧ IsSquare (2 * x + z) ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 876 :=
  ⟨(-1 : ℤ), (11 : ℤ), (27 : ℤ), (5 : ℤ), by norm_num, by norm_num, ⟨3, by norm_num⟩, ⟨5, by norm_num⟩, by norm_num⟩
private theorem exists_877 : ∃ x y z w : ℤ, 0 < w ∧ |y| ≤ |z| ∧ IsSquare (2 * x + y) ∧ IsSquare (2 * x + z) ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 877 :=
  ⟨(-6 : ℤ), (12 : ℤ), (16 : ℤ), (21 : ℤ), by norm_num, by norm_num, ⟨0, by norm_num⟩, ⟨2, by norm_num⟩, by norm_num⟩
private theorem exists_878 : ∃ x y z w : ℤ, 0 < w ∧ |y| ≤ |z| ∧ IsSquare (2 * x + y) ∧ IsSquare (2 * x + z) ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 878 :=
  ⟨(-6 : ℤ), (12 : ℤ), (13 : ℤ), (23 : ℤ), by norm_num, by norm_num, ⟨0, by norm_num⟩, ⟨1, by norm_num⟩, by norm_num⟩
private theorem exists_879 : ∃ x y z w : ℤ, 0 < w ∧ |y| ≤ |z| ∧ IsSquare (2 * x + y) ∧ IsSquare (2 * x + z) ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 879 :=
  ⟨(-2 : ℤ), (5 : ℤ), (29 : ℤ), (3 : ℤ), by norm_num, by norm_num, ⟨1, by norm_num⟩, ⟨5, by norm_num⟩, by norm_num⟩
private theorem exists_880 : ∃ x y z w : ℤ, 0 < w ∧ |y| ≤ |z| ∧ IsSquare (2 * x + y) ∧ IsSquare (2 * x + z) ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 880 :=
  ⟨(-8 : ℤ), (20 : ℤ), (20 : ℤ), (4 : ℤ), by norm_num, by norm_num, ⟨2, by norm_num⟩, ⟨2, by norm_num⟩, by norm_num⟩
private theorem exists_881 : ∃ x y z w : ℤ, 0 < w ∧ |y| ≤ |z| ∧ IsSquare (2 * x + y) ∧ IsSquare (2 * x + z) ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 881 :=
  ⟨(-4 : ℤ), (8 : ℤ), (24 : ℤ), (15 : ℤ), by norm_num, by norm_num, ⟨0, by norm_num⟩, ⟨4, by norm_num⟩, by norm_num⟩
private theorem exists_882 : ∃ x y z w : ℤ, 0 < w ∧ |y| ≤ |z| ∧ IsSquare (2 * x + y) ∧ IsSquare (2 * x + z) ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 882 :=
  ⟨(-7 : ℤ), (14 : ℤ), (14 : ℤ), (21 : ℤ), by norm_num, by norm_num, ⟨0, by norm_num⟩, ⟨0, by norm_num⟩, by norm_num⟩
private theorem exists_883 : ∃ x y z w : ℤ, 0 < w ∧ |y| ≤ |z| ∧ IsSquare (2 * x + y) ∧ IsSquare (2 * x + z) ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 883 :=
  ⟨(-4 : ℤ), (17 : ℤ), (17 : ℤ), (17 : ℤ), by norm_num, by norm_num, ⟨3, by norm_num⟩, ⟨3, by norm_num⟩, by norm_num⟩
private theorem exists_884 : ∃ x y z w : ℤ, 0 < w ∧ |y| ≤ |z| ∧ IsSquare (2 * x + y) ∧ IsSquare (2 * x + z) ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 884 :=
  ⟨(-9 : ℤ), (19 : ℤ), (19 : ℤ), (9 : ℤ), by norm_num, by norm_num, ⟨1, by norm_num⟩, ⟨1, by norm_num⟩, by norm_num⟩
private theorem exists_885 : ∃ x y z w : ℤ, 0 < w ∧ |y| ≤ |z| ∧ IsSquare (2 * x + y) ∧ IsSquare (2 * x + z) ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 885 :=
  ⟨(-4 : ℤ), (17 : ℤ), (24 : ℤ), (2 : ℤ), by norm_num, by norm_num, ⟨3, by norm_num⟩, ⟨4, by norm_num⟩, by norm_num⟩
private theorem exists_886 : ∃ x y z w : ℤ, 0 < w ∧ |y| ≤ |z| ∧ IsSquare (2 * x + y) ∧ IsSquare (2 * x + z) ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 886 :=
  ⟨(-5 : ℤ), (10 : ℤ), (19 : ℤ), (20 : ℤ), by norm_num, by norm_num, ⟨0, by norm_num⟩, ⟨3, by norm_num⟩, by norm_num⟩
private theorem exists_887 : ∃ x y z w : ℤ, 0 < w ∧ |y| ≤ |z| ∧ IsSquare (2 * x + y) ∧ IsSquare (2 * x + z) ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 887 :=
  ⟨(-9 : ℤ), (18 : ℤ), (19 : ℤ), (11 : ℤ), by norm_num, by norm_num, ⟨0, by norm_num⟩, ⟨1, by norm_num⟩, by norm_num⟩
private theorem exists_888 : ∃ x y z w : ℤ, 0 < w ∧ |y| ≤ |z| ∧ IsSquare (2 * x + y) ∧ IsSquare (2 * x + z) ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 888 :=
  ⟨(14 : ℤ), (8 : ℤ), (-12 : ℤ), (22 : ℤ), by norm_num, by norm_num, ⟨6, by norm_num⟩, ⟨4, by norm_num⟩, by norm_num⟩
private theorem exists_889 : ∃ x y z w : ℤ, 0 < w ∧ |y| ≤ |z| ∧ IsSquare (2 * x + y) ∧ IsSquare (2 * x + z) ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 889 :=
  ⟨(-8 : ℤ), (16 : ℤ), (20 : ℤ), (13 : ℤ), by norm_num, by norm_num, ⟨0, by norm_num⟩, ⟨2, by norm_num⟩, by norm_num⟩
private theorem exists_890 : ∃ x y z w : ℤ, 0 < w ∧ |y| ≤ |z| ∧ IsSquare (2 * x + y) ∧ IsSquare (2 * x + z) ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 890 :=
  ⟨(-9 : ℤ), (18 : ℤ), (22 : ℤ), (1 : ℤ), by norm_num, by norm_num, ⟨0, by norm_num⟩, ⟨2, by norm_num⟩, by norm_num⟩
private theorem exists_891 : ∃ x y z w : ℤ, 0 < w ∧ |y| ≤ |z| ∧ IsSquare (2 * x + y) ∧ IsSquare (2 * x + z) ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 891 :=
  ⟨(-5 : ℤ), (19 : ℤ), (19 : ℤ), (12 : ℤ), by norm_num, by norm_num, ⟨3, by norm_num⟩, ⟨3, by norm_num⟩, by norm_num⟩
private theorem exists_892 : ∃ x y z w : ℤ, 0 < w ∧ |y| ≤ |z| ∧ IsSquare (2 * x + y) ∧ IsSquare (2 * x + z) ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 892 :=
  ⟨(-5 : ℤ), (11 : ℤ), (11 : ℤ), (25 : ℤ), by norm_num, by norm_num, ⟨1, by norm_num⟩, ⟨1, by norm_num⟩, by norm_num⟩
private theorem exists_893 : ∃ x y z w : ℤ, 0 < w ∧ |y| ≤ |z| ∧ IsSquare (2 * x + y) ∧ IsSquare (2 * x + z) ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 893 :=
  ⟨(-9 : ℤ), (18 : ℤ), (22 : ℤ), (2 : ℤ), by norm_num, by norm_num, ⟨0, by norm_num⟩, ⟨2, by norm_num⟩, by norm_num⟩
private theorem exists_894 : ∃ x y z w : ℤ, 0 < w ∧ |y| ≤ |z| ∧ IsSquare (2 * x + y) ∧ IsSquare (2 * x + z) ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 894 :=
  ⟨(6 : ℤ), (-8 : ℤ), (13 : ℤ), (25 : ℤ), by norm_num, by norm_num, ⟨2, by norm_num⟩, ⟨5, by norm_num⟩, by norm_num⟩
private theorem exists_895 : ∃ x y z w : ℤ, 0 < w ∧ |y| ≤ |z| ∧ IsSquare (2 * x + y) ∧ IsSquare (2 * x + z) ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 895 :=
  ⟨(-7 : ℤ), (14 : ℤ), (23 : ℤ), (11 : ℤ), by norm_num, by norm_num, ⟨0, by norm_num⟩, ⟨3, by norm_num⟩, by norm_num⟩
private theorem exists_896 : ∃ x y z w : ℤ, 0 < w ∧ |y| ≤ |z| ∧ IsSquare (2 * x + y) ∧ IsSquare (2 * x + z) ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 896 :=
  ⟨(8 : ℤ), (0 : ℤ), (-16 : ℤ), (24 : ℤ), by norm_num, by norm_num, ⟨4, by norm_num⟩, ⟨0, by norm_num⟩, by norm_num⟩
private theorem exists_897 : ∃ x y z w : ℤ, 0 < w ∧ |y| ≤ |z| ∧ IsSquare (2 * x + y) ∧ IsSquare (2 * x + z) ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 897 :=
  ⟨(-8 : ℤ), (17 : ℤ), (20 : ℤ), (12 : ℤ), by norm_num, by norm_num, ⟨1, by norm_num⟩, ⟨2, by norm_num⟩, by norm_num⟩
private theorem exists_898 : ∃ x y z w : ℤ, 0 < w ∧ |y| ≤ |z| ∧ IsSquare (2 * x + y) ∧ IsSquare (2 * x + z) ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 898 :=
  ⟨(-9 : ℤ), (18 : ℤ), (18 : ℤ), (13 : ℤ), by norm_num, by norm_num, ⟨0, by norm_num⟩, ⟨0, by norm_num⟩, by norm_num⟩
private theorem exists_899 : ∃ x y z w : ℤ, 0 < w ∧ |y| ≤ |z| ∧ IsSquare (2 * x + y) ∧ IsSquare (2 * x + z) ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 899 :=
  ⟨(-7 : ℤ), (15 : ℤ), (15 : ℤ), (20 : ℤ), by norm_num, by norm_num, ⟨1, by norm_num⟩, ⟨1, by norm_num⟩, by norm_num⟩
private theorem exists_900 : ∃ x y z w : ℤ, 0 < w ∧ |y| ≤ |z| ∧ IsSquare (2 * x + y) ∧ IsSquare (2 * x + z) ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 900 :=
  ⟨(-8 : ℤ), (16 : ℤ), (16 : ℤ), (18 : ℤ), by norm_num, by norm_num, ⟨0, by norm_num⟩, ⟨0, by norm_num⟩, by norm_num⟩

private theorem block_751_775 (n : ℕ) (hlo : 751 ≤ n) (hhi : n ≤ 775) :
    ∃ x y z w : ℤ, 0 < w ∧ |y| ≤ |z| ∧ IsSquare (2 * x + y) ∧ IsSquare (2 * x + z) ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = n := by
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
    ∃ x y z w : ℤ, 0 < w ∧ |y| ≤ |z| ∧ IsSquare (2 * x + y) ∧ IsSquare (2 * x + z) ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = n := by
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
    ∃ x y z w : ℤ, 0 < w ∧ |y| ≤ |z| ∧ IsSquare (2 * x + y) ∧ IsSquare (2 * x + z) ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = n := by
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
    ∃ x y z w : ℤ, 0 < w ∧ |y| ≤ |z| ∧ IsSquare (2 * x + y) ∧ IsSquare (2 * x + z) ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = n := by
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
    ∃ x y z w : ℤ, 0 < w ∧ |y| ≤ |z| ∧ IsSquare (2 * x + y) ∧ IsSquare (2 * x + z) ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = n := by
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
    ∃ x y z w : ℤ, 0 < w ∧ |y| ≤ |z| ∧ IsSquare (2 * x + y) ∧ IsSquare (2 * x + z) ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = n := by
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
    ∃ x y z w : ℤ, 0 < w ∧ |y| ≤ |z| ∧ IsSquare (2 * x + y) ∧ IsSquare (2 * x + z) ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = n := by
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

def H1 : Prop := ∀ n : ℕ, 750 < n → n ≤ 900 → ∃ x y z w : ℤ, 0 < w ∧ |y| ≤ |z| ∧ IsSquare (2 * x + y) ∧ IsSquare (2 * x + z) ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = n

def H2 : Prop := ∀ n : ℕ, 900 < n → ∃ x y z w : ℤ, 0 < w ∧ |y| ≤ |z| ∧ IsSquare (2 * x + y) ∧ IsSquare (2 * x + z) ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = n

theorem H1_holds : H1 := by
  intro n hlo hhi
  have hl : 751 ≤ n := by omega
  exact of_range n hl hhi

theorem main : H1 → H2 → OMA.R_oeis_a283196_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 n hlo
  by_cases hle : n ≤ 900
  · exact h1 n hlo hle
  · exact h2 n (by omega)

end OMA.R_oeis_a283196_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

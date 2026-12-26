import OMAReductions.R_oeis_a230040_R1_H2_R1_H2_R1_H2_R1_H2_R1
import Mathlib

/-! Threshold split for H2 of oeis-a230040.R1.H2.R1.H2.R1.H2.R1.H2.R1 at n = 900 (cases in [751, 900]). -/

namespace OMA.R_oeis_a230040_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

open OMA.S_oeis_a230040

private theorem exists_751 : ∃ x y z : ℕ, x + y + z = 751 ∧ y ≤ z ∧ IsSophieGermain (6 * x - 1) ∧ IsSophieGermain (6 * y - 1) ∧ IsSophieGermain (6 * z - 1) ∧ IsSophieGermain (6 * x * y - 1) ∧ IsSophieGermain (6 * x * z - 1) :=
  ⟨1, 15, 735, by norm_num, by norm_num, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩⟩
private theorem exists_752 : ∃ x y z : ℕ, x + y + z = 752 ∧ y ≤ z ∧ IsSophieGermain (6 * x - 1) ∧ IsSophieGermain (6 * y - 1) ∧ IsSophieGermain (6 * z - 1) ∧ IsSophieGermain (6 * x * y - 1) ∧ IsSophieGermain (6 * x * z - 1) :=
  ⟨1, 4, 747, by norm_num, by norm_num, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩⟩
private theorem exists_753 : ∃ x y z : ℕ, x + y + z = 753 ∧ y ≤ z ∧ IsSophieGermain (6 * x - 1) ∧ IsSophieGermain (6 * y - 1) ∧ IsSophieGermain (6 * z - 1) ∧ IsSophieGermain (6 * x * y - 1) ∧ IsSophieGermain (6 * x * z - 1) :=
  ⟨1, 5, 747, by norm_num, by norm_num, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩⟩
private theorem exists_754 : ∃ x y z : ℕ, x + y + z = 754 ∧ y ≤ z ∧ IsSophieGermain (6 * x - 1) ∧ IsSophieGermain (6 * y - 1) ∧ IsSophieGermain (6 * z - 1) ∧ IsSophieGermain (6 * x * y - 1) ∧ IsSophieGermain (6 * x * z - 1) :=
  ⟨1, 74, 679, by norm_num, by norm_num, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩⟩
private theorem exists_755 : ∃ x y z : ℕ, x + y + z = 755 ∧ y ≤ z ∧ IsSophieGermain (6 * x - 1) ∧ IsSophieGermain (6 * y - 1) ∧ IsSophieGermain (6 * z - 1) ∧ IsSophieGermain (6 * x * y - 1) ∧ IsSophieGermain (6 * x * z - 1) :=
  ⟨1, 7, 747, by norm_num, by norm_num, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩⟩
private theorem exists_756 : ∃ x y z : ℕ, x + y + z = 756 ∧ y ≤ z ∧ IsSophieGermain (6 * x - 1) ∧ IsSophieGermain (6 * y - 1) ∧ IsSophieGermain (6 * z - 1) ∧ IsSophieGermain (6 * x * y - 1) ∧ IsSophieGermain (6 * x * z - 1) :=
  ⟨1, 30, 725, by norm_num, by norm_num, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩⟩
private theorem exists_757 : ∃ x y z : ℕ, x + y + z = 757 ∧ y ≤ z ∧ IsSophieGermain (6 * x - 1) ∧ IsSophieGermain (6 * y - 1) ∧ IsSophieGermain (6 * z - 1) ∧ IsSophieGermain (6 * x * y - 1) ∧ IsSophieGermain (6 * x * z - 1) :=
  ⟨1, 9, 747, by norm_num, by norm_num, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩⟩
private theorem exists_758 : ∃ x y z : ℕ, x + y + z = 758 ∧ y ≤ z ∧ IsSophieGermain (6 * x - 1) ∧ IsSophieGermain (6 * y - 1) ∧ IsSophieGermain (6 * z - 1) ∧ IsSophieGermain (6 * x * y - 1) ∧ IsSophieGermain (6 * x * z - 1) :=
  ⟨1, 22, 735, by norm_num, by norm_num, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩⟩
private theorem exists_759 : ∃ x y z : ℕ, x + y + z = 759 ∧ y ≤ z ∧ IsSophieGermain (6 * x - 1) ∧ IsSophieGermain (6 * y - 1) ∧ IsSophieGermain (6 * z - 1) ∧ IsSophieGermain (6 * x * y - 1) ∧ IsSophieGermain (6 * x * z - 1) :=
  ⟨1, 29, 729, by norm_num, by norm_num, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩⟩
private theorem exists_760 : ∃ x y z : ℕ, x + y + z = 760 ∧ y ≤ z ∧ IsSophieGermain (6 * x - 1) ∧ IsSophieGermain (6 * y - 1) ∧ IsSophieGermain (6 * z - 1) ∧ IsSophieGermain (6 * x * y - 1) ∧ IsSophieGermain (6 * x * z - 1) :=
  ⟨1, 30, 729, by norm_num, by norm_num, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩⟩
private theorem exists_761 : ∃ x y z : ℕ, x + y + z = 761 ∧ y ≤ z ∧ IsSophieGermain (6 * x - 1) ∧ IsSophieGermain (6 * y - 1) ∧ IsSophieGermain (6 * z - 1) ∧ IsSophieGermain (6 * x * y - 1) ∧ IsSophieGermain (6 * x * z - 1) :=
  ⟨1, 170, 590, by norm_num, by norm_num, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩⟩
private theorem exists_762 : ∃ x y z : ℕ, x + y + z = 762 ∧ y ≤ z ∧ IsSophieGermain (6 * x - 1) ∧ IsSophieGermain (6 * y - 1) ∧ IsSophieGermain (6 * z - 1) ∧ IsSophieGermain (6 * x * y - 1) ∧ IsSophieGermain (6 * x * z - 1) :=
  ⟨1, 14, 747, by norm_num, by norm_num, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩⟩
private theorem exists_763 : ∃ x y z : ℕ, x + y + z = 763 ∧ y ≤ z ∧ IsSophieGermain (6 * x - 1) ∧ IsSophieGermain (6 * y - 1) ∧ IsSophieGermain (6 * z - 1) ∧ IsSophieGermain (6 * x * y - 1) ∧ IsSophieGermain (6 * x * z - 1) :=
  ⟨1, 15, 747, by norm_num, by norm_num, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩⟩
private theorem exists_764 : ∃ x y z : ℕ, x + y + z = 764 ∧ y ≤ z ∧ IsSophieGermain (6 * x - 1) ∧ IsSophieGermain (6 * y - 1) ∧ IsSophieGermain (6 * z - 1) ∧ IsSophieGermain (6 * x * y - 1) ∧ IsSophieGermain (6 * x * z - 1) :=
  ⟨1, 159, 604, by norm_num, by norm_num, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩⟩
private theorem exists_765 : ∃ x y z : ℕ, x + y + z = 765 ∧ y ≤ z ∧ IsSophieGermain (6 * x - 1) ∧ IsSophieGermain (6 * y - 1) ∧ IsSophieGermain (6 * z - 1) ∧ IsSophieGermain (6 * x * y - 1) ∧ IsSophieGermain (6 * x * z - 1) :=
  ⟨1, 29, 735, by norm_num, by norm_num, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩⟩
private theorem exists_766 : ∃ x y z : ℕ, x + y + z = 766 ∧ y ≤ z ∧ IsSophieGermain (6 * x - 1) ∧ IsSophieGermain (6 * y - 1) ∧ IsSophieGermain (6 * z - 1) ∧ IsSophieGermain (6 * x * y - 1) ∧ IsSophieGermain (6 * x * z - 1) :=
  ⟨1, 30, 735, by norm_num, by norm_num, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩⟩
private theorem exists_767 : ∃ x y z : ℕ, x + y + z = 767 ∧ y ≤ z ∧ IsSophieGermain (6 * x - 1) ∧ IsSophieGermain (6 * y - 1) ∧ IsSophieGermain (6 * z - 1) ∧ IsSophieGermain (6 * x * y - 1) ∧ IsSophieGermain (6 * x * z - 1) :=
  ⟨1, 19, 747, by norm_num, by norm_num, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩⟩
private theorem exists_768 : ∃ x y z : ℕ, x + y + z = 768 ∧ y ≤ z ∧ IsSophieGermain (6 * x - 1) ∧ IsSophieGermain (6 * y - 1) ∧ IsSophieGermain (6 * z - 1) ∧ IsSophieGermain (6 * x * y - 1) ∧ IsSophieGermain (6 * x * z - 1) :=
  ⟨1, 32, 735, by norm_num, by norm_num, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩⟩
private theorem exists_769 : ∃ x y z : ℕ, x + y + z = 769 ∧ y ≤ z ∧ IsSophieGermain (6 * x - 1) ∧ IsSophieGermain (6 * y - 1) ∧ IsSophieGermain (6 * z - 1) ∧ IsSophieGermain (6 * x * y - 1) ∧ IsSophieGermain (6 * x * z - 1) :=
  ⟨1, 39, 729, by norm_num, by norm_num, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩⟩
private theorem exists_770 : ∃ x y z : ℕ, x + y + z = 770 ∧ y ≤ z ∧ IsSophieGermain (6 * x - 1) ∧ IsSophieGermain (6 * y - 1) ∧ IsSophieGermain (6 * z - 1) ∧ IsSophieGermain (6 * x * y - 1) ∧ IsSophieGermain (6 * x * z - 1) :=
  ⟨1, 22, 747, by norm_num, by norm_num, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩⟩
private theorem exists_771 : ∃ x y z : ℕ, x + y + z = 771 ∧ y ≤ z ∧ IsSophieGermain (6 * x - 1) ∧ IsSophieGermain (6 * y - 1) ∧ IsSophieGermain (6 * z - 1) ∧ IsSophieGermain (6 * x * y - 1) ∧ IsSophieGermain (6 * x * z - 1) :=
  ⟨1, 205, 565, by norm_num, by norm_num, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩⟩
private theorem exists_772 : ∃ x y z : ℕ, x + y + z = 772 ∧ y ≤ z ∧ IsSophieGermain (6 * x - 1) ∧ IsSophieGermain (6 * y - 1) ∧ IsSophieGermain (6 * z - 1) ∧ IsSophieGermain (6 * x * y - 1) ∧ IsSophieGermain (6 * x * z - 1) :=
  ⟨1, 39, 732, by norm_num, by norm_num, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩⟩
private theorem exists_773 : ∃ x y z : ℕ, x + y + z = 773 ∧ y ≤ z ∧ IsSophieGermain (6 * x - 1) ∧ IsSophieGermain (6 * y - 1) ∧ IsSophieGermain (6 * z - 1) ∧ IsSophieGermain (6 * x * y - 1) ∧ IsSophieGermain (6 * x * z - 1) :=
  ⟨1, 40, 732, by norm_num, by norm_num, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩⟩
private theorem exists_774 : ∃ x y z : ℕ, x + y + z = 774 ∧ y ≤ z ∧ IsSophieGermain (6 * x - 1) ∧ IsSophieGermain (6 * y - 1) ∧ IsSophieGermain (6 * z - 1) ∧ IsSophieGermain (6 * x * y - 1) ∧ IsSophieGermain (6 * x * z - 1) :=
  ⟨1, 169, 604, by norm_num, by norm_num, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩⟩
private theorem exists_775 : ∃ x y z : ℕ, x + y + z = 775 ∧ y ≤ z ∧ IsSophieGermain (6 * x - 1) ∧ IsSophieGermain (6 * y - 1) ∧ IsSophieGermain (6 * z - 1) ∧ IsSophieGermain (6 * x * y - 1) ∧ IsSophieGermain (6 * x * z - 1) :=
  ⟨1, 39, 735, by norm_num, by norm_num, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩⟩
private theorem exists_776 : ∃ x y z : ℕ, x + y + z = 776 ∧ y ≤ z ∧ IsSophieGermain (6 * x - 1) ∧ IsSophieGermain (6 * y - 1) ∧ IsSophieGermain (6 * z - 1) ∧ IsSophieGermain (6 * x * y - 1) ∧ IsSophieGermain (6 * x * z - 1) :=
  ⟨1, 40, 735, by norm_num, by norm_num, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩⟩
private theorem exists_777 : ∃ x y z : ℕ, x + y + z = 777 ∧ y ≤ z ∧ IsSophieGermain (6 * x - 1) ∧ IsSophieGermain (6 * y - 1) ∧ IsSophieGermain (6 * z - 1) ∧ IsSophieGermain (6 * x * y - 1) ∧ IsSophieGermain (6 * x * z - 1) :=
  ⟨1, 29, 747, by norm_num, by norm_num, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩⟩
private theorem exists_778 : ∃ x y z : ℕ, x + y + z = 778 ∧ y ≤ z ∧ IsSophieGermain (6 * x - 1) ∧ IsSophieGermain (6 * y - 1) ∧ IsSophieGermain (6 * z - 1) ∧ IsSophieGermain (6 * x * y - 1) ∧ IsSophieGermain (6 * x * z - 1) :=
  ⟨1, 30, 747, by norm_num, by norm_num, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩⟩
private theorem exists_779 : ∃ x y z : ℕ, x + y + z = 779 ∧ y ≤ z ∧ IsSophieGermain (6 * x - 1) ∧ IsSophieGermain (6 * y - 1) ∧ IsSophieGermain (6 * z - 1) ∧ IsSophieGermain (6 * x * y - 1) ∧ IsSophieGermain (6 * x * z - 1) :=
  ⟨1, 49, 729, by norm_num, by norm_num, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩⟩
private theorem exists_780 : ∃ x y z : ℕ, x + y + z = 780 ∧ y ≤ z ∧ IsSophieGermain (6 * x - 1) ∧ IsSophieGermain (6 * y - 1) ∧ IsSophieGermain (6 * z - 1) ∧ IsSophieGermain (6 * x * y - 1) ∧ IsSophieGermain (6 * x * z - 1) :=
  ⟨1, 32, 747, by norm_num, by norm_num, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩⟩
private theorem exists_781 : ∃ x y z : ℕ, x + y + z = 781 ∧ y ≤ z ∧ IsSophieGermain (6 * x - 1) ∧ IsSophieGermain (6 * y - 1) ∧ IsSophieGermain (6 * z - 1) ∧ IsSophieGermain (6 * x * y - 1) ∧ IsSophieGermain (6 * x * z - 1) :=
  ⟨1, 110, 670, by norm_num, by norm_num, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩⟩
private theorem exists_782 : ∃ x y z : ℕ, x + y + z = 782 ∧ y ≤ z ∧ IsSophieGermain (6 * x - 1) ∧ IsSophieGermain (6 * y - 1) ∧ IsSophieGermain (6 * z - 1) ∧ IsSophieGermain (6 * x * y - 1) ∧ IsSophieGermain (6 * x * z - 1) :=
  ⟨1, 49, 732, by norm_num, by norm_num, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩⟩
private theorem exists_783 : ∃ x y z : ℕ, x + y + z = 783 ∧ y ≤ z ∧ IsSophieGermain (6 * x - 1) ∧ IsSophieGermain (6 * y - 1) ∧ IsSophieGermain (6 * z - 1) ∧ IsSophieGermain (6 * x * y - 1) ∧ IsSophieGermain (6 * x * z - 1) :=
  ⟨1, 47, 735, by norm_num, by norm_num, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩⟩
private theorem exists_784 : ∃ x y z : ℕ, x + y + z = 784 ∧ y ≤ z ∧ IsSophieGermain (6 * x - 1) ∧ IsSophieGermain (6 * y - 1) ∧ IsSophieGermain (6 * z - 1) ∧ IsSophieGermain (6 * x * y - 1) ∧ IsSophieGermain (6 * x * z - 1) :=
  ⟨1, 184, 599, by norm_num, by norm_num, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩⟩
private theorem exists_785 : ∃ x y z : ℕ, x + y + z = 785 ∧ y ≤ z ∧ IsSophieGermain (6 * x - 1) ∧ IsSophieGermain (6 * y - 1) ∧ IsSophieGermain (6 * z - 1) ∧ IsSophieGermain (6 * x * y - 1) ∧ IsSophieGermain (6 * x * z - 1) :=
  ⟨1, 49, 735, by norm_num, by norm_num, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩⟩
private theorem exists_786 : ∃ x y z : ℕ, x + y + z = 786 ∧ y ≤ z ∧ IsSophieGermain (6 * x - 1) ∧ IsSophieGermain (6 * y - 1) ∧ IsSophieGermain (6 * z - 1) ∧ IsSophieGermain (6 * x * y - 1) ∧ IsSophieGermain (6 * x * z - 1) :=
  ⟨1, 60, 725, by norm_num, by norm_num, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩⟩
private theorem exists_787 : ∃ x y z : ℕ, x + y + z = 787 ∧ y ≤ z ∧ IsSophieGermain (6 * x - 1) ∧ IsSophieGermain (6 * y - 1) ∧ IsSophieGermain (6 * z - 1) ∧ IsSophieGermain (6 * x * y - 1) ∧ IsSophieGermain (6 * x * z - 1) :=
  ⟨1, 39, 747, by norm_num, by norm_num, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩⟩
private theorem exists_788 : ∃ x y z : ℕ, x + y + z = 788 ∧ y ≤ z ∧ IsSophieGermain (6 * x - 1) ∧ IsSophieGermain (6 * y - 1) ∧ IsSophieGermain (6 * z - 1) ∧ IsSophieGermain (6 * x * y - 1) ∧ IsSophieGermain (6 * x * z - 1) :=
  ⟨1, 40, 747, by norm_num, by norm_num, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩⟩
private theorem exists_789 : ∃ x y z : ℕ, x + y + z = 789 ∧ y ≤ z ∧ IsSophieGermain (6 * x - 1) ∧ IsSophieGermain (6 * y - 1) ∧ IsSophieGermain (6 * z - 1) ∧ IsSophieGermain (6 * x * y - 1) ∧ IsSophieGermain (6 * x * z - 1) :=
  ⟨1, 109, 679, by norm_num, by norm_num, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩⟩
private theorem exists_790 : ∃ x y z : ℕ, x + y + z = 790 ∧ y ≤ z ∧ IsSophieGermain (6 * x - 1) ∧ IsSophieGermain (6 * y - 1) ∧ IsSophieGermain (6 * z - 1) ∧ IsSophieGermain (6 * x * y - 1) ∧ IsSophieGermain (6 * x * z - 1) :=
  ⟨1, 42, 747, by norm_num, by norm_num, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩⟩
private theorem exists_791 : ∃ x y z : ℕ, x + y + z = 791 ∧ y ≤ z ∧ IsSophieGermain (6 * x - 1) ∧ IsSophieGermain (6 * y - 1) ∧ IsSophieGermain (6 * z - 1) ∧ IsSophieGermain (6 * x * y - 1) ∧ IsSophieGermain (6 * x * z - 1) :=
  ⟨1, 1, 789, by norm_num, by norm_num, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩⟩
private theorem exists_792 : ∃ x y z : ℕ, x + y + z = 792 ∧ y ≤ z ∧ IsSophieGermain (6 * x - 1) ∧ IsSophieGermain (6 * y - 1) ∧ IsSophieGermain (6 * z - 1) ∧ IsSophieGermain (6 * x * y - 1) ∧ IsSophieGermain (6 * x * z - 1) :=
  ⟨1, 2, 789, by norm_num, by norm_num, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩⟩
private theorem exists_793 : ∃ x y z : ℕ, x + y + z = 793 ∧ y ≤ z ∧ IsSophieGermain (6 * x - 1) ∧ IsSophieGermain (6 * y - 1) ∧ IsSophieGermain (6 * z - 1) ∧ IsSophieGermain (6 * x * y - 1) ∧ IsSophieGermain (6 * x * z - 1) :=
  ⟨1, 60, 732, by norm_num, by norm_num, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩⟩
private theorem exists_794 : ∃ x y z : ℕ, x + y + z = 794 ∧ y ≤ z ∧ IsSophieGermain (6 * x - 1) ∧ IsSophieGermain (6 * y - 1) ∧ IsSophieGermain (6 * z - 1) ∧ IsSophieGermain (6 * x * y - 1) ∧ IsSophieGermain (6 * x * z - 1) :=
  ⟨1, 4, 789, by norm_num, by norm_num, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩⟩
private theorem exists_795 : ∃ x y z : ℕ, x + y + z = 795 ∧ y ≤ z ∧ IsSophieGermain (6 * x - 1) ∧ IsSophieGermain (6 * y - 1) ∧ IsSophieGermain (6 * z - 1) ∧ IsSophieGermain (6 * x * y - 1) ∧ IsSophieGermain (6 * x * z - 1) :=
  ⟨1, 5, 789, by norm_num, by norm_num, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩⟩
private theorem exists_796 : ∃ x y z : ℕ, x + y + z = 796 ∧ y ≤ z ∧ IsSophieGermain (6 * x - 1) ∧ IsSophieGermain (6 * y - 1) ∧ IsSophieGermain (6 * z - 1) ∧ IsSophieGermain (6 * x * y - 1) ∧ IsSophieGermain (6 * x * z - 1) :=
  ⟨1, 60, 735, by norm_num, by norm_num, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩⟩
private theorem exists_797 : ∃ x y z : ℕ, x + y + z = 797 ∧ y ≤ z ∧ IsSophieGermain (6 * x - 1) ∧ IsSophieGermain (6 * y - 1) ∧ IsSophieGermain (6 * z - 1) ∧ IsSophieGermain (6 * x * y - 1) ∧ IsSophieGermain (6 * x * z - 1) :=
  ⟨1, 7, 789, by norm_num, by norm_num, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩⟩
private theorem exists_798 : ∃ x y z : ℕ, x + y + z = 798 ∧ y ≤ z ∧ IsSophieGermain (6 * x - 1) ∧ IsSophieGermain (6 * y - 1) ∧ IsSophieGermain (6 * z - 1) ∧ IsSophieGermain (6 * x * y - 1) ∧ IsSophieGermain (6 * x * z - 1) :=
  ⟨1, 72, 725, by norm_num, by norm_num, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩⟩
private theorem exists_799 : ∃ x y z : ℕ, x + y + z = 799 ∧ y ≤ z ∧ IsSophieGermain (6 * x - 1) ∧ IsSophieGermain (6 * y - 1) ∧ IsSophieGermain (6 * z - 1) ∧ IsSophieGermain (6 * x * y - 1) ∧ IsSophieGermain (6 * x * z - 1) :=
  ⟨1, 9, 789, by norm_num, by norm_num, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩⟩
private theorem exists_800 : ∃ x y z : ℕ, x + y + z = 800 ∧ y ≤ z ∧ IsSophieGermain (6 * x - 1) ∧ IsSophieGermain (6 * y - 1) ∧ IsSophieGermain (6 * z - 1) ∧ IsSophieGermain (6 * x * y - 1) ∧ IsSophieGermain (6 * x * z - 1) :=
  ⟨1, 70, 729, by norm_num, by norm_num, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩⟩
private theorem exists_801 : ∃ x y z : ℕ, x + y + z = 801 ∧ y ≤ z ∧ IsSophieGermain (6 * x - 1) ∧ IsSophieGermain (6 * y - 1) ∧ IsSophieGermain (6 * z - 1) ∧ IsSophieGermain (6 * x * y - 1) ∧ IsSophieGermain (6 * x * z - 1) :=
  ⟨1, 1, 799, by norm_num, by norm_num, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩⟩
private theorem exists_802 : ∃ x y z : ℕ, x + y + z = 802 ∧ y ≤ z ∧ IsSophieGermain (6 * x - 1) ∧ IsSophieGermain (6 * y - 1) ∧ IsSophieGermain (6 * z - 1) ∧ IsSophieGermain (6 * x * y - 1) ∧ IsSophieGermain (6 * x * z - 1) :=
  ⟨1, 2, 799, by norm_num, by norm_num, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩⟩
private theorem exists_803 : ∃ x y z : ℕ, x + y + z = 803 ∧ y ≤ z ∧ IsSophieGermain (6 * x - 1) ∧ IsSophieGermain (6 * y - 1) ∧ IsSophieGermain (6 * z - 1) ∧ IsSophieGermain (6 * x * y - 1) ∧ IsSophieGermain (6 * x * z - 1) :=
  ⟨1, 70, 732, by norm_num, by norm_num, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩⟩
private theorem exists_804 : ∃ x y z : ℕ, x + y + z = 804 ∧ y ≤ z ∧ IsSophieGermain (6 * x - 1) ∧ IsSophieGermain (6 * y - 1) ∧ IsSophieGermain (6 * z - 1) ∧ IsSophieGermain (6 * x * y - 1) ∧ IsSophieGermain (6 * x * z - 1) :=
  ⟨1, 4, 799, by norm_num, by norm_num, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩⟩
private theorem exists_805 : ∃ x y z : ℕ, x + y + z = 805 ∧ y ≤ z ∧ IsSophieGermain (6 * x - 1) ∧ IsSophieGermain (6 * y - 1) ∧ IsSophieGermain (6 * z - 1) ∧ IsSophieGermain (6 * x * y - 1) ∧ IsSophieGermain (6 * x * z - 1) :=
  ⟨1, 5, 799, by norm_num, by norm_num, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩⟩
private theorem exists_806 : ∃ x y z : ℕ, x + y + z = 806 ∧ y ≤ z ∧ IsSophieGermain (6 * x - 1) ∧ IsSophieGermain (6 * y - 1) ∧ IsSophieGermain (6 * z - 1) ∧ IsSophieGermain (6 * x * y - 1) ∧ IsSophieGermain (6 * x * z - 1) :=
  ⟨1, 70, 735, by norm_num, by norm_num, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩⟩
private theorem exists_807 : ∃ x y z : ℕ, x + y + z = 807 ∧ y ≤ z ∧ IsSophieGermain (6 * x - 1) ∧ IsSophieGermain (6 * y - 1) ∧ IsSophieGermain (6 * z - 1) ∧ IsSophieGermain (6 * x * y - 1) ∧ IsSophieGermain (6 * x * z - 1) :=
  ⟨1, 7, 799, by norm_num, by norm_num, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩⟩
private theorem exists_808 : ∃ x y z : ℕ, x + y + z = 808 ∧ y ≤ z ∧ IsSophieGermain (6 * x - 1) ∧ IsSophieGermain (6 * y - 1) ∧ IsSophieGermain (6 * z - 1) ∧ IsSophieGermain (6 * x * y - 1) ∧ IsSophieGermain (6 * x * z - 1) :=
  ⟨1, 60, 747, by norm_num, by norm_num, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩⟩
private theorem exists_809 : ∃ x y z : ℕ, x + y + z = 809 ∧ y ≤ z ∧ IsSophieGermain (6 * x - 1) ∧ IsSophieGermain (6 * y - 1) ∧ IsSophieGermain (6 * z - 1) ∧ IsSophieGermain (6 * x * y - 1) ∧ IsSophieGermain (6 * x * z - 1) :=
  ⟨1, 9, 799, by norm_num, by norm_num, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩⟩
private theorem exists_810 : ∃ x y z : ℕ, x + y + z = 810 ∧ y ≤ z ∧ IsSophieGermain (6 * x - 1) ∧ IsSophieGermain (6 * y - 1) ∧ IsSophieGermain (6 * z - 1) ∧ IsSophieGermain (6 * x * y - 1) ∧ IsSophieGermain (6 * x * z - 1) :=
  ⟨1, 74, 735, by norm_num, by norm_num, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩⟩
private theorem exists_811 : ∃ x y z : ℕ, x + y + z = 811 ∧ y ≤ z ∧ IsSophieGermain (6 * x - 1) ∧ IsSophieGermain (6 * y - 1) ∧ IsSophieGermain (6 * z - 1) ∧ IsSophieGermain (6 * x * y - 1) ∧ IsSophieGermain (6 * x * z - 1) :=
  ⟨1, 85, 725, by norm_num, by norm_num, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩⟩
private theorem exists_812 : ∃ x y z : ℕ, x + y + z = 812 ∧ y ≤ z ∧ IsSophieGermain (6 * x - 1) ∧ IsSophieGermain (6 * y - 1) ∧ IsSophieGermain (6 * z - 1) ∧ IsSophieGermain (6 * x * y - 1) ∧ IsSophieGermain (6 * x * z - 1) :=
  ⟨1, 22, 789, by norm_num, by norm_num, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩⟩
private theorem exists_813 : ∃ x y z : ℕ, x + y + z = 813 ∧ y ≤ z ∧ IsSophieGermain (6 * x - 1) ∧ IsSophieGermain (6 * y - 1) ∧ IsSophieGermain (6 * z - 1) ∧ IsSophieGermain (6 * x * y - 1) ∧ IsSophieGermain (6 * x * z - 1) :=
  ⟨1, 110, 702, by norm_num, by norm_num, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩⟩
private theorem exists_814 : ∃ x y z : ℕ, x + y + z = 814 ∧ y ≤ z ∧ IsSophieGermain (6 * x - 1) ∧ IsSophieGermain (6 * y - 1) ∧ IsSophieGermain (6 * z - 1) ∧ IsSophieGermain (6 * x * y - 1) ∧ IsSophieGermain (6 * x * z - 1) :=
  ⟨1, 1, 812, by norm_num, by norm_num, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩⟩
private theorem exists_815 : ∃ x y z : ℕ, x + y + z = 815 ∧ y ≤ z ∧ IsSophieGermain (6 * x - 1) ∧ IsSophieGermain (6 * y - 1) ∧ IsSophieGermain (6 * z - 1) ∧ IsSophieGermain (6 * x * y - 1) ∧ IsSophieGermain (6 * x * z - 1) :=
  ⟨1, 2, 812, by norm_num, by norm_num, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩⟩
private theorem exists_816 : ∃ x y z : ℕ, x + y + z = 816 ∧ y ≤ z ∧ IsSophieGermain (6 * x - 1) ∧ IsSophieGermain (6 * y - 1) ∧ IsSophieGermain (6 * z - 1) ∧ IsSophieGermain (6 * x * y - 1) ∧ IsSophieGermain (6 * x * z - 1) :=
  ⟨1, 240, 575, by norm_num, by norm_num, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩⟩
private theorem exists_817 : ∃ x y z : ℕ, x + y + z = 817 ∧ y ≤ z ∧ IsSophieGermain (6 * x - 1) ∧ IsSophieGermain (6 * y - 1) ∧ IsSophieGermain (6 * z - 1) ∧ IsSophieGermain (6 * x * y - 1) ∧ IsSophieGermain (6 * x * z - 1) :=
  ⟨1, 4, 812, by norm_num, by norm_num, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩⟩
private theorem exists_818 : ∃ x y z : ℕ, x + y + z = 818 ∧ y ≤ z ∧ IsSophieGermain (6 * x - 1) ∧ IsSophieGermain (6 * y - 1) ∧ IsSophieGermain (6 * z - 1) ∧ IsSophieGermain (6 * x * y - 1) ∧ IsSophieGermain (6 * x * z - 1) :=
  ⟨1, 5, 812, by norm_num, by norm_num, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩⟩
private theorem exists_819 : ∃ x y z : ℕ, x + y + z = 819 ∧ y ≤ z ∧ IsSophieGermain (6 * x - 1) ∧ IsSophieGermain (6 * y - 1) ∧ IsSophieGermain (6 * z - 1) ∧ IsSophieGermain (6 * x * y - 1) ∧ IsSophieGermain (6 * x * z - 1) :=
  ⟨1, 19, 799, by norm_num, by norm_num, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩⟩
private theorem exists_820 : ∃ x y z : ℕ, x + y + z = 820 ∧ y ≤ z ∧ IsSophieGermain (6 * x - 1) ∧ IsSophieGermain (6 * y - 1) ∧ IsSophieGermain (6 * z - 1) ∧ IsSophieGermain (6 * x * y - 1) ∧ IsSophieGermain (6 * x * z - 1) :=
  ⟨1, 7, 812, by norm_num, by norm_num, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩⟩
private theorem exists_821 : ∃ x y z : ℕ, x + y + z = 821 ∧ y ≤ z ∧ IsSophieGermain (6 * x - 1) ∧ IsSophieGermain (6 * y - 1) ∧ IsSophieGermain (6 * z - 1) ∧ IsSophieGermain (6 * x * y - 1) ∧ IsSophieGermain (6 * x * z - 1) :=
  ⟨1, 85, 735, by norm_num, by norm_num, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩⟩
private theorem exists_822 : ∃ x y z : ℕ, x + y + z = 822 ∧ y ≤ z ∧ IsSophieGermain (6 * x - 1) ∧ IsSophieGermain (6 * y - 1) ∧ IsSophieGermain (6 * z - 1) ∧ IsSophieGermain (6 * x * y - 1) ∧ IsSophieGermain (6 * x * z - 1) :=
  ⟨1, 1, 820, by norm_num, by norm_num, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩⟩
private theorem exists_823 : ∃ x y z : ℕ, x + y + z = 823 ∧ y ≤ z ∧ IsSophieGermain (6 * x - 1) ∧ IsSophieGermain (6 * y - 1) ∧ IsSophieGermain (6 * z - 1) ∧ IsSophieGermain (6 * x * y - 1) ∧ IsSophieGermain (6 * x * z - 1) :=
  ⟨1, 2, 820, by norm_num, by norm_num, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩⟩
private theorem exists_824 : ∃ x y z : ℕ, x + y + z = 824 ∧ y ≤ z ∧ IsSophieGermain (6 * x - 1) ∧ IsSophieGermain (6 * y - 1) ∧ IsSophieGermain (6 * z - 1) ∧ IsSophieGermain (6 * x * y - 1) ∧ IsSophieGermain (6 * x * z - 1) :=
  ⟨1, 329, 494, by norm_num, by norm_num, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩⟩
private theorem exists_825 : ∃ x y z : ℕ, x + y + z = 825 ∧ y ≤ z ∧ IsSophieGermain (6 * x - 1) ∧ IsSophieGermain (6 * y - 1) ∧ IsSophieGermain (6 * z - 1) ∧ IsSophieGermain (6 * x * y - 1) ∧ IsSophieGermain (6 * x * z - 1) :=
  ⟨1, 4, 820, by norm_num, by norm_num, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩⟩
private theorem exists_826 : ∃ x y z : ℕ, x + y + z = 826 ∧ y ≤ z ∧ IsSophieGermain (6 * x - 1) ∧ IsSophieGermain (6 * y - 1) ∧ IsSophieGermain (6 * z - 1) ∧ IsSophieGermain (6 * x * y - 1) ∧ IsSophieGermain (6 * x * z - 1) :=
  ⟨1, 1, 824, by norm_num, by norm_num, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩⟩
private theorem exists_827 : ∃ x y z : ℕ, x + y + z = 827 ∧ y ≤ z ∧ IsSophieGermain (6 * x - 1) ∧ IsSophieGermain (6 * y - 1) ∧ IsSophieGermain (6 * z - 1) ∧ IsSophieGermain (6 * x * y - 1) ∧ IsSophieGermain (6 * x * z - 1) :=
  ⟨1, 2, 824, by norm_num, by norm_num, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩⟩
private theorem exists_828 : ∃ x y z : ℕ, x + y + z = 828 ∧ y ≤ z ∧ IsSophieGermain (6 * x - 1) ∧ IsSophieGermain (6 * y - 1) ∧ IsSophieGermain (6 * z - 1) ∧ IsSophieGermain (6 * x * y - 1) ∧ IsSophieGermain (6 * x * z - 1) :=
  ⟨1, 7, 820, by norm_num, by norm_num, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩⟩
private theorem exists_829 : ∃ x y z : ℕ, x + y + z = 829 ∧ y ≤ z ∧ IsSophieGermain (6 * x - 1) ∧ IsSophieGermain (6 * y - 1) ∧ IsSophieGermain (6 * z - 1) ∧ IsSophieGermain (6 * x * y - 1) ∧ IsSophieGermain (6 * x * z - 1) :=
  ⟨1, 4, 824, by norm_num, by norm_num, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩⟩
private theorem exists_830 : ∃ x y z : ℕ, x + y + z = 830 ∧ y ≤ z ∧ IsSophieGermain (6 * x - 1) ∧ IsSophieGermain (6 * y - 1) ∧ IsSophieGermain (6 * z - 1) ∧ IsSophieGermain (6 * x * y - 1) ∧ IsSophieGermain (6 * x * z - 1) :=
  ⟨1, 5, 824, by norm_num, by norm_num, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩⟩
private theorem exists_831 : ∃ x y z : ℕ, x + y + z = 831 ∧ y ≤ z ∧ IsSophieGermain (6 * x - 1) ∧ IsSophieGermain (6 * y - 1) ∧ IsSophieGermain (6 * z - 1) ∧ IsSophieGermain (6 * x * y - 1) ∧ IsSophieGermain (6 * x * z - 1) :=
  ⟨1, 240, 590, by norm_num, by norm_num, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩⟩
private theorem exists_832 : ∃ x y z : ℕ, x + y + z = 832 ∧ y ≤ z ∧ IsSophieGermain (6 * x - 1) ∧ IsSophieGermain (6 * y - 1) ∧ IsSophieGermain (6 * z - 1) ∧ IsSophieGermain (6 * x * y - 1) ∧ IsSophieGermain (6 * x * z - 1) :=
  ⟨1, 7, 824, by norm_num, by norm_num, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩⟩
private theorem exists_833 : ∃ x y z : ℕ, x + y + z = 833 ∧ y ≤ z ∧ IsSophieGermain (6 * x - 1) ∧ IsSophieGermain (6 * y - 1) ∧ IsSophieGermain (6 * z - 1) ∧ IsSophieGermain (6 * x * y - 1) ∧ IsSophieGermain (6 * x * z - 1) :=
  ⟨1, 85, 747, by norm_num, by norm_num, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩⟩
private theorem exists_834 : ∃ x y z : ℕ, x + y + z = 834 ∧ y ≤ z ∧ IsSophieGermain (6 * x - 1) ∧ IsSophieGermain (6 * y - 1) ∧ IsSophieGermain (6 * z - 1) ∧ IsSophieGermain (6 * x * y - 1) ∧ IsSophieGermain (6 * x * z - 1) :=
  ⟨1, 9, 824, by norm_num, by norm_num, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩⟩
private theorem exists_835 : ∃ x y z : ℕ, x + y + z = 835 ∧ y ≤ z ∧ IsSophieGermain (6 * x - 1) ∧ IsSophieGermain (6 * y - 1) ∧ IsSophieGermain (6 * z - 1) ∧ IsSophieGermain (6 * x * y - 1) ∧ IsSophieGermain (6 * x * z - 1) :=
  ⟨1, 14, 820, by norm_num, by norm_num, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩⟩
private theorem exists_836 : ∃ x y z : ℕ, x + y + z = 836 ∧ y ≤ z ∧ IsSophieGermain (6 * x - 1) ∧ IsSophieGermain (6 * y - 1) ∧ IsSophieGermain (6 * z - 1) ∧ IsSophieGermain (6 * x * y - 1) ∧ IsSophieGermain (6 * x * z - 1) :=
  ⟨1, 1, 834, by norm_num, by norm_num, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩⟩
private theorem exists_837 : ∃ x y z : ℕ, x + y + z = 837 ∧ y ≤ z ∧ IsSophieGermain (6 * x - 1) ∧ IsSophieGermain (6 * y - 1) ∧ IsSophieGermain (6 * z - 1) ∧ IsSophieGermain (6 * x * y - 1) ∧ IsSophieGermain (6 * x * z - 1) :=
  ⟨1, 2, 834, by norm_num, by norm_num, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩⟩
private theorem exists_838 : ∃ x y z : ℕ, x + y + z = 838 ∧ y ≤ z ∧ IsSophieGermain (6 * x - 1) ∧ IsSophieGermain (6 * y - 1) ∧ IsSophieGermain (6 * z - 1) ∧ IsSophieGermain (6 * x * y - 1) ∧ IsSophieGermain (6 * x * z - 1) :=
  ⟨1, 135, 702, by norm_num, by norm_num, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩⟩
private theorem exists_839 : ∃ x y z : ℕ, x + y + z = 839 ∧ y ≤ z ∧ IsSophieGermain (6 * x - 1) ∧ IsSophieGermain (6 * y - 1) ∧ IsSophieGermain (6 * z - 1) ∧ IsSophieGermain (6 * x * y - 1) ∧ IsSophieGermain (6 * x * z - 1) :=
  ⟨1, 4, 834, by norm_num, by norm_num, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩⟩
private theorem exists_840 : ∃ x y z : ℕ, x + y + z = 840 ∧ y ≤ z ∧ IsSophieGermain (6 * x - 1) ∧ IsSophieGermain (6 * y - 1) ∧ IsSophieGermain (6 * z - 1) ∧ IsSophieGermain (6 * x * y - 1) ∧ IsSophieGermain (6 * x * z - 1) :=
  ⟨1, 5, 834, by norm_num, by norm_num, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩⟩
private theorem exists_841 : ∃ x y z : ℕ, x + y + z = 841 ∧ y ≤ z ∧ IsSophieGermain (6 * x - 1) ∧ IsSophieGermain (6 * y - 1) ∧ IsSophieGermain (6 * z - 1) ∧ IsSophieGermain (6 * x * y - 1) ∧ IsSophieGermain (6 * x * z - 1) :=
  ⟨1, 170, 670, by norm_num, by norm_num, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩⟩
private theorem exists_842 : ∃ x y z : ℕ, x + y + z = 842 ∧ y ≤ z ∧ IsSophieGermain (6 * x - 1) ∧ IsSophieGermain (6 * y - 1) ∧ IsSophieGermain (6 * z - 1) ∧ IsSophieGermain (6 * x * y - 1) ∧ IsSophieGermain (6 * x * z - 1) :=
  ⟨1, 1, 840, by norm_num, by norm_num, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩⟩
private theorem exists_843 : ∃ x y z : ℕ, x + y + z = 843 ∧ y ≤ z ∧ IsSophieGermain (6 * x - 1) ∧ IsSophieGermain (6 * y - 1) ∧ IsSophieGermain (6 * z - 1) ∧ IsSophieGermain (6 * x * y - 1) ∧ IsSophieGermain (6 * x * z - 1) :=
  ⟨1, 2, 840, by norm_num, by norm_num, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩⟩
private theorem exists_844 : ∃ x y z : ℕ, x + y + z = 844 ∧ y ≤ z ∧ IsSophieGermain (6 * x - 1) ∧ IsSophieGermain (6 * y - 1) ∧ IsSophieGermain (6 * z - 1) ∧ IsSophieGermain (6 * x * y - 1) ∧ IsSophieGermain (6 * x * z - 1) :=
  ⟨1, 1, 842, by norm_num, by norm_num, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩⟩
private theorem exists_845 : ∃ x y z : ℕ, x + y + z = 845 ∧ y ≤ z ∧ IsSophieGermain (6 * x - 1) ∧ IsSophieGermain (6 * y - 1) ∧ IsSophieGermain (6 * z - 1) ∧ IsSophieGermain (6 * x * y - 1) ∧ IsSophieGermain (6 * x * z - 1) :=
  ⟨1, 2, 842, by norm_num, by norm_num, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩⟩
private theorem exists_846 : ∃ x y z : ℕ, x + y + z = 846 ∧ y ≤ z ∧ IsSophieGermain (6 * x - 1) ∧ IsSophieGermain (6 * y - 1) ∧ IsSophieGermain (6 * z - 1) ∧ IsSophieGermain (6 * x * y - 1) ∧ IsSophieGermain (6 * x * z - 1) :=
  ⟨1, 5, 840, by norm_num, by norm_num, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩⟩
private theorem exists_847 : ∃ x y z : ℕ, x + y + z = 847 ∧ y ≤ z ∧ IsSophieGermain (6 * x - 1) ∧ IsSophieGermain (6 * y - 1) ∧ IsSophieGermain (6 * z - 1) ∧ IsSophieGermain (6 * x * y - 1) ∧ IsSophieGermain (6 * x * z - 1) :=
  ⟨1, 4, 842, by norm_num, by norm_num, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩⟩
private theorem exists_848 : ∃ x y z : ℕ, x + y + z = 848 ∧ y ≤ z ∧ IsSophieGermain (6 * x - 1) ∧ IsSophieGermain (6 * y - 1) ∧ IsSophieGermain (6 * z - 1) ∧ IsSophieGermain (6 * x * y - 1) ∧ IsSophieGermain (6 * x * z - 1) :=
  ⟨1, 5, 842, by norm_num, by norm_num, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩⟩
private theorem exists_849 : ∃ x y z : ℕ, x + y + z = 849 ∧ y ≤ z ∧ IsSophieGermain (6 * x - 1) ∧ IsSophieGermain (6 * y - 1) ∧ IsSophieGermain (6 * z - 1) ∧ IsSophieGermain (6 * x * y - 1) ∧ IsSophieGermain (6 * x * z - 1) :=
  ⟨1, 1, 847, by norm_num, by norm_num, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩⟩
private theorem exists_850 : ∃ x y z : ℕ, x + y + z = 850 ∧ y ≤ z ∧ IsSophieGermain (6 * x - 1) ∧ IsSophieGermain (6 * y - 1) ∧ IsSophieGermain (6 * z - 1) ∧ IsSophieGermain (6 * x * y - 1) ∧ IsSophieGermain (6 * x * z - 1) :=
  ⟨1, 2, 847, by norm_num, by norm_num, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩⟩
private theorem exists_851 : ∃ x y z : ℕ, x + y + z = 851 ∧ y ≤ z ∧ IsSophieGermain (6 * x - 1) ∧ IsSophieGermain (6 * y - 1) ∧ IsSophieGermain (6 * z - 1) ∧ IsSophieGermain (6 * x * y - 1) ∧ IsSophieGermain (6 * x * z - 1) :=
  ⟨1, 30, 820, by norm_num, by norm_num, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩⟩
private theorem exists_852 : ∃ x y z : ℕ, x + y + z = 852 ∧ y ≤ z ∧ IsSophieGermain (6 * x - 1) ∧ IsSophieGermain (6 * y - 1) ∧ IsSophieGermain (6 * z - 1) ∧ IsSophieGermain (6 * x * y - 1) ∧ IsSophieGermain (6 * x * z - 1) :=
  ⟨1, 4, 847, by norm_num, by norm_num, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩⟩
private theorem exists_853 : ∃ x y z : ℕ, x + y + z = 853 ∧ y ≤ z ∧ IsSophieGermain (6 * x - 1) ∧ IsSophieGermain (6 * y - 1) ∧ IsSophieGermain (6 * z - 1) ∧ IsSophieGermain (6 * x * y - 1) ∧ IsSophieGermain (6 * x * z - 1) :=
  ⟨1, 5, 847, by norm_num, by norm_num, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩⟩
private theorem exists_854 : ∃ x y z : ℕ, x + y + z = 854 ∧ y ≤ z ∧ IsSophieGermain (6 * x - 1) ∧ IsSophieGermain (6 * y - 1) ∧ IsSophieGermain (6 * z - 1) ∧ IsSophieGermain (6 * x * y - 1) ∧ IsSophieGermain (6 * x * z - 1) :=
  ⟨1, 19, 834, by norm_num, by norm_num, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩⟩
private theorem exists_855 : ∃ x y z : ℕ, x + y + z = 855 ∧ y ≤ z ∧ IsSophieGermain (6 * x - 1) ∧ IsSophieGermain (6 * y - 1) ∧ IsSophieGermain (6 * z - 1) ∧ IsSophieGermain (6 * x * y - 1) ∧ IsSophieGermain (6 * x * z - 1) :=
  ⟨1, 7, 847, by norm_num, by norm_num, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩⟩
private theorem exists_856 : ∃ x y z : ℕ, x + y + z = 856 ∧ y ≤ z ∧ IsSophieGermain (6 * x - 1) ∧ IsSophieGermain (6 * y - 1) ∧ IsSophieGermain (6 * z - 1) ∧ IsSophieGermain (6 * x * y - 1) ∧ IsSophieGermain (6 * x * z - 1) :=
  ⟨1, 15, 840, by norm_num, by norm_num, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩⟩
private theorem exists_857 : ∃ x y z : ℕ, x + y + z = 857 ∧ y ≤ z ∧ IsSophieGermain (6 * x - 1) ∧ IsSophieGermain (6 * y - 1) ∧ IsSophieGermain (6 * z - 1) ∧ IsSophieGermain (6 * x * y - 1) ∧ IsSophieGermain (6 * x * z - 1) :=
  ⟨1, 9, 847, by norm_num, by norm_num, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩⟩
private theorem exists_858 : ∃ x y z : ℕ, x + y + z = 858 ∧ y ≤ z ∧ IsSophieGermain (6 * x - 1) ∧ IsSophieGermain (6 * y - 1) ∧ IsSophieGermain (6 * z - 1) ∧ IsSophieGermain (6 * x * y - 1) ∧ IsSophieGermain (6 * x * z - 1) :=
  ⟨1, 15, 842, by norm_num, by norm_num, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩⟩
private theorem exists_859 : ∃ x y z : ℕ, x + y + z = 859 ∧ y ≤ z ∧ IsSophieGermain (6 * x - 1) ∧ IsSophieGermain (6 * y - 1) ∧ IsSophieGermain (6 * z - 1) ∧ IsSophieGermain (6 * x * y - 1) ∧ IsSophieGermain (6 * x * z - 1) :=
  ⟨1, 289, 569, by norm_num, by norm_num, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩⟩
private theorem exists_860 : ∃ x y z : ℕ, x + y + z = 860 ∧ y ≤ z ∧ IsSophieGermain (6 * x - 1) ∧ IsSophieGermain (6 * y - 1) ∧ IsSophieGermain (6 * z - 1) ∧ IsSophieGermain (6 * x * y - 1) ∧ IsSophieGermain (6 * x * z - 1) :=
  ⟨1, 19, 840, by norm_num, by norm_num, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩⟩
private theorem exists_861 : ∃ x y z : ℕ, x + y + z = 861 ∧ y ≤ z ∧ IsSophieGermain (6 * x - 1) ∧ IsSophieGermain (6 * y - 1) ∧ IsSophieGermain (6 * z - 1) ∧ IsSophieGermain (6 * x * y - 1) ∧ IsSophieGermain (6 * x * z - 1) :=
  ⟨1, 40, 820, by norm_num, by norm_num, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩⟩
private theorem exists_862 : ∃ x y z : ℕ, x + y + z = 862 ∧ y ≤ z ∧ IsSophieGermain (6 * x - 1) ∧ IsSophieGermain (6 * y - 1) ∧ IsSophieGermain (6 * z - 1) ∧ IsSophieGermain (6 * x * y - 1) ∧ IsSophieGermain (6 * x * z - 1) :=
  ⟨1, 14, 847, by norm_num, by norm_num, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩⟩
private theorem exists_863 : ∃ x y z : ℕ, x + y + z = 863 ∧ y ≤ z ∧ IsSophieGermain (6 * x - 1) ∧ IsSophieGermain (6 * y - 1) ∧ IsSophieGermain (6 * z - 1) ∧ IsSophieGermain (6 * x * y - 1) ∧ IsSophieGermain (6 * x * z - 1) :=
  ⟨1, 15, 847, by norm_num, by norm_num, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩⟩
private theorem exists_864 : ∃ x y z : ℕ, x + y + z = 864 ∧ y ≤ z ∧ IsSophieGermain (6 * x - 1) ∧ IsSophieGermain (6 * y - 1) ∧ IsSophieGermain (6 * z - 1) ∧ IsSophieGermain (6 * x * y - 1) ∧ IsSophieGermain (6 * x * z - 1) :=
  ⟨1, 1, 862, by norm_num, by norm_num, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩⟩
private theorem exists_865 : ∃ x y z : ℕ, x + y + z = 865 ∧ y ≤ z ∧ IsSophieGermain (6 * x - 1) ∧ IsSophieGermain (6 * y - 1) ∧ IsSophieGermain (6 * z - 1) ∧ IsSophieGermain (6 * x * y - 1) ∧ IsSophieGermain (6 * x * z - 1) :=
  ⟨1, 2, 862, by norm_num, by norm_num, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩⟩
private theorem exists_866 : ∃ x y z : ℕ, x + y + z = 866 ∧ y ≤ z ∧ IsSophieGermain (6 * x - 1) ∧ IsSophieGermain (6 * y - 1) ∧ IsSophieGermain (6 * z - 1) ∧ IsSophieGermain (6 * x * y - 1) ∧ IsSophieGermain (6 * x * z - 1) :=
  ⟨1, 235, 630, by norm_num, by norm_num, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩⟩
private theorem exists_867 : ∃ x y z : ℕ, x + y + z = 867 ∧ y ≤ z ∧ IsSophieGermain (6 * x - 1) ∧ IsSophieGermain (6 * y - 1) ∧ IsSophieGermain (6 * z - 1) ∧ IsSophieGermain (6 * x * y - 1) ∧ IsSophieGermain (6 * x * z - 1) :=
  ⟨1, 4, 862, by norm_num, by norm_num, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩⟩
private theorem exists_868 : ∃ x y z : ℕ, x + y + z = 868 ∧ y ≤ z ∧ IsSophieGermain (6 * x - 1) ∧ IsSophieGermain (6 * y - 1) ∧ IsSophieGermain (6 * z - 1) ∧ IsSophieGermain (6 * x * y - 1) ∧ IsSophieGermain (6 * x * z - 1) :=
  ⟨1, 5, 862, by norm_num, by norm_num, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩⟩
private theorem exists_869 : ∃ x y z : ℕ, x + y + z = 869 ∧ y ≤ z ∧ IsSophieGermain (6 * x - 1) ∧ IsSophieGermain (6 * y - 1) ∧ IsSophieGermain (6 * z - 1) ∧ IsSophieGermain (6 * x * y - 1) ∧ IsSophieGermain (6 * x * z - 1) :=
  ⟨1, 264, 604, by norm_num, by norm_num, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩⟩
private theorem exists_870 : ∃ x y z : ℕ, x + y + z = 870 ∧ y ≤ z ∧ IsSophieGermain (6 * x - 1) ∧ IsSophieGermain (6 * y - 1) ∧ IsSophieGermain (6 * z - 1) ∧ IsSophieGermain (6 * x * y - 1) ∧ IsSophieGermain (6 * x * z - 1) :=
  ⟨1, 7, 862, by norm_num, by norm_num, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩⟩
private theorem exists_871 : ∃ x y z : ℕ, x + y + z = 871 ∧ y ≤ z ∧ IsSophieGermain (6 * x - 1) ∧ IsSophieGermain (6 * y - 1) ∧ IsSophieGermain (6 * z - 1) ∧ IsSophieGermain (6 * x * y - 1) ∧ IsSophieGermain (6 * x * z - 1) :=
  ⟨1, 30, 840, by norm_num, by norm_num, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩⟩
private theorem exists_872 : ∃ x y z : ℕ, x + y + z = 872 ∧ y ≤ z ∧ IsSophieGermain (6 * x - 1) ∧ IsSophieGermain (6 * y - 1) ∧ IsSophieGermain (6 * z - 1) ∧ IsSophieGermain (6 * x * y - 1) ∧ IsSophieGermain (6 * x * z - 1) :=
  ⟨1, 9, 862, by norm_num, by norm_num, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩⟩
private theorem exists_873 : ∃ x y z : ℕ, x + y + z = 873 ∧ y ≤ z ∧ IsSophieGermain (6 * x - 1) ∧ IsSophieGermain (6 * y - 1) ∧ IsSophieGermain (6 * z - 1) ∧ IsSophieGermain (6 * x * y - 1) ∧ IsSophieGermain (6 * x * z - 1) :=
  ⟨1, 30, 842, by norm_num, by norm_num, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩⟩
private theorem exists_874 : ∃ x y z : ℕ, x + y + z = 874 ∧ y ≤ z ∧ IsSophieGermain (6 * x - 1) ∧ IsSophieGermain (6 * y - 1) ∧ IsSophieGermain (6 * z - 1) ∧ IsSophieGermain (6 * x * y - 1) ∧ IsSophieGermain (6 * x * z - 1) :=
  ⟨1, 1, 872, by norm_num, by norm_num, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩⟩
private theorem exists_875 : ∃ x y z : ℕ, x + y + z = 875 ∧ y ≤ z ∧ IsSophieGermain (6 * x - 1) ∧ IsSophieGermain (6 * y - 1) ∧ IsSophieGermain (6 * z - 1) ∧ IsSophieGermain (6 * x * y - 1) ∧ IsSophieGermain (6 * x * z - 1) :=
  ⟨1, 2, 872, by norm_num, by norm_num, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩⟩
private theorem exists_876 : ∃ x y z : ℕ, x + y + z = 876 ∧ y ≤ z ∧ IsSophieGermain (6 * x - 1) ∧ IsSophieGermain (6 * y - 1) ∧ IsSophieGermain (6 * z - 1) ∧ IsSophieGermain (6 * x * y - 1) ∧ IsSophieGermain (6 * x * z - 1) :=
  ⟨1, 205, 670, by norm_num, by norm_num, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩⟩
private theorem exists_877 : ∃ x y z : ℕ, x + y + z = 877 ∧ y ≤ z ∧ IsSophieGermain (6 * x - 1) ∧ IsSophieGermain (6 * y - 1) ∧ IsSophieGermain (6 * z - 1) ∧ IsSophieGermain (6 * x * y - 1) ∧ IsSophieGermain (6 * x * z - 1) :=
  ⟨1, 4, 872, by norm_num, by norm_num, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩⟩
private theorem exists_878 : ∃ x y z : ℕ, x + y + z = 878 ∧ y ≤ z ∧ IsSophieGermain (6 * x - 1) ∧ IsSophieGermain (6 * y - 1) ∧ IsSophieGermain (6 * z - 1) ∧ IsSophieGermain (6 * x * y - 1) ∧ IsSophieGermain (6 * x * z - 1) :=
  ⟨1, 5, 872, by norm_num, by norm_num, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩⟩
private theorem exists_879 : ∃ x y z : ℕ, x + y + z = 879 ∧ y ≤ z ∧ IsSophieGermain (6 * x - 1) ∧ IsSophieGermain (6 * y - 1) ∧ IsSophieGermain (6 * z - 1) ∧ IsSophieGermain (6 * x * y - 1) ∧ IsSophieGermain (6 * x * z - 1) :=
  ⟨2, 30, 847, by norm_num, by norm_num, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩⟩
private theorem exists_880 : ∃ x y z : ℕ, x + y + z = 880 ∧ y ≤ z ∧ IsSophieGermain (6 * x - 1) ∧ IsSophieGermain (6 * y - 1) ∧ IsSophieGermain (6 * z - 1) ∧ IsSophieGermain (6 * x * y - 1) ∧ IsSophieGermain (6 * x * z - 1) :=
  ⟨1, 7, 872, by norm_num, by norm_num, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩⟩
private theorem exists_881 : ∃ x y z : ℕ, x + y + z = 881 ∧ y ≤ z ∧ IsSophieGermain (6 * x - 1) ∧ IsSophieGermain (6 * y - 1) ∧ IsSophieGermain (6 * z - 1) ∧ IsSophieGermain (6 * x * y - 1) ∧ IsSophieGermain (6 * x * z - 1) :=
  ⟨1, 40, 840, by norm_num, by norm_num, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩⟩
private theorem exists_882 : ∃ x y z : ℕ, x + y + z = 882 ∧ y ≤ z ∧ IsSophieGermain (6 * x - 1) ∧ IsSophieGermain (6 * y - 1) ∧ IsSophieGermain (6 * z - 1) ∧ IsSophieGermain (6 * x * y - 1) ∧ IsSophieGermain (6 * x * z - 1) :=
  ⟨1, 1, 880, by norm_num, by norm_num, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩⟩
private theorem exists_883 : ∃ x y z : ℕ, x + y + z = 883 ∧ y ≤ z ∧ IsSophieGermain (6 * x - 1) ∧ IsSophieGermain (6 * y - 1) ∧ IsSophieGermain (6 * z - 1) ∧ IsSophieGermain (6 * x * y - 1) ∧ IsSophieGermain (6 * x * z - 1) :=
  ⟨1, 2, 880, by norm_num, by norm_num, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩⟩
private theorem exists_884 : ∃ x y z : ℕ, x + y + z = 884 ∧ y ≤ z ∧ IsSophieGermain (6 * x - 1) ∧ IsSophieGermain (6 * y - 1) ∧ IsSophieGermain (6 * z - 1) ∧ IsSophieGermain (6 * x * y - 1) ∧ IsSophieGermain (6 * x * z - 1) :=
  ⟨1, 49, 834, by norm_num, by norm_num, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩⟩
private theorem exists_885 : ∃ x y z : ℕ, x + y + z = 885 ∧ y ≤ z ∧ IsSophieGermain (6 * x - 1) ∧ IsSophieGermain (6 * y - 1) ∧ IsSophieGermain (6 * z - 1) ∧ IsSophieGermain (6 * x * y - 1) ∧ IsSophieGermain (6 * x * z - 1) :=
  ⟨1, 4, 880, by norm_num, by norm_num, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩⟩
private theorem exists_886 : ∃ x y z : ℕ, x + y + z = 886 ∧ y ≤ z ∧ IsSophieGermain (6 * x - 1) ∧ IsSophieGermain (6 * y - 1) ∧ IsSophieGermain (6 * z - 1) ∧ IsSophieGermain (6 * x * y - 1) ∧ IsSophieGermain (6 * x * z - 1) :=
  ⟨1, 1, 884, by norm_num, by norm_num, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩⟩
private theorem exists_887 : ∃ x y z : ℕ, x + y + z = 887 ∧ y ≤ z ∧ IsSophieGermain (6 * x - 1) ∧ IsSophieGermain (6 * y - 1) ∧ IsSophieGermain (6 * z - 1) ∧ IsSophieGermain (6 * x * y - 1) ∧ IsSophieGermain (6 * x * z - 1) :=
  ⟨1, 2, 884, by norm_num, by norm_num, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩⟩
private theorem exists_888 : ∃ x y z : ℕ, x + y + z = 888 ∧ y ≤ z ∧ IsSophieGermain (6 * x - 1) ∧ IsSophieGermain (6 * y - 1) ∧ IsSophieGermain (6 * z - 1) ∧ IsSophieGermain (6 * x * y - 1) ∧ IsSophieGermain (6 * x * z - 1) :=
  ⟨1, 7, 880, by norm_num, by norm_num, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩⟩
private theorem exists_889 : ∃ x y z : ℕ, x + y + z = 889 ∧ y ≤ z ∧ IsSophieGermain (6 * x - 1) ∧ IsSophieGermain (6 * y - 1) ∧ IsSophieGermain (6 * z - 1) ∧ IsSophieGermain (6 * x * y - 1) ∧ IsSophieGermain (6 * x * z - 1) :=
  ⟨1, 4, 884, by norm_num, by norm_num, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩⟩
private theorem exists_890 : ∃ x y z : ℕ, x + y + z = 890 ∧ y ≤ z ∧ IsSophieGermain (6 * x - 1) ∧ IsSophieGermain (6 * y - 1) ∧ IsSophieGermain (6 * z - 1) ∧ IsSophieGermain (6 * x * y - 1) ∧ IsSophieGermain (6 * x * z - 1) :=
  ⟨1, 5, 884, by norm_num, by norm_num, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩⟩
private theorem exists_891 : ∃ x y z : ℕ, x + y + z = 891 ∧ y ≤ z ∧ IsSophieGermain (6 * x - 1) ∧ IsSophieGermain (6 * y - 1) ∧ IsSophieGermain (6 * z - 1) ∧ IsSophieGermain (6 * x * y - 1) ∧ IsSophieGermain (6 * x * z - 1) :=
  ⟨1, 1, 889, by norm_num, by norm_num, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩⟩
private theorem exists_892 : ∃ x y z : ℕ, x + y + z = 892 ∧ y ≤ z ∧ IsSophieGermain (6 * x - 1) ∧ IsSophieGermain (6 * y - 1) ∧ IsSophieGermain (6 * z - 1) ∧ IsSophieGermain (6 * x * y - 1) ∧ IsSophieGermain (6 * x * z - 1) :=
  ⟨1, 2, 889, by norm_num, by norm_num, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩⟩
private theorem exists_893 : ∃ x y z : ℕ, x + y + z = 893 ∧ y ≤ z ∧ IsSophieGermain (6 * x - 1) ∧ IsSophieGermain (6 * y - 1) ∧ IsSophieGermain (6 * z - 1) ∧ IsSophieGermain (6 * x * y - 1) ∧ IsSophieGermain (6 * x * z - 1) :=
  ⟨1, 30, 862, by norm_num, by norm_num, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩⟩
private theorem exists_894 : ∃ x y z : ℕ, x + y + z = 894 ∧ y ≤ z ∧ IsSophieGermain (6 * x - 1) ∧ IsSophieGermain (6 * y - 1) ∧ IsSophieGermain (6 * z - 1) ∧ IsSophieGermain (6 * x * y - 1) ∧ IsSophieGermain (6 * x * z - 1) :=
  ⟨1, 4, 889, by norm_num, by norm_num, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩⟩
private theorem exists_895 : ∃ x y z : ℕ, x + y + z = 895 ∧ y ≤ z ∧ IsSophieGermain (6 * x - 1) ∧ IsSophieGermain (6 * y - 1) ∧ IsSophieGermain (6 * z - 1) ∧ IsSophieGermain (6 * x * y - 1) ∧ IsSophieGermain (6 * x * z - 1) :=
  ⟨1, 5, 889, by norm_num, by norm_num, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩⟩
private theorem exists_896 : ∃ x y z : ℕ, x + y + z = 896 ∧ y ≤ z ∧ IsSophieGermain (6 * x - 1) ∧ IsSophieGermain (6 * y - 1) ∧ IsSophieGermain (6 * z - 1) ∧ IsSophieGermain (6 * x * y - 1) ∧ IsSophieGermain (6 * x * z - 1) :=
  ⟨1, 15, 880, by norm_num, by norm_num, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩⟩
private theorem exists_897 : ∃ x y z : ℕ, x + y + z = 897 ∧ y ≤ z ∧ IsSophieGermain (6 * x - 1) ∧ IsSophieGermain (6 * y - 1) ∧ IsSophieGermain (6 * z - 1) ∧ IsSophieGermain (6 * x * y - 1) ∧ IsSophieGermain (6 * x * z - 1) :=
  ⟨1, 7, 889, by norm_num, by norm_num, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩⟩
private theorem exists_898 : ∃ x y z : ℕ, x + y + z = 898 ∧ y ≤ z ∧ IsSophieGermain (6 * x - 1) ∧ IsSophieGermain (6 * y - 1) ∧ IsSophieGermain (6 * z - 1) ∧ IsSophieGermain (6 * x * y - 1) ∧ IsSophieGermain (6 * x * z - 1) :=
  ⟨1, 85, 812, by norm_num, by norm_num, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩⟩
private theorem exists_899 : ∃ x y z : ℕ, x + y + z = 899 ∧ y ≤ z ∧ IsSophieGermain (6 * x - 1) ∧ IsSophieGermain (6 * y - 1) ∧ IsSophieGermain (6 * z - 1) ∧ IsSophieGermain (6 * x * y - 1) ∧ IsSophieGermain (6 * x * z - 1) :=
  ⟨1, 9, 889, by norm_num, by norm_num, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩⟩
private theorem exists_900 : ∃ x y z : ℕ, x + y + z = 900 ∧ y ≤ z ∧ IsSophieGermain (6 * x - 1) ∧ IsSophieGermain (6 * y - 1) ∧ IsSophieGermain (6 * z - 1) ∧ IsSophieGermain (6 * x * y - 1) ∧ IsSophieGermain (6 * x * z - 1) :=
  ⟨1, 15, 884, by norm_num, by norm_num, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩⟩

private theorem block_751_775 (n : ℕ) (hlo : 751 ≤ n) (hhi : n ≤ 775) (h0 : 2 < n) :
    ∃ x y z : ℕ, x + y + z = n ∧ y ≤ z ∧ IsSophieGermain (6 * x - 1) ∧ IsSophieGermain (6 * y - 1) ∧ IsSophieGermain (6 * z - 1) ∧ IsSophieGermain (6 * x * y - 1) ∧ IsSophieGermain (6 * x * z - 1) := by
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
private theorem block_776_800 (n : ℕ) (hlo : 776 ≤ n) (hhi : n ≤ 800) (h0 : 2 < n) :
    ∃ x y z : ℕ, x + y + z = n ∧ y ≤ z ∧ IsSophieGermain (6 * x - 1) ∧ IsSophieGermain (6 * y - 1) ∧ IsSophieGermain (6 * z - 1) ∧ IsSophieGermain (6 * x * y - 1) ∧ IsSophieGermain (6 * x * z - 1) := by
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
private theorem block_801_825 (n : ℕ) (hlo : 801 ≤ n) (hhi : n ≤ 825) (h0 : 2 < n) :
    ∃ x y z : ℕ, x + y + z = n ∧ y ≤ z ∧ IsSophieGermain (6 * x - 1) ∧ IsSophieGermain (6 * y - 1) ∧ IsSophieGermain (6 * z - 1) ∧ IsSophieGermain (6 * x * y - 1) ∧ IsSophieGermain (6 * x * z - 1) := by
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
private theorem block_826_850 (n : ℕ) (hlo : 826 ≤ n) (hhi : n ≤ 850) (h0 : 2 < n) :
    ∃ x y z : ℕ, x + y + z = n ∧ y ≤ z ∧ IsSophieGermain (6 * x - 1) ∧ IsSophieGermain (6 * y - 1) ∧ IsSophieGermain (6 * z - 1) ∧ IsSophieGermain (6 * x * y - 1) ∧ IsSophieGermain (6 * x * z - 1) := by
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
private theorem block_851_875 (n : ℕ) (hlo : 851 ≤ n) (hhi : n ≤ 875) (h0 : 2 < n) :
    ∃ x y z : ℕ, x + y + z = n ∧ y ≤ z ∧ IsSophieGermain (6 * x - 1) ∧ IsSophieGermain (6 * y - 1) ∧ IsSophieGermain (6 * z - 1) ∧ IsSophieGermain (6 * x * y - 1) ∧ IsSophieGermain (6 * x * z - 1) := by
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
private theorem block_876_900 (n : ℕ) (hlo : 876 ≤ n) (hhi : n ≤ 900) (h0 : 2 < n) :
    ∃ x y z : ℕ, x + y + z = n ∧ y ≤ z ∧ IsSophieGermain (6 * x - 1) ∧ IsSophieGermain (6 * y - 1) ∧ IsSophieGermain (6 * z - 1) ∧ IsSophieGermain (6 * x * y - 1) ∧ IsSophieGermain (6 * x * z - 1) := by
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

private theorem of_range (n : ℕ) (hlo : 751 ≤ n) (hN : n ≤ 900) (h0 : 2 < n) :
    ∃ x y z : ℕ, x + y + z = n ∧ y ≤ z ∧ IsSophieGermain (6 * x - 1) ∧ IsSophieGermain (6 * y - 1) ∧ IsSophieGermain (6 * z - 1) ∧ IsSophieGermain (6 * x * y - 1) ∧ IsSophieGermain (6 * x * z - 1) := by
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

def H1 : Prop := ∀ n : ℕ, 750 < n → n ≤ 900 → 2 < n → ∃ x y z : ℕ, x + y + z = n ∧ y ≤ z ∧ IsSophieGermain (6 * x - 1) ∧ IsSophieGermain (6 * y - 1) ∧ IsSophieGermain (6 * z - 1) ∧ IsSophieGermain (6 * x * y - 1) ∧ IsSophieGermain (6 * x * z - 1)

def H2 : Prop := ∀ n : ℕ, 900 < n → 2 < n → ∃ x y z : ℕ, x + y + z = n ∧ y ≤ z ∧ IsSophieGermain (6 * x - 1) ∧ IsSophieGermain (6 * y - 1) ∧ IsSophieGermain (6 * z - 1) ∧ IsSophieGermain (6 * x * y - 1) ∧ IsSophieGermain (6 * x * z - 1)

theorem H1_holds : H1 := by
  intro n hlo hhi h0
  have hl : 751 ≤ n := by omega
  exact of_range n hl hhi h0

theorem main : H1 → H2 → OMA.R_oeis_a230040_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 n hlo a0
  by_cases hle : n ≤ 900
  · exact h1 n hlo hle a0
  · exact h2 n (by omega) a0

end OMA.R_oeis_a230040_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

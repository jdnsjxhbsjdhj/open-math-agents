import OMAReductions.R_oeis_a262956_R1_H2_R1_H2_R1_H2_R1
import Mathlib

/-! Threshold split for H2 of oeis-a262956.R1.H2.R1.H2.R1.H2.R1 at n = 770 (cases in [621, 770]). -/

namespace OMA.R_oeis_a262956_R1_H2_R1_H2_R1_H2_R1_H2_R1

private theorem exists_621 : ∃ x w y : ℕ, 0 < y ∧ (621 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 621 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨0, 24, 9, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_622 : ∃ x w y : ℕ, 0 < y ∧ (622 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 622 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨1, 24, 9, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_623 : ∃ x w y : ℕ, 0 < y ∧ (623 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 623 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨2, 23, 12, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_624 : ∃ x w y : ℕ, 0 < y ∧ (624 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 624 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨0, 18, 24, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_625 : ∃ x w y : ℕ, 0 < y ∧ (625 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 625 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨0, 8, 33, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_626 : ∃ x w y : ℕ, 0 < y ∧ (626 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 626 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨0, 25, 1, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_627 : ∃ x w y : ℕ, 0 < y ∧ (627 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 627 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨1, 25, 1, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_628 : ∃ x w y : ℕ, 0 < y ∧ (628 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 628 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨0, 25, 2, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_629 : ∃ x w y : ℕ, 0 < y ∧ (629 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 629 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨1, 25, 2, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_630 : ∃ x w y : ℕ, 0 < y ∧ (630 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 630 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨0, 0, 35, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_631 : ∃ x w y : ℕ, 0 < y ∧ (631 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 631 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨0, 25, 3, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_632 : ∃ x w y : ℕ, 0 < y ∧ (632 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 632 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨1, 25, 3, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_633 : ∃ x w y : ℕ, 0 < y ∧ (633 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 633 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨2, 11, 31, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_634 : ∃ x w y : ℕ, 0 < y ∧ (634 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 634 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨0, 23, 14, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_635 : ∃ x w y : ℕ, 0 < y ∧ (635 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 635 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨0, 25, 4, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_636 : ∃ x w y : ℕ, 0 < y ∧ (636 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 636 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨1, 25, 4, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_637 : ∃ x w y : ℕ, 0 < y ∧ (637 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 637 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨0, 22, 17, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_638 : ∃ x w y : ℕ, 0 < y ∧ (638 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 638 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨1, 22, 17, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_639 : ∃ x w y : ℕ, 0 < y ∧ (639 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 639 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨0, 3, 35, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_640 : ∃ x w y : ℕ, 0 < y ∧ (640 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 640 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨0, 25, 5, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_641 : ∃ x w y : ℕ, 0 < y ∧ (641 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 641 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨1, 25, 5, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_642 : ∃ x w y : ℕ, 0 < y ∧ (642 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 642 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨0, 24, 11, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_643 : ∃ x w y : ℕ, 0 < y ∧ (643 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 643 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨1, 24, 11, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_644 : ∃ x w y : ℕ, 0 < y ∧ (644 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 644 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨0, 7, 34, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_645 : ∃ x w y : ℕ, 0 < y ∧ (645 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 645 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨1, 7, 34, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_646 : ∃ x w y : ℕ, 0 < y ∧ (646 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 646 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨0, 25, 6, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_647 : ∃ x w y : ℕ, 0 < y ∧ (647 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 647 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨1, 25, 6, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_648 : ∃ x w y : ℕ, 0 < y ∧ (648 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 648 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨4, 16, 16, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_649 : ∃ x w y : ℕ, 0 < y ∧ (649 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 649 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨0, 23, 15, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_650 : ∃ x w y : ℕ, 0 < y ∧ (650 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 650 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨1, 23, 15, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_651 : ∃ x w y : ℕ, 0 < y ∧ (651 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 651 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨0, 21, 20, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_652 : ∃ x w y : ℕ, 0 < y ∧ (652 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 652 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨1, 21, 20, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_653 : ∃ x w y : ℕ, 0 < y ∧ (653 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 653 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨0, 25, 7, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_654 : ∃ x w y : ℕ, 0 < y ∧ (654 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 654 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨0, 24, 12, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_655 : ∃ x w y : ℕ, 0 < y ∧ (655 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 655 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨0, 22, 18, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_656 : ∃ x w y : ℕ, 0 < y ∧ (656 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 656 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨1, 22, 18, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_657 : ∃ x w y : ℕ, 0 < y ∧ (657 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 657 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨3, 15, 26, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_658 : ∃ x w y : ℕ, 0 < y ∧ (658 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 658 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨2, 24, 11, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_659 : ∃ x w y : ℕ, 0 < y ∧ (659 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 659 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨0, 8, 34, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_660 : ∃ x w y : ℕ, 0 < y ∧ (660 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 660 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨0, 15, 29, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_661 : ∃ x w y : ℕ, 0 < y ∧ (661 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 661 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨0, 25, 8, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_662 : ∃ x w y : ℕ, 0 < y ∧ (662 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 662 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨0, 16, 28, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_663 : ∃ x w y : ℕ, 0 < y ∧ (663 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 663 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨1, 16, 28, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_664 : ∃ x w y : ℕ, 0 < y ∧ (664 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 664 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨5, 6, 2, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_665 : ∃ x w y : ℕ, 0 < y ∧ (665 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 665 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨0, 23, 16, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_666 : ∃ x w y : ℕ, 0 < y ∧ (666 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 666 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨0, 6, 35, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_667 : ∃ x w y : ℕ, 0 < y ∧ (667 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 667 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨0, 24, 13, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_668 : ∃ x w y : ℕ, 0 < y ∧ (668 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 668 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨1, 24, 13, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_669 : ∃ x w y : ℕ, 0 < y ∧ (669 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 669 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨2, 25, 7, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_670 : ∃ x w y : ℕ, 0 < y ∧ (670 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 670 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨0, 25, 9, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_671 : ∃ x w y : ℕ, 0 < y ∧ (671 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 671 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨1, 25, 9, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_672 : ∃ x w y : ℕ, 0 < y ∧ (672 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 672 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨0, 21, 21, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_673 : ∃ x w y : ℕ, 0 < y ∧ (673 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 673 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨1, 21, 21, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_674 : ∃ x w y : ℕ, 0 < y ∧ (674 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 674 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨0, 22, 19, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_675 : ∃ x w y : ℕ, 0 < y ∧ (675 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 675 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨0, 18, 26, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_676 : ∃ x w y : ℕ, 0 < y ∧ (676 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 676 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨0, 20, 23, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_677 : ∃ x w y : ℕ, 0 < y ∧ (677 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 677 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨0, 26, 1, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_678 : ∃ x w y : ℕ, 0 < y ∧ (678 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 678 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨1, 26, 1, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_679 : ∃ x w y : ℕ, 0 < y ∧ (679 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 679 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨0, 26, 2, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_680 : ∃ x w y : ℕ, 0 < y ∧ (680 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 680 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨0, 25, 10, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_681 : ∃ x w y : ℕ, 0 < y ∧ (681 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 681 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨0, 24, 14, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_682 : ∃ x w y : ℕ, 0 < y ∧ (682 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 682 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨0, 26, 3, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_683 : ∃ x w y : ℕ, 0 < y ∧ (683 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 683 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨1, 26, 3, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_684 : ∃ x w y : ℕ, 0 < y ∧ (684 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 684 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨3, 15, 27, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_685 : ∃ x w y : ℕ, 0 < y ∧ (685 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 685 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨3, 24, 7, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_686 : ∃ x w y : ℕ, 0 < y ∧ (686 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 686 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨0, 26, 4, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_687 : ∃ x w y : ℕ, 0 < y ∧ (687 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 687 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨1, 26, 4, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_688 : ∃ x w y : ℕ, 0 < y ∧ (688 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 688 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨2, 21, 21, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_689 : ∃ x w y : ℕ, 0 < y ∧ (689 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 689 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨5, 7, 5, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_690 : ∃ x w y : ℕ, 0 < y ∧ (690 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 690 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨0, 15, 30, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_691 : ∃ x w y : ℕ, 0 < y ∧ (691 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 691 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨0, 26, 5, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_692 : ∃ x w y : ℕ, 0 < y ∧ (692 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 692 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨0, 14, 31, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_693 : ∃ x w y : ℕ, 0 < y ∧ (693 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 693 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨1, 14, 31, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_694 : ∃ x w y : ℕ, 0 < y ∧ (694 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 694 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨0, 22, 20, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_695 : ∃ x w y : ℕ, 0 < y ∧ (695 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 695 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨0, 17, 28, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_696 : ∃ x w y : ℕ, 0 < y ∧ (696 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 696 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨0, 24, 15, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_697 : ∃ x w y : ℕ, 0 < y ∧ (697 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 697 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨0, 26, 6, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_698 : ∃ x w y : ℕ, 0 < y ∧ (698 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 698 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨1, 26, 6, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_699 : ∃ x w y : ℕ, 0 < y ∧ (699 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 699 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨5, 8, 4, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_700 : ∃ x w y : ℕ, 0 < y ∧ (700 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 700 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨0, 23, 18, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_701 : ∃ x w y : ℕ, 0 < y ∧ (701 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 701 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨1, 23, 18, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_702 : ∃ x w y : ℕ, 0 < y ∧ (702 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 702 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨0, 18, 27, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_703 : ∃ x w y : ℕ, 0 < y ∧ (703 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 703 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨0, 25, 12, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_704 : ∃ x w y : ℕ, 0 < y ∧ (704 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 704 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨0, 26, 7, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_705 : ∃ x w y : ℕ, 0 < y ∧ (705 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 705 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨0, 12, 33, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_706 : ∃ x w y : ℕ, 0 < y ∧ (706 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 706 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨1, 12, 33, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_707 : ∃ x w y : ℕ, 0 < y ∧ (707 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 707 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨0, 2, 37, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_708 : ∃ x w y : ℕ, 0 < y ∧ (708 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 708 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨1, 2, 37, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_709 : ∃ x w y : ℕ, 0 < y ∧ (709 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 709 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨3, 25, 2, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_710 : ∃ x w y : ℕ, 0 < y ∧ (710 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 710 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨2, 22, 20, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_711 : ∃ x w y : ℕ, 0 < y ∧ (711 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 711 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨0, 9, 35, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_712 : ∃ x w y : ℕ, 0 < y ∧ (712 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 712 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨0, 26, 8, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_713 : ∃ x w y : ℕ, 0 < y ∧ (713 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 713 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨1, 26, 8, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_714 : ∃ x w y : ℕ, 0 < y ∧ (714 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 714 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨0, 22, 21, by norm_num, Or.inr (by norm_num)⟩
private theorem exists_715 : ∃ x w y : ℕ, 0 < y ∧ (715 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 715 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨0, 22, 21, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_716 : ∃ x w y : ℕ, 0 < y ∧ (716 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 716 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨0, 25, 13, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_717 : ∃ x w y : ℕ, 0 < y ∧ (717 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 717 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨0, 21, 23, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_718 : ∃ x w y : ℕ, 0 < y ∧ (718 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 718 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨1, 21, 23, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_719 : ∃ x w y : ℕ, 0 < y ∧ (719 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 719 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨0, 23, 19, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_720 : ∃ x w y : ℕ, 0 < y ∧ (720 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 720 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨1, 23, 19, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_721 : ∃ x w y : ℕ, 0 < y ∧ (721 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 721 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨0, 26, 9, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_722 : ∃ x w y : ℕ, 0 < y ∧ (722 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 722 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨1, 26, 9, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_723 : ∃ x w y : ℕ, 0 < y ∧ (723 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 723 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨2, 2, 37, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_724 : ∃ x w y : ℕ, 0 < y ∧ (724 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 724 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨0, 17, 29, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_725 : ∃ x w y : ℕ, 0 < y ∧ (725 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 725 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨0, 20, 25, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_726 : ∃ x w y : ℕ, 0 < y ∧ (726 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 726 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨1, 20, 25, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_727 : ∃ x w y : ℕ, 0 < y ∧ (727 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 727 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨2, 9, 35, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_728 : ∃ x w y : ℕ, 0 < y ∧ (728 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 728 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨0, 5, 37, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_729 : ∃ x w y : ℕ, 0 < y ∧ (729 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 729 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨0, 24, 17, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_730 : ∃ x w y : ℕ, 0 < y ∧ (730 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 730 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨0, 27, 1, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_731 : ∃ x w y : ℕ, 0 < y ∧ (731 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 731 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨0, 26, 10, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_732 : ∃ x w y : ℕ, 0 < y ∧ (732 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 732 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨0, 27, 2, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_733 : ∃ x w y : ℕ, 0 < y ∧ (733 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 733 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨1, 27, 2, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_734 : ∃ x w y : ℕ, 0 < y ∧ (734 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 734 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨3, 25, 7, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_735 : ∃ x w y : ℕ, 0 < y ∧ (735 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 735 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨0, 27, 3, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_736 : ∃ x w y : ℕ, 0 < y ∧ (736 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 736 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨1, 27, 3, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_737 : ∃ x w y : ℕ, 0 < y ∧ (737 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 737 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨0, 22, 22, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_738 : ∃ x w y : ℕ, 0 < y ∧ (738 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 738 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨1, 22, 22, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_739 : ∃ x w y : ℕ, 0 < y ∧ (739 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 739 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨0, 27, 4, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_740 : ∃ x w y : ℕ, 0 < y ∧ (740 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 740 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨1, 27, 4, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_741 : ∃ x w y : ℕ, 0 < y ∧ (741 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 741 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨0, 21, 24, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_742 : ∃ x w y : ℕ, 0 < y ∧ (742 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 742 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨0, 26, 11, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_743 : ∃ x w y : ℕ, 0 < y ∧ (743 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 743 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨1, 26, 11, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_744 : ∃ x w y : ℕ, 0 < y ∧ (744 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 744 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨0, 27, 5, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_745 : ∃ x w y : ℕ, 0 < y ∧ (745 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 745 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨0, 25, 15, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_746 : ∃ x w y : ℕ, 0 < y ∧ (746 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 746 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨1, 25, 15, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_747 : ∃ x w y : ℕ, 0 < y ∧ (747 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 747 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨0, 24, 18, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_748 : ∃ x w y : ℕ, 0 < y ∧ (748 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 748 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨1, 24, 18, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_749 : ∃ x w y : ℕ, 0 < y ∧ (749 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 749 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨5, 11, 2, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_750 : ∃ x w y : ℕ, 0 < y ∧ (750 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 750 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨0, 27, 6, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_751 : ∃ x w y : ℕ, 0 < y ∧ (751 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 751 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨0, 20, 26, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_752 : ∃ x w y : ℕ, 0 < y ∧ (752 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 752 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨0, 16, 31, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_753 : ∃ x w y : ℕ, 0 < y ∧ (753 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 753 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨0, 15, 32, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_754 : ∃ x w y : ℕ, 0 < y ∧ (754 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 754 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨0, 26, 12, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_755 : ∃ x w y : ℕ, 0 < y ∧ (755 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 755 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨1, 26, 12, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_756 : ∃ x w y : ℕ, 0 < y ∧ (756 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 756 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨3, 18, 26, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_757 : ∃ x w y : ℕ, 0 < y ∧ (757 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 757 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨0, 27, 7, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_758 : ∃ x w y : ℕ, 0 < y ∧ (758 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 758 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨1, 27, 7, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_759 : ∃ x w y : ℕ, 0 < y ∧ (759 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 759 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨0, 18, 29, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_760 : ∃ x w y : ℕ, 0 < y ∧ (760 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 760 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨0, 23, 21, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_761 : ∃ x w y : ℕ, 0 < y ∧ (761 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 761 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨0, 25, 16, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_762 : ∃ x w y : ℕ, 0 < y ∧ (762 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 762 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨1, 25, 16, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_763 : ∃ x w y : ℕ, 0 < y ∧ (763 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 763 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨2, 24, 18, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_764 : ∃ x w y : ℕ, 0 < y ∧ (764 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 764 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨0, 13, 34, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_765 : ∃ x w y : ℕ, 0 < y ∧ (765 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 765 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨0, 27, 8, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_766 : ∃ x w y : ℕ, 0 < y ∧ (766 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 766 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨0, 24, 19, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_767 : ∃ x w y : ℕ, 0 < y ∧ (767 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 767 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨0, 26, 13, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_768 : ∃ x w y : ℕ, 0 < y ∧ (768 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 768 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨1, 26, 13, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_769 : ∃ x w y : ℕ, 0 < y ∧ (769 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 769 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨2, 15, 32, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_770 : ∃ x w y : ℕ, 0 < y ∧ (770 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 770 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨2, 26, 12, by norm_num, Or.inl (by norm_num)⟩

private theorem block_621_645 (n : ℕ) (hlo : 621 ≤ n) (hhi : n ≤ 645) (h0 : 0 < n) :
    ∃ x w y : ℕ, 0 < y ∧ (n = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ n + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) := by
  interval_cases n
  · exact exists_621
  · exact exists_622
  · exact exists_623
  · exact exists_624
  · exact exists_625
  · exact exists_626
  · exact exists_627
  · exact exists_628
  · exact exists_629
  · exact exists_630
  · exact exists_631
  · exact exists_632
  · exact exists_633
  · exact exists_634
  · exact exists_635
  · exact exists_636
  · exact exists_637
  · exact exists_638
  · exact exists_639
  · exact exists_640
  · exact exists_641
  · exact exists_642
  · exact exists_643
  · exact exists_644
  · exact exists_645
private theorem block_646_670 (n : ℕ) (hlo : 646 ≤ n) (hhi : n ≤ 670) (h0 : 0 < n) :
    ∃ x w y : ℕ, 0 < y ∧ (n = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ n + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) := by
  interval_cases n
  · exact exists_646
  · exact exists_647
  · exact exists_648
  · exact exists_649
  · exact exists_650
  · exact exists_651
  · exact exists_652
  · exact exists_653
  · exact exists_654
  · exact exists_655
  · exact exists_656
  · exact exists_657
  · exact exists_658
  · exact exists_659
  · exact exists_660
  · exact exists_661
  · exact exists_662
  · exact exists_663
  · exact exists_664
  · exact exists_665
  · exact exists_666
  · exact exists_667
  · exact exists_668
  · exact exists_669
  · exact exists_670
private theorem block_671_695 (n : ℕ) (hlo : 671 ≤ n) (hhi : n ≤ 695) (h0 : 0 < n) :
    ∃ x w y : ℕ, 0 < y ∧ (n = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ n + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) := by
  interval_cases n
  · exact exists_671
  · exact exists_672
  · exact exists_673
  · exact exists_674
  · exact exists_675
  · exact exists_676
  · exact exists_677
  · exact exists_678
  · exact exists_679
  · exact exists_680
  · exact exists_681
  · exact exists_682
  · exact exists_683
  · exact exists_684
  · exact exists_685
  · exact exists_686
  · exact exists_687
  · exact exists_688
  · exact exists_689
  · exact exists_690
  · exact exists_691
  · exact exists_692
  · exact exists_693
  · exact exists_694
  · exact exists_695
private theorem block_696_720 (n : ℕ) (hlo : 696 ≤ n) (hhi : n ≤ 720) (h0 : 0 < n) :
    ∃ x w y : ℕ, 0 < y ∧ (n = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ n + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) := by
  interval_cases n
  · exact exists_696
  · exact exists_697
  · exact exists_698
  · exact exists_699
  · exact exists_700
  · exact exists_701
  · exact exists_702
  · exact exists_703
  · exact exists_704
  · exact exists_705
  · exact exists_706
  · exact exists_707
  · exact exists_708
  · exact exists_709
  · exact exists_710
  · exact exists_711
  · exact exists_712
  · exact exists_713
  · exact exists_714
  · exact exists_715
  · exact exists_716
  · exact exists_717
  · exact exists_718
  · exact exists_719
  · exact exists_720
private theorem block_721_745 (n : ℕ) (hlo : 721 ≤ n) (hhi : n ≤ 745) (h0 : 0 < n) :
    ∃ x w y : ℕ, 0 < y ∧ (n = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ n + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) := by
  interval_cases n
  · exact exists_721
  · exact exists_722
  · exact exists_723
  · exact exists_724
  · exact exists_725
  · exact exists_726
  · exact exists_727
  · exact exists_728
  · exact exists_729
  · exact exists_730
  · exact exists_731
  · exact exists_732
  · exact exists_733
  · exact exists_734
  · exact exists_735
  · exact exists_736
  · exact exists_737
  · exact exists_738
  · exact exists_739
  · exact exists_740
  · exact exists_741
  · exact exists_742
  · exact exists_743
  · exact exists_744
  · exact exists_745
private theorem block_746_770 (n : ℕ) (hlo : 746 ≤ n) (hhi : n ≤ 770) (h0 : 0 < n) :
    ∃ x w y : ℕ, 0 < y ∧ (n = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ n + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) := by
  interval_cases n
  · exact exists_746
  · exact exists_747
  · exact exists_748
  · exact exists_749
  · exact exists_750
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

private theorem of_range (n : ℕ) (hlo : 621 ≤ n) (hN : n ≤ 770) (h0 : 0 < n) :
    ∃ x w y : ℕ, 0 < y ∧ (n = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ n + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) := by
  rcases Nat.lt_or_ge n 646 with h646 | h646
  · exact block_621_645 n hlo (Nat.lt_succ_iff.mp h646) h0
  rcases Nat.lt_or_ge n 671 with h671 | h671
  · exact block_646_670 n h646 (Nat.lt_succ_iff.mp h671) h0
  rcases Nat.lt_or_ge n 696 with h696 | h696
  · exact block_671_695 n h671 (Nat.lt_succ_iff.mp h696) h0
  rcases Nat.lt_or_ge n 721 with h721 | h721
  · exact block_696_720 n h696 (Nat.lt_succ_iff.mp h721) h0
  rcases Nat.lt_or_ge n 746 with h746 | h746
  · exact block_721_745 n h721 (Nat.lt_succ_iff.mp h746) h0
  exact block_746_770 n h746 hN h0

def H1 : Prop := ∀ n : ℕ, 620 < n → n ≤ 770 → 0 < n → ∃ x w y : ℕ, 0 < y ∧ (n = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ n + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2)

def H2 : Prop := ∀ n : ℕ, 770 < n → 0 < n → ∃ x w y : ℕ, 0 < y ∧ (n = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ n + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2)

theorem H1_holds : H1 := by
  intro n hlo hhi h0
  have hl : 621 ≤ n := by omega
  exact of_range n hl hhi h0

theorem main : H1 → H2 → OMA.R_oeis_a262956_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 n hlo a0
  by_cases hle : n ≤ 770
  · exact h1 n hlo hle a0
  · exact h2 n (by omega) a0

end OMA.R_oeis_a262956_R1_H2_R1_H2_R1_H2_R1_H2_R1
